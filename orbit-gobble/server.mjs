// 球球星球联机服务器：Node 标准库，WebSocket / SSE 推状态 + WS / HTTP POST 收操作，零依赖。
// 固定步长 30Hz 权威模拟，20Hz 按客户端视野广播。
import http from 'node:http';
import { createHash, randomUUID } from 'node:crypto';
import { TextDecoder } from 'node:util';
import { createGzip, constants as zlibConstants } from 'node:zlib';

const SIZE=4800, FOOD_TARGET=1800, SPIKE_TARGET=40, MAX_CELLS=16, BOT_COUNT=12;
const PALETTE=['#63efc4','#a6a0ff','#ffbc72','#ff89ba','#7ed8ff','#f5df79'];
const BOT_NAMES=['布丁队长','泡泡糖','宇宙饭团','慢吞吞','芋泥波波','小橘子','星际咸鱼','奶盖','月亮不睡','啵啵','糯米团','蓝莓汽水'];
const SPIKE_TIERS=[{sr:32,need:180,gain:40,loss:.10,cap:4},{sr:44,need:360,gain:90,loss:.15,cap:6},{sr:60,need:720,gain:180,loss:.22,cap:8}];
const PATTERNS=['solid','stripe','dots','stars','hearts','camo','rainbow'];
const smooth=t=>t*t*(3-2*t);
const roundMass=m=>+m.toFixed(1);
const rand=(a,b)=>a+Math.random()*(b-a);
const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
const radius=m=>Math.sqrt(Math.max(1,m))*3.5;
const moveSpeed=mass=>clamp(210/Math.pow(Math.max(20,mass)/100,.32),65,310)*.92;
const distance=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
const totalMass=a=>a.cells.reduce((n,c)=>n+c.mass,0);
const canEat=(a,b)=>a.mass>b.mass*1.28&&distance(a,b)<radius(a.mass)-radius(b.mass)*.38;
const center=a=>{const m=totalMass(a)||1;return{x:a.cells.reduce((n,c)=>n+c.x*c.mass,0)/m,y:a.cells.reduce((n,c)=>n+c.y*c.mass,0)/m};};
const cell=(x,y,mass)=>({x,y,mass,vx:0,vy:0});
const food=(x=rand(30,SIZE-30),y=rand(30,SIZE-30))=>({x:Math.round(x),y:Math.round(y),mass:rand(2,5),color:PALETTE[Math.floor(rand(0,6))]});

const cleanName=v=>String(v??'大肥鱼').replace(/[<>&"'\x00-\x1f\x7f-\x9f]/g,'').slice(0,16)||'大肥鱼';
const cleanColor=v=>typeof v==='string'&&/^#[a-f0-9]{6}$/i.test(v)?v:PALETTE[0];
const cleanToken=(v,fallback)=>typeof v==='string'&&/^[A-Za-z0-9_-]{1,24}$/.test(v)?v:fallback;
const cleanRank=v=>(typeof v==='string'||typeof v==='number')?String(v).replace(/[^\p{Script=Han}A-Za-z0-9 _-]/gu,'').slice(0,24):'';
function appearance(a,d){
  if(Object.hasOwn(d,'name'))a.name=cleanName(d.name);
  if(Object.hasOwn(d,'color'))a.color=cleanColor(d.color);
  if(Object.hasOwn(d,'pattern'))a.pattern=cleanToken(d.pattern,'solid');
  if(Object.hasOwn(d,'theme'))a.theme=cleanToken(d.theme,'space');
  if(Object.hasOwn(d,'rank'))a.rank=cleanRank(d.rank);
}
// Pick the safest of several candidates, scoring clearance from large cells.
function spawnPoint(room){
  let best=null,score=-Infinity;
  for(let i=0;i<24;i++){
    const p={x:rand(400,SIZE-400),y:rand(400,SIZE-400)};
    let clearance=SIZE;
    for(const a of room.actors)for(const c of a.cells)if(c.mass>=100)
      clearance=Math.min(clearance,distance(p,c)-radius(c.mass));
    if(clearance>score){best=p;score=clearance;}
  }
  return best;
}
let nextId=1;
function makeActor(room,name,color,isBot,index=0){
  const p=spawnPoint(room),mass=isBot?rand(45,340):100;
  return {id:nextId++,name,color,isBot,pattern:PATTERNS[index%PATTERNS.length],theme:'space',rank:'',
    personality:['timid','aggressive','greedy'][index%3],dx:0,dy:0,lastDir:{x:1,y:0},thinkAt:0,
    shield:room.time+(isBot?3:5),deadUntil:0,cells:[cell(p.x,p.y,mass)],
    eaten:0,kills:0,peak:mass,splitReady:0,aiSplitReady:0,mergeUntil:0,
    sporeReady:0,sporeHeld:false,streak:0,message:'',messageUntil:0};
}
function makeRoom(code){
  const spikes=[];
  for(let i=0;i<SPIKE_TARGET;i++){
    const n=Math.floor(i/2),tier=n<10?0:n<17?1:2;
    spikes.push({x:300+(i%8)*600+rand(-70,70),y:380+Math.floor(i/8)*1010+rand(-70,70),
      kind:i%2?'red':'green',tier,readyAt:0});
  }
  const room={code,time:0,tick:0,actors:[],foods:Array.from({length:FOOD_TARGET},()=>food()),spikes,
    spores:[],clients:new Map(),hostId:null,p2pOn:false,lastActive:Date.now(),avgBytes:0,byteSamples:[]};
  for(let i=0;i<BOT_COUNT;i++)room.actors.push(makeActor(room,BOT_NAMES[i],PALETTE[(i+1)%6],true,i));
  return room;
}
const rooms=new Map();
function announce(a,text,room){a.message=text;a.messageUntil=room.time+2.4;}

function splitActor(room,a){
  if(room.time<a.splitReady)return;
  const original=[...a.cells];let changed=false;
  for(const c of original){
    if(a.cells.length>=MAX_CELLS||c.mass<120)continue;
    const old=c.mass,dir=a.lastDir;c.mass=old/2;
    const n=cell(c.x+dir.x*radius(old)*.3,c.y+dir.y*radius(old)*.3,c.mass);
    const launch=clamp(radius(old)*2.2,140,430)*5;
    n.vx=c.vx+dir.x*launch;n.vy=c.vy+dir.y*launch;c.vx-=dir.x*25;c.vy-=dir.y*25;
    a.cells.push(n);changed=true;
  }
  if(changed)a.splitReady=room.time+.22;
}
function ejectActor(room,a){
  if(room.time<a.sporeReady||room.spores.length>=320)return;
  const len=Math.hypot(a.dx,a.dy),u=clamp(len,0,1),t=smooth(u),blend=smooth(clamp(u/.18,0,1));
  const middle=len<=.06&&a.cells.length>1,group=center(a);
  const speed=middle?300:(360+(220+300*t-360)*blend);
  const boost=Math.min(1+.05*a.streak,1.30);
  let changed=false;
  for(const c of a.cells){
    if(c.mass<32||room.spores.length>=320)continue;
    const mass=17.28;
    let dir=len>.06?{x:a.dx/len,y:a.dy/len}:a.lastDir;
    if(middle){const dx=group.x-c.x,dy=group.y-c.y,d=Math.hypot(dx,dy);dir=d?{x:dx/d,y:dy/d}:a.lastDir;}
    const offset=radius(c.mass)+Math.sqrt(mass)*2*1.2+14;
    c.mass-=mass;
    room.spores.push({x:clamp(c.x+dir.x*offset,10,SIZE-10),y:clamp(c.y+dir.y*offset,10,SIZE-10),
      mass,color:a.color,vx:dir.x*speed*boost,vy:dir.y*speed*boost,owner:a.id});
    changed=true;
  }
  if(changed){
    a.sporeReady=room.time+(.16+(.24-.115*t-.16)*blend)/Math.min(1+.075*a.streak,1.60);
    a.streak++;
  }
}
function coalesce(actor,dt,moving=0){
  const strength=1-smooth(clamp((moving-.06)/.39,0,1));
  const group=center(actor);
  // Launch velocity and outward momentum must decay before attraction starts.
  for(const c of actor.cells){
    const dx=group.x-c.x,dy=group.y-c.y,d=Math.hypot(dx,dy),speed=Math.hypot(c.vx,c.vy);
    const outward=d?-(c.vx*dx+c.vy*dy)/d:0;
    if(!d||speed>=90||outward>=18)continue;
    const momentum=(1-smooth(clamp((speed-35)/55,0,1)))*(1-smooth(clamp(outward/18,0,1)));
    const close=Math.min(d,23*(1-Math.exp(-d/110))*strength*momentum*dt);
    c.x+=dx/d*close;c.y+=dy/d*close;
  }
  const rate=(.12*strength+.19*smooth(clamp((moving-.45)/.3,0,1)))*.66;
  for(let i=0;i<actor.cells.length;i++)for(let j=actor.cells.length-1;j>i;j--){
    const a=actor.cells[i],b=actor.cells[j],dx=b.x-a.x,dy=b.y-a.y,d=Math.hypot(dx,dy);
    const ra=radius(a.mass),rb=radius(b.mass),nx=d?dx/d:1,ny=d?dy/d:0;
    const separating=(b.vx-a.vx)*nx+(b.vy-a.vy)*ny;
    if(separating>=18||Math.max(Math.hypot(a.vx,a.vy),Math.hypot(b.vx,b.vy))>=90)continue;
    const threshold=Math.max(ra,rb)-Math.min(ra,rb)*.38;
    if(d<=threshold){
      const large=a.mass>=b.mass?a:b,small=large===a?b:a,total=large.mass+small.mass;
      large.vx=(large.vx*large.mass+small.vx*small.mass)/total;
      large.vy=(large.vy*large.mass+small.vy*small.mass)/total;
      large.mass=total;actor.cells.splice(actor.cells.indexOf(small),1);
      if(small===a){i--;break;}continue;
    }
    if(d<=ra+rb+(moving>.06?120:40)){
      const close=Math.min(Math.max(0,d-threshold*.82),Math.min(moveSpeed(a.mass),moveSpeed(b.mass))*rate*dt);
      const wa=b.mass/(a.mass+b.mass),wb=1-wa;
      a.x+=nx*close*wa;a.y+=ny*close*wa;b.x-=nx*close*wb;b.y-=ny*close*wb;
    }
  }
}
function respawnSpike(room,v){
  for(let k=0;k<24;k++){
    v.x=rand(100,SIZE-100);v.y=rand(100,SIZE-100);
    if(room.actors.every(a=>a.cells.every(c=>distance(c,v)>radius(c.mass)+140))&&room.spikes.every(o=>o===v||o.readyAt>0||distance(o,v)>170))break;
  }
}
function ai(room,a){
  if(!a.cells.length)return;
  const pos=center(a),largest=a.cells.reduce((b,c)=>c.mass>b.mass?c:b),smallest=Math.min(...a.cells.map(c=>c.mass));
  let threat=null,prey=null,td=Infinity,pd=Infinity;
  const enemies=room.actors.filter(b=>a!==b&&b.cells.length&&room.time>=b.shield);
  for(const b of enemies)for(const q of b.cells){
    const d=Math.min(...a.cells.map(c=>distance(c,q))),danger=radius(q.mass)+radius(smallest)+
      (a.personality==='timid'?350:240);
    if(q.mass>smallest*1.28&&d<danger&&d<td){td=d;threat={q,b};}
    if(room.time>=a.shield&&largest.mass>q.mass*1.28&&distance(largest,q)<650&&d<pd){pd=d;prey={q,b};}
  }
  let dx=0,dy=0,scale=1;
  if(threat){
    const {q,b}=threat,predict=.6,velocity=moveSpeed(q.mass);
    dx=pos.x-(q.x+(b.dx*velocity+q.vx)*predict);
    dy=pos.y-(q.y+(b.dy*velocity+q.vy)*predict);a.mergeUntil=0;
  }else if(prey){
    dx=prey.q.x-largest.x;dy=prey.q.y-largest.y;a.mergeUntil=0;
    if(a.personality==='aggressive'&&room.time>=a.aiSplitReady&&a.cells.length<MAX_CELLS&&
      largest.mass>=120&&largest.mass/2>prey.q.mass*1.35&&pd>radius(largest.mass)+35&&pd<450){
      const d=Math.hypot(dx,dy)||1,landing={x:largest.x+dx/d*Math.min(d,430),y:largest.y+dy/d*Math.min(d,430)},half=largest.mass/2;
      const safe=enemies.every(b=>b.cells.every(q=>q.mass<=half*1.28||distance(landing,q)>radius(q.mass)+radius(half)+220))&&
        room.spikes.every(v=>v.kind!=='red'||v.readyAt>0||half<SPIKE_TIERS[v.tier].need||
          distance(landing,v)>radius(half)+SPIKE_TIERS[v.tier].sr+100);
      // Check the entire launch segment, not just its endpoint, for red spikes.
      const safePath=room.spikes.every(v=>{
        if(v.kind!=='red'||v.readyAt>0||half<SPIKE_TIERS[v.tier].need)return true;
        const vx=landing.x-largest.x,vy=landing.y-largest.y;
        const t=clamp(((v.x-largest.x)*vx+(v.y-largest.y)*vy)/(vx*vx+vy*vy||1),0,1);
        return distance(v,{x:largest.x+vx*t,y:largest.y+vy*t})>radius(half)+SPIKE_TIERS[v.tier].sr;
      });
      if(safe&&safePath){a.lastDir={x:dx/d,y:dy/d};splitActor(room,a);a.aiSplitReady=room.time+rand(3,8);}
    }
  }else if(a.cells.length>=4||room.time<a.mergeUntil){
    if(room.time>=a.mergeUntil)a.mergeUntil=room.time+rand(3,6);
    const spread=Math.max(...a.cells.map(c=>distance(c,pos)));
    if(spread<260){dx=dy=0;}
    else{dx=largest.x-pos.x;dy=largest.y-pos.y;scale=.3;}
  }else{
    let nearest=null,best=-Infinity;
    const consider=(f,value)=>{const d=distance(pos,f);const score=value/(d+70);if(score>best){best=score;nearest=f;}};
    for(const f of room.spores)if(distance(pos,f)<700)consider(f,f.mass);
    for(const v of room.spikes)if(v.kind==='green'&&v.readyAt===0&&largest.mass>=SPIKE_TIERS[v.tier].need&&distance(largest,v)<800)
      consider(v,SPIKE_TIERS[v.tier].gain*(a.personality==='greedy'?1.5:.85));
    for(let k=0;k<65;k++){const f=room.foods[Math.floor(Math.random()*room.foods.length)];if(f)consider(f,f.mass);}
    if(nearest){dx=nearest.x-pos.x;dy=nearest.y-pos.y;}
  }
  // Only cells heavy enough to trigger a red spike need to steer away.
  for(const v of room.spikes){
    if(v.kind!=='red'||v.readyAt>0)continue;
    for(const c of a.cells){
      if(c.mass<SPIKE_TIERS[v.tier].need)continue;
      const d=distance(c,v),safe=radius(c.mass)+SPIKE_TIERS[v.tier].sr+120;
      if(d<safe){const weight=(safe-d+40)*8/(d||1);dx+=(c.x-v.x)*weight;dy+=(c.y-v.y)*weight;}
    }
  }
  const len=Math.hypot(dx,dy);a.dx=len?dx/len*scale:0;a.dy=len?dy/len*scale:0;a.thinkAt=room.time+rand(.16,.35);
}
function burstPieces(a,c,cap){
  const pieces=Math.min(MAX_CELLS-a.cells.length,Math.floor(c.mass/70),cap-1);
  if(pieces<2)return;
  const per=c.mass/(pieces+1);c.mass=per;
  for(let k=0;k<pieces;k++){
    const angle=k/pieces*Math.PI*2+rand(-.35,.35);
    const n=cell(c.x+Math.cos(angle)*radius(per)*.22,c.y+Math.sin(angle)*radius(per)*.22,per);
    const speed=rand(330,480);n.vx=Math.cos(angle)*speed;n.vy=Math.sin(angle)*speed;a.cells.push(n);
  }
}
function simulate(room,dt){
  room.time+=dt;room.tick++;
  for(const a of room.actors)if(a.sporeHeld)ejectActor(room,a);
  for(const p of room.spores){p.x+=p.vx*dt;p.y+=p.vy*dt;p.vx*=Math.exp(-3.5*dt);p.vy*=Math.exp(-3.5*dt);
    if(p.x<9||p.x>SIZE-9){p.x=clamp(p.x,9,SIZE-9);p.vx=0;} if(p.y<9||p.y>SIZE-9){p.y=clamp(p.y,9,SIZE-9);p.vy=0;}}
  for(const v of room.spikes)if(v.readyAt>0&&room.time>=v.readyAt){respawnSpike(room,v);v.readyAt=0;}
  for(const a of room.actors){
    if(!a.cells.length){
      if(room.time>a.deadUntil){const p=spawnPoint(room);a.cells=[cell(p.x,p.y,100)];a.dx=a.dy=0;a.sporeHeld=false;a.streak=0;a.shield=room.time+5;a.peak=Math.max(a.peak,100);
        if(!a.isBot)announce(a,'复活啦，继续长大！',room);}
      continue;
    }
    if(a.isBot&&room.time>a.thinkAt)ai(room,a);
    let ix=a.dx,iy=a.dy;const il=Math.hypot(ix,iy);if(il>1){ix/=il;iy/=il;}
    if(il>.06)a.lastDir={x:ix/(Math.hypot(ix,iy)||1),y:iy/(Math.hypot(ix,iy)||1)};
    const strength=Math.min(1,Math.hypot(ix,iy));
    const group=center(a),reach=Math.max(...a.cells.map(c=>radius(c.mass)))*2+100;
    const target={x:group.x+ix*reach,y:group.y+iy*reach};
    for(const c of a.cells){
      let dx=ix,dy=iy;
      if(a.cells.length>1&&strength>.04){
        const tx=target.x-c.x,ty=target.y-c.y,len=Math.hypot(tx,ty)||1;
        const throttle=strength*Math.min(1,len/65);dx=tx/len*throttle;dy=ty/len*throttle;
      }
      const speed=moveSpeed(c.mass),damping=Math.exp(-5*dt),travel=(1-damping)/5;
      c.x+=dx*speed*dt+c.vx*travel;c.y+=dy*speed*dt+c.vy*travel;
      c.vx*=damping;c.vy*=damping;
      const r=radius(c.mass);c.x=clamp(c.x,r,SIZE-r);c.y=clamp(c.y,r,SIZE-r);
      if(c.mass>300)c.mass=Math.max(300,c.mass-c.mass*.0015*dt);
    }
    coalesce(a,dt,Math.min(1,Math.hypot(ix,iy)));
    for(const c of a.cells){const r=radius(c.mass);c.x=clamp(c.x,r,SIZE-r);c.y=clamp(c.y,r,SIZE-r);}
    a.peak=Math.max(a.peak,totalMass(a));
  }
  for(const a of room.actors)for(const c of [...a.cells]){
    const r=radius(c.mass);
    for(let i=room.foods.length-1;i>=0;i--){const f=room.foods[i];if(Math.abs(c.x-f.x)>r||Math.abs(c.y-f.y)>r)continue;
      if(distance(c,f)<r){c.mass+=f.mass;room.foods.splice(i,1);if(!a.isBot)a.eaten++;}}
    for(let i=room.spores.length-1;i>=0;i--){const p=room.spores[i];
      if(p.owner===a.id&&Math.hypot(p.vx,p.vy)>25)continue;
      if(distance(c,p)<radius(c.mass)-2){c.mass+=p.mass;room.spores.splice(i,1);}}
    for(const v of room.spikes){
      const tier=SPIKE_TIERS[v.tier];
      if(v.readyAt>0||c.mass<tier.need||distance(c,v)>=radius(c.mass)+tier.sr*.66)continue;
      if(v.kind==='green'){
        c.mass+=tier.gain;v.readyAt=room.time+rand(8,12);
        announce(a,`绿刺！体重 +${tier.gain}`,room);
      }else{
        const loss=Math.min(c.mass-1,Math.max(8,c.mass*tier.loss));
        c.mass-=loss;v.readyAt=room.time+rand(11,16);
        announce(a,`红刺！体重 -${roundMass(loss)}`,room);
      }
      burstPieces(a,c,tier.cap);
    }
  }

  for(let i=0;i<room.actors.length;i++)for(let j=i+1;j<room.actors.length;j++){
    const a=room.actors[i],b=room.actors[j];
    if(room.time<a.shield||room.time<b.shield)continue;
    for(const u of [...a.cells])for(const v of [...b.cells]){
      if(!a.cells.includes(u)||!b.cells.includes(v))continue;
      if(canEat(u,v)){u.mass+=v.mass;b.cells.splice(b.cells.indexOf(v),1);
        if(!b.cells.length){b.deadUntil=room.time+3;if(!a.isBot){a.kills++;announce(a,`吞掉了 ${b.name}！`,room);}
          if(!b.isBot)announce(b,'被吞掉了，3 秒后复活',room);}}
      else if(canEat(v,u)){v.mass+=u.mass;a.cells.splice(a.cells.indexOf(u),1);
        if(!a.cells.length){a.deadUntil=room.time+3;if(!b.isBot){b.kills++;announce(b,`吞掉了 ${a.name}！`,room);}
          if(!a.isBot)announce(a,'被吞掉了，3 秒后复活',room);}}
    }
  }
  while(room.foods.length<FOOD_TARGET)room.foods.push(food());
}
function snapshot(room,client){
  const full=(client.snapshotFrame||0)%4===0;client.snapshotFrame=(client.snapshotFrame||0)+1;
  const self=client.actor,pos=self.cells.length?center(self):{x:SIZE/2,y:SIZE/2};
  const view=Math.min(1400,1150+radius(totalMass(self))*.5);
  const near=p=>Math.abs(p.x-pos.x)<=view&&Math.abs(p.y-pos.y)<=view;
  const players=room.actors.map(a=>{
    return {id:a.id,name:a.name,
      color:a.color,pattern:a.pattern,theme:a.theme,rank:a.rank,bot:a.isBot,shield:roundMass(Math.max(0,a.shield-room.time)),
      cells:a.cells.map(c=>({x:Math.round(c.x),y:Math.round(c.y),r:Math.round(radius(c.mass)),mass:roundMass(c.mass)}))};
  });
  return {t:Date.now(),time:+room.time.toFixed(2),tick:room.tick,seq:room.tick,ack:client.seq,selfId:self.id,clientId:client.id,
    players,
    foods:full?room.foods.filter(near).map(f=>[Math.round(f.x),Math.round(f.y),roundMass(f.mass),f.color]):undefined,
    spikes:full?room.spikes.map(v=>[Math.round(v.x),Math.round(v.y),v.tier,v.kind==='red'?1:0,v.readyAt===0?1:0]):undefined,
    spores:room.spores.filter(near).map(p=>[Math.round(p.x),Math.round(p.y),roundMass(p.mass),p.color,p.owner]),
    me:{eaten:self.eaten,kills:self.kills,peak:Math.floor(self.peak),message:room.time<self.messageUntil?self.message:''},
    humans:room.clients.size};
}
const WS_MAX_MESSAGE=512*1024, MAX_PENDING=1024*1024;
const utf8=new TextDecoder('utf-8',{fatal:true});
const wsPeers=room=>[...room.clients.values()].filter(c=>c.kind==='ws').map(c=>c.id);
function wsFrame(opcode,payload=Buffer.alloc(0)){
  const size=payload.length,header=Buffer.alloc(size<126?2:size<=65535?4:10);
  header[0]=0x80|opcode;
  if(size<126)header[1]=size;
  else if(size<=65535){header[1]=126;header.writeUInt16BE(size,2);}
  else{header[1]=127;header.writeBigUInt64BE(BigInt(size),2);}
  return Buffer.concat([header,payload]);
}
function sendWS(room,client,data,opcode=1){
  if(client.closed)return false;
  try{
    if(client.socket.destroyed||!client.socket.writable||client.socket.writableLength>MAX_PENDING){cleanup(room,client);return false;}
    client.socket.write(wsFrame(opcode,Buffer.isBuffer(data)?data:Buffer.from(JSON.stringify(data))));
    return true;
  }catch(error){cleanup(room,client);return false;}
}
function broadcastWS(room,message,except=null){
  for(const client of room.clients.values())if(client.kind==='ws'&&client!==except)sendWS(room,client,message);
}
function cleanup(room,client,closePayload=null){
  if(client.closed)return;client.closed=true;
  clearInterval(client.ping);room.clients.delete(client.id);
  room.actors=room.actors.filter(a=>a!==client.actor);room.lastActive=Date.now();
  if(client.kind==='ws'){
    const oldHost=room.hostId,peers=wsPeers(room);
    if(oldHost===client.id||!peers.length){room.hostId=peers[0]??null;room.p2pOn=false;for(const c of room.clients.values())c.snapshotFrame=0;}
    client.buffer=Buffer.alloc(0);client.fragments=[];
    if(closePayload!==null&&!client.socket.destroyed&&client.socket.writable&&client.socket.writableLength<=MAX_PENDING){
      try{
        client.socket.end(wsFrame(8,closePayload));
        const timer=setTimeout(()=>client.socket.destroy(),1000);timer.unref();
        client.socket.once('close',()=>clearTimeout(timer));
      }catch(error){client.socket.destroy();}
    }else client.socket.destroy();
    broadcastWS(room,{t:'peer-leave',clientId:client.id,hostId:room.hostId,peers});
    if(oldHost!==room.hostId)broadcastWS(room,{t:'host',hostId:room.hostId,peers:wsPeers(room)});
  }else{
    if(client.gzip)client.gzip.destroy();
    client.res.destroy();
  }
}
function closeWS(room,client,code){
  const payload=Buffer.alloc(2);payload.writeUInt16BE(code);
  cleanup(room,client,payload);
}
function handleWSMessage(room,client,payload){
  let d;
  try{d=JSON.parse(utf8.decode(payload));}catch(error){return;}
  if(!d||typeof d!=='object'||Array.isArray(d))return;
  if(d.t==='baseline'){
    client.snapshotFrame=0;
  }else if(d.t==='ping'){
    if(Number.isFinite(d.ts))sendWS(room,client,{t:'pong',ts:d.ts});
  }else if(d.t==='input'){
    applyInput(room,client,d);
    sendWS(room,client,{t:'ack',ack:client.seq,seq:client.seq,timestamp:Date.now(),ts:Date.now()});
  }else if(d.t==='signal'){
    if(typeof d.to!=='string'||d.to===client.id)return;
    const target=room.clients.get(d.to);
    if(target?.kind==='ws')sendWS(room,target,{t:'signal',from:client.id,data:d.data});
  }else if(d.t==='p2p'&&room.hostId===client.id&&typeof d.on==='boolean'){
    room.p2pOn=d.on;
    if(!d.on)for(const c of room.clients.values())c.snapshotFrame=0;
    broadcastWS(room,{t:'p2p',on:room.p2pOn,hostId:room.hostId});
  }
}
function receiveWS(room,client,chunk){
  if(client.closed)return;
  client.buffer=client.buffer.length?Buffer.concat([client.buffer,chunk]):chunk;
  while(!client.closed){
    const b=client.buffer;if(b.length<2)return;
    const fin=!!(b[0]&0x80),opcode=b[0]&15,control=opcode>=8;
    if((b[0]&0x70)||!(b[1]&0x80)||![0,1,2,8,9,10].includes(opcode))return closeWS(room,client,1002);
    let length=b[1]&127,offset=2;
    if(control&&(!fin||length>125))return closeWS(room,client,1002);
    if(length===126){
      if(b.length<4)return;
      length=b.readUInt16BE(2);offset=4;
      if(length<126)return closeWS(room,client,1002);
    }else if(length===127){
      if(b.length<10)return;
      const big=b.readBigUInt64BE(2);offset=10;
      if((big>>63n)||big<65536n)return closeWS(room,client,1002);
      if(big>BigInt(WS_MAX_MESSAGE))return closeWS(room,client,1009);
      length=Number(big);
    }
    if(!control){
      if((opcode===0&&!client.fragmentOpcode)||(opcode!==0&&client.fragmentOpcode))return closeWS(room,client,1002);
      if(length+client.fragmentBytes>WS_MAX_MESSAGE)return closeWS(room,client,1009);
    }
    if(b.length<offset+4+length)return;
    const mask=b.subarray(offset,offset+4);offset+=4;
    const payload=Buffer.from(b.subarray(offset,offset+length));
    for(let i=0;i<length;i++)payload[i]^=mask[i%4];
    client.buffer=b.subarray(offset+length);client.lastSeen=Date.now();
    if(opcode===8){
      if(length===1)return closeWS(room,client,1002);
      if(length>=2){
        const code=payload.readUInt16BE(0);
        if(!((code>=1000&&code<=1014&&![1004,1005,1006].includes(code))||(code>=3000&&code<=4999)))return closeWS(room,client,1002);
        try{utf8.decode(payload.subarray(2));}catch(error){return closeWS(room,client,1007);}
      }
      return cleanup(room,client,payload);
    }
    if(opcode===9){sendWS(room,client,payload,10);continue;}
    if(opcode===10)continue;
    const messageOpcode=opcode||client.fragmentOpcode;
    if(!fin){
      client.fragmentOpcode=messageOpcode;client.fragmentBytes+=length;
      if(length)client.fragments.push(payload);
      continue;
    }
    const message=client.fragmentOpcode?Buffer.concat([...client.fragments,payload],client.fragmentBytes+length):payload;
    client.fragmentOpcode=0;client.fragmentBytes=0;client.fragments=[];
    if(messageOpcode===1)handleWSMessage(room,client,message);
  }
}
function send(room,client,message){
  if(client.closed)return false;
  try{
    // A stalled reader must not accumulate unbounded snapshots in either stream.
    if(client.res.destroyed||client.res.writableLength>1024*1024||client.gzip?.writableLength>1024*1024){cleanup(room,client);return false;}
    if(client.gzip){client.gzip.write(message);client.gzip.flush(zlibConstants.Z_SYNC_FLUSH);}
    else client.res.write(message);
    return true;
  }catch(error){cleanup(room,client);return false;}
}
// Empty rooms pause their simulation, but expiration always uses wall time.
setInterval(()=>{
  for(const [code,room] of rooms){
    if(!room.clients.size){if(Date.now()-room.lastActive>600000)rooms.delete(code);continue;}
    simulate(room,1/30);
  }
},1000/30);
setInterval(()=>{
  for(const room of rooms.values())for(const client of room.clients.values()){
    if(room.p2pOn)continue;
    const state=snapshot(room,client);
    // WS reserves t for the message type; keep the snapshot clock as timestamp.
    const json=JSON.stringify(client.kind==='ws'?{...state,t:'state',timestamp:state.t,ts:state.t}:state);
    if(client.kind==='ws'?sendWS(room,client,Buffer.from(json)):send(room,client,`data: ${json}\n\n`)){
      room.byteSamples.push(Buffer.byteLength(json));
      if(room.byteSamples.length>120)room.byteSamples.shift();
      room.avgBytes=Math.round(room.byteSamples.reduce((n,b)=>n+b,0)/room.byteSamples.length);
    }
  }
},1000/20);
function reply(res,status,data){
  res.writeHead(status,{'Content-Type':'application/json'});res.end(JSON.stringify(data));
}
const finite=v=>typeof v==='number'&&Number.isFinite(v);
function applyInput(room,client,d){
  const now=Date.now();
  // ACK tracks received sequences even when the rate limiter skips an operation.
  if(finite(d.seq))client.seq=d.seq;
  client.received=client.received.filter(t=>now-t<1000);
  if(client.received.length<60){
    client.received.push(now);room.lastActive=now;
    const a=client.actor;
    const x=Object.hasOwn(d,'dirX')?d.dirX:d.x,y=Object.hasOwn(d,'dirY')?d.dirY:d.y;
    a.dx=finite(x)?clamp(x,-1,1):0;a.dy=finite(y)?clamp(y,-1,1):0;
    const length=Math.hypot(a.dx,a.dy);if(length>1){a.dx/=length;a.dy/=length;}
    if(length>.06){const n=Math.hypot(a.dx,a.dy);a.lastDir={x:a.dx/n,y:a.dy/n};}
    a.sporeHeld=d.eject===true;if(!a.sporeHeld)a.streak=0;
    try{appearance(a,d);}catch(error){/* Ignore malformed appearance fields. */}
    if(d.split===true)splitActor(room,a);
  }
}
function findClient(d){
  const id=d.id??d.clientId;
  for(const room of rooms.values()){
    if(typeof id==='string'){const client=room.clients.get(id);if(client)return {room,client};}
    if(typeof id==='number')for(const client of room.clients.values())if(client.actor.id===id)return {room,client};
  }
  return null;
}
const server=http.createServer((req,res)=>{
  const url=new URL(req.url,'http://x');
  res.setHeader('Access-Control-Allow-Origin','*');
  res.setHeader('Access-Control-Allow-Headers','Content-Type');
  if(req.method==='OPTIONS'){res.writeHead(204);return res.end();}
  if(url.pathname==='/health')return reply(res,200,{ok:true,tickHz:30,broadcastHz:20,
    clients:[...rooms.values()].reduce((n,r)=>n+r.clients.size,0),
    wsClients:[...rooms.values()].reduce((n,r)=>n+wsPeers(r).length,0),
    avgBytes:Math.round([...rooms.values()].reduce((n,r)=>n+r.avgBytes*r.clients.size,0)/
      ([...rooms.values()].reduce((n,r)=>n+r.clients.size,0)||1)),
    rooms:[...rooms.values()].map(r=>({code:r.code,humans:r.clients.size,bots:r.actors.filter(a=>a.isBot).length,
      tick:r.tick,clients:r.clients.size,avgBytes:r.avgBytes,hostId:r.hostId,p2pOn:r.p2pOn}))});
  if(url.pathname==='/events'&&req.method==='GET'){
    const code=(url.searchParams.get('room')||'').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,8)||'LOBBY';
    let room=rooms.get(code);
    if(!room&&rooms.size>=64)return reply(res,503,{ok:false,error:'room_limit'});
    if(room&&room.clients.size>=20)return reply(res,403,{ok:false,error:'room_full'});
    if(!room){room=makeRoom(code);rooms.set(code,room);}
    room.lastActive=Date.now();
    const actor=makeActor(room,'大肥鱼',PALETTE[0],false);
    appearance(actor,Object.fromEntries(url.searchParams));room.actors.push(actor);
    const client={id:randomUUID(),kind:'sse',res,actor,seq:0,received:[],closed:false,gzip:null,ping:null};
    // Parse q-values so gzip;q=0 keeps the stream uncompressed.
    const gzip=String(req.headers['accept-encoding']||'').split(',').some(part=>{
      const [encoding,...params]=part.trim().split(';');
      return encoding.toLowerCase()==='gzip'&&!params.some(p=>/^\s*q\s*=\s*0(?:\.0*)?\s*$/i.test(p));
    });
    res.writeHead(200,{'Content-Type':'text/event-stream','Cache-Control':'no-cache',Connection:'keep-alive',
      'X-Accel-Buffering':'no',Vary:'Accept-Encoding',...(gzip?{'Content-Encoding':'gzip'}:{})});
    room.clients.set(client.id,client);
    res.on('error',()=>cleanup(room,client));res.on('close',()=>cleanup(room,client));
    req.on('error',()=>cleanup(room,client));
    if(gzip){
      client.gzip=createGzip();client.gzip.on('error',()=>cleanup(room,client));
      // Write compressed chunks explicitly so every response write is guarded.
      client.gzip.on('data',chunk=>{
        try{if(res.destroyed||res.writableLength>1024*1024)cleanup(room,client);else res.write(chunk);}
        catch(error){cleanup(room,client);}
      });
    }
    send(room,client,`event: hello\ndata: ${JSON.stringify({clientId:client.id,room:code,selfId:actor.id,t:Date.now(),tick:room.tick})}\n\n`);
    if(!client.closed)client.ping=setInterval(()=>send(room,client,': ping\n\n'),15000);
    return;
  }
  if(url.pathname==='/input'&&req.method==='POST'){
    let size=0,chunks=[],tooLarge=false;
    req.on('error',()=>{});
    req.on('data',chunk=>{
      size+=chunk.length;
      if(size>4096){if(!tooLarge){tooLarge=true;chunks=[];reply(res,413,{ok:false});}return;}
      chunks.push(chunk);
    });
    req.on('end',()=>{
      if(tooLarge)return;
      let d;
      try{d=JSON.parse(Buffer.concat(chunks).toString('utf8'));}catch(error){return reply(res,400,{ok:false});}
      if(!d||typeof d!=='object'||Array.isArray(d))return reply(res,400,{ok:false});
      const found=findClient(d),seq=finite(d.seq)?d.seq:null;
      if(!found)return reply(res,404,{ok:false,ack:seq??0});
      const {room,client}=found;
      applyInput(room,client,d);
      const ack=client.seq;
      return reply(res,200,{ok:true,ack,seq:ack,t:Date.now()});
    });
    return;
  }
  res.writeHead(200,{'Content-Type':'text/html;charset=utf-8'});
  res.end('<!doctype html><meta charset=utf-8><title>球球星球联机服务器</title><body style="font-family:system-ui;background:#0b1826;color:#eafff6;padding:40px"><h1>🪐 球球星球联机服务器</h1><p>服务器运行中。在游戏开始界面填这个地址和房间码即可联机。</p></body>');
});
server.on('upgrade',(req,socket,head)=>{
  // Install an error handler before any handshake write.
  socket.on('error',()=>{});
  const reject=(status,error)=>{
    const body=JSON.stringify({ok:false,error});
    socket.end(`HTTP/1.1 ${status}\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`);
  };
  let url;
  try{url=new URL(req.url,'http://x');}catch(error){return reject('400 Bad Request','bad_url');}
  if(url.pathname!=='/ws')return reject('404 Not Found','not_found');
  const key=req.headers['sec-websocket-key'];
  if(typeof key!=='string'||!key.trim())return reject('400 Bad Request','missing_key');
  const code=(url.searchParams.get('room')||'').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,8)||'LOBBY';
  let room=rooms.get(code);
  if(!room&&rooms.size>=64)return reject('503 Service Unavailable','room_limit');
  if(room&&room.clients.size>=20)return reject('403 Forbidden','room_full');
  if(!room){room=makeRoom(code);rooms.set(code,room);}
  let id=url.searchParams.get('clientId');
  if(typeof id!=='string'||!/^[A-Za-z0-9_-]{1,64}$/.test(id)||room.clients.has(id)){
    do{id=randomUUID();}while(room.clients.has(id));
  }
  const actor=makeActor(room,'大肥鱼',PALETTE[0],false);
  appearance(actor,Object.fromEntries(url.searchParams));
  const client={id,kind:'ws',socket,actor,seq:0,received:[],closed:false,ping:null,
    lastSeen:Date.now(),buffer:Buffer.alloc(0),fragments:[],fragmentBytes:0,fragmentOpcode:0};
  socket.on('error',()=>cleanup(room,client));
  socket.on('end',()=>cleanup(room,client));socket.on('close',()=>cleanup(room,client));
  try{
    const accept=createHash('sha1').update(key+'258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
    socket.write(`HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ${accept}\r\n\r\n`);
    socket.setNoDelay(true);
    room.clients.set(id,client);room.actors.push(actor);room.lastActive=Date.now();
    if(room.hostId===null)room.hostId=id;
    if(!sendWS(room,client,{t:'welcome',clientId:id,hostId:room.hostId,isHost:room.hostId===id,
      peers:wsPeers(room),room:code,selfId:actor.id,timestamp:Date.now(),ts:Date.now(),tick:room.tick}))return;
    broadcastWS(room,{t:'peer-join',clientId:id,hostId:room.hostId,peers:wsPeers(room)},client);
    if(client.closed)return;
    client.ping=setInterval(()=>{
      if(Date.now()-client.lastSeen>45000)cleanup(room,client);
      else sendWS(room,client,Buffer.alloc(0),9);
    },15000);
    const receive=chunk=>{
      try{receiveWS(room,client,chunk);}catch(error){closeWS(room,client,1002);}
    };
    socket.on('data',receive);
    if(head.length)receive(head);
  }catch(error){cleanup(room,client);}
});
process.on('uncaughtException',error=>console.error('uncaughtException',error));
process.on('unhandledRejection',error=>console.error('unhandledRejection',error));
const port=+(process.env.PORT||8788);
server.listen(port,'0.0.0.0',()=>console.log('orbit-gobble multiplayer on',port));

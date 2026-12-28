// A measured ground ring and an explicitly schematic elevation. Local +Y follows the base bearing.
const Building22=(()=>{
 const turn=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
 const same=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])<.01;
 const area2=p=>p.reduce((s,a,i)=>s+turn([0,0],a,p[(i+1)%p.length]),0);
 function ears(p){
  const ix=p.map((_,i)=>i),tris=[];
  while(ix.length>3){
   const n=ix.length;
   let ok=false;
   for(let j=0;j<n;j++){
    const a=p[ix[(j+n-1)%n]],b=p[ix[j]],c=p[ix[(j+1)%n]];
    if(turn(a,b,c)<1e-8)continue;
    if(ix.some(i=>{const t=p[i];return t!==a&&t!==b&&t!==c&&turn(a,b,t)>=-1e-8&&turn(b,c,t)>=-1e-8&&turn(c,a,t)>=-1e-8}))continue;
    tris.push([a,b,c]);ix.splice(j,1);ok=true;break
   }
   if(!ok)return null
  }
  tris.push(ix.map(i=>p[i]));
  return tris
 }
 function plan(poly,bearing,details=[],profile=null){
  if(!Array.isArray(poly)||poly.length<4||poly.length>401||!Number.isFinite(bearing)||poly.some(a=>!Array.isArray(a)||a.length!==2||!a.every(Number.isFinite)))return null;
  const [lat,lng]=poly[0],R=Math.PI/180,c=Math.cos(R*bearing),s=Math.sin(R*bearing);
  if(poly.at(-1)[0]!==lat||poly.at(-1)[1]!==lng)return null;
  let p=[];
  for(const [y,x] of poly.slice(0,-1)){
   const e=111320*Math.cos(lat*R)*(x-lng),n=111320*(y-lat),v=[e*c-n*s,e*s+n*c];
   if(!p.length||!same(p.at(-1),v))p.push(v)
  }
  if(p.length&&same(p[0],p.at(-1)))p.pop();
  if(p.length<3)return null;
  p=p.filter((v,i,a)=>Math.abs(turn(a[(i+a.length-1)%a.length],v,a[(i+1)%a.length]))>1e-7);
  const area=Math.abs(area2(p))/2;
  if(p.length<3||area<8||area>200000)return null;
  if(area2(p)<0)p.reverse();
  const n=p.length;
  for(let i=0;i<n;i++)for(let j=i+2;j<n;j++){
   if(!i&&j===n-1)continue;
   const a=p[i],b=p[i+1],u=p[j],v=p[(j+1)%n];
   if(turn(a,b,u)*turn(a,b,v)<0&&turn(u,v,a)*turn(u,v,b)<0)return null
  }
  const mid=a=>(Math.min(...a)+Math.max(...a))/2,x=mid(p.map(v=>v[0])),y=mid(p.map(v=>v[1]));
  const scale=15/Math.max(...p.map(([a,b])=>Math.hypot(a-x,b-y)));
  p=p.map(([a,b])=>[(a-x)*scale,(b-y)*scale]);
  const triangles=ears(p);
  if(!triangles||triangles.some(t=>area2(t)<=0))return null;
  const parts=[];
  for(const [id,type,a,b,width] of details){
   if(!['m','d'].includes(type)||![a,b,width].every(Number.isFinite)||width<=0)continue;
   const e=111320*Math.cos(lat*R)*(b/1e7-lng),n=111320*(a/1e7-lat);
   const X=(e*c-n*s-x)*scale,Y=(e*s+n*c-y)*scale;
   if(Math.hypot(X,Y)>18)continue;
   if(type==='d'&&!triangles.some(([u,v,w])=>turn(u,v,[X,Y])>=0&&turn(v,w,[X,Y])>=0&&turn(w,u,[X,Y])>=0))continue;
   parts.push({id,type,x:X,y:Y,r:type==='m'?Math.min(.86,Math.max(.44,width*scale/10)):Math.min(8,width*scale/10)})
  }
  const total=profile?.h,rise=profile?.rise;
  const h=Number.isFinite(total)&&total>=3&&total<=75?total:null;
  const shape=profile?.shape;
  const roofHeight=Number.isFinite(rise)&&rise>=.4&&rise<=15&&(!h||h-rise>=3)?rise*scale:null;
  let pitch=null;
  // Use a ridge only on four-sided plans with near-orthogonal corners.
  const lengths=p.map(([x,y],i)=>Math.hypot(x-p[(i+1)%n][0],y-p[(i+1)%n][1]));
  if(['hipped','gabled'].includes(shape)&&n===4&&!parts.some(o=>o.type==='d')&&
   p.every((a,i)=>turn(a,p[(i+1)%4],p[(i+2)%4])>.96*lengths[i]*lengths[(i+1)%4])){
   const start=lengths.indexOf(Math.min(...lengths)),q=p.slice(start).concat(p.slice(0,start));
   const center=(a,b)=>a.map((x,i)=>(x+b[i])/2);
   const a=center(q[0],q[1]),b=center(q[2],q[3]),short=lengths[start];
   const ratio=shape==='gabled'?0:Math.min(.48,.5*short/Math.hypot(a[0]-b[0],a[1]-b[1]));
   const at=t=>a.map((x,i)=>x+t*(b[i]-x));
   pitch={shape,q,a:at(ratio),b:at(1-ratio),rise:Math.min(5,roofHeight||short*.22)}
  }
  return {p,triangles,area,scale,parts,pitch,h,profiled:!!profile,shape}
 }
 function mesh(plan,offset){
  const verts=[],faces=[],{p,triangles}=plan;
  const P=(v,z)=>{verts.push(v[0],v[1],z);return verts.length/3-1};
  const tri=(a,b,c,col)=>faces.push(a,b,c,col);
  const quad=(a,b,c,d,col)=>{tri(a,b,c,col);tri(a,c,d,col)};
  const surface=(z,col)=>triangles.forEach(([a,b,c])=>tri(P(a,z),P(b,z),P(c,z),col));
  const stone=0xeee8db,rim=0xfff9ec,bronze=0xc19b62,slate=0x434e60;
  const cap=Math.max(plan.pitch?.rise||0,...(plan.parts||[]).filter(o=>o.type==='d').map(o=>.9+.74*o.r));
  // Preserve the recorded overall height where it fits the illustrative camera.
  const height=plan.h?Math.max(3.8,Math.min(11,plan.h*plan.scale-.84-cap)):Math.max(4.4,Math.min(8.4,Math.sqrt(plan.area)*plan.scale*.36));
  function sides(z,top,col,windows=false){
   p.forEach((a,i)=>{
    const b=p[(i+1)%p.length],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy);
    const pt=(u,h,d=0)=>P([a[0]+(u*dx+d*dy)/l,a[1]+(u*dy-d*dx)/l],h);
    const panel=(u,v,h,H,d,t)=>quad(pt(u,h,d),pt(v,h,d),pt(v,H,d),pt(u,H,d),t);
    panel(0,l,z,top,0,col);
    if(!windows)return;
    const count=Math.min(12,Math.floor(l/1.75));
    for(let j=0;j<count;j++){
     const x=(j+.5)*l/count,w=.52,y=z+.62,h=top-.98;
     panel(x-w-.10,x+w+.10,y-.17,h,.026,0xb4ac9e);
     panel(x-w,x+w,y,h,.044,slate);
     for(let k=0;k<10;k++){
      const edge=(i,r)=>pt(x+r*Math.cos(Math.PI*i/10),h+r*1.28*Math.sin(Math.PI*i/10),.044);
      tri(pt(x,h,.044),edge(k,w),edge(k+1,w),slate);
      quad(edge(k,w),edge(k,w+.10),edge(k+1,w+.10),edge(k+1,w),0xb4ac9e)
     }
     panel(x-w+.085,x+w-.085,y+.06,h-.15,.055,(i+j)%4===0?0x958774:0x586678);
     panel(x-.035,x+.035,y,h+.23,.068,bronze);
     panel(x-w,x+w,h-.23,h-.16,.07,bronze);
     panel(x-w-.18,x+w+.18,y-.18,y-.07,.076,rim)
    }
   })
  }
  sides(.04,.42,slate);sides(.42,.67,stone);surface(.68,0x924039);
  // Clip parallel inlays to each triangle. With no reference, render a plain floor.
  function stripe(angle,step,width,z,col){
   const sn=Math.sin(angle),cs=Math.cos(angle),at=a=>a[0]*sn+a[1]*cs;
   for(const t of triangles){
    const values=t.map(at);
    for(let u=Math.ceil((Math.min(...values)-width)/step)*step;u<=Math.max(...values)+width;u+=step){
     let poly=t;
     for(const sign of [-1,1]){
      const next=[];
      poly.forEach((a,i)=>{
       const b=poly[(i+1)%poly.length],v=sign*(at(a)-u)-width,w=sign*(at(b)-u)-width;
       if(v<=0)next.push(a);
       if((v<=0)!==(w<=0))next.push(a.map((x,k)=>x+(b[k]-x)*v/(v-w)))
      });poly=next
     }
     if(poly.length>=3){
      const ids=poly.map(a=>P(a,z));
      for(let i=2;i<ids.length;i++)tri(ids[0],ids[i-1],ids[i],col)
     }
    }
   }
  }
  if(Number.isFinite(offset)){
   const a=offset*Math.PI/180;
   stripe(a,1.75,.135,.69,0x592736);stripe(a,1.75,.053,.709,0xecc890);
   stripe(a+Math.PI/2,1.06,.014,.70,0xbb6953)
  }
  sides(.67,1.03,0xc8bca7);
  const edge=(z,col,w)=>{
   for(const [i,a] of p.entries()){
    const b=p[(i+1)%p.length],dx=b[0]-a[0],dy=b[1]-a[1],q=w/Math.hypot(dx,dy);
    const inset=([x,y])=>[x-dy*q,y+dx*q];
    quad(P(a,z),P(b,z),P(inset(b),z),P(inset(a),z),col)
   }
  };
  edge(1.045,rim,.21);
  const cut=verts.length/3;
  sides(1.03,height,stone,true);sides(height,height+.16,bronze);sides(height+.16,height+.47,rim);
  // Only draw parts with OSM provenance. Ground positions are transformed with the same scale.
  const elements=plan.parts||[];
  function turned(x,y,profile,n=24){
   let prev;
   for(const [h,r,col] of profile){
    const next=[];
    for(let i=0;i<n;i++)next.push(P([x+r*Math.cos(i*2*Math.PI/n),y+r*Math.sin(i*2*Math.PI/n)],h));
    if(prev)for(let i=0;i<n;i++){
     const j=(i+1)%n;
     quad(prev[i],prev[j],next[j],next[i],col)
    }
    prev=next
   }
  }
  for(const {x,y,r,type} of elements)if(type==='m'){
   const h=height+7.4,w=r;
   turned(x,y,[[0,w*1.45,stone],[.9,w*1.45,stone],[1.7,w,bronze],[h-4.2,w,stone],[h-4.12,w*1.12,bronze],
    [h-3.98,w*1.18,stone],[h-3.88,w*1.42,rim],[h-3.75,w*1.42,stone],[h-3.6,w*1.7,rim],
    [h-3.48,w*1.8,bronze],[h-3.4,w*1.8,rim],[h-2.93,w*1.8,slate],[h-2.84,w*1.83,bronze],[h-2.82,w*.85,slate],[h-1,w*.85,rim],[h-.96,w*1.15,bronze],[h+2.6,.08,slate],[h+3.12,.02,bronze]],16);
   // Architectural relief, kept on the stationary side of the roof split.
   for(let j=0;j<16;j++){
    const angle=j*Math.PI/8,post=(a,z)=>P([x+w*1.82*Math.cos(angle+a),y+w*1.82*Math.sin(angle+a)],z);
    quad(post(-.052,h-3.4),post(.052,h-3.4),post(.052,h-2.92),post(-.052,h-2.92),rim)
   }
   turned(x,y,[[h+2.7,.02,bronze],[h+2.85,.14,bronze],[h+3.01,0,bronze]],12)
  }
  const lid=verts.length/3;
  sides(height+.47,height+.75,slate);surface(height+.76,0x637287);
  stripe(Math.PI/2,.94,.022,height+.79,0x8695a5);
  edge(height+.82,0xb7c2cb,.25);edge(height+.84,slate,.09);
  const crown=verts.length/3;
  if(plan.pitch){
   const {q,a,b,rise,shape}=plan.pitch,z=height+.86,apex=z+rise;
   const l=P(a,apex),r=P(b,apex),[s,t,u,v]=q.map(p=>P(p,z));
   const end=shape==='gabled'?stone:0x627388;
   tri(s,t,l,end);quad(t,u,r,l,0x536779);tri(u,v,r,end);quad(v,s,l,r,0x657c90);
   const lerp=(x,y,t)=>x.map((w,i)=>w+(y[i]-w)*t);
   for(const [i,j] of [[1,2],[0,3]])for(let k=1;k<16;k++){
    const strip=(x,y,d,h)=>P(lerp(x,y,(k+d)/16),h+.02);
    quad(strip(q[i],q[j],-.035,z),strip(q[i],q[j],.035,z),strip(a,b,.035,apex),strip(a,b,-.035,apex),0x95a4ac)
   }
  }
  for(const {x,y,r,type} of elements)if(type==='d'){
   const h=height+.8;
   const profile=[[h,r,stone],[h+.7,r,rim],[h+.75,r*1.06,bronze],[h+.88,r*1.06,slate]];
   for(let j=0;j<=12;j++){
    const a=Math.PI*j/24;
    profile.push([h+.9+r*.74*Math.sin(a),r*Math.cos(a),j===0?bronze:0x617789])
   }
   const z=h+.9+r*.74;
   turned(x,y,profile,40);
   // A schematic clerestory around the drum, with a recessed arch and sill.
   if(r>=1.6)for(let k=0;k<40;k+=r>4?2:4){
    const a=k*Math.PI/20,w=Math.min(.05,.20/r);
    const at=(d,z)=>P([x+(r+.012)*Math.cos(a+w*d),y+(r+.012)*Math.sin(a+w*d)],h+z);
    quad(at(-1,.14),at(1,.14),at(1,.47),at(-1,.47),0x384557);
    tri(at(-1,.47),at(1,.47),at(0,.60),0x384557);
    quad(at(-1.2,.1),at(1.2,.1),at(1.2,.14),at(-1.2,.14),bronze)
   }
   // Lead seams share the roof lift. Small secondary caps keep the lighter mesh.
   if(r>1.1)for(let k=0;k<40;k+=r>3?2:4){
    let last;
    for(let j=0;j<12;j++){
     const a=Math.PI*j/24,R=r*Math.cos(a)+.015,t=k*Math.PI/20;
     const pair=[-.015,.015].map(d=>P([x+R*Math.cos(t+d),y+R*Math.sin(t+d)],h+.915+r*.74*Math.sin(a)));
     if(last)quad(last[0],last[1],pair[1],pair[0],0x93a5b3);
     last=pair
    }
   }
   turned(x,y,[[z,.27,bronze],[z+.14,.28,bronze],[z+.32,.08,bronze],[z+.6,.16,bronze],[z+.96,.01,bronze]],12)
  }
  const lifted=new Uint8Array(verts.length/3);lifted.fill(1,cut);lifted.fill(2,lid);lifted.fill(3,crown);
  return {v:new Float32Array(verts),f:new Uint32Array(faces),lifted,Y:0,auto:true}
 }
 return {mesh,plan}
})();
if(typeof module!=='undefined')module.exports=Building22;

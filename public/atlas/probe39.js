// Two light heads over the same frozen DINOv2 tokens. No bearing output.
const Probe39=(()=>{
 function measure(z,h){
  if(![576*384,577*384].includes(z.length)||h.n.length!==385||h.r.length!==1153)throw Error('V39 dimensions');
  const offset=z.length-576*384,grid=new Float64Array(576);
  let row=h.r[1152];
  for(let i=0;i<576;i++){
   let n=0,p=0,t=0;
   const start=offset+i*384,k=i<384?-1:i<480?0:384;
   for(let j=0;j<384;j++){
    const a=z[start+j];n+=a*a;p+=a*h.n[j];
    t+=a*(h.r[j+768]*.45/576+(k<0?0:h.r[k+j]/96))
   }
   n=Math.sqrt(n);
   if(!Number.isFinite(n)||!n)throw Error('V39 tokens');
   grid[i]=h.n[384]+p/n;row+=t/n
  }
  let peak=-Infinity,id;
  for(let i=25;i<551;i++){
   if(i%24===0||i%24===23)continue;
   const v=(grid[i]*4+grid[i-24]*1.5+grid[i+24]*1.5+.5*(grid[i-1]+grid[i+1]))/8;
   if(v>peak){peak=v;id=i}
  }
  if(!Number.isFinite(peak+row))throw Error('V39 score');
  return {x:(id%24+.5)/24,y:((id/24|0)+.5)/24,n:+peak.toFixed(5),r:+row.toFixed(5)}
 }
 function perspective(lines){
  if(lines.length<2)return false;
  for(const [i,a] of lines.entries())for(const b of lines.slice(i+1)){
   const l=Math.max(a[0],b[0]),r=Math.min(a[2],b[2]);
   if(r-l<.47)continue;
   const y=(v,x)=>v[1]+(x-v[0])*(v[3]-v[1])/(v[2]-v[0]);
   const g=x=>y(a,x)-y(b,x),p=g(l),q=g(r);
   if(p*q>0&&Math.min(Math.abs(p),Math.abs(q))>.018&&Math.max(Math.abs(p),Math.abs(q))<.34&&Math.abs(Math.log(p/q))<1.15&&Math.min(y(a,.5),y(b,.5))>.54)return true
  }
  return false
 }
 // Median colour change along a proposed line versus changes either side.
 function contrast(pixels,l){
  const stride=pixels.length/(336*336);
  if(stride!==3&&stride!==4)throw Error('V39 image');
  const [x,y,u,v]=l;
  if(u-x<.3)return 0;
  const sample=delta=>{
   const a=[];
   for(let i=0;i<48;i++){
    const t=(i+.5)/48,xx=Math.round(335*(x+t*(u-x))),yy=Math.round(335*(y+t*(v-y)))+delta;
    if(yy<4||yy>=332)continue;
    const k=(yy*336+xx)*stride,d=336*stride;
    let diff=0;
    for(let c=0;c<3;c++){
     const j=k+c;
     diff+=Math.abs(pixels[j-2*d]+pixels[j-3*d]-pixels[j+2*d]-pixels[j+3*d])/6
    }
    a.push(Math.min(50,diff))
   }
   if(a.length<24)return 0;
   a.sort((p,q)=>p-q);
   return a[Math.floor(a.length*.42)]
  };
  const edge=Math.max(...[-2,-1,0,1,2].map(sample));
  const background=(sample(-8)+sample(8))*.5;
  return +(edge-.55*background).toFixed(2)
 }
 function decide(q,e,floor,pixels){
  if(floor?.length!==576||!['x','y','r','n'].every(k=>Number.isFinite(e[k])))throw Error('V39 features');
  let bottom=0;
  for(let i=528;i<576;i++)if(floor[i]>2)bottom++;
  let lines=q.lines,row='keep',x=q.x,y=q.peakY;
  if(lines.length===1&&(bottom<16||e.r<0)||
     q.action38?.row&&(bottom<16||e.r<-.65||!perspective(lines)||lines.some(l=>contrast(pixels,l)<3))){
   lines=[];row='hold'
  }else if(!lines.length&&q.x!=null&&e.n>.5&&e.r> -1&&bottom>=20&&
      perspective(q.suggestions23)&&q.suggestions23.every(l=>contrast(pixels,l)>10)){
   lines=q.suggestions23;row='recover'
  }
  const projected=review(q,e);
  if(projected.niche==='recover'){x=projected.x;y=projected.y}
  if(projected.niche==='hold')x=null;
  return {...q,lines,x,peakY:y,reviewX:x==null?q.reviewX:null,action39:{row,niche:projected.niche}}
 }
 function review(q,e){
  let x=null,y=null,niche='keep';
  const agree=Math.abs(e.x-q.spatial27)<.10&&Math.abs(e.y-q.peakY)<.125;
  const detail=e.n>=.45&&q.score23>=.4;
  const hall=e.n>=.38&&q.context16>=2&&q.score15>=2.5&&(q.score23>=.5||e.r>=2);
  if(q.x==null&&q.action38?.niche!=='hold'&&q.scene27>=1.5&&q.action25!=='door'&&
    q.method17!=='sky'&&agree&&(detail||hall)){
   x=(e.x+q.spatial27)*.5;y=e.y;niche='recover'
  }else if(q.x!=null&&e.n<.25&&Math.abs(e.x-q.x)>.12)niche='hold';
  return {niche,x,y}
 }
 // Release gate: the row challenger regressed on held-out photos.
 function release(q,trial){
  return {...trial,lines:q.lines,action39:{niche:trial.action39.niche,row:'v38'}}
 }
 function view(o){
  if(!o.v39)return o;
  const q=o.probe16,{niche,x,y}=o.v39;
  if(o.detector!==27||!q||!['hold','keep','recover'].includes(niche)||
     (niche==='recover'?(q.x!=null||![x,y].every(v=>Number.isFinite(v)&&v>=0&&v<=1)):x!==null||y!==null))throw Error('V39 review');
  const next=niche==='hold'?null:niche==='recover'?x:q.x;
  return {...o,pixels:Number(q.lines.length>0)+2*Number(next!=null),probe16:{...q,x:next,
   peakY:y??q.peakY,reviewX:next!=null?null:q.reviewX,action39:{niche,row:'v38'}}}
 }
 return {measure,perspective,contrast,decide,review,release,view}
})();
if(typeof module==='object')module.exports=Probe39;

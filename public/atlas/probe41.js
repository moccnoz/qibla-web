// One additional crop only when two independently trained spatial heads agree.
// A review hint must not populate q.x, the bearing, or the approved photo set.
const Probe41=(()=>{
 function focus(q,local,peak){
  if(q.x!=null||q.action25==='door'||q.method17==='sky'||q.scene27<1.5||
   q.action38?.niche==='hold'||q.action39?.niche==='hold')return null;
  const wide=local.local>=.8&&local.width>=5&&local.height>=7&&peak.n>=.4&&q.score15>=2;
  const small=q.score23>=.35&&q.score15>=.8&&peak.n>=.25&&local.local>=.38;
  if(!wide&&!small||Math.abs(local.x-peak.x)>.12||Math.abs(local.y-peak.y)>.2||Math.abs(peak.x-q.spatial27)>.15)return null;
  const w=wide?.75:.42,h=wide?.8:.50;
  const x=(local.x+peak.x)*.5,y=(local.y+peak.y)*.5;
  if(![x,y].every(n=>n>=0&&n<=1))return null;
  return {left:Math.max(0,Math.min(1-w,x-w*.5)),top:Math.max(0,Math.min(1-h,y-h*.5)),w,h,x,y,kind:wide?'partial':'small'}
 }
 function describe(z,P,A,M,head,scene,niche,h39){
  if(z.length===576*384){const full=new Float32Array(577*384);full.set(z,384);z=full}
  const [x,y,score]=P.locate(z,{...head,threshold:-Infinity}),local=A.evidence(z,scene,niche),e=M.measure(z,h39);
  return {x,y,score,local,e}
 }
 function review(b,c){
  const {x,score,local:l,e}=c;
  // A pillar or doorway can grab a spatial peak. Require two heads to
  // agree on both coordinates, then map the median back to the full photo.
  const median=(a,b,c)=>[a,b,c].sort((m,n)=>m-n)[1];
  const u=b.left+b.w*median(l.x,e.x,x),v=b.top+b.h*median(l.y,e.y,c.y);
  if(![u,v,x,c.y,l.x,l.y,e.x,e.y,l.indoor,b.x,b.y,score,l.local,e.n].every(Number.isFinite)||Math.abs(u-b.x)>.07||Math.abs(v-b.y)>.16||
    Math.abs(c.y-e.y)>.10||Math.abs(x-e.x)>.1||score<2||e.n<.42||l.local<.65||l.indoor<1.5)return null;
  return {kind:b.kind,x:+u.toFixed(4),y:+v.toFixed(4)}
 }
 return {focus,review,describe}
})();
if(typeof module==='object')module.exports=Probe41;

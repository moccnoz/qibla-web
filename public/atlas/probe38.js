// Inference postprocessor. It never emits a bearing or a verified record.
const Probe38=(()=>{
 const unit=x=>Number.isFinite(x)&&x>=0&&x<=1;
 function rowPair(q,floor){
  if(q.lines.length||!q.rows24||q.scene27<2||!floor||floor.length!==576)return false;
  const pair=q.suggestions23;
  if(pair.length!==2)return false;
  const [a,b]=pair.map(([x,y,u,v])=>({x,u,m:(v-y)/(u-x),c:y-x*(v-y)/(u-x)}));
  const left=Math.max(a.x,b.x),right=Math.min(a.u,b.u);
  const gap=x=>a.c-b.c+x*(a.m-b.m);
  // Check both ends of the shared span, so intersecting edges cannot vote.
  if(right-left<.55||Math.abs(a.m-b.m)>.075||gap(left)*gap(right)<=0||
     Math.abs(gap(.5))<.034||Math.abs(gap(.5))>.27)return false;
  for(const line of [a,b]){
   if(Math.abs(line.m)>.24||line.c+.5*line.m<.61)return false;
   let support=0;
   for(let i=0;i<24;i++){
    const x=left+(right-left)*(i+.5)/24,y=line.c+line.m*x;
    const k=Math.floor(24*y)*24+Math.floor(24*x);
    if(floor[k]>1.25&&Math.max(floor[k-24]??0,floor[k+24]??0)>.7)support++
   }
   if(support<15)return false
  }
  return true
 }
 function signals(q,e,floor){
  const row=rowPair(q,floor);
  // Competing door evidence or weak small indoor details warrant abstention.
  const sparse=q.x!=null&&q.action27==='stable'&&q.action24==='spatial'&&q.context16<1.7&&e.height<4&&e.local<.75&&!q.lines.length;
  const aligned=Math.abs(q.spatial27-e.x)<.09&&Math.abs(e.y-q.peakY)<.18;
  const close=q.method17==='review'&&e.height>=8&&e.width>=5&&e.local>=.9&&q.score15>=1.8&&q.context16>.8;
  const side=(e.x<.22||e.x>.78)&&e.height>=5&&e.width>=4&&e.local>=.67&&q.context16>=2.5&&q.score15>=.9&&q.lines.length>0;
  const recover=q.x==null&&q.scene27>=2.5&&q.action25!=='door'&&q.method17!=='sky'&&q.score23>=.2&&aligned&&(close||side);
  return {row,niche:sparse?'hold':recover?'recover':'keep',x:recover?+((q.spatial27+e.x)*.5).toFixed(5):null}
 }
 function resolve(q,v){
  if(!v||typeof v.row!=='boolean'||!['hold','keep','recover'].includes(v.niche)||
    (v.niche==='recover'?!unit(v.x)||q.x!=null:v.x!==null)||
    (v.row&&(!q.rows24||q.lines.length||q.suggestions23?.length!==2||
     !q.suggestions23.every(a=>a.length===4&&a.every(unit)))))throw Error('Invalid review cues');
  return {...q,lines:v.row?q.suggestions23:q.lines,x:v.niche==='hold'?null:v.niche==='recover'?v.x:q.x,action38:v}
 }
 function view(o){
  if(!o.v38)return o;
  const q=resolve(o.probe16,o.v38);
  return {...o,probe16:q,pixels:Number(q.lines.length>0)+2*Number(q.x!=null)}
 }
 return {signals,resolve,view}
})();
if(typeof module==='object')module.exports=Probe38;

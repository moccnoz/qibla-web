// Resolve both detail windows in the original image, before any 336px resizing.
const Probe24=(()=>{
 const sizes=[[.48,.56],[.26,.32]],round=v=>+v.toFixed(5);
 function box([x,y],level){
  const [w,h]=sizes[level];
  return [Math.max(0,Math.min(1-w,x-w/2)),Math.max(0,Math.min(1-h,y-h/2)),w,h]
 }
 function measure(tokens,origin,level,[P,C,M],[head,context,spatial]){
  const p=P.locate(tokens,{...head,threshold:-Infinity});
  const c=C.measure(tokens,context,p,[]).context,z=M.measure(tokens,spatial,context.carpet);
  const [a,b,w,h]=box(origin,level);
  return [a+p[0]*w,b+p[1]*h,p[2],c,a+z.x*w,b+z.y*h,z.score].map(round)
 }
 function needs(q,[x,y,s],light){
  return q.x==null&&q.action23!=='hold'&&q.method17!=='sky'&&light?.sky<.8&&s>=0&&x>0&&x<1&&y>.12&&y<.92
 }
 // Do not suggest a pair if the two edges may belong to the same clipped border.
 function bands(lines){
  if(lines?.length!==2||lines.some(([x,,u])=>u-x<.5))return false;
  const [a,b]=lines.map(([x,y,u,v])=>y+(.5-x)*(v-y)/(u-x));
  return Math.abs(a-b)>1/24||Math.max(a,b)<23/24
 }
 function decide(q,peak,spatial,light,views){
  const base={...q,rows24:bands(q.suggestions23),action24:'stable',views24:[]};
  if(!needs(q,peak,light))return base;
  if(views.length!==2||!views.every(v=>v.length===7&&v.every(Number.isFinite)&&[0,1,4,5].every(i=>v[i]>=0&&v[i]<=1)))throw Error('invalid detail');
  const [x,y,s]=peak,[a,b]=views;
  const aligned=views.every(v=>Math.abs(v[0]-x)<=.07&&Math.abs(v[1]-y)<=.16&&Math.abs(v[4]-v[0])<=.065&&Math.abs(v[5]-v[1])<=.18)
   &&Math.abs(a[0]-b[0])<=.045&&Math.abs(a[4]-b[4])<=.055;
  const close=views.every(v=>v[2]>=2&&v[3]>=2.25&&v[6]>=1);
  const wide=spatial.score>=2&&Math.abs(spatial.x-x)<=.07&&Math.abs(spatial.y-y)<=.08&&s>=1.5&&
   views.every(v=>v[6]>=2)&&Math.max(a[6],b[6])>=4&&Math.max(a[2],b[2])>=1.5;
  base.views24=views;
  if(!aligned||!(close||wide))return {...base,action24:'abstain'};
  const mid=[x,a[0],b[0],a[4],b[4]].sort((i,j)=>i-j)[2];
  return {...base,action24:close?'detail':'spatial',x:round(mid),reviewX:null}
 }
 return {box,measure,needs,decide,bands}
})();
if(typeof module==='object')module.exports=Probe24;

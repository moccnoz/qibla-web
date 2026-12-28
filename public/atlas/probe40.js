// Cue quality only. Compare carpet evidence between converging lines in the image plane.
const Probe40=(()=>{
 function inspect(q,floor,pixels,model){
  if(floor?.length!==576||!Array.isArray(q.lines))throw Error('V40 features');
  if(!q.lines.length)return {state:'none'};
  if(q.lines.length<2)return {state:'single'};
  const contrasts=q.lines.map(l=>model.contrast(pixels,l));
  let best=null;
  for(const [i,a] of q.lines.entries())for(let j=i+1;j<q.lines.length;j++){
   const b=q.lines[j];
   if(!model.perspective([a,b]))continue;
   const left=Math.max(a[0],b[0]),right=Math.min(a[2],b[2]);
   const y=(v,x)=>v[1]+(x-v[0])*(v[3]-v[1])/(v[2]-v[0]);
   let n=0;
   for(let k=0;k<24;k++){
    const x=left+(right-left)*(k+.5)/24;
    let votes=0;
    for(const w of [.25,.5,.75]){
     const r=Math.min(23,Math.floor(24*(w*y(a,x)+(1-w)*y(b,x))));
     if(floor[24*r+Math.floor(24*x)]>1.25)votes++
    }
    if(votes>=2)n++
   }
   const edge=Math.min(contrasts[i],contrasts[j]);
   const score=Math.min(n/16,edge/5);
   if(!best||score>best.score)best={score,n,edge}
  }
  if(!best)return {state:'geometry'};
  return {state:best.n<16?'floor':best.edge<5?'pattern':'pair',support:best.n,contrast:best.edge}
 }
 function assess(q,floor,pixels,model){
  const v=inspect(q,floor,pixels,model);
  if(v.state==='none'&&motif(pixels)>=.90)return {state:'motif',check:true};
  // Keep the original lines for manual inspection, including oblique photos.
  const check=v.state==='single'||v.support<16&&v.contrast<12||
    q.lines.length===2&&q.score23< -5;
  return {...v,check}
 }
 // Horizontal repetition across carpet motifs (no mapping from pixels to a bearing).
 function motif(pixels){
  const stride=pixels.length/(336*336);
  if(stride!==3&&stride!==4)throw Error('V40 image');
  const v=new Float64Array(168);
  for(let y=18;y<318;y+=3)for(let x=2;x<334;x+=2){
   const i=(336*y+x)*stride;
   for(let c=0;c<3;c++)v[x/2]+=Math.min(64,Math.abs(pixels[i+c-2*stride]-pixels[i+c+2*stride]))/300
  }
  const a=v.map((x,i)=>(x+(v[i-1]||0)+(v[i+1]||0))/3);
  let peak=0;
  for(let lag=28;lag<=84;lag++){
   let xy=0,xx=0,yy=0,x=0,y=0,n=0;
   for(let i=3;i<165-lag;i++){
    const u=a[i],w=a[i+lag];xy+=u*w;xx+=u*u;yy+=w*w;x+=u;y+=w;n++
   }
   const sx=xx-x*x/n,sy=yy-y*y/n;
   if(Math.min(sx,sy)>n*4)peak=Math.max(peak,(xy-x*y/n)/Math.sqrt(sx*sy))
  }
  return +peak.toFixed(3)
 }
 return {inspect,assess,motif}
})();
if(typeof module==='object')module.exports=Probe40;

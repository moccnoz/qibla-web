// Two views of the same photograph never count as independent sources.
const Probe17=(()=>{
 const origin=v=>Math.min(112,Math.max(0,Math.floor(336*v)-112));
 function measure(first,second,tokens,head,verifier,q,index){
  const [x,y,s]=first.locate(tokens,{...head,threshold:-Infinity});
  const {context}=second.measure(tokens,verifier,[x,y,s],[]);
  const back=(v,anchor)=>index===0?+((origin(anchor)+224*v)/336).toFixed(5):v;
  return [back(x,q.reviewX),back(y,q.peakY),s,context]
 }
 function lighting(rgb){
  const step=rgb.length/(336*336);
  if(step!==3&&step!==4)throw Error('missing frame');
  let dark=0,sky=0;
  for(let y=0;y<336;y+=2)for(let x=0;x<336;x+=2){
   const i=(336*y+x)*step,r=rgb[i],g=rgb[i+1],b=rgb[i+2];
   if(.3*r+.58*g+.12*b<65)dark++;
   if(y>=64||Math.min(r,g,b)<118||b+10<r||g+12<r)continue;
   const j=i+step,k=i+336*step;
   if(Math.abs(g-rgb[j+1])+Math.abs(g-rgb[k+1])<=8)sky++
  }
  return {sky:+(sky/(168*32)).toFixed(4),shadow:+(dark/(168*168)).toFixed(4)}
 }
 function decide(q,views,light,x13){
  if(q.reviewX==null){
   if(q.x!=null&&light.sky>=.80)return {...q,views17:[],method17:'sky',light17:light,x:null,reviewX:q.x};
   return {...q,views17:[]}
  }
  if(views.length!==2||views.some(row=>row.length!==4||!row.every(Number.isFinite)))throw Error('missing views');
  const hit=views.map(([x,y,s,c])=>s>=2&&c>=2.25&&Math.abs(q.reviewX-x)<=.08&&Math.abs(q.peakY-y)<=.20);
  const stable=views.every(([x,y,s])=>s>=2&&Math.abs(q.reviewX-x)<=.08&&Math.abs(q.peakY-y)<=.20);
  // Permit a close-up only with additional geometric support from the legacy detector.
  const close=x13!=null&&Math.abs(q.reviewX-x13)<=.08&&q.score15>=4&&views.every(([, ,s,c])=>s>=3&&c>0);
  const strong=q.score15>=4&&hit.some(Boolean);
  const dim=light.shadow>=.4&&hit.every(Boolean);
  const accepted=light.sky<.80&&stable&&q.context16>=1&&(strong||dim||close);
  const method17=light.sky>=.80?'sky':!accepted?'review':strong?'crop':dim?'light':'detail';
  return {...q,views17:views,light17:light,method17,x:accepted?q.reviewX:null,reviewX:accepted?null:q.reviewX}
 }
 function fromBytes(first,second,bytes,head,verifier,q){
  const n=576*384*4,offset=336*336*3;
  if(bytes.byteLength!==offset+2*n)throw Error('unexpected length');
  const light=lighting(bytes.subarray(0,offset));
  const views=[0,1].map(i=>{
   const f=new Float32Array(577*384);
   new Uint8Array(f.buffer,384*4).set(bytes.subarray(offset+i*n,offset+(i+1)*n));
   return measure(first,second,f,head,verifier,q,i)
  });
  return {light,views}
 }
 return {origin,measure,lighting,decide,fromBytes}
})();
if(typeof module==='object')module.exports=Probe17;

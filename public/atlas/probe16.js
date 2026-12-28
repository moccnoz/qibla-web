const Probe16=(()=>{
 const clamp=i=>Math.min(23,Math.max(0,i));
 function measure(features,model,peak,rows){
  if(features.length!==577*384||model.context.w.length!==1536||model.carpet.w.length!==384)throw Error('bad token shape');
  const z=new Float32Array(576*384),floor=new Float64Array(576);
  for(let i=0;i<576;i++){
   const j=i*384;
   let length=0,dot=0;
   for(let k=0;k<384;k++)length+=features[j+384+k]**2;
   if(!Number.isFinite(length)||!length)throw Error('invalid token');
   length=Math.sqrt(length);
   for(let k=0;k<384;k++){
    z[j+k]=features[j+384+k]/length;
    dot+=z[j+k]*model.carpet.w[k]
   }
   floor[i]=dot+model.carpet.b
  }
  function pool(x,y,r,channel){
   let sum=0,n=0;
   for(let v=clamp(y-r);v<=clamp(y+r);v++)for(let u=clamp(x-r);u<=clamp(x+r);u++){
    const start=(v*24+u)*384;
    for(let d=0;d<384;d++)sum+=z[start+d]*model.context.w[channel*384+d];
    n++
   }
   return sum/n
  }
  const x=clamp(Math.floor(24*peak[0])),y=clamp(Math.floor(24*peak[1]));
  const context=model.context.b+pool(x,y,1,0)+pool(x,y,4,1)+pool(x,clamp(y-4),2,2)+pool(x,clamp(y+4),2,3);
  // Each segment must have local carpet support. Sample on both sides of the line.
  const support=rows.map(([a,b,c,d])=>{
   const votes=[];
   for(let k=0;k<24;k++){
    const t=(k+.5)/24,u=clamp(Math.floor(24*(a+t*(c-a)))),v=clamp(Math.floor(24*(b+t*(d-b))));
    votes.push(Math.max(floor[24*v+u],floor[24*clamp(v+1)+u],floor[24*clamp(v-1)+u]))
   }
   votes.sort((a,b)=>a-b);
   return +votes[14].toFixed(4)
  });
  return {context:+context.toFixed(4),support}
 }
 function decide([x,y,score],{context,support},x14){
  const agrees=x14!=null&&Math.abs(x14-x)<=.12;
  const accepted=score>=2&&context>=(agrees?1.5:2.25);
  const keep=support.map(s=>s>=.5);
  return {x:accepted?x:null,reviewX:!accepted&&score>=2?x:null,peakY:y,score15:score,context16:context,keep}
 }
 function apply(r,result){
  const {keep,...meta}=result;
  return {...r,...meta,x14:r.x,angle:null,rows:result.lines||r.rows.filter((_,i)=>keep[i]),features11:r.features11.filter(f=>f.type!=='m')}
 }
 return {measure,decide,apply}
})();
if(typeof module==='object')module.exports=Probe16;

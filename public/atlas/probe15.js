// DINOv2-S/14. Keep the class token out of the spatial map.
const Probe15=(()=>{
 function locate(features,head){
  if(features.length!==577*384||head.w.length!==384)throw Error('DINO shape');
  const map=new Float64Array(576),response=new Float64Array(576);
  for(let i=0;i<576;i++){
   let dot=0,length=0;
   for(let d=0;d<384;d++){
    const v=features[(i+1)*384+d];dot+=v*head.w[d];length+=v*v
   }
   map[i]=dot/Math.sqrt(length)+head.b;
   if(!Number.isFinite(map[i]))throw Error('invalid token')
  }
  let peak=0;
  for(let i=0;i<576;i++){
   response[i]=.5*map[i]+.25*map[i<24?i:i-24]+.25*map[i>=552?i:i+24];
   if(response[i]>response[peak])peak=i
  }
  let sum=0,x=0;
  for(let i=0;i<576;i++){
   const gap=response[peak]-response[i];
   if(gap>3||Math.abs(i%24-peak%24)>7)continue;
   const w=Math.exp(-.55*gap);sum+=w;x+=w*(i%24+.5)/24
  }
  const score=+response[peak].toFixed(5);
  return [score>=head.threshold?+(x/sum).toFixed(5):null,+((Math.floor(peak/24)+.5)/24).toFixed(5),score]
 }
 function apply(r,[x,peakY,score]){
  return {...r,x14:r.x,x,peakY,score15:score,features11:r.features11.filter(f=>f.type!=='m')}
 }
 return {locate,apply}
})();
if(typeof module==='object')module.exports=Probe15;

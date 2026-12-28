// The dial is a north-up diagram centered on the selected record. Its scale is
// independent of map zoom. Never synthesize a footprint from an axis or a bbox.
const Footprint66=(()=>{
 const paths=new WeakMap();
 function parse(path){
  if(typeof path!=='string'||path.length>48000||!/^M[-0-9., ]+Z$/.test(path))return null;
  const pts=path.slice(1,-1).trim().split(/ +/).map(t=>t.split(',').map(x=>x===''?NaN:Number(x)));
  if(pts.length<3||pts.length>1600)return null;
  let radius=0,area=0;
  for(let i=0;i<pts.length;i++){
   const [x,y]=pts[i],b=pts[(i+1)%pts.length];
   if(pts[i].length!==2||!Number.isFinite(x)||!Number.isFinite(y))return null;
   radius=Math.max(radius,Math.hypot(x,y));area+=x*b[1]-y*b[0]
  }
  if(radius<1||radius>100||Math.abs(area)<1)return null;
  return {path,radius}
 }
 function model(p){
  if(p.aux||p.city||p.unknown||!p.outline||p.tags?.['tower:type']==='minaret')return null;
  const found=paths.get(p);
  if(found?.path===p.outline)return found.shape;
  const shape=parse(p.outline);paths.set(p,{path:p.outline,shape});return shape
 }
 function svg(shape,r){
  if(!shape)return '';
  const scale=(r*(r<85 ? .65 : .70)/shape.radius).toFixed(5);
  return '<g class="building66"><path vector-effect="non-scaling-stroke" transform="scale('+scale+')" d="'+shape.path+'" stroke-linejoin="round" fill="currentColor" fill-opacity=".165" stroke="currentColor" stroke-width="'+(r<85?1.55:2)+'"/></g>'
 }
 return {model,svg}
})();
if(typeof module==='object')module.exports=Footprint66;

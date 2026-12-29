// All coordinates stay in the image plane. Additional partial-floor cues
// deliberately have no architectural references for solving a bearing.
const Scale75=(()=>{
 function refine(V,R,im,pred,model,view){
  const gate=V.dot(im.floor,model.floor);
  const {bands,fg,mid}=view||R.analyse(im,V.geometry(im));
  const first=bands[0];
  if(!first)return pred;
  const withRows=(method75,rows)=>({...pred,rows,refs:[],method75});
  if(pred.rows.length){
   // Reject conflicting gradients when the floor detector itself is weak.
   // Architectural edges converging from opposite sides can mimic stripes.
   if(gate<.2&&pred.rows.length>=2){
    const angles=bands.map(b=>b.slope);
    if(Math.max(...angles)-Math.min(...angles)>7)return withRows('conflict',[])
   }
   // A near-horizontal series in a weak scene needs support across the lower
   // field, not just three adjacent contours of the same distant object.
   if(gate<0&&pred.method13==='repeat'&&Math.abs(first.slope)<3&&
      Math.max(...bands.map(b=>b.base))-Math.min(...bands.map(b=>b.base))<.1)
    return withRows('cluster',[]);
   return pred
  }
  if(fg.glare>.12||fg.sat<14||fg.shadow>.9)return pred;
  // A narrow strip of floor below an occluding crowd. Require two consistent
  // near edges and a distinct change in colour and gradient at floor level.
  if(fg.ratio>1.4&&fg.sat>1.35*mid.sat&&fg.x<mid.x&&fg.shadow>.2){
   const edge=bands.filter(b=>b.base>.9&&b.peak>.55&&b.span>=7&&Math.abs(b.slope)<5).sort((a,b)=>b.peak-a.peak);
   if(edge.length>=2&&edge[0].peak>=.75&&Math.abs(edge[0].slope-edge[1].slope)<2)
    return withRows('edge',edge.map(b=>b.line))
  }
  // In a portrait view framed by a doorway, require the same distinct bands
  // both on the full frame and in the central half before accepting a crop.
  const {w,h}=im;
  if(w>=h||bands.length<2||Math.abs(first.slope)<8||first.span>9)return pred;
  const left=Math.floor(w/4),width=Math.floor(w/2);
  const cut=a=>{
   const b=new Float32Array(h*width);
   for(let j=0;j<h;j++)b.set(a.subarray(j*w+left,j*w+left+width),j*width);
   return b
  };
  const strip={w:width,h,g:cut(im.g),s:cut(im.s),floor:[]};
  const local=R.analyse(strip,V.geometry(strip)).bands;
  const found=[];
  for(const b of local){
   if(b.peak<.65||b.span<7||Math.abs(b.slope-first.slope)>5)continue;
   if(!bands.some(f=>f.span>=5&&Math.abs(b.slope-f.slope)<3&&Math.abs(b.base-f.base)<.025))continue;
   if(found.some(f=>Math.abs(f.base-b.base)<.035))continue;
   found.push(b)
  }
  if(found.length<2)return pred;
  const rows=found.sort((a,b)=>Math.abs(a.slope)-Math.abs(b.slope)).map(({line:[x,y,u,v]})=>[(left+x*width)/w,y,(left+u*width)/w,v]);
  return withRows('window',rows)
 }
 return {refine}
})();
if(typeof module==='object')module.exports=Scale75;

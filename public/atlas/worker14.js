// Same row inference as the offline benchmark and scheduled batch.
importScripts('vision10.js','structure11.js','weights11.js','rows13.js','niche14.js');
onmessage=({data:{pixels,width,height}})=>{
 const im=Vision10.frame(pixels,width,height);
 const scene=Structure11.infer(im,Vision10.predict(im,weights10),weights11);
 postMessage(Niche14.refine(Structure11,im,Rows13.predict(Vision10,im,weights10,scene)))
};

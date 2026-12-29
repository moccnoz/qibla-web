// Reuse a single floor analysis for both the original detector and the review pass.
importScripts('vision10.js','structure11.js','weights11.js','rows13.js','niche14.js','scale75.js');
onmessage=({data:{pixels,width,height}})=>{
 const im=Vision10.frame(pixels,width,height);
 const scene=Structure11.infer(im,Vision10.predict(im,weights10),weights11);
 const geo=Vision10.geometry(im),gate=Vision10.dot(im.floor,weights10.floor),view=Rows13.analyse(im,geo);
 const pred=Niche14.refine(Structure11,im,Rows13.refine(im,scene,geo,gate,view));
 postMessage(Scale75.refine(Vision10,Rows13,im,pred,weights10,view))
};

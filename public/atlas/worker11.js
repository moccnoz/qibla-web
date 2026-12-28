// All imports resolve inside the site. No pixel buffers leave this worker.
importScripts('vision10.js','structure11.js','weights11.js');
onmessage=({data:{pixels,width,height}})=>{
 const im=Vision10.frame(pixels,width,height);
 const base=Vision10.predict(im,weights10);
 postMessage(Structure11.infer(im,base,weights11))
};

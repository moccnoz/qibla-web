importScripts('frame68.js?v=68','frameWeights68.js?v=68');
onmessage=({data:{src,a}})=>{
 const c=Frame68.best(src,a,FrameWeights68);
 if(!c||c.score<FrameWeights68.threshold)return postMessage(null);
 const pixels=Frame68.project(src,a,c,720,360);
 postMessage({pixels,c},[pixels.buffer])
};

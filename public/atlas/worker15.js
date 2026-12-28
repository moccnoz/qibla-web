// Download verified engine and weights before accepting any pixels.
importScripts('probe15.js','probe16.js','probe17.js','probe23.js','probe24.js','probe25.js','probe26.js','probe27.js','probe38.js','probe39.js','probe40.js','probe41.js');
const base='https://cdn.jsdelivr.net/npm/onnxruntime-web@1.22.0/dist/';
async function checked(url,hash){
 const r=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',signal:AbortSignal.timeout(65000),cache:'force-cache'});
 if(!r.ok)throw Error('download');
 const bytes=await r.arrayBuffer(),digest=new Uint8Array(await crypto.subtle.digest('SHA-256',bytes));
 if(Array.from(digest,v=>v.toString(16).padStart(2,'0')).join('')!==hash)throw Error('digest');
 return bytes
}
async function init(){
 const [model,head,second,extra,classes,head26,scene27,head39]=await Promise.all(['dino15.json','head15.json','head16.json','head23.json','classes25.json','head26.json','scene27.json','head39.json'].map(f=>fetch(f).then(r=>r.json()).catch(e=>{if(f==='head39.json')return null;throw e})));
 const [js,mjs,wasm,weights]=await Promise.all([
  checked(base+'ort.wasm.min.js','65e09376df69107e881b5c34d2d37aed333a366b6d941073ec518168e269b87d'),
  checked(base+'ort-wasm-simd-threaded.mjs','30dd851d9c00622940500f71ddd2ff8820c5cb65270816080175b958705385a8'),
  checked(base+'ort-wasm-simd-threaded.wasm','71aef04959c5c1b6de461b6538e2058e306610034a85aad2742d0c7fd4533fe4'),
  checked(model.url,model.sha256)
 ]);
 const object=data=>URL.createObjectURL(new Blob([data],{type:'text/javascript'}));
 const engine=object(js),moduleURL=object(mjs);
 try{
  importScripts(engine);
  ort.env.wasm.numThreads=1;
  ort.env.wasm.initTimeout=18000;
  ort.env.wasm.wasmPaths={mjs:moduleURL,wasm:URL.createObjectURL(new Blob([wasm],{type:'application/wasm'}))};
  const model=await ort.InferenceSession.create(new Uint8Array(weights),{executionProviders:['wasm']});
  onmessage=async({data})=>{
   try{
    const run=async pixels=>{
     const x=new Float32Array(3*336*336);
    for(let i=0;i<336*336;i++)for(let c=0;c<3;c++)x[c*336*336+i]=(pixels[i*4+c]/255-[.485,.456,.406][c])/[.229,.224,.225][c];
    const result=await model.run({pixel_values:new ort.Tensor('float32',x,[1,3,336,336])});
     return result.last_hidden_state.data
    };
    const pixels=data.pixels,tokens=await run(pixels),peak=Probe15.locate(tokens,{...head,threshold:-Infinity});
    const q=Probe16.decide(peak,Probe16.measure(tokens,second,peak,data.rows),data.x14);
    const light=Probe17.lighting(pixels),views=[];
    if(q.reviewX!=null){
     try{
      const src=new OffscreenCanvas(336,336),dst=new OffscreenCanvas(336,336);
      src.getContext('2d').putImageData(new ImageData(pixels,336,336),0,0);
      const ctx=dst.getContext('2d');
      ctx.drawImage(src,Probe17.origin(q.reviewX),Probe17.origin(q.peakY),224,224,0,0,336,336);
      const crop=ctx.getImageData(0,0,336,336).data;
      const gamma=pixels.map(v=>Math.round(255*(v/255)**.65));
      for(const frame of [crop,gamma]){
       const z=await run(frame);
       views.push(Probe17.measure(Probe15,Probe16,z,head,second,q,views.length))
      }
     }catch{postMessage({result:q});return}
    }
    const current=Probe17.decide(q,views,light,data.x13);
    const spatial=Probe23.measure(tokens,extra,second.carpet),base=Probe23.decide(current,spatial,pixels,data.rows,light);
    const crops=[];
    if(Probe24.needs(base,peak,light)){
     if(!data.original||typeof OffscreenCanvas==='undefined')return postMessage({result:base});
     const {width:w,height:h}=data.original;
     const g=new OffscreenCanvas(336,336).getContext('2d',{willReadFrequently:true});
     g.imageSmoothingQuality='high';
     for(let l=0;l<2;l++){
      const [x,y,a,b]=Probe24.box(peak,l),i=Math.round(x*w),j=Math.round(y*h);
      g.drawImage(data.original,i,j,Math.round((x+a)*w)-i,Math.round((y+b)*h)-j,0,0,336,336);
      const z=await run(g.getImageData(0,0,336,336).data);
      crops.push(Probe24.measure(z,peak,l,[Probe15,Probe16,Probe23],[head,second,extra]))
     }
    }
    const before=Probe24.decide(base,peak,spatial,light,crops);
    const q25=Probe25.refine(before,peak,spatial,light,Probe25.detect(tokens,classes));
    const q26=Probe26.assess(q25,peak,spatial,tokens,head26),sides=[];
    if(data.original&&typeof OffscreenCanvas!=='undefined'){
     const {width:w,height:h}=data.original;
     for(const box of Probe26.boxes(q26,peak,spatial)){
      const [x,y,a,b]=box,i=Math.round(x*w),j=Math.round(y*h);
      const g=new OffscreenCanvas(336,336).getContext('2d');
      g.imageSmoothingQuality='high';
      g.drawImage(data.original,i,j,Math.round((x+a)*w)-i,Math.round((y+b)*h)-j,0,0,336,336);
      const z=await run(g.getImageData(0,0,336,336).data);
      sides.push(Probe26.measure(z,box,[Probe15,Probe16,Probe23],[head,second,extra,head26]))
     }
    }
    const e38=Probe27.evidence(tokens,scene27,head26),q27=Probe27.decide(Probe26.resolve(q26,sides),peak,spatial,e38);
    const q38=Probe38.resolve(q27,Probe38.signals(q27,e38,spatial.floor));
    let result=q38;
    if(head39)try{
     const e39=Probe39.measure(tokens,head39),v39=Probe39.review(q38,e39);
     result=Probe39.view({probe16:q38,v39,detector:27}).probe16;
     const b=Probe41.focus(result,e38,e39);
     if(b&&data.original&&typeof OffscreenCanvas!=='undefined'){
      const {width:w,height:h}=data.original,x=Math.round(w*b.left),y=Math.round(h*b.top);
      const g=new OffscreenCanvas(336,336).getContext('2d');
      g.imageSmoothingQuality='high';
      g.drawImage(data.original,x,y,Math.round(w*(b.left+b.w))-x,Math.round(h*(b.top+b.h))-y,0,0,336,336);
      const z=await run(g.getImageData(0,0,336,336).data);
      const c=Probe41.describe(z,Probe15,Probe27,Probe39,head,scene27,head26,head39);
      result.hint41=Probe41.review(b,c)
     }
    }catch{}
    result.action40=Probe40.assess(result,spatial.floor,pixels,Probe39);
    postMessage({result})
   }catch{postMessage({error:'analysis'})}finally{data.original?.close()}
  };
  postMessage({ready:true})
 }finally{URL.revokeObjectURL(engine);URL.revokeObjectURL(moduleURL)}
}
init().catch(e=>postMessage({error:e.message.slice(0,100)}));

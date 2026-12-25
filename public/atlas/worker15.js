// Download verified engine and weights before accepting any pixels.
importScripts('probe15.js','probe16.js');
const base='https://cdn.jsdelivr.net/npm/onnxruntime-web@1.22.0/dist/';
async function checked(url,hash){
 const r=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',signal:AbortSignal.timeout(65000),cache:'force-cache'});
 if(!r.ok)throw Error('download');
 const bytes=await r.arrayBuffer(),digest=new Uint8Array(await crypto.subtle.digest('SHA-256',bytes));
 if(Array.from(digest,v=>v.toString(16).padStart(2,'0')).join('')!==hash)throw Error('digest');
 return bytes
}
async function init(){
 const [model,head,second]=await Promise.all(['dino15.json','head15.json','head16.json'].map(f=>fetch(f).then(r=>r.json())));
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
    const x=new Float32Array(3*336*336);
    for(let i=0;i<336*336;i++)for(let c=0;c<3;c++)x[c*336*336+i]=(data.pixels[i*4+c]/255-[.485,.456,.406][c])/[.229,.224,.225][c];
    const result=await model.run({pixel_values:new ort.Tensor('float32',x,[1,3,336,336])});
    const tokens=result.last_hidden_state.data,peak=Probe15.locate(tokens,{...head,threshold:-Infinity});
    postMessage({result:Probe16.decide(peak,Probe16.measure(tokens,second,peak,data.rows),data.x14)})
   }catch{postMessage({error:'analysis'})}
  };
  postMessage({ready:true})
 }finally{URL.revokeObjectURL(engine);URL.revokeObjectURL(moduleURL)}
}
init().catch(e=>postMessage({error:e.message.slice(0,100)}));

const Region29=(()=>{
 function decode({region,tags,points},entry){
  if(region.id!==entry[0]||points.length!==entry[3])throw Error('incomplete metro');
  const rows=points.map(([type,id,lat,lon,t])=>{
   const pairs=[];
   for(let i=0;i<t.length;i+=2){
    if(typeof tags[t[i]]!=='string'||typeof tags[t[i+1]]!=='string')throw Error('metro tags');
    pairs.push([tags[t[i]],tags[t[i+1]]])
   }
   return {type,id,lat,lon,tags:Object.fromEntries(pairs)}
  });
  return {...region,rows}
 }
 // Public, content-addressed map cells only. Keep writes off the render path.
 let store,writing=Promise.resolve();
 // Only verified, content-addressed public cells. Parse a new tree per reader.
 const recent38=new Map(),world52=new Map();
 let worldBytes=0;
 function memory52(url){return url.startsWith('regions45/')?world52:recent38}
 function remember38(url,bytes){
  if(bytes.byteLength>131072||globalThis.navigator?.connection?.saveData)return;
  if(memory52(url)===world52){
   worldBytes-=world52.get(url)?.byteLength||0;
   world52.delete(url);world52.set(url,bytes);worldBytes+=bytes.byteLength;
   while(worldBytes>1572864||world52.size>32){
    const first=world52.keys().next().value;
    worldBytes-=world52.get(first).byteLength;world52.delete(first)
   }
   return
  }
  recent38.delete(url);
  recent38.set(url,bytes);
  if(recent38.size>8)recent38.delete(recent38.keys().next().value)
 }
 async function cached(url,cancel,timeout=8500,early=false){
  const signal=cancel?AbortSignal.any([cancel,AbortSignal.timeout(timeout)]):AbortSignal.timeout(timeout);
  signal.throwIfAborted();
  const match=/^regions(?:29|30|45)\/[\w-]+-([a-f0-9]{12})\.json$/.exec(url);
  if(!match||/\/(?:media|search)-/.test(url))throw Error('invalid cell path');
  const recent=memory52(url).get(url);
  if(recent){
   remember38(url,recent);
   return JSON.parse(new TextDecoder().decode(recent))
  }
  let cache;
  try{
   if(globalThis.crypto?.subtle&&globalThis.caches){
    store??=caches.open('qible-public-cells-32');
    cache=await store
   }
  }catch{store=null}
  async function parse(bytes){
   const digest=await crypto.subtle.digest('SHA-256',bytes);
   const prefix=Array.from(new Uint8Array(digest,0,6),n=>n.toString(16).padStart(2,'0')).join('');
   if(prefix!==match[1])throw Error('invalid cell digest');
   signal.throwIfAborted();
   const value=JSON.parse(new TextDecoder().decode(bytes));
   remember38(url,bytes);
   return value
  }
  if(cache){
   try{
    const hit=await cache.match(url);
    if(hit)return await parse(await hit.arrayBuffer())
   }catch{signal.throwIfAborted();try{await cache.delete(url)}catch{}}
  }
  signal.throwIfAborted();
  // Give a dropped mobile request one retry inside the original timeout.
  let res;
  try{res=await fetch(url,{signal,priority:early?'low':'high'})}catch{signal.throwIfAborted()}
  if(early&&!res?.ok)throw Error("warm unavailable");
  if(!res||[408,502,503,504].includes(res.status)){
   await new Promise(done=>setTimeout(done,240));
   signal.throwIfAborted();
   res=await fetch(url,{signal,cache:'reload'})
  }
  if(!res.ok)throw Error('pack '+res.status);
  if(!globalThis.crypto?.subtle){const value=await res.json();signal.throwIfAborted();return value}
  const bytes=await res.arrayBuffer(),value=await parse(bytes);
  if(cache&&bytes.byteLength<=262144){
   writing=writing.then(async()=>{
    await cache.put(url,new Response(bytes,{headers:{'Content-Type':'application/json'}}));
    const keys=await cache.keys();
    for(const key of keys.slice(0,Math.max(0,keys.length-40)))await cache.delete(key)
   }).catch(()=>{})
  }
  return value
 }
 // One speculative transfer at a time. Hand an in-flight response directly
 // to the visible reader without sharing its abort controller.
 const warm=new Map();
 function clearWarm(except){
  for(const [url,slot] of warm)if(url!==except){slot.ctrl.abort();warm.delete(url)}
 }
 function ahead(url){
  clearWarm(url);
  if(!url||warm.has(url)||reading.has(url))return;
  const ctrl=new AbortController(),slot={ctrl};
  slot.data=cached(url,ctrl.signal,4200,true).catch(()=>null);
  warm.set(url,slot);
  setTimeout(()=>{if(warm.get(url)===slot){warm.delete(url);ctrl.abort()}},5300)
 }
 async function acquire(url,signal,timeout){
  const slot=warm.get(url);
  if(slot){
   warm.delete(url);
   const cancel=()=>slot.ctrl.abort();
   signal?.addEventListener('abort',cancel,{once:true});
   try{
    const value=await slot.data;
    signal?.throwIfAborted();
    if(value)return value
   }finally{signal?.removeEventListener('abort',cancel)}
  }
  return cached(url,signal,timeout)
 }
 // A map movement and a search can need the same public cell at once.
 // Each reader has its own lifetime and receives its own mutable records.
 const reading=new Map();
 async function demand(url,signal,timeout=8500){
  signal?.throwIfAborted();
  let job=reading.get(url);
  if(!job){
   const ctrl=new AbortController();
   job={ctrl,readers:0,done:false};
   reading.set(url,job);
   job.promise=acquire(url,ctrl.signal,Math.max(12000,timeout)).finally(()=>{
    job.done=true;
    if(reading.get(url)===job)reading.delete(url)
   })
  }
  const deadline=AbortSignal.timeout(timeout);
  const cancel=signal?AbortSignal.any([signal,deadline]):deadline;
  const copy=job.readers++>0;
  return new Promise((resolve,reject)=>{
   let closed=false;
   function release(){
    closed=true;
    cancel.removeEventListener('abort',abort);
    if(--job.readers===0&&!job.done){
     if(reading.get(url)===job)reading.delete(url);
     job.ctrl.abort()
    }
   }
   function abort(){release();reject(cancel.reason)}
   cancel.addEventListener('abort',abort,{once:true});
   job.promise.then(v=>{
    if(closed)return;
    release();
    try{resolve(copy?structuredClone(v):v)}catch(e){reject(e)}
   },e=>{if(!closed){release();reject(e)}})
  })
 }
 const get=(file,signal)=>demand('regions29/'+file,signal);
 async function metro(entry,request=get){
  return decode(await request(entry[1]),entry)
 }
 function wanted(meta,x,y,w,h){
  const width=meta.size,ids=[];
  if(![x,y,w,h].every(Number.isFinite)||w<=0||h<=0||w>200||h>200)return ids;
  const minX=Math.floor((x-w)/width),minY=Math.floor((y-h)/width);
  for(let i=minX;i<=Math.floor((x+w)/width);i++)for(let k=minY;k<=Math.floor((y+h)/width);k++){
   const key=i+'_'+k;
   if(meta.cells[key])ids.push([key,(x/width-i-.5)**2+(y/width-k-.5)**2])
  }
  return ids.sort((a,b)=>a[1]-b[1]).map(pair=>pair[0])
 }
 function stream(meta,commit,fallback,request=get){
  const loaded=new Set(),jobs=new Map();
  let targets=[],stopped=false;
  function finish(){
   stopped=true;for(const ctrl of jobs.values())ctrl.abort();
   jobs.clear()
  }
  function pump(){
   if(stopped)return;
   for(const id of targets){
    if(jobs.size>=3)break;
    if(loaded.has(id)||jobs.has(id))continue;
    const ctrl=new AbortController(),[file,,count]=meta.cells[id];
    jobs.set(id,ctrl);
    request(file,ctrl.signal).then(chunk=>{
     if(ctrl.signal.aborted||stopped)return;
     if(chunk.id!==id||chunk.records.length!==count||!chunk.records.every(([j,r,a])=>Number.isInteger(j)&&j>=0&&j<meta.total&&Array.isArray(r)&&chunk.loc[r[4]]&&Number.isFinite(r[2])&&Number.isFinite(r[3])&&(a===null||Number.isFinite(a))))throw Error('bad regional pack');
     commit(chunk);loaded.add(id)
    }).catch(()=>{
     if(!ctrl.signal.aborted&&!stopped){finish();fallback()}
    }).finally(()=>{if(jobs.get(id)===ctrl)jobs.delete(id);pump()})
   }
  }
  function move(ids){
   if(stopped)return false;
   targets=ids;
   for(const [id,ctrl] of jobs)if(!ids.includes(id)){ctrl.abort();jobs.delete(id)}
   pump();
   return ids.some(id=>!loaded.has(id))
  }
  return {move,finish,has:id=>loaded.has(id)||jobs.has(id)}
 }
 return {stream,wanted,metro,decode,get,cached,demand,ahead}
})();
if(typeof module==='object')module.exports=Region29;

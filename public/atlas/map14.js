const map14=(()=>{
 const jobs=new Map(),waiting=[],satTiles=new Map();
 let worker,serial=0,busy=0,localRoutes,fetching=false;
 function finish(id,result){
  const j=jobs.get(id);if(!j)return;
  jobs.delete(id);clearTimeout(j.timer);busy--;j.target.job14=0;
  j.done(result);pump()
 }
 function cancel(target){
  const id=target.job14,j=jobs.get(id);if(!j)return;
  jobs.delete(id);target.job14=0;
  if(j.timer){
   clearTimeout(j.timer);busy--;
   if(j.ctrl)j.ctrl.abort();else worker?.postMessage({abort:true,id})
  }
  // Let a full pan evict its obsolete jobs before dispatching any more.
  if(waiting.length)queueMicrotask(pump)
 }
 function main(j){
  j.ctrl=new AbortController();
  Vector14.render(j.args,j.ctrl.signal).then(r=>finish(j.args.id,r),()=>finish(j.args.id,null))
 }
 function pump(){
  if(worker===undefined){
   worker=null;
   if(typeof OffscreenCanvas==='function')try{
    worker=new Worker('vector14.js?v=64');
    worker.onmessage=({data:d})=>finish(d.id,d.error?null:d);
    worker.onerror=()=>{
     worker?.terminate();worker=null;
     for(const j of jobs.values())if(j.timer&&!j.ctrl)main(j)
    }
   }catch{}
  }
  if(waiting.length>1){
   const rank=id=>jobs.get(id)?.target.priority42??Infinity;
   waiting.sort((a,b)=>rank(a)-rank(b))
  }
  while(busy<5&&waiting.length){
   const id=waiting.shift(),j=jobs.get(id);if(!j)continue;
   busy++;j.timer=setTimeout(()=>{cancel(j.target);j.done(null)},16000);
   if(worker)worker.postMessage(j.args);else main(j)
  }
 }
 function request(target,args,done){
  const id=++serial;target.job14=id;
  jobs.set(id,{target,args:{...args,id},done});waiting.push(id);pump()
 }
 function release(img){
  if(img.url14){URL.revokeObjectURL(img.url14);img.url14=null}
 }
 // Keep a small compressed copy when the decoded tile cache evicts a tile.
 const recent28=new Map();
 let bytes28=0;
 function remember28(key,data){
  if(recent28.has(key))bytes28-=recent28.get(key).blob.size;
  recent28.delete(key);recent28.set(key,data);bytes28+=data.blob.size;
  while(recent28.size>60||bytes28>8*1024*1024){
   const oldest=recent28.keys().next().value;
   bytes28-=recent28.get(oldest).blob.size;recent28.delete(oldest)
  }
 }
 function renderSize65(z){return z===13&&W<=500&&S>=270&&S<=320&&globalThis.devicePixelRatio<=1?640:z===13&&S>=270? (S>385?960:768) :z!==14?512:W<=500&&S<=480?768:960;
  }
 function load(img,z,x,y){
  const size=renderSize65(z);
  const key=[dark,z,x,y,size].join('/');
  function show(data){
   remember28(key,data);
   img.info14={names:data.names,routes:data.routes};
   img.src=img.url14=URL.createObjectURL(data.blob)
  }
  if(recent28.has(key))return show(recent28.get(key));
  request(img,{z,x,y,dark,size},data=>{
   if(!data?.blob){img.onerror?.();return}
   show(data)
  })
 }
 function names(){
  const out=[],seen=new Set((S>120?labels:[]).map(l=>l[2].toLocaleLowerCase('tr')));
  for(const img of cache.values()){
   if(!img.info14||img.style.opacity!=='1')continue;
   const [x,y,n]=img.geo9;
   for(const [u,v,t,name,tr,en,rank] of img.info14.names){
    if(Math.abs(x+u/n/4096-cx)*S>W/2||Math.abs(y+v/n/4096-cy)*S>H/2)continue;
    const txt=String((english?en:tr)||name),key=txt.toLocaleLowerCase('tr');
    if(seen.has(key))continue;
    seen.add(key);
    out.push([x+u/n/4096,y+v/n/4096,txt,['country','continent','city'].includes(t)?'major':'',0,rank])
   }
  }
  return out.sort((a,b)=>a[5]-b[5])
 }
 function routes(){
  const canvas=$('#ferries14'),live=new Set();
  for(const [key,t] of satTiles)if(!layers.ferry||!featureState.satellite){cancel(t);satTiles.delete(key)}
  canvas.hidden=!layers.ferry;
  if(canvas.hidden){if(canvas.width)canvas.width=0;return}
  const scale=Math.min(2,window.devicePixelRatio||1);
  const w=Math.round(W*scale),h=Math.round(H*scale);
  if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h}
  const ctx=canvas.getContext('2d');
  ctx.setTransform(scale,0,0,scale,0,0);ctx.clearRect(0,0,W,H);
  ctx.setLineDash([5,5]);ctx.strokeStyle=featureState.satellite?'#dffaff':dark?'#97cbe2':'#51758f';ctx.globalAlpha=.78;ctx.lineWidth=1.3;
  for(const img of cache.values()){
   let [x,y,n]=img.geo9;
   n=Math.min(n,1);
   const a=Math.floor((9506+x)*n+1e-7),b=Math.floor((6138+y)*n+1e-7),key=n+'/'+a+'-'+b;
   if(live.has(key))continue;live.add(key);
   x=a/n-9506;y=b/n-6138;
   let lines=img.info14?.routes;
   if(!lines&&n===1&&x>=0&&x<10&&y>=-2&&y<8){
    if(!fetching&&!localRoutes){
     fetching=true;
     fetch('ferries14.json').then(r=>r.json()).then(data=>{localRoutes=data;queuePaint()}).catch(()=>{if(layers.ferry)toast(T('Hatlar yüklenemedi. Katmanı yeniden aç.','Routes unavailable. Reopen the layer.'));fetching=false})
    }
    lines=localRoutes?.[a+'-'+b]||[]
   }else if(!lines&&featureState.satellite){
    if(!satTiles.has(key)){
     const t={};satTiles.set(key,t);
     request(t,{z:14+Math.log2(n),x:a,y:b,overlay:true},d=>{t.routes=d?.routes||[];queuePaint()})
    }
    lines=satTiles.get(key).routes
   }
   if(!lines?.length)continue;
   const [l,top]=position(x,y),side=S/n,unit=side/4096;
   ctx.save();ctx.beginPath();ctx.rect(l,top,side,side);ctx.clip();ctx.beginPath();
   for(const p of lines){
    ctx.moveTo(l+p[0]*unit,top+p[1]*unit);
    for(let i=2;i<p.length;i+=2)ctx.lineTo(l+p[i]*unit,top+p[i+1]*unit)
   }
   ctx.stroke();ctx.restore()
  }
  for(const [key,t] of satTiles)if(!live.has(key)){cancel(t);satTiles.delete(key)}
 }
 function hot(z,x,y){
  const size=renderSize65(z);
  return recent28.has([dark,z,x,y,size].join('/'))
 }
 return {load,hot,names,routes,detach(img){cancel(img);release(img)},release}
})();

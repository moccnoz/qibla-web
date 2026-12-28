// Only open, licensed panoramas with camera pose. Never used for prayer-row analysis.
const Street68=(()=>{
 let pause=0;
 const sd=/^https:\/\/(?:panoramax\.openstreetmap\.fr|panoramax-storage-public-fast\.s3\.gra\.perf\.cloud\.ovh\.net)\/derivates\/[0-9a-f/-]+\/sd\.jpg$/i;
 async function fetchLimited(url,signal,cap){
  const res=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',redirect:'error',signal});
  if([429,503].includes(res.status))pause=Date.now()+120000;
  if(!res.ok||Number(res.headers.get('content-length'))>cap)throw Error('unavailable');
  const data=await res.blob();if(data.size>cap)throw Error('size');
  return data
 }
 async function project(r,f,signal){
  const url=f.assets?.sd?.href;
  if(!sd.test(url)||!url.replaceAll('/','').replaceAll('-','').includes(r.id.replaceAll('-',''))||typeof r.by!=='string'||r.by.length>110)return;
  const blob=await fetchLimited(url,signal,4500000);
  if(blob.type!=='image/jpeg')return;
  const im=await createImageBitmap(blob);
  if(im.width>4800||im.width<800||Math.abs(im.width/im.height-2)>.04){im.close();return}
  const cv=document.createElement('canvas'),ctx=cv.getContext('2d');
  cv.width=im.width;cv.height=im.height;ctx.drawImage(im,0,0);im.close();
  const src=ctx.getImageData(0,0,cv.width,cv.height);
  const a={...r,az:f.properties['view:azimuth']};
  signal.throwIfAborted();
  const worker=new Worker('cropWorker68.js?v=68');
  let result;
  try{
   result=await new Promise((resolve,reject)=>{
    signal.addEventListener('abort',()=>reject(Error('stop')),{once:true});
    worker.onmessage=e=>resolve(e.data);worker.onerror=reject;worker.postMessage({src,a},[src.data.buffer])
   })
  }finally{worker.terminate()}
  if(!result)return;
  cv.width=720;cv.height=360;ctx.putImageData(new ImageData(result.pixels,720,360),0,0);
  const link=r.license==='etalab-2.0'?'https://alliance.numerique.gouv.fr/licence-ouverte-open-licence/':'https://creativecommons.org/licenses/by-sa/4.0/';
  const viewer=url.includes('openstreetmap.fr/')?'https://panoramax.openstreetmap.fr':'https://panoramax.ign.fr';
  return {rank68:result.c.score,street68:true,facade65:true,by:r.by,license:r.license,link,title:T('Sokak görüntüsü · otomatik kadraj · aday','Street view · auto crop · candidate')+' · '+r.date,img:cv.toDataURL('image/jpeg',.89),url:Street65.href({...r,viewer}),meta:{w:720,h:360,x:.5,y:.5,quality:1}}
 }
 async function find(p,ctrl){
  if(!Live67.allowed(p)||Date.now()<pause||typeof createImageBitmap!=='function')return;
  const signal=AbortSignal.any([ctrl.signal,AbortSignal.timeout(12500)]);
  const entry=Panoramas65[p.type+':'+p.id];
  const seed=entry&&Street65.ray(p.lat,p.lng,entry).d<25?entry.picks:[];
  if(!p.poly?.length&&!p.ring?.length&&p.type==='way'){
   // Point-only search results can resolve a real footprint on demand.
   const body=await fetchLimited('https://api.openstreetmap.org/api/0.6/way/'+p.id+'/full.json',signal,500000).catch(()=>null);
   if(body){
    const data=JSON.parse(await body.text()),way=data.elements?.find(v=>v.type==='way'&&v.id===Number(p.id));
    if(!way||!Live67.allowed({...p,tags:way.tags})||!Places18.kind(way.tags))return;
    const nodes=new Map(data.elements.filter(v=>v.type==='node').map(v=>[v.id,v]));
    const ring=way.nodes.map(id=>nodes.get(id));
    if(ring.length>=4&&ring.length<=400&&ring[0]===ring.at(-1)&&ring.every(v=>v&&Street65.ray(v.lat,v.lon,p).d<120))p={...p,ring:ring.map(v=>[v.lon,v.lat])}
   }
  }
  if(!seed.length&&!p.poly?.length&&!p.ring?.length)return;
  const data=await fetchLimited('https://api.panoramax.xyz/api/search?bbox='+Street65.bounds(p)+'&limit=100',signal,3000000);
  const {features}=JSON.parse(await data.text());
  if(!Array.isArray(features))return;
  const picks=Street65.rank(p,features.slice(0,100));
  let best;
  for(const r of picks.slice(0,2)){
   if(signal.aborted||Date.now()<pause)break;
   if(!r.span)r.span=seed.find(v=>v.id===r.id)?.span;
   if(!r.span)continue;
   const shot=await project(r,features.find(f=>f.id===r.id),signal).catch(()=>null);
   if(shot&&(!best||best.rank68<shot.rank68))best=shot;
   if(best?.rank68>=1)break
  }
  return best
 }
 return {find}
})();

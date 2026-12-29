// Decode only the vector tile layers used by the Atlas.
const Vector14=(()=>{
 const decoder=new TextDecoder(),widths={motorway:60,trunk:55,primary:49,secondary:39,tertiary:32,minor:20,service:11,path:9,track:9,pier:16};
 const day=['#eef0ee','#d5e6d1','#e8eae7','#c9e3cc','#d4e9cf','#b7dce9','#e0e3e2','#ecefea','#d5dcd9','#ffffff','#f9fbfa','#bfc4c4'];
 const night=['#24363c','#23463e','#26383e','#205044','#21473f','#122832','#203038','#354850','#26343b','#41545a','#32444a','#596068'];
 const layers=['landuse','landcover','water','building','transportation','boundary','place'];
 function decode(bytes){
  if(bytes.length>12e6)throw Error('size');
  let i=0;
  function number(){
   let n=0;
   for(let shift=0;shift<=63;shift+=7){
    if(i>=bytes.length)throw Error('truncated');
    const v=bytes[i++];if(shift<32)n|=(v&127)<<shift;
    if(v<128)return n>>>0
   }
   throw Error('varint')
  }
  function fields(start,end,fn){
   i=start;
   while(i<end){
    const code=number(),key=code>>>3,type=code&7;
    if(type===0){fn(key,number());continue}
    if(type===1||type===5){i+=type===1?8:4;continue}
    if(type!==2)throw Error('wire');
    const size=number(),last=i+size;if(last>end)throw Error('size');
    fn(key,i,last);i=last
   }
   if(i!==end)throw Error('bounds')
  }
  const str=(a,b)=>decoder.decode(bytes.subarray(a,b)),found=Object.create(null);
  fields(0,bytes.length,(key,a,b)=>{
   if(key!==3||!b)return;
   let name,extent=4096;const keys=[],values=[],features=[];
   fields(a,b,(tag,u,v)=>{
    if(tag===1)name=str(u,v);
    if(tag===5)extent=u;
    if(tag===2)features.push([u,v]);
    if(tag===3)keys.push(str(u,v));
    if(tag===4){let value='';fields(u,v,(k,p,q)=>{if(k===1)value=str(p,q);else if(!q)value=p});values.push(value)}
   });
   if(!layers.includes(name)||!extent||extent>65536)return;
   const objects=[];
   for(const [u,v] of features){
    let geom,end,kind;const tags=Object.create(null);
    fields(u,v,(k,p,q)=>{
     if(k===3)kind=p;
     if(k===4){geom=p;end=q}
     if(k===2)while(i<q){const key=keys[number()],value=values[number()];if(key)tags[key]=value}
    });
    const type=tags.class;
    if(name==='transportation'&&(type!=='ferry'&&(tags.brunnel==='tunnel'||!Object.hasOwn(widths,type))))continue;
    if(name==='boundary'&&(+tags.admin_level>4||+tags.maritime))continue;
    if(name==='place'&&(!tags.name||!['country','city','town','suburb','neighbourhood','village','quarter','state','continent','island'].includes(type)))continue;
    if(!geom)continue;
    const lines=[];let line,x=0,y=0;i=geom;
    while(i<end){
     const code=number(),cmd=code&7,n=code>>>3;
     if(cmd===7)continue;
     if(cmd!==1&&cmd!==2||!n||n*2>end-i)throw Error('geometry');
     for(let j=0;j<n;j++){
      const dx=number(),dy=number();x+=(dx>>>1)^-(dx&1);y+=(dy>>>1)^-(dy&1);
      if(cmd===1){line=[];lines.push(line)}
      if(!line)throw Error('move');
      line.push(x*4096/extent,y*4096/extent)
     }
    }
    objects.push({kind,type,lines,tags})
   }
   found[name]=objects
  });
  return found
 }
 function draw(ctx,objects,z,size,dark){
  const palette=dark?night:day,roads=[],routes=[],names=[];
  ctx.scale(size/4096,size/4096);ctx.fillStyle=palette[0];ctx.fillRect(0,0,4096,4096);
  ctx.lineJoin='round';ctx.lineCap='round';
  function path(lines,closed){
   ctx.beginPath();
   for(const a of lines){
    ctx.moveTo(a[0],a[1]);
    for(let i=2;i<a.length;i+=2)ctx.lineTo(a[i],a[i+1]);
    if(closed)ctx.closePath()
   }
  }
  for(const layer of layers)for(const f of objects[layer]||[]){
   const {type:t,kind,lines,tags}=f;
   if(layer==='place'){
    const [x,y]=lines[0]||[];if(x>=0&&x<4096&&y>=0&&y<4096)names.push([x,y,t,tags.name,tags['name:tr'],tags['name:en'],Number(tags.rank)||20]);continue
   }
   if(layer==='transportation'&&t==='ferry'){routes.push(...lines);continue}
   if(layer==='transportation'&&kind===2){roads.push(f);continue}
   if(layer==='boundary'&&kind===2&&z<10){path(lines);ctx.lineWidth=6;ctx.strokeStyle=palette[11];ctx.stroke();continue}
   if(kind!==3)continue;
   let c=0;
   if(layer==='landuse'){
    if(['cemetery','pitch','park','grass','recreation_ground'].includes(t))c=1;
    if(['university','school','hospital','college','library','retail'].includes(t))c=2
   }else if(layer==='landcover')c=t==='wood'?3:4;
   else if(layer==='water')c=5;
   else if(layer==='building')c=6;
   else if(t==='pier')c=7;
   if(c){path(lines,true);ctx.fillStyle=palette[c];ctx.fill('evenodd')}
  }
  roads.sort((a,b)=>widths[a.type]-widths[b.type]);
  for(const outer of [true,false])for(const {type,lines} of roads){
   const width=widths[type];
   if(!width||outer&&width<30)continue;
   ctx.lineWidth=(width+(outer?11:0))*Math.max(.24,Math.pow(.73,14-z));
   ctx.strokeStyle=palette[outer?8:width>15?9:10];path(lines,false);ctx.stroke()
  }
  return {names:names.sort((a,b)=>a[6]-b[6]).slice(0,90),routes}
 }
 // Short-lived, byte-bounded reuse for theme changes and return trips.
 // Only successfully decoded tiles enter the cache, keyed by dataset URL.
 const tiles42=new Map();
 let bytes42=0;
 function remember42(key,b){
  if(b.byteLength>1500000||tiles42.has(key))return;
  tiles42.set(key,b);bytes42+=b.byteLength;
  while(tiles42.size>48||bytes42>6*1024*1024){
   const k=tiles42.keys().next().value;
   bytes42-=tiles42.get(k).byteLength;tiles42.delete(k)
  }
 }
 const origin='https://tiles.openfreemap.org/planet';
 // Start the first visible tiles alongside the shared TileJSON lookup.
 // A different published version invalidates speculative bytes before decode.
 const pinned=origin+'/20261220_080001_pt/';
 let address,latest;
 function source(){
  if(!address)address=fetch(origin,{credentials:'omit',signal:AbortSignal.timeout(4500)}).then(r=>r.json()).then(j=>{
   const url=j.tiles?.[0];if(!/^https:\/\/tiles\.openfreemap\.org\/planet\/[\w-]+\/\{z\}\/\{x\}\/\{y\}\.pbf$/.test(url))throw Error('source');
   return latest=url.split('{z}')[0]
  }).catch(()=>{address=null;return pinned});
  return address
 }
 async function read(key,signal){
  const previous=tiles42.get(key);
  if(previous){tiles42.delete(key);tiles42.set(key,previous);return previous}
  const r=await fetch(key,{signal,credentials:'omit',cache:'force-cache'});
  if(!r.ok){
   const err=Error('network');err.status=r.status;throw err
  }
  return new Uint8Array(await r.arrayBuffer())
 }
 // A local snapshot for central districts. Outside the pack, or once a
 // newer online edition is known, use the normal versioned network path.
 const metro63=new Set(["13/2341/3132.pbf","13/2341/3133.pbf","13/2341/3134.pbf","13/2342/3132.pbf","13/2342/3133.pbf","13/2342/3134.pbf","13/2343/3132.pbf","13/2343/3133.pbf","13/2343/3134.pbf","13/2411/3078.pbf","13/2411/3079.pbf","13/2411/3080.pbf","13/2412/3078.pbf","13/2412/3079.pbf","13/2412/3080.pbf","13/2413/3078.pbf","13/2413/3079.pbf","13/2413/3080.pbf","13/4148/2817.pbf","13/4148/2818.pbf","13/4148/2819.pbf","13/4149/2817.pbf","13/4149/2818.pbf","13/4149/2819.pbf","13/4150/2817.pbf","13/4150/2818.pbf","13/4150/2819.pbf","13/4172/3947.pbf","13/4172/3948.pbf","13/4172/3949.pbf","13/4173/3947.pbf","13/4173/3948.pbf","13/4173/3949.pbf","13/4174/3947.pbf","13/4174/3948.pbf","13/4174/3949.pbf","13/4400/2685.pbf","13/4400/2686.pbf","13/4400/2687.pbf","13/4401/2685.pbf","13/4401/2686.pbf","13/4401/2687.pbf","13/4402/2685.pbf","13/4402/2686.pbf","13/4402/2687.pbf","13/4712/3146.pbf","13/4712/3147.pbf","13/4712/3148.pbf","13/4713/3146.pbf","13/4713/3147.pbf","13/4713/3148.pbf","13/4714/3146.pbf","13/4714/3147.pbf","13/4714/3148.pbf","13/4756/3094.pbf","13/4756/3095.pbf","13/4756/3096.pbf","13/4757/3094.pbf","13/4757/3095.pbf","13/4757/3096.pbf","13/4758/3094.pbf","13/4758/3095.pbf","13/4758/3096.pbf","13/4842/3102.pbf","13/4842/3103.pbf","13/4842/3104.pbf","13/4843/3102.pbf","13/4843/3103.pbf","13/4843/3104.pbf","13/4844/3102.pbf","13/4844/3103.pbf","13/4844/3104.pbf","13/5010/3161.pbf","13/5010/3162.pbf","13/5010/3163.pbf","13/5011/3161.pbf","13/5011/3162.pbf","13/5011/3163.pbf","13/5012/3161.pbf","13/5012/3162.pbf","13/5012/3163.pbf","13/5265/3224.pbf","13/5265/3225.pbf","13/5265/3226.pbf","13/5266/3224.pbf","13/5266/3225.pbf","13/5266/3226.pbf","13/5267/3224.pbf","13/5267/3225.pbf","13/5267/3226.pbf","13/5786/3336.pbf","13/5786/3337.pbf","13/5786/3338.pbf","13/5787/3336.pbf","13/5787/3337.pbf","13/5787/3338.pbf","13/5788/3336.pbf","13/5788/3337.pbf","13/5788/3338.pbf","13/6152/3538.pbf","13/6152/3539.pbf","13/6152/3540.pbf","13/6153/3538.pbf","13/6153/3539.pbf","13/6153/3540.pbf","13/6154/3538.pbf","13/6154/3539.pbf","13/6154/3540.pbf","13/6526/4235.pbf","13/6526/4236.pbf","13/6526/4237.pbf","13/6527/4235.pbf","13/6527/4236.pbf","13/6527/4237.pbf","13/6528/4235.pbf","13/6528/4236.pbf","13/6528/4237.pbf","13/6693/3574.pbf","13/6693/3575.pbf","13/6693/3576.pbf","13/6694/3574.pbf","13/6694/3575.pbf","13/6694/3576.pbf","13/6695/3574.pbf","13/6695/3575.pbf","13/6695/3576.pbf","13/6743/3102.pbf","13/6743/3103.pbf","13/6743/3104.pbf","13/6744/3102.pbf","13/6744/3103.pbf","13/6744/3104.pbf","13/6745/3102.pbf","13/6745/3103.pbf","13/6745/3104.pbf"]);
 async function local63(suffix,signal){
  const key=pinned+suffix;
  if(tiles42.has(key))return tiles42.get(key);
  const res=await fetch('metro63/'+suffix.replaceAll('/','-')+'.json',{signal,cache:'force-cache'});
  if(!res.ok)throw Error('pack');
  const {key:id,data}=await res.json();
  if(id!==suffix||typeof data!=='string'||data.length>450000)throw Error('pack');
  let bytes;
  if(typeof Uint8Array.fromBase64==='function')bytes=Uint8Array.fromBase64(data);
  else{
   const raw=atob(data);bytes=new Uint8Array(raw.length);
   for(let i=0;i<raw.length;i++)bytes[i]=raw.charCodeAt(i)
  }
  const stream=new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
  const buf=new Uint8Array(await new Response(stream).arrayBuffer());
  if(!buf.length||buf.length>12000000)throw Error('pack');
  return buf
 }
 async function render({z,x,y,dark,size,overlay},signal){
  signal?.throwIfAborted();
  const suffix=z+'/'+x+'/'+y+'.pbf',pending=source();
  let tile;
  if((!latest||latest===pinned)&&metro63.has(suffix)&&typeof DecompressionStream==='function'){
   try{
    const buf=await local63(suffix,signal);
    signal?.throwIfAborted();
    if(!latest||latest===pinned){
     const data=decode(buf);
     if(data.transportation?.length){tile=data;remember42(pinned+suffix,buf)}
    }
   }catch{signal?.throwIfAborted()}
  }
  if(!tile){
   const guess=latest||pinned,controller=!latest&&typeof AbortController==='function'&&(!signal||typeof AbortSignal.any==='function')?new AbortController():null;
   const speculative=read(guess+suffix,controller?(signal?AbortSignal.any([signal,controller.signal]):controller.signal):signal);
   // Observe failures immediately, including cancellations during discovery.
   speculative.catch(()=>{});
   const base=await pending,key=base+suffix;
   signal?.throwIfAborted();
   if(base!==guess)controller?.abort();
   let buf;
   try{buf=await (base===guess?speculative:read(key,signal))}
   catch(e){
    if((e.status===404||e.status===410)&&address===pending){address=null;latest=null}
    throw e
   }
   signal?.throwIfAborted();
   tile=decode(buf);
   remember42(key,buf);
  }
  if(overlay)return {routes:(tile.transportation||[]).filter(f=>f.type==='ferry').flatMap(f=>f.lines)};
  const canvas=typeof OffscreenCanvas==='function'?new OffscreenCanvas(size,size):document.createElement('canvas');
  canvas.width=canvas.height=size;
  const result=draw(canvas.getContext('2d'),tile,z,size,dark);
  result.blob=canvas.convertToBlob?await canvas.convertToBlob():await new Promise(resolve=>canvas.toBlob(resolve));
  return result
 }
 async function buildings(suffix,abort){
  if(!/^14\/\d{1,5}\/\d{1,5}\.pbf$/.test(suffix))return [];
  const signal=AbortSignal.any([abort,AbortSignal.timeout(6000)]),url=(await source())+suffix;
  signal.throwIfAborted();
  const bytes=await read(url,signal);signal.throwIfAborted();
  const data=decode(bytes);remember42(url,bytes);
  return data.building||[]
 }
 return {decode,draw,render,buildings}
})();
if(typeof module==='object')module.exports=Vector14;
else if(typeof importScripts==='function'){
 const jobs=new Map();
 onmessage=async({data:a})=>{
  if(a.abort){jobs.get(a.id)?.abort();return}
  const c=new AbortController();jobs.set(a.id,c);
  try{postMessage({id:a.id,...await Vector14.render(a,c.signal)})}
  catch{postMessage({id:a.id,error:true})}
  finally{jobs.delete(a.id)}
 }
}

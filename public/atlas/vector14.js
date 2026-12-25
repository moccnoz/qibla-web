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
 const origin='https://tiles.openfreemap.org/planet';
 let address;
 async function source(){
  if(!address)address=fetch(origin,{credentials:'omit',signal:AbortSignal.timeout(4500)}).then(r=>r.json()).then(j=>{
   const url=j.tiles?.[0];if(!/^https:\/\/tiles\.openfreemap\.org\/planet\/[\w-]+\/\{z\}\/\{x\}\/\{y\}\.pbf$/.test(url))throw Error('source');
   return url.split('{z}')[0]
  }).catch(()=>{address=null;return origin+'/20261220_080001_pt/'});
  return address
 }
 async function render({z,x,y,dark,size,overlay},signal){
  const url=await source(),r=await fetch(url+z+'/'+x+'/'+y+'.pbf',{signal,credentials:'omit'});
  if(!r.ok)throw Error('network');
  const tile=decode(new Uint8Array(await r.arrayBuffer()));
  if(overlay)return {routes:(tile.transportation||[]).filter(f=>f.type==='ferry').flatMap(f=>f.lines)};
  const canvas=typeof OffscreenCanvas==='function'?new OffscreenCanvas(size,size):document.createElement('canvas');
  canvas.width=canvas.height=size;
  const result=draw(canvas.getContext('2d'),tile,z,size,dark);
  result.blob=canvas.convertToBlob?await canvas.convertToBlob():await new Promise(resolve=>canvas.toBlob(resolve));
  return result
 }
 return {decode,draw,render}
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

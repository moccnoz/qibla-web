'use strict';
const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process');
const D=require('./discovery12.js'),E=require('./evidence9.js'),S=require('./scan.cjs');
const R=require('./rows13.js'),V=require('./vision10.js'),A=require('./structure11.js');
const file=n=>path.join(__dirname,n);
const readJs=n=>JSON.parse(fs.readFileSync(file(n==='atlasData'?'atlas-data.js':n+'.js'),'utf8').trim().slice(('const '+n+'=').length,-1));
function catalogue(){
 const legacy=new Set(E.sites.map(s=>s[1])),cities=new Map(),seen=new Set();
 function add(p){
  const m=D.site(p);if(!m||legacy.has(m.key)||seen.has(m.key))return;
  seen.add(m.key);
  if(!cities.has(m.city))cities.set(m.city,[]);
  cities.get(m.city).push(m)
 }
 readJs('atlasData').forEach(add);
 for(const [d,,o] of require('./global.json')){
  const g=o.geometry,avg=k=>g.reduce((s,p)=>s+p[k],0)/g.length;
  add({...o,lat:avg('lat'),lng:avg('lon'),foreign:true,d,n:o.tags.name})
 }
 const rank=m=>4*!!m.cat+2*!!m.wd+Number(m.aliases.length>1);
 const queues=[...cities.values()].map(a=>a.sort((x,y)=>rank(y)-rank(x)));
 const out=[];
 while(queues.some(a=>a.length))for(const a of queues)if(a.length)out.push(a.shift());
 return out
}
const wait=n=>new Promise(resolve=>setTimeout(resolve,n));
async function download(url,image=false){
 await wait(1000);
 const r=await fetch(url,{headers:{'User-Agent':'Qible-Atlas/12.0 (https://qible.app)',Accept:image?'image/jpeg':'application/json'},signal:AbortSignal.timeout(15000),redirect:'error'});
 if(r.status===429||r.status===503&&r.headers.has('retry-after'))throw Error('rate');
 const max=image?4200000:12000000;
 if(!r.ok||Number(r.headers.get('content-length'))>max||image&&!/^image\/jpeg\b/i.test(r.headers.get('content-type')))throw Error('resource');
 const chunks=[];let len=0;
 for await(const chunk of r.body){if((len+=chunk.length)>max)throw Error('size');chunks.push(chunk)}
 const buf=Buffer.concat(chunks);
 return image?buf:JSON.parse(buf)
}
let w10,w11;
function quick16(buf){
 if(buf[0]!==255||buf[1]!==216)throw Error('jpeg');
 const rgb=execFileSync('magick',['-limit','memory','96MiB','-limit','disk','0','-limit','width','2048','-limit','height','2048','jpeg:-','-auto-orient','-resize','480x480>','-colorspace','sRGB','-depth','8','ppm:-'],{input:buf,timeout:10000,stdio:['pipe','pipe','ignore']});
 const [head,w,h]=rgb.subarray(0,64).toString('latin1').match(/^P6\s+(\d+)\s+(\d+)\s+255\s/);
 const im=V.frame(rgb.subarray(head.length),+w,+h),scene=A.infer(im,V.predict(im,w10??=readJs('weights10')),w11??=readJs('weights11'));
 const r=require('./niche14.js').refine(A,im,R.predict(V,im,w10,scene));
 return r
}
function classify(buf,r=quick16(buf)){
 return Number(r.rows.length>0)+2*Number(r.x!=null||r.x13!=null)
}
function scan15(buf){
 const r=quick16(buf),pixels=classify(buf,r);
 const weights=process.env.QIBLE_DINO15||path.join(require('node:os').homedir(),'.cache','qible','dino15.onnx');
 if(!fs.existsSync(weights))return {pixels,detector:14};
 const script=path.join(__dirname,fs.existsSync(file('../tools/dino15.py'))?'../tools':'../../tools','dino15.py');
 const raw=execFileSync('python3',['-B',script,'--tokens',weights],{
  input:buf,timeout:30000,env:{...process.env,OPENBLAS_NUM_THREADS:'1'},stdio:['pipe','pipe','pipe']
 });
 if(raw.length!==576*384*4)throw Error('tokens');
 const z=new Float32Array(577*384);
 new Uint8Array(z.buffer,384*4).set(raw);
 const peak=require('./probe15.js').locate(z,{...require('./head15.json'),threshold:-Infinity});
 const P=require('./probe16.js'),q=P.decide(peak,P.measure(z,require('./head16.json'),peak,r.rows),r.x);
 q.lines=r.rows.filter((_,i)=>q.keep[i]);
 return {pixels:Number(q.lines.length>0)+2*Number(q.x!=null),detector:16,probe16:q}
}
async function screen(o){
 if(!D.safe(o)||!/\.jpe?g$/i.test(o.img))return null;
 return scan15(await download(o.img,true))
}
const schema='qible-commons/12';
async function batch(old,limit,all=catalogue(),get=download,infer=screen,log=console.log){
 const records=new Map(old.sites.map(s=>[s.key,s])),keys=new Set(all.map(m=>m.key));
 if(old.schema!==schema||records.size!==old.sites.length||old.sites.some(s=>!keys.has(s.key)||!s.rows.every(o=>o.key===s.key&&D.safe(o))))throw Error('Invalid previous feed');
 const time=m=>Date.parse(records.get(m.key)?.attempted)||0;
 const queue=all.slice().sort((a,b)=>time(a)-time(b)).slice(0,limit);
 let good=0;
 for(const m of queue){
  const prev=records.get(m.key),attempted=new Date().toISOString();
  const {rows,success,failed}=await D.search(m,get,S.dateOf);
  const prior=(prev?.rows||[]).map(o=>[14,15,16].includes(o.detector)?o:{...o,pixels:null});
  for(const o of rows){
   const p=prior.find(a=>a.hash===o.hash);
   o.pixels=p?.pixels??null;
   if(o.pixels!=null){o.detector=p.detector;if(p.detector===15)o.niche15=p.niche15;if(p.detector===16)o.probe16=p.probe16}
  }
  const picked=D.select([...rows,...prior]);
  let missed=0;
  for(const o of picked.filter(o=>o.pixels==null&&/\.jpe?g$/i.test(o.img)).slice(0,3)){
   try{
    const result=await infer(o);
    if(typeof result==='number'){o.pixels=result;o.detector=14}
    else if(result)Object.assign(o,result)
   }catch(e){if(e.message==='rate')throw e;missed++}
  }
  good+=success;
  records.set(m.key,{key:m.key,attempted,checked:success?attempted:prev?.checked||null,success,failed,missed,rows:D.select(picked)});
  log(m.city,m.key,success,failed,picked.length,picked.map(o=>o.pixels??'-').join(''))
 }
 if(!good)throw Error('All sources unavailable');
 const sites=[...records.values()],owner=new Map(),conflicts=new Set(old.conflicts||[]);
 for(const s of sites)for(const o of s.rows){
  if(owner.has(o.hash)&&owner.get(o.hash)!==s.key)conflicts.add(o.hash);
  owner.set(o.hash,s.key)
 }
 for(const s of sites)s.rows=s.rows.filter(o=>!conflicts.has(o.hash));
 return {schema,updated:new Date().toISOString(),total:all.length,conflicts:[...conflicts],sites}
}
async function main(){
 const limit=Number(process.argv[2]||28);
 if(!Number.isInteger(limit)||limit<1||limit>42)throw Error('Limit 1–42');
 const dest=file('evidence12.json'),raw=fs.existsSync(dest)?fs.readFileSync(dest,'utf8'):null;
 const next=await batch(raw?JSON.parse(raw):{schema,sites:[]},limit);
 if((fs.existsSync(dest)?fs.readFileSync(dest,'utf8'):null)!==raw)throw Error('Feed changed');
 const tmp=dest+'.'+process.pid+'.tmp';fs.writeFileSync(tmp,JSON.stringify(next)+'\n',{flag:'wx'});fs.renameSync(tmp,dest)
}
module.exports={batch,catalogue,classify,scan15,schema};
if(require.main===module)main().catch(e=>{console.error(e.message);process.exitCode=1})

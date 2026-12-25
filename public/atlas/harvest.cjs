'use strict';
const fs=require('node:fs/promises'),api=require('./scan.cjs'),E=require('./evidence9.js');
const wait=ms=>new Promise(r=>setTimeout(r,ms));
async function search(m,method){
 const [,key,,,lat,lon,category]=m;
 const prefixes={1:'Istanbul Suleymaniye Mosque Interior',2:'Sultan Ahmed Mosque',3:'Hagia Sophia interior',7:'Şehzade Mosque',9:'Istanbul Molla Zeyrek Mosque',10:'Istanbul Laleli mosque',11:'Rüstem Pasha Mosque Interior',12:'Istanbul Nuruosmaniye Mosque'};
 const q={name:{generator:'allimages',gaiprefix:prefixes[m[0]],gailimit:24},
 near:{generator:'geosearch',ggscoord:lat+'|'+lon,ggsradius:120,ggsnamespace:6,ggslimit:21},
 category:{generator:'categorymembers',gcmtitle:m[0]===3?'Category:Mihrab in Hagia Sophia':'Category:Interior of '+category,gcmtype:'file',gcmlimit:42,...([2,3].includes(m[0])?{gcmsort:'timestamp',gcmdir:'desc'}:{})}}[method];
 const params=new URLSearchParams({action:'query',...q,format:'json',prop:'imageinfo',iiprop:'url|sha1|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|DateTimeOriginal|ImageDescription'});
 const r=await fetch('https://commons.wikimedia.org/w/api.php?'+params,{headers:{'User-Agent':'Qible-Atlas/9.0 (https://qible.app)',Accept:'application/json'},signal:AbortSignal.timeout(16500),redirect:'error'});
 if(!r.ok)throw Error(r.status===429?'rate':'http');
 const j=await r.json();
 if(j.error||!j.query&&!j.batchcomplete&&j.batchcomplete!=='')throw Error('busy');
 const rows=[];
 for(const p of Object.values(j.query?.pages||{})){
  const f=p.imageinfo?.[0];if(!f?.thumburl||!/\.(jpe?g|png|webp)$/i.test(p.title))continue;
  const meta=k=>E.text(f.extmetadata?.[k]?.value);
  const row=E.accept(m,{key,method,title:p.title.slice(5),description:meta('ImageDescription'),url:api.canonical(f.descriptionurl),img:f.thumburl.split('?')[0],date:api.dateOf(meta('DateTimeOriginal')),hash:f.sha1,by:meta('Artist'),license:meta('LicenseShortName'),link:meta('LicenseUrl'),f:parseFloat(f.metadata?.find(v=>/FocalLengthIn35mm(Film)?$/i.test(v.name))?.value)},api);
  if(row)rows.push(row)
 }
 return rows
}
async function harvest(old={},get=search,delay=1100){
 const items=[],status=[],updated=new Date().toISOString();
 let blocked=false,success=0;
 for(const m of E.sites){
  const key=m[1],found=[],failed=[];
  for(const method of E.methods){
   if(blocked){failed.push(method);continue}
   try{const rows=await get(m,method);found.push(...rows);success++}
   catch(e){failed.push(method);if(e.message==='rate')blocked=true}
   if(delay)await wait(delay)
  }
  const previous=(old.items||[]).filter(o=>o.key===key);
  const selected=E.select(m,[...found,...previous],api);
  items.push(...selected);
  status.push({key,failed,count:selected.length,matched:new Set(found.map(x=>x.hash)).size,lastSuccess:failed.length===3?old.status?.find(x=>x.key===key)?.lastSuccess||null:updated});
  if(delay)console.log(m[2],selected.length,'retained, missing:',failed.join(',')||'none')
 }
 if(!success||!items.length||!status.some(r=>r.matched))throw Error('No usable results. Previous feed preserved.');
 return {schema:'qible-commons/9',updated,status,items}
}
async function main(){
 const file=process.argv[2]||__dirname+'/evidence9.json';
 let prior={};try{prior=JSON.parse(await fs.readFile(file,'utf8'));if(prior.schema!=='qible-commons/9')throw Error('Unrecognized feed')}catch(e){if(e.code!=='ENOENT')throw e}
 const feed=await harvest(prior);
 const tmp=file+'.'+process.pid+'.tmp';
 await fs.writeFile(tmp,JSON.stringify(feed,null,1)+'\n',{flag:'wx'});await fs.rename(tmp,file);
 console.log(feed.items.length,'candidates',feed.status.reduce((s,r)=>s+r.failed.length,0),'missing requests')
}
if(require.main===module)main().catch(e=>{console.error(e.message);process.exitCode=1});
module.exports={search,harvest};


// Qible | Node 22+ | node scan.cjs --ids 7,1,2,3 --providers commons,nearby,web,youtube,x,yelp --max-requests 44 --out adaylar.json
// One pass. Reuse destination to merge candidates. Default: Commons search + nearby photos, mosque 1.
// Set API keys only in the Node process environment. No media downloads.
const fs=require('node:fs/promises');
const landmarks=[
 [1,'relation:1564032','Süleymaniye Camii','Suleymaniye Mosque',41.016227,28.963952],
 [2,'relation:18055570','Sultanahmet Camii','Blue Mosque',41.005383,28.976853],
 [3,'way:109862851','Ayasofya Camii','Hagia Sophia',41.008516,28.979992],
 [7,'relation:7656706','Şehzade Camii','Sehzade Mosque',41.013835,28.957161]
];
const domains=['youtube.com','instagram.com','tiktok.com','x.com','twitter.com','yelp.com','flickr.com'];
const keys={web:'BRAVE_SEARCH_API_KEY',youtube:'YOUTUBE_API_KEY',x:'X_BEARER_TOKEN',yelp:'YELP_API_KEY'};
const clean=t=>String(t||'').replace(/<[^>]*>/g,'').replace(/\s+/g,' ').slice(0,180);
function canonical(src){
 try{
  const u=new URL(src);if(u.protocol!=='https:'||u.username||u.password)return '';
  const h=u.hostname.toLowerCase().replace(/^(m|www|mobile)\./,'').replace(/^twitter\.com$/,'x.com');
  if(h==='youtu.be'||h==='youtube.com'){
   const id=h==='youtu.be'?u.pathname.split('/')[1]:u.searchParams.get('v')||u.pathname.match(/^\/(?:shorts|live|embed)\/([\w-]+)/)?.[1];
   return /^[\w-]{11}$/.test(id)?'https://www.youtube.com/watch?v='+id:''
  }
  if(h==='x.com'){const id=u.pathname.match(/\/status\/(\d+)/)?.[1];return id?'https://x.com/i/status/'+id:''}
  if(h==='instagram.com'&&!/\/(p|reel|tv)\/[\w-]+/.test(u.pathname))return '';
  if(h==='tiktok.com'&&!/\/(?:video|photo)\/\d+/.test(u.pathname))return '';
  if(h==='yelp.com'&&!/^\/biz(?:_photos)?\//.test(u.pathname))return '';
  u.hash='';if(domains.includes(h)){u.search='';u.hostname='www.'+h}
  for(const k of [...u.searchParams.keys()])if(/^(utm_|fbclid|gclid|igsh|si$)/.test(k))u.searchParams.delete(k);
  return u.href.replace(/\/$/,'')
 }catch{return ''}
}
async function api(endpoint,params,headers={}){
 const u=new URL(endpoint);u.search=new URLSearchParams(params);
 const r=await fetch(u,{headers:{Accept:'application/json','User-Agent':'Qible-Atlas/4.0 (https://qible.app)',...headers},redirect:'error',signal:AbortSignal.timeout(16000)});
 if(!r.ok)throw Error('HTTP '+r.status);
 const v=await r.json();if(v.error||v.errors?.length&&!v.data)throw Error(v.error?.code==='cirrussearch-too-busy-error'?'busy':'API error');return v
}
function dateOf(value){
 const s=String(value||'').trim();
 const iso=s.match(/\b(\d{4})[-:](\d{2})[-:](\d{2})/);
 const en=s.match(/\b(\d{1,2}) (January|February|March|April|May|June|July|August|September|October|November|December) (\d{4})\b/i);
 if(!iso&&!en)return '';
 const d=iso?iso.slice(1).join('-'):en[3]+'-'+String(1+'jan feb mar apr may jun jul aug sep oct nov dec'.split(' ').indexOf(en[2].slice(0,3).toLowerCase())).padStart(2,'0')+'-'+en[1].padStart(2,'0');
 return Number.isFinite(Date.parse(d))&&new Date(d).toISOString().slice(0,10)===d?d:''
}
function keep(m,a){
 const folded=s=>String(s).toLocaleLowerCase('tr').replaceAll('ı','i').normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[أإآ]/g,'ا').replace(/[^\p{L}\p{N}]/gu,'');
 const t=folded(a.title+' '+(typeof a.description==='string'?a.description:''));
 if(a.dateHint&&typeof a.dateHint!=='string'||a.published&&typeof a.published!=='string')return false;
 if(a.provider==='manual')return true;
 if(/turbe|tilework|ceiling|tavan|panorama|fisheye|minaret|avlu|courtyard|exterior|aerial|dome|kubbe|disgorunum|مئذنة|قبة|خارجية/.test(t))return false;
 if(['commons','nearby'].includes(a.provider)&&!/prayer|interior|mihrab|inside|mihrap|icmekan|hali|carpet|saf|musalla|camiiici|محراب|سجاد|مصلى|داخلي|منالداخل/.test(t))return false;
 const captured=dateOf(a.dateHint),published=dateOf(a.published);
 const today=new Date().toISOString().slice(0,10);
 if(captured>today||published>today||a.published&&!published||a.dateHint&&!captured&&/^\d{4}[-:]\d{2}[-:]\d{2}/.test(a.dateHint))return false;
 const year=String(a.dateHint||'').match(/\b(?:19|20)\d\d\b/)?.[0];
 const evidence=captured||year||published;
 if(captured&&published&&published<captured)return false;
 if(captured&&/\bin (19|20)\d\d\b/i.test(a.title)&&!a.title.includes(captured.slice(0,4)))return false;
 if(m[0]===2&&(/ayasofya|hagiasophia/.test(t)||evidence&&evidence<'2023-04-20'))return false;
 if(m[0]===3&&(/littlehagiasophia|kucukayasofya/.test(t)||evidence&&evidence<'2020-07-24'))return false;
 if([2,3].includes(m[0])&&['commons','nearby'].includes(a.provider)&&!captured)return false;
 const words=({1:['suleymaniye','suleiman'],2:['sultanahmet','sultanahmed','bluemosque'],3:['hagiasophia','ayasofya','ayasofia'],7:['sehzade','shehzade','shehzadi','shehzadeh']})[m[0]]||[m[2],m[3]].filter(Boolean).map(v=>v.split(/\s+/).map(folded).filter(x=>x&&!/^(mosque|masjid|camii?|mescidi|جامع|مسجد|the|of|al|grand|central|merkez|ismi|isimsiz|unnamed|ulu)$/.test(x)).join(''));
 return words.some(w=>w.length>=3&&t.includes(w))
}
async function query(provider,m,n,env=process.env,call=api){
 const [,key,tr,en,lat,lng,region="Istanbul"]=m,term=`"${en}" ${region} interior`;
 const row=(url,title,date='',extra={})=>({key,url:canonical(url),title:clean(title),published:String(date||'').slice(0,10),provider,review:'candidate',...extra});
 if(provider==='commons'||provider==='nearby'){
  const scope=provider==='nearby'?{generator:'geosearch',ggscoord:lat+'|'+lng,ggsradius:120,ggsnamespace:6,ggslimit:n*4}:{generator:'search',gsrsearch:en+' '+region+' interior mihrab',gsrnamespace:6,gsrlimit:n};
  const v=await call('https://commons.wikimedia.org/w/api.php',{action:'query',...scope,format:'json',prop:'imageinfo',iiprop:'url|extmetadata',iiextmetadatafilter:'DateTimeOriginal|LicenseShortName|ImageDescription'});
  return Object.values(v.query?.pages||{}).filter(p=>p.imageinfo?.[0]?.descriptionurl&&/\.(jpe?g|webp|png)$/i.test(p.title)).map(p=>{
   const f=p.imageinfo[0];return row(f.descriptionurl,p.title.slice(5),'',{description:clean(f.extmetadata?.ImageDescription?.value),dateHint:clean(f.extmetadata?.DateTimeOriginal?.value),license:clean(f.extmetadata?.LicenseShortName?.value)})})
 }
 if(provider==='youtube'){
  const v=await call('https://www.googleapis.com/youtube/v3/search',{part:'snippet',type:'video',q:term,maxResults:n,order:'relevance'},{'X-Goog-Api-Key':env.YOUTUBE_API_KEY});
  return (v.items||[]).map(a=>row('https://www.youtube.com/watch?v='+a.id.videoId,a.snippet.title,a.snippet.publishedAt))
 }
 if(provider==='x'){
  const v=await call('https://api.x.com/2/tweets/search/recent',{query:`("${tr}" OR "${en}") (mihrap OR halı OR interior OR mihrab) has:media -is:retweet`,max_results:10,'tweet.fields':'created_at'},{Authorization:'Bearer '+env.X_BEARER_TOKEN});
  return (v.data||[]).slice(0,n).map(a=>row('https://x.com/i/status/'+a.id,a.text||'',a.created_at))
 }
 if(provider==='yelp'){
  const v=await call('https://api.yelp.com/v3/businesses/search',{latitude:lat,longitude:lng,term:tr,radius:180,limit:n},{Authorization:'Bearer '+env.YELP_API_KEY});
  return (v.businesses||[]).filter(b=>b.distance<=180).map(b=>row(b.url,b.name,'',{distance:Math.round(b.distance)}))
 }
 const domain=provider.slice(4);
 if(!domains.includes(domain))throw Error('domain');
 const v=await call('https://api.search.brave.com/res/v1/web/search',{q:`site:${domain} ("${tr}" OR "${en}") ${region} (mihrap OR halı OR interior OR carpet)`,count:n,safesearch:'moderate',text_decorations:false},{'X-Subscription-Token':env.BRAVE_SEARCH_API_KEY});
 return (v.web?.results||[]).filter(a=>{try{const h=new URL(a.url).hostname;return h===domain||h.endsWith('.'+domain)}catch{return false}}).map(a=>row(a.url,a.title))
}
async function main(args){
 const get=(key,def)=>args.includes(key)?args[args.indexOf(key)+1]:def;
 const dest=get('--out','qible-adaylar.json'),limit=Number(get('--limit','5')),cap=Number(get('--max-requests','12'));
 if(!dest?.endsWith('.json')||!Number.isInteger(limit)||limit<1||limit>10||!Number.isInteger(cap)||cap<1||cap>200)throw Error('Check --out (.json), --limit (1–10), --max-requests (1–200)');
 const ids=get('--ids','1').split(',').map(Number),catalog=get('--catalog',null);
 const all=catalog?JSON.parse(await fs.readFile(catalog,'utf8')):landmarks;
 const chosen=[...new Set(ids)].map(id=>all.find(row=>row[0]===id));
 if(chosen.some(m=>!m))throw Error('Check --ids. Use --catalog for other mosques.');
 const providers=[...new Set(get('--providers','commons,nearby').split(','))].flatMap(k=>k==='web'?domains.map(d=>'web:'+d):[k]);
 let rows=new Map(),status=[],calls=0;
 try{const old=JSON.parse(await fs.readFile(dest,'utf8'));if(old.schema!=='qible-candidates/1'||!Array.isArray(old.items))throw Error('Unrelated output file');for(const a of old.items){const m=all.find(m=>m[1]===a.key);if(!m||keep(m,a))rows.set(a.key+'|'+canonical(a.url),a)}}catch(e){if(e.code!=='ENOENT')throw e}
 for(const m of chosen)for(const provider of providers){
  const k=provider.split(':')[0],report={key:m[1],provider};
  if(!['commons','nearby',...Object.keys(keys)].includes(k))throw Error('Unknown provider');
  if(keys[k]&&!process.env[keys[k]])report.status='missing '+keys[k];
  else if(calls>=cap)report.status='budget';
  else try{
   if(calls++)await new Promise(r=>setTimeout(r,1100));
   let items=(await query(provider,m,limit)).filter(x=>x.url);
   report.rejected=items.filter(a=>!keep(m,a)).length;items=items.filter(a=>keep(m,a)).slice(0,limit);
   for(const a of items)rows.set(a.key+'|'+a.url,{...a,discovered:new Date().toISOString()});
   report.status=items.length?'ok':'empty';report.count=items.length
  }catch(e){report.status=/^HTTP \d+$/.test(e.message)?e.message:e.message==='busy'?'busy':e.name==='TimeoutError'?'timeout':'unavailable'}
  status.push(report);console.log(m[2],provider,report.status,report.count??'')
 }
 const output={schema:'qible-candidates/1',updated:new Date().toISOString(),calls,status,items:[...rows.values()]};
 const tmp=dest+'.'+process.pid+'.tmp';await fs.writeFile(tmp,JSON.stringify(output,null,2),{flag:'wx'});await fs.rename(tmp,dest)
}
module.exports={dateOf,keep,canonical,query,landmarks,main};
if(require.main===module)main(process.argv.slice(2)).catch(e=>{console.error(e.message);process.exitCode=1})

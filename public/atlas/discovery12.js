// Public Wikimedia metadata only. A visual hit never implies identity or direction.
const Discovery12=(()=>{
 const E=typeof Evidence9!=='undefined'?Evidence9:require('./evidence9.js');
 const clean=E.text,fold=s=>clean(s).toLowerCase().replaceAll('ı','i').normalize('NFD').replace(/\p{M}/gu,'').replace(/[أإآ]/g,'ا').replace(/[^\p{L}\p{N}]+/gu,' ').trim();
 const inner=/interior|interieur|innenraum|innenansicht|innenaufnahme|gebetsraum|gebetssaal|prayer hall|prayer room|prayer rows?|mihrab|mihrap|minbar|minber|carpet|prayer rug|inside|salle de priere|hal[ıi] |ic mekan|camii? ici|unutrasnjost|enterijer|dalam masjid|محراب|من الداخل|سجاد|مصلى|داخل المسجد|礼拝室|礼拝堂|内部|داخلية|интерьер/iu;
 const outer=/facade|exterior|courtyard|aerial|outside|street view|fish ?eye|panorama|ceiling|kronleuchter|fenster|lustre|garten|jardin|garden|clock|chandelier|calligraph|sarcophag|mausoleum|detail of|window|avlu|avize|kubbe|tavan|minaret|minare |vitray|dome|kuppel|vorderansicht|aussen|coupole|vitrail|قبة|مئذنة|外観|天井/u;
 const exclude=new Set('mosque masjid mosquee moschee camii cami jami mescidi dzamija mosquees islamic center centre the of de la du al el grand grande central yeni unnamed isimsiz merkez مسجد جامع الجامع'.split(' '));
 const validDate=s=>/^\d{4}-\d\d-\d\d$/.test(s)&&Number.isFinite(Date.parse(s))&&new Date(s).toISOString().startsWith(s)&&Date.parse(s)<=Date.now();
 function site(p){
  const t=p.tags||{},key=p.type+':'+p.id;
  if(!/^(way|relation|node):[1-9]\d*$/.test(key)||p.aux||t['tower:type']==='minaret'||!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||Math.abs(p.lat)>90||Math.abs(p.lng)>180)return null;
  const cat=clean(({Q1811339:'London Central Mosque',Q1710283:'Tokyo Mosque',Q392564:'Grand Mosque of Paris'})[t.wikidata]||t.wikimedia_commons||p.wiki?.commons).replace(/^Category:/i,'').replaceAll('_',' ');
  const aliases=[...new Set([cat,p.wiki?.en,t['name:en'],t.name,t['name:tr'],t['name:ar'],p.n].map(clean).filter(Boolean))];
  return {key,cat,aliases,wd:/^Q\d+$/.test(t.wikidata)?t.wikidata:'',lat:+p.lat.toFixed(6),lng:+p.lng.toFixed(6),city:p.foreign?p.d:'İstanbul',name:p.n||t.name||''}
 }
 function match(m,s){
  const words=fold(s).replaceAll(' ','');
  return m.aliases.some(name=>{
   const id=fold(name).split(' ').filter(w=>!exclude.has(w)).join('');
   return id.length>=3&&words.includes(id)
  })
 }
 function distance(m,g){
  if(!g||!Number.isFinite(g.lat)||!Number.isFinite(g.lon))return null;
  const r=Math.PI/180;
  return 12742000*Math.asin(Math.min(1,Math.hypot(Math.sin((g.lat-m.lat)*r/2),Math.cos((g.lat+m.lat)*r/2)*Math.sin((g.lon-m.lng)*r/2))))
 }
 function safe(o){
  if(o?.detector===16){
   const q=o.probe16,f=v=>Number.isFinite(v)&&v>=0&&v<=1;
   if(!q||![q.x,q.reviewX].every(x=>x===null||f(x))||q.x!=null&&q.reviewX!=null||!f(q.peakY)||![q.context16,q.score15].every(Number.isFinite))return false;
   if(!Array.isArray(q.keep)||q.keep.length>3||!q.keep.every(x=>typeof x==='boolean')||!Array.isArray(q.lines)||q.lines.length!==q.keep.filter(Boolean).length||!q.lines.every(l=>Array.isArray(l)&&l.length===4&&l.every(f)))return false;
   if(o.pixels!==Number(q.lines.length>0)+2*Number(q.x!=null))return false
  }
  if(o?.detector===15&&(o.niche15!==null&&(!Number.isFinite(o.niche15)||o.niche15<0||o.niche15>1)||!!(o.pixels&2)!==(o.niche15!=null)))return false;
  if(!o||o.review!=='candidate'||!['category','room','near'].includes(o.method)||!/^https:\/\/commons\.wikimedia\.org\/wiki\/File:[^?#"<>\\]+$/.test(o.url)||!E.photo(o.img)||!(/^[a-f0-9]{40}$/.test(o.hash)))return false;
  if(typeof o.date!=='string'||typeof o.floor!=='boolean'||typeof o.front!=='boolean'||!o.title||!o.by||![o.title,o.by,o.license].every(s=>typeof s==='string'&&s===clean(s))||!(/^(CC BY(-SA)? [1-4]\.0|CC0( 1.0)?|Public domain)$/i.test(o.license)))return false;
  if(o.link&&!E.credit(o.link)||o.date&&!validDate(o.date)||o.f!=null&&!(Number.isFinite(o.f)&&o.f>=12&&o.f<=250))return false;
  return o.pixels==null||Number.isInteger(o.pixels)&&o.pixels>=0&&o.pixels<=3
 }
 function fromPage(m,p,method,dateOf){
  const f=p.imageinfo?.[0];if(!f?.thumburl||p.ns!==6||!(/\.(jpeg|jpg|png|webp)$/i.test(p.title)))return null;
  const meta=k=>clean(f.extmetadata?.[k]?.value),title=clean(p.title.slice(5)),description=meta('ImageDescription'),s=fold(title+' '+description),d=distance(m,p.coordinates?.[0]);
  if(d!==null&&d>300||outer.test(fold(title))||method!=='room'&&!inner.test(s))return null;
  if(method==='near'&&(d==null||d>125||!match(m,title+' '+description)))return null;
  const focal=parseFloat(f.metadata?.find(v=>/FocalLengthIn35mm(Film)?$/i.test(v.name))?.value);
  const o={key:m.key,title,by:meta('Artist'),hash:f.sha1,url:f.descriptionurl,img:f.thumburl.split('?')[0],date:dateOf(meta('DateTimeOriginal'))||'',license:meta('LicenseShortName'),link:E.credit(meta('LicenseUrl'))?meta('LicenseUrl'):'',method,review:'candidate',f:focal>=12&&focal<=250?focal:null,floor:/carpet|prayer rug|prayer row|hali |saflar|سجاد/.test(s),front:/mihrab|mihrap|محراب|qibla wall/.test(s)};
  return safe(o)?o:null
 }
 const priority=o=>(o.pixels===3?25:o.pixels&1?14:o.pixels&2?7:0)+(o.floor?6:0)+(o.front?4:0)+(o.method==='room'?3:0)+(o.date?2:0)+(o.f?1:0);
 function select(rows,max=6){
  const seen=new Set();
  return rows.filter(safe).sort((a,b)=>priority(b)-priority(a)||b.date.localeCompare(a.date)||a.hash.localeCompare(b.hash)).filter(o=>{
   if(seen.has(o.hash)||seen.has(o.url))return false;
   seen.add(o.hash);seen.add(o.url);return true
  }).slice(0,max)
 }
 const info={action:'query',format:'json',origin:'*',maxlag:5,prop:'imageinfo|coordinates',iiprop:'url|sha1|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|DateTimeOriginal|ImageDescription'};
 async function search(m,request,dateOf){
  let cat=m.cat,failed=0,success=0,queries=0;const rows=[],rooms=[];
  async function run(url,method){
   queries++;
   try{
    const j=await request(url);
    if(method==='wd'){
     if(!j.entities?.[m.wd])throw Error('metadata');
     cat=clean(j.entities[m.wd].sitelinks?.commonswiki?.title?.match(/^Category:(.+)$/)?.[1]);return
    }
    if(['ratelimited','maxlag'].includes(j?.error?.code))throw Error('rate');
    if(!j||j.error||!j.query&&!('batchcomplete' in j))throw Error('api');
    for(const p of Object.values(j.query?.pages||{})){
     if(p.ns===14&&inner.test(fold(p.title))&&!outer.test(fold(p.title)))rooms.push(p.title);
     const o=fromPage(m,p,method,dateOf);if(o)rows.push(o)
    }
    success++
   }catch(e){if(e.message==='rate'||e.name==='AbortError')throw e;failed++}
  }
  const api=params=>'https://commons.wikimedia.org/w/api.php?'+new URLSearchParams({...info,...params});
  const category=t=>api({generator:'categorymembers',gcmtitle:t,gcmtype:'file|subcat',gcmlimit:45});
  if(!cat&&m.wd)await run('https://www.wikidata.org/w/api.php?'+new URLSearchParams({action:'wbgetentities',format:'json',origin:'*',ids:m.wd,props:'sitelinks',sitefilter:'commonswiki'}),'wd');
  if(cat){
   await run(category('Category:'+cat),'category');
   if(rooms.length){
    const hall=t=>/prayer hall|salle de priere|gebetshalle|مصلى/.test(fold(t));
    const first=rooms.find(hall)||rooms[0];
    await run(category(first),'room');
    const nested=rooms.find(t=>t!==first&&hall(t));
    if(nested&&!hall(first)){
     const n=rows.length;
     await run(category(nested),'room');
     if(rows.length-n>=3)rows.splice(0,n)
    }
   }
   else if(rows.length<2)await run(category('Category:Interior of '+cat),'room')
  }
  if(rows.length<3)await run(api({generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:125,ggsnamespace:6,ggslimit:25}),'near');
  return {rows:select(rows,12),failed,success,queries}
 }
 return {site,search,select,fromPage,match,safe,validDate,priority}
})();
if(typeof module==='object')module.exports=Discovery12;

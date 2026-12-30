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
 // A matching category alone is insufficient when the title names a different building.
 function hold27(m,o){
  const title=fold(o.title),q=o.probe16;
  if(!m||m.key!==o.key)return 'site';
  if(q?.scene27<0||outer.test(title))return 'outside';
  const names=[m.name,m.cat,...(m.aliases||[])].filter(Boolean);
  const tokens=s=>fold(s).split(' ').filter(t=>t.length>=4&&!exclude.has(t)&&!['pasha','pasa','ulu','mosque','interior','cami','galeri','mescit','turkey','istanbul'].includes(t));
  const common=names.some(n=>tokens(n).some(t=>tokens(title).includes(t)));
  if(/\b(mosque|camii?|mescidi|masjid|mosquee)\b/.test(title)&&!common&&!match({aliases:names},title))return 'site';
  if(o.method!=='room'&&!inner.test(title)&&!o.floor&&!q?.lines?.length&&q?.x==null)return 'detail';
  if(q?.scene27<1&&o.method!=='room')return 'outside';
  return null
 }
 function safe(o){
  if(o?.detector===27){
   const q=o.probe16;
   if(!q||!['stable','ceiling','extent','pair'].includes(q.action27)||!Number.isFinite(q.scene27)||!Number.isFinite(q.spatial27)||q.spatial27<0||q.spatial27>1)return false;
   const changed=q.action27!=='stable';
   if(changed&&(q.prior27!==null||q.action26!=='stable'||q.action25==='door'||q.scene27<1||!Number.isFinite(q.x)||q.x<0||q.x>1||q.reviewX!==null||!!(q.method17==='sky')!==(q.action27==='ceiling')))return false;
   if(!changed&&q.x!==q.prior27)return false;
   if(q.action27==='pair'){
    const p=q.support27;
    if(!/^[0-9a-f]{40}$/.test(p?.hash)||p.hash===o.hash||!Number.isInteger(p.matches)||p.matches<15||p.matches>576||!Number.isFinite(p.residual)||p.residual<0||p.residual>.033)return false
   }else if(q.support27!=null)return false;
   if(!Array.isArray(q.lines)||o.pixels!==Number(q.lines.length>0)+2*Number(q.x!=null))return false;
   return safe({...o,detector:26,pixels:Number(q.lines.length>0)+2*Number(q.prior27!=null),probe16:{...q,x:q.prior27}})
  }
  if([16,17,23,24,25,26].includes(o?.detector)){
   const q=o.probe16,f=v=>Number.isFinite(v)&&v>=0&&v<=1;
   if(!q||![q.x,q.reviewX].every(x=>x===null||f(x))||q.x!=null&&q.reviewX!=null||!f(q.peakY)||![q.context16,q.score15].every(Number.isFinite))return false;
   if(!Array.isArray(q.keep)||q.keep.length>3||!q.keep.every(x=>typeof x==='boolean')||!Array.isArray(q.lines)||q.lines.length!==q.keep.filter(Boolean).length||!q.lines.every(l=>Array.isArray(l)&&l.length===4&&l.every(f)))return false;
   if(o.detector===26){
    if(!["stable","side","small","close"].includes(q.action26)||q.action26==="stable"&&q.prior26!==q.x||q.action26!=="stable"&&(q.x==null||q.prior26!==null||q.action25!=="stable"||q.method17==="sky"))return false
   }
   if(o.detector>=25){
    if(!['stable','door','aligned','arch','flanked'].includes(q.action25))return false;
    if(q.action25==='door'&&(q.x!=null||q.reviewX==null)||['aligned','arch','flanked'].includes(q.action25)&&q.x==null)return false;
    if(!Array.isArray(q.features25)||q.features25.length>5||!q.features25.every(a=>['b','w','c','d'].includes(a?.type)&&Array.isArray(a.box)&&a.box.length===4&&a.box.every(f)&&a.box[1]<a.box[3]&&a.box[2]>0&&Number.isInteger(a.n)&&a.n>0&&a.n<=576&&Number.isFinite(a.score)&&Number.isFinite(a.peak)))return false
   }
   if([24,25,26].includes(o.detector)){
    if(typeof q.rows24!=='boolean'||q.rows24&&!q.rows23)return false;
    const v=q.views24,hit=['detail','spatial'].includes(q.action24);
    if(!hit&&!['stable','abstain'].includes(q.action24)||(o.detector===24||q.action25==='stable')&&(hit&&q.x==null||q.action24==="abstain"&&q.x!=null&&(o.detector!==26||q.action26==="stable")))return false;
    if(!Array.isArray(v)||v.length!==(q.action24==='stable'?0:2)||!v.every(a=>Array.isArray(a)&&a.length===7&&a.every(Number.isFinite)&&[0,1,4,5].every(i=>f(a[i]))))return false
   }
   if([23,24,25,26].includes(o.detector)&&(!['stable','hold','recover'].includes(q.action23)||!Number.isFinite(q.score23)||!Array.isArray(q.suggestions23)||![0,2].includes(q.suggestions23.length)||q.rows23!==!!q.suggestions23.length||q.rows23&&q.lines.length||!q.suggestions23.every(l=>Array.isArray(l)&&l.length===4&&l.every(f))))return false;
   if([17,23,24,25,26].includes(o.detector)&&(!Array.isArray(q.views17)||![0,2].includes(q.views17.length)||!q.views17.every(r=>Array.isArray(r)&&r.length===4&&r.every(Number.isFinite)&&f(r[0])&&f(r[1]))||![undefined,'crop','detail','light','sky','review'].includes(q.method17)))return false;
   if(o.pixels!==Number(q.lines.length>0)+2*Number(q.x!=null))return false
  }
  if(o?.detector===15&&(o.niche15!==null&&(!Number.isFinite(o.niche15)||o.niche15<0||o.niche15>1)||!!(o.pixels&2)!==(o.niche15!=null)))return false;
  if(!o||o.review!=='candidate'||!['category','room','near'].includes(o.method)||!/^https:\/\/commons\.wikimedia\.org\/wiki\/File:[^?#"<>\\]+$/.test(o.url)||!E.photo(o.img)||!(/^[a-f0-9]{40}$/.test(o.hash)))return false;
  if(typeof o.date!=='string'||typeof o.floor!=='boolean'||typeof o.front!=='boolean'||!o.title||!o.by||![o.title,o.by,o.license].every(s=>typeof s==='string'&&s===clean(s))||!(/^(CC BY(-SA)? [1-4]\.0|CC0( 1.0)?|Public domain)$/i.test(o.license)))return false;
  if(o.link&&!E.credit(o.link)||o.date&&!validDate(o.date)||o.f!=null&&!(Number.isFinite(o.f)&&o.f>=12&&o.f<=250))return false;
  return o.pixels==null||Number.isInteger(o.pixels)&&o.pixels>=0&&o.pixels<=3
 }
 // Keep physical focal length separate from the diagonal 35 mm equivalent.
 function camera94(info,parseDate){
  const entries=Array.isArray(info.metadata)?info.metadata:[];
  const value=name=>entries.find(m=>m?.name===name)?.value;
  const num=v=>{
   const m=String(v??'').trim().match(/^(\d+(?:\.\d+)?)(?:\/(\d+))?(?:\s*mm)?$/i);
   return m?Number(m[1])/Number(m[2]??1):NaN
  };
  const valid=f=>Number.isFinite(f)&&f>=12&&f<=250;
  const direct=entries.filter(m=>/^FocalLengthIn35mm(?:Film)?$/i.test(m?.name)).map(m=>num(m.value)).filter(valid);
  const f=direct.length&&direct.every(x=>x===direct[0])?direct[0]:null;
  const day=v=>{
   const s=String(v||'').trim();
   if(!/^\d{4}[:-]\d\d[:-]\d\d(?:[ T]\d\d:\d\d:\d\d(?:\.\d+)?(?:Z|[+-]\d\d:\d\d)?)?$/.test(s))return '';
   const d=s.slice(0,10).replaceAll(':','-');
   return validDate(d)?d:''
  };
  const raw=day(value('DateTimeOriginal')),label=clean(info.extmetadata?.DateTimeOriginal?.value||'');
  const alt=day(label)||(/^\d{1,2} [a-z]+ \d{4}$/i.test(label)&&parseDate?.(label))||'';
  const date=raw&&alt&&raw!==alt?'':raw||(validDate(alt)?alt:'');
  // Focal-plane sampling can describe the original sensor even after editing.
  // Return a manual hint only; never feed this estimate into automatic fits.
  const unit=({2:25.4,3:10,4:1,5:.001})[value('FocalPlaneResolutionUnit')];
  const x=num(value('FocalPlaneXResolution')),y=num(value('FocalPlaneYResolution'));
  const lens=num(value('FocalLength')),diagonal=unit*Math.hypot(info.width/x,info.height/y);
  const guess=lens*Math.hypot(36,24)/diagonal;
  const hint=!direct.length&&info.width>0&&info.height>0&&Math.abs(x/y-1)<.04&&diagonal>=4&&diagonal<=65&&valid(guess)?Math.round(guess*10)/10:null;
  return {date,f,focusHint94:hint}
 }
 function fromPage(m,p,method,dateOf){
  const f=p.imageinfo?.[0];if(!f?.thumburl||p.ns!==6||!(/\.(jpeg|jpg|png|webp)$/i.test(p.title)))return null;
  const meta=k=>clean(f.extmetadata?.[k]?.value),title=clean(p.title.slice(5)),description=meta('ImageDescription'),s=fold(title+' '+description),d=distance(m,p.coordinates?.[0]);
  if(d!==null&&d>300||outer.test(fold(title))||method!=='room'&&!inner.test(s))return null;
  if(method==='near'&&(d==null||d>125||!match(m,title+' '+description)))return null;
  const camera=camera94(f,dateOf);
  const o={key:m.key,title,by:meta('Artist'),hash:f.sha1,url:f.descriptionurl,img:f.thumburl.split('?')[0],...camera,license:meta('LicenseShortName'),link:E.credit(meta('LicenseUrl'))?meta('LicenseUrl'):'',method,review:'candidate',floor:/carpet|prayer rug|prayer row|hali |saflar|سجاد/.test(s),front:/mihrab|mihrap|محراب|qibla wall/.test(s)};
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
 const info={action:'query',format:'json',origin:'*',maxlag:5,prop:'imageinfo|coordinates',iiprop:'url|sha1|size|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|DateTimeOriginal|ImageDescription'};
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
 return {camera94,hold27,site,search,select,fromPage,match,safe,validDate,priority}
})();
if(typeof module==='object')module.exports=Discovery12;

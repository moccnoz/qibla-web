// Resolve one public building at a time. Source coordinates are never device coordinates.
const Live67=(()=>{
 const E=typeof Evidence9==='undefined'?require('./evidence9.js'):Evidence9;
 const D=typeof Discovery12==='undefined'?require('./discovery12.js'):Discovery12;
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const rules=typeof Holds67==='undefined'?require('./holds67.js'):Holds67;
 // Rejected V66 covers: indoor view, hidden facade, unclear building and name conflict.
 const rejectedCovers=new Set(['961d6d0c071179860dc52e898abd02fd505f85e1','5c29a87dbb76ef8c1f7fc0459362a57ec8218886','51c1925209c1b088c869a0c88cf66d8a76888713','5c47eda2a4e8dd37fa3634b9727aa9dd6be41167']);
 const held=new Set(rules.held),sites=new Set(rules.sites),decisions=new Map(rules.allow.map(([hash,key,kind])=>[hash,{key,kind}]));
 function permitted(key,o,kind){
  const d=decisions.get(o.hash);
  return !(kind==='exterior'&&rejectedCovers.has(o.hash))&&!held.has(o.hash)&&(!d||d.key===key&&d.kind===kind)&&!(kind==='interior'&&sites.has(key))
 }
 const rear=o=>/entrance side|towards (the )?(entrance|back)|rear wall|back wall|exit side|giris tarafi|giris yonu|arka duvar|entree principale/.test(P.fold(o.title||''));
 function screen(o,pred){
  const back=rear(o),steps=o.hash==='1e454dad10a5f87c7c96838ecc0a99a2c43127fa';
  if(!back&&!steps)return pred;
  return {...pred,x:back?null:pred.x,features11:back?pred.features11?.filter(f=>f.type!=='m')||[]:pred.features11,refs:[],rows:steps?[]:pred.rows,angle:steps?null:pred.angle}
 }
 const Q=/^Q[1-9]\d{0,12}$/;
 const wiki=(params,host='www.wikidata.org')=>'https://'+host+'/w/api.php?'+new URLSearchParams({format:'json',origin:'*',maxlag:5,...params});
 const wd=params=>wiki({action:'wbgetentities',...params});
 const val=(entity,k)=>{
  const a=(entity?.claims?.[k]||[]).filter(o=>o.rank!=='deprecated'&&o.mainsnak?.datavalue);
  return (a.some(o=>o.rank==='preferred')?a.filter(o=>o.rank==='preferred'):a).map(o=>o.mainsnak.datavalue.value)
 };
 const gap=(p,lat,lng)=>Math.hypot(lat-p.lat,(lng-p.lng)*Math.cos(p.lat*Math.PI/180))*111200;
 function years(e,k){
  return [...new Set(val(e,k).filter(o=>o.precision>=9&&/^\+\d{4,}-/.test(o.time)).map(o=>+o.time.slice(1).split('-')[0]).filter(y=>y>=1&&y<=new Date().getFullYear()))].join(' / ')
 }
 function label(e,lang){
  for(const l of [lang,lang.split('-')[0],'en','tr'])if(e?.labels?.[l]?.value)return E.text(e.labels[l].value);
  return ''
 }
 const file=s=>typeof s==='string'&&s.length<230&&!/[|#<>]/.test(s)&&/\.(jpe?g|png|webp)$/i.test(s)?s.replace(/^File:/i,'').replaceAll('_',' ').normalize('NFC'):'';
 const reject=/detail|aerial|drawing|engraving|inscription|panorama|window|ceiling|clock|tomb|grave|minaret|chandelier|plaque|plan |map |postcard|fountain|courtyard|avlu|garden|calligraphy|vitray|sarcophag|ruins|graveyard|turbesi|kubbe|cenaze/;
 const inside=/interior|interieur|innen|salle de priere|inside|prayer hall|mihrab|mihrap|minbar|carpet|ic mekan|camii? ici|unutrasnjost|محراب|内部|礼拝/;
 function classify(m,page,direct='',category=false){
  const f=page.imageinfo?.[0],title=file(page.title),g=page.coordinates?.[0];
  if(page.ns!==6||!f||!title||!f.thumburl||!f.extmetadata||!(f.width>=460&&f.height>=320))return;
  const meta=k=>E.text(f.extmetadata[k]?.value),text=P.fold(title+' '+meta('ImageDescription'));
  if(g&&(!Number.isFinite(g.lat)||!Number.isFinite(g.lon)||gap(m,g.lat,g.lon)>300))return;
  if(!direct&&!D.match(m,title+' '+meta('ImageDescription')))return;
  if(!category&&!direct&&(!g||gap(m,g.lat,g.lon)>100))return;
  if(direct==='interior'||inside.test(text)){
   const o=D.fromPage(m,page,'room',()=>null);
   if(o&&!D.hold27(m,o))return {...o,kind:'interior',live67:true};
   return
  }
  if(reject.test(P.fold(title))||f.width/f.height<.55||f.width/f.height>2.65)return;
  if(!direct&&!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee|清真寺|مسجد/.test(text))return;
  const o={key:m.key,title,by:meta('Artist'),license:meta('LicenseShortName'),link:meta('LicenseUrl'),url:f.descriptionurl,hash:f.sha1,img:f.thumburl.split('?')[0],kind:'exterior',method:'category',date:'',floor:false,front:false,review:'candidate',live67:true,meta:{w:f.width,h:f.height,x:.5,y:.49,quality:1},contain66:f.width/f.height<1.48};
  if(!E.credit(o.link))o.link=({'CC0':'https://creativecommons.org/publicdomain/zero/1.0/','Public domain':'https://creativecommons.org/publicdomain/mark/1.0/'})[o.license]||'';
  if(!o.link||!D.safe(o))return;
  return o
 }
 const api=options=>wiki({action:'query',prop:'imageinfo|coordinates',iiprop:'url|sha1|size|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|ImageDescription',...options},'commons.wikimedia.org');
 const clean=s=>typeof s==='string'?E.text(s):'';
 const allowed=p=>p&&!p.city&&p.tags?.['tower:type']!=='minaret'&&!['private','no'].includes(p.tags?.access)&&/^(node|way|relation):[1-9]\d{0,14}$/.test(p.type+':'+p.id)&&Number.isFinite(p.lat)&&Number.isFinite(p.lng)&&Math.abs(p.lat)<86&&Math.abs(p.lng)<=180;
 async function get(url,signal){
  const res=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',redirect:'error',signal:AbortSignal.any([signal,AbortSignal.timeout(7500)])});
  if([429,503].includes(res.status))throw Error('rate');
  if(!res.ok||Number(res.headers.get('content-length'))>5500000)throw Error('offline');
  const raw=await res.text();if(raw.length>5500000)throw Error('size');
  const data=JSON.parse(raw);if(data.error)throw Error(['maxlag','ratelimited'].includes(data.error.code)?'rate':'response');
  return data
 }
 async function resolve(p,language,signal,request=get,emit=()=>{},deep=()=>false){
  if(!allowed(p))throw Error('site');
  const lang=language.toLowerCase(),langs=[...new Set([lang,lang.split('-')[0],'en','tr'])].join('|');
  const r={wiki:{},tags:{},interior:[],exterior:[],errors:0,sources:[]};
  const paused=new Set();let limited=false;
  async function ask(url){
   signal.throwIfAborted();const host=new URL(url).hostname;if(paused.has(host))return;
   try{const j=await request(url,signal);signal.throwIfAborted();return j}
   catch(e){signal.throwIfAborted();r.errors++;if(e.message==='rate'){paused.add(host);if(host==='commons.wikimedia.org')r.rate=limited=true}}
  }
  const key=p.type+':'+p.id;
  let tags={...p.tags};
  async function osm(){
   const o=(await ask('https://api.openstreetmap.org/api/0.6/'+p.type+'/'+p.id+'.json'))?.elements?.find(o=>o.type===p.type&&String(o.id)===String(p.id));
   if(o?.tags&&P.kind(o.tags)&&!(p.type==='node'&&!(gap(p,o.lat,o.lon)<70))){
    if(Q.test(tags.wikidata)&&Q.test(o.tags.wikidata)&&tags.wikidata!==o.tags.wikidata){r.mismatch=true;return}
    for(const k of ['wikidata','wikipedia','wikimedia_commons','start_date','building:start_date','architect','building:architect','architectural_style','building:style','operator','patron','renovated','access','name','name:en','name:tr','image'])if(clean(o.tags[k]))r.tags[k]=clean(o.tags[k]);
    tags={...tags,...r.tags};r.sources.push('OSM');
    if(!allowed({...p,tags}))return r
   }
  }
  const osmJob=osm().catch(()=>{r.errors++});
  if(!Q.test(tags.wikidata))await osmJob;
  if(!allowed({...p,tags}))return r;
  const m=D.site({...p,aux:false,tags}),wp=tags.wikipedia?.match(/^([a-z]{2,3}):([^|]{1,190})$/);
  let id=m.wd,entity;
  if(!id&&!wp&&!limited){
   const langFor={TR:'tr',FR:'fr',DE:'de',CN:'zh',HK:'zh',AT:'de',EG:'ar',SA:'ar',ID:'id',MY:'ms'};
   const language=(!p.foreign?'tr':langFor[p.cc])||'en';
   const names=new Set(m.aliases.map(P.fold).filter(n=>n.length>=6&&D.match(m,n)&&!(/isimsiz|unnamed|unknown/.test(n))));
   if(names.size){
    const nearby=await ask(wiki({action:'query',generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:100,ggslimit:8,ggsnamespace:0,prop:'pageprops',ppprop:'wikibase_item'},language+'.wikipedia.org'));
    const hits=Object.values(nearby?.query?.pages||{}).filter(a=>names.has(P.fold(a.title))&&Q.test(a.pageprops?.wikibase_item));
    if(hits.length===1){id=hits[0].pageprops.wikibase_item;r.nearby=true}
   }
  }
  if(Q.test(id)||wp){
   const match=Q.test(id)?{ids:id}:{sites:wp[1]+'wiki',titles:wp[2].replaceAll('_',' ')};
   const j=await ask(wd({...match,props:'claims|sitelinks|labels',languages:langs,sitefilter:'trwiki|enwiki|commonswiki|frwiki|dewiki|zhwiki|arwiki'}));
   await osmJob;
   if(!allowed({...p,tags})||r.mismatch)return r;
   const e=id?j?.entities?.[id]:Object.values(j?.entities||{})[0];
   if(e&&Q.test(e.id)&&(!id||id===e.id)){
    const pt=val(e,'P625')[0];
    if(pt&&Number.isFinite(pt.latitude)&&Number.isFinite(pt.longitude)&&gap(m,pt.latitude,pt.longitude)<=(r.nearby?45:100)){
     entity=e;id=e.id;r.tags.wikidata=id;r.sources.push('Wikidata');
     r.wiki.year=years(e,'P571');r.wiki.open=years(e,'P1619');
     for(const l of ['tr','en','de','fr','zh','ar'])r.wiki[l]=clean(e.sitelinks?.[l+'wiki']?.title);
     m.cat=clean(val(e,'P373')[0]||e.sitelinks?.commonswiki?.title||m.cat).replace(/^Category:/i,'');
     r.wiki.commons=m.cat;m.aliases.push(...[m.cat,r.wiki.tr,r.wiki.en,label(e,lang)].filter(Boolean));
    }else r.mismatch=true
   }
  }
  emit(r);
  const refs={architect:'P84',style:'P149',patron:'P88',operator:'P137'};
  const ids=[...new Set(Object.values(refs).flatMap(k=>val(entity,k).map(o=>o.id).filter(v=>Q.test(v))))].slice(0,24);
  const labels=async()=>{
   if(!ids.length)return;
   const j=await ask(wd({ids:ids.join('|'),props:'labels',languages:langs}));
   for(const [field,k] of Object.entries(refs))r.wiki[field]=[...new Set(val(entity,k).map(o=>label(j?.entities?.[o.id],lang)).filter(Boolean))].join(' · ');
   emit(r)
  };
  const extra=async()=>{
   if(r.mismatch||r.exterior.length||p.photos?.length||!allowed({...p,tags}))return;
   const name=[r.wiki.en,tags['name:en'],tags.name,r.wiki.tr].find(n=>n&&n.length>=8&&n.length<=100&&D.match(m,n)&&!/unnamed|isimsiz|unknown/.test(P.fold(n)));
   if(!name)return;
   const q=P.fold(name);
   const result=await ask('https://api.openverse.org/v1/images/?q='+encodeURIComponent(name)+'&license=by,by-sa,cc0&category=photograph&page_size=6');
   const hit=result?.results?.find(v=>v.source==='flickr'&&['by','by-sa','cc0'].includes(v.license)&&v.creator&&!v.mature&&P.fold(clean(v.title))===q&&/^https:\/\/www\.flickr\.com\/photos\/[A-Za-z0-9@_.-]+\/\d+\/?$/.test(v.foreign_landing_url));
   if(hit){r.open68={url:hit.foreign_landing_url};emit(r)}
  };
  const media=async()=>{
   const titles=new Map(),seen=new Set();
   for(const [k,kind] of [['P18','exterior'],['P5775','interior']])for(const a of val(entity,k).slice(0,2))if(file(a))titles.set(file(a),kind);
   if(!r.mismatch)for(const a of [p.wiki?.file,/^File:/i.test(tags.image)?tags.image:''])if(file(a)&&!titles.has(file(a)))titles.set(file(a),'exterior');
   async function load(options,category=false){
    const result=await ask(api(options)),pages=Object.values(result?.query?.pages||{}),sub=[];
    for(const page of pages){
     if(page.ns===14&&/interior|inside|prayer hall|innen|interieur|ic mekan/.test(P.fold(page.title)))sub.push(page.title);
     const o=classify(m,page,titles.get(file(page.title)),category);
     if(!o||!permitted(m.key,o,o.kind)||seen.has(o.hash)||r[o.kind].length>=(o.kind==='interior'&&deep()?4:3))continue;
     seen.add(o.hash);if(titles.get(o.title)===o.kind)r[o.kind].unshift(o);else r[o.kind].push(o)
    }
    if(seen.size)emit(r);return sub[0]
   }
   const category=name=>load({generator:'categorymembers',gcmtitle:name,gcmtype:'file|subcat',gcmlimit:24},true);
   async function wikiImage(){
    if(!entity||r.mismatch||p.photos?.length||val(entity,'P18').length)return;
    const l=[lang.split('-')[0],'en','tr','fr','de','zh','ar'].find(l=>['en','tr','fr','de','zh','ar'].includes(l)&&r.wiki[l]);
    if(!l)return;
    const j=await ask(wiki({action:'query',titles:r.wiki[l],prop:'pageimages|pageprops',piprop:'name',pilicense:'free',ppprop:'wikibase_item'},l+'.wikipedia.org'));
    const page=Object.values(j?.query?.pages||{}).find(v=>v.pageprops?.wikibase_item===id);
    const title=file(page?.pageimage);
    if(!title||titles.has(title)||r.exterior.length)return;
    titles.set(title,'exterior');await load({titles:'File:'+title})
   }
   const direct=titles.size?load({titles:[...titles.keys()].map(s=>'File:'+s).join('|')}):null;
   if(r.mismatch||limited){await direct;return}
   const cat=m.cat&&!m.cat.includes('|')&&(![...titles.values()].includes('interior')||!titles.size)?category('Category:'+m.cat):null;
   const [,insideName]=await Promise.all([direct,cat,wikiImage()]);
   if(insideName&&!r.interior.length)await category(insideName);
   if(!cat&&m.cat&&!m.cat.includes('|')&&(!r.exterior.length||!r.interior.length)){
    const alt=await category('Category:'+m.cat);
    if(alt&&!r.interior.length)await category(alt)
   }
   if(deep()&&!limited&&r.interior.length<4&&entity&&m.cat&&m.cat.length<150&&!/[|"\\]/.test(m.cat)){
    await load({generator:'search',gsrsearch:'incategory:"'+m.cat+'" (interior OR mihrab OR carpet OR intérieur OR mihrap)',gsrnamespace:6,gsrlimit:12},true)
   }
   if((!r.exterior.length&&!p.photos?.length||!r.interior.length&&!p.interior?.length)&&!limited){
    await load({generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:100,ggsnamespace:6,ggslimit:18})
   }
  };
  await Promise.all([labels(),media(),extra()]);signal.throwIfAborted();return r
 }
 return {allowed,resolve,classify,years,val,permitted,rear,screen}
})();
if(typeof module==='object')module.exports=Live67;

/* review24.js */
const Review24=(()=>{
  let pending;
  const load=()=>pending??=fetch('results24.json').then(r=>{if(!r.ok)throw Error('V24');return r.json()}).catch(e=>{pending=null;throw e});
  function apply(data,key,q){
   q={...q,rows24:q.rows23&&!data.suppressed.includes(key)};
   const result=data.changes[key],views24=data.views[key]||[];
   return result?{...q,x:result[0],reviewX:null,action24:result[1],views24}:{...q,action24:views24.length?'abstain':'stable',views24}
  }
  function amend(data,sites){
   const ids=new Set(data.trial.map(o=>o.hash));
   for(const site of sites)for(const o of site.rows){
    if(o.detector!==23||!ids.has(o.hash))continue;
    const q=apply(data,o.hash,o.probe16);
    const updated={...o,probe16:q,detector:24,pixels:Number(q.lines.length>0)+2*Number(q.x!=null)};
    if(Discovery12.safe(updated))Object.assign(o,updated)
   }
  }
  function render(data){
   const {all,tr,cde}=data.scores;
   const line=(label,pair,format=r=>r.match+' / '+r.visible)=>`<span>${label}</span>${pair.map(r=>`<b>${format(r)}</b>`).join('')}`;
   const examples=[
    [6,'Afyonkarahisar · Ulu Cami',T('Ahşap sütun yanındaki taş niş iki ölçekte de seçildi.','The stone niche beside the timber post is visible at both scales.')],
    [16,'Amasya · Bayezıt Paşa',T('Uzak duvardaki küçük niş iki yakın planda eşleşti.','Both detail views locate the small niche on the far wall.')],
    [26,'Antakya · Ulu Cami',T('Minberin solundaki açık renkli niş çevresindeki mimariyle birlikte seçildi.','The light niche left of the pulpit is supported by its surroundings.')],
    [10,'Afyonkarahisar · Ulu Cami',T('Eski işaret %58, model %42. Eğik çekimde nişin ortası yeniden işaretlenmeli.','Reference at 58%, estimate at 42%. The oblique view needs another annotation.')],
    [4,'Adana · Sabancı Merkez',T('Eski işaret kemerli açıklığın üzerinde. Ana mihrap net seçilemiyor.','The reference falls on an arched opening. The main niche is unclear.')],
    [5,'Adana · Sabancı Merkez',T('Pencere ile mihrap karışabilir. Model öneri vermedi.','A window could resemble the niche. No estimate issued.')]
   ];
   const card=([j,title,note])=>{
    const o=data.trial[j],n=String(j).padStart(2,'0');
    const match=o.x!=null&&Math.abs(o.x-o.ref)<=.12;
    return `<article><p class="source-link">${link(o.url,T('Commons kaynağını aç ↗','View on Commons ↗'))}</p>
     <div class="caption24"><span>${match?T('Eşleşti','Hit'):o.x==null?T('Belirsiz','Unclear'):T('Konum farkı','Position mismatch')}</span><b>${title}</b><p>${note}</p>
     <small>${link(o.url,esc(o.by)+' ↗')} · ${link(o.link,esc(o.license))}</small></div></article>`
   };
   return `<section class="panel23 niche24">
    <strong>${T('Mihrap analizi','Mihrab detection')}</strong>
    <p>${T(`${data.total} kayıt tarandı. ${data.distinct} farklı dosya bulundu. ${all[1].total} karede eski etiketlerle karşılaştırma yapıldı. Eşleşme için yatay tolerans fotoğraf genişliğinin %12’si.`,`${data.total} records scanned, ${data.distinct} distinct files, ${all[1].total} scored against frozen references. The horizontal tolerance is 12% of image width.`)}</p>
    <div class="grid23"><span>${T('Merkez eşleşmesi','Centre hits')}</span><small>V23</small><small>V24</small>
    ${line(T('Türkiye · ek set','Turkey · extra set'),tr)}
    ${line(T('C, D ve E','C, D and E'),cde)}
    ${line(T('Tüm puanlı kareler','All scored frames'),all)}
    ${line(T('Mihrap yokken öneri','Alerts on negatives'),all,r=>r.falseOnEmpty)}
    ${line(T('Konum hatası','Position error'),all,r=>r.wrong)}</div>
    <details><summary>${T('V23’ün kaçırdığı 6 kareyi incele','Inspect 6 misses from V23')}</summary>
    <p>${T('Türkiye ek setindeki 27 kareden 8’i mihraplı, 14’ü mihrapsız olarak etiketli. 5 belirsiz kare puan dışı. Üç eski işaret ikinci inceleme bekliyor.','The additional 27 photos comprise 8 positive, 14 negative and 5 unscored frames. Three original marks need review.')}</p>
    <label class="toggle24"><input type="checkbox" checked> ${T('İşaretleri göster','Show markers')}</label>
    <div class="key24"><i></i>${T('Eski etiket','Reference')}<b></b>${T('V24 adayı','V24 estimate')}</div>
    <div class="cases24">${examples.map(card).join('')}</div>
    <button class="export24" data-a="v10:trialcsv">${T('27 kareyi indir · CSV','Export 27 frames · CSV')}</button>
    </details>
    <details><summary>${T('Saf çizgilerindeki yanlış alarmlar','False alarms on row bands')}</summary>
     <p>${T('Görüntünün alt kenarında birbirine çok yakın çizgiler ve dar şeritler elendi. İnceleme adayları dahil doğru tespitler Türkiye’de 6/11, B grubunda 22/34 olarak kaldı.','Tightly spaced edges near the bottom and short bands were filtered. Including review cues, hits stayed at 6/11 in Turkey and 22/34 in group B.')}</p>
     <div class="grid23"><span></span><small>V23</small><small>V24</small>
     ${line(T('Türkiye','Turkey'),data.scores.trBands,r=>r.falseOnEmpty)}
     ${line(T('B grubu','Group B'),data.scores.BBands,r=>r.falseOnEmpty)}</div></details>
    <p>${T('Bu arşiv yöntem geliştirmede kullanıldı. İki yakın plan aynı fotoğraftan gelir. İşaretler kıble açısını değiştirmez.','This archive was used for development. Both crops come from one photo. Markers do not change the bearing.')}</p></section>`
  }
  return {load,apply,amend,render}
 })();
 if(typeof module==='object')module.exports=Review24;

;
/* verify21.js */
// Optional evidence layer. Never writes building bearings or replaces source labels.
const Checks21=(()=>{
let report,geo,meta,scans=new Map(),byPlace=new Map(),links=new Map(),doc,all,lookup,loc,labels=new Map();
 let decisions,ready=false,failed=false;
 const fmt=x=>x.toLocaleString(english?'en':'tr');
 const tags=k=>{const v=meta?.[k];return v?{wikidata:v[0],wikimedia_commons:v[1]}:{}};
 const record=k=>scans.get(k);
 const title=()=>({official21:T('Müftülük','Mufti lists'),name21:T('Ad önerisi','Name hints'),pair21:T('İkinci inceleme','Pair review'),geo21:T('Uydu izi','Satellite'),photo21:T('İç mekan','Interiors')});
 const asKey=k=>k[0]+k.slice(k.indexOf(':')+1);
 function install(data,ids,log,packs){
  all=data.r;loc=data.d;lookup=ids;decisions=log;
  [report,geo,meta,doc]=packs;
  if(!report?.pairs||!geo?.shapes||!meta||doc?.schema!=='qible-commons/12')throw Error('TR21');
  const valid=doc.sites.filter(s=>lookup.has(asKey(s.key))&&s.rows.every(o=>o.key===s.key&&Discovery12.safe(o)));
  scans=new Map(valid.map(s=>[s.key,s]));
  byPlace=new Map(valid.map(s=>[asKey(s.key),s]));
  links=new Map();labels=new Map();
  for(const [a,[b,reason,m]] of Object.entries(report.pairs)){
   if(!ids.has(a)||!ids.has(b))throw Error('Pair');
   const l={a,b,reason,m};links.set(a,l);links.set(b,l)
  }
  for(const [a,[b]] of Object.entries(report.names)){
   if(!ids.has(a)||!ids.has(b))throw Error('Name');
   labels.set(a,normalize6(all[ids.get(b)][1]))
  }
  ready=true;failed=false
 }
 async function load(data,ids,log){
  try{
   const packs=await Promise.all(['check','footprints','commons','evidence'].map(async k=>{
    const res=await fetch('tr21/'+k+'.json',{signal:AbortSignal.timeout(12000)});if(!res.ok)throw Error('TR21 '+k);return res.json()
   }));
   try{Review24.amend(await Review24.load(),packs[3].sites)}catch{}
   try{Review25.amend(await Review25.load(),packs[3].sites);Review25.amend(await Review25.load26(),packs[3].sites);Review25.amend(await Review25.load27(),packs[3].sites)}catch{}
   install(data,ids,log,packs)
  }catch{failed=true}
 }
 const suggested=k=>labels.get(k)||'';
 const isMode=m=>m.endsWith('21');
 function matches(k,m){
  if(!ready)return false;
  switch(m){
   case 'official21':return !!report.official[k];
   case 'name21':return labels.has(k);
   case 'pair21':return !!report.pairs[k];
   case 'geo21':return !!geo.shapes[k];
   case 'photo21':return byPlace.has(k);
   default:return false
  }
 }
 function group(k){
  const l=links.get(k);
  if(!l||l.a===k)return null;
  const vote=decisions[l.a+'_'+l.b];
  return (vote==='same'||(!vote&&l.reason==='normalized'))?l.a:null
 }
 const keyList=r=>[r[0],...(r[6]||'').split(',').filter(Boolean)];
 function factors(r){
  const keys=keyList(r),sources=new Set(keys.map(k=>'wnr'.includes(k[0])?'osm':k[0]));
  return [!!r[1],!!(r[5]&1),sources.size>=2,sources.has('k')||!!report?.official?.[r[0]],!!loc?.[r[4]]?.[1]]
 }
 const score=r=>Math.max(0,factors(r).filter(Boolean).length-Number(!!(r[5]&2)));
 function summary(area,mode){
  if(!ready)return failed?`<p>${T('Ek veriler yüklenemedi.','Supplement unavailable.')} <button data-op="retry21">${T('Yeniden dene','Retry')}</button></p>`:'';
  const local=k=>!area||loc[all[lookup.get(k)][4]][0]===area;
  const nums=[Object.keys(report.official),[...labels.keys()],Object.keys(report.pairs),Object.keys(geo.shapes),[...byPlace.keys()]];
  return `<div class="modes21">${Object.entries(title()).map(([k,t],i)=>{
   const n=nums[i].filter(local).length;
   return `<button data-op="filter21" data-v="${k}" aria-pressed="${mode===k}"><b>${fmt(n)}</b><span>${t}</span></button>`
  }).join('')}</div>`
 }
 function context(mode){
  if(!ready)return '';
  const c=report.controls,s=geo.stats;
  return `<p class="context21">${({
   official21:T('Müftülük listelerinde ad ve ilçe tek kayda uydu. Listeler konumu doğrulamaz.','A name and district match one entry. Coordinates remain unverified.'),
   name21:T(`İsimsiz binanın yakınında tek ad bulundu. Kontrol grubunda ${fmt(c.total)} karşılaştırmanın ${fmt(c.same)} tanesinde adlar uyuştu. Öneriler asıl adı değiştirmez.`,`A single nearby name. ${fmt(c.same)} of ${fmt(c.total)} controls agreed. Suggestions leave source names intact.`),
   pair21:T('Her çift bir satırda. Bir kayda dokunup iki konumu ve benzerlik nedenini inceleyin.','One row per pair. Open a record to compare the two places.'),
   geo21:T(`${s.provinces} ilde ${fmt(s.input)} Microsoft bina izi tarandı. ${fmt(s.passed)} kontrolden ${fmt(s.iou50)} tanesinde kesişim alanının birleşim alanına oranı en az %50. Bu izler eksen hesabına katılmaz.`,`${fmt(s.input)} Microsoft outlines across ${s.provinces} provinces. ${fmt(s.iou50)} of ${fmt(s.passed)} controls had IoU ≥ 0.5. These outlines are excluded from bearings.`),
   photo21:T(`Tarama listesinde ${fmt(doc.total)} yapı var. Aşağıda tarama yapılan kayıtlar görünüyor. Fotoğraflar saf yönünü doğrulamaz.`,`${fmt(doc.total)} eligible buildings. Showing attempted scans. Images do not verify direction.`)
  })[mode]||T('Üstteki sayılar aday konumları kapsar. Olası tekrarları ve eksik kayıtları incelemek için bir kategori seçin.','Totals include candidates. Select a category to inspect records.')}</p>`
 }
 function line(r,mode){
  if(!ready)return '';
  const k=r[0],s=byPlace.get(k),l=links.get(k);
  if(mode==='photo21'&&s)return `<small>${s.rows.length} ${T('fotoğraf','photos')} · ${s.rows.filter(o=>o.pixels&1).length} ${T('saf izi','row cues')}${s.failed?T(' · Eksik yanıt',' · Partial'):''}</small>`;
  if(mode==='pair21'&&l)return `<small>${esc(all[lookup.get(l.b)][1])} · ${fmt(l.m)} m</small>`;
  if(labels.has(k))return `<small>${T('Öneri','Hint')} · ${esc(all[lookup.get(report.names[k][0])][1])}</small>`;
  if(report.official[k])return `<small>${T('Müftülük listesi','Mufti list')} · ${report.official[k].length}</small>`;
  return ''
 }
 function figure(k){
  const shape=geo.shapes[k];if(!shape)return '';
  const [tile,area,pts]=shape,b=Math.max(15,...pts.map(x=>Math.abs(x)/10))*1.25;
  const meters=[1,2,5,10,20,50,100].filter(n=>n*60/b<=54).pop();
  const polygon=[];for(let i=0;i<pts.length;i+=2)polygon.push(`${130+pts[i]*6/b},${72-pts[i+1]*6/b}`);
  return `<article class="shape21"><b>${T('Bina sınırı adayı','Building outline candidate')} · ${fmt(area)} m²</b>
   <svg role="img" aria-label="${T('Nokta kayıtlı koordinatı gösterir','Dot marks the recorded position')}" viewBox="0 0 260 144"><path d="M0 72H260M130 0V144" stroke="currentColor" opacity=".15" stroke-dasharray="3 3"/><polygon points="${polygon.join(' ')}" fill="currentColor" fill-opacity=".12" stroke="currentColor" stroke-width="1.6"/><circle cx="130" cy="72" r="4" fill="currentColor" stroke="white"/><text x="237" y="20" fill="currentColor" font-size="11">${T('K','N')}</text><path d="M241 43V25l-4 7m4-7 4 7M10 130v4h${meters*60/b}v-4" stroke="currentColor" stroke-width="1.5" fill="none"/><text x="10" y="126" fill="currentColor" font-size="10">${meters} m</text></svg>
   <small>${T('Nokta kayıtlı konumu gösterir. Camiye ait olduğu doğrulanana kadar bina ekseni hesaplanmaz.','The point marks the saved location. No bearing is inferred from this candidate.')}</small>
   <small><a href="https://github.com/microsoft/GlobalMLBuildingFootprints" rel="noreferrer" target="_blank">Microsoft Global ML Building Footprints</a> · <a href="tr21/CDLA.txt" target="_blank" rel="noreferrer">CDLA Permissive 2.0</a> · ${geo.dates[tile]}</small></article>`
 }
 function evidence(r,ext){
  if(!ready)return '';
  const k=r[0],a=report.official[k],s=byPlace.get(k),l=links.get(k),names=report.names[k];
  const f=factors(r),terms=[T('Ad','Name'),T('OSM bina izi','OSM outline'),T('Birden çok kaynak','Multiple sources'),T('Belediye veya müftülük','Municipality or mufti list'),T('İlçe bilgisi','District label')];
  const metric=`<details class="quality21"><summary>${T('Veri dayanağı','Data support')} <b>${score(r)} / 5</b></summary>
    <p>${terms.map((t,i)=>(f[i]?'+1 ':'0 ')+t).join(' · ')}${r[5]&2?T(' · −1 olası tekrar',' · −1 possible duplicate'):''}</p>
    <p>${T('Puan, mevcut veri alanlarını özetler. Adın, konumun veya kıblenin doğruluk olasılığını ölçmez.','This counts supporting fields. It is not a probability of accuracy.')}</p></details>`;
  const refs=a?`<article><b>${T('Müftülük eşleşmesi','Mufti list match')}</b>${a.map(([f,n])=>`<small>${ext(report.files[f][1],report.files[f][0])} · #${n}</small>`).join('')}<small>${T('Ad ve ilçe eşleşti. Koordinat ayrıca kontrol edilmeli.','Matched on name and district only.')}</small></article>`:'';
  const pair=l?`<p class="context21">${T('İkinci inceleme','Pair review')} · ${{normalized:T('Yazım farkı giderilince aynı ad','Same normalized name'),center:T('Merkez ifadesi farklı','Centre suffix differs'),prefix:T('Ortak ad başlangıcı','Shared name prefix')}[l.reason]} · ${fmt(l.m)} m</p>`:'';
  const hint=names?`<article><b>${T('Ad önerisi','Suggested name')} · ${esc(all[lookup.get(names[0])][1])}</b><p>${fmt(names[1])} m · ${T('Yakın tek aday. Kaynak adı korunur.','Only nearby candidate. Source label is retained.')}</p><button data-op="info" data-id="${lookup.get(names[0])}">${T('Adayı incele','Inspect candidate')}</button></article>`:'';
  const photos=s?`<article><b>${T('İç mekan taraması','Interior scan')} · ${s.rows.length}</b><small>${s.attempted.slice(0,10)} · ${s.failed?T('Eksik yanıt','Partial response'):T('Wikimedia Commons tarandı','Commons checked')}</small>
   ${s.rows.map(o=>`<div class="photo21"><a href="${esc(o.url)}" target="_blank" rel="noreferrer"><img src="${o.detector>=25&&o.sha256?('tr'+([25,26,27].includes(o.folder)?o.folder:25)+'/')+o.hash+'.jpg':esc(o.img)}" referrerpolicy="no-referrer" loading="lazy" alt=""><span>${esc(o.title)}<small>${esc(o.by||'')} · ${esc(o.license)}</small><b>${o.pixels==null?T('İşlenmedi','Not analysed'):radar12.cue(o.pixels)}</b></span></a></div>`).join('')}<small>${T('Görüntü ipuçları yön ölçümünü değiştirmez.','Visual hints do not alter bearing estimates.')}</small></article>`:'';
  return metric+refs+pair+hint+figure(k)+photos
 }
 function exportFields(r){
  if(!ready)return Array(7).fill('');
  const k=r[0],hint=report.names[k],s=byPlace.get(k);
  return [score(r),(report.official[k]||[]).map(([f,n])=>report.files[f][1]+'#'+n).join('|'),hint?all[lookup.get(hint[0])][1]:'',hint?.[1],links.get(k)?.reason,geo.shapes[k]?.[1],s?.rows.length]
 }
 const joined=k=>{const l=links.get(k);return l&&group(l.b)===k?l.b:''};
 return {joined,install,load,group,score,suggested,record,tags,summary,context,matches,isMode,title,line,evidence,exportFields}
})();

;
/* turkey20.js */
// Nationwide points stay outside the per-frame places array until selected.
const Turkey20=(()=>{
const types={w:'way',n:'node',r:'relation',k:'konya',e:'eren',g:'geonames'};
 const source={w:'OpenStreetMap',r:'OpenStreetMap',n:'OpenStreetMap',k:'Konya BŞB',e:'erenfazlioglu',g:'GeoNames'};
 const licenses={w:'© OpenStreetMap contributors ODbL',e:'erenfazlioglu Apache 2.0',g:'GeoNames CC BY 4.0',k:'Konya BŞB CC BY 4.0'};
 const refs=r=>[r[0],...(r[6]?r[6].split(','):[])];
 const credit=r=>[...new Set(refs(r).map(k=>licenses[k[0]]||licenses.w))].join(' · ');
 const id=p=>p&&types[p.type[0]]===p.type?p.type[0]+p.id:'';
 const get=async file=>{const response=await fetch('tr20/'+file+'.json');if(!response.ok)throw Error(file);return response.json()};
 const tick=()=>globalThis.scheduler?.yield?.()??new Promise(resolve=>setTimeout(resolve,0));
 let indexing28=false,search28=null,rows=[],axes=[],districts,stats,areas,ready,grid,words,coords,lookup=new Map(),bound=new Map();
 const shapes=new Map(),number=p=>lookup.get(id(p));
 const provenance=p=>rows[number(p)]?credit(rows[number(p)]):licenses.w;
 const cell=(x,y)=>x*10000+y;
 const name50=r=>r[1]||(typeof Names50!=='undefined'&&Names50.label(r[0]))||'';
 function bind(p,i){
  const j=number(p);if(j==null)return;
  const old=bound.get(j);
  if(old!=null&&old!==i){
   if(places[old].unknown&&!p.unknown)places[old].duplicate20=true;
   else{p.duplicate20=true;return}
  }
  bound.set(j,i);
  const r=rows[j];
  p.tags={...Checks21.tags(r[0]),...p.tags};
  if(name50(r)&&(!p.n||/^(İsimsiz cami|Unnamed mosque|Cami|Camii|Mosque)$/i.test(p.n))){
   p.name=p.n=name50(r);p.words+=' '+normalize6(p.n);p.search6=null
  }
 }
 let full29=false,loader29,last29='',pending29=false,failed29=false;
 function stage29({records,loc}){
  if(full29)return;
  if(!grid){grid=new Map();districts=[];coords=[];areas=Packs29.names}
  Object.assign(districts,loc);
  const changed=new Set();
  for(const [j,r,axis] of records){
   if(rows[j])continue;
   const [x,y]=xy5(r[2]/1e6,r[3]/1e6),key=cell(Math.floor(x),Math.floor(y));
   if(!grid.has(key))grid.set(key,[]);
   grid.get(key).push(j);rows[j]=r;axes[j]=axis;
   coords[j*2]=x;coords[j*2+1]=y;
   for(const k of refs(r)){
    lookup.set(k,j);
    const i=idx5.get(types[k[0]]+':'+k.slice(1));if(i!=null)changed.add(i)
   }
  }
  for(const i of [...changed].sort((a,b)=>a-b))bind(places[i],i);
  return changed.has(selected)
 }
 function region29(){
  if(full29)return false;
  if(!loader29){
   const cells={...Packs29.cells,...Packs30.cells};
   loader29=Region29.stream({cells,total:Packs29.total},batch=>{
    const selectedChanged=stage29(batch);last29=null;queuePaint(true);
    if(selectedChanged){attach(selected);cardUI()}
   },()=>{pending29=false;start()},(file,signal)=>file[0]==='t'?Region29.demand('regions30/'+file,signal):Region29.get(file,signal))
  }
  const ids=S>=20&&layers.pins&&!document.hidden?Geo30.wanted(Packs30,Packs29,cx,cy,W/(2*S),H/(2*S)):[];
  const key=ids.join('|');
  if(last29!==key){
   last29=key;pending29=loader29.move(ids)
  }
  return pending29
 }
 async function install(data,meta,onPoints){
  const list=data.r,loc=data.d;
  if(!list.length||list.length!==meta.total||Object.keys(meta.areas).length!==81)throw Error('inventory');
  const byId=new Map(),xy=new Float64Array(2*list.length),index=new Map(),tokens=[];
  const names=loc.map(t=>normalize6(t.join(' ')));
  for(let j=0;j<list.length;j++){
   const r=list[j],[x,y]=xy5(r[2]/1e6,r[3]/1e6);
   xy[2*j]=x;xy[2*j+1]=y;
   const bucket=cell(Math.floor(x),Math.floor(y));
   if(!index.has(bucket))index.set(bucket,[]);
   index.get(bucket).push(j);
   for(const k of refs(r))byId.set(k,j);
   // Point geometry is available before text indexing and optional evidence.
   if(j%1600===1599)await tick()
  }
  full29=true;loader29?.finish();pending29=false;
  axes=data.a||[];stats=meta;areas=Object.keys(stats.areas);districts=loc;coords=xy;words=tokens;lookup=byId;grid=index;rows=list;bound=new Map();
  search28=null;places.forEach(bind);
  if(onPoints)onPoints();
  const ix=Speed28.index();
  for(let j=0;j<list.length;j++){
   const r=list[j];
   const s=tokens[j]=Places18.fold(r[7]?.length?[name50(r),...r[7]].join(' '):name50(r))+' '+names[r[4]]+' '+Places18.fold(typeof Local71==='undefined'?'':Local71.alias(r[0]));
   ix.add(s,j);
   if(j%850===849)await tick()
  }
  if(rows===list)search28=ix
 }
 function start(){
  if(!ready){failed29=false;indexing28=true;ready=Promise.all([get('index'),get('stats')]).then(async ([data,meta])=>{
   await install(data,meta,()=>{queuePaint();attach(selected)});
   // Enrichment must never gate pins, search, or a selected footprint.
   Checks21.load(data,lookup,decisions).then(()=>{places.forEach(bind);cardUI();queuePaint()}).catch(()=>{});
  }).then(()=>{
   indexing28=false;
   if(!results.hidden&&!querying5){if(near6)nearList5(near6);else if($('#query').value)showResults()}
   attach(selected);cardUI();queuePaint();refresh6();ready8();return true
  }).catch(()=>{indexing28=false;failed29=true;ready=null;if(!results.hidden&&!near6&&!querying5)showResults();return false})}
  return ready
 }
 function preview(j){
  const r=rows[j],[area,town]=districts[r[4]],k=r[0];
  const p={type:types[k[0]],id:+k.slice(1),cc:'TR',n:name50(r)||T('İsimsiz cami','Unnamed mosque'),d:[town,area].filter(Boolean).join(', '),
   lat:r[2]/1e6,lng:r[3]/1e6,x:coords[j*2],y:coords[j*2+1],aux:true,unknown:true,foreign:true,featured:true,axis:null,baseAxis:null,tags:{...Checks21.tags(k),...(r[5]&4?{access:'private'}:{})}};
  calc(p);p.qibla=p.q;p.delta=null;
  if(Number.isFinite(axes[j])){p.aux=false;p.axis=p.baseAxis=axes[j]/10000;p.delta=Math.abs(Optics.ax(p.axis-p.q))}
  return p
 }
 function within(x,y,w,h,visit){
  if(!grid||x+w< -200||x-w>760||y+h< -100||y-h>360)return;
  const test=j=>{if(rows[j]&&!bound.has(j)&&Math.abs(coords[j*2]-x)<=w&&Math.abs(coords[j*2+1]-y)<=h)visit(j)};
  if(w*h>12000){for(let j=0;j<rows.length;j++)test(j);return}
  for(let u=Math.floor(x-w);u<=Math.floor(x+w);u++)for(let v=Math.floor(y-h);v<=Math.floor(y+h);v++){
   const batch=grid.get(cell(u,v));if(batch)batch.forEach(test)
  }
 }
 function measured(p){
  if(!p.unknown)return p;
  const j=number(p);return Number.isFinite(axes[j])?preview(j):p
 }
 const deltas22=new Map();
 function visible(draw){
  if(S<20)return;
  within(cx,cy,W/(2*S),H/(2*S),j=>{
   const aux=!Number.isFinite(axes[j]);
   if(!aux&&!deltas22.has(j))deltas22.set(j,preview(j).delta);
   draw({x:coords[2*j],y:coords[2*j+1],n:name50(rows[j])||T('İsimsiz cami','Unnamed mosque'),featured:true,aux,delta:deltas22.get(j)},-1-j)
  })
 }
 function frame(list){list=list.map(measured);within(cx,cy,W/(2*S),H/(2*S),j=>list.push(preview(j)));return list}
 function near(center,radius,list){
  const [x,y]=xy5(center.lat,center.lng);
  within(x,y,radius/1500,radius/1500,j=>{
   const p=preview(j),d=metric6(center,p);
   if(d.m<=radius)list.push({...d,p,i:-1-j,deg:p.delta})
  })
 }
 const room=/^mesci(?:t|d|di|tler|tleri)$/;
 function search(text,base){
  const q=normalize6(text).slice(0,120);
  if(!rows.length||!search28||q.length<2)return base;
  const parts=q.split(' '),want=parts.some(t=>room.test(t));
  const terms=parts.filter(t=>!Places18.words.test(t)&&!['turkiye','turkey','tr'].includes(t)&&!room.test(t));
  if(!terms.length&&!want&&!parts.some(t=>['turkiye','turkey','tr','cami','camii','camiler'].includes(t)))return base;
  const found=[],top=[],used=new Set(base.map(i=>number(places[i])));
  const candidates=search28?.shortlist(terms);
  for(let i=0,n=candidates?candidates.length:rows.length;i<n;i++){
   const j=candidates?candidates[i]:i;
   if(want&&!(rows[j][5]&8)||used.has(j))continue;
   const s=words[j];
   if(!terms.every(t=>s.includes(t)))continue;
   (s.startsWith(q)?top:found).push(bound.get(j)??-1-j)
  }
  return [...top,...base,...found]
 }
 async function attach(i){
  const p=places[i],j=number(p),r=rows[j];
  if(!r||!(r[5]&1)||p.poly?.length||!p.unknown&&!Number.isFinite(p.baseAxis))return;
  const a=areas.indexOf(districts[r[4]][0]);
  if(!shapes.has(a)){
   if(shapes.size>=4)shapes.delete(shapes.keys().next().value);
   shapes.set(a,get(a))
  }
  try{
   const data=(await shapes.get(a))[r[0]],poly=[];
   if(places[i]!==p||!data||metric6(p,preview(j)).m>75)return;
   for(let k=0;k<data.length;k+=2)poly.push([(r[2]+data[k])/1e6,(r[3]+data[k+1])/1e6]);
   if(p.unknown)add5({...p,poly});else p.poly=poly;
   if(selected===i){remember5();cardUI();queuePaint();orbitUI.resume22?.()}
  }catch{shapes.delete(a);if(selected===i)toast(T('Bina izi yüklenemedi. Konumu yeniden seçin.','Could not load outline. Select again.'))}
 }
 function pick(j){
  const i=bound.get(j)??add5(preview(j));
  if(i>=0)moveTo(i)
 }
const fmt=n=>n.toLocaleString(english?'en':'tr');
 const panel=()=>$('#tr20'),find=s=>panel().querySelector(s);
 const badge=p=>{
  const j=number(p),r=rows[j];if(!r)return '';
  return `<button class="badge20" data-a="tr20:${j}">${ic('map',16)}${r[5]&2?T('Olası tekrar','Possible duplicate'):T('Konum kaydı','Location record')} · ${refs(r).length} ${T('kayıt','records')} ↗</button>`
 };
 const close20=()=>`<button class="x20" data-op="close" aria-label="${T('Kapat','Close')}">${ic('x',19)}</button>`;
 const label=r=>esc((typeof Locale52!=='undefined'?Locale52.label({n:name50(r)}):name50(r))||T('İsimsiz cami','Unnamed mosque'));
 const pos=r=>(r[2]/1e6).toFixed(6)+', '+(r[3]/1e6).toFixed(6);
 const sub=r=>esc(districts[r[4]].slice().reverse().filter(Boolean).join(', '));
 const ext=(url,t)=>`<a href="${esc(url)}" target="_blank" rel="noopener noreferrer">${esc(t)} ↗</a>`;
 const urls={e:'https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k',k:'https://acikveri.konya.bel.tr/dataset/camiler',g:'https://www.geonames.org/',w:'https://www.openstreetmap.org/copyright'};
 function sourceLine(k){
  const a=k[0],n=k.slice(1),url=a==='g'?urls.g+n:urls[a]&&a!=='w'?urls[a]:'https://www.openstreetmap.org/'+types[a]+'/'+n;
  return ext(url,source[a]+' · '+k)
 }
 const sum=o=>Object.values(o).reduce((a,b)=>a+b,0);
 const decisions=read('pairReview20',{}),pairKey=(a,b)=>a+'_'+b;
 let report35,request35,failed35=false;
 const tags35=()=>({
  name:T('Uyumlu ad ve bina izi','Name and outline agree'),wall:T('Tek ad ve yakın bina sınırı','Unique name near outline'),
  buildings:T('İki bina izi','Two building outlines'),boundary:T('İlçe veya erişim kontrolü','Check district or access'),type:T('Tür farkı','Different types'),
  points:T('Bina izi yetersiz','Insufficient outline'),multiple:T('Çoklu eşleşme','Multiple candidates'),crowded:T('Yakında başka aday var','Another site nearby'),
  distance:T('Mesafe sınırı aşıldı','Distance limit exceeded'),legacy:T('Mevcut grupta','Already grouped'),check:T('Ek kanıt gerekli','More evidence needed'),conflict:T('Karşı kayıt çelişkili','Conflicting peer'),
  dual:T('İki kaynak ve ad uyumu','Two sources and name agree'),single:T('Tek yerleşim kaynağı','Single locality source'),village:T('Adres uyumlu · adı kontrol et','Address agrees · check name'),
  nearName:T('Yakındaki kayıt · adı kontrol et','Nearby record · check name'),prior:T('Yakındaki ad · zayıf kanıt','Nearby name · weak support'),
  dense:T('Yakında başka konum var','Nearby locations'),remote:T('Yerleşim belirsiz','Unclear locality'),taken:T('Ortak kayıt adayı','Competing record'),noShape:T('Bina izi eksik','Missing outline'),noMatch:T('Tekil adres bulunamadı','No unique address')
 });
 const methods35=new Set(['dual','single','village']);
 const pair35=x=>x==='name'||x==='wall';
 const entry35=k=>report35?.records[k];
 const tags36=()=>({
  inside:T('Aynı bina içinde','Inside the same building'),
  near:T('Bina sınırına yakın','Close to outline'),
  other:T('Farklı bina olasılığı','Potentially separate buildings'),
  unscored:T('Örtüşüyor · puan yok','Overlap · no score'),
  weak:T('Bina kanıtı zayıf','Weak building evidence'),
  missing:T('İkinci bina izi eksik','No usable second outline')
 });
 const entry36=k=>pair35(entry35(k)?.[0])?report35?.pairInfo.get(k):null;
 function fields36(k){
  const v=entry36(k)||[];
  return Array.from({length:6},(_,i)=>v[i+1]??'')
 }
 const options35=()=>report35?[
   ['35-pairs',T('Öncelikli çiftler','Priority pairs')],['35-names',T('Yeni ad önerileri','New name proposals')],
   ...Object.entries(tags36()).map(([id,title])=>['35-ml-'+id,title]),
   ...Object.entries(tags35()).map(([id,title])=>['35-'+id,title])]:[];
 function matches35(k,filter){
  const item=entry35(k);
  if(!item)return false;
  if(filter.startsWith('35-ml-'))return report35.first.has(k)&&entry36(k)?.[1]===filter.slice(6);
  if(filter==='35-pairs')return report35.first.has(k);
  if(filter==='35-names')return methods35.has(item[0]);
  return item[0]===filter.slice(3)
 }
 function summary35(){
  if(!report35)return '<button class="start35" data-op="load35" '+(request35?'disabled':'')+'>'+ic('layers',16)+(request35?T('İnceleme yükleniyor…','Loading review…'):failed35?T('İncelemeyi yeniden yükle','Retry review'):T('Çiftleri ve isimsiz konumları incele','Review pairs and unnamed sites'))+'</button>';
  const values=report35.byArea.get(province)||[0,0];
  return '<div class="audit34">'+options35().slice(0,2).map(([id,title],j)=>'<button data-op="filter21" data-v="'+id+'" aria-pressed="'+(mode===id)+'"><b>'+fmt(values[j])+'</b>'+title+'</button>').join('')+'</div><small>'+T('Çiftleri filtreleyerek OSM ve Microsoft bina izlerini karşılaştır. Kayıtlar ve sayım korunur.','Filter pairs to compare OSM and Microsoft footprints. Records and totals stay unchanged.')+'</small>'
 }
 async function load35(){
  if(request35||report35)return;
  request35=true;failed35=false;
  find('#audit35').innerHTML=summary35();
  try{
   const doc=await fetch('tr20/review35.json',{cache:'no-cache',signal:AbortSignal.timeout(12000)}).then(r=>r.json());
   if(doc.version!==35||doc.stamp!==stats.stamp||doc.sha256!==cross30.sha256)throw Error('snapshot');
   const first=new Set(),byArea=new Map(),search=new Map(),tags=tags35();
   for(const [k,v] of Object.entries(doc.records)){
    const j=lookup.get(k),kind=v[0];
    if(!Object.hasOwn(tags,kind)||!['duplicate','unnamed'].includes(code34(j)))throw Error('index');
    if(methods35.has(kind))search.set(j,normalize6(v.at(-1)));
    if(pair35(kind)){
     const other=rows[v[1]][0];
     if(first.has(other))continue;
     first.add(k)
    }else if(!methods35.has(kind))continue;
    for(const area of ['',districts[rows[j][4]][0]]){
     const counts=byArea.get(area)||[0,0];
     counts[Number(!pair35(kind))]++;byArea.set(area,counts)
    }
   }
   const pairInfo=new Map(),labels=tags36();
   for(const [k,v] of Object.entries(doc.audit36?.pairs||{})){
    const a=first.has(k)?k:v[0],b=a===k?v[0]:k;
    if(!Object.hasOwn(labels,v[1])||!first.has(a)||rows[doc.records[a][1]][0]!==b||pairInfo.has(k)||pairInfo.has(v[0]))throw Error('pair');
    pairInfo.set(k,v);pairInfo.set(v[0],v)
   }
   if(pairInfo.size!==2*first.size)throw Error('incomplete');
   report35={...doc,first,byArea,search,pairInfo}
  }catch{failed35=true}
  request35=false;
  if(panel().open&&find('#audit35')){
   find('#audit35').innerHTML=summary35();
   for(const [id,title] of options35())find('#flag20').add(new Option(title,id));
   render()
  }
 }
 function fields35(k){
  const v=entry35(k);if(!v)return Array(10).fill('');
  const [kind,idx,d,w]=v;
  if(methods35.has(kind))return [kind,'','','',idx,v.at(-1),d,w,v.length===7?v[4]:'',v.length===7?v[5]:''];
  return [kind,rows[idx]?.[0]||'',d??'',w??'','',rows[idx]?.[1]||'','','','','']
 }
 function line35(k,detail=false){
  if(!entry35(k))return '';
  const [kind,peer,m,gap,id,name,node,range,gn,gm]=fields35(k);
  const parts=[tags35()[kind]],v=entry36(k);
  if(v){
   parts.push(tags36()[v[1]]);
   if(detail&&v.length===7){
    parts.push(T('Bina örtüşmesi %','Outline overlap ')+Math.round(v[2]*100)+(english?'%':''),'Microsoft · '+fmt(v[3])+' m');
    if(v[6]<0)parts.push(T('Kaynak puanı yok','No source score'))
   }
  }
  if(name)parts.push(esc(name));
  if(detail){
   if(id)parts.push('CSV #'+id,'OSM #'+node+' · '+fmt(range)+' m');
   if(gn)parts.push('GeoNames #'+gn+' · '+fmt(gm)+' m');
   if(peer)parts.push(esc(peer));
   if(m!=='')parts.push(T('Noktalar arası ','Between points ')+fmt(m)+' m');
   if(gap!=='')parts.push(T('Bina izine ','To outline ')+fmt(gap)+' m');
  }
  return '<small class="why35">'+parts.join(' · ')+'</small>'
 }
 let cross30,review30;
 const matched30=k=>cross30?.links[k];
 const reasons34=()=>({
  duplicate:T('Olası mükerrer','Possible duplicate'),other:T('Yeterli ad veya adres eşleşmesi yok','Insufficient name or address match'),
  ambiguous:T('Belirsiz eşleşme','Ambiguous match'),unnamed:T('Adı eksik','Missing name'),generic:T('Genel veya kısa ad','Generic or short name'),
  conflict:T('Çelişen kayıtlar','Conflicting records'),area:T('İlçe eksik','Missing district'),private:T('Özel erişim','Private access')
 });
 const code34=j=>cross30?.categories?.[cross30.codes?.[j]]||'';
 const methods34=()=>({district34:T('yerleşim ve ad','locality and name'),alias34:T('ilçede tek ad','unique district name'),spelling34:T('yerleşim ve benzer ad','locality and similar name'),village34:T('köy ve tek bina adayı','village and isolated footprint')});
 function audit34(){
  if(!cross30?.codes)return '';
  const metrics=province?counts19.provinces.find(row=>row[0]===province)?.[1]:counts19.countries[0][1];
  if(!metrics)return '';
  return '<div class="audit34">'+[['reg30',T('Eşleşme önerisi','Proposed'),metrics.linked],['waiting34',T('Bekleyen','Unmatched'),metrics.mapped-metrics.linked]].map(([key,title,n])=>'<button data-op="filter21" data-v="'+key+'" aria-pressed="'+(mode===key)+'"><b>'+fmt(n)+'</b>'+title+'</button>').join('')+'</div>'
 }
 const options32=()=>[['waiting34',T('Tüm bekleyenler','All unmatched')],['new34',T('Yeni öneriler · V34','New proposals · V34')],['village34',T('Köy eşleşmeleri','Village proposals')],...Object.entries(reasons34()).filter(([k])=>k!=='conflict').map(([k,label])=>['why34-'+k,label]),['cross32',T('2026 · Mahalle ve sokak önerileri','2026 · Area and street proposals')],['conflict32',T('2026 · Çelişen kayıtlar','2026 · Conflicting records')]];
 const line30=k=>{
  const conflict=cross30?.conflicts?.[k];
  if(conflict)return '<small>'+T('Çelişki · CSV #','Conflict · CSV #')+conflict.map(Number).join(' / #')+'</small>';
  const m=matched30(k);
  if(!m){
   const code=code34(lookup.get(k));
   return code?'<small>'+T('Bekliyor','Pending')+' · '+reasons34()[code]+(review30?.has(k)?T(' · Öncelikli',' · Priority'):'')+'</small>':''
  }
  const method={...methods34(),local32:T('mahalle ve ad','area and name'),street32:T('sokak ve ad','street and name'),name:T('ad','name'),address:T('adres','address'),'address+name':T('ad ve adres','name and address'),mall:T('AVM','Mall')};
  return '<small>'+T('2026 · Aday eşleşme','2026 · Proposed match')+' · CSV #'+m[0]+' · '+method[m[1]]+(cross30.villages?.[k]?T(' · Köy merkezine ',' · Village center ')+cross30.villages[k][1]+' m':'')+'</small>'
 };
 let grouped=false,pairs,audit,province='',mode='',term='',offset=0,list=[],seq=0;
 const reasons=()=>({
  name:T('Aynı ad','Same name'),spelling:T('Yazım benzerliği','Similar spelling'),suffix:T('Ortak ad sonu','Shared suffix'),
  inside:T('Bina içinde','Inside outline'),'near-wall':T('Bina sınırına yakın','Near outline'),close:T('Yakın konum','Close points'),
  overlap:T('Örtüşen bina','Overlapping building'),outer:T('Aynı dış sınır','Shared outline'),wikidata:'Wikidata'
 });
 function place(j){
  const r=rows[j];
  return `<div class="loc20"><b>${label(r)}</b>${!r[1]&&name50(r)?'<small>'+T("Ad önerisi · Harita kartında kanıtları gör","Name suggestion · See map card for sources")+"</small>":""}<small>${sub(r)}${r[5]&4?T(' · Özel erişim',' · Private access'):''}</small><small>${pos(r)}</small>${r[7]?.length?'<small>'+T('Diğer adlar','Other names')+' · '+esc(r[7].join(' / '))+'</small>':''}
   ${Number.isFinite(axes[j])?'<small>'+T('Tahmini bina ekseni','Estimated building axis')+' · '+format(axes[j]/10000)+' · '+T('Saf yönü ayrıca incelenir','Prayer rows require separate evidence')+'</small>':''}
   <button data-op="map" data-id="${j}">${ic('map',16)}${T('Haritada aç','View on map')}</button>
   ${refs(r).map(k=>`<small>${sourceLine(k)}</small>`).join('')}</div>`
 }
 async function detail(j){
  const r=rows[j],request=++seq;
  panel().innerHTML=`<header><button data-op="back">${ic('back',16)}${T('Liste','List')}</button>${close20()}</header>
   <h2>${T('Konum kaydı','Location record')}</h2>${place(j)}${line30(r[0])}${line35(r[0],true)}<section id="parts23"></section>
   ${Checks21.evidence(r,ext)}<section id="evidence20">${T('Eşleşmeler yükleniyor…','Loading matches…')}</section>`;
  panel().scrollTop=0;
  Architecture23.load().then(()=>{if(request===seq&&find('#parts23'))find('#parts23').innerHTML=Architecture23.record(r[0])});
  try{
   const [links,log]=await Promise.all([r[5]&2?(pairs||get('review')):[],r[6]?(audit||get('audit')):null]);
   if(request!==seq)return;
   if(links.length)pairs=links;
   if(log)audit=log;
   const matches=log?log.merged.filter(a=>a[0]===r[0]):[];
   const linked=links.filter(([a,b])=>a===r[0]||b===r[0]);
   find('#evidence20').innerHTML=(matches.length?`<h3>${T('Otomatik eşleştirme','Automatic matches')}</h3>`+matches.map(([,k,reason,d])=>`<p>${k} · ${reasons()[reason]} · ${fmt(d)} m</p>`).join(''):'')+
    (linked.length?`<h3>${T('Olası tekrarlar','Possible duplicates')}</h3><p>${T('Kararın bu cihazda saklanır. Kaynak verisi ve toplamlar korunur.','Decisions stay on this device. Source data and totals stay intact.')}</p>`+linked.map(([a,b,m])=>{
     const k=pairKey(a,b),other=lookup.get(a===r[0]?b:a);
     return `<article><strong>${fmt(m)} m</strong>${place(other)}<div class="vote20">${[['same',T('Aynı yer','Same site')],['different',T('Ayrı yerler','Distinct sites')],['',T('Kararsız','Unsure')]].map(([v,t])=>`<button data-op="vote" data-key="${k}" data-v="${v}" aria-pressed="${(decisions[k]||'')===v}">${t}</button>`).join('')}</div></article>`
    }).join(''):`<p>${T('İnceleme sırasında açık bir eşleşme adayı yok.','No pending pairs for this record.')}</p>`)
  }catch{if(request===seq)find('#evidence20').innerHTML=`<button data-op="info" data-id="${j}">${T('Yeniden dene','Retry')}</button>`}
 }
 function render(){
  const terms=normalize6(term).split(' ').filter(Boolean);
  list=[];
  for(let j=0;j<rows.length;j++){
   const r=rows[j];
   if(province&&districts[r[4]][0]!==province)continue;
   if(mode.startsWith('35-')?!matches35(r[0],mode):mode==='waiting34'?!code34(j):mode==='new34'?!matched30(r[0])?.[1]?.endsWith('34'):mode==='village34'?!cross30?.villages?.[r[0]]:mode.startsWith('why34-')?mode.slice(6)!==code34(j):mode==='conflict32'?!cross30?.conflicts?.[r[0]]:mode==='cross32'?!['local32','street32'].includes(matched30(r[0])?.[1]):mode==='reg30'?!matched30(r[0]):mode==='review30'?!review30?.has(r[0]):Checks21.isMode(mode)?!Checks21.matches(r[0],mode):mode==='merged'?!r[6]:mode==='label50'?!!r[1]||!name50(r):mode==='blank'?!!name50(r):mode&&!(r[5]&Number(mode)))continue;
   if(terms.every(x=>words[j].includes(x)||report35?.search.get(j)?.includes(x)||Checks21.suggested(r[0]).includes(x)||lookup.get(x)===j||room.test(x)&&!!(r[5]&8)))list.push(j)
  }
  if(grouped&&!mode){list=[...new Set(list.map(j=>lookup.get(Checks21.group(rows[j][0]))??j))]}
  if(offset>=list.length)offset=0;
  find('#number20').textContent=fmt(list.length)+' '+(mode==='35-pairs'||mode.startsWith('35-ml-')?T('çift','pairs'):T('konum','locations'));
  find('[data-op="csv"]').disabled=!list.length;
  const page=list.slice(offset,offset+25);
  find('#items20').innerHTML=page.map(j=>{
   const r=rows[j];
   return `<div class="item20"><button data-op="info" data-id="${j}"><span>${label(r)}<small>${sub(r)} · ${pos(r)}</small>${Checks21.line(r,mode)}${line30(r[0])}${line35(r[0])}</span><em class="${r[5]&2?'check20':''}">${r[5]&2?T('İncele','Review'):r[5]&1?T('Bina izi','Outline'):T('Nokta','Point')}</em></button><button data-op="map" data-id="${j}" aria-label="${T('Haritada aç','Open map')} · ${label(r)}">${ic('map',18)}</button></div>`
  }).join('')||`<p>${T('Bu filtreyle kayıt bulunamadı.','No matching records.')}</p>`;
  find('#pages20').innerHTML=`<button data-op="prev" ${offset?'':'disabled'}>← ${T('Önceki','Previous')}</button><span>${list.length?fmt(offset+1)+' – '+fmt(offset+page.length):'0'}</span><button data-op="next" ${offset+25<list.length?'':'disabled'}>${T('Sonraki','Next')} →</button>`
 }
 function dashboard(){
  seq++;
  const values=province?stats.areas[province]:Object.values(stats.areas).reduce((s,v)=>s.map((n,i)=>n+v[i]),[0,0,0,0,0]);
  const items=[T('Konum','Locations'),T('Bina izi','Outlines'),T('İncelenecek','To review'),T('Birleştirilen satır','Merged rows')];
  panel().innerHTML=`<header><span>Qible Atlas &nbsp; / &nbsp; ${T('81 il','81 provinces')}</span>${close20()}</header>
   <h2>${T('Türkiye envanteri','Türkiye inventory')}</h2>
   <select id="area20" aria-label="${T('İl','Province')}"><option value="">${T('Türkiye geneli','All of Türkiye')}</option>${areas.slice().sort((a,b)=>a.localeCompare(b,'tr')).map(a=>`<option ${a===province?'selected':''}>${esc(a)}</option>`).join('')}</select>
   <div class="counts20">${items.map((s,i)=>`<div><strong>${fmt(values[i])}</strong><small>${s}</small></div>`).join('')}</div>
   <div id="audit34">${audit34()}</div><div id="audit35" aria-live="polite">${cross30?summary35():''}</div>
   ${Checks21.summary(province,mode)}${Checks21.context(mode)}
   <div class="filter20"><input type="search" id="q20" maxlength="90" aria-label="${T('Envanterde ara','Search inventory')}" placeholder="${T('Cami, ilçe veya kayıt kodu','Name, district or ID')}" value="${esc(term)}">
   <select id="flag20" aria-label="${T('Filtre','Filter')}">${[['',T('Tüm konumlar','All locations')],...(cross30?[['reg30',T('2026 · Eşleşme önerileri','2026 · Proposed links')],['review30',T('2026 · Liste dışı adaylar','2026 · Unresolved candidates')],...options32(),...options35()]:[]),...Object.entries(Checks21.title()),['2',T('Olası tekrarlar','Possible duplicates')],['merged',T('Eşleştirilmiş','Matched')],['8',T('Adında mescit','Named prayer room')],['1',T('Bina izi var','Has outline')],['label50',T('Bulunan adlar','Recovered names')],['blank',T('Adı eksik','Missing name')],['4',T('Özel erişim','Private access')]].map(([v,t])=>`<option value="${v}" ${v===mode?'selected':''}>${t}</option>`).join('')}</select></div>
   ${!mode?`<label class="group21"><input id="group21" type="checkbox" ${grouped?"checked":""}>${T("İkinci incelemede aynı ada çıkan çiftleri listede grupla","Group matching names in the list")}</label>`:""}<div class="line20"><b id="number20" aria-live="polite"></b><button data-op="csv">${ic('save8',15)} CSV</button></div>
   <details><summary>${T('Yöntem, kaynaklar ve inceleme kararları','Method, credits and decisions')}</summary>
   <p>${T("Liste gruplama, tek adaylı çiftlerde yazım farkı giderilince adı eşleşenleri ve aynı yer olarak işaretlediklerinizi birleştirir. Ayrı yerler seçimi önceliklidir. Gruplama listeye ve CSV dosyasına uygulanır. Üstteki toplamlar olası tekrarları içerir.","Grouping combines unique normalized pairs and reviewed matches in the list and CSV. Distinct votes take priority. Totals include possible duplicates.")}</p>
   <p>${T('Türkiye genelinde','Nationwide')} ${fmt(sum(stats.raw))} ${T('satırdan','rows,')} ${fmt(sum(stats.excluded))} ${T('satır ayrıldı. Ad, mesafe ve bina sınırlarıyla eşleştirme yapıldı.','excluded. Matching uses names, distances and building outlines.')} ${fmt(stats.pairs)} ${T('çift incelemede. Bina izi saf yönünü doğrulamaz.','pairs to review. Outlines cannot verify prayer rows.')}</p>
   <p>${T('Bekleyen kayıtlar her ilde birincil nedene göre sınıflandırılır. Köy önerileri için ilçe, köy adı ve adres aynı olmalı. 320 m içinde tek bina adayı aranır. Yakınında başka aday olan binalar ayrılır. Öneriler toplam sayıyı değiştirmez.','Pending records use a single primary reason. Village proposals require the district, village name and address to agree with an isolated footprint within 320 m. Proposals do not change totals.')}</p>
   <p>${T('Bina ekseni, kıbleye en yakın dikdörtgen kenarından tahmin edilir. Kare ve karmaşık planlarda yanıltıcı olabilir.','Estimates use the oriented bounding rectangle. Square or irregular buildings can be misleading.')}</p>
   <p>${ext(urls.w,licenses.w)} · ${stats.stamp.slice(0,10)} · ${ext(urls.e,licenses.e)} · ${ext(urls.k,licenses.k)} · ${ext(urls.g,licenses.g)} · ${ext('https://www.geoboundaries.org/','geoBoundaries TUR 2021 · OSM · ADM1 CC BY-SA 2.0 / ADM2 ODbL')} · ${ext('tr20/APACHE-2.0.txt','Apache 2.0')} · ${ext('tr20/audit.json',T('İşlem günlüğü','Audit log'))}</p>
   <button data-op="decisions">${T('Kararlarım','My decisions')} · ${Object.keys(decisions).length} · CSV</button></details>
   <section id="items20"></section><footer id="pages20"></footer>`;
  render()
 }
async function open(j=null){
  if(dlg.open)dlg.close();
  hideMenus();
  const node=panel(),request=++seq;
  node.innerHTML=`<header>${T('Konumlar yükleniyor…','Loading locations…')}${close20()}</header>`;
  if(!node.open)node.showModal();
  node.scrollTop=0;
  if(!search28&&!(await start())){
   if(request===seq)node.innerHTML=`<header><button data-op="retry">${T('Veri yüklenemedi. Yeniden dene','Could not load data. Retry')}</button>${close20()}</header>`;
   return
  }
  if(request!==seq||!node.open)return;
  if(!cross30&&typeof counts19!=='undefined')fetch('matches30.json',{cache:'no-cache',signal:AbortSignal.timeout(12000)}).then(r=>r.json()).then(doc=>{
   if(doc.sha256!==counts19.info.sha256||!doc.links||!Array.isArray(doc.review)||doc.codes?.length!==rows.length||Object.keys(doc.links).length!==counts19.countries[0][1].linked)throw Error('snapshot');
   cross30=doc;review30=new Set(doc.review);
   if(node.open&&find('#flag20')&&!find('[value="reg30"]')){
    find('#audit34').innerHTML=audit34();find('#audit35').innerHTML=summary35();
    const f=find('#flag20');
    f.add(new Option(T('2026 · Eşleşme önerileri','2026 · Proposed links'),'reg30'));
    f.add(new Option(T('2026 · Liste dışı adaylar','2026 · Unresolved candidates'),'review30'));
    for(const [key,title] of options32())f.add(new Option(title,key));
    render()
   }else if(node.open&&find('#parts23')&&request+1===seq&&j!=null)find('#parts23').insertAdjacentHTML('beforebegin',line30(rows[j][0]))
  }).catch(()=>{if(node.open&&find('#audit34'))find('#audit34').innerHTML='<button data-op="retry">'+T('Eşleşmeleri yeniden yükle','Retry proposed matches')+'</button>'});
  if(j!=null){province=districts[rows[j][4]][0];mode=term='';offset=0;detail(j)}else dashboard()
 }
 document.addEventListener('click',e=>{
  const btn=e.target.closest('[data-op], [data-a^="tr20:"]');
  if(!btn)return;
  if(btn.dataset.a){const action=btn.dataset.a.split(':')[1];return open(action==='open'?null:+action)}
  if(!panel().contains(btn))return;
  const {op,id,key,v}=btn.dataset;
  if(op==='close')panel().close();
  if(op==='load35')return load35();
  if(op==='filter21'){mode=mode===v?'':v;offset=0;term='';dashboard()}
  if(op==='retry21'){Checks21.load({r:rows,d:districts},lookup,decisions).then(()=>{if(panel().open&&find('#flag20'))dashboard()})}
  if(op==='retry')open();
  if(op==='back'){dashboard();panel().scrollTop=0}
  if(op==='map'){panel().close();if(orbitUI.active)orbitUI.flip(false);pick(+id)}
  if(op==='info')detail(+id);
  if(op==='vote'){
   if(v)decisions[key]=v;else delete decisions[key];
   write('pairReview20',decisions);
   for(const b of btn.parentNode.children)b.setAttribute('aria-pressed',String(b===btn))
  }
  if(op==='prev'||op==='next'){offset+=op==='prev'?-25:25;render();find('.filter20').scrollIntoView({block:'start'})}
  if(op==='decisions')csv8('qible-review',[['a','b','decision'],...Object.entries(decisions).map(([k,v])=>[...k.split('_'),v])]);
  if(op==='csv')csv8('qible-tr',[['id','name','province','district','lat','lon','outline','estimated_building_axis_deg','review','private','sources','attribution','evidence_score_5','mufti_source','suggested_name','suggestion_m','review_method','candidate_outline_m2','interior_images','grouped_ids','proposal_row_2026','proposal_method_2026','conflicting_rows_2026','pending_reason','village_osm_node','village_distance_m','review_35','peer_id','point_distance_m','footprint_gap_m','suggested_register_row','candidate_or_peer_name','osm_place','osm_place_m','geonames_id','geonames_m','outline_review','iou','ms_gap_m','ms_tile','ms_line_zero_based','ms_confidence','display_name','name_basis'],...list.map(j=>{
   const r=rows[j];return [r[0],r[1],...districts[r[4]],r[2]/1e6,r[3]/1e6,!!(r[5]&1),Number.isFinite(axes[j])?axes[j]/10000:null,!!(r[5]&2),!!(r[5]&4),refs(r).join('|'),credit(r),...Checks21.exportFields(r),grouped&&!mode?Checks21.joined(r[0]):'',...(matched30(r[0])||['','']),(cross30?.conflicts?.[r[0]]||[]).join('|'),code34(j),...(cross30?.villages?.[r[0]]||['','']),...fields35(r[0]),...fields36(r[0]),name50(r),r[1]?'original':(typeof Names50!=='undefined'&&Names50.lookup(r[0])?.[1])||'']
  })])
 });
 document.addEventListener('input',e=>{
  if(e.target.id==='q20'){term=e.target.value;offset=0;render()}
 });
 document.addEventListener('change',e=>{
  if(e.target.id==='area20'){province=e.target.value;offset=0;dashboard()}
  if(e.target.id==='group21'){grouped=e.target.checked;offset=0;render()}
  if(e.target.id==='flag20'){mode=e.target.value;offset=0;dashboard()}
 });
 panel().addEventListener('close',()=>{
  seq++;
  if(location.hash.endsWith('-turkiye'))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-turkiye$/,''))
 });
 function region70(p){
  const r=rows[number(p)];
  if(!r||r[5]&4||Math.hypot((p.lat-r[2]/1e6)*111200,(p.lng-r[3]/1e6)*84000)>45)return;
  return {area:districts[r[4]],name:name50(r),key:r[0],aliases:r[7]||[]}
 }
 return {region70,has37:id=>full29||!!loader29?.has(id),region29,stage29,failed:()=>failed29,pending:()=>indexing28,start,install,measured,bind,number,search,near,visible,frame,preview,attach,pick,open,badge,provenance,room}
})();

;
/* compare.js */
// Both samples use a common radius, the raw footprint axis and the same cutoff.
let view6=null,noCities6=false;
function compare6(city=true,totals=false,area){
 Turkey20.start();
 const p=selectedPlace(),id=p.type==='city'?p.id:745044;
 const a=p.aux?0:selected;
 view6={city,totals,totalsState:Totals19.initial(area),r:3000,t:tol,centers:[id,id===323786?745044:323786],pair:[a,a===1?0:1],tasks:[],notes:[],picker:null};
 dlg.classList.add('compare6');
 draw6();
 if(!dlg.open)dlg.showModal();
 dlg.scrollTop=0
}
function cancel6(){
 for(const task of view6.tasks)task?.abort();
 view6.tasks=[];view6.notes=[]
}
dlg.addEventListener('close',()=>{
 if(dlg.open||!view6)return;
 cancel6();view6=null;dlg.classList.remove('compare6');
 if(/-(sehir|kiyas|sayilar)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-(sehir|kiyas|sayilar)$/,''))
});
function refresh6(error=false){
 if(error)noCities6=true;
 if(view6&&!view6.totals&&view6.picker==null&&dlg.open)draw6()
}
const control6=(key,title,active)=>`<button data-a="six:${key}" aria-pressed="${!!active}">${title}</button>`;
function draw6(){
 const v=view6;
 if(v.totals)return Totals19.draw(v);
 dlg.innerHTML=`<div class="shell6">
 ${heading19(v)}
 <div class="choices6">${v.city?`<div class="switch6">${[1,3,5].map(k=>control6('km:'+k,k+' km',v.r===k*1000)).join('')}</div>`:''}
 <label>${T('Tolerans','Tolerance')}<input aria-label="${T('Karşılaştırma toleransı','Compare tolerance')}" type="range" min="1" max="45" value="${v.t}"><output>±${v.t}°</output></label></div>
 <div class="grid6"></div><div class="info6"></div></div>`;
 const slide=$('.choices6 input');
 slide.oninput=()=>{v.t=+slide.value;$('.choices6 output').textContent='±'+v.t+'°';samples6()};
 samples6()
}
function samples6(){
 const v=view6,panes=$('.grid6');
 if(v.city&&(!cities5.length||!v.centers.every(id=>ids6.has(id)))){
  panes.innerHTML=`<div class="empty6">${noCities6?T('Şehir dizini yüklenemedi.','City index unavailable.')+el('six:retry',T('Yeniden dene','Retry')):T('Şehirler yükleniyor…','Loading cities…')}</div>`;return
 }
 panes.innerHTML=[0,1].map(i=>{
  const p=v.city?ids6.get(v.centers[i]):places[v.pair[i]];
  const note=v.notes[i]||(v.city?cacheNote6(p,v.r):'');
  const n=v.city?name6(p):p.n,where=v.city?loc5({...p,foreign:true}):loc5(p);
  return `<section><button class="choose6" data-a="six:pick:${i}"><span>${esc(n)}<small>${esc(where)}</small></span>${ic('down',18)}</button>
  ${v.city?panel6(p,i):mosque6(p)}
  <div class="foot6">${el('six:go:'+i,ic('map',16)+T('Haritada aç','View on map'))}
  ${v.city?el('six:scan:'+i,v.tasks[i]?T('İptal','Cancel'):ic('world',16)+T('Çevrimiçi tara','Scan online')):orbitUI.supported(v.pair[i])?el('six:roof:'+i,ic('layers',16)+T('Çatıyı aç','Open roof')):''}</div>
  ${note?`<small role="status">${esc(note)}</small>`:''}</section>`
 }).join('');
 $('.info6').innerHTML=(v.city?`<div class="keys6"><span>${inTol()}</span><span>${outTol()}</span><span>${T('Ekseni yok','No axis')}</span></div>`:'')+
 (v.city?T('GeoNames merkezinden eşit yarıçapta, yüklü OpenStreetMap kayıtları. Oranlar yalnızca ekseni hesaplanan örneklere ait.','Loaded OpenStreetMap records in equal radii from GeoNames centers. Percentages use only measurable samples.'):T('Mavi çizgi kıbleyi, kesikli çizgi dış ekseni, mor çizgi kayıtlı saf yönünü veya tarihli tahmini gösterir.','Blue indicates qibla, dashes show the exterior axis, purple shows recorded row direction or a dated estimate.'))+' '+T('Bina ekseni, içerideki saf yönünü doğrulamaz.','A footprint cannot verify prayer rows.')
}
const line6=(label,value)=>`<div class="datum6"><span>${label}</span><b>${value}</b></div>`;
function dial6(body){
 return `<svg class="dial6" viewBox="-92 -92 184 184" aria-hidden="true"><g stroke="var(--soft)" fill="none"><circle r="75" opacity=".24"/><circle r="50" opacity=".2"/><circle r="25" opacity=".18"/><path d="M0 -76V76M-76 0H76" stroke-dasharray="2 3" opacity=".4"/><circle r="80" stroke-dasharray="1 4.02655" stroke-width="3" opacity=".46"/></g><path d="M-3 -85L0 -91L3 -85Z" fill="currentColor"/>${body}</svg>`
}
function panel6(p,i){
 const v=view6,rows=area6(p,v.r),{n,inside,unknown,median,rate}=stats6(rows,v.t);
 const dots=rows.map(({m,bearing,deg,p})=>{
  const d=m*75/v.r,x=Math.sin(bearing)*d,y=-Math.cos(bearing)*d;
  return `<circle cx="${x.toFixed(2)}" cy="${y.toFixed(2)}" r="${rows.length>110?2.1:3.3}" fill="var(--${deg==null?'soft':deg<=v.t?'good':'bad'})" stroke="var(--paper)" stroke-width=".6"><title>${esc(p.n)} · ${deg==null?'—':format(deg)}</title></circle>`
 }).join('');
 const pct=rate==null?'—':rate.toFixed(1).replace('.',T(',','.'));
 return `<div class="plot6">${dial6(dots)}<div><strong>${rate==null?pct:T('%'+pct,pct+'%')}</strong><small>${n?inTol():T('Ölçüm yok','No measurements')}</small></div></div>
 <div class="meter6" style="background:var(--${n?'bad':'line'})"><div style="width:${rate||0}%"></div></div>
 ${line6(T('Medyan sapma','Median offset'),n?format(median):'—')}
 ${line6(T('Ölçülen','Measured'),n)}
 ${line6(inTol(),inside)}
 ${line6(T('Ekseni yok','No axis'),unknown)}
 ${rows.length?el('six:rows:'+i,T('Kayıtları gör','View records')+' · '+rows.length+ic('next',15),'more6'):`<small>${T('Bu alanda kayıt yok.','No records in this area.')}</small>`}`
}
function mosque6(p){
 const q=p.q,axis=baseBearing(p),d=Math.abs(axis-q),v=view6,e=resultFor(p,v.t);
 const historic=historic6(p),rowAxis=historic?.axis??(e.kind==='conflict'||e.kind==='unknown'?null:e.axis);
 const has=Number.isFinite(rowAxis);
 const description=historic?T('2008 tahmini','2008 estimate')+' ±'+format(historic.uncertainty):stateLabel(e.kind);
 const line=(a,c,l,dash='')=>`<g transform="rotate(${a})" stroke="${c}" fill="${c}"><path d="M0 0V-${l}" stroke-width="2.8" stroke-dasharray="${dash||'none'}"/><circle cy="-${l}" r="3"/></g>`;
 const chart=line(q,'#247cf6',75)+line(axis,d<=v.t?'var(--good)':'var(--bad)',62,'5 3')+(has?line(rowAxis,'#a753ec',48):'')+'<circle r="4" fill="currentColor"/>';
 return `<div class="plot6">${dial6(chart)}<div><strong style="color:var(--${d<=v.t?'good':'bad'})">${format(d)}</strong><small>${T('Bina sapması','Exterior offset')}<br>${d<=v.t?inTol():outTol()}</small></div></div>
 ${line6(qLabel(),format(q))}${line6(T('Dış eksen','Exterior'),format(Optics.wrap(axis)))}
 ${line6(T('Saf yönü','Rows'),has?format(rowAxis):'—')}${line6(T('Saf analizi','Evidence'),description)}
 ${line6(T('Kabe’ye','To Kaaba'),p.km.toLocaleString(T('tr','en'))+' km')}`
}
function picker6(i,records){
 const v=view6;v.picker=i;
 const target=v.city?ids6.get(v.centers[i]):places[v.pair[i]];
 const heading=records?name6(target):v.city?T('Şehir seç','Select city'):T('Cami seç','Select mosque');
 dlg.innerHTML=`<div class="shell6"><div class="heading6">${ib('six:back','back',T('Geri','Back'))}<h2>${esc(heading)}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <label class="find6">${ic('search',19)}<input autocomplete="off" aria-label="${esc(heading)}" placeholder="${T('Ad veya konum ara','Find by name or location')}"></label><div class="options6"></div></div>`;
 const input=$('.find6 input'),out=$('.options6');
 const rows=records?area6(target,v.r):[];
 const render=()=>{
  const q=input.value.trim();
  if(records)out.innerHTML=rows.filter(({p})=>normalize6(p.n+' '+loc5(p)).includes(normalize6(q))).map(nearRow6).join('');
  else{
   const list=q?match6(q,v.city):v.city?[745044,323786,750269,360630,2643743,3191281,306571,311046,747712,304797,5128581,1850147,2950159,2988507].map(id=>ids6.get(id)).filter(Boolean):places;
   const items=list.filter(p=>v.city?p.id!==v.centers[1-i]:!p.aux&&p!==places[v.pair[1-i]]);
   out.innerHTML=(list.fuzzy&&items.length?`<div class="sectiontitle">${T('Yakın eşleşme','Similar')}</div>`:'')+items.slice(0,100).map(p=>el('six:set:'+(v.city?p.id:idx5.get(dbKey(p))),`<i>${ic(v.city?'world':'mosque',19)}</i><span>${esc(v.city?name6(p):p.n)}<small>${esc(loc5(v.city?{...p,foreign:true}:p))}</small></span>`,'searchrow')).join('')+(items.length>100?`<div class="sectiontitle">${T('Daha fazla sonuç için aramayı daralt.','Refine your search for more results.')}</div>`:'')
  }
  if(!out.innerHTML)out.innerHTML=`<div class="sectiontitle">${T('Eşleşen kayıt yok','No matches')}</div>`;
  out.scrollTop=0
 };
 input.oninput=render;input.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing)out.querySelector('button')?.click()};
 render();dlg.scrollTop=0;input.focus()
}
document.addEventListener('click',async e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a!=='six'||!view6)return;
 const v=view6,i=+n;
 if(k==='retry'){location.reload();return}
 if(k==='go'||k==='roof'){
  if(orbitUI.active)orbitUI.flip(false);
  const index=v.city?add5(ids6.get(v.centers[i])):v.pair[i];
  if(index>=0){moveTo(index);if(k==='roof')orbitUI.flip(true,true)}return
 }
 if(k==='mode'||k==='km'){
  cancel6();
  if(k==='mode'){v.totals=i===2;v.city=i===0;}else v.r=i*1000
 }
 if(k==='pick'||k==='rows'){cancel6();return picker6(i,k==='rows')}
 if(k==='set'){(v.city?v.centers:v.pair)[v.picker]=i}
 if(k==='set'||k==='back')v.picker=null;
 if(k==='scan'){
  if(v.tasks[i]){v.tasks[i].abort();v.tasks[i]=null;v.notes[i]='';samples6();return}
  const task=v.tasks[i]=new AbortController();
  v.notes[i]=T('Taranıyor…','Scanning…');samples6();
  let status;
  try{status=await loadArea6(ids6.get(v.centers[i]),v.r,task.signal)}
  catch{status=T('Servis yanıt vermedi. Kayıtlı örnekler korunuyor.','Service unavailable. Local samples retained.')}
  if(task.signal.aborted||v!==view6||!dlg.open)return;
  v.tasks[i]=null;v.notes[i]=status;samples6();return
 }
 draw6();dlg.scrollTop=0
});

;
/* years.js */
const dates7={"Q178643":[["P571",1550,9]],"Q80541":[["P571",1609,9],["P1619",1616,9]],"Q12506":[["P571",537,11],["P571",360,11],["P571",415,11],["P571",532,11],["P1619",537,9]],"Q756189":[["P571",1464,9]],"Q911720":[["P571",1597,9]],"Q853064":[["P571",1506,9]],"Q644677":[["P571",1548,9]],"Q2565329":[["P571",1527,9]],"Q197094":[["P571",1136,9]],"Q590900":[["P571",1763,9]],"Q1137511":[["P571",1561,9]],"Q1430090":[["P571",1755,9]],"Q1144576":[["P571",526,9]],"Q849489":[["P571",1001,7]],"Q1581190":[["P571",1562,9]],"Q6062573":[["P571",1539,9]],"Q862848":[["P571",1578,9]],"Q642478":[["P571",1325,9]],"Q31190329":[["P571",2021,11]],"Q6071846":[["P571",1577,9]],"Q614237":[["P571",1826,9]],"Q2086068":[["P571",1855,9]],"Q176380":[["P571",1856,9]],"Q2537376":[["P571",1548,9]],"Q1572431":[["P571",1581,9]],"Q956677":[["P571",1458,9]],"Q109391500":[["P571",1585,9]],"Q5637873":[["P571",1551,9]],"Q101730414":[["P571",1520,9]],"Q608787":[["P571",1201,7]],"Q56907":[["P571",1585,9]],"Q2058733":[["P571",1542,9]],"Q111461841":[["P571",1600,7]],"Q2424612":[["P571",901,7]],"Q2719785":[["P571",1871,9]],"Q60785191":[["P571",1471,9]],"Q2305473":[["P571",901,7]],"Q1590626":[["P571",1550,9]],"Q1572481":[["P571",1497,9]],"Q112717779":[["P571",1700,7]],"Q6070291":[["P571",1464,9]],"Q1153320":[["P571",1769,9]],"Q24897657":[["P571",1745,9]],"Q127418607":[["P571",1987,9]],"Q127418351":[["P571",1871,9]],"Q6022200":[["P571",1512,9]],"Q1572506":[["P571",1101,7]],"Q8082507":[["P571",1124,9]],"Q2410449":[["P571",1001,7]],"Q246275":[["P571",1100,7]],"Q127418117":[["P571",1492,10]],"Q1420984":[["P571",1100,7]],"Q110055688":[["P1619",1458,9]],"Q3866036":[["P571",1591,9]],"Q2706762":[["P571",1059,9]],"Q20474894":[["P571",1814,9]],"Q127418374":[["P571",1771,9]],"Q127418248":[["P571",1631,9]],"Q7199786":[["P571",1573,9]],"Q6061170":[["P571",1949,11]],"Q2719784":[["P571",1794,9]],"Q46999764":[["P571",2017,9]],"Q853935":[["P571",1987,9]],"Q131579877":[["P571",1500,7]],"Q131760870":[["P571",1458,9]],"Q131582949":[["P571",1486,9]],"Q131832703":[["P571",1400,7]],"Q131575449":[["P571",1600,7]],"Q131421221":[["P571",1429,9]],"Q3308631":[["P571",1438,9]],"Q4971723":[["P571",1990,9]],"Q1811339":[["P571",1977,9]],"Q4965928":[["P571",1743,9]],"Q3352688":[["P571",1910,9]],"Q2381974":[["P571",1999,9]],"Q392564":[["P571",1926,9],["P571",1922,11]],"Q26074045":[["P571",2013,9]],"Q388677":[["P571",2005,9],["P1619",2005,9]],"Q1430748":[["P571",2008,9],["P1619",2010,9]],"Q328829":[["P571",2008,9],["P1619",2008,11]],"Q126947669":[["P571",1926,9]],"Q1710283":[["P571",2000,9],["P1619",2000,11]],"Q20425063":[["P571",2000,9]]};

;
/* evidence9.js */
const Evidence9=(()=>{
 const sites=[
 [1,'relation:1564032','Süleymaniye Camii','Suleymaniye Mosque',41.016227,28.963952,'the Süleymaniye Mosque'],
 [2,'relation:18055570','Sultanahmet Camii','Blue Mosque',41.005383,28.976853,'Sultan Ahmed I Mosque'],
 [3,'way:109862851','Ayasofya Camii','Hagia Sophia',41.008516,28.979992,'Hagia Sophia'],
 [7,'relation:7656706','Şehzade Camii','Sehzade Mosque',41.013835,28.957161,'the Şehzade Mosque'],
 [9,'way:137519649','Molla Zeyrek Camii','Zeyrek Mosque',41.019708,28.957198,'Zeyrek Mosque'],
 [10,'relation:7328116','Laleli Camii','Laleli Mosque',41.010087,28.956667,'Laleli Mosque (Istanbul)'],
 [11,'way:175518494','Rüstem Paşa Camii','Rüstem Pasha Mosque',41.017664,28.9687,'Rüstem Pasha Mosque'],
 [12,'relation:18161438','Nuruosmaniye Camii','Nuruosmaniye Mosque',41.010338,28.970389,'Nuruosmaniye Mosque']
 ];
 const methods=['name','near','category'];
 const photo=u=>/^https:\/\/(thumb|upload)\.wikimedia\.org\/wikipedia\/commons\/thumb\/[a-f0-9]\/[a-f0-9]{2}\/[^/?#"'<>\\]+\/[^/?#"'<>\\]+\.(jpe?g|png|webp)$/i.test(u);
 // Retry once on the other Commons image host, keeping the same file and size.
 const alternate75=u=>photo(u)?u.replace(/^https:\/\/(thumb|upload)\./i,(_,host)=>'https://'+(host.toLowerCase()==='thumb'?'upload':'thumb')+'.'):null;
 const credit=u=>/^https:\/\/creativecommons\.org\/(licenses|publicdomain)\/[a-z0-9./-]+$/i.test(u);
 const text=s=>String(s||'').replace(/<[^>]*>/g,' ').replace(/\s+/g,' ').trim().slice(0,200);
 const fold=s=>s.toLowerCase().replaceAll('ı','i').normalize('NFD').replace(/[\u0300-\u036f]/g,'');
 function accept(site,row,api){
  if(!site||!row||row.key!==site[1]||!methods.includes(row.method)||!photo(row.img)||!/^https:\/\/commons\.wikimedia\.org\/wiki\/File:[^?#"<>\\]+$/.test(row.url)||!/^[\da-f]{40}$/i.test(row.hash))return null;
  const title=text(row.title),description=text(row.description),license=text(row.license),date=api.dateOf(row.date);
  if(!/^(CC BY(-SA)? [1-4]\.0|CC0( 1.0)?|Public domain)$/i.test(license)||!title||!row.by||row.date&&!date)return null;
  if(!api.keep(site,{title,description,dateHint:date,provider:'commons'}))return null;
  const words=fold(title+' '+description);
  if(/window|vitray|chandelier|calligraph|lamp|detail of|stained glass|sarcophag|museum|tomb|mausoleum|avize/.test(words))return null;
  const floor=/\b(hal[iı]\w*|carpets?|rugs?|prayer rows?|saflar|seccade|floor)\b|سجاد/.test(words);
  const front=/mihra[bcıp]|mihrab|minbar|mimbar|qibla wall|محراب/.test(words);
  const f=Number(row.f)>0&&Number(row.f)<=500?Number(row.f):null;
  const score=(floor?5:0)+(front?4:0)+(date?2:0)+(f>=24?1:0);
  return {key:site[1],title,description,hash:row.hash,url:row.url,img:row.img,by:text(row.by),license,link:credit(row.link)?row.link:'',date,method:row.method,f,floor,front,score,review:'candidate'}
 }
 function select(site,items,api){
  const seen=new Set(),out=[];
  for(const o of items.map(x=>accept(site,x,api)).filter(Boolean).sort((a,b)=>b.score-a.score||b.date.localeCompare(a.date)||a.url.localeCompare(b.url))){
   if(seen.has(o.hash)||seen.has(o.url))continue;
   seen.add(o.hash);seen.add(o.url);out.push(o);if(out.length>=12)break
  }
  return out
 }
 return {sites,methods,photo,alternate75,credit,select,text,accept}
})();
if(typeof module!=='undefined')module.exports=Evidence9;

;
/* insights.js */
const cutoffs7=[1453,1601,1801,1923,1951,2001,Infinity];
const era7=y=>cutoffs7.findIndex(end=>y<end);
const eraLabel7=()=>[T('1453 öncesi','Before 1453'),'1453–1600','1601–1800','1801–1922','1923–1950','1951–2000','2001+',T('Birden çok tarih','Multiple dates'),T('Tarih yok','Undated')];
function year7(value){
 const raw=String(value??'').trim();
 const y=raw.match(/^(?:ca\.?\s*|~)?(\d{3,4})(?:-\d{2}(?:-\d{2})?)?$/i)||raw.match(/^\d{1,2}\.\d{1,2}\.(\d{3,4})$/);
 if(!y||+y[1]<1||+y[1]>new Date().getFullYear())return null;
 return +y[1]
}
function time7(p){
 const ts=p.tags,docs=dates7[ts.wikidata]||[],source=docs.filter(a=>a[0]==='P571');
 const yearSet=new Set(source.filter(a=>a[2]>=9).map(a=>a[1]));
 if(!source.length&&year7(p.wiki?.year))yearSet.add(year7(p.wiki.year));
 const osm=[ts.start_date,ts['building:start_date']].filter(Boolean);
 for(const value of osm)if(year7(value))yearSet.add(year7(value));
 const years=[...yearSet].sort((a,b)=>a-b);
 const vague=source.some(a=>a[2]<9)||osm.some(x=>!year7(x)||/^(ca|~)/i.test(x));
 const year=years.length===1&&!vague?years[0]:null;
 const open=docs.filter(a=>a[0]==='P1619'&&a[2]>=9).map(a=>a[1]);
 const parts=[...new Set([...years,...osm.filter(x=>!year7(x)||/^(ca|~)/i.test(x)),...(source.some(a=>a[2]<9)?[T('Yüzyıl hassasiyeti','Century precision')]:[])])];
 return {year,group:year?era7(year):parts.length?7:8,label:parts.join(' / '),open:open.join(' / '),ref:[source.length||p.wiki?.year?'Wikidata':'',osm.length?'OSM':''].filter(Boolean).join(' · ')}
}
const sectors7=[[0,5],[5,10],[10,15],[15,30],[30,45],[45,90]];
function sample7(scope){
 const frame=scope==='frame'?new Set(inFrame()):null;
 const rows=[];
 places.forEach((p,i)=>{
  if(p.city||p.tags['tower:type']==='minaret'||(frame&&!frame.has(p))||scope==='istanbul'&&p.foreign)return;
  const deg=p.aux||!Number.isFinite(p.baseAxis)?null:Math.abs(Optics.ax(p.baseAxis-p.q));
  rows.push({p,i,deg,date:time7(p),sector:deg===null?6:sectors7.findIndex(([,max])=>deg<=max),proof:resultFor(p).kind})
 });
 return rows
}
let info7=null;
function openInfo7(mode){
 hideMenus();modal='insights';dlg.classList.remove('review');dlg.classList.add('insights7');
 info7={mode,scope:'all',group:-1,limit:12,query:'',t:tol};
 drawInfo7();
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0
}
function updateInfo7(){
 if(!info7||!$('.insights7 .zone7'))return;
 const v=info7,rows=sample7(v.scope),history=v.mode==='history',queue=v.mode==='proof';
 const groups=history?eraLabel7():queue?[T('Kanıt bekliyor','Awaiting evidence'),T('İnceleme gerekli','Needs review'),T('Ölçüm var','Measured')]:[...sectors7.map(([a,b])=>a+'–'+b+'°'),T('Ekseni yok','No axis')];
 if(history)groups[7]=T('Belirsiz / çoklu','Uncertain / multiple');
 const index=r=>history?r.date.group:queue?r.proof==='empty'?0:['unknown','conflict','boundary'].includes(r.proof)?1:2:r.sector;
 const buckets=groups.map((label,i)=>({label,list:rows.filter(r=>index(r)===i)}));
 const a=v.group<0?rows:buckets[v.group].list,stats=stats6(a,v.t);
 const stat=(name,n)=>`<div><small>${name}</small><strong>${n}</strong></div>`;
 const pct=stats.rate===null?'—':T('%','')+stats.rate.toFixed(1).replace('.',T(',','.'))+T('','%');
 const peak=Math.max(1,...buckets.map(b=>b.list.length));
 const graph=buckets.map(({label,list},i)=>{
  const s=stats6(list,v.t),max=history?Math.max(list.length,1):peak;
  return `<button data-a="ins:group:${i}" aria-pressed="${v.group===i}" ${list.length?'':'disabled'}><span>${label}</span>
  <i><u style="width:${100*s.inside/max}%"></u><u style="width:${100*(s.n-s.inside)/max}%"></u><u style="width:${100*s.unknown/max}%"></u></i><b>${list.length}</b></button>`
 }).join('');
 const note=history?T('Kuruluş ve yapı tarihleri farklı evreleri anlatabilir. Bugünkü bina ekseni, geçmişteki saf yönünü göstermez.','Building dates can refer to different phases. Current geometry cannot establish historic prayer direction.'):queue?T('Burada yalnızca cihazda kaydedilmiş saf ölçümleri sayılır. Bulunan görseller inceleme bekler.','Only saved row readings are counted. Images require review.'):T('Örneklem yüklü OSM kayıtlarıyla sınırlı. Oranlar ölçülebilen dış eksenlere aittir.','Loaded OSM sample only. Percentages use measurable exterior axes.');
 const count=history?a.filter(r=>r.date.year).length:queue?a.filter(r=>r.proof!=='empty').length:stats.n;
 const label=history?T('Tek yıl bilgisi','Single year'):queue?T('Kayıtlı saf','Row records'):T('Ölçülen yapı','Measured');
 v.items=[...a].sort((x,y)=>history?(x.date.year||Infinity)-(y.date.year||Infinity):queue?x.i-y.i:(y.deg??-1)-(x.deg??-1));
 $('.zone7').innerHTML=`<div class="figures7">${stat(T('Seçili kayıt','Selected'),a.length)}${stat(label,(history||queue)?count+'<em> / '+a.length+'</em>':count)}${stat(T('Medyan sapma','Median offset'),stats.n?format(stats.median):'—')}${stat(inTol(),pct)}</div>
 <div class="body7"><section class="bars7"><header class="title7">${history?T('Dönem içi oranlar','Share per period'):queue?T('Saf kayıtları','Prayer row records'):T('Bina sapması','Exterior offset')}${el('ins:group:-1',T('Tümü','All')+' · '+rows.length)}</header>${graph}
 <div class="keys6"><span>${inTol()}</span><span>${outTol()}</span><span>${T('Ekseni yok','No axis')}</span></div>
 <p>${note}</p>${queue?'<div class="batch7"></div>':''}${history?'<small>OpenStreetMap · Wikidata P571</small>':''}</section>
 <section class="list7"><header class="title7">${v.group===-1?T('Kayıtlar','Records'):groups[v.group]}${el('ins:export',ic('share',15)+' CSV')}</header>
 <label class="find6">${ic('search',18)}<input aria-label="${T('Kayıtlarda ara','Search records')}" value="${esc(v.query)}" placeholder="${T('Cami veya şehir ara','Search mosques or cities')}"></label><div class="items7"></div></section></div>`;
 const search=$('.list7 input');search.oninput=()=>{v.query=search.value;v.limit=12;list7();$('.items7').scrollTop=0};
 list7();if(queue){batchUI7();feed9.start()}
}
function list7(){
 const v=info7,k=normalize6(v.query);
 v.shown=v.items.filter(r=>!k||normalize6(r.p.n+' '+loc5(r.p)+' '+r.date.label).includes(k));
 $('.items7').innerHTML=v.shown.slice(0,v.limit).map(({p,i,deg,date,proof})=>{
  const text=v.mode==='history'?[date.label,date.ref].filter(Boolean).join(' · '):v.mode==='proof'?(feed9.rows(p).length?feed9.rows(p).length+T(' aday · ',' candidates · '):'')+stateLabel(proof):loc5(p);
  return el('ins:item:'+i,`<span>${esc(p.n)}<small>${esc(text||loc5(p))}</small></span><b class="${deg===null?'':deg<=v.t?'fit7':'off7'}">${deg===null?'—':format(deg)}</b>${ic('next',14)}`,'item7')
 }).join('')+(!v.shown.length?`<p>${T('Bu seçimde kayıt bulunamadı.','No records here.')}</p>`:v.shown.length>v.limit?el('ins:more',T('Daha fazla','Show more')+' · '+(v.shown.length-v.limit),'more6'):'')
}
function drawInfo7(){
 const v=info7;
 dlg.innerHTML=`<div class="shell6"><div class="heading6"><h2>${T('Atlas analizi','Atlas insights')}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <div class="tools7"><div class="switch6">${[['lab',T('Dağılım','Distribution')],['history',T('Tarih','History')],['proof',T('İç kanıt','Evidence')]].map(([key,t])=>`<button data-a="ins:mode:${key}" aria-pressed="${v.mode===key}">${t}</button>`).join('')}</div>
 <select aria-label="${T('Veri kapsamı','Scope')}">${[['all',T('Tüm atlas','Atlas')],['istanbul','İstanbul'],['frame',T('Harita alanı','Map view')]].map(([k,t])=>`<option value="${k}" ${v.scope===k?'selected':''}>${t}</option>`).join('')}</select>
 <label>±<output>${v.t}°</output><input type="range" aria-label="${T('Tolerans','Tolerance')}" min="1" max="45" value="${v.t}"></label></div><div class="zone7"></div></div>`;
 $('.tools7 select').onchange=e=>{v.scope=e.target.value;v.group=-1;v.query='';v.limit=12;updateInfo7()};
 $('.tools7 input').oninput=e=>{v.t=+e.target.value;$('.tools7 output').textContent=v.t+'°';updateInfo7()};updateInfo7()
}
function export7(){
 const v=info7;
 const quote=t=>'"'+String(t??'').replace(/^(?=\s*[=+\-@])/,"'").replaceAll('"','""')+'"';
 const rows=[['osm','name','location','start_dates','date_sources','qibla_deg','exterior_offset_deg','tolerance_deg','row_evidence','license'],...v.shown.map(({p,date,deg,proof})=>[dbKey(p),p.n,loc5(p),date.label,date.ref,p.q.toFixed(3),deg?.toFixed(3),v.t,proof,'OpenStreetMap contributors ODbL / Wikidata CC0'])];
 const a=document.createElement('a');a.download='qible-'+v.mode+'.csv';a.href=URL.createObjectURL(new Blob(['\ufeff'+rows.map(row=>row.map(quote).join(',')).join('\r\n')],{type:'text/csv'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000)
}
document.addEventListener('click',e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[],v=info7;if(a!=='ins'||!v)return;
 if(k==='scan')return batch7();
 if(k==='sync')return feed9.start(true);
 if(k==='mode'){v.job?.abort();v.mode=n;v.group=-1;v.query='';v.limit=12;drawInfo7()}
 if(k==='group'){v.group=v.group===+n?-1:+n;v.limit=12;v.query='';updateInfo7()}
 if(k==='more'){v.limit+=24;list7()}
 if(k==='export')export7();
 if(k==='item'){
  const mode=v.mode;if(orbitUI.active)orbitUI.flip(false);
  moveTo(+n);
  if(mode==='proof'&&!places[+n].aux)startLab(places[+n],3)
 }
});
dlg.addEventListener('close',()=>{
 if(dlg.open)return;
 info7?.job?.abort();info7=null;dlg.classList.remove('insights7');
 if(/-(tarih|analiz|kanit|pusula)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-(tarih|analiz|kanit|pusula)$/,''))
});
const pilots7=Evidence9.sites.map(m=>m[0]-1);
function batchUI7(){
 const pane=$('.batch7'),v=info7;if(!pane||!v)return;
 const memo=read('commons5',{});
 const data=feed9.data;
 pane.innerHTML=`<div class="title7">${T('Otomatik tarama','Automatic scan')}${ib('ins:sync','sync9',T('Raporu yenile','Refresh feed'))}</div>
 <div class="summary9"><strong>${data?.count??'–'}</strong><span>${T('görsel adayı · 8 cami','image candidates · 8 mosques')}<small>${feed9.summary()}</small></span></div>
 <div class="eight9">${pilots7.map(i=>{
  const p=places[i],cache=memo[dbKey(p)],fresh=cache&&Date.now()-cache.at<86400000;
  const stats=data?.stats.get(dbKey(p)),imgs=feed9.rows(p);
  const count=new Set([...imgs,...(fresh?cache.rows:[])].map(o=>o.hash||o.url)).size;
  const status=v.progress?.[i]||(stats||fresh?(stats?.missing?T('Kısmi · ','Partial · '):!stats&&cache?.failed&&fresh?T('Yerel · ','Local · '):'')+count:'—');
  return el('ins:item:'+i,`<span>${esc(p.n)}</span><b>${esc(status)}</b>${ic('next',14)}`,'item7')
 }).join('')}</div>${el('ins:scan',ic(v.job?'x':'scan',17)+(v.job?T('Taramayı durdur','Stop scan'):T('Şimdi tara','Scan now')),'run7')}
 <p role="status">${v.message||T('Wikimedia Commons · Adayları incelemek için camiyi seç. Kısmi taramada bazı sorgular yanıtsız kaldı.','Wikimedia Commons · Select a site to review candidates. Partial scans have unanswered requests.')}</p>`
}
async function batch7(){
 const v=info7;
 if(v.job){v.job.abort();return}
 const job=v.job=new AbortController();v.progress={};let added=0,errors=0;
 try{
  for(const i of pilots7){
   if(job.signal.aborted||!dlg.open)break;
   const p=places[i],memo=read('commons5',{})[dbKey(p)];
   if(memo&&Date.now()-memo.at<(memo.failed?900000:86400000)){
    v.progress[i]=(memo.failed?T('Kısmi','Partial'):T('Kayıtlı','Cached'))+' · '+memo.rows.length;if(memo.failed)errors++;continue
   }
   v.message=p.n;v.progress[i]=T('Taranıyor','Scanning');batchUI7();
   const prior=[...(sourcesByIndex[i]||[]),...p.interior,...feed9.rows(p),...(memo?.rows||[])];
   const {add,failed,total}=await photos7(p,i,prior,job.signal);
   if(failed)errors++;
   added+=add.length;
   v.progress[i]=failed===total?T('Erişilemedi','Unavailable'):(failed?T('Kısmi','Partial'):T('Yeni','New'))+' · '+add.length;
   batchUI7();
   if(i!==pilots7.at(-1))await new Promise(resolve=>setTimeout(resolve,1200))
  }
 }catch{if(!job.signal.aborted)errors++}
 finally{
  v.job=null;
  if(job.signal.aborted)v.progress={};
  v.message=(job.signal.aborted?T('Durduruldu · ','Stopped · '):'')+added+T(' yeni aday',' new candidates')+(errors?' · '+errors+T(' eksik tarama',' incomplete scans'):'');
  if(v===info7&&dlg.open)batchUI7()
 }
}

;
/* compass.js */
let nav7=null;
// Horizontal top-of-screen heading. WebKit reports degrees clockwise, absolute alpha is counterclockwise.
function heading7(e,angle=0){
 if([e.beta,e.gamma].some(v=>Number.isFinite(v)&&Math.abs(v)>24))return {error:'tilt'};
 const apple=Number.isFinite(e.webkitCompassHeading)&&e.webkitCompassHeading>=0;
 if(apple&&Number.isFinite(e.webkitCompassAccuracy)&&(e.webkitCompassAccuracy<0||e.webkitCompassAccuracy>30))return {error:'weak'};
 const value=apple?e.webkitCompassHeading:e.absolute===true&&Number.isFinite(e.alpha)?-e.alpha:null;
 return value===null?null:{angle:Optics.wrap(value+angle),accuracy:apple&&Number.isFinite(e.webkitCompassAccuracy)?e.webkitCompassAccuracy:null}
}
const smooth7=(prev,next,f=.28)=>prev===null?next:prev+Optics.diff(next,prev)*f;
function compass7(ask=false){
 hideMenus();modal='compass';dlg.classList.remove('review');dlg.classList.add('compass7');
 const p=selectedPlace(),v=nav7={point:p,heading:0,live:false,waiting:false,gps:false,version:0,accuracy:null,rotation:0};
 dlg.innerHTML=`<div class="shell6"><div class="heading6"><h2>${T('Kıble pusulası','Qibla compass')}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <div class="point7">${ic('location',16)}<span></span></div>
 <div class="dialWrap7"><svg viewBox="-160 -160 320 320" class="face7" aria-hidden="true">
 <circle r="150" fill="var(--light)"/><circle r="114" fill="var(--paper)" stroke="var(--line)"/>
 <g class="wheel7">${Array.from({length:120},(_,i)=>`<path d="M0 -141V-${i%5?136:130}" transform="rotate(${3*i})" stroke="${i?'var(--soft)':'var(--bad)'}" stroke-width="${i%5?1:2}" opacity="${i%5?.52:1}"/>`).join('')}
 ${[T('K','N'),T('D','E'),T('G','S'),T('B','W')].map((d,i)=>`<text y="-117" text-anchor="middle" transform="rotate(${i*90})" fill="${i?'var(--ink)':'var(--bad)'}" font-weight="650" font-size="12">${d}</text>`).join('')}</g>
 <circle r="91" stroke="var(--line)" fill="none" stroke-dasharray="2 4"/><path d="M-5 -156L0 -144L5 -156Z" fill="var(--ink)"/>
 <g class="needle7"><path d="M-11 -91L0 -121L11 -91L0 -96Z" fill="currentColor"/><circle cy="-88" r="2.5" fill="currentColor"/></g></svg>
 <div class="aim7"><small></small><strong></strong><span></span></div></div>
 <div class="read7"></div>
 <div class="mapActions76" hidden>${el('nav7:map',ic('map',17)+Location76.show())}${cardOpen&&Routes67.available(p)?el('nav7:route',ic('route67',17)+'<span>'+esc(Locale52.label(p))+'</span>','',Routes67.title()):el('nav7:near',ic('mosque',17)+Routes67.nearest())}</div>
 <label class="manual7">${T('Elle yön ayarı','Manual heading')}<input type="range" min="0" max="359" value="0" aria-label="${T('Yönü elle ayarla','Adjust heading manually')}"></label>
 <div class="act7">${el('nav7:sensor',ic('compass',17)+T('Sensörü aç','Start sensor'))}${el('nav7:gps',ic('center',17)+T('Konumumu kullan','My location'))}</div>
 <div class="status7" role="status"></div><p class="note7">${T('Telefonu düz tut. Kıble gerçek kuzeye göredir. Cihaz manyetik kuzeyi kullanıyorsa yerel sapma sonucu etkiler.','Keep your phone flat. Qibla uses true north. Local declination affects devices using magnetic north.')}</p></div>`;
 $('.manual7 input').oninput=e=>{v.manual=v.heading=+e.target.value;renderCompass7()};
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0;
 renderCompass7();if(ask)locate7()
}
function renderCompass7(){
 const v=nav7;if(!v||!dlg.open)return;
 const p=v.point,ok=Number.isFinite(v.heading),a=ok?v.heading:0,d=Optics.diff(p.q,a),near=metric6(p,{lat:21.4225,lng:39.8262}).m<=Math.max(1,v.geoAcc||0);
 const live=v.live||v.waiting;
 $('.point7 span').textContent=v.gps?T('Konumum','My location')+' · ±'+range6(v.geoAcc):Locale52.label(p)+' · '+(loc5(p)||coords(p));
 const label=near?T('Konum belirsiz','Uncertain position'):!ok?T('Ölçüm bekleniyor','Awaiting reading'):Math.abs(d)<2?T('Hizada','Aligned'):d>0?T('Sağa dön','Turn right'):T('Sola dön','Turn left');
 $('.aim7 small').textContent=!live?T('ELLE AYAR','MANUAL'):v.live?T('SENSÖR','SENSOR'):T('BEKLENİYOR','WAITING');
 $('.aim7 strong').textContent=ok&&!near?format(Math.abs(d)):'—';
 $('.aim7 span').textContent=label;
 const needle=$('.needle7');
 needle.style.opacity=ok&&!near?1:0;needle.style.color=Math.abs(d)<2?'var(--good)':'var(--bad)';
 v.rotation=smooth7(v.rotation,d,1);needle.style.transform='rotate('+v.rotation+'deg)';
 $('.wheel7').style.transform='rotate('+(-a)+'deg)';
 const data=(name,val)=>`<div>${name}<b>${val}</b></div>`;
 $('.read7').innerHTML=data(T('Kıble','Qibla'),near?'—':format(p.q))+data(T('Yön','Heading'),ok?format(Optics.wrap(a)):'—')+data(T('Kabe’ye','Distance'),range6(metric6(p,{lat:21.4225,lng:39.8262}).m));
 $('.manual7 input').disabled=live;
 $('.manual7 input').value=Math.round(Optics.wrap(a))%360;
 const toggle=$('[data-a="nav7:sensor"]');toggle.innerHTML=ic('compass',17)+(live?T('Elle ayarla','Manual'):T('Sensörü aç','Start sensor'));
 const gps=$('[data-a="nav7:gps"]');
 gps.disabled=!!v.locating;
 const actions=$('.mapActions76');actions.hidden=!v.gps;
 gps.innerHTML=ic('center',17)+(v.locating?Location76.locating():v.gps?Location76.t('Konumu kapat','Clear location','Standort löschen','Effacer la position','清除位置','清除位置'):T('Konumumu kullan','My location'));
 $('.status7').textContent=[v.status,v.geoMessage].filter(Boolean).join(' · ')
}
function stopSensor7(message=''){
 const v=nav7;if(!v)return;
 clearTimeout(v.timer);v.version++;v.live=false;v.waiting=false;v.status=message;v.heading=v.manual??0;
 window.removeEventListener('deviceorientation',sensor7,true);window.removeEventListener('deviceorientationabsolute',sensor7,true);
 renderCompass7()
}
function sensor7(e){
 const v=nav7;if(!v||!dlg.open||!v.live)return;
 const sample=heading7(e,screen.orientation?.angle??window.orientation??0);if(!sample)return;
 const now=performance.now();if(now-v.tick<55)return;v.tick=now;
 clearTimeout(v.timer);v.timer=setTimeout(()=>{if(v===nav7)stopSensor7(T('Sensör durdu. Elle ayar açık.','Sensor stopped. Manual mode.'))},5000);
 if(sample.error){v.heading=null;v.status=sample.error==='tilt'?T('Cihazı yatay tut.','Hold the phone flat.'):T('Manyetik parazitten uzaklaş.','Move away from magnetic interference.')}
 else{
  v.heading=smooth7(v.heading,sample.angle);
  v.status=T('Cihaz yönü','Device heading')+(sample.accuracy===null?'':' · ±'+format(sample.accuracy))
 }
 renderCompass7()
}
async function startSensor7(){
 const v=nav7;if(!v)return;
 if(v.live||v.waiting)return stopSensor7();
 const token=++v.version;v.heading=null;v.waiting=true;v.status=T('Sensör bekleniyor…','Waiting for sensor…');renderCompass7();
 try{
  if(!window.isSecureContext||!window.DeviceOrientationEvent)throw Error();
  if(typeof DeviceOrientationEvent.requestPermission==='function'&&await DeviceOrientationEvent.requestPermission(true)!=='granted')throw Error();
  if(nav7!==v||!dlg.open||token!==v.version)return;
  v.live=true;v.waiting=false;v.tick=-Infinity;
  window.addEventListener('deviceorientationabsolute',sensor7,true);window.addEventListener('deviceorientation',sensor7,true);
  v.timer=setTimeout(()=>{if(nav7===v)stopSensor7(T('Mutlak yön alınamadı. Elle ayar açık.','Absolute heading unavailable. Manual mode.'))},5500)
 }catch{if(nav7===v&&token===v.version)stopSensor7(T('Sensör veya izin yok. Elle ayar açık.','Sensor unavailable or permission denied. Manual mode.'))}
}
// A short-lived fix is separate from mosque data, saved locations and share URLs.
const Location76=(()=>{
 const t=(...v)=>v[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||v[1];
 const here=()=>t('Konumum','My location','Mein Standort','Ma position','我的位置','我的位置');
 const show=()=>t('Haritada göster','Show on map','Auf Karte zeigen','Voir sur la carte','在地图上显示','在地圖上顯示');
 const locating=()=>t('Konum aranıyor…','Locating…','Standortsuche…','Localisation…','定位中…','定位中…');
 const error=e=>e?.code===1?t('Konum izni kapalı. Tarayıcı ayarlarından izin verebilirsin.','Allow location in browser settings.','Standort im Browser zulassen.','Autorisez la position dans le navigateur.','请在浏览器中允许定位。','請在瀏覽器中允許定位。'):t('Konum alınamadı. Tekrar dene.','Location unavailable. Try again.','Standort nicht verfügbar. Erneut versuchen.','Position indisponible. Réessayez.','无法定位，请重试。','無法定位，請重試。');
 let point=null,expiry,marker,serial=0,pair;
 function endPair(){
  pair?.node.remove();pair=null
 }
 // Only the explicit two-point overview changes zoom. No device location in links.
 function fit(a,b,w,h,scale){
  const side=Math.min(97,w*.21),top=Math.min(160,h*.35),bottom=Math.min(134,h*.3);
  const zoom=Math.max(.00055,Math.min(9,(w-2*side)/Math.max(.00001,Math.abs(a[0]-b[0]))/scale,
    (h-top-bottom)/Math.max(.00001,Math.abs(a[1]-b[1]))/scale));
  return {zoom,x:(a[0]+b[0])/2,y:(a[1]+b[1])/2+(bottom-top)/(2*zoom*scale)}
 }
 function both(fix,p){
  if(!fix||get()!==fix||p!==selectedPlace()||!cardOpen||!Routes67.available(p))return toast(error());
  if(Math.max(Math.abs(p.lat),Math.abs(fix.lat))>85.05)return toast(t('Harita sınırı dışında','Outside map bounds','Außerhalb der Karte','Hors carte','超出地图范围','超出地圖範圍'));
  if(orbitUI.active)orbitUI.flip(false);
  stopFly();hideMenus();if(dlg.open)dlg.close();endPair();
  cardOpen=false;locked=false;layers.pins=true;cardUI();size();
  const frame=fit(xy5(fix.lat,fix.lng),[p.x,p.y],W,H,S/manualZoom);
  const node=document.createElement('button'),name=Locale52.label(p)||p.n;
  node.className='target78';node.setAttribute('aria-label',name);
  node.innerHTML=ic('mosque',22)+'<span>'+esc(name)+'</span>';
  node.dataset.a='pick:'+selected;
  map.append(node);pair={node,p};
  manualZoom=frame.zoom;zoomChosen69=true;cx=frame.x;cy=frame.y;
  size();paint();map.focus({preventScroll:true})
 }
 function overlay(){
  if(!pair)return;
  if(cardOpen||!get()||pair.p!==selectedPlace()){endPair();return}
  const [x,y]=position(pair.p.x,pair.p.y);
  const [a,b]=position(...xy5(point.lat,point.lng));
  const near=Math.hypot(x-a,y-b)<48;
  pair.node.hidden=x<0||x>W||y<0||y>H;
  pair.node.classList.toggle('near78',near);
  pair.node.style.transform='translate3d('+x+'px,'+y+'px,0) translate(-50%,'+(near?'32%':'-50%')+')';
  return [[x,y,54],[a,b,34]]
 }
 const get=()=>point&&Date.now()-point.time<300000?point:null;
 function clear(){
  endPair();serial++;clearTimeout(expiry);point=null;marker?.remove();marker=null;
  document.querySelector('.gps76')?.remove()
 }
 function request(){
  const id=++serial;
  return new Promise((resolve,reject)=>{
   const fail=e=>{if(id===serial&&e?.code===1)clear();reject(e)};
   if(!navigator.geolocation)return fail();
   navigator.geolocation.getCurrentPosition(({coords:c,timestamp})=>{
    if(id!==serial)return reject(Error('cancelled'));
    if(!c||![c.latitude,c.longitude,c.accuracy].every(Number.isFinite)||Math.abs(c.latitude)>90||Math.abs(c.longitude)>180||c.accuracy<0)return fail();
    const time=Math.min(Date.now(),timestamp||Date.now());
    if(Date.now()-time>60000)return fail();
    resolve({lat:c.latitude,lng:c.longitude,accuracy:c.accuracy,time})
   },fail,{enableHighAccuracy:true,timeout:10000,maximumAge:20000})
  })
 }
 function save(fix){
  clearTimeout(expiry);point=fix;
  expiry=setTimeout(()=>{
   clear();
   if(nav7?.gps&&dlg.open&&modal==='compass'){
    nav7.gps=false;nav7.point=selectedPlace();nav7.geoAcc=0;nav7.geoMessage=error();renderCompass7()
   }
  },Math.max(0,fix.time+300000-Date.now()));
  draw()
 }
 function draw(){
  if(!point)return;
  if(!get())return clear();
  const p=point;
  if(!marker){
   marker=document.createElement('div');marker.className='fix76';
   marker.setAttribute('role','img');marker.innerHTML='<i></i><span></span>';map.append(marker)
  }
  let control=$('.gps76');
  if(!control){
   control=document.createElement('button');control.className='floater loc gps76';
   control.innerHTML=ic('center',21);control.onclick=()=>focus();
   $('#tools').append(control)
  }
  const label=here()+' · ±'+range6(p.accuracy);
  if(marker.getAttribute('aria-label')!==label){
   marker.setAttribute('aria-label',label);marker.lastElementChild.textContent=label
  }
  if(control.title!==label){control.title=label;control.setAttribute('aria-label',label)}
  const [x,y]=position(...xy5(p.lat,p.lng));
  marker.hidden=orbitUI.active||!Number.isFinite(x+y)||x<0||y<0||x>W||y>H;
  if(marker.hidden)return;
  const r=p.accuracy*S*16384/(40075017*Math.cos(p.lat*rad));
  marker.style.transform='translate3d('+x+'px,'+y+'px,0)';
  marker.style.setProperty('--circle76',Math.min(2*Math.hypot(W,H),2*r)+'px')
 }
 function focus(){
  endPair();
  const p=get();if(!p)return toast(error());
  if(Math.abs(p.lat)>85.05)return toast(t('Harita sınırı dışında','Outside map bounds','Außerhalb der Karte','Hors carte','超出地图范围','超出地圖範圍'));
  if(orbitUI.active)orbitUI.flip(false);
  stopFly();hideMenus();if(dlg.open)dlg.close();
  cardOpen=false;locked=false;layers.pins=true;
  manualZoom=Math.max(manualZoom,1.9);zoomChosen69=true;
  cardUI();size();[cx,cy]=xy5(p.lat,p.lng);paint();map.focus({preventScroll:true})
 }
 return {get,request,save,clear,focus,draw,t,here,show,locating,error,fit,both,overlay,endPair,paired:()=>!!pair}
})();
function locate7(){
 const v=nav7;if(!v||v.locating)return;
 if(v.gps){Location76.clear();v.point=selectedPlace();v.gps=false;v.geoAcc=0;v.geoMessage='';return renderCompass7()}
 v.locating=true;v.geoMessage=Location76.locating();renderCompass7();
 const active=()=>nav7===v&&dlg.open&&modal==='compass';
 Location76.request().then(fix=>{
  if(!active())return;
  Location76.save(fix);
  v.point={...fix,axis:0};calc(v.point);
  v.geoAcc=fix.accuracy;v.gps=true;v.geoMessage='';v.locating=false;renderCompass7()
 },e=>{
  if(!active())return;
  v.locating=false;v.geoMessage=Location76.error(e);renderCompass7()
 })
}
function exit76(){
 stopSensor7();nav7=null;dlg.classList.remove('compass7')
}
document.addEventListener('click',e=>{
 const key=e.target.closest('[data-a]')?.dataset.a;
 if(key==='nav7:sensor')startSensor7();
 if(key==='nav7:gps')locate7();
 if(key==='nav7:map')Location76.focus();
 if(key==='nav7:near'){exit76();Routes67.open(true)}
 if(key==='nav7:route'){exit76();Routes67.open()}
});
document.addEventListener('visibilitychange',()=>{if(document.hidden&&nav7)stopSensor7()});
dlg.addEventListener('close',()=>{if(nav7&&!dlg.open){exit76()}});

;
/* rank.js */
const core8=[745044,323786,311046,750269,747712,306571,304797,2643743,2988507,5128581,2950159,360630,3191281,1850147];
const percent8=n=>Number.isFinite(n)?T('%','')+n.toFixed(1).replace('.',T(',','.'))+T('','%'):'—';
const deg8=n=>Number.isFinite(n)?format(n):'—';
const cityCountry8=p=>(english?en5:tr5).of(p.cc);
const unit8=(title,values,current)=>`<select aria-label="${title}">${values.map(([value,label])=>`<option value="${esc(value)}" ${current===value?'selected':''}>${esc(label)}</option>`).join('')}</select>`;
const summary8=(rows,t)=>{
 const s=stats6(rows,t);
 const packaged=rows.reduce((sum,r)=>sum+Number(r.p?bundled8.has(dbKey(r.p)):r.dataset==='atlas'),0);
 return {...s,packaged,extra:rows.length-packaged,total:rows.length,outside:s.n-s.inside,avg:s.n?rows.reduce((sum,r)=>sum+(r.deg??0),0)/s.n:null}
};
function rankings8(cities,r,t,min,sort){
 const ranked=[],small=[];
 const collator=new Intl.Collator(english?'en':'tr');
 for(const city of cities){
  const rows=area6(city,r),entry={city,rows,...summary8(rows,t)};
  (entry.n>=min?ranked:small).push(entry)
 }
 const score=e=>({median:-e.median,n:e.n,avg:-e.avg,rate:e.rate})[sort];
 const tie=(x,y)=>y.n-x.n||collator.compare(name6(x.city),name6(y.city))||x.city.id-y.city.id;
 ranked.sort((x,y)=>score(y)-score(x)||tie(x,y));
 ranked.forEach((entry,i)=>entry.rank=i&&score(ranked[i-1])===score(entry)?ranked[i-1].rank:i+1);
 return {ranked,small:small.sort(tie)}
}
let board8=null,globalReady8=false,globalError8=false;
const coverage8=s=>T(s.packaged+' paket kaydı · '+s.extra+' ek kayıt',s.packaged+' bundled · '+s.extra+' additional');
const texts8=()=>[T('Şehir sıralaması','City rankings'),T('Rapor ve paylaşım','Reports & sharing'),T('Yüklü örnekler, şehirlerin tüm camilerini temsil etmez. Bina ekseni içerideki saf yönünü doğrulamaz.','Samples do not represent entire cities. The exterior axis cannot establish indoor prayer direction.')];
function newBoard8(){
 const list=read('cities8',[]);
 const more=Array.isArray(list)?list.filter(Number.isSafeInteger).slice(-40):[];
 return {r:5000,t:tol,min:10,sort:'rate',extra:more,cc:'',chosen:null,notes:{},scan:null,query:''}
}
function boardCities8(v){
 return [...new Set([...core8,...v.extra,...snapshot6().map(o=>o.id)])].map(id=>ids6.get(id)).filter(Boolean)
}
function showBoard8(state){
 Turkey20.start();
 hideMenus();modal='leader';dlg.classList.remove('review','report8');dlg.classList.add('board8');
 board8=state||newBoard8();
 if(!dlg.open)dlg.showModal();
 drawBoard8();dlg.scrollTop=0
}
function ready8(){
 if(!dlg.open)return;
 if(board8)drawBoard8();
 if(report8)drawReport8()
}
function drawBoard8(){
 const v=board8;
 if(!v)return;
 const cities=boardCities8(v),cc=[...new Set(cities.map(c=>c.cc))].sort();
 const loading=!cities5.length||!globalReady8||Turkey20.pending();
 dlg.innerHTML=`<div class="shell6">
 <div class="heading6"><h2>${texts8()[0]}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 ${loading?`<div class="waiting8">${noCities6?T('Şehir dizini açılamadı.','City index unavailable.')+el('rank:reload',T('Tekrar dene','Retry')):T('Veriler yükleniyor…','Loading data…')}</div>`:`
 <div class="filters8">
 <div class="lookup8"><label class="find6">${ic('search',18)}<input aria-label="${T('Şehir ekle','Add city')}" placeholder="${T('Şehir ara veya ekle','Find or add a city')}" autocomplete="off"></label><div class="hits8" hidden></div></div>
 ${unit8(T('Ülke','Country'),[['',T('Tüm ülkeler','All countries')],...cc.map(c=>[c,cityCountry8({cc:c})])],v.cc)}
 ${unit8(T('Sıralama ölçütü','Sort by'),[['rate',T('Tolerans içi oran','Within tolerance')],['median',T('Medyan sapma','Median offset')],['avg',T('Ortalama sapma','Mean offset')],['n',T('Ölçüm sayısı','Measured count')]],v.sort)}</div>
 <div class="settings8"><div class="switch6">${[1000,3000,5000].map(r=>`<button data-a="rank:rad:${r}" aria-pressed="${v.r===r}">${r/1000} km</button>`).join('')}</div>
 ${unit8(T('En az ölçüm','Minimum sample'),[5,10,20,50].map(n=>[n,T('En az '+n+' ölçüm','At least '+n)]),v.min)}
 <label><output>±${v.t}°</output><input type="range" min="1" max="45" value="${v.t}" aria-label="${T('Tolerans','Tolerance')}"></label></div>
 <div class="rankSummary8"></div><div class="rankRows8"></div>
 <div class="rankFoot8"><span>${texts8()[2]} ${T('Her merkez için aynı yarıçap kullanılır.','All centers share the same radius.')}</span>${el('rank:csv',ic('save8',16)+' CSV')}</div>`}</div>`;
 if(loading)return;
 const [country,sort,min]=$$('.board8 select');
 country.onchange=()=>{v.cc=country.value;v.chosen=null;table8()};
 sort.onchange=()=>{v.sort=sort.value;table8()};
 min.onchange=()=>{v.min=+min.value;table8()};
 const slider=$('.settings8 input');slider.oninput=()=>{v.t=+slider.value;$('.settings8 output').textContent='±'+v.t+'°';table8()};
 const input=$('.lookup8 input'),suggestions=$('.hits8');
 input.onfocus=input.oninput=()=>{
  const q=input.value.trim(),matches=q?match6(q).slice(0,8):cities;
  suggestions.innerHTML=matches.map(c=>el('rank:add:'+c.id,`<span>${esc(name6(c))}<small>${esc(cityCountry8(c))}</small></span>${ic(cities.includes(c)?'next':'plus',17)}`,'item7')).join('')||`<p>${T('Eşleşme yok','No matches')}</p>`;
  suggestions.hidden=false
 };
 input.onkeydown=e=>{
  if(e.key==='ArrowDown'&&!suggestions.hidden){e.preventDefault();suggestions.querySelector('button')?.focus()}
  if(e.key==='Escape'&&!suggestions.hidden){e.preventDefault();suggestions.hidden=true}
  if(e.key==='Enter'&&!e.isComposing&&!suggestions.hidden)suggestions.querySelector('button')?.click()
 };
 $('.lookup8').onfocusout=e=>{if(e.relatedTarget&&!e.currentTarget.contains(e.relatedTarget))suggestions.hidden=true};
 dlg.onpointerdown=e=>{if(!e.target.closest('.lookup8'))suggestions.hidden=true};
 table8()
}
function table8(){
 const v=board8,cache=snapshot6();
 const {ranked,small}=rankings8(boardCities8(v).filter(c=>!v.cc||v.cc===c.cc),v.r,v.t,v.min,v.sort);
 v.entries=[...ranked,...small];
 const avg=v.sort==='avg',sortLabel=avg?T('Ortalama','Mean'):T('Medyan','Median');
 $('.rankSummary8').innerHTML=`<span>${globalError8?T('Ek veriler alınamadı · ','Extra data unavailable · '):''}${ranked.length} ${T('şehir sıralandı','cities ranked')} · ${small.length} ${T('eşik altında','below threshold')}</span><span>${T('Ölçülen','Measured')}</span><span>${sortLabel}</span><span>${inTol()}</span>`;
 const row=x=>{
  const p=x.city,id=p.id,open=v.chosen===id;
  const badges=v.notes[id]||cacheNote6(p,v.r,cache);
  return `<div class="rankOne8 ${open?'expanded8':''}" id="place8-${id}">
  <button class="rankBtn8" data-a="rank:show:${id}" aria-expanded="${open}"><span class="cityName8"><em>${x.rank||'–'}</em><span>${esc(name6(p))}<small>${esc(cityCountry8(p))}</small></span></span>
  <span><small>${T('Ölçülen','Measured')}</small>${x.n}</span><span><small>${sortLabel}</small>${deg8(avg?x.avg:x.median)}</span>
  <span class="rate8"><i><u style="width:${x.rate??0}%"></u></i><b>${percent8(x.rate)}</b>${ic('down',16)}</span></button>
  ${open?`<div class="rankInfo8">
   <div>${x.n?`${x.inside} ${inTol().toLowerCase()} · ${x.outside} ${outTol().toLowerCase()} · ${x.unknown} ${T('eksensiz','no axis')}`:T('Ölçülebilir bina yok. Çevrimiçi taramayı deneyebilirsin.','No measured buildings. Try scanning online.')}
    <small>${coverage8(x)}</small>
    ${badges?`<small role="status">${esc(badges)}</small>`:''}</div>
   <div>${el('rank:scan:'+id,v.scan?.id===id?T('Durdur','Stop'):ic('world',15)+T('Tara','Scan'))}${el('rank:compare:'+id,ic('compare',15)+T('Karşılaştır','Compare'))}${x.total?el('rank:report:'+id,ic('report8',15)+T('Rapor','Report')):''}${el('rank:map:'+id,ic('map',16),'',T('Haritada aç','Map'))}</div>
   </div>`:''}</div>`
 };
 $('.rankRows8').innerHTML=ranked.map(row).join('')+(small.length?`<div class="low8">${T('Sıralama dışında','Unranked')} · ${v.min} ${T('ölçümden az','or more required')}</div>`+small.map(row).join(''):'')
}
function focus8(id){
 const row=$('#place8-'+id);
 row?.scrollIntoView({block:'nearest'});row?.querySelector('button')?.focus({preventScroll:true})
}
function stopRank8(){
 const v=board8;if(!v?.scan)return;
 v.scan.ctrl.abort();delete v.notes[v.scan.id];v.scan=null
}
function exitBoard8(){
 stopRank8();board8=null;dlg.onpointerdown=null;dlg.classList.remove('board8')
}
async function scanRank8(id){
 const v=board8,stop=v.scan?.id===id;
 stopRank8();if(stop){table8();return}
 const ctrl=new AbortController();
 v.scan={id,ctrl};v.notes[id]=T('Taranıyor…','Scanning…');table8();
 let label;
 try{label=await loadArea6(ids6.get(id),v.r,ctrl.signal)}
 catch{label=T('Servise ulaşılamadı. Kayıtlı örnekler korunuyor.','Service unavailable. Local sample retained.')}
 if(v!==board8||ctrl.signal.aborted)return;
 v.scan=null;v.notes[id]=label;table8();if(v.chosen===id)focus8(id)
}
document.addEventListener('click',e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[],v=board8,id=+n;
 if(a!=='rank'||!v)return;
 if(k==='reload')return location.reload();
 if(k==='show'){v.chosen=v.chosen===id?null:id;table8();focus8(id)}
 if(k==='add'){
  if(!core8.includes(id)){v.extra=[...v.extra.filter(x=>x!==id),id].slice(-40);write('cities8',v.extra)}
  v.cc='';v.chosen=id;drawBoard8();focus8(id)
 }
 if(k==='rad'){stopRank8();v.r=id;v.notes={};drawBoard8();if(v.chosen)focus8(v.chosen)}
 if(k==='compare'){
  const other=v.entries.find(x=>x.city.id!==id)?.city.id||(id===745044?323786:745044);
  exitBoard8();modal='compare';compare6();view6.centers=[id,other];view6.t=v.t;view6.r=v.r;draw6()
 }
 if(k==='map'){if(orbitUI.active)orbitUI.flip(false);moveTo(add5(ids6.get(id)))}
 if(k==='scan')scanRank8(id);
 if(k==='report'){exitBoard8();showReport8('city',v)}
 if(k==='csv'){
  const data=v.entries.map(x=>[x.rank??'',x.city.id,name6(x.city),x.city.cc,v.r,v.t,v.min,v.sort,x.n,x.inside,x.outside,x.unknown,x.packaged,x.extra,x.rate?.toFixed(3),x.median?.toFixed(3),x.avg?.toFixed(3),'OpenStreetMap contributors ODbL / GeoNames CC BY']);
  csv8('qible-cities',[['rank','geonames_id','city','country','radius_m','tolerance_deg','minimum_n','sort','measured','inside','outside','unknown','bundled','additional','percent','median_deg','mean_deg','source'],...data])
 }
});
dlg.addEventListener('close',()=>{
 if(dlg.open)return;
 if(board8)exitBoard8();
 if(report8)exitReport8();
 if(/-(siralama|rapor)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-(siralama|rapor)$/,''))
})

;
/* report.js */
paths.save8='M12 3v12M7 10l5 5 5-5M4 16v4h16v-4';
paths.report8='M5 3h10l4 4v14H5ZM14 3v5h5M9 17v-4M12 17v-7M15 17v-2';
let report8=null;
function download8(name,content,type){
 const link=document.createElement('a');
 link.href=URL.createObjectURL(content instanceof Blob?content:new Blob([content],{type}));link.download=name;link.click();
 setTimeout(()=>URL.revokeObjectURL(link.href),3000)
}
const csvCell8=t=>'"'+(typeof t==='string'?t.replace(/^(?=\s*[=+\-@\t\r])/,"'"):String(t??'')).replaceAll('"','""')+'"';
const csv8=(name,rows)=>download8(name+'.csv','\ufeff'+rows.map(r=>r.map(csvCell8).join(',')).join('\r\n'),'text/csv;charset=utf-8');
function reportRow8(p,t){
 const deg=p.aux||!Number.isFinite(p.baseAxis)?null:Math.abs(Optics.ax(p.baseAxis-p.q));
 return {id:dbKey(p),dataset:bundled8.has(dbKey(p))?'atlas':'additional',name:p.n,location:loc5(p),latitude:p.lat,longitude:p.lng,qibla:p.q,axis:deg===null?null:Optics.wrap(baseBearing(p)),deg,within:deg===null?null:deg<=t,tolerance:t,source:Turkey20.provenance(p)}
}
function buildReport8(v){
 const p=selectedPlace(),city=v.center;
 let places8,title,subtitle;
 const one=v.scope==='one';
 if(one){places8=[p];title=p.n;subtitle=loc5(p)}
 else if(v.scope==='city'){
  places8=city?area6(city,v.r).map(x=>x.p):[];
  title=city?name6(city):T('Şehir','City');subtitle=(city?cityCountry8(city)+' · ':'')+v.r/1000+' km'
 }else{
  places8=(v.scope==='all'?places:inFrame()).filter(x=>!x.duplicate20&&!x.city&&x.tags?.['tower:type']!=='minaret');
  title=v.scope==='all'?T('Tüm atlas','Atlas'):T('Harita alanı','Map view');subtitle=T('Yüklü örnekler','Loaded samples')
 }
 const rows=places8.map(x=>reportRow8(x,v.t));
 const summary=summary8(rows,v.t);
 const data={title,subtitle,scope:v.scope,tolerance:v.t,...(v.scope==='city'&&city?{geonames:city.id,radius_m:v.r}:{}),generated:v.when,summary,rows,
 source:'© OpenStreetMap contributors · ODbL'+(places8.some(x=>Turkey20.number(x)!=null)?' · TR / Qible Atlas (see CSV)':'')+(v.scope==='city'?' · GeoNames CC BY 4.0':''),method:T('Gerçek kuzeyden kıbleye başlangıç açısı ve haritadaki dış eksenin en küçük açısal farkı. İç mekan ölçümleri dahil edilmedi.','Initial bearing to the Kaaba from true north and the smallest angular difference to the exterior axis. Indoor readings excluded.')};
 return data
}
function poster8(c,data){
 const {title,subtitle,rows,summary:s,tolerance:t,scope}=data,one=scope==='one',a=rows[0];
 c.width=1080;c.height=1080;const g=c.getContext('2d');
 const white='#fafafa',mist='#b4b8c1',coral='#ff6b58',green='#53dab1',blue='#64aaff',ink='#181a20';
 function line(x,y,X,Y,color,w=2){
  g.beginPath();g.moveTo(x,y);g.lineTo(X,Y);g.lineWidth=w;g.strokeStyle=color;g.stroke()
 }
 function dot(x,y,r,color){g.fillStyle=color;g.beginPath();g.arc(x,y,r,0,2*Math.PI);g.fill()}
 function textAt(s,x,y,size,color=white,weight=500,max=950,align='left'){
  g.textAlign=align;g.fillStyle=color;s=String(s);
  do{g.font=weight+' '+size+'px Inter,Arial,sans-serif';size--}while(g.measureText(s).width>max&&size>22);
  if(g.measureText(s).width>max){while(s&&g.measureText(s+'…').width>max)s=s.slice(0,-1);s+='…'}
  g.fillText(s,x,y)
 }
 g.fillStyle=ink;g.fillRect(0,0,1080,1080);
 g.save();g.translate(66,58);g.scale(1.47,1.47);dot(20,19,17.5,white);dot(20,19,12,ink);
 g.fillStyle=ink;g.fill(new Path2D('M12 12L33 18L40 40L18 31Z'));g.fillStyle=coral;g.fill(new Path2D('M13 12L31 20L37 38L21 30Z'));g.restore();
 textAt('Qible',136,105,50,white,650);
 textAt(new Date(data.generated).toLocaleDateString(T('tr-TR','en-GB'),{year:'numeric',month:'long',day:'numeric'}),1010,99,28,mist,440,500,'right');
 line(68,158,1012,158,'#373a42');textAt(title,66,255,70,white,600,940);
 textAt([subtitle,'±'+t+'° '+T('tolerans','tolerance')].filter(Boolean).join('   /   '),68,310,32,mist,430);
 const main=one?deg8(a?.deg):percent8(s.rate);
 textAt(one?T('Bina sapması','Exterior offset'):inTol(),68,486,35,mist);
 textAt(main,60,615,127,white,550,480);
 textAt(one?(a?.within==null?T('Eksen yok','No axis'):a.within?inTol():outTol()):s.inside+' / '+s.n+' '+T('ölçüm','measured'),70,679,34,one&&a?.within!=null?(a.within?green:coral):mist,530,445);
 g.save();g.translate(773,548);
 const pt=(angle,dist)=>[Math.sin(angle*rad)*dist,-Math.cos(angle*rad)*dist];
 function ring(r,color,w=2,start=0,end=360){if(end<=start)return;g.beginPath();g.arc(0,0,r,(start-90)*rad,(end-90)*rad);g.strokeStyle=color;g.lineWidth=w;g.stroke()}
 for(let i=0;i<120;i++)line(...pt(i*3,210),...pt(i*3,i%5?201:192),i%5?'#50535a':'#9ca0a8',i%5?2:3);
 if(one&&a){
  ring(167,'#41444b');ring(106,'#33353e');textAt(T('K','N'),0,-148,25,white,550,120,'center');
  if(a.axis!=null){
   const delta=Optics.diff(a.axis,a.qibla),color=a.within?green:coral;
   const start=Math.min(a.qibla,a.qibla+delta),end=Math.max(a.qibla,a.qibla+delta);
   g.beginPath();g.moveTo(0,0);g.arc(0,0,145,(start-90)*rad,(end-90)*rad);g.closePath();g.fillStyle=color+'4d';g.fill();
   g.setLineDash([11,7]);line(0,0,...pt(a.axis,147),color,6);g.setLineDash([]);dot(...pt(a.axis,147),9,color)
  }
  line(0,0,...pt(a.qibla,184),blue,6);dot(...pt(a.qibla,184),9,blue);dot(0,0,10,white)
 }else{
  ring(155,s.n?coral:'#474952',32);if(s.n)ring(155,green,32,0,360*s.inside/s.n);
  textAt(String(s.n),0,14,75,white,520,237,'center');textAt(T('ölçüm','measured'),0,62,27,mist,450,230,'center')
 }
 g.restore();
 line(68,790,1012,790,'#373a42');
 const values=one?[[T('Kıble','Qibla'),deg8(a?.qibla),blue],[T('Dış eksen','Exterior axis'),deg8(a?.axis),a?.within==null?mist:a.within?green:coral],[T('Tolerans','Tolerance'),'±'+t+'°',mist]]:[[T('Medyan sapma','Median'),deg8(s.median),mist],[outTol(),s.outside,coral],[T('Ekseni yok','No axis'),s.unknown,mist]];
 values.forEach(([label,value,color],i)=>{const x=70+326*i;dot(x+7,847,7,color);textAt(label,x+29,856,29,mist,450,277);textAt(value,x,924,51,white,550,299)});
 textAt(one?T('Dış eksen, içerideki saf yönünü doğrulamaz.','The exterior axis cannot verify indoor prayer direction.'):coverage8(s)+T(' · Eksensiz kayıtlar orana katılmaz.',' · Unknown axes excluded.'),68,997,25,mist,400);
 textAt(data.source,68,1037,23,mist,400)
}
function htmlReport8(d,poster){
 const s=d.summary;
 const headers=[T('Cami','Mosque'),T('Konum','Location'),T('Kıble','Qibla'),T('Dış eksen','Exterior'),T('Sapma','Offset'),T('Durum','Status')];
 const arr=[...d.rows].sort((a,b)=>(b.deg??-1)-(a.deg??-1));
 const table=arr.map(x=>`<tr>${[x.name,x.location,deg8(x.qibla),deg8(x.axis),deg8(x.deg),x.within===null?'—':x.within?inTol():outTol()].map((v,i)=>`<td ${i===5&&x.within!==null?'class="'+(x.within?'in':'out')+'"':''}>${esc(v)}</td>`).join('')}</tr>`).join('');
 return `<!doctype html><html lang="${T('tr','en')}"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; img-src data:"><title>Qible · ${esc(d.title)}</title>
 <style>*{box-sizing:border-box}body{margin:auto;max-width:1100px;padding:4%;font:15px/1.5 system-ui,sans-serif;color:#181a20}h1{font-size:clamp(28px,4vw,44px);line-height:1.12;letter-spacing:-.045em;margin:16px 0}b{font-weight:620}p{color:#555964}section{display:flex;align-items:center;gap:5%;margin:20px 0 32px}img{width:36%;border-radius:22px}div{overflow:auto}table{border-collapse:collapse;width:100%;text-align:left;font-size:14px}tr{break-inside:avoid}td,th{padding:10px 7px;border-bottom:1px solid #ddd}td:nth-child(n+3){white-space:nowrap}.in{color:#006d51}.out{color:#b22e20}footer{margin-top:26px;font-size:12px;color:#555}@media(max-width:680px){section{display:block}img{width:100%;max-width:350px}}@media print{body{padding:0}section{display:flex;break-inside:avoid}img{width:32%}div{overflow:visible}table{font-size:9pt}th,td{padding:5px}td:nth-child(n+3){white-space:normal}}</style>
 <body><section><img alt="Qible" src="${poster}"><article><b>Qible · ${T('Kıble raporu','Qibla report')}</b><h1>${esc(d.title)}</h1><p>${esc(d.subtitle)} · ${esc(new Date(d.generated).toLocaleString(T('tr','en-GB')))} · ±${d.tolerance}°</p>
 <b>${s.n} ${T('ölçüm','measured')} · ${s.unknown} ${T('eksensiz','unknown')} · ${percent8(s.rate)} ${inTol().toLowerCase()}</b><p>${coverage8(s)}</p>
 <p>${T('Ortalama sapma','Mean offset')} ${deg8(s.avg)} · ${T('Medyan','Median')} ${deg8(s.median)}</p>
 <p>${esc(d.method)} ${texts8()[2]}</p></article></section>
 <div><table><thead><tr>${headers.map(v=>`<th>${v}</th>`).join('')}</tr></thead><tbody>${table}</tbody></table></div>
 <footer>${esc(d.source)} · <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> · <a href="https://www.geonames.org/">GeoNames</a></footer></body></html>`
}
function showReport8(scope='one',back=null){
 Turkey20.start();
 hideMenus();modal='report';dlg.classList.remove('review');dlg.classList.add('report8');
 const p=selectedPlace(),center=back?ids6.get(back.chosen):p.type==='city'?p:null;
 if(scope==='one'&&(p.city||p.tags?.['tower:type']==='minaret'))scope=center?'city':'frame';
 report8={scope,back,center,t:back?.t??tol,r:back?.r??3000,when:new Date().toISOString()};
 if(!dlg.open)dlg.showModal();
 drawReport8();dlg.scrollTop=0
}
function exitReport8(){report8=null;dlg.classList.remove('report8')}
function drawReport8(){
 const v=report8,p=selectedPlace();if(!v)return;
 const d=v.data=buildReport8(v),s=d.summary;
 const choices=[...(p.tags?.['tower:type']!=='minaret'&&!p.city&&!v.back?[['one',T('Seçili cami','Mosque')]]:[]),...(v.center?[['city',name6(v.center)]]:[]),['frame',T('Harita alanı','Map view')],['all',T('Tüm atlas','Atlas')]];
 const single=d.scope==='one',city=d.scope==='city',focus=single?p:city?v.center:null;
 const canLink=focus&&focus.type!=='point';
 const link=canLink?location.origin+location.pathname+(city?hash5({...focus,foreign:true}).replace(/^(#geo\/[^/]+\/[^/]+\/[^/]+\/[^/]+\/)\d+\//,(_,prefix)=>prefix+v.t+'/'):hash5(p)+(orbitUI.interior?'-ic':orbitUI.active?'-3d':'')):'';
 const action=(key,i,label,cls='')=>el('report:'+key,ic(i,17)+label,cls);
 dlg.innerHTML=`<div class="shell6"><div class="heading6">${v.back?ib('report:back','back',T('Geri','Back')):''}<h2>${texts8()[1]}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <div class="scope8 switch6">${choices.map(([id,n])=>`<button data-a="report:scope:${id}" aria-pressed="${id===d.scope}">${esc(n)}</button>`).join('')}</div>
 <div class="spread8"><div class="preview8"><canvas role="img" aria-label="${esc(d.title)}"></canvas></div>
 <div class="actions8"><h3>${esc(d.title)}</h3><small>${esc(d.subtitle)} · ±${v.t}°</small>${single?'':'<small>'+coverage8(s)+'</small>'}
 <div class="numbers8">${single?line6(T('Kıble','Qibla'),deg8(p.q))+line6(T('Dış eksen','Exterior'),deg8(d.rows[0]?.axis))+line6(T('Bina sapması','Offset'),deg8(d.rows[0]?.deg)):
 line6(T('Ölçülen / Toplam','Measured / Total'),s.n+' / '+s.total)+line6(inTol(),percent8(s.rate))+line6(T('Medyan sapma','Median offset'),deg8(s.median))}</div>
 ${!single&&(!globalReady8||Turkey20.pending())?T('Veriler yükleniyor…','Loading data…'):d.rows.length?`<div class="exports8">${action('png','save8',T('Kartı indir','Save card'),'strong8')}${action('html','report8',T('Tam rapor','Full report'))}${action('csv','save8','CSV')}${action('json','save8','JSON')}</div>`:`<p>${T('Bu alanda kayıt yok. Tüm atlası deneyebilirsin.','No records here. Try the entire atlas.')}</p>`}
 ${canLink?`<div class="share8"><input readonly value="${esc(link)}" aria-label="${T('Harita bağlantısı','Map link')}">${ib('report:copy','copy',T('Bağlantıyı kopyala','Copy link'))}</div>`:''}
 ${typeof navigator.share==='function'&&d.rows.length&&(single||globalReady8&&!Turkey20.pending())?action('share','share',T('Kartı paylaş','Share card'),'strong8 system8'):''}
 <div role="status" class="feedback8"></div></div></div>
 <p class="fine8">${globalError8&&!single?T('Ek veriler alınamadı. ','Extra data unavailable. '):''}${single?T('Bina ekseni iç mekan yönünü doğrulamaz.','The exterior cannot verify indoor prayer direction.'):texts8()[2]} ${canLink?T('Bağlantı haritadaki noktayı açar.','The link opens the map location.'):''} ${T('Tam raporu çevrimdışı açıp PDF olarak yazdırabilirsin.','Open the full report offline and print it to PDF.')}</p></div>`;
 const c=$('.preview8 canvas');poster8(c,d);
 v.png=null;c.toBlob(b=>{if(v===report8&&d===v.data)v.png=b},'image/png')
}
document.addEventListener('click',async e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[],v=report8;if(a!=='report'||!v)return;
 const d=v.data,c=$('.preview8 canvas'),msg=$('.feedback8'),file='qible-'+v.scope+'-'+d.generated.slice(0,10);
 if(k==='scope'){v.scope=n;drawReport8();return}
 if(k==='back'){exitReport8();showBoard8(v.back);focus8(v.back.chosen);return}
 if(k==='copy'){
  const input=$('.share8 input');input.select();
  try{await navigator.clipboard.writeText(input.value);msg.textContent=T('Bağlantı kopyalandı.','Link copied.')}
  catch{msg.textContent=T('Seçili bağlantıyı kopyalayabilirsin.','Copy the selected link.')}return
 }
 try{
  if(k==='png'||k==='share'){
   const blob=v.png||await new Promise(resolve=>c.toBlob(resolve,'image/png'));if(!blob)throw Error();
   const item=new File([blob],file+'.png',{type:'image/png'});
   if(k==='share'&&navigator.canShare?.({files:[item]})){await navigator.share({files:[item],title:'Qible · '+d.title});return}
   download8(item.name,item)
  }
  if(k==='html')download8(file+'.html',htmlReport8(d,c.toDataURL('image/png')),'text/html;charset=utf-8');
  if(k==='json')download8(file+'.json',JSON.stringify(d,null,2),'application/json');
  if(k==='csv'){const fields=Object.keys(d.rows[0]);csv8(file,[fields,...d.rows.map(o=>fields.map(f=>o[f]))])}
  msg.textContent=T('Dosya hazır.','File ready.')
 }catch(error){if(error.name!=='AbortError')msg.textContent=T('Dosya oluşturulamadı.','File could not be created.')}
})

;
/* vector14.js */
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

;
/* map14.js */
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

;
/* map9.js */
const overlays9=(()=>{
 const pins=new Map(),names9=new Map(),icon=ic('mosque');
 let tick=0;
 function place(group,key,x,y,make){
  let n=group.get(key);
  if(!n){n=make();group.set(key,n);(group===pins?points:names).append(n)}
  n.tick9=tick;
  const pos=x.toFixed(2)+'px '+y.toFixed(2)+'px';
  if(n.pos9!==pos){n.style.translate=pos;n.pos9=pos}
  return n
 }
 function pin(i,p,x,y){
  const n=place(pins,i,x,y,()=>{
   const b=document.createElement('button');b.dataset.a='pick:'+i;b.innerHTML=icon;return b
  });
  const lang=typeof Locale52==='undefined'?'':Locale52.current;
  if(n.name9!==p.n||n.lang52!==lang){n.name9=p.n;n.lang52=lang;n.setAttribute('aria-label',lang?Locale52.label(p):p.n)}
  const cls=p.aux?'pin aux':valid(p)?'pin':'pin out';
  if(n.className!==cls)n.className=cls
 }
 function label(name,x,y,kind,angle){
  place(names9,name,x,y,()=>{
   const n=document.createElement('span');n.className='label '+kind;n.textContent=name;
   n.style.transform=`translate(-50%,-50%) rotate(${angle}deg)`;return n
  })
 }
 function sweep(){
  for(const pool of [pins,names9])for(const [id,n] of pool)if(n.tick9!==tick){n.remove();pool.delete(id)}
  tick++
 }
 return {pin,label,sweep}
})();
const memory9=new Map();
let bytes9=0,expire9,prior9=null,fade9,layer9='';
function trim9(){
 const limit=(small()?12:24)*1024**2;
 for(const [key,img] of memory9){
  if(bytes9<=limit&&Date.now()-img.used9<45000)break;
  bytes9-=img.size9;memory9.delete(key)
 }
}
function detach9(k,img){
 map14.detach(img);
 clearTimeout(img.wait5);clearTimeout(img.kick5);img.onload=img.onerror=null;img.remove();
 if(!img.complete||!img.naturalWidth||img.dataset.fail||memory9.has(k))return;
 img.used9=Date.now();img.size9=img.naturalWidth*img.naturalHeight*4;bytes9+=img.size9;
 memory9.set(k,img);trim9();clearTimeout(expire9);expire9=setTimeout(trim9,46000)
}
function oldLayer9(){
 clearTimeout(fade9);
 if(prior9)for(const [k,img] of prior9.tiles)detach9(k,img);
 prior9=null
}
function state9(){
 let failed=false,pending=false;
 for(const img of cache.values()){
  if(img.dataset.fail)failed=true;
  else if(img.style.opacity!=='1')pending=true
 }
 if(prior9&&!pending&&!failed){clearTimeout(fade9);fade9=setTimeout(oldLayer9,205)}
 if(retry5.hidden===failed)retry5.hidden=!failed;
 const txt=T('Kısmi harita · Yenile','Partial map · Retry');
 if(retry5.textContent!==txt)retry5.textContent=txt
}
function positionTile9(img){
 const [x,y,res]=img.geo9,w=S/res;
 const a=Math.round(screenX+(x-cx)*S),b=Math.round(screenY+(y-cy)*S);
 const width=Math.round(screenX+(x-cx)*S+w)-a,height=Math.round(screenY+(y-cy)*S+w)-b;
 if(img.a50!==a||img.b50!==b){
  img.style.transform=`translate3d(${a}px,${b}px,0)`;
  img.a50=a;img.b50=b
 }
 if(img.w9!==width){img.style.width=width+'px';img.w9=width}
 if(img.h9!==height){img.style.height=height+'px';img.h9=height}
}
// Use the parent grid at city scale on large viewports. Pick a stable level
// from screen geometry, independent of longitude and tile boundaries.
function level42(sat,scale,width,height){
 const z=Math.min(sat?18:14,Math.max(2,Math.round(14+Math.log2(scale/(sat?256:440)))));
 if(sat||z!==14||scale>=465)return z;
 const span=(Math.ceil(width/scale)+1)*(Math.ceil(height/scale)+1);
 return span>=12?13:z
}
let last50;
function releasePan65(){
 // Paint the final viewport first so that stale requests have already been removed.
 for(const img of [...cache.values()].filter(i=>i.dispatch65).sort((a,b)=>a.priority42-b.priority42)){
  clearTimeout(img.kick5);img.dispatch65()
 }
}
function tiles5(){
 if(!$('#esri5'))$('#attribution').insertAdjacentHTML('afterbegin','<span id="esri5">Esri World Imagery · </span>');
 const sat=featureState.satellite;
 if($('#esri5').hidden===sat)$('#esri5').hidden=!sat;
 const z=level42(sat,S,W,H);
 const local=!sat&&S>140&&cx-screenX/S>=0&&cx+screenX/S<=10&&cy-screenY/S>=-2&&cy+screenY/S<=8;
 const layer=local?(dark?'night':'atlas'):(sat?'sat':dark?'night-osm':'osm')+z;
 if(layer!==layer9){
  const loaded=new Map([...cache].filter(([,img])=>img.style.opacity==='1'));
  const keep=layer9.startsWith('sat')===sat&&(sat||layer9.startsWith('night')===dark);
  if(loaded.size||!keep){
   oldLayer9();
   if(keep&&loaded.size){
    prior9={tiles:loaded};
    fade9=setTimeout(oldLayer9,2200)
   }
  }
  for(const [k,img] of cache)if(!prior9?.tiles.has(k))detach9(k,img);
  cache.clear();layer9=layer
 }
 // A city jump must not leave a composited layer thousands of screens away.
 if(prior9){
  for(const [key,img] of prior9.tiles){
   const [x,y,n]=img.geo9;
   if(x>cx+screenX/S||x+1/n<cx-screenX/S||y>cy+screenY/S||y+1/n<cy-screenY/S){
    prior9.tiles.delete(key);detach9(key,img)
   }else positionTile9(img)
  }
  if(!prior9.tiles.size)oldLayer9()
 }
 const n=local?1:2**(z-14),w=S/n,ox=local?0:9506,oy=local?0:6138,startX=(cx+ox)*n,startY=(cy+oy)*n;
 // A marker or a decoded tile does not invalidate the fallback canvas.
 const view50=[cx,cy,S,W,H,screenX,screenY,layer,cache.size];
 if(cache.size&&last50&&view50.every((v,i)=>v===last50[i])){
  if(!local&&save5&&(background5.labels64!==layers.labels||background5.en64!==english||
    background5.land64!==land5.length||background5.cities64!==cities5.length))backup5();
  state9();return
 }
 clearTimeout(delay5);
 if(!local){
  if(!save5||background5.dark11!==dark||Math.abs(cx-background5.x9)*S>W/3||Math.abs(cy-background5.y9)*S>H/3||Math.abs(Math.log2(S/background5.s9))>.6)backup5();
  else{
   background5.style.transform=`translate(${(background5.x9-cx)*S}px,${(background5.y9-cy)*S}px) scale(${S/background5.s9})`;
   delay5=setTimeout(backup5,85)
  }
 }
 const live=new Set(),pending31=[];
 for(let x=Math.floor(startX-screenX/w);x<startX+screenX/w;x++)for(let y=Math.floor(startY-screenY/w);y<startY+screenY/w;y++){
  if(!local&&(y<0||y>=2**z||x<0||x>=2**z))continue;
  pending31.push([x,y,(x+.5-startX)**2+(y+.5-startY)**2])
 }
 // Dispatch the centre tile before the corners, including after rapid pans.
 pending31.sort((a,b)=>a[2]-b[2]);
 for(const [x,y] of pending31){
  const k=sat?'https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/'+z+'/'+y+'/'+x:local?layer+'/'+x+y+'.webp':`vector:${layer}/${x}/${y}`;
  live.add(k);let img=cache.get(k);
  if(!img){
   img=memory9.get(k)||prior9?.tiles.get(k);
   if(img){
    if(memory9.delete(k))bytes9-=img.size9;
    prior9?.tiles.delete(k)
   }else{
    img=new Image();img.alt='';img.decoding='async';img.draggable=false;img.className=sat?'osm5':'';img.style.opacity='0';
    img.fetchPriority=Math.abs(x+.5-startX)<1.25&&Math.abs(y+.5-startY)<1.25?'high':'auto';
    img.onload=()=>{map14.release(img);if(cache.get(k)!==img)return;img.style.opacity='1';delete img.dataset.fail;clearTimeout(img.wait5);state9();if(img.info14)queuePaint()};
    img.onerror=()=>{
     map14.release(img);if(cache.get(k)!==img)return;clearTimeout(img.wait5);
     if(!local&&!sat&&!img.retried31&&navigator.onLine!==false){
      img.retried31=true;
      img.kick5=setTimeout(()=>{if(cache.get(k)===img&&img.isConnected)map14.load(img,z,x,y)},350);
      return
     }
     img.dataset.fail='1';backup5();state9()
    };
    img.wait5=setTimeout(()=>{if(!img.job14&&img.style.opacity!=='1')img.onerror?.()},9000);
    if(local)img.src=k;
    else if(!sat&&map14.hot(z,x,y))map14.load(img,z,x,y);
    else{
     // On release, dispatch visible tiles without waiting for the drag debounce.
     const launch=()=>{
      img.dispatch65=null;
      if(cache.get(k)!==img||!img.isConnected)return;
      if(sat)img.src=k;else map14.load(img,z,x,y)
     };
     img.dispatch65=launch;
     img.kick5=setTimeout(launch,drag.size?img.fetchPriority==='high'?36:85:img.fetchPriority==='high'?0:20)
    }
   }
   img.geo9=[x/n-ox,y/n-oy,n];cache.set(k,img);grid.append(img)
  }
  img.priority42=(x+.5-startX)**2+(y+.5-startY)**2;
  positionTile9(img)
 }
 for(const [k,img] of cache)if(!live.has(k)){detach9(k,img);cache.delete(k)}
 view50[8]=cache.size;last50=view50;state9()
}
const cityGrid9=new Map();
function indexCities9(cities){
 cityGrid9.clear();
 cities.forEach((p,i)=>{
  const k=Math.floor(p.x/64)*1024+Math.floor(p.y/64);
  if(!cityGrid9.has(k))cityGrid9.set(k,[]);
  cityGrid9.get(k).push(i)
 })
}
function visibleCities9(x,y,w,h){
 if(!cityGrid9.size||w>870||h>870)return cities5;
 const rows=[];
 for(let i=Math.floor((x-w)/64);i<=Math.floor((x+w)/64);i++)for(let j=Math.floor((y-h)/64);j<=Math.floor((y+h)/64);j++){
  const bucket=cityGrid9.get(i*1024+j);if(bucket)rows.push(...bucket)
 }
 return rows.sort((a,b)=>a-b).map(i=>cities5[i])
}

;
/* feed9.js */
paths.sync9='M20 11a8 8 0 1 0-2 6M20 4v7h-7';
const feed9=(()=>{
 const endpoint='evidence9.json';
 let data=null,online=false,busy=false,stored=false;
 const rows=p=>data?.rows.get(dbKey(p))||[...radar12.rows(p),...inspection10.paris(p)];
 function merge(w){
  if(!w)return;
  for(const o of rows(w.p)){
   const old=w.photos.find(a=>a.url===o.url||a.hash&&a.hash===o.hash||a.title===o.title);
   if(!old)w.photos.push(o);
   else if(o.pixels!=null&&old.hash===o.hash&&old.pixels==null)w.photos[w.photos.indexOf(old)]={...old,pixels:o.pixels}
  }
 }
 function apply(j){
  if(j?.schema!=='qible-commons/9'||!Array.isArray(j.items)||j.items.length>96||!Array.isArray(j.status)||j.status.length!==8)return false;
  const stamp=Date.parse(j.updated);
  if(!Number.isFinite(stamp)||stamp>Date.now()+600000)return false;
  if(new Set(j.items.map(o=>o?.hash)).size!==j.items.length)return false;
  const rows=new Map(),stats=new Map();let count=0,missing=0;
  for(const m of Evidence9.sites){
   const key=m[1],s=j.status.find(x=>x.key===key);
   if(!s||!Array.isArray(s.failed)||s.failed.some(x=>!Evidence9.methods.includes(x)))return false;
   const values=Evidence9.select(m,j.items.filter(o=>o.key===key),{keep,dateOf});
   if(values.length!==s.count)return false;
   rows.set(key,values);count+=values.length;missing+=s.failed.length;
   stats.set(key,{missing:s.failed.length,count:values.length})
  }
  if(!count||count!==j.items.length)return false;
  if(!data||stamp>data.stamp)data={rows,stats,count,missing,stamp};
  return true
 }
 function summary(){
  if(!data)return busy?T('Tarama raporu yükleniyor…','Loading scan…'):T('Tarama raporu alınamadı','Scan unavailable');
  const date=new Date(data.stamp).toLocaleString(T('tr-TR','en-GB'),{month:'short',day:'numeric',hour:'2-digit',minute:'2-digit'});
  return date+' · '+(busy?T('Kontrol ediliyor','Checking'):online?T('Demo kopyası','Demo snapshot'):stored?T('Son kayıt','Last saved'):T('Paket kopyası','Bundled copy'))
 }
 function note(p){
  const s=data?.stats.get(dbKey(p));
  if(!s)return radar12.note(p);
  return `<div class="note9">${ic('scan',16)}<span>${T('Otomatik tarama','Automatic scan')} · ${s.count} ${T('aday','candidates')}${s.missing?T(' · Kısmi',' · Partial'):''}<small>${summary()}</small></span></div>`
 }
 function refresh(){
  if(info7?.mode==='proof'&&$('.batch7')){batchUI7();list7()}
  if(work&&labNode.open){
   merge(work);
   if(work.mode===3&&$('#candidates')){
    $('#candidates').innerHTML=cards4();
    $('#feednote9').innerHTML=note(work.p)
   }else if(work.mode===0&&$('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 async function readFeed(url){
  const r=await fetch(url,{cache:'no-cache',credentials:'same-origin',redirect:'error',referrerPolicy:'no-referrer',signal:AbortSignal.timeout(10500)});
  if(!r.ok||Number(r.headers.get('content-length'))>300000)return false;
  const raw=await r.text();if(raw.length>300000)return false;
  const j=JSON.parse(raw);
  if(!apply(j)||Date.parse(j.updated)!==data.stamp)return false;
  if(url===endpoint)write('evidence9',j);else stored=false;
  return true
 }
 let checked=0;
 async function start(force=false){
  if(busy||!force&&Date.now()-checked<3600000)return;
  checked=Date.now();busy=true;refresh();
  if(!data){
   try{stored=apply(read('evidence9',null))}catch{}
   refresh()
  }
  try{online=await readFeed(endpoint)}catch{online=false}
  finally{busy=false;refresh()}
 }
 return {merge,rows,start,note,summary,get data(){return data},get busy(){return busy},apply}
})();
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&feed9.data)feed9.start()});

;
/* probe15.js */
// DINOv2-S/14. Keep the class token out of the spatial map.
const Probe15=(()=>{
 function locate(features,head){
  if(features.length!==577*384||head.w.length!==384)throw Error('DINO shape');
  const map=new Float64Array(576),response=new Float64Array(576);
  for(let i=0;i<576;i++){
   let dot=0,length=0;
   for(let d=0;d<384;d++){
    const v=features[(i+1)*384+d];dot+=v*head.w[d];length+=v*v
   }
   map[i]=dot/Math.sqrt(length)+head.b;
   if(!Number.isFinite(map[i]))throw Error('invalid token')
  }
  let peak=0;
  for(let i=0;i<576;i++){
   response[i]=.5*map[i]+.25*map[i<24?i:i-24]+.25*map[i>=552?i:i+24];
   if(response[i]>response[peak])peak=i
  }
  let sum=0,x=0;
  for(let i=0;i<576;i++){
   const gap=response[peak]-response[i];
   if(gap>3||Math.abs(i%24-peak%24)>7)continue;
   const w=Math.exp(-.55*gap);sum+=w;x+=w*(i%24+.5)/24
  }
  const score=+response[peak].toFixed(5);
  return [score>=head.threshold?+(x/sum).toFixed(5):null,+((Math.floor(peak/24)+.5)/24).toFixed(5),score]
 }
 function apply(r,[x,peakY,score]){
  return {...r,x14:r.x,x,peakY,score15:score,features11:r.features11.filter(f=>f.type!=='m')}
 }
 return {locate,apply}
})();
if(typeof module==='object')module.exports=Probe15;

;
/* probe16.js */
const Probe16=(()=>{
 const clamp=i=>Math.min(23,Math.max(0,i));
 function measure(features,model,peak,rows){
  if(features.length!==577*384||model.context.w.length!==1536||model.carpet.w.length!==384)throw Error('bad token shape');
  const z=new Float32Array(576*384),floor=new Float64Array(576);
  for(let i=0;i<576;i++){
   const j=i*384;
   let length=0,dot=0;
   for(let k=0;k<384;k++)length+=features[j+384+k]**2;
   if(!Number.isFinite(length)||!length)throw Error('invalid token');
   length=Math.sqrt(length);
   for(let k=0;k<384;k++){
    z[j+k]=features[j+384+k]/length;
    dot+=z[j+k]*model.carpet.w[k]
   }
   floor[i]=dot+model.carpet.b
  }
  function pool(x,y,r,channel){
   let sum=0,n=0;
   for(let v=clamp(y-r);v<=clamp(y+r);v++)for(let u=clamp(x-r);u<=clamp(x+r);u++){
    const start=(v*24+u)*384;
    for(let d=0;d<384;d++)sum+=z[start+d]*model.context.w[channel*384+d];
    n++
   }
   return sum/n
  }
  const x=clamp(Math.floor(24*peak[0])),y=clamp(Math.floor(24*peak[1]));
  const context=model.context.b+pool(x,y,1,0)+pool(x,y,4,1)+pool(x,clamp(y-4),2,2)+pool(x,clamp(y+4),2,3);
  // Each segment must have local carpet support. Sample on both sides of the line.
  const support=rows.map(([a,b,c,d])=>{
   const votes=[];
   for(let k=0;k<24;k++){
    const t=(k+.5)/24,u=clamp(Math.floor(24*(a+t*(c-a)))),v=clamp(Math.floor(24*(b+t*(d-b))));
    votes.push(Math.max(floor[24*v+u],floor[24*clamp(v+1)+u],floor[24*clamp(v-1)+u]))
   }
   votes.sort((a,b)=>a-b);
   return +votes[14].toFixed(4)
  });
  return {context:+context.toFixed(4),support}
 }
 function decide([x,y,score],{context,support},x14){
  const agrees=x14!=null&&Math.abs(x14-x)<=.12;
  const accepted=score>=2&&context>=(agrees?1.5:2.25);
  const keep=support.map(s=>s>=.5);
  return {x:accepted?x:null,reviewX:!accepted&&score>=2?x:null,peakY:y,score15:score,context16:context,keep}
 }
 function apply(r,result){
  const {keep,...meta}=result;
  return {...r,...meta,x14:r.x,angle:null,rows:result.lines||r.rows.filter((_,i)=>keep[i]),features11:r.features11.filter(f=>f.type!=='m')}
 }
 return {measure,decide,apply}
})();
if(typeof module==='object')module.exports=Probe16;

;
/* inspection10.js */
const inspection10=(()=>{
 const trial=()=>page==='v27'?report27:page==='miss27'?compare27:page==="new"?report26:report25;
 let report27,compare27,report26,report25,report24,history17,roofs23,siteKey='',filter11='',oldReport,baseline13,manifest,results,pending,worker,page='ist',serial=0,deepTask=null;
 const featured=city=>city==='ist'?'17':'p7';
 const list=city=>(manifest||[]).filter(o=>o.city===city);
 const label=()=>T('Görüntü analizi','Image analysis');
 const title=city=>city==='ist'?T('İstanbul','Istanbul'):'Paris';
 const btn=(a,s,c='')=>el('v10:'+a,s,c);
 function read(){
  if(!pending)pending=Promise.all(['samples10','results23','results15','results11','results17','roof23'].map(n=>fetch(n+'.json').then(r=>r.json())).concat(Review25.load27().catch(()=>null),Review25.load26().catch(()=>null),Review25.load().catch(()=>null),Review24.load().catch(()=>null),fetch('tr21/evidence.json').then(r=>r.json()).catch(()=>null))).then(([samples,report,old,previous,v17,roofs,now,next,latest,update,extra])=>{
   report24=update;
   if(update){
    for(const [key,q] of Object.entries(report.catalogue))report.catalogue[key]=Review24.apply(update,key,q);
    report.items=report.items.map(q=>Review24.apply(update,q.hash,q));
    for(const k of ['ist','par'])report[k][1]=update.scores[k][1];
    if(extra){
     Review24.amend(update,extra.sites);
     for(const site of extra.sites)for(const o of site.rows)if(o.detector===24)report.catalogue[o.hash]=o.probe16
    }
   }
   report25=latest;
   if(latest){
    for(const o of latest.incoming)report.catalogue[o.hash]=o.probe16;
    for(const [hash,q] of Object.entries(report.catalogue))Object.assign(q,latest.items[hash]||{});
    for(const q of report.items)Object.assign(q,latest.items[q.hash]);
    for(const k of ['ist','par']){const a=latest.scores[k][1];report[k][1]={...a,match:a.hit,proposed:a.hit+a.alarm+a.wrong,falseOnEmpty:a.alarm}}
   }
   report26=next;
   if(next){
    for(const o of next.incoming)if(!o.quarantine)report.catalogue[o.hash]=o.probe16;
    for(const [hash,patch] of Object.entries(next.items))if(report.catalogue[hash])report.catalogue[hash]={...report.catalogue[hash],...patch}
   }
   report27=now;compare27=Review25.compare(next,now);
   if(now){
    for(const o of now.incoming)if(!o.quarantine)report.catalogue[o.hash]=o.probe16;
    for(const [hash,patch] of Object.entries(now.items))if(report.catalogue[hash])report.catalogue[hash]={...report.catalogue[hash],...patch}
   }
   history17=v17;roofs23=roofs;
   oldReport=old;baseline13=previous;
   manifest=samples.map(o=>({...o,img:o.id===featured(o.city)?'photos/v10-'+o.id+'.jpg':o.img,review:'candidate'}));results=report;
  }).catch(e=>{pending=null;throw e});
  return pending
 }
 function paris(p){return p&&dbKey(p)==='way:437812893'?list('par'):[]}
 function photoData(o){
  if(!o||!results)return null;
  const hit=manifest.find(a=>a.hash===o.hash||!o.hash&&a.url===o.url&&a.img===o.img);
  return hit?results.items.find(a=>a.hash===hit.hash):null
 }
function name11(k){
  return ({m:T('Mihrap','Mihrab'),b:T('Minber','Pulpit'),c:T('Sütun','Column'),w:T('Pencere','Window'),d:T('Kapı','Door')})[k]
 }
 function regions(r,w,h){
  const s=Math.max(w,h)/480;
  return (r.features25||r.features11||[]).map(({type,box:[x,t,width,b]})=>{
   const l=Math.max(0,x-width/2)*w,right=Math.min(1,x+width/2)*w;
   const c=type==='m'?'#ccb0ff':'#81deff';
   return `<g><title>${name11(type)}</title><rect x="${l}" y="${h*t}" width="${right-l}" height="${h*(b-t)}" fill="${c}" fill-opacity=".08" stroke="${c}" stroke-width="${1.5*s}" rx="${4*s}" stroke-dasharray="${4*s} ${2*s}"/></g>`
  }).join('')
 }
 function context11(r,p){
  const captions=[...new Set((r.features25||r.features11||[]).map(a=>name11(a.type)))];
  const pool=list(r.id?.startsWith('p')?'par':'ist').filter(o=>o.key===dbKey(p));
  const candidates=pool.filter(o=>{const a=photoData(o);return a.x!=null&&a.rows.length});
  const set=Optics.groups(candidates).map(g=>g.find(o=>o.id!==r.id)||g[0]).filter(o=>o.id!==r.id).slice(0,3);
  return `${captions.length?`<div class="objects11"><span>${T('Mimari adaylar','Structure candidates')}</span> ${captions.map(t=>`<b>${t}</b>`).join('')}</div>`:''}
   ${pool.length?`<details class="more11"><summary>${T('Aynı camide','Same mosque')} · ${pool.length} ${T('fotoğraf','photos')}</summary>
   <p>${candidates.length} ${T('karede hem halı hem mihrap adayı var. Yön için her kareyi ayrı ölç.','views with both rows and niche candidates. Measure each view separately.')}</p>
   <div class="act10">${set.map(o=>btn('other:'+o.id,'#'+o.id+' · '+(o.date||'—'))).join('')}${lb('mode:2',T('Kanıt puanı','Evidence score'))}</div></details>`:''}`
 }
function compareRows13(current){
  const previous=oldReport[page][0];
  const row=(label,k)=>`<span>${label}</span><b>${k(previous)}</b><b>${k(current)}</b>`;
  const example=(id)=>{const r=results.items.find(a=>a.id===id);return btn('photo:'+id,'#'+id+' · '+(r.angle==null?T('Kaçırdı','Missed'):signed(r.angle)))};
  return `<details class="more11 compare13" ${page==='par'?'open':''}><summary>${T('Saf çizgileri','Prayer rows')} · V15 → V23</summary>
   <div class="compare11"><span>${T('Fotoğraf','Frames')}</span><b>V15</b><b>V23</b>
   ${row(T('Doğru eşleşme','Matched'),r=>r.match+' / '+r.visible)}
   ${row(T('Hatalı öneri','Incorrect proposals'),r=>r.proposed-r.match)}
   ${row(T('Çizgisiz karede öneri','False positives on negatives'),r=>r.falseOnEmpty)}</div>
   ${page==='par'?`<p>${T('V12, dar halı şeridini duvar dokusuyla birlikte eledi. Bu üç karede alt şeridi ayrıca taradık. Açı, fotoğraftaki çizginin eğimidir.','V12 rejected a narrow carpet strip with the textured wall. We checked the strip separately in these three frames. Angles show image slope.')}</p>
    <div class="act10">${['p5','p17','p20'].map(example).join('')}</div>
    <p>${T('Sütunlarla kesilen eğik saflar için yeterli çizgi desteği bulunamadı.','The angled rows interrupted by columns lacked consistent support.')}</p><div class="act10">${example('p18')}</div>`:''}
   <p>${T('Bu fotoğrafları V13 geliştirmesinde kullandık. Sonuçlar aynı arşivdeki sürümleri karşılaştırır.','V13 was refined using these photos. Results compare versions on the same archive.')}</p></details>`
 }
 function comparison11(a,b){
  const prev=oldReport[page][1];
  return `<details class="more11"><summary>${T('Mihrap merkezi · V15 → V24','Niche centre · V15 → V24')}</summary>
   <div class="compare11"><span>${T('Mihrap','Mihrab')}</span><b>V15</b><b>V24</b>
   <span>${T('Eşleşti','Matched')}</span><b>${prev.match}</b><b>${b.match}</b>
   <span>${T('Hatalı öneri','Mismatches')}</span><b>${prev.proposed-prev.match}</b><b>${b.proposed-b.match}</b>
   <span>${T('Görünen hedef','Visible targets')}</span><b>${prev.visible}</b><b>${b.visible}</b></div>
   <p>${T('DINOv2 her fotoğrafı 576 bölgeye ayırır. İstanbul ve Paris geliştirme kümesidir. Eşik bu iki şehirde seçildi.','DINOv2 analyses 576 patches. Both cities were used for threshold selection.')}</p></details>`
 }
 function filtered(){
  return list(page).filter(o=>{
   const r=photoData(o);
   return (!siteKey||siteKey===o.key)&&(!filter11||(
    filter11==='check'?r.reviewX!=null:
    filter11==='gain'?r.row&&!baseline13.items.find(a=>a.hash===o.hash)?.row:
    filter11==='both'?r.rows.length&&r.x!=null:
    filter11==='errors'?r.rows.length&&!r.row||r.x!=null&&!r.front:
    r.hasRow&&!r.rows.length||r.hasFront&&r.x==null))
  })
 }
 function controls11(){
  const sites=[...new Set(list(page).map(o=>o.key))];
  const select=(id,items,sel)=>`<select aria-label="${items[0][1]}" id="${id}">${items.map(([key,name])=>`<option value="${key}" ${key===sel?'selected':''}>${esc(name)}</option>`).join('')}</select>`;
  return `<div class="controls11">${select('site11',[['',T('Tüm camiler','All mosques')],...sites.map(key=>[key,places[idx5.get(key)]?.n||title(page)])],siteKey)}
   ${select('filter11',[['',T('Tüm fotoğraflar','All photos')],['check',T('Mihrap · ikinci inceleme','Niche · second review')],['gain',T('V13’te yakalanan saflar','Rows recovered in V13')],['both',T('Halı ve mihrap','Rows and niche')],['errors',T('Hatalı öneriler','Mismatches')],['miss',T('Kaçırılanlar','Missed')]],filter11)}</div>`
 }
 document.addEventListener('change',e=>{
  if(['place25','status25'].includes(e.target.id)&&dlg.contains(e.target)){document.getElementById('list25').innerHTML=Review25.table(trial());Review25.setup(trial());return}
  if(!['site11','filter11'].includes(e.target.id)||!dlg.contains(e.target))return;
  if(e.target.id==='site11')siteKey=e.target.value;else filter11=e.target.value;
  const top=dlg.scrollTop,id=e.target.id;draw();dlg.scrollTop=top;$('#'+id).focus({preventScroll:true})
 });
 function overlay(r,w,h){
  if(!r)return '';
  const u=Math.max(w,h)/480;
  const x=(r.x??r.x13)*w;
  const path=(d,c,t,dash='')=>`<path d="${d}" fill="none" stroke="#100a1a88" stroke-width="${u*(t+2)}" ${dash}/><path d="${d}" fill="none" stroke="${c}" stroke-width="${u*t}" ${dash}/>`;
  const extra23=r.show23?(r.suggestions23||[]).map(([a,b,c,d])=>path(`M${a*w} ${b*h}L${c*w} ${d*h}`,'#ffd66b',2,`stroke-dasharray="${3*u} ${4*u}"`)).join(''):'';
  const row=r.rows.map(([a,b,c,d],i)=>path(`M${a*w} ${b*h}L${c*w} ${d*h}`,'#ffcf55',i?1.8:3,i?`stroke-dasharray="${5*u} ${3*u}"`:'')).join('');
  return `<g pointer-events="none">${regions(r,w,h)}${row}${extra23}${r.hint41&&r.show41?`<rect x="${(r.hint41.x-.105)*w}" y="${(r.hint41.y-.155)*h}" width="${.21*w}" height="${.31*h}" rx="${7*u}" fill="#a78bfa20" stroke="#ad86ff" stroke-width="${2.5*u}" stroke-dasharray="${6*u} ${3*u}"/>`:""}${r.reviewing&&r.reviewX!=null?path(`M${w*r.reviewX} ${h*.3}V${h*.94}`,'#ff9660',2,`stroke-dasharray="${3*u} ${4*u}"`):''}${r.x==null&&(r.score15!=null||r.x13==null)?'':path(`M${x} ${h*.32}V${h*.87}`,'#c2a2ff',2,`stroke-dasharray="${5*u} ${3*u}"`)+path(`M${x-7*u} ${h*.63}l${7*u} ${-7*u}l${7*u} ${7*u}l${-7*u} ${7*u}Z`,'#e4d6ff',2.5)}</g>`
 }
 function marks(){return work?.show10?overlay(work.pred10,work.w,work.h):''}
 function cancel(){worker?.terminate();worker=null;deepTask?.terminate();deepTask=null}
 async function deep(){
  const w=work,r=w?.pred10,img=$('#sourcephoto');
  if(!r||deepTask||!img)return;
  let task;try{task=deepTask=new Worker('worker15.js?v=41')}catch{toast(T('Model başlatılamadı.','Could not start model.'));return}
  const current=()=>work===w&&w.pred10===r&&img.isConnected&&deepTask===task;
  const end=(result)=>{
   clearTimeout(deadline);task.terminate();if(deepTask!==task)return;
   deepTask=null;
   if(work!==w||w.pred10!==r||!img.isConnected)return;
   if(result){w.pred10=Probe16.apply(r,result);w.show10=true}
   else toast(T('V41 açılamadı. Hızlı analiz korundu.','V41 unavailable. Quick results retained.'));
   render();drawMarks()
  };
  const deadline=setTimeout(()=>end(null),95000);render();task.onerror=()=>end(null);
  task.onmessage=async({data})=>{
   if(!current()){task.terminate();if(deepTask===task)deepTask=null;return}
   if(!data.ready)return end(data.result);
   try{
    let photo=img;
    if(/^https?:/.test(w.photos[w.index].img)){
     photo=new Image();photo.crossOrigin='anonymous';photo.referrerPolicy='no-referrer';photo.src=img.currentSrc||img.src;await photo.decode()
    }
    if(!current())return;
    const c=document.createElement('canvas');c.width=c.height=336;
    const g=c.getContext('2d');g.imageSmoothingQuality='high';g.drawImage(photo,0,0,336,336);
    const pixels=g.getImageData(0,0,336,336).data;let original;
    try{
     const ratio=Math.min(1,2048/Math.max(photo.naturalWidth,photo.naturalHeight));
     original=await createImageBitmap(photo,{resizeWidth:Math.max(1,Math.round(photo.naturalWidth*ratio)),resizeHeight:Math.max(1,Math.round(photo.naturalHeight*ratio)),resizeQuality:'high'})
    }catch{}
    if(!current()){original?.close();return}
    task.postMessage({original,pixels,rows:r.rows,x14:r.x,x13:r.x13},original?[pixels.buffer,original]:[pixels.buffer])
   }catch{end(null)}
  }
 }
 async function start(photo){
  cancel();const w=work,o=w.photos[w.index],node=$('#vision10');
  if(!node)return;
  const current=()=>work===w&&photo.isConnected&&node.isConnected;
  if(w.pred10){render();return}
  node.textContent=T('Çizgiler aranıyor…','Detecting lines…');
  try{
   await read().catch(()=>{});
   if(!current())return;
   let pred=photoData(o);
   if(!pred){
    let input=photo;
    if(/^https?:/.test(o.img)){
     if(!Evidence9.photo(o.img.split('?')[0]))throw Error('source');
     input=new Image();input.crossOrigin='anonymous';input.referrerPolicy='no-referrer';input.src=photo.currentSrc||o.img;await input.decode()
    }
    if(!current())return;
    const scale=Math.min(1,480/Math.max(w.w,w.h)),c=document.createElement('canvas');
    const width=c.width=Math.round(w.w*scale),height=c.height=Math.round(w.h*scale);
    const ctx=c.getContext('2d');ctx.drawImage(input,0,0,width,height);
    const pixels=ctx.getImageData(0,0,width,height).data;
    const task=worker=new Worker('worker14.js?v=76');
    try{
     pred=await new Promise((resolve,reject)=>{
      task.onmessage=e=>resolve(e.data);task.onerror=reject;task.postMessage({width,height,pixels},[pixels.buffer])
     })
    }finally{task.terminate();if(task===worker)worker=null}
   }
   if(!current())return;
   if(pred?.id!=null)pred={...pred};
   const saved=results?.catalogue?.[o.hash]||results?.catalogue?.[o.img];
   if(o.model67&&o.probe16)pred={...pred,angle:null,rows:o.probe16.lines,x:o.probe16.x};
   else if(pred.id==null&&(saved?.keep||[16,17,23,24,25,26,27].includes(o.detector)&&o.probe16))pred=Probe16.apply(pred,saved?.keep?saved:o.probe16);
   else if(pred.id==null&&Array.isArray(saved))pred=Probe15.apply(pred,saved);
   else if(pred.id==null&&o.detector===15&&(o.niche15===null||Number.isFinite(o.niche15)))pred=Probe15.apply(pred,[o.niche15,null,'feed']);
   w.pred10=typeof Live67==='undefined'?pred:Live67.screen(o,pred);w.show10=!w.lines.length;render();drawMarks()
  }catch{
   if(current())node.textContent=T('Otomatik analiz açılamadı. Görseli cihazından seçebilir veya çizgileri elle ekleyebilirsin.','Automatic analysis unavailable. Open a local copy or mark lines manually.')
  }
 }
 const tag=(s,c)=>`<span class="tag10 ${c}">${s}</span>`;
 const legend=()=>tag(T('Halı','Carpet'),'gold')+tag(T('Mihrap','Mihrab'),'violet');
 const verdict=(ok,visible,guess)=>ok?T('Eşleşti','Match'):guess?T('Hatalı','Mismatch'):visible?T('Kaçırdı','Miss'):'—';
 function yaw(w,r){
  if(r.x==null||!w.w||w.f<12||w.f>250||w.side||w.tmp)return '';
  const lines=w.lines.length>=3?w.lines.slice(0,3):r.refs.map(l=>l.map((x,i)=>x*(i%2?w.h:w.w)));
  if(lines.length!==3)return '';
  try{
   // Repeating the wall as row here only isolates wall yaw for sensitivity
   // testing. No synthetic row is ever saved or used in the Qibla solver.
   const fit=Optics.solve({...w,lines:[...lines,lines[2]]});
   if(fit.fail||fit.yawWorst>20)return '<small>'+T('Duvar yönü belirsiz.','Wall direction unstable.')+'</small>';
   return '<div>'+T('Olası mihrap ekseni · kameraya göre ','Candidate wall normal · relative to camera ')+signed(fit.wallYaw)+' ±'+format(fit.yawWorst)+'</div>'
  }catch{return ''}
 }
 function render(){
  const w=work,r=w?.pred10,node=$('#vision10');if(!node||!r)return;
  const yes=r.x!=null,n=r.rows.length,angle=r.angle??(n?Math.atan2((r.rows[0][3]-r.rows[0][1])*w.h,(r.rows[0][2]-r.rows[0][0])*w.w)*180/Math.PI:null);
  const offset=yes&&w.f>=12&&w.f<=250?Math.atan((r.x-.5)*w.w*Math.hypot(36,24)/(w.f*Math.hypot(w.w,w.h)))*180/Math.PI:null;
  const test=r.id!=null,city=r.id?.startsWith('p')?'par':'ist';
  const result=(ok,visible,guess)=>test?' · '+verdict(ok,visible,guess):'';
  const missing=T('Aday yok','No candidate');
  node.innerHTML=`<div class="top10"><strong>${label()} <small>${r.action40?'V41 · DINOv2':r.action39?'V39 · DINOv2':r.action38?'V38 · DINOv2':r.action27?'V27 · DINOv2':r.action26?'V26 · DINOv2':r.action25?'V25 · DINOv2':r.action24?'V24 · DINOv2':r.action23?'V23 · DINOv2':r.views17?'V17 · DINOv2':r.context16!=null?'V16 · DINOv2':r.score15!=null?'V15 · DINOv2':'V14'}</small></strong>${yes||r.score15==null&&r.x13!=null||n||(r.features25||r.features11)?.length?btn('toggle',w.show10?T('Gizle','Hide'):T('Göster','Show')):''}</div>
   <div>${tag(T('Halı','Carpet'),'gold')} ${n?`${n} ${T('çizgi','lines')} · ${signed(angle)}`:missing}${result(r.row,r.hasRow,n)}</div>
   <div>${tag(T('Mihrap','Mihrab'),'violet')} ${yes?`${T('Soldan %','From left · ')}${Math.round(100*r.x)}${T('','%')}${offset==null?'':' · '+signed(offset)}`:missing}${result(r.front,r.hasFront,yes)}</div>
   ${r.hint41?`<aside class="review16">${T('Olası mihrap bölgesi · ölçüme eklenmedi','Possible niche area · excluded from measurements')} ${btn('crop41',r.show41&&w.show10?T('Gizle','Hide'):T('İncele','Inspect'))}</aside>`:''}
   ${r.action40?.check?'<aside class="review16">'+(r.action40.state==='motif'?T('Tekrarlayan desen bulundu. Saf çizgilerini elle kontrol et.','Repeating pattern found. Check the rows manually.'):T('Saf izi zayıf. Ölçümden önce çizgileri kontrol et.','Weak row cue. Review the lines before measuring.'))+'</aside>':''}
   ${(r.rows24??r.rows23)?`<aside class="review16">${T('İki olası saf çizgisi · ölçüme eklenmedi','Two possible bands · excluded from readings')} ${btn('weak',r.show23&&w.show10?T('Gizle','Hide'):T('İncele','Inspect'))}</aside>`:''}
   ${Review25.reason(r)?'<small>'+Review25.reason(r)+'</small>':r.action25==='door'?'<small>'+T('Kapı olasılığı nedeniyle incelemeye ayrıldı','Held for a possible doorway')+'</small>':['aligned','arch','flanked'].includes(r.action25)?'<small>'+T('Mimari çevreyle desteklenen aday','Candidate supported by surrounding architecture')+'</small>':['detail','spatial'].includes(r.action24)?'<small>'+T('İki yakın planda aynı mihrap adayı','Consistent niche across two close-ups')+'</small>':r.action23==='recover'?'<small>'+T('Ek modelin desteklediği mihrap adayı','Niche candidate supported by the extra model')+'</small>':r.method17&&r.x!=null?`<small>${explain17(r.method17)}</small>`:''}
   ${r.reviewX!=null?`<aside class="review16">${r.action23==='hold'?T('Modeller uyuşmadı','Models disagree'):r.method17?explain17(r.method17):T('İkinci inceleme · çevre kontrolü zayıf','Second review · weak context')} ${btn('review',r.reviewing&&w.show10?T('Adayı gizle','Hide candidate'):T('Adayı göster','Show candidate'))}</aside>`:''}
   ${r.score15!=null?'<small>'+T('Görsel aday. Yön için saha referansı gerekli.','Visual cue. A field reference is required for bearings.')+'</small>':deepTask?'<small>'+T('DINOv2 cihazda hazırlanıyor…','Preparing DINOv2 locally…')+'</small>':btn('deep',T('V41 ile incele · ilk yükleme 36 MB','Run V41 · 36 MB first download'),'use10')}
   ${r.score15!=null?'':r.cue14==='abstain'?'<small>'+T('İncele · V13 adayı mor çizgiyle gösteriliyor. V14 bu konumu desteklemiyor.','Review · V13 candidate in purple. V14 abstained.')+'</small>':r.cue14==='symmetry'?'<small>'+T('İncele · Merkez tahmini saf ve simetriye dayanıyor. Nişi fotoğrafta kontrol et.','Review · Centre inferred from rows and symmetry. Check the niche visually.')+'</small>':''}
   ${r.method13==='strip'?'<small>'+T('Dar zemin şeridi algılandı. Duvar ve halı sınırını kontrol et.','Narrow floor strip. Check the wall and carpet boundary.')+'</small>':''}
   ${Review25.strip(r.rows)}${context11(r,w.p)}${yaw(w,r)}<small>${T('Açılar fotoğraftaki çizgi eğimini ve varsa kamera merkezinden mihraba yatay bakışı gösterir. Mihrap ekseni, ön duvar varsayımına dayanır. ± değeri çizgi ve odak duyarlılığıdır. Coğrafi yön için referansları doğrula.','Angles show image slope and, with lens data, horizontal sight offset to the niche. Axis assumes the front wall. ± shows sensitivity to line and lens errors. Verify references for a compass bearing.')}</small>
   ${w.autoWall10&&w.autoWall10===w.lines[2]?'<b>'+T('Mavi çizgi tahminidir. Duvarı seçip iki noktayı yeniden işaretle.','The blue line is provisional. Select Wall and mark both endpoints.')+'</b>':''}
   <div class="act10">${(n&&(r.refs.length===3||w.lines.length>=3)||!n&&r.refs.length===3&&!w.lines.length)?btn('apply',w.lines.length>=3?T('Safları değiştir','Replace rows'):T('Çizgileri dene','Try lines'),'use10'):''}${btn('bench:'+city,T('Test sonuçları','Test results'))}</div>`;
  Review25.connect(node,$('#sourcephoto'),r.rows)
 }
 function apply(){
  const w=work,r=w.pred10;
  if(!r||!w.w||w.tmp||w.lines.length>0&&w.lines.length<3){toast(T('Önce eksik referansları tamamla.','Complete reference lines first.'));return}
  const px=l=>l.map((v,i)=>v*(i%2?w.h:w.w));
  const refs=w.lines.length>=3?w.lines.slice(0,3):r.refs.map(px);
  if(refs.length!==3)return;
  w.undo={lines:w.lines.slice(),which:w.which,assisted11:w.assisted11,autoWall10:w.autoWall10,show10:w.show10};
  if(!w.lines.length)w.autoWall10=refs[2];
  wChange();w.assisted11=true;w.lines=[...refs,...r.rows.map(px)];w.which=refs[2]===w.autoWall10?2:3;w.show10=false;
  updateMarks();render();
  $('#drawing').scrollIntoView({block:'nearest'});
  $('#snapMsg').textContent=T('İki düşeyi, mavi duvarı ve her safı kontrol et. Hatalı çizgiyi seçip iki ucunu yeniden işaretle.','Check verticals, blue wall and each row. Select a line and mark both endpoints to correct it.')
 }
 function metric(k,name,color){
  const pct=(n,d)=>d?T('%','')+Math.round(100*n/d)+T('','%'):'—';
  return `<section>${tag(name,color)}<b>${k.match} / ${k.proposed}</b><small>${T('öneri eşleşti','proposals matched')} · ${pct(k.match,k.proposed)}</small>
  <div class="bar10"><i style="width:${100*k.match/(k.proposed||1)}%"></i></div>
  ${T('Yakalanan','Recovered')} ${k.match}/${k.visible} · ${pct(k.match,k.visible)}</section>`
 }
 function heading25(){
  return `<div class="row"><h2>${label()} <small>${report27?'V27':report26?'V26':report25?'V25':report24?'V24':'V23'}</small></h2>${ib('close','x',T('Kapat','Close'))}</div>
   <div class="tabs10 tabs25">${['ist','par'].map(c=>btn('bench:'+c,title(c)+' · '+list(c).length,page===c?'sel':'')).join('')}${report27?btn('bench:v27','V27 · '+report27.incoming.length,['v27','miss27'].includes(page)?'sel':''):''}${report26?btn('bench:new','V26 · '+report26.incoming.length,page==='new'?'sel':''):''}${report25?btn('bench:tr','V25 · '+report25.incoming.length,page==='tr'?'sel':''):''}</div>`
 }
 function draw(){
  if(['tr','new','v27','miss27'].includes(page)){
   dlg.innerHTML='<div class="view10">'+heading25()+(trial()?Review25.list(trial()):T('Yeni test yüklenemedi.','Trial unavailable.'))+'</div>';if(trial())Review25.setup(trial());
   return
  }
  const rows=filtered(),demo=list(page).find(a=>a.id===featured(page)),get=o=>results.items.find(a=>a.hash===o.hash);
  const [a,b]=results[page];
  dlg.innerHTML=`<div class="view10">
   ${heading25()}
   <div class="hero10"><div><button class="lens10" data-a="v10:photo:${demo.id}"><img src="${demo.img}" alt="${esc(demo.title)}"><svg viewBox="0 0 480 340" preserveAspectRatio="none">${overlay(get(demo),480,340)}</svg><span>${ic('scan',18)} ${T('İncele','Inspect')}</span></button>
    <small>${link(demo.url,esc(demo.by))} · ${link(demo.link,esc(demo.license))}</small></div>
    <div class="scores10">${metric(a,T('Halı çizgisi','Carpet line'),'gold')}${metric(b,T('Mihrap merkezi','Mihrab centre'),'violet')}</div></div>
    <p>${page==='ist'?T('7 cami · 67 fotoğraflık geliştirme arşivi.','7 mosques · 67 development photos.'):T('Paris Büyük Camii · 22 fotoğraflık geliştirme arşivi.','Grand Mosque of Paris · 22 development photos.')} ${T('Bu test, çizgi ve nişin karedeki konumunu ölçer. Kıble yönü için saha ölçümü gerekir.','This evaluates image position. Compass accuracy requires field measurements.')}</p>
    ${report27||report26||report25?Review25.summary(report27||report26||report25):''}<details class="old23"><summary>${T('V24 · Altı karenin incelemesi','V24 · Review of six frames')}</summary>${report24?Review24.render(report24):''}</details><details class="old23" ${page==='par'?'open':''}><summary>${T('V23 · Önceki sonuçlar ve hava fotoğrafları','V23 · Previous results and aerial photos')}</summary>${report23(results,roofs23,page)}</details><details class="old23"><summary>${T('Önceki deneyler · V15–17','Earlier trials · V15–17')}</summary>${summary17(history17)}${summary16(history17,page,btn)}</details>${compareRows13(a)}<details><summary>${T('Nasıl ölçtük?','Method')}</summary><p>${T('Elle işaretlenmiş örneklerle karşılaştırmada ilk halı çizgisi ±3° eğim ve orta noktada ±%4 kare yüksekliği içinde olmalı. Ana mihrapta tolerans kare genişliğinin ±%12’si. Çizgi veya mihrap yokken yapılan öneriler de hatalara dahil. İstanbul verisi yöntemi geliştirmek için kullanıldı.','One visual annotation pass, reviewed. Top line must match within 3° and 4% of image height at centre. Niche tolerance is 12% of image width. Errors include proposals on negatives. Istanbul was used for development.')}</p></details>
    ${comparison11(a,b)}${controls11()}<div class="top10"><strong>${rows.length} / ${list(page).length} ${T('fotoğraf','photos')}</strong>${btn('csv',ic('save8',16)+' CSV')}</div>
    <div class="table10"><header><span>${T('Kaynak','Source')}</span>${legend()}<i></i></header>${rows.map(o=>{
     const r=get(o),p=places[idx5.get(o.key)];
     return btn('photo:'+o.id,`<span>${esc(p?.n||title(page))}<small>#${o.id} · ${o.date||'—'}</small></span><span>${verdict(r.row,r.hasRow,r.rows.length)}</span><span>${verdict(r.front,r.hasFront,r.x!=null)}</span>${ic('next',15)}`)
    }).join('')}${rows.length?'':'<p>'+T('Bu filtreye uyan fotoğraf yok.','No matching photos.')+'</p>'}</div></div>`
 }
 async function show(city){
  siteKey='';filter11='';const id=++serial;page=['v27','miss27','new','tr','par'].includes(city)?city:'ist';
  hideMenus();modal='vision10';dlg.classList.remove('review');dlg.classList.add('bench10');
  if(!dlg.open)dlg.showModal();
  dlg.innerHTML=`<div class="dialogbody">${T('Test yükleniyor…','Loading…')} ${ib('close','x',T('Kapat','Close'))}</div>`;
  try{
   await read();if(id!==serial||!dlg.open||modal!=='vision10')return;
   draw();dlg.scrollTop=0
  }catch{if(id===serial)dlg.innerHTML=`<div class="dialogbody">${T('Test verisi yüklenemedi.','Test data unavailable.')} ${ib('close','x',T('Kapat','Close'))}</div>`}
 }
 function openPhoto(id){
  const o=manifest.find(a=>a.id===id);if(!o)return;
  const i=idx5.get(o.key);
  if(i==null||places[i].aux){toast(T('Harita verisi henüz hazır değil.','Map data unavailable.'));return}
  if(work){work.local.forEach(u=>URL.revokeObjectURL(u));labNode.close()}
  if(orbitUI.active)orbitUI.flip(false);
  moveTo(i);startLab(places[i]);
  let k=work.photos.findIndex(a=>a.hash===o.hash);
  if(k<0)k=work.photos.push(o)-1;else work.photos[k]=o;
  pickPhoto(k)
 }
 function csv(){
  csv8('qible-v25-'+page,[['id','osm','photo','source','author','license','sha1','slope_deg','niche_x_fraction','row_visible','row_match','niche_visible','niche_match','structure_candidates','row_detector','previous_row_match','x13','cue14','x14','dino_score','x15','review_x','context_score','row_v15','x16','method17','action23','review_bands','action24','visible_review_bands','action25'],...filtered().map(o=>{
   const r=photoData(o);return [o.id,o.key,o.title,o.url,o.by,o.license,o.hash,r.angle,r.x,r.hasRow,r.row,r.hasFront,r.front,(r.features25||r.features11).map(a=>name11(a.type)).join(' / '),r.method13,baseline13.items.find(a=>a.hash===o.hash)?.row,r.x13,r.cue14,r.x14,r.score15,r.x15,r.reviewX,r.context16,oldReport.items.find(a=>a.hash===o.hash)?.row,r.x16,r.method17,r.action23,r.suggestions23?.length||0,r.action24,r.rows24?2:0,r.action25]
  })])
 }
 document.addEventListener('click',e=>{
  const [a,k,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];if(a!=='v10')return;
  if(k==='csv25'&&trial())Review25.csv(trial());
  if(k==='trialcsv'&&report24)csv8('qible-v24-tr',[['photo','url','by','license','sha1','reference_x','v23_x','v24_x','status','action'],...report24.trial.map(o=>[o.title,o.url,o.by,o.license,o.hash,o.ref,o.prior,o.x,o.skip?'unscored':o.ref==null?o.x==null?'negative':'false_alarm':o.x==null?'miss':Math.abs(o.ref-o.x)<=.12?'hit':'position_error',o.action])]);
  if(k==='bench')show(id);if(k==='photo')openPhoto(id);if(k==='csv')csv();
  if(k==='toggle'&&work){work.show10=!work.show10;render();drawMarks()}
  if(k==='crop41'&&work?.pred10?.hint41){const r=work.pred10;r.show41=!(r.show41&&work.show10);work.show10=true;render();drawMarks()}
  if(k==='weak'&&work?.pred10){const r=work.pred10;r.show23=!(r.show23&&work.show10);work.show10=true;render();drawMarks()}
  if(k==='review'&&work?.pred10){const r=work.pred10;r.reviewing=!(r.reviewing&&work.show10);work.show10=true;render();drawMarks()}
  if(k==='deep'&&work)deep();
  if(k==='apply'&&work)apply();
  if(k==='other'&&work){
   const o=manifest.find(a=>a.id===id&&a.key===dbKey(work.p));if(!o)return;
   let i=work.photos.findIndex(a=>a.hash===o.hash);
   if(i<0)i=work.photos.push(o)-1;
   pickPhoto(i)
  }
 });
 labNode.addEventListener('close',()=>{if(!labNode.open)cancel()});
 dlg.addEventListener('close',()=>{if(!dlg.open&&dlg.classList.contains('bench10')){
  dlg.classList.remove('bench10');serial++;
  if(/-(paris|goruntu|deney|yeni|test27|incele27)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+hash5(selectedPlace()))
 }});
 return {show,start,marks,render,paris,read,cancel,photoData}
})();
function summary16(report,page,btn){
 const s=report.scores[page].at(-1),old=report.scores[page][2];
 const held=report.items.filter(r=>r.id.startsWith('p')===(page==='par')&&r.reviewX!=null);
 return `<section class="panel15 checks16"><strong>${T('Mihrap · yanlış alarm','Mihrab · false alarms')}</strong>
 <div class="delta16"><span>V15 <b>${old.falseOnEmpty}</b></span><span>→</span><span>V17 <b>${s.falseOnEmpty}</b></span><small>${s.match} / ${s.visible} ${T('eşleşti','matched')}</small></div>
 <p>${page==='par'?T('İki sütunlu görünüm, iki kapı ve bir avizeli kare ikinci incelemeye ayrıldı.','Two views with columns, two doors and a chandelier view were flagged for review.'):T('Çevre kontrolünden geçmeyen adayları turuncu çizgiyle inceleyebilirsin.','Inspect held candidates with an orange guide.')}</p>
 <div class="act10">${held.map(r=>btn('photo:'+r.id,'#'+r.id)).join('')}</div></section>`
}
function explain17(k){
 return ({sky:T('Olası dış cephe · kontrol et','Possible facade · review'),
  detail:T('Yakın plan · eski modelle uyumlu','Close-up · earlier model agrees'),
  crop:T('Yakınlaştırma konumu destekliyor','Position supported by second view'),
  light:T('Işık düzeltmesi konumu destekliyor','Exposure check supports position'),
  review:T('İkinci inceleme · yetersiz destek','Second review · weak support')})[k]||''
}
function summary17(report){
 const oldKeys=['extra','blind','fresh'],newKeys=['new','control'];
 const row=(keys,name)=>{
  const sum=(field,i)=>keys.reduce((n,k)=>n+report.scores[k].at(i)[field],0);
  return `<span>${name}<small>${sum('total',-1)-sum('unscored',-1)} ${T('puanlandı','scored')}</small></span>
   ${[-2,-1].map(i=>`<span><b>${sum('match',i)} / ${sum('visible',i)}</b><small>${sum('falseOnEmpty',i)} ${T('alarm','false')}</small></span>`).join('')}`
 };
 const frame=o=>{
  const label=o.id.replace(/^extra /,'A').replace(/^blind /,'B').replace(/^fresh /,'C').replace(/^new /,'D').replace(/^control /,'E');
  const line=(n,c)=>n==null?'':`<i class="${c}" style="left:${100*n}%"></i>`;
  const result=o.t==null?T('Yanlış alarm','False alarm'):o.x==null?T('Kaçırıldı','Missed'):explain17(o.method17);
  return `<figure><a href="${esc(o.url)}" target="_blank" rel="noreferrer"><img alt="${esc(o.name)}" referrerpolicy="no-referrer" loading="lazy" src="${esc(o.img)}">${line(o.t,'label17')}${line(o.x,'pred15')}</a>
   <figcaption><strong>${esc(label)} · ${esc(o.name)}</strong><br>${result}<br>${link(o.url,esc(o.by))} · ${o.link?link(o.link,esc(o.license)):esc(o.license)}</figcaption></figure>`
 };
 const details=(title,items)=>`<details><summary>${title} · ${items.length}</summary><p>${T('Sarı kesik çizgi görsel etiketi, mor çizgi V17 önerisini gösterir. Kaynağı açmak için fotoğrafa dokun.','Gold dashes show the label and violet the V17 proposal. Tap a photo to open its source.')}</p><div class="cases15">${items.map(frame).join('')}</div></details>`;
 const legend=T('Üst satırda bulunan ve görünür mihrap sayıları, altta mihrap görünmeyen karelerdeki yanlış alarmlar var.','Counts show matched and visible niches, then false alarms in frames without a visible niche.');
 return `<section class="panel15 study17"><strong>${T('Mihrap testi · diğer camiler','Mihrab test · other sites')}</strong>
 <div class="grid17"><small>${T('Grup','Group')}</small><small>V16</small><small>V17</small>
 ${row(oldKeys,T('Eski arşiv','Archive'))}${row(['new'],T('Yeni örnekler','New sample'))}${row(['control'],T('Son kontrol','Final check'))}</div>
 <p>${legend}</p>
 ${details(T('Geri kazanılan mihraplar','Recovered mihrabs'),report.recovered)}
 ${details(T('Yeni gruplardaki hatalar','New sample errors'),report.errors17)}
 <details><summary>${T('Test grupları ve yöntem','Sets and method')}</summary>
 <p>${T('A, B ve C gruplarında 35, 200 ve 64 kare var. Kuralları bu örneklerle ve D grubuyla geliştirdik. D ve E aynı altı camiden 48’er yeni fotoğraf içeriyor. E grubunu kuralları sabitledikten sonra test ettik. Tek görsel etiketleme kullanıldı. Belirsiz kareler puana girmedi.','A, B and C have 35, 200 and 64 frames. These sets and D informed the rules. D and E each contain 48 new images of the same six sites. E was evaluated after freezing the rules. Single visual annotation pass. Ambiguous frames excluded.')}</p>
 <div class="grid17"><small>${T('Kare','Frames')}</small><small>V16</small><small>V17</small>${[...oldKeys,...newKeys].map((k,i)=>row([k],'ABCDE'[i]+' · '+report.scores[k].at(-1).total)).join('')}</div>
 <p>${T('V17 geniş ve açık renkli üst bölgeleri kontrol eder. Kararsız adaylarda yakın planı ve aydınlatılmış kareyi aynı fotoğrafla karşılaştırır. Bu görünümler tek kaynak sayılır. Saf testi önceki sürümle aynı. 34 pozitif karede 13 eşleşme, 138 negatifte 9 yanlış alarm var.','V17 checks broad pale areas at the top. Uncertain proposals are checked against a crop and a brighter view of the same photo. These count as one source. Row test unchanged with 13/34 matches and 9 false alarms on 138 negatives.')}</p>
 </details>
 <details><summary>${T('İkinci inceleme','Second review')} · ${report.review.length}</summary><div class="reviewList16">${report.review.map(o=>link(o.url,esc(o.id)+' · '+Math.round(o.x15*100)+'%')).join('')}</div></details></section>`
}
function report23(report,roofs,city){
  const ar=Object.values(roofs),s=report.scores;
  const sum=(field,j)=>['C','D','E'].reduce((n,k)=>n+s[k][j][field],0);
  const line=(label,a,b)=>`<span>${label}</span><b>${a}</b><b>${b}</b>`;
  const total=sum('visible',1);
  return `<section class="panel23">
   <strong>${T('Yeni mihrap kontrolü','New niche verifier')}</strong>
   <p>${T('C, D ve E gruplarında eğitim dışında kalan 134 puanlı fotoğraf. Karar eşikleri belirlenirken bu örnekler incelendi. Yatay merkez için tolerans fotoğraf genişliğinin %12’si.','134 scored photos from groups C, D and E excluded from training and used to tune thresholds. Horizontal tolerance is 12% of the photo width.')}</p>
   <div class="grid23"><span></span><small>V17</small><small>V23</small>
   ${line(T('Mihrap eşleşmesi','Niche hits'),sum('match',0)+' / '+total,sum('match',1)+' / '+total)}
   ${line(T('Mihrap yokken öneri','False alarms'),sum('falseOnEmpty',0),sum('falseOnEmpty',1))}</div>
   <details><summary>${T('Türkiye kontrolü ve saf çizgileri','Turkey check and row bands')}</summary>
    <p>${T('Ek 27 Türkiye fotoğrafında sekiz görünür mihrap merkezinden ikisi her iki sürümde de eşleşti. Saf izi bulunan 11 fotoğrafın ikisinde ilk tarama, altısında inceleme adayları dahil sonuç alındı. Yanlış alarm 1’den 2’ye çıktı.','On 27 additional Turkish photos, both versions matched two of eight visible niche centres. Including review cues raised row hits from 2 to 6 of 11, and false alarms from 1 to 2.')}</p>
    <p>${T('B grubunda saf görünen 34 karede 13 ana öneri ve 9 ek aday bulundu. Yanlış alarm sayısı 9’dan 14’e çıktı. Kesik çizgiler yalnız görsel inceleme içindir.','Group B had 13 primary and nine additional hits across 34 band-positive photos. False alarms rose from 9 to 14. Dashed cues are for visual review only.')}</p>
   </details>
   ${city==='par'?`<details><summary>${T('Hava fotoğrafları · Paris ve çevresi','Aerial photography · Greater Paris')} (${ar.length})</summary>
    <p>${T('Büyük halka olası kubbeyi, küçük halka dar bir çatı veya kuleyi işaretler. Minare ile çatı ekipmanı karışabilir. Bulgular 3B modele ve yön hesabına eklenmez.','Large circles mark possible domes, small ones mark roof or tower details. Equipment can resemble minarets. Neither changes the model or the bearing.')}</p>
    <div class="aerial23">${ar.filter(o=>o.hints.length).map(o=>`<a href="${esc(o.url)}" target="_blank" rel="noreferrer"><div><img loading="lazy" alt="${esc(o.name)}" referrerpolicy="no-referrer" src="${esc(o.url)}"><svg viewBox="0 0 625 625" aria-hidden="true">${o.hints.map(([,x,y,r])=>`<circle cx="${x}" cy="${y}" r="${r+6}" stroke="${r>=19?'#ffad42':'#8e65ff'}" fill="none" stroke-width="6"/>`).join('')}</svg></div>${esc(o.name)} ↗</a>`).join('')}</div>
    <small>© IGN · ORTHOIMAGERY.ORTHOPHOTOS · ${T('Diğer 5 sahnede eşik aşılmadı.','Five more scenes below threshold.')}</small></details>`:''}
  </section>`
 }

;
/* probe38.js */
// Inference postprocessor. It never emits a bearing or a verified record.
const Probe38=(()=>{
 const unit=x=>Number.isFinite(x)&&x>=0&&x<=1;
 function rowPair(q,floor){
  if(q.lines.length||!q.rows24||q.scene27<2||!floor||floor.length!==576)return false;
  const pair=q.suggestions23;
  if(pair.length!==2)return false;
  const [a,b]=pair.map(([x,y,u,v])=>({x,u,m:(v-y)/(u-x),c:y-x*(v-y)/(u-x)}));
  const left=Math.max(a.x,b.x),right=Math.min(a.u,b.u);
  const gap=x=>a.c-b.c+x*(a.m-b.m);
  // Check both ends of the shared span, so intersecting edges cannot vote.
  if(right-left<.55||Math.abs(a.m-b.m)>.075||gap(left)*gap(right)<=0||
     Math.abs(gap(.5))<.034||Math.abs(gap(.5))>.27)return false;
  for(const line of [a,b]){
   if(Math.abs(line.m)>.24||line.c+.5*line.m<.61)return false;
   let support=0;
   for(let i=0;i<24;i++){
    const x=left+(right-left)*(i+.5)/24,y=line.c+line.m*x;
    const k=Math.floor(24*y)*24+Math.floor(24*x);
    if(floor[k]>1.25&&Math.max(floor[k-24]??0,floor[k+24]??0)>.7)support++
   }
   if(support<15)return false
  }
  return true
 }
 function signals(q,e,floor){
  const row=rowPair(q,floor);
  // Competing door evidence or weak small indoor details warrant abstention.
  const sparse=q.x!=null&&q.action27==='stable'&&q.action24==='spatial'&&q.context16<1.7&&e.height<4&&e.local<.75&&!q.lines.length;
  const aligned=Math.abs(q.spatial27-e.x)<.09&&Math.abs(e.y-q.peakY)<.18;
  const close=q.method17==='review'&&e.height>=8&&e.width>=5&&e.local>=.9&&q.score15>=1.8&&q.context16>.8;
  const side=(e.x<.22||e.x>.78)&&e.height>=5&&e.width>=4&&e.local>=.67&&q.context16>=2.5&&q.score15>=.9&&q.lines.length>0;
  const recover=q.x==null&&q.scene27>=2.5&&q.action25!=='door'&&q.method17!=='sky'&&q.score23>=.2&&aligned&&(close||side);
  return {row,niche:sparse?'hold':recover?'recover':'keep',x:recover?+((q.spatial27+e.x)*.5).toFixed(5):null}
 }
 function resolve(q,v){
  if(!v||typeof v.row!=='boolean'||!['hold','keep','recover'].includes(v.niche)||
    (v.niche==='recover'?!unit(v.x)||q.x!=null:v.x!==null)||
    (v.row&&(!q.rows24||q.lines.length||q.suggestions23?.length!==2||
     !q.suggestions23.every(a=>a.length===4&&a.every(unit)))))throw Error('Invalid review cues');
  return {...q,lines:v.row?q.suggestions23:q.lines,x:v.niche==='hold'?null:v.niche==='recover'?v.x:q.x,action38:v}
 }
 function view(o){
  if(!o.v38)return o;
  const q=resolve(o.probe16,o.v38);
  return {...o,probe16:q,pixels:Number(q.lines.length>0)+2*Number(q.x!=null)}
 }
 return {signals,resolve,view}
})();
if(typeof module==='object')module.exports=Probe38;

;
/* probe39.js */
// Two light heads over the same frozen DINOv2 tokens. No bearing output.
const Probe39=(()=>{
 function measure(z,h){
  if(![576*384,577*384].includes(z.length)||h.n.length!==385||h.r.length!==1153)throw Error('V39 dimensions');
  const offset=z.length-576*384,grid=new Float64Array(576);
  let row=h.r[1152];
  for(let i=0;i<576;i++){
   let n=0,p=0,t=0;
   const start=offset+i*384,k=i<384?-1:i<480?0:384;
   for(let j=0;j<384;j++){
    const a=z[start+j];n+=a*a;p+=a*h.n[j];
    t+=a*(h.r[j+768]*.45/576+(k<0?0:h.r[k+j]/96))
   }
   n=Math.sqrt(n);
   if(!Number.isFinite(n)||!n)throw Error('V39 tokens');
   grid[i]=h.n[384]+p/n;row+=t/n
  }
  let peak=-Infinity,id;
  for(let i=25;i<551;i++){
   if(i%24===0||i%24===23)continue;
   const v=(grid[i]*4+grid[i-24]*1.5+grid[i+24]*1.5+.5*(grid[i-1]+grid[i+1]))/8;
   if(v>peak){peak=v;id=i}
  }
  if(!Number.isFinite(peak+row))throw Error('V39 score');
  return {x:(id%24+.5)/24,y:((id/24|0)+.5)/24,n:+peak.toFixed(5),r:+row.toFixed(5)}
 }
 function perspective(lines){
  if(lines.length<2)return false;
  for(const [i,a] of lines.entries())for(const b of lines.slice(i+1)){
   const l=Math.max(a[0],b[0]),r=Math.min(a[2],b[2]);
   if(r-l<.47)continue;
   const y=(v,x)=>v[1]+(x-v[0])*(v[3]-v[1])/(v[2]-v[0]);
   const g=x=>y(a,x)-y(b,x),p=g(l),q=g(r);
   if(p*q>0&&Math.min(Math.abs(p),Math.abs(q))>.018&&Math.max(Math.abs(p),Math.abs(q))<.34&&Math.abs(Math.log(p/q))<1.15&&Math.min(y(a,.5),y(b,.5))>.54)return true
  }
  return false
 }
 // Median colour change along a proposed line versus changes either side.
 function contrast(pixels,l){
  const stride=pixels.length/(336*336);
  if(stride!==3&&stride!==4)throw Error('V39 image');
  const [x,y,u,v]=l;
  if(u-x<.3)return 0;
  const sample=delta=>{
   const a=[];
   for(let i=0;i<48;i++){
    const t=(i+.5)/48,xx=Math.round(335*(x+t*(u-x))),yy=Math.round(335*(y+t*(v-y)))+delta;
    if(yy<4||yy>=332)continue;
    const k=(yy*336+xx)*stride,d=336*stride;
    let diff=0;
    for(let c=0;c<3;c++){
     const j=k+c;
     diff+=Math.abs(pixels[j-2*d]+pixels[j-3*d]-pixels[j+2*d]-pixels[j+3*d])/6
    }
    a.push(Math.min(50,diff))
   }
   if(a.length<24)return 0;
   a.sort((p,q)=>p-q);
   return a[Math.floor(a.length*.42)]
  };
  const edge=Math.max(...[-2,-1,0,1,2].map(sample));
  const background=(sample(-8)+sample(8))*.5;
  return +(edge-.55*background).toFixed(2)
 }
 function decide(q,e,floor,pixels){
  if(floor?.length!==576||!['x','y','r','n'].every(k=>Number.isFinite(e[k])))throw Error('V39 features');
  let bottom=0;
  for(let i=528;i<576;i++)if(floor[i]>2)bottom++;
  let lines=q.lines,row='keep',x=q.x,y=q.peakY;
  if(lines.length===1&&(bottom<16||e.r<0)||
     q.action38?.row&&(bottom<16||e.r<-.65||!perspective(lines)||lines.some(l=>contrast(pixels,l)<3))){
   lines=[];row='hold'
  }else if(!lines.length&&q.x!=null&&e.n>.5&&e.r> -1&&bottom>=20&&
      perspective(q.suggestions23)&&q.suggestions23.every(l=>contrast(pixels,l)>10)){
   lines=q.suggestions23;row='recover'
  }
  const projected=review(q,e);
  if(projected.niche==='recover'){x=projected.x;y=projected.y}
  if(projected.niche==='hold')x=null;
  return {...q,lines,x,peakY:y,reviewX:x==null?q.reviewX:null,action39:{row,niche:projected.niche}}
 }
 function review(q,e){
  let x=null,y=null,niche='keep';
  const agree=Math.abs(e.x-q.spatial27)<.10&&Math.abs(e.y-q.peakY)<.125;
  const detail=e.n>=.45&&q.score23>=.4;
  const hall=e.n>=.38&&q.context16>=2&&q.score15>=2.5&&(q.score23>=.5||e.r>=2);
  if(q.x==null&&q.action38?.niche!=='hold'&&q.scene27>=1.5&&q.action25!=='door'&&
    q.method17!=='sky'&&agree&&(detail||hall)){
   x=(e.x+q.spatial27)*.5;y=e.y;niche='recover'
  }else if(q.x!=null&&e.n<.25&&Math.abs(e.x-q.x)>.12)niche='hold';
  return {niche,x,y}
 }
 // Release gate: the row challenger regressed on held-out photos.
 function release(q,trial){
  return {...trial,lines:q.lines,action39:{niche:trial.action39.niche,row:'v38'}}
 }
 function view(o){
  if(!o.v39)return o;
  const q=o.probe16,{niche,x,y}=o.v39;
  if(o.detector!==27||!q||!['hold','keep','recover'].includes(niche)||
     (niche==='recover'?(q.x!=null||![x,y].every(v=>Number.isFinite(v)&&v>=0&&v<=1)):x!==null||y!==null))throw Error('V39 review');
  const next=niche==='hold'?null:niche==='recover'?x:q.x;
  return {...o,pixels:Number(q.lines.length>0)+2*Number(next!=null),probe16:{...q,x:next,
   peakY:y??q.peakY,reviewX:next!=null?null:q.reviewX,action39:{niche,row:'v38'}}}
 }
 return {measure,perspective,contrast,decide,review,release,view}
})();
if(typeof module==='object')module.exports=Probe39;

;
/* discovery12.js */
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
 return {hold27,site,search,select,fromPage,match,safe,validDate,priority}
})();
if(typeof module==='object')module.exports=Discovery12;

;
/* radar12.js */
paths.radarArrow='M9 5l7 7-7 7';
const radar12=(()=>{
 const D=Discovery12,legacy=new Set(Evidence9.sites.map(m=>m[1]));
 const endpoint='evidence12.json';
 let data,online=false,loading,last=0,city='',filter='',limit=12;
 const local=new Map(),busy=new Map();
 const eligible=p=>p&&!legacy.has(dbKey(p))&&D.site(p);
 const record=p=>local.get(dbKey(p))||data?.records.get(dbKey(p))||Checks21.record(dbKey(p));
 const rows=p=>record(p)?.rows||[];
 function apply(j){
  const stamp=Date.parse(j?.updated),valid=t=>typeof t==='string'&&Date.parse(t)<=stamp;
  if(j?.schema!=='qible-commons/12'||!Number.isFinite(stamp)||stamp>Date.now()+600000||!Number.isInteger(j.total)||j.total<1||j.total>50000||!Array.isArray(j.sites)||j.sites.length>j.total||data&&stamp<data.stamp)return false;
  const records=new Map(),hashes=new Set();
  for(const s of j.sites){
   if(!s||!(/^(way|relation|node):[1-9]\d*$/.test(s.key))||legacy.has(s.key)||records.has(s.key)||!valid(s.attempted)||s.checked!==null&&!valid(s.checked)||![s.success,s.failed,s.missed].every(n=>Number.isInteger(n)&&n>=0&&n<20)||!Array.isArray(s.rows)||s.rows.length>6)return false;
   const rows=[];
   for(const o of s.rows){
    if(!D.safe(o)||o.key!==s.key||hashes.has(o.hash))return false;
    if(j.held38?.includes(o.hash))return false;
    let visible=o;
    try{if(o.v38)visible=Probe38.view(o);if(o.v39)visible=Probe39.view(visible)}catch{return false}
    hashes.add(o.hash);
    const {key,title,by,hash,url,img,date,license,link,method,review,f,floor,front,pixels,detector,niche15,probe16}=visible;
    rows.push({key,title,by,hash,url,img,date,license,link,method,review,f,floor,front,pixels,detector,niche15,probe16})
   }
   records.set(s.key,{...s,rows})
  }
  data={stamp,records,total:j.total-(j.siteHolds37?.length||0),held:new Set(j.siteHolds37||[]),blocked:new Set([...(j.held38||[]),...(j.held37||[]),...(j.held36||[])])};
  for(const [key,s] of local)if(Date.parse(records.get(key)?.attempted)>Date.parse(s.attempted))local.delete(key);
  return true
 }
 async function get(url,max,signal){
  const r=await fetch(url,{cache:'no-cache',credentials:'same-origin',referrerPolicy:'no-referrer',redirect:'error',signal:signal?AbortSignal.any([signal,AbortSignal.timeout(12000)]):AbortSignal.timeout(10000)});
  if(r.status===429)throw Error('rate');
  if(!r.ok||Number(r.headers.get('content-length'))>max)throw Error('size');
  const text=await r.text();if(text.length>max)throw Error('size');
  return JSON.parse(text)
 }
 function load(){
  if(loading)return loading;
  if(data&&Date.now()-last<3600000)return Promise.resolve();
  last=Date.now();online=false;
  loading=(async()=>{
   if(!data){
    try{apply(read('global12',null))}catch{}
    refresh()
   }
   try{
    const j=await get(endpoint,5200000);
    if(apply(j)){online=true;write('global12',j)}
   }catch{}
  })().finally(()=>{loading=null;refresh()});
  return loading
 }
 const cue=n=>[T('Çizgi saptanmadı','No lines detected'),T('Saf izi','Row cue'),T('Mihrap izi','Mihrab cue'),T('Saf ve mihrap izi','Row and mihrab cues')][n];
 const identity35=k=>['way:302997393','way:302997380'].includes(k)?T(' · Kaynak adını kontrol et',' · Check source name'):'';
 function note(p){
  if(!eligible(p))return '';
  const s=record(p),hits=s?.rows.filter(o=>o.pixels&1).length;
  const label=busy.has(dbKey(p))?T('İç mekan aranıyor…','Looking for interiors…'):s?`${s.rows.length} ${T('aday','candidates')}${hits?' · '+hits+' '+T('saf izi','row cues'):''}${s.failed?T(' · Eksik yanıt',' · Incomplete'):''}`:'';
  return label?`<div class="note9">${ic('scan',16)}<span>${T('Küresel tarama','Global scan')} · ${label}${identity35(s?.key)}<small>${T('Adaylar yön ölçümünü değiştirmez.','Candidates do not change the bearing.')}</small></span></div>`:''
 }
 function refresh(){
  if(dlg.open&&modal==='radar12')draw();
  const w=work;
  if(!w||!labNode.open||!eligible(w.p))return;
  feed9.merge(w);
  if(w.mode===3&&$('#candidates')){
   $('#candidates').innerHTML=cards4();$('#feednote9').innerHTML=note(w.p)
  }else if(w.mode===0){
   if(w.index<0&&!w.dirty&&w.photos.length)pickPhoto(0);
   else if($('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 function stop(){for(const c of busy.values())c.abort();busy.clear()}
 labNode.addEventListener('close',stop);
 async function attach(w){
  const m=eligible(w.p);if(!m)return;
  await load();
  if(w!==work||!labNode.open)return;
  refresh();
  const s=record(w.p);
  if(data?.held.has(m.key)||!read('auto5',true)||busy.has(m.key)||s&&Date.now()-Date.parse(s.attempted)<(s.failed?3600000:86400000))return;
  stop();const c=new AbortController();busy.set(m.key,c);refresh();
  try{
   const r=await D.search(m,url=>get(url,12000000,c.signal),dateOf);
   if(c.signal.aborted||work!==w)return;
   const used=new Set([...data?.records.values()||[],...local.values()].filter(x=>x.key!==m.key).flatMap(x=>x.rows.map(o=>o.hash)));
   local.set(m.key,{...r,attempted:new Date().toISOString(),rows:D.select([...(s?.rows||[]),...r.rows.filter(o=>!used.has(o.hash)&&!data?.blocked.has(o.hash))])})
  }catch{
   if(!c.signal.aborted)local.set(m.key,{attempted:new Date().toISOString(),rows:s?.rows||[],failed:1})
  }finally{
   if(busy.get(m.key)===c)busy.delete(m.key);
   if(local.size>50)local.delete(local.keys().next().value);
   if(work===w)refresh()
  }
 }
 function show(){
  hideMenus();modal='radar12';filter='';city='';limit=12;
  dlg.classList.remove('review');dlg.classList.add('bench10');
  if(!dlg.open)dlg.showModal();
  load();draw();dlg.scrollTop=0
 }
 function city37(c){
  const v=c.trim();
  return ({istanbul:'İstanbul',bakı:'Baku',baku:'Baku','bandar seri begawan':'Bandar Seri Begawan',jeddah:'Jeddah',fes:'Fès',marrakesh:'Marrakech',prishtinë:'Pristina',shkoder:'Shkodër',tirana:'Tiranë','دبي':'Dubai','بيروت':'Beirut','الرباط':'Rabat','المدينة المنورة':'Medina','مكة':'Mecca','الرياض':'Riyadh','تونس':'Tunis'})[v.toLowerCase()]||(/^[A-Z]{2}$/.test(v)?loc5({foreign:true,d:'',cc:v})+' · '+T('Bölge','Region'):v)
 }
 function draw(){
  const header=`<div class="row"><h2>${T('Küresel tarama','Global scan')}</h2>${ib('close','x',T('Kapat','Close'))}</div>`;
  if(!data||!globalReady8){dlg.innerHTML=`<div class="view10">${header}<p>${loading||!globalReady8?T('Tarama raporu alınıyor…','Loading scan…'):T('Rapor yüklenemedi.','Report unavailable.')}</p></div>`;return}
  const entries=[],listed=new Set();
  for(const [key,i] of idx5){
   const p=places[i];if((!data.records.has(key)&&(p.foreign&&!bundled8.has(key)||p.aux))||data.held.has(key)||legacy.has(key))continue;
   listed.add(key);
   const s=data.records.get(key),rows=s?.rows||[],hits=rows.filter(o=>o.pixels&1).length;
   entries.push({p,i,city:p.atlasCity||'İstanbul',s,rows,hits,niches:rows.filter(o=>o.pixels&2).length})
  }
  for(const [key,s] of data.records){
   if(!s.place37||listed.has(key))continue;
   const [n,c,cell]=s.place37;
   if(typeof n!=='string'||typeof c!=='string'||!/^w[0-9q_-]+$/.test(cell)||!Object.hasOwn(Packs30.cells,cell))continue;
   const rows=s.rows;
   entries.push({p:{n},i:'remote'+key.replace(':','_'),city:c,s,rows,hits:rows.filter(o=>o.pixels&1).length,niches:rows.filter(o=>o.pixels&2).length})
  }
  for(const entry of entries)entry.city=city37(entry.s?.place37?.[1]||entry.city);
  const cities=[...new Set(entries.map(a=>a.city))].sort((a,b)=>a.localeCompare(b,T('tr','en')));
  const list=entries.filter(a=>!city||a.city===city),checked=list.filter(a=>a.s),photos=city?checked.flatMap(a=>a.rows):[...data.records.values()].flatMap(s=>s.rows),hits=photos.filter(o=>o.pixels&1).length,scanned=photos.filter(o=>o.pixels!=null).length;
  const total=city?list.length:data.total,count=city?checked.length:data.records.size;
  const flags=[['',T('Tümü','All')],['rows',T('Saf izi','Row cues')],['niche',T('Mihrap izi','Mihrab cues')],['both',T('Aynı karede','Both in frame')],['photo',T('Fotoğraflı','With photos')],['error',T('Eksik yanıt','Incomplete')],['pending',T('Sırada','Queued')]];
  const visible=list.filter(a=>!filter||({rows:a.hits,niche:a.niches,both:a.rows.some(o=>o.pixels===3),photo:a.rows.length,error:a.s?.failed||a.s?.missed,pending:!a.s})[filter]).sort((a,b)=>b.hits-a.hits||b.rows.length-a.rows.length||(b.s?.attempted||'').localeCompare(a.s?.attempted||''));
  const date=new Date(data.stamp).toLocaleString(T('tr-TR','en-GB'),{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});
  dlg.innerHTML=`<div class="view10 radar12">${header}
   <div class="top12"><small>Wikimedia Commons · ${date} · ${loading?T('Kontrol ediliyor','Checking'):online?T('Demo kopyası','Demo snapshot'):T('Kayıtlı rapor','Saved feed')}</small>
   <select id="city12" aria-label="${T('Şehir','City')}"><option value="">${T('Tüm şehirler','All cities')} (${cities.length})</option>${cities.map(c=>`<option ${city===c?'selected':''}>${esc(c)}</option>`).join('')}</select></div>
   <div class="stats12">${[[`${count}<small> / ${total}</small>`,T('Tarama denemesi','Sites attempted')],[photos.length,T('Aday fotoğraf','Candidates')],[scanned,T('Görüntü analizi','Images analyzed')],[hits,T('Saf izi','Row cues')]].map(([value,label])=>`<div><strong>${value}</strong>${label}</div>`).join('')}</div>
   <p>${T('Aynı karede filtresi hem saf hem mihrap izi bulunan fotoğrafları olan camileri gösterir. Yön için cami kimliği ve çekim açısı ayrıca doğrulanır.','Both in frame selects mosques with row and mihrab cues in the same image. Bearings require separate identity and camera checks.')}</p>
   <div class="tabs10">${flags.map(([id,name])=>el('radarFilter:'+id,name,filter===id?'sel':'')).join('')}</div>
   <div class="list12">${visible.slice(0,limit).map(({p,i,s,rows,hits,niches,city})=>{
    const state=!s?T('Sırada','Queued'):rows.length?rows.length+' '+T('aday','candidates'):s.failed?T('Eksik yanıt','Incomplete'):T('Aday bulunamadı','No match');
    return el('radarOpen:'+i,`<span><b>${esc(p.n)}</b><small>${esc(city)}${identity35(s?.key)}${s?.checked?' · '+esc(s.checked.slice(0,10)):''}${rows.length&&(s?.failed||s?.missed)?T(' · Kısmi',' · Partial'):''}</small></span><span>${state}${hits||niches?`<small>${[hits&&hits+' '+T('saf izi','row cues'),niches&&niches+' '+T('mihrap izi','mihrab cues')].filter(Boolean).join(' · ')}</small>`:''}</span>${ic('radarArrow',16)}`)
   }).join('')||`<p>${T('Bu filtrede kayıt yok.','No matching records.')}</p>`}</div>
   ${visible.length>limit?el('radarMore',T('Daha fazla göster','Show more'),'more12'):''}
   <small>${T('Bu rapor toplu taramayı gösterir. İstanbul’daki 8 cami ayrı bir haftalık listede izleniyor.','Batch report only. Eight Istanbul mosques are tracked separately each week.')}</small></div>`;
  $('#city12').onchange=e=>{city=e.target.value;limit=12;draw()}
 }
 dlg.addEventListener('click',e=>{
  if(modal!=='radar12')return;
  const [a,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
  if(a==='radarFilter'){filter=id;limit=12;draw()}
  if(a==='radarMore'){limit+=20;draw()}
  if(a==='radarOpen'&&id.startsWith('remote')){
   const key=id.slice(6).replace('_',':'),cell=data.records.get(key)?.place37?.[2];
   const control=e.target.closest('button');control.disabled=true;
   Geo30.locate37(cell,key).then(i=>{
    if(!control.isConnected||!dlg.open||modal!=='radar12')return;
    dlg.close();moveTo(i);if(places[i].aux){if(rows(places[i]).length)orbitUI.preview37()}else startLab(places[i],3)
   }).catch(()=>{control.disabled=false;toast(T('Bölge yüklenemedi.','Could not load area.'))});
   return
  }
  if(a==='radarOpen'&&places[+id]){
   dlg.close();moveTo(+id);const p=places[+id];if(p.aux){if(rows(p).length)orbitUI.preview37()}else startLab(p,3)
  }
 });
 dlg.addEventListener('close',()=>{if(!dlg.open&&/-tarama$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+hash5(selectedPlace()))});
 return {show,rows,eligible,attach,apply,refresh,cue,note,stop,load}
})();

;
/* trust33.js */
// Ordinal evidence levels. A building's deviation never determines its level.
const Trust33=(()=>{
 const validPoint=p=>Number.isFinite(p.lat)&&Math.abs(p.lat)<=90&&Number.isFinite(p.lng)&&Math.abs(p.lng)<=180;
 function evaluate(p,rows,tolerance,today=new Date().toLocaleDateString('sv-SE',{timeZone:'Europe/Istanbul'})){
  const located=validPoint(p)&&!p.city&&!['point','city'].includes(p.type)&&p.tags?.['tower:type']!=='minaret';
  const building=located&&!p.aux&&Number.isFinite(p.baseAxis);
  const base={level:located?(building?2:1):0,building,located,groups:0,reason:'empty',field:false,photo:false};
  if(!located||!rows.length||!Number.isFinite(p.q))return base;
  const checked=rows.map(Optics.check22);
  const bad=checked.some(r=>{
   if(!r||!r.confirmed||r.unstable||!/^\d{4}-\d\d-\d\d$/.test(r.date)||r.date>today)return true;
   const day=new Date(r.date+'T00:00:00Z');
   if(!Number.isFinite(day.getTime())||day.toISOString().slice(0,10)!==r.date)return true;
   if(r.lines)return !r.lines.length;
   return !Number.isFinite(r.direct)||r.direct<0||r.direct>=360||Math.abs(Optics.diff(r.axis,r.direct-(r.row?90:0)+(r.flip?180:0)))>.1
  });
  if(bad)return {...base,reason:'invalid'};
  const r=Optics.combine(checked,p.q,tolerance);
  if(!Number.isFinite(r.axis))return {...base,groups:r.groups,reason:r.reason};
  const groups=Optics.groups(checked);
  const field=checked.some(x=>!x.lines),photo=checked.some(x=>x.lines);
  const cross=groups.some((g,i)=>g.some(x=>!x.lines)&&groups.some((h,j)=>i!==j&&h.some(x=>x.lines)));
  return {...base,level:cross?4:3,groups:r.groups,field,photo,reason:r.reason,reading:r}
 }
 const grade=p=>evaluate(p,archiveFor(p),tol);
 const label=g=>g.reason==='conflict'?T('Ölçümler çelişiyor','Conflicting readings'):
  [T('Harita noktası','Map point'),T('Konum','Location'),T('Bina ekseni','Building axis'),g.field?T('Saha kaydı','Field record'):T('Saf ölçümleri','Row readings'),T('Saha ve fotoğraf','Field and photo')][g.level];
 const bars=g=>'<span class="bars33" aria-hidden="true">'+[1,2,3,4].map(i=>'<i class="'+(i<=g.level?'on':'')+'"></i>').join('')+'</span>';
 function badge(p){
  const g=grade(p);
  if(!g.located)return '';
  return '<button data-a="v33:trust" class="trust33'+(g.reason==='conflict'?' warn33':'')+'">'+bars(g)+'<b>'+T('Kanıt','Evidence')+' '+g.level+'/4</b><span>'+label(g)+'</span>'+ic('next',14)+'</button>'
 }
 return {evaluate,grade,badge,bars,label,validPoint}
})();

;
/* inside47.js */
const Inside47=new Set(["n10060390086","n12740727685","n13205182850","n1708518796","n1806229727","n1830080291","n2302448321","n2678378797","n2941380441","n34006525","n3424523709","n3464991448","n3476447765","n36249470","n4232489895","n432212560","n4396847591","n4693827695","n4732141525","n4738088179","n4745883987","n5056972713","n5859026119","n662786932","n6665587688","n770426506","n8820587720","n8897406796","n897756375","r1082540","r12271286","r12687531","r13161605","r14581869","r15610020","r16241525","r16270848","r1627974","r16708036","r17091736","r17355617","r17977173","r2242092","r2982490","r3926057","r3961942","r5335620","r556899","r5705856","r5721216","r5730508","r5833114","r6012185","r6259936","r6761058","r6798498","r6807853","r6838440","r7127108","r8420214","r8443399","r8518759","r9078558","r908271","r9627236","w100139208","w1020587718","w102680239","w1032788682","w103768007","w105146836","w105572713","w1056617377","w1060954474","w1060956629","w1078013492","w1078176903","w108249744","w1094450871","w1099401134","w1100744210","w111283053","w113871390","w1168002912","w116967341","w1188251537","w1197267858","w1202319270","w1202566756","w1204035460","w1208663973","w123422865","w123658822","w1237789274","w123779794","w125200736","w126134762","w1265442637","w127451704","w128264422","w128444219","w130648288","w131388578","w1316216953","w1317932599","w1326387570","w133264399","w133264462","w133264577","w1334156656","w1336893299","w1343920423","w1360389780","w136482802","w140320795","w1418584922","w142726905","w147087656","w149873587","w151402193","w151467218","w1547863499","w1547914542","w156351685","w157354553","w1589570552","w1590269377","w163501190","w168043713","w170960509","w172178304","w173723549","w178000150","w183318111","w183527616","w186664126","w186897719","w191101231","w193316203","w196008084","w196901840","w197142196","w198116208","w205139721","w207409192","w213593443","w214093306","w219183238","w221685527","w226928471","w230132591","w23216211","w233729757","w235295470","w235295472","w235841246","w236316502","w239585021","w239934712","w241085465","w245019710","w251083237","w255269678","w257501604","w259713099","w265277714","w265911881","w266501906","w267210976","w268853375","w271731109","w272825919","w27448350","w27629313","w280309331","w280964821","w284937539","w286101464","w28712430","w295367705","w297988150","w303232657","w307386980","w30784907","w30971801","w310184187","w31746104","w322111057","w325837615","w327008237","w327073700","w327727997","w329329101","w330100655","w348528024","w352714858","w353023147","w353651093","w355431155","w358414485","w359841081","w361526608","w362222045","w367567798","w369868747","w370569205","w37079917","w383041700","w383045383","w385256421","w385679600","w387178927","w38758638","w392368105","w392608421","w395902491","w397219589","w40135435","w408478747","w435328909","w439374142","w44026574","w441416800","w443639795","w445010012","w449533473","w452747344","w452983151","w455463420","w460796437","w463240119","w466841435","w467058787","w4709536","w476690422","w479210398","w479366271","w481684606","w487111805","w495122358","w496740849","w498482968","w506741615","w51069936","w513953448","w515338267","w515407401","w518135174","w519772263","w545606075","w548014047","w549512256","w549999178","w550981190","w554487582","w554605930","w55595034","w582845149","w587612457","w592037885","w59281879","w620734082","w62196903","w62272679","w669949272","w674380818","w676609274","w695744476","w700620997","w70391069","w712518257","w750709195","w772082433","w784507562","w793366872","w79890598","w81652743","w832118586","w843653006","w845701962","w86180544","w87134769","w894883931","w904900821","w92481776","w928718449","w949437742","w95596144","w982206779"]);

;
/* inside48.js */
const Inside48={"n10536811799":"n10536811799","n1241056165":"n1241056165","n1241056194":"n1241056194","n12766646790":"n12766646790","n1651478897":"n1651478897","n1721989476":"n1721989476","n2947442051":"n2947442051","n4427993609":"n4427993609","n539501874":"n539501874","n5670890233":"n5670890233","n7985800242":"n7985800242","n9834588724":"n9834588724","r12255861":"r12255861","r1552764":"r1552764","r1564032":"r1564032","r16821945":"r16821945","r16842647":"r16842647","r17770431":"r17770431","r18051738":"r18051738","r18055570":"r18055570","r3241532":"r3241532","r4096679":"r4096679","w1003888645":"w1003888645","w1008641879":"w1008641879","w102165117":"w102165117","w1037217033":"w1037217033","w103914569":"w103914569","w109862851":"w109862851","w1125455918":"w1125455918","w1125838773":"w1125838773","w1144295911":"w1144295911","w1147717184":"w1147717184","w1192920825":"w1192920825","w1208036463":"w1208036463","w1259367304":"w1259367304","w1270691336":"w1270691336","w1368445361":"w1368445361","w1373167882":"w1373167882","w1373298878":"w1373298878","w1375779022":"w1375779022","w142870654":"w142870654","w147104299":"w147104299","w155197582":"w155197582","w155508308":"w155508308","w155990076":"w155990076","w175108083":"w175108083","w175518494":"w175518494","w176326990":"w176326990","w176837541":"w176837541","w183421894":"w183421894","w186411899":"w186411899","w190239536":"w190239536","w190753502":"w190753502","w190944931":"w190944931","w191388924":"w191388924","w195012016":"w195012016","w220841624":"w220841624","w224229079":"w224229079","w237059791":"w237059791","w241107520":"w241107520","w247885461":"w247885461","w248123702":"w248123702","w24908256":"w24908256","w255046567":"w255046567","w255587832":"w255587832","w264414101":"w264414101","w265360791":"w265360791","w290648780":"w290648780","w291541739":"w291541739","w291541745":"w291541745","w295762388":"w295762388","w29973707":"w29973707","w299966997":"w299966997","w302732649":"w302732649","w302997396":"w302997396","w303003543":"w303003543","w303761199":"w303761199","w304104734":"w304104734","w305128418":"w305128418","w305139722":"w305139722","w305509082":"w305509082","w307059482":"w307059482","w308879113":"w308879113","w309034679":"w309034679","w309982924":"w309982924","w310108583":"w310108583","w333030286":"w333030286","w333946090":"w333946090","w33790628":"w33790628","w363095476":"w363095476","w365050188":"w365050188","w366439346":"w366439346","w371130181":"w371130181","w37355745":"w37355745","w384909488":"w384909488","w407742792":"w407742792","w423635034":"w423635034","w428918386":"w428918386","w431550889":"w431550889","w437812893":"w437812893","w448460532":"w448460532","w453091664":"w453091664","w45840473":"w45840473","w461375120":"w461375120","w461699097":"w461699097","w469563756":"w469563756","w474909151":"w474909151","w499102168":"w499102168","w499545499":"w499545499","w508994096":"w508994096","w537180681":"w537180681","w547018532":"w547018532","w549418924":"w549418924","w55856263":"w55856263","w5983916":"w5983916","w633321040":"w633321040","w658653249":"w658653249","w733808416":"w733808416","w739520595":"w739520595","w742822933":"w742822933","w779918454":"w779918454","w80658365":"w80658365","w942120808":"w942120808","w95132593":"w95132593","w95197164":"w95197164","w999333753":"w999333753"};

;
/* scan49.js */
// Discovery only. Never bind a Wikidata result to an OSM object by proximity.
const Survey49=(()=>{
 const caches=new Map();
 const num=n=>n.toLocaleString(english?'en-US':'tr-TR');
 const country=cc=>(english?en5:tr5).of(cc);
 const page=id=>'https://commons.wikimedia.org/wiki/Special:Redirect/page/'+id;
 const fmt=bits=>[T('Belirgin iz yok','No clear cue'),T('Olası saf','Possible prayer rows'),T('Olası mihrap','Possible mihrab'),T('Olası saf ve mihrap','Possible rows and mihrab')][bits];
 function match([q,cc,name,y,x,geo,media,reason,photo],mode){
  switch(mode){
   case 'photos':return !!photo;
   case 'both':return photo?.[1]===3;
   case 'row':return !!(photo?.[1]&1);
   case 'niche':return !!(photo?.[1]&2);
   case 'local':return !!photo?.[5];
   case 'held':return !photo&&reason!=='noInterior';
   case 'related':return !!media&&!photo;
   case 'empty':return !media&&reason==='noInterior';
   case 'geo':return !geo;
   default:return true
  }
 }
 function image49([pid,bits,spot,preview,gps,added],version){
  let html='<div class="cue46">'+fmt(bits)+'</div>';
  if(added)html+='<div class="diff47">'+T('Yeni modelin ek adayı','Additional model suggestion')+'</div>';
  if(preview){
   const [title,by,lic,url,hash]=preview;
   if(Number.isSafeInteger(pid)&&/^[a-f0-9]{12}$/.test(hash)&&url.startsWith('https://creativecommons.org/')){
    html+='<figure>'+link(page(pid),T('Commons kaynağını aç ↗','View on Commons ↗'))+
     '<figcaption>'+esc(by)+' · '+link(url,esc(lic))+' · '+T('Kaynak','Source')+'<br>'+esc(title)+'</figcaption></figure>'
   }
  }
  return html+'<small>'+(gps==null?T('Fotoğraf GPS bilgisi yok','No photo GPS'):T('GPS uzaklığı ','GPS distance ')+num(gps)+' m')+'</small>'
 }
 function card([q,cc,name,y,x,geo,media,reason,photo],version){
  const msg={noInterior:media?T('İlgili medya var. İç mekan etiketi yok.','Related media without an interior label.'):T('Medya bağlantısı bulunamadı','No media link found'),
   geo:T('Konum teyidi bekliyor','Location check pending'),gps:T('GPS uzaklığı 350 metreyi aşıyor','Photo GPS beyond 350 m'),content:T('İçerik incelemesinde ayrıldı','Held after visual screening'),prior:T('Önceki veya ortak dosya','Prior or shared file'),repeat:T('Tekrarlanan dosya','Repeated file'),shared:T('Birden fazla konuma bağlı','Shared between locations')};
  return '<article><small>'+esc(country(cc))+' · '+q+'</small><h3 dir="auto">'+esc(name)+'</h3>'+
   (photo?image49(photo,version):'<p class="note46">'+(msg[reason]||T('Yanıt bekleniyor','Pending'))+'</p>')+
   '<div class="actions46">'+(photo?link(page(photo[0]),T('Asıl fotoğraf ↗','Original ↗')):media?link(page(media),'Commons'):'')+
   link('https://www.wikidata.org/wiki/'+q,'Wikidata')+
   (geo?link('https://www.openstreetmap.org/?mlat='+y+'&mlon='+x+'#map=18/'+y+'/'+x,T('Konum ↗','Location ↗')):'')+'</div></article>'
 }
 async function show(panel,version=49){
  const size=version===50?10000:5000;let cache=caches.get(version);
  const host=panel(T('İç mekan taraması','Interior survey'),'<p role="status">'+T('Sonuçlar yükleniyor…','Loading results…')+'</p>');
  try{
   if(!cache){
    const res=await fetch('scan'+version+'.json',{signal:AbortSignal.timeout(15000)});
    if(!res.ok)throw Error();
    const data=await res.json();
    if(data?.items?.length!==size||data.stats?.size!==size)throw Error();
    cache=data;caches.set(version,data)
   }
   if(!host.isConnected)return;
   const {stats:s,items}=cache,box=document.createElement('div');
   box.className='review46 survey49';
   const codes=[...new Set(items.map(r=>r[1]))].sort((a,b)=>country(a).localeCompare(country(b),english?'en':'tr'));
   const labels={photos:T('Görsel adayları','Photo candidates'),all:T('Tüm kayıtlar','All records'),both:T('Saf ve mihrap','Rows and mihrab'),row:T('Saf izi','Row cue'),niche:T('Mihrap izi','Mihrab cue'),local:T('Yeni modelin ek adayları','Additional suggestions'),held:T('Ayrılan görseller','Held photos'),related:T('Diğer medya','Other media'),empty:T('Medya bulunamadı','No media'),geo:T('Konum kontrolü','Location review')};
   box.innerHTML='<div class="level33">'+[[s.countries,T('Ülke / bölge','Regions')],[s.size,T('Konum','Locations')],[s.accepted,T('Görsel adayı','Candidates')]].map(([n,t])=>'<div><strong>'+num(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<p>'+T('Fotoğraftaki halka olası mihrap bölgesini gösterir. İzler kıble hesabına katılmaz.','The ring marks a possible mihrab. Cues never affect bearings.')+'</p>'+
    '<details><summary>'+T('Tarama kapsamı','Coverage')+' · 26.12.2026</summary><p>'+(version===50?num(s.direct)+T(' iç mekan etiketli ve ',' interior and ')+num(s.general)+T(' genel fotoğraf tarandı. ',' general photos checked. '):num(s.processed)+T(' görsel incelendi. ',' photos analyzed. '))+num(s.held)+T(' kayıtta aday ayrıldı. ',' records held. ')+num(s.row)+T(' olası saf, ',' row cues, ')+num(s.niche)+T(' olası mihrap. Konum ve aktiflik teyit bekliyor.',' mihrab cues. Location and activity need confirmation.')+'</p></details>'+
    '<div class="set47 controls49"><select aria-label="'+T('Görsel türü','Photo filter')+'">'+Object.entries(labels).map(([k,t])=>'<option value="'+k+'">'+t+'</option>').join('')+'</select>'+
    '<select aria-label="'+T('Ülke seç','Country')+'"><option value="">'+T('Tüm ülkeler','All regions')+'</option>'+codes.map(c=>'<option value="'+c+'">'+esc(country(c))+'</option>').join('')+'</select></div>'+
    '<input type="search" aria-label="'+T('Kayıt ara','Search records')+'" placeholder="'+T('Cami adı veya Wikidata kodu','Name or Wikidata ID')+'">'+
    '<small role="status"></small><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(box);
   const [mode,place]=box.querySelectorAll('select'),input=box.querySelector('input'),list=box.querySelector('section'),more=box.querySelector('.more46'),status=box.querySelector('[role=status]');
   let rows=[],limit=0;
   const words=items.map(([q,cc,n])=>Places18.fold(n+' '+q));
   function next(){
    list.insertAdjacentHTML('beforeend',rows.slice(limit,limit+12).map(r=>card(r,version)).join(''));
    limit+=12;more.hidden=limit>=rows.length
   }
   function filter(){
    const terms=Places18.fold(input.value).split(' ').filter(Boolean);
    rows=items.filter((r,i)=>(!place.value||r[1]===place.value)&&match(r,mode.value)&&terms.every(t=>words[i].includes(t)));
    status.textContent=num(rows.length)+T(' sonuç',' results');
    list.textContent=rows.length?'':T('Eşleşme yok. Tüm kayıtları deneyin.','No matches. Try all records.');
    limit=0;next()
   }
   list.onclick=e=>{
    const b=e.target.closest('.spot49');if(!b)return;
    const hide=b.getAttribute('aria-pressed')==='true';
    b.setAttribute('aria-pressed',String(!hide));b.previousElementSibling.classList.toggle('hidden49',hide)
   };
   list.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.closest('figure').hidden=true},true);
   mode.onchange=place.onchange=input.oninput=filter;more.onclick=next;filter()
  }catch{
   if(!host.isConnected)return;
   const b=document.createElement('button');b.className='act33';b.textContent=T('Yüklenemedi · Tekrar dene','Load failed · Retry');
   b.onclick=()=>{caches.delete(version);show(panel,version)};host.querySelector('.survey49,p')?.replaceWith(b)
  }
 }
 return {match,show}
})();

;
/* scan48.js */
// A separate review surface. No predictions are written to the map.
const Batch48=(()=>{
 let cache;
 const fmt=n=>n.toLocaleString(english?'en-US':'tr-TR');
 const country=cc=>(english?en5:tr5).of(cc);
 const fold=s=>Places18.fold(s);
 function select(items,mode,query){
  const terms=fold(query).split(' ').filter(Boolean);
  const exact=/^[nwr][1-9]\d+$/.test(query);
  return items.filter(([k,cc,city,name,q,y,x,linked,held,photos])=>{
   if(![true,photos.length,cc==='TR',photos.some(p=>p[2]&1),photos.some(p=>p[2]&2),photos.some(p=>p[3]),held,!linked,linked&&!photos.length&&!held][mode])return false;
   if(exact)return k===query;
   const text=fold([name,city,country(cc),cc,k,q].join(' '));
   return terms.every(word=>text.includes(word))
  })
 }
 function photo([pid,via,bit,zoom,preview,gps]){
  const src='https://commons.wikimedia.org/wiki/Special:Redirect/page/'+pid;
  let media='';
  if(preview){
   const [title,author,lic,url,h]=preview;
   if(Number.isSafeInteger(pid)&&/^[a-f0-9]{12}$/.test(h)&&url.startsWith('https://creativecommons.org/')){
    media='<figure>'+link(src,esc(title)) +
    '<figcaption>'+esc(author)+' · '+link(url,esc(lic))+' · '+T('Kaynak','Source')+'<br>'+esc(title)+'</figcaption></figure>'
   }
  }
  return '<div class="cue46">'+[T('Belirgin iz yok','No clear cue'),T('Olası saf','Possible rows'),T('Olası mihrap','Possible mihrab'),T('Olası saf ve mihrap','Possible rows and mihrab')][bit]+'</div>'+
   (zoom?'<div class="diff47">'+T('Mihrap izi yakınlaştırmada bulundu','Mihrab cue from zoom only')+'</div>':'')+
   '<small>'+(via==='wd'?T('Wikidata iç mekan etiketi','Wikidata interior tag'):T('Commons kategorisi','Commons category'))+' · '+
   (gps==null?T('Fotoğraf GPS verisi yok','No photo GPS'):T('GPS uzaklığı ','GPS distance ')+fmt(gps)+' m')+'</small>'+media+
   '<div class="actions46">'+link(src,T('Asıl görsel ↗','Original ↗'))+'</div>'
 }
 async function show(panel,key){
  const host=panel(T('Küresel tarama','Global scan'),'<p role="status">'+T('Konumlar yükleniyor…','Loading sites…')+'</p>');
  try{
   if(!cache){
    const res=await fetch('scan48.json',{signal:AbortSignal.timeout(12000)});
    if(!res.ok)throw Error();
    const data=await res.json();
    if(data?.items?.length!==1000||data.stats?.size!==1000)throw Error();
    cache=data
   }
   if(!host.isConnected)return;
   const {items,stats:s}=cache,box=document.createElement('div');
   box.className='review46 batch48';
   const labels=[T('Tüm konumlar','All sites'),T('Görsel adayları','Photo candidates'),T('Türkiye','Türkiye'),T('Saf izi','Row cue'),T('Mihrap izi','Mihrab cue'),T('Yakınlaştırmada bulunanlar','Zoom-only cues'),T('Görseli bekletilenler','With held images'),T('Medya bulunamadı','No media found'),T('İç mekan adayı seçilemedi','Media without interior selection')];
   box.innerHTML='<div class="level33">'+[[s.countries,T('Ülke','Countries')],[s.size,T('Konum','Sites')],[s.accepted,T('Görsel','Photos')]].map(([n,t])=>'<div><strong>'+fmt(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<p>'+T(s.sites+' konumda '+s.accepted+' görsel adayı. Saf ve mihrap izleri inceleme içindir. Yön hesabını etkilemez.',s.accepted+' photo candidates across '+s.sites+' sites. Row and mihrab cues are for review only and never affect bearings.')+'</p>'+
    '<details><summary>'+T('Tarama kapsamı','Scan coverage')+' · 26.12.2026</summary><p>'+T('Wikidata ve '+s.categories+' Commons kategorisinde '+s.linked+' konumla bağlantılı medya bulundu. '+s.analyzed+' görsel incelendi. İçerik, konum veya tekrar nedeniyle '+(s.analyzed-s.accepted)+' görsel ayrıldı. Görseli bulunamayan konumlar sonraki taramaya açık.','Wikidata and '+s.categories+' Commons categories yielded media links for '+s.linked+' sites. '+s.analyzed+' photos analyzed, '+(s.analyzed-s.accepted)+' held for content, location or duplication. Sites without media remain open for future scans.')+'</p></details>'+
    '<div class="set47"><select aria-label="'+T('Tarama filtresi','Scan filter')+'">'+labels.map((s,i)=>'<option value="'+i+'">'+s+'</option>').join('')+'</select></div>'+
    '<input type="search" placeholder="'+T('Cami, şehir veya ülke ara','Search mosque, city or country')+'" aria-label="'+T('Konumlarda ara','Search sites')+'">'+
    '<small role="status"></small><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(box);
   const [group,input,status,list,more]=['select','input','[role=status]','section','button'].map(s=>box.querySelector(s));
   if(key)input.value=key;
   let limit=12,rows;
   function draw(){
    rows=select(items,+group.value,input.value);
    status.textContent=fmt(rows.length)+T(' konum',' sites');
    list.innerHTML=rows.slice(0,limit).map(([k,cc,city,name,q,y,x,linked,held,photos],j)=>
     '<article><small>'+esc([city,country(cc)].filter(Boolean).join(' · '))+'</small><h3 dir="auto">'+esc(name)+'</h3>'+
     (photos.map(photo).join('')|| (held?'':'<small>'+(linked?labels[8]:labels[7])+'</small>'))+
     (held?'<p class="note46">'+held+T(' görsel beklemede',' photo(s) held')+'</p>':'')+
     '<div class="actions46">'+link('https://www.wikidata.org/wiki/'+q,'Wikidata')+'<button data-idx48="'+j+'">'+T('Haritada gör','Show on map')+'</button></div></article>').join('');
    if(!rows.length)list.textContent=T('Eşleşen konum yok.','No matching sites.');
    more.hidden=rows.length<=limit
   }
   list.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.hidden=true},true);
   group.onchange=input.oninput=()=>{limit=12;draw()};
   more.onclick=()=>{limit+=12;draw()};
   list.onclick=e=>{
    const b=e.target.closest('[data-idx48]');if(!b)return;
    const [k,cc,d,n,q,lat,lng]=rows[+b.dataset.idx48];
    const i=add5({type:({n:'node',w:'way',r:'relation'})[k[0]],id:+k.slice(1),n,lat,lng,d,cc,tags:{name:n,amenity:'place_of_worship',religion:'muslim',wikidata:q}});
    if(i<0)return;
    dlg.close();
    if(orbitUI.active)orbitUI.flip(false);
    if(location.search==='?inceleme=48')history.replaceState({},'',location.pathname);
    moveTo(i)
   };
   draw()
  }catch{
   if(!host.isConnected)return;
   const retry=document.createElement('button');retry.className='act33';retry.textContent=T('Yüklenemedi · Tekrar dene','Load failed · Retry');
   retry.onclick=()=>{cache=null;show(panel,key)};
   host.querySelector('.batch48,p')?.replaceWith(retry)
  }
 }
 return {show,select}
})();

;
/* review46.js */
// On demand only. These signals never enter bearing calculations or photo galleries.
const Review46=(()=>{
 let cache;
 const country=cc=>(english?en5:tr5).of(cc);
 const fmt=n=>n.toLocaleString(english?'en':'tr');
 const cue=bit=>[T('Belirgin iz yok','No clear cue'),T('Saf izi','Row cue'),T('Mihrap izi','Mihrab cue'),T('Saf ve mihrap izi','Row and mihrab cues')][bit];
 function filtered(items,term,bit,key,notes={}){
  const q=Places18.fold(term).split(' ').filter(Boolean);
  return items.filter(r=>{
   if(bit===-2&&!notes[r[6]]||key&&key!==r[0]||bit===3&&r[8]!==3||bit===0&&r[8]!==0||bit>0&&!(r[8]&bit))return false;
   if(!q.length)return true;
   const text=Places18.fold([r[2],r[3],r[4],r[5],r[7],tr5.of(r[2]),en5.of(r[2])].join(' '));
   return q.every(x=>text.includes(x))
  })
 }
 function badge(p){
  const k=p.type[0]+p.id;
  if(typeof Inside48!=='undefined'&&Inside48[k]&&['way','node','relation'].includes(p.type))return el('v33:batch48:'+Inside48[k],ic('gallery',17)+T('İç mekan adayını incele','Review interior candidate'),'act33');
  return typeof Inside47!=='undefined'&&Inside47.has(k)&&['way','node','relation'].includes(p.type)?el('v33:media:'+k,ic('gallery',17)+T('İç mekan adayını incele','Review interior candidate'),'act33'):''
 }
 function preview(pid,title,lic,author,url,digest){
  if(!digest||!Number.isSafeInteger(pid)||!/^[a-f0-9]{12}$/.test(digest)||!url.startsWith('https://creativecommons.org/'))return '<small>'+esc(title)+' · '+esc(lic)+'</small>';
  const img=T('Commons kaynağını aç ↗','View on Commons ↗');
  return '<figure>'+link('https://commons.wikimedia.org/wiki/Special:Redirect/page/'+pid,img)+'<figcaption>'+esc(author)+' · '+link(url,esc(lic))+' · '+T('Kaynak','Source')+'<br>'+esc(title)+'</figcaption></figure>'
 }
 async function show(panel,key){
  const host=panel(T('İç mekan incelemesi','Interior review'),'<p role="status">'+T('Adaylar yükleniyor…','Loading candidates…')+'</p>');
  try{
   if(!cache){
    const res=await fetch('review47.json',{signal:AbortSignal.timeout(10000)});
    if(!res.ok)throw Error();
    const data=await res.json();if(data?.items?.length!==data?.stats?.review)throw Error();
    cache=data
   }
   if(!host.isConnected)return;
   const {stats:s,pairs,items,observations,detail}=cache;
   const info=(id,b)=>{
    const [other,recent,d]=detail[id];
    const note=recent?T('Commons kategorisi','Commons category'):T('Wikidata iç mekan etiketi','Wikidata interior tag');
    return '<small>'+note+(d!=null?' · '+T('Fotoğraf konumu','Photo position')+' '+fmt(d)+' m':'')+'</small>'+
      (other!==b?'<div class="diff47">'+T('İkinci model · ','Second model · ')+cue(other)+'</div>':'')
   };
   const remark=pid=>{
    const note=observations[pid];if(!note)return '';
    const [extra,check]=note;
    return '<p class="note46">'+(extra?T('Önizlemede ek aday · ','Additional preview cue · ')+cue(extra):'')+(extra&&check?'<br>':'')+(check?T('Yeniden kontrol · ','Recheck · ')+cue(check):'')+'</p>'
   };
   const div=document.createElement('div');div.className='review46';
   const strong=pairs.reason.sameEntity+pairs.reason.sameLabel;
   div.innerHTML='<p>'+T('İzler yön ölçümüne katılmaz. İlk modelin tüm arşivdeki bulguları','Cues do not affect orientation. First model across the full archive')+'</p>'+
    '<div class="level33">'+[[s.review,T('Görsel','Photos')],[s.row,T('Saf izi','Row cues')],[s.niche,T('Mihrap izi','Mihrab cues')]].map(([n,t])=>'<div><strong>'+fmt(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<details><summary>'+fmt(s.countries)+T(' ülke ve bölge · Tarama kapsamı',' countries and regions · Coverage')+'</summary>'+
    '<p>'+T('26 Aralık 2026 · Wikidata ve Wikimedia Commons','26 Dec 2026 · Wikidata and Wikimedia Commons')+'</p>'+
    '<p>'+fmt(s.sites)+T(' konum incelendi. Doğrudan dosyaya bağlanan konum ',' sites reviewed. Sites with a direct file ')+fmt(s.directSites)+'. '+T('Kategori veya dosya bulunan konum ','Sites with media or a category containing files ')+fmt(s.linkedSites)+'.</p>'+
    '<p>'+T('İlk tarama · ','Initial scan · ')+s.read+T(' kare. Yeni tarama · ',' photos. New scan · ')+s.analyzed+' / 643'+T(' kare. Yeni inceleme adayı · ',' photos. New review candidates · ')+s.fresh+'.</p>'+
    '<p>'+fmt(s.distinct)+T(' cami ve mescit. İki izin birlikte görüldüğü kare · ',' sites. Photos with both cues · ')+s.both+'. '+T('Konum kontrolüne ayrılan yeni kare · ','New location holds · ')+((s.batch.geo||0)+(s.batch.unknown||0)+(s.batch.distant||0))+'.</p>'+
    '<p>'+T('Yeni kareler kategori bağlantısından gelir. Konum mesafesi varsa fotoğrafın kayıtlı koordinatı kullanılır. İkinci model ek inceleme içindir.','New photos come from category links. Distances use embedded coordinates when available. The second model only assists review.')+'</p>'+
    '<p>'+T('Aynı dosya bir kez gösterilir. Çelişkili konumlar ve 350 metreden uzak eşleşmeler bekletilir.','Each file appears once. Ambiguous locations and matches beyond 350 m are held.')+'</p>'+
    '<p>'+T('Ayrı konum denetimi · 7.731 çiftte güçlü tekrar adayı ','Separate location audit · Strong duplicate candidates among 7,731 pairs ')+fmt(strong)+'. '+T('Otomatik birleştirme yapılmadı.','No automatic merges.')+'</p></details>'+
    '<div class="set47"><select aria-label="'+T('İnceleme grubu','Review group')+'">'+
    [[0,T('Tüm görseller','All photos'),s.review],[1,T('Yeni görseller','New photos'),s.fresh],[2,T('Model farkları','Model differences'),s.disputed],[3,T('İlk incelemedeki farklar','Previous differences'),s.differences]].map(([i,t,n])=>'<option value="'+i+'">'+t+' · '+fmt(n)+'</option>').join('')+'</select></div>'+
    '<p class="help46" hidden>'+T('Önizleme ile modelin farklı sonuç verdiği kareler. Üstteki sayılar modelin ilk taramasına aittir.','Cases where a thumbnail review and the model differ. The figures above reflect the original model pass.')+'</p>'+
    '<input type="search" placeholder="'+T('Cami, şehir veya ülke ara','Search mosque, city or country')+'" aria-label="'+T('İç mekanlarda ara','Search interiors')+'">'+
    '<div class="metric19"></div><div role="status"></div><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(div);
   const input=div.querySelector('input'),list=div.querySelector('section'),bar=div.querySelector('.metric19'),more=div.querySelector('.more46'),status=div.querySelector('[role=status]');
   let limit=12,bit=-1,rows=[];
   const group=div.querySelector('.set47 select');
   if(!key&&location.search==='?inceleme=47')group.value='1';
   group.onchange=()=>{limit=12;draw()};
   function draw(){
    const g=Number(group.value);
    rows=filtered(items,input.value,bit,key,observations).filter(r=>g===0||g===1&&detail[r[6]][1]||g===2&&detail[r[6]][0]!==r[8]||g===3&&observations[r[6]]);
    const help=div.querySelector('.help46');
    help.hidden=g<2;help.textContent=g===3?T('İlk model ile önizleme incelemesinin ayrıştığı kareler.','First model versus thumbnail review.'):T('Modeller farklı izler buldu. Saf ve mihrap filtreleri ilk modeli esas alır.','Models disagree. Cue filters use the first model.');
    status.textContent=fmt(rows.length)+T(' görsel',' photos');
    bar.innerHTML=[[-1,T('Tümü','All')],[1,T('Saf','Rows')],[2,T('Mihrap','Mihrab')],[3,T('İkisi','Both')],[0,T('İz yok','No cue')]].map(([n,t])=>'<button aria-pressed="'+(n===bit)+'" data-bit="'+n+'">'+t+'</button>').join('');
    list.innerHTML=rows.slice(0,limit).map(([k,cell,cc,name,city,q,pid,title,b,lic,meters,author,url,digest],j)=>
     '<article><small>'+esc([city,country(cc)].filter(Boolean).join(' · '))+'</small><h3 dir="auto">'+esc(name)+'</h3>'+
     '<div class="cue46">'+T('Model · ','Model · ')+cue(b)+'</div>'+info(pid,b)+remark(pid)+preview(pid,title,lic,author,url,digest)+
     '<div class="actions46">'+link('https://commons.wikimedia.org/wiki/Special:Redirect/page/'+pid,T('Fotoğraf','Photo'))+link('https://www.wikidata.org/wiki/'+q,'Wikidata')+'<button data-locate="'+j+'">'+T('Haritada gör','Show on map')+'</button></div></article>').join('');
    if(!rows.length)list.textContent=T('Bu filtreyle eşleşen görsel yok.','No matching photos.');
    more.hidden=rows.length<=limit
   }
   list.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.hidden=true},true);
   if(key){
    const all=document.createElement('button');all.className='act33';all.textContent=T('Tüm konumları göster','Show all sites');all.onclick=()=>{key=null;all.remove();input.value='';draw()};input.before(all)
   }
   bar.onclick=e=>{if(e.target.dataset.bit==null)return;bit=+e.target.dataset.bit;limit=12;draw();bar.querySelector('[aria-pressed=true]').focus({preventScroll:true})};

   more.onclick=()=>{limit+=12;draw()};
   input.oninput=()=>{limit=12;draw()};
   list.onclick=async e=>{
    const b=e.target.closest('[data-locate]');if(!b)return;
    const [k,cell]=rows[+b.dataset.locate];b.disabled=true;
    try{
     const part=await Atlas45.load(cell);
     if(!b.isConnected||!dlg.open)return;
     const rec=part.records.find(([o])=>dbKey(o)===Globe45.key(k));
     if(!rec)throw Error();
     const i=Geo30.add45(rec);if(i<0)throw Error();
     if(orbitUI.active)orbitUI.flip(false);
     if(location.search==='?inceleme=46')history.replaceState({},'',location.pathname);
     moveTo(i)
    }catch{status.textContent=T('Harita yüklenemedi. Tekrar deneyin.','Map unavailable. Please retry.')}finally{b.disabled=false}
   };
   draw()
  }catch{
   const p=host.querySelector('[role=status]');if(p)p.innerHTML=el('v33:media',T('Adayları yeniden yükle','Reload candidates'),'act33')
  }
 }
 return {show,filtered,badge}
})();

const Pairs46=(()=>{
 const group=why=>['sameLabel','sameEntity'].includes(why)?1:['nameConflict','idConflict'].includes(why)?2:why==='separateGeometry'?3:4;
 let records;
 async function show(panel){
  const host=panel(T('Konum denetimi','Location audit'),'<p role="status">'+T('Çiftler yükleniyor…','Loading pairs…')+'</p>');
  try{
   if(!records){
    const r=await fetch('pairs46.json',{signal:AbortSignal.timeout(15000)});
    if(!r.ok)throw Error();
    const data=await r.json();
    if(data.length!==7731||data.some(([a,b])=>![a,b].every(x=>/^[nwr][0-9]+$/.test(x))))throw Error();
    records=data
   }
   if(!host.isConnected)return;
   const lang=english?'en':'tr',format=n=>n.toLocaleString(lang),name=cc=>cc?(english?en5:tr5).of(cc):'';
   const words=[T('Tümü','All'),T('Güçlü aday','Strong match'),T('Çelişki','Conflict'),T('Ayrı geometri','Separate geometry'),T('Belirsiz','Unresolved')];
   const geometry={inside:T('Nokta sınır içinde','Point inside'),outside:T('Nokta dışarıda','Point outside'),edge:T('Sınırda','On boundary'),points:T('Nokta karşılaştırması','Point comparison'),apart:T('Ayrık alanlar','Disjoint areas'),identical:T('Aynı geometri','Identical geometry'),overlap:T('Yüksek örtüşme','High overlap'),partial:T('Kısmi örtüşme','Partial overlap'),missing:T('Geometri eksik','Missing geometry')};
   const describe={sameLabel:T('Ortak ad','Matching name'),sameEntity:T('Ortak Wikidata kimliği','Matching Wikidata ID'),nameConflict:T('Farklı adlar','Names differ'),idConflict:T('Farklı kimlikler','Different IDs')};
   const keys=records.map(r=>Places18.fold([r[0],r[1],r[5],name(r[5]),r[6],r[7]].join(' ')));
   const one=(id,title)=>link('https://www.openstreetmap.org/'+({n:'node',w:'way',r:'relation'})[id[0]]+'/'+id.slice(1),esc(title||T('İsimsiz','Unnamed'))+' · '+id);
   const box=document.createElement('div');box.className='review46';
   box.innerHTML='<p>'+T('İki konumun kaynağını açıp karşılaştırabilirsin. Adaylar otomatik birleştirilmedi.','Compare both sources. No automatic merges were made.')+'</p>'+
    '<div class="metric19"></div><input type="search" aria-label="'+T('Konum çiftlerinde ara','Search pairs')+'" placeholder="'+T('Ülke, ad veya OSM kimliği','Country, name or OSM ID')+'"><div role="status"></div><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button><p>'+link('https://www.openstreetmap.org/copyright','© OpenStreetMap contributors · ODbL')+'</p>';
   host.querySelector('p').replaceWith(box);
   const input=box.querySelector('input'),bar=box.querySelector('.metric19'),more=box.querySelector('.more46');
   let mode=1,limit=15;
   const counts=words.map((w,n)=>n?records.filter(r=>group(r[3])===n).length:records.length);
   function draw(){
    const q=Places18.fold(input.value);
    const list=records.filter((r,i)=>(!mode||mode===group(r[3]))&&keys[i].includes(q));
    bar.innerHTML=words.map((w,n)=>'<button aria-pressed="'+(mode===n)+'" data-mode="'+n+'">'+w+' · '+format(counts[n])+'</button>').join('');
    box.querySelector('[role=status]').textContent=format(list.length)+T(' çift',' pairs');
    box.querySelector('section').innerHTML=list.slice(0,limit).map(([a,b,d,why,g,cc,n1,n2])=>
     '<article><small>'+esc(name(cc))+' · '+format(d)+' m</small><div class="cue46">'+(describe[why]||words[group(why)])+' · '+geometry[g]+'</div><div class="source46">'+one(a,n1)+one(b,n2)+'</div></article>').join('');
    more.hidden=list.length<=limit
   }
   bar.onclick=e=>{if(e.target.dataset.mode==null)return;mode=+e.target.dataset.mode;limit=15;draw();bar.querySelector('[aria-pressed=true]').focus({preventScroll:true})};
   more.onclick=()=>{limit+=15;draw()};input.oninput=()=>{limit=15;draw()};draw()
  }catch{const p=host.querySelector('[role=status]');if(p)p.innerHTML=el('v33:pairs',T('Yeniden dene','Retry'),'act33')}
 }
 return {show,group}
})();

;
/* photoKeys54.js */
const PhotoKeys54={"w566346994":[0,1],"w330774062":[4,3],"w330775397":[0,1],"w330775479":[0,1],"w308038550":[3,3],"w314703032":[0,1],"w330908235":[0,1],"w330779370":[0,1],"w330779802":[0,1],"w1319621810":[0,1],"w329087345":[0,1],"w330900993":[0,1],"w329350072":[0,1],"w330905691":[0,1],"w522608673":[0,1],"w315747282":[0,1],"w520755167":[0,1],"w524939969":[1,0],"w529971442":[0,1],"w90845402":[0,1],"w330653337":[0,1],"w330653600":[0,1],"w330786868":[0,1],"w529971516":[0,1],"w330788268":[1,0],"w315745065":[0,1],"w330787498":[0,1],"w330787764":[2,2]};

;
/* stability57.js */
// Private scan service excluded from the static preview.

;
/* refine58.js */
// Private scan service excluded from the static preview.

;
/* refine59.js */
// Private scan service excluded from the static preview.

;
/* refine60.js */
// Private scan service excluded from the static preview.

;
/* refine61.js */
// Private scan service excluded from the static preview.

;
/* refine62.js */
// Private scan service excluded from the static preview.

;
/* refine63.js */
// Private scan service excluded from the static preview.

;
/* auto56.js */
// Private scan service excluded from the static preview.

;
/* photos54.js */
// V54: private scan log + reviewed public metadata. No writes, no axis updates.
const Photos54=(()=>{
 const say=(...v)=>v[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||v[1];
 const title=()=>say('İstanbul fotoğrafları','Istanbul photos','Fotos aus Istanbul','Photos d’Istanbul','伊斯坦布尔照片','伊斯坦堡相片');
 const key=k=>k.replace(/^(\w)\w*:/,'$1');
 const inside=()=>say('İç mekan','Interior','Innenraum','Intérieur','内部','內部');
 const outside=()=>say('Dış cephe','Exterior','Fassade','Façade','外观','外觀');
 const partial=()=>say('Eksik yanıt','Partial scan','Unvollständig','Incomplet','部分缺失','部分缺漏');
 const empty=()=>say('Aday bulunamadı','No candidate','Kein Treffer','Aucun résultat','暂无候选','暫無候選');
 function combine(primary,seed){
  const sites=new Map(),seen=new Set();
  for(const batch of [primary,seed])for(const r of batch.data){
   if(!/^(way|node|relation):[1-9]\d+$/.test(r.key)||typeof r.name!=='string'||typeof r.city!=='string')continue;
   let m=sites.get(r.key);
   if(!m){m={...r,interior:[],exterior:[]};sites.set(r.key,m)}
   for(const kind of ['interior','exterior'])for(const o of r[kind]||[]){
    if(!o||seen.has(o.hash)||o.key!==r.key||o.kind!==kind||!Discovery12.safe(o))continue;
    seen.add(o.hash);m[kind].push(o)
   }
  }
  return [...sites.values()]
 }
 let loading;
 function snapshot(){
  return loading??=fetch('istanbul54.json',{signal:AbortSignal.timeout(6500)}).then(async r=>{
   if(!r.ok)throw Error('batch');
   const j=await r.json();if(j.version!==54||j.data.length!==32||!Array.isArray(j.local))throw Error('version');
   return j
  }).catch(e=>{loading=null;throw e})
 }
 const known=new Set();
 function remember(data){
  for(const m of data)if(/^(İ|I)stanbul$/.test(m.city)&&(m.interior.length||m.exterior.length))known.add(key(m.key))
 }
 function badge(p){
  const id=p.type?.[0]+p.id,extra=Media55.entry(p);
  if(!['way','node','relation'].includes(p.type)||!PhotoKeys54[id]&&!known.has(id)&&!extra?.interior.length&&!extra?.exterior.length)return '';
  return el('v33:photos54:'+id,ic('gallery',17)+say('Fotoğraf adaylarını incele','Review photos','Fotos prüfen','Examiner les photos','查看候选照片','查看候選相片'),'act33')
 }
 function photo(o,cache,idx){
  const item=Media55.lookup(o);
  const hint=[say('Belirgin iz yok','No clear cues','Keine Hinweise','Aucun indice','无明显线索','無明顯線索'),say('Olası saf','Possible row','Mögliche Reihe','Rang possible','可能的礼拜排线','可能的禮拜排線'),say('Olası mihrap','Possible mihrab','Möglicher Mihrab','Mihrab possible','可能的壁龛','可能的壁龕'),say('Olası saf ve mihrap','Possible row and mihrab','Reihe und Mihrab möglich','Rang et mihrab possibles','可能有排线与壁龛','可能有排線與壁龕')];
  const action=item?.kind==='interior'&&item.pixels?'<small>'+esc(hint[item.pixels])+'</small>':'';
  const a=(u,s)=>'<a href="'+esc(u)+'" target="_blank" rel="noopener noreferrer">'+s+'</a>';
  return '<figure>'+a(o.url,esc(o.title)+' ↗')+
   '<figcaption>'+a(o.url,esc(o.by)+' ↗')+' · '+(o.link?a(o.link,esc(o.license)):esc(o.license))+(o.date?' · '+esc(o.date.slice(0,4)):'')+'</figcaption>'+action+'</figure>'
 }
 async function show(panel,id=''){
  const host=panel(title(),'<section class="photos54" aria-busy="true"><p role="status">'+T('Görseller alınıyor…','Loading images…')+'</p></section>');
  const body=host.querySelector('.photos54');
  let seed,db;
  try{
   [seed,db]=await Promise.all([snapshot(),readPhotos54()]);
  }catch{
   if(!host.isConnected)return;
   body.removeAttribute('aria-busy');
   body.innerHTML='<button class="act33">'+T('Yeniden dene','Retry')+'</button>';
   body.firstElementChild.onclick=()=>show(panel,id);return
  }
  if(!host.isConnected||!dlg.open)return;
  const cache=new Set(seed.local);
  const data=combine(db,{data:seed.data.concat(Media55.quick)}).filter(m=>/^(İ|I)stanbul$/.test(m.city));
  remember(data);
  const groups=[()=>true,m=>m.interior.length,m=>m.exterior.length,m=>m.interior.length&&m.exterior.length,m=>m.failed,m=>!m.failed&&!m.quick55&&!m.interior.length&&!m.exterior.length,m=>!!Media55.entry({type:m.key.split(':')[0],id:m.key.split(':')[1]})?.exterior.length,m=>m.quick55&&!m.failed&&!m.interior.length&&!m.exterior.length];
  const count=i=>data.filter(groups[i]).length;
  const labels=[say('Tümü','All','Alle','Tout','全部','全部'),inside(),outside(),say('İkisi de','Both','Beides','Les deux','两者','兩者'),partial(),empty(),say('Kapak','Cover','Titelbild','Couverture','封面','封面'),say('Ek tarama','Follow-up','Nachsuche','À approfondir','待深查','待深入查找')];
  const ph=say('Cami adıyla ara','Find a mosque','Moschee suchen','Rechercher une mosquée','搜索清真寺','搜尋清真寺');
  const total=data.reduce((a,r)=>a+r.interior.length+r.exterior.length,0);
  const note=say('Saf ve mihrap izleri model önerisidir. Yön doğrulaması bekliyor.','Row and mihrab cues are suggestions. Direction needs verification.','Reihen und Mihrab sind Vorschläge. Richtung ungeprüft.','Rangs et mihrab proposés. Orientation à vérifier.','礼拜排线和壁龛为模型提示，方向待验证。','禮拜排線及壁龕為模型提示，方向待核實。');
  body.innerHTML='<div class="counts28">'+[0,1,2].map(i=>'<div><strong>'+count(i)+'</strong>'+(i?labels[i]:say('Taranan','Scanned','Geprüft','Analysés','已扫描','已掃描'))+'</div>').join('')+'</div>'+
   '<p>'+total+' · Wikimedia Commons · '+esc([db.date,seed.date].filter(Boolean).sort().at(-1))+(db.offline?' · '+T('Kayıtlı kopya','Snapshot'):'')+'<br>'+note+'</p>'+
   '<input type="search" maxlength="100" placeholder="'+ph+'" aria-label="'+ph+'"><div class="tags54">'+labels.map((s,i)=>'<button data-filter54="'+i+'">'+s+' · '+count(i)+'</button>').join('')+'</div><p role="status"></p><div class="images54"></div>';
  body.removeAttribute('aria-busy');
  const input=body.querySelector('input'),list=body.querySelector('.images54'),status=body.querySelector('[role=status]');
  const buttons=body.querySelectorAll('[data-filter54]');
  const rich=m=>Number(!!m.interior.length)*2+Number(!!m.exterior.length);
  const order=data.sort((a,b)=>rich(b)-rich(a)||a.name.localeCompare(b.name,'tr'));
  let mode=0,limit=12;
  const selected=data.find(m=>key(m.key)===id);
  if(selected)input.value=selected.name;
  const display=m=>Locale52.label({type:m.key.split(':')[0],id:m.key.split(':')[1],n:m.name});
  function card(m,open){
   const idx=places.findIndex(p=>dbKey(p)===m.key);
   const gallery=(k,l)=>m[k].length?'<h3>'+l+' · '+m[k].length+'</h3><div class="grid54">'+m[k].map(o=>photo(o,cache,idx)).join('')+'</div>':'';
   const stats=(m.interior.length?inside()+' '+m.interior.length+'  ':'')+(m.exterior.length?outside()+' '+m.exterior.length:'');
   return '<details '+(open?'open':'')+'><summary><b>'+esc(display(m))+'</b><small>'+[stats,m.failed?partial():stats?'':m.quick55?labels[7]:empty()].filter(Boolean).join(' · ')+'</small></summary>'+
    gallery('interior',inside())+gallery('exterior',outside())+
    (idx>=0?'<button class="act33" data-pick54="'+idx+'">'+ic('map',16)+say('Haritada aç','Open on map','Karte öffnen','Voir sur la carte','在地图中打开','在地圖上開啟')+'</button>':'')+'</details>'
  }
  function draw(keep=false){
   const q=Places18.fold(input.value),terms=q.split(' ').filter(Boolean);
   const matches=order.filter(m=>groups[mode](m)&&(!id||key(m.key)===id)&&terms.every(t=>Places18.fold(m.name+' '+display(m)).includes(t)));
   status.textContent=(matches.length?matches.length+' / '+data.length:T('Eşleşme yok','No matches'));
   buttons.forEach((b,i)=>b.setAttribute('aria-pressed',String(i===mode)));
   const open=keep?Array.from(list.querySelectorAll('details'),d=>d.open):[];
   list.innerHTML=matches.slice(0,limit).map((m,i)=>card(m,open[i]??(i===0))).join('')+(limit<matches.length?'<button class="act33" data-more54>'+T('Devamını göster','Show more')+'</button>':'')
  }
  input.oninput=()=>{id='';limit=12;draw()};
  body.onclick=e=>{
   const b=e.target.closest('button');if(!b)return;
   if(b.hasAttribute('data-filter54')){if(id)input.value='';id='';mode=+b.dataset.filter54;limit=12;draw()}
   if(b.hasAttribute('data-more54')){const i=limit;limit+=12;draw(true);list.children[i]?.querySelector('summary')?.focus({preventScroll:true})}
   if(b.hasAttribute('data-lab55')){
    const i=+b.dataset.lab55,hash=b.dataset.photo55,p=places[i];
    if(!p||p.aux||!Media55.entry(p)?.interior.some(o=>o.hash===hash))return;
    if(orbitUI.active)orbitUI.flip(false);
    moveTo(i);startLab(p,0,hash);return
   }
   if(b.hasAttribute('data-pick54')){if(orbitUI.active)orbitUI.flip(false);moveTo(+b.dataset.pick54)}
  };
  body.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.replaceWith(document.createTextNode(T('Kaynağı aç','Open source')+' ↗'))},true);
  draw()
 }
 return {combine,snapshot,remember,badge,title,show}
})();

;
/* coverage54.js */
const Coverage54={"country":{"FR":{"total":1055,"empty":216,"single":15,"near":3,"pair":1,"held":1},"DE":{"total":1613,"empty":115,"single":23,"near":6,"pair":0,"held":1},"US":{"total":1188,"empty":71,"single":66,"near":11,"pair":3,"held":4}},"pairs":[["w29930238","US","Arabic Jumaa Mosque","Q4733289",418,1.9,"Allston Congregational Church",42.351712,-71.134399,false],["w83470293","FR","Mosquée Arrahma","Q96574247",885,2.8,"",47.050696,-0.886552,false],["w833349322","US","Islamic Center of Union County","Q98027712",4730,15.8,"Islamic Center of Union County",40.700661,-74.286697,true],["w1465687111","US","Islamic Foundation","Q6082452",2845,18.2,"Islamic Foundation",41.868072,-87.985822,true]]};

;
/* west54.js */
// Source comparisons are review only. Do not add candidate coordinates to the map.
const West54=(()=>{
 const title=()=>T('Fransa, Almanya ve ABD','France, Germany & USA');
 const cases=[
  ['FR','Mosquée Arrahma','Cholet · 7 rue Jean XXIII','way/83470293','Q96574247','https://mosquee-cholet.fr/contact/','type'],
  ['DE','Nippes Yeni Camii','Köln · Neusser Straße 225–227','relation/4249080','','https://moscheeindernaehe.de/en/mosque/cologne/nippes-yeni-camii','directory'],
  ['US','Islamic Center of Union County','Union, NJ · 2372 Morris Avenue','way/833349322','Q98027712','https://www.icucnj.com/contact','pair'],
  ['US','Islamic Foundation','Villa Park, IL · 300 W Highridge Road','way/1465687111','Q6082452','https://www.islamicfoundation.org/contact','pair'],
  ['US','Arabic Jumaa Mosque','Allston, MA','way/29930238','Q4733289','','conflict']
 ];
 const source=(href,name)=>'<a href="'+href+'" rel="noopener noreferrer" target="_blank">'+esc(name)+' ↗</a>';
 function show(panel){
  const host=panel(title(),'<div class="asia53"><p>'+T('26 Aralık 2026 · Harita envanteri ve ek tarama. Adaylar toplamlara dahil edilmez.','26 Dec 2026 · Map inventory and additional scan. Candidates are excluded from totals.')+'</p><nav>'+['FR','DE','US'].map(cc=>'<button data-code="'+cc+'">'+esc((english?en5:tr5).of(cc))+'</button>').join('')+'</nav><div class="items53"></div></div>');
  const body=host.querySelector('.items53'),buttons=host.querySelectorAll('[data-code]');
  const number=n=>n.toLocaleString(Locale52.current);
  const text={
   pair:T('İki kaynaktaki ad uyumlu. Konum ve erişim kontrolü bekliyor.','Names agree. Position and access pending review.'),
   directory:T('Bina türü ile kullanım etiketi farklı. Dizin kaydı mevcut, yerel teyit gerekli.','Building type differs from use. Directory entry needs local confirmation.'),
   type:T('Bina türü ile güncel kullanım etiketi farklı. Kurumun adres kaydı var.','Building and use tags differ. An organizational address is available.'),
   conflict:T('Wikidata yapı adı Allston Congregational Church. Ortak koordinat güncel kullanımı doğrulamaz.','Wikidata lists Allston Congregational Church. Shared coordinates cannot establish current use.')
  };
  function draw(cc){
   const v=Coverage54.country[cc];
   buttons.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.code===cc)));
   const list=[[T('Harita kayıtları','Map records'),v.total],[T('Ad alanı boş','Missing name'),v.empty],[T('Ek inceleme','Additional checks'),v.near+v.single+v.pair+v.held],[T('Mevcut noktaya yakın','Near existing record'),v.near],[T('Ayrı tutulan','On hold'),v.held],[T('Wikidata eşleşme adayı','Possible Wikidata match'),v.pair],[T('Ek kaynak bekliyor','Needs another source'),v.single]];
   body.innerHTML=list.map(([k,n])=>'<div class="item33"><span>'+k+'</span><b>'+number(n)+'</b></div>').join('')+
    '<p>'+T('Seçili örnekler · Kaynaklar arasındaki fark','Selected examples · Distance between sources')+'</p>'+
    cases.filter(r=>r[0]===cc).map(([,name,addr,id,q,org,state])=>{
     const r=Coverage54.pairs.find(v=>v[3]===q);
     return '<section><b>'+esc(name)+'</b><small>'+esc(addr)+'</small><p>'+text[state]+'</p>'+
      (r?'<small>OSM ↔ Wikidata · '+number(r[5])+' m</small>':'')+
      source('https://www.openstreetmap.org/'+id,'OSM')+(q?source('https://www.wikidata.org/wiki/'+q,'Wikidata'):'')+
      (org?source(org,state==='directory'?T('Dizin','Directory'):T('Kurum','Organization')):'')+'</section>'
    }).join('')
  }
  for(const b of buttons)b.onclick=()=>draw(b.dataset.code);
  draw('FR')
 }
 return {show,title}
})();

;
/* center33.js */
const Center33=(()=>{

 const button=(k,text,icon='next',active=false)=>`<button type="button" data-a="v33:${k}" class="act33${active?' solid33':''}">${ic(icon,17)}${text}</button>`;
 function panel(title,html){
  hideMenus();modal='center33';dlg.classList.remove('review','compare6');
  dlg.innerHTML=`<div class="dialogbody hub33"><div class="row"><h2>${title}</h2>${ib('close','x',T('Kapat','Close'))}</div>${html}</div>`;
  if(!dlg.open)dlg.showModal();
  dlg.scrollTop=0;
  return dlg.querySelector('.hub33')
 }
 function guide(){
  const p=selectedPlace(),known=Trust33.grade(p).located,empty=known&&/^(İsimsiz|Unnamed|Unbenannte|Mosquée sans nom|未命名)/.test(p.n);
  const copy={
   tr:['Qible, bulunduğun noktadan Kabe yönünü bulmana ve camilerin yönünü incelemene yardımcı olur.','Haritada keşfet','Bir yer ara veya haritayı kaydır. Bir camiye dokunarak kartını aç.','Kıbleyi bul','Konumunu kullan ve sensörü aç. Telefonunu düz tutup ok hizalanana kadar dön.','Sonucu yorumla','Sapma bina ekseniyle kıble arasındaki açıdır. İçerideki saf yönü farklı olabilir. ≈ önerilen adı gösterir.','Ad öner','Haritada ara','Kanıtları incele'],
   en:['Qible shows the direction of the Kaaba and helps you explore how mosques are oriented.','Explore the map','Search or pan, then tap a mosque to open its card.','Find the Qibla','Use your location and start the sensor. Hold your phone flat and turn until aligned.','Read the result','Deviation compares the building axis with the Qibla. Prayer rows may differ. ≈ marks a suggested name.','Suggest a name','Search map','View evidence'],
   de:['Qible zeigt die Richtung zur Kaaba und die Ausrichtung von Moscheen.','Karte erkunden','Suche einen Ort oder verschiebe die Karte. Tippe auf eine Moschee.','Qibla finden','Standort und Sensor aktivieren. Halte das Handy flach und drehe dich, bis der Pfeil ausgerichtet ist.','Ergebnis lesen','Die Abweichung vergleicht Gebäudeachse und Qibla. Gebetsreihen können anders verlaufen. ≈ steht für einen Namensvorschlag.','Name vorschlagen','Karte durchsuchen','Belege ansehen'],
   fr:['Qible indique la direction de la Kaaba et permet de comparer l’orientation des mosquées.','Explorer la carte','Cherchez un lieu ou déplacez la carte. Touchez une mosquée pour ouvrir sa fiche.','Trouver la qibla','Activez la position et le capteur. Gardez le téléphone à plat et tournez pour aligner la flèche.','Lire le résultat','L’écart compare l’axe du bâtiment à la qibla. Les rangs peuvent différer. ≈ indique un nom proposé.','Proposer un nom','Rechercher','Voir les indices'],
   'zh-Hans':['Qible 帮助你找到天房的方向，并查看清真寺的建筑朝向。','浏览地图','搜索地点或移动地图，轻触清真寺查看详情。','寻找朝向','启用定位和传感器，将手机水平放置，转身直到箭头对准。','理解结果','偏差表示建筑轴线与礼拜方向的夹角。室内礼拜行列的方向可能不同。≈ 表示建议名称。','建议名称','搜索地图','查看依据'],
   'zh-Hant':['Qible 助你找出天房方向，並查看清真寺的建築朝向。','瀏覽地圖','搜尋地點或移動地圖，輕觸清真寺查看詳情。','尋找朝向','啟用定位及感應器，平放手機並轉身，直至箭頭對準。','了解結果','偏差指建築軸線與禮拜方向之間的夾角。室內禮拜行列的方向可能不同。≈ 表示建議名稱。','建議名稱','搜尋地圖','查看依據']
  }[Locale52.current];
  const host=panel(T('Nasıl kullanılır?','How to use Qible'),'<p>'+copy[0]+'</p>'+
   ['map','compass','angle'].map((k,i)=>'<div class="step52"><i>'+ic(k,21)+'</i><div><b>'+copy[1+i*2]+'</b><p>'+copy[2+i*2]+'</p></div></div>').join('')+
   '<div class="context52"><small>'+esc(Locale52.label(p))+'</small>'+button(known?'trust':'find52',known?copy[9]:copy[8],known?'analysis':'search')+'</div>'+
   button('live52',T('Canlı kıble','Live Qibla'),'compass',true)+
   (typeof Asia53==='undefined'?'':button('asia53',Asia53.title(),'world'))+
   (false?button('name52',copy[7],'photo',empty):'')+button('about52',T('Hakkında','About'),'help')+Fast70.credit());
  host.classList.add('guideBody52')
 }

 function trust(){
  const p=selectedPlace(),g=Trust33.grade(p),r=g.reading;
  const reason={
   empty:T('Saf ölçümü eklenmedi.','No row measurement yet.'),
   conflict:T('Ölçümler çelişiyor. Saf yönü için sonuç askıda.','Readings conflict. Row bearing withheld.'),
   single:T('Bağımsız bir kaynak daha gerekli.','One more independent source is needed.'),
   wide:T('Ölçüm aralığı çok geniş.','Measurement range too wide.'),
   invalid:T('Tarih, referans veya ölçüm kontrolü gerekiyor.','Check date, reference or measurement.'),
   unverified:T('Ölçüm doğrulama bekliyor.','Measurement needs review.')
  }[g.reason];
  const lines=[[T('Hesaplanan kıble','Calculated qibla'),format(p.q)],
   [T('Bina ekseni','Building axis'),g.building?format(p.baseAxis)+' ↔ '+format(Optics.wrap(p.baseAxis+180)):'—'],
   [T('Saf yönü','Row bearing'),r?format(r.axis)+' ± '+format(r.width):'—'],
   [T('Bağımsız kayıt grubu','Source groups'),g.groups]];
  if(r&&g.building)lines.push([T('Saf ve bina ekseni farkı','Rows vs building axis'),format(Math.abs(Optics.ax(p.baseAxis-r.axis)))]);
  panel(T('Kanıt düzeyi','Evidence level'),`<p>${esc(p.n)}</p>
   <div class="level33"><strong>${g.level}<small>/4</small></strong><div>${Trust33.bars(g)}<b>${Trust33.label(g)}</b></div></div>
   ${lines.map(([key,value])=>`<div class="item33"><span>${key}</span><b>${value}</b></div>`).join('')}
   <p role="status">${reason||(r?T('Saf ölçümü','Row reading')+' · '+stateLabel(r.kind)+' · '+T('Sapma','Deviation')+' '+format(r.gap):T('Ölçümü kontrol et','Check measurement'))}</p>
   <details><summary>${T('Bu düzey nasıl hesaplanıyor?','How is the level calculated?')}</summary>
   <ol>${[T('Konum kaydı','Mapped location'),T('Bina ekseni tahmini','Building axis estimate'),T('Kullanıcı onaylı saha ölçümü veya tutarlı bağımsız fotoğraf ölçümleri','User-confirmed field reading or consistent independent photo measurements'),T('Farklı kaynak gruplarından gelen uyumlu saha ve fotoğraf ölçümleri','Consistent field and photo readings from different groups')].map(x=>`<li>${x}</li>`).join('')}</ol>
   <p>${T('Kıbleye yakınlık, aday fotoğraflar ve 3B canlandırma puanı artırmaz. Aynı tarih veya kaynağa bağlı ölçümler bir gruptur. Saf kayıtları bu cihazda saklanır.','Alignment, candidate images and 3D views add no points. Readings sharing a date or source form one group. Row records are local to this device.')}</p></details>
   ${!p.aux&&!p.unknown?button('lab',labName(),'scan',true):''}
   <div class="duo33">${button('scans',T('Taramalar','Scans'),'layers')}</div>`)
 }
 const kinds=()=>({missing:T('Eksik cami veya mescit','Missing mosque or prayer room'),location:T('Yanlış konum','Wrong position'),floor:T('Kat ve erişim','Floor and access'),closed:T('Kapalı mekan','Closed site'),direction:T('Saf veya bina yönü','Row or building direction'),duplicate:T('Mükerrer kayıt','Duplicate'),name:T('İsim düzeltmesi','Name correction')});
 function mapPoint(x=cx,y=cy){
  return {lat:+(Math.atan(Math.sinh(Math.PI*(1-(y+6138)/8192)))/rad).toFixed(6),lng:+((x+9506)*360/16384-180).toFixed(6)}
 }
 let draft;
 async function resize52(file){
  if(!['image/jpeg','image/png','image/webp'].includes(file.type)||file.size>10000000)throw Error();
  const img=await createImageBitmap(file,{imageOrientation:'from-image'});
  try{
   if(Math.min(img.width,img.height)<100||img.width*img.height>36000000)throw Error();
   for(const limit of [720,560,420,320]){
    const scale=Math.min(1,limit/Math.max(img.width,img.height));
    const c=document.createElement('canvas');c.width=Math.round(img.width*scale);c.height=Math.round(img.height*scale);
    const ctx=c.getContext('2d',{alpha:false});ctx.fillStyle='#fff';ctx.fillRect(0,0,c.width,c.height);ctx.drawImage(img,0,0,c.width,c.height);
    const result=c.toDataURL('image/jpeg',.79);
    if(result.startsWith('data:image/jpeg;base64,')&&result.length<82000)return result
   }
   throw Error()
  }finally{img.close()}
 }
 function attach52(f,d){
  const box=f.querySelector('.attach52'),picker=box.querySelector('input'),image=box.querySelector('img'),remove=box.querySelector('button'),info=box.querySelector('small');
  let revision=0;
  const sync=()=>{
   box.hidden=d.kind!=='name';
   if(box.hidden){revision++;delete d.photo;picker.value='';info.textContent=''}
   image.hidden=remove.hidden=!d.photo;
   if(d.photo)image.src=d.photo;else image.removeAttribute('src');
   f.querySelector('[type=submit]').disabled=false
  };
  sync();
  f.elements.kind?.addEventListener('change',()=>{d.kind=f.elements.kind.value;sync()});
  remove.onclick=()=>{revision++;delete d.photo;picker.value='';info.textContent='';sync()};
  picker.onchange=async()=>{
   const file=picker.files[0];if(!file)return;
   const id=++revision;
   f.querySelector('[type=submit]').disabled=true;
   info.textContent=T('Görsel hazırlanıyor…','Preparing image…');
   try{
    const url=await resize52(file);
    if(id!==revision||!f.isConnected)return;
    d.photo=url;info.textContent=T('Önizlemeyi kontrol et.','Check the preview.')
   }catch{
    if(id!==revision)return;
    delete d.photo;info.textContent=T('Görsel açılamadı. En çok 10 MB, JPEG, PNG veya WebP seç.','Choose a valid JPEG, PNG or WebP up to 10 MB.')
   }finally{if(id===revision){picker.value='';sync()}}
  }
 }

 function form(mode){return panel(T('Öneriler','Suggestions'),T('Bu önizlemede kayıt kapalı.','Saving disabled in preview.'));
  const p=selectedPlace();
  if(mode!=='resume'){
   const missing=mode==='new'||!Trust33.grade(p).located;
   draft={id:crypto.randomUUID(),site:missing?'':dbKey(p),name:missing||mode==='name'?'':p.n.slice(0,160),kind:missing?'missing':mode==='name'?'name':'location',note:'',source:'',
    ...(missing?mapPoint(cx+(fx-screenX)/S,cy+(fy-screenY)/S):{lat:+p.lat.toFixed(6),lng:+p.lng.toFixed(6)})}
  }
  const d=draft;
  const host=panel(d.site?T('Düzeltme öner','Suggest edit'):T('Yeni ibadet yeri','New place of worship'),`<form>
   ${d.site?`<label>${T('Bildirim türü','Category')}<select name="kind">${Object.entries(kinds()).filter(([k])=>k!=='missing').map(([k,text])=>`<option value="${k}" ${k===d.kind?'selected':''}>${text}</option>`).join('')}</select></label>`:''}
   <label>${T('Cami veya mescit adı','Mosque or prayer room')}<input required name="name" maxlength="160" value="${esc(d.name)}" placeholder="${T('Örn. AVM Mescidi','e.g. Mall prayer room')}"></label>
   <div class="duo33">${['lat','lng'].map((k,i)=>`<label>${i?T('Boylam','Longitude'):T('Enlem','Latitude')}<input type="number" step="any" min="-${i?180:90}" max="${i?180:90}" name="${k}" required value="${esc(d[k])}"></label>`).join('')}</div>
   ${button('locate',T('Haritadan seç','Choose on map'),'center')}
   <div class="attach52" hidden><label>${T('Tabela fotoğrafı · isteğe bağlı','Sign photo · optional')}<input type="file" accept="image/jpeg,image/png,image/webp"></label>
    <p>${T('Sadece tabelayı çek. Kişiler ve plakalar görünmesin. Fotoğraf küçültülür ve çekim bilgileri temizlenir.','Show the sign only. Avoid faces and vehicle plates. The photo is resized and metadata removed.')}</p>
    <small role="status"></small><img alt="${T('Önizleme','Preview')}" hidden><button type="button" class="act33" hidden>${T('Fotoğrafı kaldır','Remove photo')}</button>
   </div>
   <label>${T('Açıklama','Details')}<textarea name="note" maxlength="600" minlength="3" required placeholder="${T('Kat, giriş veya düzeltilmesi gereken bilgi','Floor, entrance or correction')}">${esc(d.note)}</textarea></label>
   <label>${T('Kaynak bağlantısı · isteğe bağlı','Source URL · optional')}<input type="url" name="source" placeholder="https://" maxlength="500" value="${esc(d.source)}"></label>
   <p>${T('Öneri özel inceleme dosyana kaydedilir. Harita kayıtları değişmez. Kişisel bilgi ekleme.','Saved to your private review file. Map data stays unchanged. Omit personal details.')}</p>
   <div role="status"></div><button class="act33 solid33" type="submit">${T('İncelemeye kaydet','Save for review')}</button>
   </form>`);
  const f=host.querySelector('form');
  attach52(f,d);
  const capture=()=>{Object.assign(d,Object.fromEntries(new FormData(f)))};
  f.oninput=capture;f.onchange=capture;
  f.onsubmit=async e=>{
   e.preventDefault();capture();
   const status=f.querySelector('div[role=status]'),submit=f.querySelector('[type=submit]');
   const data={...d,name:d.name.trim(),source:d.source.trim(),lat:Number(d.lat),lng:Number(d.lng)};
   if(submit.disabled)return;
   submit.disabled=true;for(const input of f.elements)input.disabled=true;
   try{
    const doc=await request('POST',data);
    if(host.isConnected&&dlg.open)list(doc,true)
   }catch(error){status.textContent=error.message;for(const input of f.elements)input.disabled=false}
  }
 }

 function locate(){
  stopFly();dlg.close();
  if(orbitUI.active)orbitUI.flip(false);
  const prev={cx,cy,locked,manualZoom,cardOpen};
  locked=false;cardOpen=false;
  if(draft.lat!==''&&draft.lng!==''&&Math.abs(+draft.lat)<85.05&&Math.abs(+draft.lng)<=180){
   [cx,cy]=xy5(+draft.lat,+draft.lng)
  }
  cardUI();size();paint();
  const box=document.createElement('section');
  box.className='picker33';
  box.innerHTML=`<div>${ic('center',36)}</div><footer>${button('cancel',T('Vazgeç','Cancel'),'x')}${button('confirm',T('Merkezi seç','Use center'),'check',true)}</footer>`;
  map.parentElement.append(box);document.body.classList.add('picking33');
  const exit=accept=>{
   if(accept)Object.assign(draft,mapPoint());
   box.remove();document.body.classList.remove('picking33');document.removeEventListener('keydown',key,true);
   ({cx,cy,locked,manualZoom,cardOpen}=prev);cardUI();size();paint();form('resume')
  };
  const key=e=>{if(e.key==='Escape'){e.preventDefault();e.stopImmediatePropagation();exit(false)}};
  document.addEventListener('keydown',key,true);
  box.querySelector('[data-a="v33:confirm"]').onclick=()=>exit(true);
  box.querySelector('[data-a="v33:cancel"]').onclick=()=>exit(false);
  box.querySelector('button').focus()
 }
 async function request(){throw Error(T('Öneriler bu önizlemede kapalı.','Suggestions disabled in preview.'))}
 async function reports(){return panel(T('Öneriler','Suggestions'),T('Bu önizlemede kayıt kapalı.','Saving disabled in preview.'));
  const h=panel(T('Önerilerim','My suggestions'),`<p role="status">${T('Öneriler yükleniyor…','Loading…')}</p>${button('new',T('Eksik yer bildir','Add missing place'),'plus')}`);
  try{const doc=await request();if(h.isConnected&&dlg.open)list(doc)}
  catch(e){h.querySelector('p').textContent=e.message}
 }
 function list(doc,saved=false,archived=false){
  const shown=doc.features.filter(f=>(f.properties.state==='archived')===archived);
  const host=panel(T('Önerilerim','My suggestions'),`<p role="status">${saved?T('Öneri kaydedildi. ','Suggestion saved. '):''}${T('Yalnızca sen görebilirsin.','Only you can see this file.')}</p>
   <div class="duo33">${button('new',T('Eksik yer bildir','Add missing place'),'plus',true)}</div>
   <div class="item33"><b>${archived?T('Arşiv','Archive'):T('Bekleyen','Pending')} · ${shown.length}</b><button class="flip33">${archived?T('Bekleyenler','Pending'):T('Arşiv','Archive')} ↗</button></div>
   ${shown.map((f,i)=>{
    const p=f.properties,[lng,lat]=f.geometry.coordinates;
    return `<details><summary>${esc(p.name)} · ${kinds()[p.kind]}</summary><p>${esc(p.note)}</p><small>${esc(p.created.slice(0,10))} · ${lat}, ${lng} ${p.source?link(p.source,T('Kaynak ↗','Source ↗')):''}</small>
    ${p.photo?'<img class="reviewPhoto52" src="'+esc(p.photo)+'" alt="'+esc(p.name)+'"><button class="act33" data-remove52="'+i+'">'+T('Fotoğrafı sil','Delete photo')+'</button>':''}
    <button class="act33" data-state33="${i}">${archived?T('Yeniden aç','Reopen'):T('Arşivle','Archive')}</button></details>`
   }).join('')||`<p>${T('Bu listede kayıt yok.','No entries in this list.')}</p>`}
   ${doc.features.length?'<button class="act33 export33">'+T('Fotoğrafsız GeoJSON','GeoJSON without photos')+' ↓</button>':''}`);
  for(const b of host.querySelectorAll('[data-remove52]'))b.onclick=async()=>{
   if(!confirm(T('Fotoğraf özel dosyandan silinsin mi?','Delete the photo from your private file?')))return;
   b.disabled=true;
   try{const doc=await request('PATCH',{id:shown[+b.dataset.remove52].id,removePhoto:true});if(host.isConnected&&dlg.open)list(doc,false,archived)}
   catch(e){host.querySelector('p').textContent=e.message;b.disabled=false}
  };
  host.querySelector('.flip33').onclick=()=>list(doc,false,!archived);
  for(const b of host.querySelectorAll('[data-state33]'))b.onclick=async()=>{
   b.disabled=true;
   try{
    const updated=await request('PATCH',{id:shown[+b.dataset.state33].id,state:archived?'pending':'archived'});
    if(host.isConnected&&dlg.open)list(updated,false,archived)
   }catch(e){host.querySelector('p').textContent=e.message;b.disabled=false}
  };
  if(doc.features.length)host.querySelector('.export33').onclick=()=>{
   const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(doc,(k,v)=>k==='photo'?undefined:v)],{type:'application/geo+json'}));
   a.download='qible-review.geojson';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),30000)
  }
 }

 function summary(n,d){
  let sites,images,partial,date,withImages;
  if(n===29){
   if(d.version!==29||d.review!=='candidate')throw Error('version');
   sites=d.data;date=d.date;partial=sites.filter(s=>s.failed>0);
   images=sites.flatMap(s=>['interior','exterior'].flatMap(k=>s[k].filter(o=>o.key===s.key&&o.kind===k&&Discovery12.safe(o))))
  }else{
   if(d.schema!=='qible-commons/'+n)throw Error('version');
   date=d.updated;sites=n===9?d.status:d.sites;images=n===9?d.items:sites.flatMap(s=>s.rows).map(o=>n===12?Probe39.view(o.v38?Probe38.view(o):o):o);
   partial=sites.filter(s=>n===9?s.failed.length:s.failed>0)
  }
  const keys=new Set(sites.map(s=>s.key)),hashes=new Set();
  if(!Number.isFinite(Date.parse(date))||keys.size!==sites.length)throw Error('records');
  withImages=new Set();
  for(const o of images){
   if(!keys.has(o.key)||!/^[0-9a-f]{40}$/.test(o.hash))throw Error('image');
   hashes.add(o.hash);withImages.add(o.key)
  }
  return {date,keys,hashes,partial:partial.length,withImages:withImages.size,
   rows:images.filter(o=>o.pixels&1).length,niches:images.filter(o=>o.pixels&2).length,
   screened:images.filter(o=>Number.isInteger(o.pixels)).length,
   interiors:n===29?images.filter(o=>o.kind==='interior').length:images.length}
 }
 async function pilot41(host){
  const node=host.querySelector('[data-pilot41]');
  if(!node)return;
  try{
   const r=await fetch('pilot41.json',{signal:AbortSignal.timeout(6500),cache:'no-cache'});
   if(!r.ok)throw Error();
   const {summary:s,items,replays}=await r.json();
   const sites={'way:431611519':T('Tenim Camii · Mekke','Al-Taneem Mosque · Mecca'),'node:5933384088':T('Cuma Camii · Kuba','Juma Mosque · Quba'),'way:444841323':T('Hacı Muhammed Salih · Singapur','Haji Muhammad Salleh · Singapore')};
   if(s.targets!==27||s.done+s.waiting+s.held!==27||!Object.values(s).every(v=>Number.isSafeInteger(v)&&v>=0)||![...items,...replays].every(o=>Discovery12.safe(o)&&Object.hasOwn(sites,o.key)&&/^[01?]{2}$/.test(o.code)&&Number.isInteger(o.pixels)&&(!o.hint||[o.hint.x,o.hint.y].every(n=>Number.isFinite(n)&&n>=0&&n<=1))))throw Error();
   const labels=[T('İz bulunamadı','No cue'),T('Saf','Row'),T('Mihrap','Mihrab'),T('Saf ve mihrap','Row and mihrab')];
   function card(o){
    const box=o.hint?'<i style="left:'+o.hint.x*100+'%;top:'+o.hint.y*100+'%"></i>':'';
    const info=o.hint?T('Olası mihrap bölgesi','Possible mihrab area'):o.pixels?labels[o.pixels]+T(' · model',' · model'):o.code[1]==='1'?T('Mihrap · görsel inceleme','Mihrab · visual review'):labels[0];
    return '<figure><a href="'+esc(o.url)+'" target="_blank" rel="noopener noreferrer"><img decoding="async" loading="lazy" referrerpolicy="no-referrer" data-src="'+esc(o.img)+'" alt="'+esc(o.title)+'">'+box+'</a><figcaption><b>'+sites[o.key]+'</b><small>'+info+'</small><small>'+link(o.url,esc(o.by))+' · '+link(o.link,esc(o.license))+'</small></figcaption></figure>'
   }
   node.innerHTML='<div class="row"><b>'+T('İç mekan taraması','Interior scan')+'</b><span>V41</span></div>'+
    '<p>'+T('Önceki taramada yanıt alınamayan konumlar','Previously missing locations')+'</p>'+
    '<progress value="'+s.done+'" max="'+s.targets+'" aria-label="'+T('Alınan yanıtlar','Responses')+'"></progress>'+
    '<p><b>'+s.done+' / '+s.targets+'</b> '+T('yanıt','responses')+(s.waiting?' · '+s.waiting+T(' bekliyor',' pending'):'')+(s.held?' · '+s.held+T(' elle kontrol',' manual check'):'')+'</p>'+
    '<details><summary>'+T('Yeni iç mekanlar','New interiors')+' ('+items.length+')</summary><p>'+s.files+T(' dosyanın başlığı tarandı. ',' file titles screened. ')+s.screened+T(' görsel incelendi. Konumlar ve yönler teyit bekliyor. Bu kareler ana toplama eklenmedi.',' photos reviewed. Sites and bearings await confirmation. Excluded from totals.')+'</p>'+items.map(card).join('')+'</details>'+
    '<details><summary>'+T('Mihrap adaylarını gör','View mihrab candidates')+' ('+replays.length+')</summary><p>'+T('Mor çerçeve, önceki pilotta kaçan iki olası mihrabı gösterir. Ölçüme katılmaz.','Violet frames show two potential niches missed in the previous pilot. Excluded from measurement.')+'</p>'+replays.map(card).join('')+'</details>'+
    '<details><summary>'+T('Tarama notları','Scan notes')+'</summary><p>'+T('Son kayıtlı sonuçlar gösteriliyor. Yanıt alınan bir bölgede hiç fotoğraf bulunmamış olabilir. Sonuç sınırına ulaşan konum sayısı ','Snapshot. Responses can include locations without photos. Capped responses ')+s.limit+'.</p><p>'+T('Akabe’deki Şuveyh Camii için dört denemede de Wikimedia yoğunluk hatası verdi.','Four Wikimedia attempts for Al-Shuwaikh Mosque in Aqaba returned busy errors.')+'</p><p>'+s.archive+T(' arşiv karesinin ',' archive photos, ')+s.additional+T(' tanesi yakın planda tekrar incelendi. Dört adaydan ikisi eski pilotta, biri önceki etiketlere göre yanlış alarm, biri belirsiz.',' additional crops. Two of four candidates came from the previous pilot, one was a false alert by prior labels and one remains uncertain.')+'</p></details>';
   for(const details of node.querySelectorAll('details'))details.addEventListener('toggle',()=>{
    if(details.open)for(const img of details.querySelectorAll('img[data-src]')){
     img.addEventListener('error',()=>{img.parentNode.querySelector('i')?.remove()},{once:true});
     img.src=img.dataset.src;img.removeAttribute('data-src')
    }
   })
  }catch{node.textContent=T('Tarama özeti yüklenemedi.','Scan summary unavailable.')}
 }
 async function pilot40(host){
  const node=host.querySelector('[data-pilot40]');
  if(!node)return;
  try{
   const r=await fetch('pilot40.json',{signal:AbortSignal.timeout(6500),cache:'no-cache'});
   if(!r.ok)throw Error();
   const {summary:s,items}=await r.json();
   const sites={'way:431611519':T('Tenim Camii · Mekke','Al-Taneem Mosque · Mecca'),'node:5933384088':T('Cuma Camii · Kuba','Juma Mosque · Quba'),'relation:2915220':T('Ulu Cami · Tarudant','Great Mosque · Taroudant')};
   if(items.length!==11||!Object.values(s).every(v=>Number.isSafeInteger(v)&&v>=0)||!items.every(o=>Discovery12.safe(o)&&Object.hasOwn(sites,o.key)&&/^[01]{2}$/.test(o.code)&&Number.isInteger(o.pixels)&&(o.distance===null||Number.isFinite(o.distance))))throw Error();
   const count=(bit)=>items.filter(o=>o.pixels&bit).length;
   const labels=[T('İz bulunamadı','No cue'),T('Saf','Row'),T('Mihrap','Mihrab'),T('Saf ve mihrap','Row and mihrab')];
   const cards=items.slice().sort((a,b)=>b.code.localeCompare(a.code)).map(o=>{
    const manual=Number(o.code[0])+2*Number(o.code[1]),extra=manual&~o.pixels;
    const cues=[o.pixels?labels[o.pixels]+' · '+T('model','model'):'',extra?labels[extra]+' · '+T('görsel inceleme','visual review'):'',o.cue.state==='motif'?T('Desen tekrarı','Repeating pattern'):''].filter(Boolean);
    return '<article><a href="'+esc(o.url)+'" target="_blank" rel="noopener noreferrer"><img loading="lazy" decoding="async" referrerpolicy="no-referrer" width="82" height="82" alt="'+esc(o.title)+'" data-src="'+esc(o.img)+'"></a><div><b>'+sites[o.key]+'</b><small>'+cues.join(' / ').concat(cues.length?'':labels[0])+'</small><small>'+(o.distance==null?T('Kategori eşleşmesi','Category match'):o.distance+T(' m · fotoğraf konumu',' m · photo location'))+'</small><small>'+link(o.url,esc(o.by))+' · '+link(o.link,esc(o.license))+'</small></div></article>'
   });
   node.innerHTML='<div class="row"><b>'+T('İç mekan pilotu','Interior pilot')+'</b><span>V40</span></div><p>'+s.sites+T(' cami · ',' mosques · ')+items.length+T(' fotoğraf',' photos')+'</p>'+
    '<div class="signal40"><i></i>'+count(1)+T(' saf izi',' row cues')+'<i></i>'+count(2)+T(' mihrap izi',' mihrab cues')+'</div>'+
    '<details><summary>'+T('Fotoğrafları incele','Review photos')+'</summary><p>'+T('Renkler modelin bulduğu izleri gösterir. İki halı deseni ve iki ek mihrap görsel incelemede işaretlendi. Konum ve yön teyit bekliyor. Bu pilot ana toplamın dışında.','Colors show model cues. Two carpet patterns and two more mihrabs were marked visually. Locations and directions await review. Excluded from totals.')+'</p>'+cards.join('')+'</details>'+
    '<details><summary>'+T('Kapsam ve eksik yanıtlar','Coverage and missing responses')+'</summary><p>'+s.files+T(' ayrı Wikimedia dosyası ön elemeden geçti. Konum yanıtı ',' distinct Wikimedia files screened. Site responses ')+s.responses+'/'+s.targets+'. '+s.recovered+'/'+s.previous+T(' eski sorgu merkezinden dar alanda yanıt alındı. ',' previously missing search centers returned local results. ')+s.ceiling+T(' konum sonuç sınırında. ',' site reached the limit. ')+s.partial+T(' dosya grubunda ek sayfa var.',' file batches have further pages.')+'</p><p>'+T('Openverse 10 sorguya yanıt verdi. İstek sınırında duruldu. Uygun ek fotoğraf bulunamadı.','Openverse returned 10 responses before rate limiting. No eligible extra photos.')+'</p><p>'+T('Önceki 60 karede 16 saf isabeti korundu. 6 yanlış alarmın 3’ü elle kontrole ayrıldı. Bu test aynı fotoğraflarla tekrarlandı.','On the previous 60 images, 16 row hits were retained and 3 of 6 false alerts were flagged for review. These photos were reused.')+'</p></details>';
   node.querySelector('details').addEventListener('toggle',e=>{
    if(e.target.open)for(const img of node.querySelectorAll('img[data-src]')){img.src=img.dataset.src;img.removeAttribute('data-src')}
   })
  }catch{node.textContent=T('Pilot raporu yüklenemedi.','Pilot report unavailable.')}
 }
 function quality39(){
  return '<details class="quality38"><summary>'+T('V39 · Mihrap ve saf testi','V39 · Mihrab and row test')+'</summary>'+
   '<p>'+T('60 ayrı fotoğrafta 17 görünür mihrap vardı. İsabet 14’ten 16’ya çıktı. 38 negatif karede yanlış alarm oluşmadı. 5 belirsiz kare ölçüm dışında kaldı.','On 60 separate images, hits increased from 14 to 16 of 17 visible mihrabs. No false positives on 38 negatives. Five unclear cases were excluded.')+'</p>'+
   '<p>'+T('Saf tespitinde V38 kullanılıyor. Yeni filtre 19 örnekte 16 yerine 14 isabet sağladı ve yanlış alarm 6’dan 7’ye çıktı.','Rows use V38. The experimental filter found 14 of 19 instead of 16, with 7 false alerts instead of 6.')+'</p>'+
   '<p>'+T('11 camiden alınan küçük bir örneklem. Test, işaretin fotoğrafta bulunmasını ölçer. Kıble açısı için ek referans gerekir.','Small sample from 11 sites. Only presence in the photo was tested. Bearings need separate references.')+'</p></details>'
 }
 async function pilot39(host){
  const node=host.querySelector('[data-pilot39]');
  if(!node)return;
  try{
   const r=await fetch('pilot39.json',{signal:AbortSignal.timeout(5500),cache:'no-cache'});
   if(!r.ok)throw Error();
   const d=await r.json();
   if(d.locations!==1000||!['countries','withID','geo','failed','photos','sites','detailsFailed','capped'].every(k=>Number.isInteger(d[k])&&d[k]>=0))throw Error();
   node.innerHTML='<summary>'+T('V39 · 1.000 konumluk pilot','V39 · 1,000-site pilot')+'</summary><p>'+
    d.countries+T(' ülkede 1.000 konum sorgulandı. Wikidata kimliği bulunan kayıt sayısı ',' countries, 1,000 sites queried. Sites with Wikidata IDs ')+d.withID+'. '+T('Bu pilot ana toplamın dışında tutuldu.','This pilot is separate from the totals.')+'</p><p>'+
    T('Ek koordinat taramasına giren konum ','Sites in the additional coordinate search ')+d.geo+' / 1.000 · '+T('Eşleşen konum ','Sites matched ')+d.sites+' · '+T('Fotoğraf adayı ','Photo candidates ')+d.photos+'</p><p>'+
    T('Ek taramada eksik bölge yanıtı ','Missing area responses ')+d.failed+' · '+T('Eksik dosya grubu ','Missing file batches ')+d.detailsFailed+' · '+T('Sonuç sınırına ulaşan bölge ','Capped areas ')+d.capped+'</p><p>'+
    T('Eşleşme bulunamaması, o caminin fotoğrafı olmadığı anlamına gelmez.','An unmatched site may still have photos.')+'</p>'
  }catch{node.remove()}
 }
 function quality38(){
  return '<details class="quality38"><summary>'+T('V38 · Görüntü testi','V38 · Image test')+'</summary><p>'+
   T('377 fotoğraf işlendi. 26 konumdan 63 kare eklendi.','377 photos processed. 63 photos added across 26 sites.')+'</p><p>'+
   T('72 ayrı karede saf çizgisi görülen 18 fotoğrafın 10’u, mihrap görülen 17 fotoğrafın 9’u bulundu. Saf için 3, mihrap için 1 yanlış alarm oluştu. Belirsiz kareler ilgili ölçüme katılmadı.','On 72 separate photos, 10 of 18 positive row cases and 9 of 17 mihrabs were found. There were 3 false row alerts and 1 false mihrab alert. Ambiguous cases were excluded per cue.')+'</p><p>'+
   T('Test, fotoğraftaki izin varlığını ölçer. Yön tayini için saha referansı gerekir.','This checks the presence of cues. Bearings require a field reference.')+'</p></details>'
 }
 function open36(){
  const sources=[
   ['22539273@N00/9164938983','Tokyo Camii','*_*',T('Saf ve mihrap izi','Row and mihrab cues')],
   ['30557460@N05/54029618803','Inside the new Taksim Mosque','scotted400',T('Saf izi','Row cue')],
   ['22539273@N00/9164941159','Tokyo Camii','*_*',T('Kubbe · yön izi yok','Dome · no cue')]
  ];
  return '<details><summary>Openverse · Flickr (3)</summary><small>'+T('Ayrı inceleme listesi. Yön ve konum teyit bekliyor.','Separate review list. Location and orientation pending.')+'</small>'+
    sources.map(([ref,name,by,cue])=>'<p>'+link('https://www.flickr.com/photos/'+ref,esc(name))+' · '+cue+'<br><small>'+esc(by)+' · '+link('https://creativecommons.org/licenses/by/2.0/','CC BY 2.0')+'</small></p>').join('')+'</details>'
 }
 async function scans(){
  const host=panel(T('Tarama merkezi','Scan center'),`<p>${T('İç mekan ve dış cephe taramalarının son kayıtları','Latest interior and exterior scan records')}</p><section aria-live="polite">${T('Raporlar yükleniyor…','Loading reports…')}</section>
  ${typeof Auto56==='undefined'||typeof Refine64==='undefined'?'':button('pilot64',Auto56.pilotTitle(64),'scan',true)}
  ${typeof Auto56==='undefined'||typeof Refine63==='undefined'?'':button('pilot63',Auto56.pilotTitle(),'scan',true)}
  ${typeof Auto56==='undefined'?'':button('auto56',Auto56.title(),'scan',true)}
  ${typeof Photos54==='undefined'?'':button('photos54',Photos54.title(),'gallery')}
  ${typeof West54==='undefined'?'':button('west54',West54.title(),'world')}
  ${button('names50',T('Cami adları','Mosque names'),'search',true)}
  ${button('survey50',T('10.000 konumluk tarama','10,000-site scan'),'gallery')}
  ${button('survey49',T('5.000 konumluk tarama','5,000-site scan'),'gallery',true)}
  ${button('batch48',T('Önceki tarama · 1.000 konum','Previous scan · 1,000 sites'),'gallery')}
  ${button('media',T('İç mekan adaylarını incele','Review interior candidates'),'gallery')}
  ${button('pairs',T('Konum çiftlerini karşılaştır','Compare location pairs'),'compare')}
  <a class="bench39" href="./?mobil=64">${T('Dünya haritası hız testi','World map speed test')}</a>
  <a class="bench39" href="./?mobil=42">${T('Harita hız testi','Map speed test')}</a>
  <div class="duo33">${button('scans',T('Yenile','Refresh'),'sync9')}</div>`);
  const read=async(n,file)=>{
   const r=await fetch(file,{cache:'no-store',signal:AbortSignal.timeout(7000)});
   if(!r.ok)throw Error('read');
   const doc=await r.json();
   if(n===29&&typeof Photos54!=='undefined')try{
    doc.data=Photos54.combine(doc,await Photos54.snapshot());Photos54.remember(doc.data)
   }catch{}
   return summary(n,doc)
  };
  const defs=[[29,T('İç ve dış görseller','Interior & exterior'),'gallery'],[12,T('Küresel saf taraması','Global row scan'),'radar'],[9,T('İstanbul iç mekanları','Istanbul interiors'),'istanbul']];
  const results=await Promise.allSettled(defs.map(async([n])=>{
   if(n===29)return read(n,'photos29.json')
   return read(n,'evidence'+n+'.json')
  }));
  if(!host.isConnected||!dlg.open)return;
  const keys=new Set(),hashes=new Set();
  const body=defs.map(([n,title,k],i)=>{
   const o=results[i].value;
   if(!o)return `<section class="scan33"><b>${title}</b><p>${T('Rapora erişilemedi','Report unavailable')}</p></section>`;
   o.keys.forEach(x=>keys.add(x));o.hashes.forEach(x=>hashes.add(x));
   const when=new Date(o.date).toLocaleDateString(english?'en-GB':'tr-TR',{timeZone:'Europe/Istanbul',day:'numeric',month:'short',year:'numeric'});
   return `<section class="scan33"><div class="row"><b>${title}</b><small>${when}</small></div>
    <div class="track33"><i style="width:${100*o.withImages/(o.keys.size||1)}%"></i></div>
    <p>${o.withImages}/${o.keys.size} ${T('yerde görsel','sites with images')} · ${o.hashes.size} ${T('aday','candidates')}</p>
    ${n===12?`<p>${o.screened} ${T('görsel incelendi','images screened')} · ${o.rows} ${T('saf izi','row cues')} · ${o.niches} ${T('mihrap izi','mihrab cues')}</p><details class="quality38" data-pilot39><summary>${T('Pilot yükleniyor…','Loading pilot…')}</summary></details><details><summary>${T("Önceki testler ve kaynaklar","Previous tests and sources")}</summary>${quality39()}${quality38()}${open36()}</details>`:n===29?`<p>${o.interiors} ${T('iç mekan','interior')} · ${o.hashes.size-o.interiors} ${T('dış cephe','exterior')}</p>`:''}
    <small>${o.live?T('Özel günlük','Private log'):T('Kayıtlı kopya','Snapshot')} · ${o.partial} ${T('eksik tarama','partial scans')}</small>
    ${button(k,[T('Galeriyi aç','Open gallery'),T('Taramayı incele','Review scan'),T('8 camiyi incele','Review 8 sites')][i],['photo','scan','map'][i])}</section>`
  }).join('');
  host.querySelector('section').innerHTML=(results.some(o=>o.value)?`<div class="level33"><div><strong>${keys.size}</strong><small>${T('Farklı konum','Distinct sites')}</small></div><div><strong>${hashes.size}</strong><small>${T('Farklı görsel','Distinct images')}</small></div></div>`:'')+'<section class="pilot40 pilot41" data-pilot41></section><details><summary>'+T('V40 · Önceki pilot','V40 · Previous pilot')+'</summary><section class="pilot40" data-pilot40></section></details>'+body+
   `<p>${T('Görüntü izleri doğrulama bekliyor. Toplamlar erişilebilen raporlarda konum kimliği ve dosya özetiyle tekilleştirildi. Tarihler veri güncellemesini gösterir. Yenile, kayıtlı raporları tekrar okur.','Image cues await review. Totals deduplicate available records by site ID and file hash. Dates show data updates. Refresh rereads the reports.')}</p>`
  pilot41(host);pilot40(host);pilot39(host)
 }
 function istanbul(){
  const host=panel(T('İstanbul iç mekanları','Istanbul interiors'),`<p>${T('Saf analizini açmak için bir cami seç.','Choose a mosque to open row analysis.')}</p>${Evidence9.sites.map(([i,,tr,en])=>button('site:'+i,T(esc(tr),esc(en)),'mosque')).join('')}${button('scans',T('Tarama merkezi','Scan center'),'back')}`);
  return host
 }
 document.addEventListener('click',e=>{
  const [a,k,id]=e.target.closest('button[data-a]')?.dataset.a.split(':')||[];
  if(a==='name50')return Names50.focus(k);
  if(a!=='v33')return;
  if(k==='asia53')return Asia53.show(panel,id,$('#query').value);
  if(k==='guide')return guide();
  if(k==='about52')return openModal('about');
  if(k==='find52'){dlg.close();$('#query').focus();return}
  if(k==='live52')return compass7(true);
  if(k==='name52')return form('name');
  if(k==='names50')return Names50.show(panel,id);
  if(k==='survey50')return Survey49.show(panel,50);
  if(k==='survey49')return Survey49.show(panel);
  if(k==='batch48')return Batch48.show(panel,id);
  if(k==='pairs')return Pairs46.show(panel);
  if(k==='media')return Review46.show(panel,id);
  if(k==='scans')return scans();
  if(k==='trust')return trust();
  if(k==='new'||k==='edit')return form(k);
  if(k==='locate')return locate();
  if(k==='reports')return reports();
  if(k==='istanbul')return istanbul();
  if(k==='pilot64'&&typeof Auto56!=='undefined'&&typeof Refine64!=='undefined')return Auto56.show(panel,id,64);
  if(k==='pilot63'&&typeof Auto56!=='undefined'&&typeof Refine63!=='undefined')return Auto56.show(panel,id,true);
  if(k==='auto56'&&typeof Auto56!=='undefined')return Auto56.show(panel,id);
  if(k==='photos54')return Photos54.show(panel,id);
  if(k==='west54')return West54.show(panel);
  if(k==='gallery')return gallery28();
  if(k==='radar')return radar12.show();
  if(k==='lab'){dlg.close();startLab(selectedPlace())}
  if(k==='site'&&Evidence9.sites.some(([i])=>i===+id)){const key=Evidence9.sites.find(([i])=>i===+id)[1],index=places.findIndex(p=>dbKey(p)===key);if(index>=0){moveTo(index);startLab(selectedPlace())}}
 });
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?asya=53'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Asia53.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?rehber=52','?kible=52'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)(location.search==='?rehber=52'?guide():compass7())},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?inceleme=50','?adlar=50','?adlar=51','?adlar=52'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)(location.search.startsWith('?adlar=')?Names50.show(panel,location.search==='?adlar=52'?'local':location.search==='?adlar=51'?'cross':''):Survey49.show(panel,50))},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?inceleme=49'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Survey49.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?inceleme=48'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Batch48.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?inceleme=46','?inceleme=47'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Review46.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?konum=46'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Pairs46.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?saf=56','?saf=57','?saf=58','?saf=59','?saf=60','?saf=61','?saf=62','?saf=63','?saf=64'].includes(location.search)&&!location.hash&&typeof Auto56!=='undefined')window.addEventListener('load',()=>{if(!dlg.open)Auto56.show(panel,'',location.search==='?saf=64'?64:location.search==='?saf=63')},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?istanbul=54','?istanbul=55','?kapsam=54'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)(location.search.startsWith('?istanbul=')?Photos54:West54).show(panel)},{once:true});
 return {panel,scans,trust,form,reports,summary}
})();

;
/* footprint66.js */
// The dial is a north-up diagram centered on the selected record. Its scale is
// independent of map zoom. Never synthesize a footprint from an axis or a bbox.
const Footprint66=(()=>{
 const paths=new WeakMap();
 function parse(path){
  if(typeof path!=='string'||path.length>48000||!/^M[-0-9., ]+Z$/.test(path))return null;
  const pts=path.slice(1,-1).trim().split(/ +/).map(t=>t.split(',').map(x=>x===''?NaN:Number(x)));
  if(pts.length<3||pts.length>1600)return null;
  let radius=0,area=0;
  for(let i=0;i<pts.length;i++){
   const [x,y]=pts[i],b=pts[(i+1)%pts.length];
   if(pts[i].length!==2||!Number.isFinite(x)||!Number.isFinite(y))return null;
   radius=Math.max(radius,Math.hypot(x,y));area+=x*b[1]-y*b[0]
  }
  if(radius<1||radius>100||Math.abs(area)<1)return null;
  return {path,radius}
 }
 function model(p){
  if(p.aux||p.city||p.unknown||!p.outline||p.tags?.['tower:type']==='minaret')return null;
  const found=paths.get(p);
  if(found?.path===p.outline)return found.shape;
  const shape=parse(p.outline);paths.set(p,{path:p.outline,shape});return shape
 }
 function svg(shape,r){
  if(!shape)return '';
  const scale=(r*(r<85 ? .65 : .70)/shape.radius).toFixed(5);
  return '<g class="building66"><path vector-effect="non-scaling-stroke" transform="scale('+scale+')" d="'+shape.path+'" stroke-linejoin="round" fill="currentColor" fill-opacity=".165" stroke="currentColor" stroke-width="'+(r<85?1.55:2)+'"/></g>'
 }
 return {model,svg}
})();
if(typeof module==='object')module.exports=Footprint66;

;
/* routes67.js */
// Create the external route only on an explicit mode click.
const Routes67=(()=>{
 const languages=['tr','en','de','fr','zh-Hans','zh-Hant'];
 const t=(...a)=>a[languages.indexOf(Locale52.current)]||a[1];
 const title=()=>t('Yol tarifi','Directions','Route','Itinéraire','路线','路線');
 const nearest=()=>t('En yakın cami','Nearest mosque','Nächste Moschee','Mosquée la plus proche','最近的清真寺','最近的清真寺');
 const here=()=>t('Konumum','My location','Mein Standort','Ma position','我的位置','我的位置');
 const center=()=>t('Harita merkezi','Map center','Kartenmitte','Centre de la carte','地图中心','地圖中心');
 const modes=()=>[['walking',t('Yaya','Walk','Zu Fuß','À pied','步行','步行')],['driving',t('Araç','Drive','Auto','Voiture','驾车','駕車')],['transit',t('Toplu taşıma','Transit','ÖPNV','Transports','公共交通','公共交通')]];
 const point=p=>p&&Number.isFinite(p.lat)&&Math.abs(p.lat)<=90&&Number.isFinite(p.lng)&&Math.abs(p.lng)<=180;
 const available=p=>point(p)&&!p.city&&!p.duplicate20&&!['city','point','geonames'].includes(p.type)&&!['private','no','customers'].includes(p.tags?.access)&&!['yes','true'].includes(p.tags?.disused)&&p.tags?.demolished!=='yes'&&p.tags?.['tower:type']!=='minaret'&&!p.tags?.['disused:amenity']&&p.tags?.building!=='construction';
 function url(p,mode,origin){
  if(!point(p)||!['walking','driving','transit'].includes(mode)||origin&&!point(origin))throw Error('destination');
  const pair=v=>v.lat.toFixed(6)+','+v.lng.toFixed(6);
  const params=new URLSearchParams({api:1,destination:pair(p),travelmode:mode});
  if(origin)params.set('origin',pair(origin));
  return 'https://www.google.com/maps/dir/?'+params
 }
 function rank(start,all,radius,metric=metric6){
  const unique=new Set(),rows=[];
  for(const p of all){
   const k=p.type+':'+p.id;
   if(!available(p)||unique.has(k))continue;
   const {m}=metric(start,p);if(!(m>=0&&m<=radius))continue;
   unique.add(k);rows.push({m,p})
  }
  rows.sort((a,b)=>a.m-b.m);
  const result=[];
  for(const hit of rows){
   if(!result.some(v=>metric(v.p,hit.p).m<18))result.push(hit);
   if(result.length===3)break
  }
  return result
 }
 async function search(start,signal){
  if(!point(start)||Math.abs(start.lat)>85.05)throw Error('bounds');
  const [x,y]=xy5(start.lat,start.lng),isTR=start.lat>=35.6&&start.lat<=42.4&&start.lng>=25.4&&start.lng<=45.1;
  let partial=false,pack;
  const fetched=new Set(),extra=[];
  // A second catalogue holds metro records (e.g. central Paris). Startup
  // imports these asynchronously and the global cell index excludes them.
  const ready=async()=>{
   for(let i=0;i<60&&!globalReady8;i++){signal.throwIfAborted();await new Promise(done=>setTimeout(done,60))}
   if(!globalReady8||globalError8)partial=true
  };
  await Promise.all([ready(),isTR&&Turkey20.start().then(ok=>{if(!ok)partial=true}),Atlas45.prime().then(m=>pack=m).catch(()=>{partial=true})]);
  for(const radius of [2000,8000,25000]){
   signal.throwIfAborted();
   const span=radius*1.1/(2400*Math.cos(start.lat*Math.PI/180));
   const ids=new Set();
   for(const u of [x,...(x-span< -9506?[x+16384]:x+span>6878?[x-16384]:[])]){
    if(pack)for(const id of Geo30.wanted(pack,pack,u,y,span,span,true))ids.add(id);
    for(const id of Geo30.wanted(Packs30,Packs29,u,y,span,span,true))ids.add(id)
   }
   const files=[...ids].filter(id=>!fetched.has(id)&&!Geo30.loaded?.(id));
   if(files.length>16)partial=true;
   const queue=files.slice(0,16);
   async function next(){
    while(queue.length){
     signal.throwIfAborted();
     const id=queue.shift();fetched.add(id);
     try{
      const {records}=await Geo30.read(id,signal);
      for(const [o,d,cc,,flags45] of records){
       const pos=o.center||o;
       if(Math.abs(pos.lat-start.lat)>0.25)continue;
       if(!Number.isFinite(pos.lon))continue;
       extra.push({...parse5(o,d,cc),foreign:true,flags45})
      }
     }catch{partial=true}
    }
   }
   await Promise.all([next(),next(),next()]);signal.throwIfAborted();
   const rows=rank(start,area6(start,radius).map(r=>r.p).concat(extra),radius);
   if(rows.length||radius===25000)return {rows,partial}
  }
 }
 const routeButton=()=>el('route67',ic('route67',18)+'<span>'+title()+'</span>','route67',title());
 function open(find=false){
  const p=selectedPlace(),active=cardOpen&&available(p)&&!find;
  const middle={lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180};
  const host=Center33.panel(title(),'<div class="trip67"><div class="dest67"></div><div class="origin67"></div><div class="choices67" aria-live="polite"></div></div>');
  const dest=host.querySelector('.dest67'),choices=host.querySelector('.choices67'),origin=host.querySelector('.origin67');
  let ctrl;
  dlg.addEventListener('close',()=>{ctrl?.abort();host.replaceChildren()},{once:true});
  const L=Location76;
  const links=(to,from)=>{
   const hint=from?'<small>'+esc(from===middle?center():here())+' · '+range6(metric6(from,to).m)+' '+t('kuş uçuşu','straight line','Luftlinie','à vol d’oiseau','直线','直線')+'</small>':'';
   return hint+'<div class="modes67">'+modes().map(([k,name])=>'<button type="button" class="mode67" data-mode="'+k+'">'+ic(k,22)+'<span>'+name+'</span></button>').join('')+'</div><small>Google Maps ↗ · '+
   (from?t('Seçtiğin ulaşım türüyle başlangıç ve varış konumu paylaşılır.','Choosing a mode shares your start and destination.','Auswahl teilt Start und Ziel.','Le choix partage le départ et l’arrivée.','选择方式会分享起点和终点。','選擇方式會分享起點和終點。'):t('Başlangıç noktasını harita uygulaması belirler.','The maps app chooses the start.','Start in Maps wählen.','Départ choisi dans Maps.','地图应用选择起点。','地圖應用選擇起點。'))+'</small>'
  };
  function bind(node,to,from){
   node.querySelectorAll('[data-mode]').forEach(b=>b.onclick=()=>{
    if(from&&from!==middle&&from!==L.get()){
     b.closest('.modes67').parentElement.querySelector('small').textContent=L.error();
     return
    }
    const targetUrl=url(to,b.dataset.mode,from);
    window.open(targetUrl,'_blank','noopener,noreferrer');
    if(typeof metric80==='function')metric80('directions_request',{travel_mode:b.dataset.mode})
   })
  }
  const target=from=>{
   if(!active)return;
   dest.innerHTML='<b>'+esc(Locale52.label(p))+'</b><div class="start76"><button data-start="gps">'+ic('center',16)+here()+'</button><button data-start="map">'+ic('map',16)+center()+'</button></div><div role="status"></div>'+links(p,from);
   bind(dest,p,from);
   if(from&&from!==middle){
    const both=document.createElement('button');both.className='both78';
    both.innerHTML=ic('map',17)+t('Konumumu ve camiyi göster','Show me and the mosque','Standort und Moschee anzeigen','Voir ma position et la mosquée','显示我的位置和清真寺','顯示我的位置和清真寺');
    both.onclick=()=>L.both(from,p);dest.append(both)
   }
   const gps=dest.querySelector('[data-start="gps"]'),mapStart=dest.querySelector('[data-start="map"]'),status=dest.querySelector('[role="status"]');
   gps.setAttribute('aria-pressed',!!from&&from!==middle);
   mapStart.setAttribute('aria-pressed',from===middle);
   mapStart.onclick=()=>target(middle);
   gps.onclick=async()=>{
    gps.disabled=true;status.textContent=L.locating();
    try{
     const fix=await L.request();
     if(!gps.isConnected||!dlg.open||dest.hidden)return;
     L.save(fix);target(fix)
    }catch(e){
     if(!gps.isConnected||!dlg.open)return;
     target(null);dest.querySelector('[role="status"]').textContent=L.error(e)
    }
   }
  };
  target(L.get());
  origin.innerHTML='<h3>'+nearest()+'</h3><div><button class="primary">'+ic('center',17)+here()+'</button><button class="secondary">'+ic('map',17)+center()+'</button></div>';
  if(active){
   const details=document.createElement('details'),summary=document.createElement('summary');
   summary.textContent=nearest();origin.querySelector('h3').remove();
   origin.before(details);details.append(summary,origin,choices)
  }
  const buttons=origin.querySelectorAll('button');
  const locate=async gps=>{
   ctrl?.abort();ctrl=new AbortController();const signal=ctrl.signal;
   const current=()=>!signal.aborted&&host.isConnected&&dlg.open;
   dest.hidden=!active;buttons.forEach((b,i)=>b.setAttribute('aria-pressed',i===Number(!gps)));
   choices.textContent=t('Aranıyor…','Searching…','Suche…','Recherche…','搜索中…','搜尋中…');
   let start;
   try{
    const recent=gps&&L.get();
    start=gps?(recent||await L.request()):middle;
    if(!current())return;
    if(gps){if(!recent)L.save(start);target(start)}
    const local=rank(start,area6(start,2000).map(r=>r.p),2000);
    if(local.length){
     choices.innerHTML='<small>'+t('Yakındaki kayıtlar kontrol ediliyor…','Checking nearby places…','Suche in der Nähe…','Recherche à proximité…','正在核对附近地点…','正在核對附近地點…')+'</small>'+
      local.map(({p,m})=>'<div class="pending77"><span>'+esc(Locale52.label(p)||p.n)+'</span><b>'+range6(m)+'</b></div>').join('')
    }
    const {rows,partial}=await search(start,signal);
    if(!current())return;
    const draw=i=>{
     const heading=t('Kuş uçuşu','Straight line','Luftlinie','À vol d’oiseau','直线距离','直線距離');
     const coords=gps?here():center();
     choices.innerHTML='<small>'+heading+' · '+coords+(start.accuracy?' ±'+Math.round(start.accuracy)+' m':'')+'</small>'+
     (partial?'<p>'+t('Eksik veri · Yalnızca yüklenen kayıtlar','Partial data · Loaded places only','Unvollständige Daten','Données partielles','数据不完整','資料不完整')+'</p>':'')+
     (!rows.length?'<p>'+t('25 km içinde uygun kayıt bulunamadı.','No eligible result within 25 km.','Kein Treffer im Umkreis von 25 km.','Aucun résultat dans un rayon de 25 km.','25 公里内未找到结果。','25 公里內未找到結果。')+'</p>':
     rows.map(({m,p},j)=>'<button data-stop="'+j+'" aria-pressed="'+(j===i)+'"><span>'+esc(Locale52.label(p)||p.n)+'</span><b>'+(m<1000?Math.round(m)+' m':(m/1000).toLocaleString(Locale52.current,{maximumFractionDigits:1})+' km')+'</b></button>').join('')+links(rows[i].p,start));
     if(rows.length){
      const place=rows[i].p;
      bind(choices,place,start);
      const show=document.createElement('button');show.className='show77';
      show.innerHTML=ic('map',17)+L.show();choices.append(show);
      show.onclick=()=>{
       if(!current())return;
       const j=Turkey20.number(place),idx=j==null?add5(place):-1-j;
       if(j==null&&idx<0)return toast(L.error());
       if(orbitUI.active)orbitUI.flip(false);
       moveTo(idx)
      }
     }
     choices.querySelectorAll('[data-stop]').forEach(b=>b.onclick=()=>draw(+b.dataset.stop))
    };
    draw(0)
   }catch{
    if(!current())return;
    dest.hidden=!active;if(!start)target(L.get());
    choices.textContent=start?t('Arama tamamlanamadı. Tekrar dene.','Search failed. Try again.','Suche fehlgeschlagen.','Recherche interrompue.','搜索失败。','搜尋失敗。'):t('Konum alınamadı. Harita merkezini kullanabilirsin.','Location unavailable. Try map center.','Standort fehlt. Kartenmitte wählen.','Position indisponible. Essayez le centre de la carte.','无法定位，请用地图中心。','無法定位，請用地圖中心。')
   }
  };
  buttons[0].onclick=()=>locate(true);buttons[1].onclick=()=>locate(false);
  if(find)locate(true)
 }
 return {open,available,rank,url,title,nearest,routeButton}
})();
if(typeof module==='object')module.exports=Routes67;

;
/* holds67.js */
const Holds67={"held":["6fafb849ed2d39dfc09b288ac4347e475ec7f824","84f61a6f5d3f5701f8e8b5d4339162ea2d57eab2","d529ce5cc1964c6b600b54876c7a1441809e96cb","90a4b6c51f363c1ce2aa23526e74e9cd1b288c3d","55b06689e8dbf8b4e4997e7c1c899cbfd2946723","8547c8664e90983420b22aa6ece636cceb73596b","8f0b04c6ebcbecd47d1cdc013f7ae7e8c5fada43","6f65eb5873be7b6ed9c8e88ba6a83519ffd88d68","e71fe98178c41768db443b72e5a48d56ea655314","430600ab9ac40c5e4f818f2bac87e9a37c73f7fe","f3e177dc4cba2b8570b313bf471f92073a95cf49","49037476379a6734f80912bbbeff93372a482569","8915305b9760752e737e74c8e52592e17e5f0583","9e31ce92bac5e987bedbb11df660eaf67542f03b","fdecc4cf5b0e5d6d51c429c13b55c27e48971ad3","979a545ee959e71cb7ab785172b35b349d127859","1276ac0e81433bed3dea95fc6d856b2f6dc09866","8b37ca26a9538d418a4a417ad2625876077a5447","07d8abefa13681f49b6b1c71e064fc59e3b78330","0f2981669cc9760467d92791e4a9f52dc59ac4b6","90693f4e08c5f1017d8e57a640a2a1aa540dfd58","aaf5c67eada0d95f08fbab9c76aaf918a07caa83","d135f2eaae58bddf9c531c26ff9c774e210d1fb2","9ed35d4be4c1405f1d9fb3af32059ee73ed91dd4","bf3450e5651d14d1067a1d575aa332ba4d416b12","360387122d1ffced4d0683646ed91a2f6e069429","736dadd5f7737cf7e203e3b7ce2455f392613678","f7ea9999379993d1db49e903fe9d050827305a4a","5ebf9e4796f6372279220a4050ca7d66d556662d","9a686c93d734783a6e6013e0fb6086a43a36fba1","7ab31b1e9e7c7bff0126c94135eaaced70aebf3c","a9eca2c01ccf4c7aabf3ca45479f8eec0aa90f8a","2e4a653ec68c06fa29872316a7055e6312962ac1","cce8a26c6ae1b0ff6b2d6ebb1080ec18f1893453","495cad9cadcf9c951636166d5a961262afcb6ac0","fcf9b65eb8be8068916acc6ba6136e3dca1f8505","dd1138fc3a0f4e73791912d7aefde8e9abb7d90f","8f48b79997e02424b359bd610d9af09ed6d72a11","19fffd1d626e003a89641e3e689c55b457db9f57","9da974f420c86fa271581382b7ca173680810b3e","114eba64e1d8d5a4f1c251a588b73b3ae8b6122e","3af6be80c967a55ec1aab04171990ec35fba32d1","9d330ffb98d3f25320c97d333a106166e4458297","df2697a84ede0bc4077d7dbeeb191c21d8739c0a","1f5bd5d4a58b43b1ab362aef5f7f8daa17db6bd4","15c4d6c999911703de3b139aff075b8884b73a19","74c0f9b882020f171bd8bece3af6bf9ee7b2da5e","a031dfa21517462d7fe29c2f38a20e9909efb25f","dfd83890b2585c93990d8bb272084bac5735ffc8","fb73b2f2ff08a08b6e0af398558cc26f28298ad3","588fc98b6f2212d923adf0960a75d4611c4e5434","59c8c2bf01aa0617e393adb6f45b9a9153263fa9","d5e8e721b1eb5d0dd7d30178c97384d16e904c8c","7c38665d228617fab0ac224502ca97f12a0f56a1","d2a92452c31456c9bff42cdfb41d1848bd998567","5a3ad06c2016f9c24e3f34a671b01543ccc2b454","6d30b9020a1b4eb4e46e0d47e374c3402b872748","4d1b3110fc7ce257e158153276c459a9e08258fb","a9d1650b1534610efe75d2ff6139c3157cb7a3b7","0c7479d6bee3e61fd34f4b7787ee08aafcfe82ab","e91f8baeb6c5c8c36dea47e4f264d8595571d23b","5879e7018c047a56acf8fc9221f961f2af04059c","71f89dc91b09ed8fcc5ee9427e393b4d96438c7b","1751983ccf73f8ea39c3d00d1329d105f53d8769","fe9f832f921211d499cce8cd1fa5707967b85cd1","fddf00224ff84f69e1f9ed5aefca4fb773b0b4d1","e8a7304ab918d4d82369af23145cbab3940b3655","80aee05dc0a5d6d560bae5cb3cb2053fda1d5a38","e2ea94f5b93cb95e540fbd5bbd06859c64de3810","0ac7503aaae4fc1c293ae6f020130c16383fee1c","9ce6d0a726abb7a208725181802ed119e3bce0a1","ec2e128231d1f97671530afff354e424b52c64f3","0f11246aae21b8df106dcab56b6ac4524b9e42d4","a8bbe643410c598ba95ccb178a446de61a91c172","1b7a06f17cd9f4b449d43d15e3f895343c39386b","14cd9fad01f9e1f895188461f5a2f8c6f2ab5916","5f29006b5be10a7b2dcb0a4775a0139ee2e57734","0b9458ecc9c8315f0bc68c26ffe845878822c502","ce29ded90f41f4b005c14dbd5cf9e7fa80b7c700","046e92366ee519fcdcaf911791cf34e519fda49c","eba7c44af6bdfeb8030ec641bc3e98861f6bf0f0","ec843dec4d71b52585c1c26386b7dcad035ad908","645380ec5c38e9edd0a41f5a02fe904ef76f5fa4","be3b49fcc6c9c6bfda1911a78b50d289dc920a4e","3ed1ef3e92ac93cbc8baab006f25b30e10a0d6f8","1deaf00082e15f6ae6e8563920f595b4b8322835","80ceb86e01d313543c91f25624af0f797c01f2be","c07d81346394bb93af459bc9d424047e85ad9216","c93b1ac6e1822746cff8ebaf34f6d134f4eea81e","3193391cefff7d036866ae68f5a8024bbf12dea5","5cbbe37b4ea0102f5a110fd91d074c3fb0c31776","13d02b8f6bdb0c44932152d20808ef9893f2ab3f","a05d6a337152b0e288ad2f86232180c746fa36c3","c85ba8de4cbce934e2d254792dcab07935600f46","2d1d57b13cd9984b311c5f5121a792d9fc583006","189239b17b68022a41336f781ed7adb73935abc7","d5c3adb732e36c8c31151b2509b52a84246bf65c","7e2364e7d3e85c62777908d98160691ae71d689e","e23d33d0365d6caaa6ea4446fc9134a28c34ef86","f8fffb93371cd175fa28e3e18df25bea7a9d7b36","bba13f207d14721d5330a565ed5503df427e3467","f78401e9570ef8bfe4229bce5a9b08d6a27b9bf2","4495356d201651d57367abc1cdf6e185a6eb225b","f8e8c2231f2010433a239052c70e005585d90151","27d742145a4beecf056b9e4089c6fee4b228e09e","ef0326a726dd3a6606c4274c96ddd5a0c7aeaf81","55f9e224d236f0e71c6853e6ca4648b8607242c1","0b3d4f084cb0f1bf53b54604eb314226b93abe76","69e825a9b41f5829696074b43ee9f2be00448571","bb129f4fdda6b070eee2a2e4dceffbdc6411d11a","91002f1cdb49e290f92ed48ec44e28ea0eed7123","b6c00a4715989f6e264d2112f2a68c313e44cb7a","e732243290cd00b3c56f89c2a2300a40e1ddbfc2","818cfbc1a9c1739396dd464dff8001a6c50ac87e","0c988249e7b4d2f688efbd9d7aceb9e03c4018e2","05842c782143d113be90083f5b689308e3936155","6cc6f221ddc313e3f107c7189e5fe30ffa7de0d9","24329038e64bf63ab93a02a583b728a41481b6c0","e1ed5b39ee604119da96a4dd142fb4fea365dfcd","41624a14e982bef693d5fbf4c0a500b0cd604d94","03837ccc724645fb330861b3da66671fb350da74","e05d7ee3685212df894dedb74b33879ba956a048","5ed29b5d96eacfd932d88d3f52f019deca38c4c9","867ba9c2ce7b2be5f31f541855bb1454765a2059","2d3bb08e00a46bff260d61ce812a35d70e267449","6c48c76d6bfef28e5b34073edf5db9fe9b027631","ee77987b1c94e299166b71e6352c3305aada82e8","2c139a83883433eb3e18def1172a20723d6b6870","a9c82809577ee702ba1f7d565ac682f11fb958d4","de2e49641cb795d7f18b8b07444024ff085ac4d5","a68c577e23e71412458536c56396b329a96afd53","0f3cec8ee97c8c2ae06d59fd6418efeda05ff2f5","19449099c77ceac5fd3362a03f37efa32444d8b2","3fe988e77f99923b1b664fe836c9a9bed52ac136","2a55f8cca65973f7f6e8e57a41f9eba50af1d93a","0020b07a64339e4c9bf674b96340d03542c0c394","11a445c3ada18ec97f4243ae1ddb20f86ead1a21","ec9d98996ce4d045ee881a1d2de44b79d9271a08","c6affaa7d22d04f080bf9eda1b4d5394a7d86a36","c4108ae030b23e57a044bbb138196d52560bae5b","8eb44adc5e78448ebba0b918f6b5319039750201","f3c9e4c082829d18273b8e5cb354bc15001e05fc","fdc1c33333cbfb6830b5d030580f6bd065ab0d01","b248c7f789e452c8a8e0318efc5003ceb107b448","4dc8884763575248e97e1e71f34b8a9819839a7a","32e0859c8e88eeada0f473691d5591909f4e950b","38d14c294a61920129491d6a7ef7ee85391e1e8c","44f8fad3a8dae66db4746c4a5088d655f6640521","6ea9dc3cbc2a1614fe33905e76e6e55b72b52ead","586883eb897535ed45f581781f050193b263b6dc","e1cbbc3584cf0a18d49b97f82fce8460a90a6cfe","6c684edbd06b8caad85eca4743792522141d2f77","422ee36f7adf17845a349d7760d7ca21462a792d","4032403dadd6791e392b4c9589fbc2cac1e481b9","d35369ddf6401a4138867898899cc2a31336a8a2","8fd8956b8e5b5879bbaedd9b72636778abe921b9","4477f9f4e66005890d2451d8419e4f39acbecbdd","a8a6a2141bfe304b3eb3f8d61485d633858281c6","0756fc40e5562ab54ee344a8a820c01ae5310bc2","ae612731584d5b22b623155d22e54583021698d9","929fc60aff8ac7b030468f9c3bcd33d0a312fa59","66c009925da90a8a38f862a5dd0b2927c40e540d","49f986867116fd709e6ffd4aaafc1b3b367dd3a9","bf8bdce953d868784b509cd6071a8ee166b69e31","d60f1934c8f9391d21051f3ba38d73d1a0bdfbb5","369dd9e4944494be61e0e6ef3c8e8e209d973df6","88930b91a9faf7789f4a9dd8186caacf6d90db14","ff2e84932538977c89ac5abed7dff5cbff35ef57","c2bc995b06e02759d8b7040451f3208337a71497","fe6622f3d2e8f5c0cf73bebb99d1f1ffb3779820","92f94a17555f73554e5f13ff374be2311bc536df","9bd0e83c3e4a089246d1b3330c4b4076ce50a0f4","b8cfc26b08ae5cc5309e10c1c0fdd94455fd158d","557d21d5496489dfa25bbc3cdcbe9dd3da8266e1","cb0350440733586e62781af1139cc5847edeebe1","8ab7730c6430c3af93087e8273713af615f99e56","575010dc3722cd6801c460622c291e112c74034b","85afce8738f5cc0cbbd0c639ae1ade8f18058141","4f76048a57d9c3585a287b2b06b94fcd5cbe5a51","f1a6b8695e7a5a33a5eb0a4a5fe319946ffafd8c","435e2cd34bddce7cfb472be8bdce201edd5fe35e","f6b945400473a9b54fa6be67c0399ef2c69ea749","abd54d9d66037eaaee8ec8007142979279cc0017","0ca3e5614777d887bdca7acc5b56ee365b24b4ed","b861e817eeca127063c91fff9e2c2da996fba022","ffd15ba6091f0a59864bdc6402c25b61692b300f","5dce98bad5d064f48e0afc3fac7ec518abdb977d","9290ba0ad68c2e956e428e48e8fb06662bc1dcf3","9ae7947d9b5ddeec9a1d88fca55511fb33374301","a1e3f7decdadb762362a35d5df04e2d811a82292","ce4d79928eff3fdb592ec39e48e86c096f79ab5c","3f756934c1aaf926db3e9eca91ac56adf9209e2b","e84781220c3c839f1f553ad995e660acfde7fb17","3700a63488c8d69dabc2b13dfa215e74ced365ff","6504ac3ea113318f199173369703dcc3dbc6f11d","05cb74cf2c7d8d9924513652375e11522336b81f","21a06ae10e2918b6e42dd640d12dafda0ffddb61","ac37814b0536b84d3e45f52319db40b93be9b992","bc22ca7b355754f2b740e33dff878b54692393f9","0e13fca51f936e44369607e5db338fa5e5590cea","c150e15d4bd37b2c7690b4031727e7f6c8d7ef85","dc9dccb78391c4f7bb6a2a1df5fa1971ce4e98ac","abc5ae1e495df1b19b838b1ee845b72c47c0fd57","4effd087c4c7c41d90791d4bf4853197f6b52886","1871a0d31c58a746bdf93083b657f05af460413c","89166b71003db1d9081743e10594b1c087892ba2","3277e595575c48a6061de83c312153b3cbeb9248","cdb0590b1161afed477c9ebd32f6d9c54853370f","eb2b110ccd9233cc0d6e666fa050d8eb3d525763","612383b2a1e90896f2a359ef7d67cb106e4baba4","e585c11a7dca9a91b9104c1b69ef2e58b3d29a54","24294fb64d0a7b099eb6c0536b17bba5bff1838d","5bebfcf2de80f058c093a23ca37d1792305260ed","80e7cec468e754e8e9eea2748a6edbf7adbf6b1c","f23076afb72d2ec9b98058686b9b6909a330d7ac","53780053b811cd856260ffb5a95a1c61f23534e8","e4f24836c58d62d8307c79137e59236b4c424230","a2bde7a945d465b63c5391057834fc9f218ca019","31933ccc7d73417b4ef3f3041c630c172425eca8","8bd7b759908ba79021678f27ef9e9fc2f7a8a3c1","2d44c5fa27ccd3ccc95e77b11cd3216293d99efe","b9f5a91eb0705efd3ada9a57ae32715d962a1e80","370c729fd36bb5dcdffe798779f613974165904f","6641ac87691635f34655323ee0eead31214aff29","d183c378ee008b8c3d47afabd5b9fa834837c87f","73915ff98c43dc565940bc96905e7f99cd4c454b","f49fa649a08efc8b05dbf7d705b520aae082d2e7","09cf218d91ede91fe7bf6248eea5cd96bf3fba4e","c4bf38f70e6305e78815423ff5c2f3724d4c26fe","9e3d44a6e2e3ea1054b3d134d99a685ca19241d4","ad53be13a54d5529180be88f8405cf4dd5fdbbc9","504dfef200f94175539f3337e3b77ed86050d126","68ae9b57178b065b82d3cc6b196b13424bfbac22","b5ca7177b2badb962ea6958a260f2392ad2a12e3","2f9ca37232567260a44be44392e7d35bf7b31fac","d6c7e2d89d6663bb25e16e81474e2dd73d3c5746","0a0ec72d4562cf9f575d0ea0007f955d7733b26d","21a6258b7223dd2e844e723db0747c0a0b02b4de","7d9e5c4831d0bfa5a688650c8df1569c417ab51c","3bdabcce672e2f5e8d5495f9c89ae0fb2a660bc3","f6e09460e751c9b1014bb9a9a3296398d874d242","b7225d2f6cb5af8bddc4230fe5807698e72c0313","d6523e7dd31d7b9f9ff82a72923ddeca6bc66504","de56dd0a8aa6ddea3803305a7eed67345ff9b29a","fe3ca119e3a4d3c5929424049c5fa2ff633651c1","54671b26ebd49884d185498c8eb55edc797a2651","c8c0edeabdbd8ad32ffac5e74aa65e01c87e7081","42b80a2365fe961814a049bdc102ca3fa1d3bf5e","b889b0395d753ef006e4c348a4e6ac4396f93dce","927408d046f5ad731ec16bba978ab5c32a772505","7f332a9292e92eaf294a10288d8eb43eaf9cdd07","cfb14fed0c57806a98e5d14942d0727f3a81e43c","e6f30ff9faa7d08d1211ed8bc37b218103e83068","a8088a60b70a7f07a270896a7e2f4d9a1f3f6d11","e3ab14486e8ee397f5442a2d14cc3717ed66318e","95a7a95220c9be2ba0a4ee29488f7959b23f63e9","eb78dc92d11a07a62eb060bdb853096a1a278eae","c6f38064c04a57c5fea5f3e74e0392e9e23d0fb0","29d05f63d83afaa775f7f2470e1db61ec5c7c34a","bb416f782329726adec210eea44583acb10d4f14","b6fbcb88b836fe1071f71be4cf522e963835f73b","dd777259b5e3f6e7e21cc0a201f29eea2a8fe198","df7e20cecbe25587d91c4811a28b7cb49df85c58","f5eac84442c77b00b8a3862839e636da740ea26b","20f9c974c2daaa73d7ae53821d72af9d7b47aea4","78fb47d2ac55ae1018448f570a12c0e7d4a89fa8","006993cbd3a00af32e6572e9cc066045c9bd1ad8","16b27061d80628e1771a9a8bd9aa16ff6c3b8f03","d1cd664557fa84d04736f751cacd19e9474632b5","c5fedc341ec37b77659e5548ff0d79b4990c5193","8760df8e6a7b4689ea2d644ed87fb611e3fa2c19","92896fd8f4b7448631ba9f70f357d439d03b68bb","2539fae0616d3bcefcf009fefac89fb626ab0e84","4dffc9ca93b66543eccefe734f34debb67a7de96","815737e9c913959da18c32b2c9da0c1d3e3d51b3","40434f2b8b09d5afe6047130cf28a2b5762a66b0","7a37a8cc0a29615773214c83a5cd44e753f670c5","0f37d09aa5c00c7774cf35cf4a94e3b44c69382f","54c4d1ef2cc60c17861ec84c354ab5433bc09bd2","54b2bcff05a86511967f455d998e29fbf46dc59b","342275ddd6d0e87df6f294bf54b9ecdfdcd5fdfc","31bb988409113e379666c95653285c1848f4e5bb","4894bf0f99e8d18c8da9944da517ce8ea8f0a923","f862c1285d9dbb681f22d68a206bbb0351619a11","504d24ebab0e76d7861a2d3a2814b03b1d4e7429","6ff15cca117f802ac95954dc30b5baa5380d57e4","a4f9c6d3ff09c3b348f780ee5cb2d5ff791bfab5","bbfc2acd876ccb32cf2f4d2449d9ea67f4053869","ecf0509148e926ce886c9f35efc7ba465e98a4db","228ed139605b0ac2eeafa8bd8a2d1c62f9bf5cde","7f06f16893cac0ccae8551b6825a65a46556cc00","f7cea8226c55b14e0440384ea7b7fb84d5ba7ce4","a24da2f969074a08058492e0cd8d6e00111b6d2e","976656decb2616bec29a8966556c8efe534f2b96","3a7bf51459fa8151d951001475dcf0cc56fbab21","6648c855885c787d45d72146dd120928bfcd71b9","982650d21009b1e7a22d63f25aeb0e8e4f7f2da0","f7dfc4b2189d1ba4c01b9c96c3270863f0bfb453","606899251436643322d7e07521f75d0b7053bfb5","9a6e30f766105d67330586e5d078cc31893615b5","d4530404179aa733bcae8ebee2dff0d93ccf9210","0c279a801c04169bc6525cd8fa150312dc367c52","f18096d3d4e5bdca137ed1110a023bff57842955","cab203fa216fbdbd2c0bfb346128eb309aa23e81","0feaf9af97ab613d7808e5bac21d1d90cea95c57","ced11e4e66832332eb929b3394d023fa887f351f","38afde85bf847e40e72ff64607000ee67eaa7bf5","987d3438d3962b8aba82dd04b756cc979d6d0000","daf1519e2c7abf271024e6ae7a8162027a8a9ae4","1d5fc787957a23ec7a029b2c35f93b597df8ce75","bf97c14c083fa4083f9c538df5bcb13743a5c6cc","9ef6009b26af72137ec0034e289ac8f2ffcb8e06","c3f4c142ca05f79e39775f2e4c1668f3329188f6","bf117394a6669ded342c282b17248e476a264ead","0d2d2c6fcb1e4864defdb94050816d3252b990dd","722e1c525b7e44e3d71ef0e56299a108d33d3850","c3663d8ce5560df26880a40dfe3162d597f7dabf","81ed2cbaf38b5a32cbd45bcb4c1e7cf70bc69eee","896de0463f3c0c8af0c26ffa981e495c8b1e175c"],"sites":["way:173084601","way:490743943","way:167912773","way:292118370","way:292118455","way:387221846","node:3217569206","way:152815646","relation:8161896","node:1789652385","way:426596865","relation:17670812","node:5670901132","way:1125838773","way:422672141","way:488845415","way:875558497","way:330787764","node:519029537","way:110239766"],"allow":[]};
if(typeof module==="object")module.exports=Holds67;

;
/* profile69.js */
// Public profiles use source links and freely licensed images.
const Profile69=(()=>{
 const places=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const inventory='https://kulturenvanteri.com/asset/cubuklu-merkez-halil-aga-cami';
 const pins={
  'way:689588138':{
   lat:41.1067756,lng:29.0821493,qid:'Q127418205',district:'Beykoz',neighborhood:'Çubuklu',
   address:'Mektep Sokak No. 8',alias:'Çubuklu Merkez Halil Ağa Camii',culture:'Osmanlı',
   links:[[inventory,'Kültür Envanteri'],['https://camiler.org/istanbul/beykoz/cubuklu-halilaga-cami','Camiler.org']],

  },
  'way:397794442':{
   lat:41.121786,lng:29.069190,district:'Sarıyer',neighborhood:'Yeniköy',address:'Dirhem Sokak No. 1',
   alias:'Yeniköy Çarşı Merkez Cami',
   gallery:'https://yandex.com.tr/maps/org/yenikoy_carsi_merkez_cami/44109883562/gallery/',
   links:[['https://yandex.com.tr/maps/org/yenikoy_carsi_merkez_cami/44109883562/','Yandex Maps'],['https://www.menu-tr.com/istanbul/sariyer/cami/yenikoy-carsi-merkez-camii','Menu-TR']],

  }
 };
 function known(p){
  const o=pins[p.type+':'+p.id];
  if(!o||p.city||['private','no'].includes(p.tags?.access)||o.qid&&p.tags?.wikidata&&p.tags.wikidata!==o.qid)return;
  if(Math.hypot((p.lat-o.lat)*111200,(p.lng-o.lng)*84000)<=32)return o
 }
 function preview(){return undefined}
 function position(o){
  const m=o.meta||crops19[o.img];
  if(!m)return '50% 50%';
  const {x,y}=Framing19.fit(m,2.05);return (100*x).toFixed(1)+'% '+(100*y).toFixed(1)+'%'
 }
 const credit=o=>o?.provider69?'<span class="by69">'+esc(o.by)+' · '+esc(o.provider69)+'</span>':'';
 function sources(p,r){
  const a=known(p),links=[...(a?.links||[])];
  if(r?.ke69&&!links.some(([u])=>u===r.ke69.url))links.push([r.ke69.url,'Kültür Envanteri']);
  else if(r?.keId69&&!a?.culture&&!r.ke69)links.push(['https://kulturenvanteri.com/?p='+r.keId69,'Kültür Envanteri']);
  if(r?.flickr69&&p.photos?.[0]?.img===r.flickr69.img)links.push([r.flickr69.url,'Openverse · Flickr']);
  if(a?.gallery)links.push([a.gallery,T('İç mekan fotoğrafları · Yandex','Interior photos · Yandex')]);
  const find74=Lookup74.search(p,r);
  if(find74&&!p.photos?.length){
   if(!a?.gallery)links.push([find74.yandex,'Yandex Maps']);
   links.push([find74.google,'Google Maps'])
  }
  const anchors=links.map(([url,name])=>link(url,esc(name)+' ↗')).join('');
  const rights=(r?.ke69||a?.culture)?link('https://creativecommons.org/licenses/by-sa/4.0/','KE · CC BY-SA 4.0'):'';
  const title=find74?.query||'';
  const q=encodeURIComponent(title);
  const external=find74&&!p.photos?.length?
   '<div class="refs69"><b>'+T('Görsel ara','Find photos')+'</b>'+
   link('https://www.google.com/search?tbm=isch&q='+q,'Google ↗')+
   link('https://yandex.com.tr/gorsel/search?text='+q,'Yandex ↗')+
   link('https://www.google.com/search?tbm=isch&q=site%3Ainstagram.com%20'+q,'Instagram ↗')+'</div>':'';
  return (anchors?'<div class="refs69">'+anchors+rights+'</div>':'')+external
 }
 // Local punctuation and generic religious suffixes cannot distinguish sites.
 function normalized(name){
  return places.fold(name||'').split(' ').filter(w=>!['camii','cami','camisi','mosque','mosquee','mescit','mescidi','masjid','moschee'].includes(w)).join(' ')
 }
 function nearby(m,entities,wdValues){
  const names=new Set(m.aliases.map(normalized).filter(x=>x.length>=4&&!/^(merkez|yeni|central|grand|isimsiz|unknown|unnamed)$/.test(x)));
  const hits=Object.values(entities||{}).filter(e=>{
   const pt=wdValues(e,'P625')[0];
   if(!pt||!Number.isFinite(pt.latitude)||!Number.isFinite(pt.longitude))return false;
   if(Math.hypot(pt.latitude-m.lat,(pt.longitude-m.lng)*Math.cos(m.lat*Math.PI/180))*111200>50)return false;
   if(!wdValues(e,'P31').some(t=>['Q32815'].includes(t.id)))return false;
   const ids=wdValues(e,'P10689');
   if(m.key.startsWith('way:')&&ids.length)return ids.some(v=>'way:'+v===m.key);
   return [...Object.values(e.labels||{}),...Object.values(e.aliases||{}).flat()].some(a=>names.has(normalized(a.value)))
  });
  return hits.length===1?hits[0]:null
 }
 // Require the same uncommon name and a matching city tag before showing a
 // Flickr candidate. Plain name matches stay as profile links only.
 function flickr(v,m){
  const title=places.fold(v.title||''),city=places.fold(m.city||'');
  if(!m.city||city.length<4||!v.tags?.some(x=>places.fold(x.name||'')===city)||normalized(title).length<6||!m.aliases.some(n=>places.fold(n)===title))return;
  if(!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee/.test(title)||/interior|inside|salon|mihrap|mihrab|carpet|detail|avlu|ic mekan/.test(title))return;
  if(!/^https:\/\/live\.staticflickr\.com\/\d+\/\d+_[\w-]+\.jpe?g$/i.test(v.url)||!/^https:\/\/creativecommons\.org\/(licenses\/by(-sa)?|publicdomain\/zero)\/[1-4]\.0\/?$/.test(v.license_url))return;
  if(!Number.isInteger(v.width)||!Number.isInteger(v.height)||v.width<640||v.height<380||v.width/v.height<1||v.width/v.height>2.6)return;
  return {provider69:'Openverse · Flickr',by:String(v.creator).slice(0,80),license:v.license.toUpperCase()+' '+v.license_version,link:v.license_url,
   title:String(v.title).slice(0,120),img:v.url,url:v.foreign_landing_url,meta:{x:.5,y:.48,w:v.width,h:v.height,quality:.65},facade65:true,candidate69:true}
 }
 return {known,preview,position,credit,sources,normalized,nearby,flickr}
})();
if(typeof module==='object')module.exports=Profile69;

;
/* photo73.js */
// Shared by the bounded survey and interactive lookup. No direction inference.
const Photo73=(()=>{
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const fold=s=>P.fold(s||'');
 const mosque=/\b(?:cami[i]?|camisi|mosques?|moschee|mosquee|mesci[td]i?|masjid|musalla)\b|مسجد|清真寺/;
 const detail=/\b(?:interior|inside|inneres|interno|innenansicht|innenraum|interieur|ic|ici|icinden|cemetery|mezar\w*|hazire\w*|sadirvan\w*|cesme\w*|gate|door|kapi\w*|ablution|abdest|carpet|sign|plaque|map|vitray|kitabe\w*|minaret\w*|minare\w*|turbesi|dome|kubbe\w*|tile|window|view from|fountain|courtyard|mihrap|mihrab|tomb|plan|aerial|sketch|entrance|panorama|museum|detay|detail|clock|ceiling|wall|inscription|prayer|tavan|kalemisi|avlu\w*|sokak|vakfiye|street|grave|banyosu|muvakkithane\w*|restoration|construction|cizim|tramvay|mezarligi)\b/;
 const weak=new Set('the der die das la de of al el central grand merkez buyuk yeni old yeni sehit sultan fatih ulu eski bey ana carsı carsi isimsiz unknown unnamed mosque turkiye istanbul turkey hazreti hz mahalle mahallesi pasa hoca haci aga mevkii koy koyu'.split(' '));
 function terms(s){
  return fold(s).replace(/\b(pasha|pascha)\b/g,'pasa').replace(/\bmehmed\b/g,'mehmet').replace(/\bahmed\b/g,'ahmet')
   .replace(/\b(?:mosques?|camii?|camisi|moschee|mesci[td]i?|masjid|mosquee|musalla|mahallesi|serifi|merkez|m[.]?h|the|of)\b/g,' ')
   .split(/ +/).filter(Boolean)
 }
 const core=s=>terms(s).join('');
 function distinctive(n){return n.some(t=>!weak.has(t)&&t.length>=4&&!/^\d+$/.test(t))}
 function identity(name,title){
  const a=terms(name),b=terms(title);
  if(!distinctive(a)||!a.length)return 0;
  if(a.join('')===b.join(''))return 4;
  // Permit joined or separated words, never a partial match inside another name.
  for(let i=0;i<b.length;i++){
   let word='';
   for(let j=i;j<Math.min(i+a.length+3,b.length);j++){
    word+=b[j];if(word===a.join(''))return 3
   }
  }
  const tokens=a.filter(t=>!weak.has(t)&&t.length>=4);
  return tokens.length>=2&&tokens.every(t=>b.includes(t))?1:0
 }
 function distance(p,g){
  if(!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||!Number.isFinite(g?.lat)||!Number.isFinite(g.lon))return Infinity;
  return 111200*Math.hypot(p.lat-g.lat,(p.lng-g.lon)*Math.cos(p.lat*Math.PI/180))
 }
 function score(m,page,review=false){
  if(page.ns!==6||!/^File:.{1,215}\.(?:jpeg|jpg|png|webp)$/i.test(page.title))return 0;
  const title=fold(page.title.replace(/^File:|\.[^.]+$/g,''));
  if(!mosque.test(title)||detail.test(title))return 0;
  const d=distance(m,page.coordinates?.[0]);
  if(d>(review?145:85))return 0;
  // Preserve qualifiers that separate two nearby places sharing a district name.
  if(!review){
   const qualifiers=/\b(?:eski|yeni|kucuk|buyuk|merkez|carsi)\b/g;
   const a=fold(m.name).match(qualifiers)||[],b=title.match(qualifiers)||[];
   if(b.some(t=>!a.includes(t))||a.some(t=>t!=='merkez'&&!b.includes(t)))return 0
  }
  const level=Math.max(0,...[m.name,...(m.aliases||[])].filter(n=>typeof n==='string'&&n.length<=110).map(n=>identity(n,title)));
  if(!level||level<3&&(!review||d>50))return 0;
  return level*20+Math.max(0,24-d*.28)+(/\b(?:exterior|facade|dis cephe|disaridan)\b/.test(title)?7:0)
 }
 function rank(m,page,convert,review=false){
  const s=score(m,page,review);if(!s)return;
  const o=convert(m,page,'exterior');
  if(o?.kind!=='exterior')return;
  const ratio=o.meta.w/o.meta.h;
  return {value:{...o,candidate69:true},score:s-10*Math.abs(Math.log(ratio/1.8))+Math.min(o.meta.w,1600)/400}
 }
 return {score,identity,core,distance,rank}
})();
if(typeof module==='object')module.exports=Photo73;

;
/* lookup74.js */
// Public photo links never become pixels or evidence. Search uses the selected
// building and its locality, never the visitor's position.
const Lookup74=(()=>{
 const M=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 const key=p=>p.type[0]+p.id;
 function record(p,s){
  const h=Fast70.valid(p,s),g=h?.gallery74;
  if(!g||g.key!==key(p)||!g.name||g.name!==M.core(p.n)||
     s.r?.tags?.name&&g.name!==M.core(s.r.tags.name)||
     M.distance(p,{lat:g.lat,lon:g.lng})>28||
     !/^https:\/\/yandex\.com\.tr\/maps\/org\/[a-z0-9_-]+\/\d{5,16}\/gallery\/$/.test(g.url))return;
  return g
 }
 function preview(){return undefined}
 function page(p,s){
  if(s?.auto&&!s.r?.mismatch&&Live67.eligible(p)&&!['private','no'].includes(s.r?.tags?.access)){
   const pin=Profile69.known(p);
   if(pin?.gallery)return pin.gallery;
   const ref=typeof Local71==='undefined'?null:Local71.match(p);
   if(ref&&!s.r?.tags?.wikidata)return ref.url+'gallery/'
  }
  const direct=record(p,s);
  if(direct)return direct.url;
  const h=Fast70.valid(p,s),k=h?.heritage74;
  if(k&&k.key===key(p)&&k.name===M.core(p.n)&&h.q&&h.k&&(!s.r?.keId69||s.r.keId69===h.k)&&/^[a-z0-9-]{1,160}$/.test(k.slug))
   return 'https://kulturenvanteri.com/asset/'+k.slug;
  return Fast70.source72(p,s)
 }
 function search(p,r){
  if(!Live67.eligible(p)||!p.n||!M.core(p.n)||r?.mismatch||['private','no'].includes(r?.tags?.access)||/^(unnamed|isimsiz|unknown)\b/i.test(p.n))return;
  const place=typeof Turkey20==='undefined'?null:Turkey20.region70(p);
  const area=place?.area||[p.tags?.['addr:city']||p.d,p.tags?.['addr:district']];
  const fields=[p.n,area[1],area[0],p.cc].filter(v=>typeof v==='string'&&v.trim());
  const query=[...new Set(fields)].join(' ').slice(0,180);
  return {query,google:'https://www.google.com/maps/search/?api=1&query='+encodeURIComponent(query),
   yandex:'https://yandex.com.tr/maps/?ll='+p.lng.toFixed(6)+'%2C'+p.lat.toFixed(6)+'&z=17&text='+encodeURIComponent(query)}
 }
 return {record,preview,page,search}
})();
if(typeof module==='object')module.exports=Lookup74;

;
/* local71.js */
// Site-specific links are separately reviewed. A photo or registry match never supplies a bearing.
const Local71=(()=>{
 const host='https://kulturenvanteri.com/asset/mihrisah-camii';
 const guide='https://uskudar.bel.tr/userfiles/files/%C4%B0STANBUL%20CAM%C4%B0LER%C4%B0%20C%C4%B0LT%201__compressed.pdf';
 const municipality='https://sariyer.bel.tr/ckuploads/ckfiles/CUMA%20NAMAZI%20KILINMAYACAK%20CAM%C4%B0LER%20L%C4%B0STES%C4%B0_55c6bb96-451b-4138-9785-9002fd00aa08%20%281%29.pdf?time=1590671719816#page=2';
 const m={"keys":["e2185357","w304049514"],"title":"Reşitpaşa Mihrişah Sultan Cami","lat":41.10336,"lng":29.046241,"url":"https://yandex.com.tr/maps/org/resitpasa_mihrisah_sultan_cami/73865000495/"};
 const byId={w304049514:m,e2185357:m};
 const alt={e39607:['way',397794442],e1854682:['way',689588138]};
 const key=p=>p.type[0]+p.id;
 const alias=k=>byId[k]?'Reşitpaşa Mihrişah Sultan Camii Reşit Paşa Camii':'';
 function match(p){
  const ref=byId[key(p)];
  if(!ref||!Live67.eligible(p)||p.tags?.wikidata||!['way','eren'].includes(p.type))return;
  const name=Profile69.normalized(p.n||p.tags?.name);
  if(name&&!['mihrisah','mihrisah sultan','resitpasa mihrisah sultan','resit pasa'].includes(name))return;
  if(Math.hypot((p.lat-ref.lat)*111200,(p.lng-ref.lng)*84000)<27)return ref
 }
 function preview(){return undefined}
 function extra(p,s){
  const h=Fast70.valid(p,s),m=match(p);
  if(!s?.auto||s.r?.mismatch||['private','no'].includes(s.r?.tags?.access))return {};
  return {area:h?.area,book:h?.book,site:m&&!s.r?.tags?.wikidata?m:null}
 }
 function notes(o){
  const a=[];
  if(o.site){
   a.push(link(o.site.url+'gallery/','Yandex Maps ↗'),link(host,'Kültür Envanteri · CC BY-SA 4.0 ↗'),link(municipality,T('Sarıyer Belediyesi · 39. kayıt','Sarıyer Municipality · #39')+' ↗'));
   a.push(link(guide+'#page=564',T('İstanbul Camileri I · s. 564','İstanbul Camileri I · p. 564')+' ↗'))
  }
  if(o.book)a.push(link(guide+'#page='+o.book.page,T('İ. H. Tanışık · İstanbul Camileri I · s. ','İ. H. Tanışık · İstanbul Camileri I · p. ')+o.book.page+' ↗'));
  if(o.area)a.push(link('https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k',T('Mahalle · erenfazlioglu','Neighborhood · erenfazlioglu')+' · Apache 2.0 ↗'));
  return a.length?'<div class="refs69 references71">'+a.join('')+'</div>':''
 }
 return {alias,match,preview,extra,notes}
})();
if(typeof module==='object')module.exports=Local71;

;
/* fast70.js */
const Cards75=["istanbul75-ecb3f8b0bff49b76.json","istanbul75-9574817912ecb06e.json","istanbul75-ae750e53f9e7f052.json","istanbul75-afe30da60dbeb344.json","istanbul75-30ff1b24a1da86a3.json","istanbul75-d0cfa92f3ccaab61.json","istanbul75-be50ad6f0c49cd5c.json","istanbul75-63b4c9d404b14eca.json","istanbul75-c704a96a09e989f4.json","istanbul75-e37305a1a9d44114.json","istanbul75-0058f9916565b007.json","istanbul75-4f7ef6fe70ecc32e.json","istanbul75-2f82d9b3814b6c32.json","istanbul75-190a2da4e1fc2801.json","istanbul75-6e98823d20e4da6b.json","istanbul75-52bcfb87719f13fe.json"];
// Only fetch on selection. Cache compact metadata, never photo bytes or directions.
const Fast70=(()=>{
 const photoTools=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 const pending=new Map();
 const key=p=>p.type[0]+p.id;
 function valid(p,s){
  const h=s?.hint,r=s?.r;
  if(!s?.auto||!h||r?.mismatch||!Live67.eligible(p)||['no','private'].includes(r?.tags?.access))return;
  if(h.q&&[p.tags?.wikidata,r?.tags?.wikidata].some(q=>q&&h.q!==q))return;
  if(h.match&&Profile69.normalized(p.n)!==h.match)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=45)return h
 }
 function fetchIndex(file){
  if(!pending.has(file))pending.set(file,fetch(file+'?v=80',{signal:AbortSignal.timeout(5500)}).then(r=>{
   if(!r.ok)throw Error('unavailable');
   return r.json()
  }).then(data=>{
   if(!data||typeof data!=='object'||Array.isArray(data)||!Object.keys(data).length)throw Error('invalid index');
   return data
  }).catch(()=>{pending.delete(file);return {}}));
  return pending.get(file)
 }
 async function load(p,partial){
  if(!Live67.eligible(p)||p.lat<40.75||p.lat>41.65||p.lng<27.8||p.lng>30.1)return;
  const id=key(p);
  // A missing or corrupt shard falls back to the original two indexes.
  if(typeof Cards75!=='undefined'&&Number.isSafeInteger(+p.id)){
   const name=Cards75[Number(p.id)%Cards75.length];
   const group=await fetchIndex(name);
   if(pending.has(name))return group[id]
  }
  const [base,local]=await Promise.all([fetchIndex('istanbul70.json').then(data=>{
   if(data[id])partial?.(data[id]);
   return data[id]
  }),fetchIndex('istanbul71.json').then(data=>data[id])]);
  if(!local)return base;
  if(base&&(local.x!==base.x||local.y!==base.y))return base;
  return {...base,...local}
 }
 // An alias can reuse a reviewed exterior only. Never inherit other facts.
 function cover72(p,s){
  const h=valid(p,s),m=h?.cover72;
  if(!m||!m.name||Profile69.normalized(p.n)!==m.name)return;
  if(m.q&&[p.tags?.wikidata,s.r?.tags?.wikidata].some(q=>q&&q!==m.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)>35)return;
  return m
 }
 function cover73(p,s){
  // A rejected Wikidata entity has no authority over an independently
  // reviewed local image. Keep all entity-derived details quarantined.
  let h=valid(p,s);
  const r=s?.r;
  if(!h&&r?.entityMismatch73&&r.mismatch&&s.hint?.cover73?.record===key(p)&&
     (!r.tags?.name||photoTools.core(r.tags.name)===photoTools.core(p.n))&&
     (!p.tags?.wikidata||!r.tags?.wikidata||p.tags.wikidata===r.tags.wikidata))
   h=valid(p,{...s,r:{...r,mismatch:false}});
  const m=h?.cover73;
  if(!m||m.record!==key(p)||!m.name||photoTools.core(p.n)!==m.name)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)>32)return;
  return m
 }
 function source72(p,s){
  const h=valid(p,s);
  const live=s?.r?.ke69;
  if(live?.gallery72&&s.auto&&!s.r.mismatch&&Live67.eligible(p)&&
    !['private','no'].includes(s.r.tags?.access)&&live.qid===s.r.tags?.wikidata&&live.ref===s.r.keId69&&
    (!p.tags?.wikidata||p.tags.wikidata===live.qid)&&
    Math.hypot((p.lat-live.lat)*111200,(p.lng-live.lng)*84000)<=55&&
    /^https:\/\/kulturenvanteri\.com\/asset\/[a-z0-9-]+\/?$/.test(live.url))return live.url.replace(/\/$/,'');
  if(!h?.source72&&h?.guide73&&/^\/istanbul\/[a-z-]+\/[a-z0-9-]{2,125}$/.test(h.guide73)&&
    h.guideName73===photoTools.core(p.n)&&Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=25)
   return 'https://camiler.org'+h.guide73;
  if(!h?.source72||!/^[a-z0-9-]{1,160}$/.test(h.source72)||!h.q||!h.k)return;
  if(s.r?.keId69&&s.r.keId69!==h.k)return;
  return 'https://kulturenvanteri.com/asset/'+h.source72
 }
 function credit(){
  const title=({tr:'Geliştiren',de:'Entwicklung',fr:'Développement','zh-Hans':'开发者','zh-Hant':'開發者'})[Locale52.current]||'Developed by';
  return '<a class="creator70" href="https://guzingoksu.com/?utm_source=qible&amp;utm_medium=referral&amp;utm_campaign=koklere_donus&amp;utm_content=about" data-editorial79="about" rel="noopener noreferrer" target="_blank"><img src="qible.svg?v=71" width="34" height="34" alt=""><span><small>'+title+'</small><strong>Güzin Göksu</strong></span><span>Köklere Dönüş</span></a><a class="guideLink79" href="'+(Locale52.current==='tr'?'/rehber/':'/en/guide/')+'">'+T('İstanbul camileri ve kıble açıları','Istanbul mosque guide')+'</a>'
 }
 return {load,valid,credit,cover72,cover73,source72}
})();
if(typeof module==='object')module.exports=Fast70;

;
/* live67.js */
// Resolve one public building at a time. Source coordinates are never device coordinates.
const Live67=(()=>{
 const E=typeof Evidence9==='undefined'?require('./evidence9.js'):Evidence9;
 const D=typeof Discovery12==='undefined'?require('./discovery12.js'):Discovery12;
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const profile=typeof Profile69==='undefined'?require('./profile69.js'):Profile69;
 const photos=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 // Back off only the host that signaled a limit. Other sources remain usable.
 const cooldown=new Map();
 const rules=typeof Holds67==='undefined'?require('./holds67.js'):Holds67;
 // Rejected V66 covers: indoor view, hidden facade, unclear building and name conflict.
 const rejectedCovers=new Set([
  // V73 rejected as covers only. Interior evidence is independent.
  'c9c47fe4dc61f4e8cc5a2917aaf7c196618debee',
  'b5af505ec807b704805f7a34d0af1e06389442bc',
  '380e5e3ef137fca150789822644a9914897ed97d',
  'e3fead5ff7bc85e1638d5ea4a4f123b087cbc45f',
  'c0911f60c9bfac4dabe792ba4c878a9f0e6a19fd',
  'be7510de9df96fc7c9e88cc82d3f152f43ff42bc',
  'ced1626bd2ca56828780af8c9848283849c6cd57',
  'e1da793f70da99157f8eeb14769f896622859535',
  'c7bdf0bd7abb3f6a63ae914a0289dabc9f28ceaf',
  '025682105dbde038614276cd041ff50fc699b423',
  'c919a59a8de55417d416fb773a39be218ac0d380',
  '9f6d0dac564e38dc54a00b3737828c53c9825b4e',
  '6641b11fb8796cdb2ed70d6865a114942e4fcb41',
  '3ba8979347cdb9c8206ee8a6182f53e48d327064',
  '394a2ae2db8d42a663e2728829599852bc9699cf',
  'f349cd94641b9ed5557a768e94421f3fd45aa58b',
  'c190e57416e254eb3efaeb171095104a6644b4e0',
  'f3c5c1fbf1a496685d47d08da5e3b817971b0edd',
  '376c1bcc6a82e1a2bea8a6fb4e76d0d6b2f48cdc',
  '0564dee63b7522fec9f0016e37f50d84cff5a9fc',
  'c9fd5a50688c23af21843b142d4de1df99512004',
  'af27012cf96f637f4218827f6a193244f90dfcf8',
  'c911329eb96a97a0448c7b2c23f2100b2208d281',
  '2551949a9a58bd8d10582c259990827ba11e75df',
  '67641f6702c7c01c298f954eb2c8c92a00e60e00',
  '1f7243e5b4e24cd9d8e46f54354fb53d34131325',
  '33a1c8ca7a5ba5e9ecc120a85523d93a463e2074',
  '6fb9d28d144cdfa4d30b500ef53f8c9d08f0852d',
  '63b2ec3e07361dacf23637457174a8b84cc0f050',
  'e00dff7e5b16ced6122b2ef1fdf42dc899cbe7d7',
  '10e5aaede00e207133ddaea07b6a88f7d3bbb51b',
  '0c48fa712f6862dd0d2f236f4d0d340cae557e28',
  '082f2ba93182eba9c4ccaf4b3f8392c76127a51e',
  '84ba15a3861c9fbfff1736bee104a59c26a257fc',
  'c1da54b37a765732f7ebf9700c47a6470a7d4b08',
  '65164be8c8efb1d46b2683ed2649422acc9c6579',
  '4697678523d4211686d013345138e0db94440a2d',
  '2f0943d1fac4d0362772c1d6e0f514ae660d2490',
  '8c5a44b78d6c8ae42ac57db2616155a71293016f',
  '9c0ee67b1dc6741311e867d82a7f0f60284637c0',
  '0b326b5a2a76d6bfc464f5e0e6cfba4463989f24',
  '59d47c61175c7b2ab4d99a246789fd84475e50e6',
  'f8c96cdc2db754b98714ad8a8c7555e09a17b5dc',
  '640ca66c40d83624e06cd0bc32b41c042950a4c1',
  '08117ce2370a277c12c3fc1e22f2f9ebb9be8562',
  '72ce123fd25f80ca3a70940614b7a06545ab581d',
  'f6132cb7f0c0a0159252a97254eeec59285b2d41',
  'e3990e9523c40921a771053a65db808fdb2b411b',
  'f62682a0ddced7f1e515febc815a1a8c9d633baa',
  'c319340160c0a00ee8fc72d66fa768f163266222',
  '08aef4bd4d65675ae3503b1c85b0a94fd8a3a3f4',
  '170fc918b5fa8232652ff58484431a14d4641180',
  '8f89ef2154deffdc696b8e688244c93e8b71ab77',
  '0c7285bfd0b81c22c0bddc52d1d4c25051478c7e',
  '1fdfa2b44d2b600ec65a7728bf7ab09f638cdb03',
  '51ce8f6462893a3fac9e22e4d1aacdc33f64354f',
  '167f55e4c42041aa481c859c5952208ed62cd12f',
  '8c829dc74b0980553819619eb0664fc2c4b03721',
  '00c880b1c79eda1040f9ab1a6ece7b8356ba1b6b',
  '683104e4367799801e78bc7466d062b6a98ac447',
  '11eab3aaadf02546d91d48bf7638ddae8b316e3b',
  'f36027ba5820d518b1fc8d1064c0a3c1553c3487',
  '078c61196ac37b515a14f2e3266a17cb5bf84d16',
  '85cf09aeb07cbb0e88283dbd03a46730ed5c86c2',
  'defdc8fd3643364c3aeeec688519aef867dc464b',
  '3bdbb2732116c1d689a1aa0970e32fac9a02853c',
  '6534df7141fd95d631dbc1e6e14db29b12b9b353',
  '629977595d60b4a045b5feae9f10fc72ea1058e3',
  'aa9ef9bf6f0082485d66d01f60d06f6c0900dde5',
  'c459bac7fdd403cd985e7560a95bf7b40a1ae8f5',
  '05ae3f05f2547aba2c9fde271d38b49c02cc5e90',
  '3e9139f4a12774932c4d61da42f46b48de9a8155',
  '9089047d7fc3591713f7717f08e225c94a66d90a',
  'c9a5ec301654e116f23d258bec06791fb4b85208',
  'a2dd46aa4e5b33682ece4573f361f41699a05473',
  '1c2f014dc1934ba7357f5e67c233a99be43ebadd',
  '38de4c08a5ff50b5c54565310ae756543e83b8a9',
  '29d390b9e202a45ef8d61760439961f730b5f74c',
  '065e664778ca10fa29852aacd042753e3e72c9f6',
  'bb6234c76cfe4e5b6d3c670a021b0ea1606ab16a',
  '727c84a3e771ec2572a39abb1eeba3798ffaf48e',
  'a42d7793d4199a1698a5b67c6dc20bdc82f88139',
  '53137e016a9cd56e975438ee1aad297208fc944d',
  '1279f859a0041d72b5de19e23001811755b0c247',
  '6aefd2806ecab1a911f8489d8c997569160c2114',
  '3f39f4dd32f6297e391b5322c7b1170c3b7b8f9e',
  '32611eb3c39ad7aecdd0f6bf53eb54e8d4f13bba',
  '96f1e86f710e97c563aa09783105ddc1309f5032',
  '141c8a26c7e2160e7e255b9d7c8ce46d6d3f0006',
  '89f5ccba54c93b09176f4825a77ae325059f5db8',
  'bc23aa4dd92f9285c4c355823b7ec8328bf50dcd',
  '1ecc0f44414628246ed8be2fa7b081f04cd47931',
  '185ed271c9cd49cc8c6a3f88531268ebf5380dcb',
  '0486d7e86cbca743223332dfd9eb107bac407269',
  '38a798c603891374887ae75d2e8a488fac1d0227',
  'a0fb3feb7663c6a106eb082d73bfc71209bc5559',
  'e18668234a71dc8084c1042919a398161f25cdc4',
  '9e91472a22d6af56cbbeb053a439d5b00433ce78',
  '2bdc2d446f21582fb1138b1100b9d82fae072485',
  '3d53f71000d42413113cc34638e04067bcead054',
  // V72 reviewed detail and interior photos. Only block use as covers.
  '531d15c7bd98105aaa8af993a6e1af32f61b65cd',
  '822e96a20df93dfc24fb8c7259e448f15caaf158',
  'c1289e415304bb2255bcfbf0c59480300eacb21a',
  '588fb525c9900a0ea96f4d1eb84e7855ad24c296',
  'd2690f3667a648527dfe7eb59f35c5d8b3ed31fe',
  '2c749bcbca2b6038f18149c60ccde353c25e956f',
  '9affd829f1d9dea3c73d2b58fe10d365328da877',
  '5f1190e41a3d42dfb1ef39c7f26f18023063dc00',
  '06a85e5d929d3270335befd1b69385876493809f',
  '4fadbd2564b1714b9674c06bc2b72dc8b7244af6',
  '3f4cd1c2ee2d086c4f20e38cfaa991325fe46504',
  '01b9d90c0aaa82f68962e675998e66c2e4ed152f',
  'ce613ca28aaf05d21d0e347cc1a8c2c2ac9144f3',
  '5e69610310af04caf74748d6169b39c6961db17f',
  'afaf922799dd399b5cb289933e9cd66b686b2225',
  '7b1f2000853ab60effdd076b0abc3dd5838839f1',
  'c8cc41cb0ca67e71a215e26f890410f30d84fbe1',
  'f9082007316915ec302c4ce4466d93da4876babd',
  '6daf829ca6bd41323bb25030596a6fad44b90069',
  '7bfcfd71619efda19ca7d49f9eaaf66bf9c95443',
  '423fb1d6dbd89fd517fc67cbbd3096b87773a3fb',
  'd75877769d999767f49829ad38be11236e07ba88',
  'd628b238381b481cc2fd6bb5acb0e96153aaea3a',
  'fa972131d7b827b872f686110b312b3640cb302f',
  '6cab8318ea57ca5f60c20b4597d36e6de4b7821f',
  '90cb4041978048f48a1334be6822e4e0caeedc61',
  '10c933834462a5d6c026fb1f0f5f8211aad60ad6',
  'b4f5e0404269f74cea014fb250e37999bf1d42ab',
  '028f4e44b679e5486d98b1e3e5d0fd923a4de8cc',
  '06d8d88fb41546ccbb6249947a6602d060c15845',
  '1d3b8e2eefac52fb945810cc49bd0afc4d64356d',
  '97da282865bca0c4a5fc8b402dfaf0a676a8ce40',
  '36a80d8b3ee90fbb9226d005a2ffccdf65f90ef5',
  'a660ad236f299142327219695cbf8fb342967474',
  '15c71e9806a043081fce123507bcf6fe58231663',
  '27f9704f70a5ecaf3ef056bd2fc5543b5933c75e',
  'f98ddfb125ad42589e59636edbb19561ed529529',
  '8c85a3ca2ae06286b7d10f7716acc24a1b5d0bf9',
  '5069809e83d8f6f3ecaac00136cf2eac9131db60',
  'd7915ed2ee79ba8a6744e3bed494ea377fbcf541',
  '835b6807f45f2dc16c4e82c0170434814818deca',
  '83719db2f721600feacc50df3e8052de1c329697',
  'f4eea504758f05d5dbbe8fdac45a6ba748a60c40',
  'e29a296978a7d6dd20bb24999402a4974bbacf16',
  'e2c083c8ec731985ffcb1fba60e93a38302428f0',
  'ab4774224c06d4551cc1f0fc70fffe067a7ab92d',
  '1e96202541759554c92edb21f39c41fd616d41d1',
  'a44db5b723752dfa27c9029e3a080f19e136f7ca',
  '3f3632a47fdd34db4cfb44877c36ee27b1011d31',
  '1e6b658200c47b000a2a948cdc7b549d8e0fd75e',
  'acb4be3e9108f1f6e671f8b2c9f610095b791210',
  '01c7a0d5dcf69949196a5993eee5dc815c236488',
  'e105646b3510b3f9d74754172f1572b4a0e013e9',
  'c953c0bd6d607ffda44cfc11501727bc8b34aafe',
  '85b7f10f744e44b3c268e269f79c4543b239581d',
  '4d44fc15e984c314d910488eb0fb189bb75c4454',
  'b34c6d6f92f56d3801fa4c33f36a21688ca06bf3',
  'e1e0eadf77945757e77b1fda6fae95f33807044a',
  'd8d881bbb8fe4a8c18dc999d747da6b14e560471',
  '3037e7f8ccd4ce2ecb61f78ce2b066b3d0524994',
  'e0027d7e9bf883d5f6c3bb58560cebb6f7955c91',
  '371f99fb9d281da2b7aef5878afa6d1ac5d07983',
  // V72 inspected images: carpet hall and entrances, not facade photographs.
  '9e752399f3b841460ce9253867e294b530ed2207','0a9cac3e21b9d2378c5551c1ff186cc439a2c0d5','096b19e802a1a5e35a60030bf4b39e811e0c9c98',
  // Sample review: obscured, interior, distant, night detail or gateway.
  '7e710b262ababda0a41cdc33bd728567be059fd1','d91409be85402204d45a9dc82b17312e8b50b02f',
  '9db8bce225d8070ad879c72f41044fac85a4f2d5','d95b5eee5fbe3594eba27c865a41a53e07e9e439',
  'dd4d87b57a8ec362158a09cef63b4036cd649702','fda22be7c83dd72fae8a5c55dbecec51948d98ce',
  '961d6d0c071179860dc52e898abd02fd505f85e1','5c29a87dbb76ef8c1f7fc0459362a57ec8218886','51c1925209c1b088c869a0c88cf66d8a76888713','5c47eda2a4e8dd37fa3634b9727aa9dd6be41167']);
 const held=new Set(rules.held),sites=new Set(rules.sites),decisions=new Map(rules.allow.map(([hash,key,kind])=>[hash,{key,kind}]));
 function permitted(key,o,kind){
  const d=decisions.get(o.hash);
  return !(kind==='exterior'&&rejectedCovers.has(o.hash))&&!held.has(o.hash)&&(!d||d.key===key&&d.kind===kind)&&!(kind==='interior'&&sites.has(key))
 }
 const rear=o=>/entrance side|towards (the )?(entrance|back)|rear wall|back wall|exit side|giris tarafi|giris yonu|arka duvar|entree principale/.test(P.fold(o.title||''));
 // Manual rejection masks for this batch only. They add no positive evidence.
 const falseRows77=new Set([
  '67bb8f5211e91cc4362ddaee44e23bfde9db6947',
  '5234361f6626316f4dc768d4e6cb4013705f52e7',
  '6501dc85fdf06a651182b0fa8329487a5551e55f',
  '77a349e4d1f6f83619c921ce456fec85f69f55d5',
  '2433cfbeb8d99e8a2d51869305bfb0299613a309'
 ]);
 const falseNiche77=new Set([
  '67bb8f5211e91cc4362ddaee44e23bfde9db6947',
  '340601848ec45cc72e0ee378f8b599dbd25d9763',
  '6501dc85fdf06a651182b0fa8329487a5551e55f',
  '4fcda10c8abc67b7fbaffcd2ee8d1d8af0aa2195',
  '9b050bd07e1609cebc36e26304e44e6c2beb8ddb',
  '3648261c1592a5e5722a0b9d0cecc421fa4d9862',
  '02a82ae69aafd31b871e0c60f37ac3cebaaa4f60',
  '16cc7d58eb9071a75d8277d136c9ce8961917460'
 ]);
 function screen(o,pred){
  if(falseRows77.has(o.hash)||falseNiche77.has(o.hash)){
   pred={...pred,refs:[],features11:[],features25:[]};
   if(falseRows77.has(o.hash))Object.assign(pred,{rows:[],angle:null});
   if(falseNiche77.has(o.hash))pred.x=null
  }
  // A pulpit and a niche can coexist. Suppress only a pulpit detail or
  // a point inside a detected pulpit, never infer a direction from either.
  const title=P.fold(o.title||o.file||'');
  const detail=/\b(?:minber\w*|minbar\w*|mimber\w*|pulpit|kanzel|chaire)\b|منبر/.test(title)&&
   !/mihr[ae][bp]|prayer hall|general view|genel gorunum|محراب/.test(title);
  const overlap=Number.isFinite(pred.x)&&[...(pred.features25||[]),...(pred.features11||[])].some(f=>{
   const [x,,w]=f.box||[];
   return f.type==='b'&&w>0&&Math.abs(pred.x-x)<w*.44
  });
  const drop=rear(o)||detail||overlap,steps=detail||o.hash==='1e454dad10a5f87c7c96838ecc0a99a2c43127fa';
  if(!drop&&!steps)return pred;
  const out={...pred,refs:[]};
  if(drop){
   out.x=null;out.x13=null;
   for(const k of ['features11','features25'])if(pred[k])out[k]=pred[k].filter(f=>f.type!=='m')
  }
  if(steps){out.rows=[];out.angle=null}
  return out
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
 const detail72=/\b(?:inneres|innenraum|interior|interieur|abdest|ku(yusu|yu)|haziresi|hazire|muvakkithanesi|kitapligi|kitabe|tabela|levha|pandantif|mihrap|minber|detay|sadirvan|cesme|sokak|tavan|foutain|fountain|door|sign|entrance|cemetery|kulesi|tramvay|name and date|ic gorunum|ic mekan|kapi|kapisi)\b/;
 const inside=/interior|interieur|innen|salle de priere|inside|prayer hall|mihrab|mihrap|minbar|carpet|ic mekan|camii? ici|unutrasnjost|محراب|内部|礼拝/;
 function classify(m,page,direct='',category=false,reviewTall=false){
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
  if(detail72.test(P.fold(title))||reject.test(P.fold(title))||f.width/f.height<(reviewTall ? .40 : .55)||f.width/f.height>2.65)return;
  if(!direct&&!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee|清真寺|مسجد/.test(text))return;
  const o={key:m.key,title,by:meta('Artist'),license:meta('LicenseShortName'),link:meta('LicenseUrl'),url:f.descriptionurl,hash:f.sha1,img:f.thumburl.split('?')[0],kind:'exterior',method:'category',date:'',floor:false,front:false,review:'candidate',live67:true,meta:{w:f.width,h:f.height,x:.5,y:.49,quality:1},contain66:f.width/f.height<1.48};
  if(!E.credit(o.link))o.link=({'CC0':'https://creativecommons.org/publicdomain/zero/1.0/','Public domain':'https://creativecommons.org/publicdomain/mark/1.0/'})[o.license]||'';
  if(!o.link||!D.safe(o))return;
  return o
 }
 const api=options=>wiki({action:'query',prop:'imageinfo|coordinates',colimit:'max',iiprop:'url|sha1|size|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|ImageDescription',...options},'commons.wikimedia.org');
 const clean=s=>typeof s==='string'?E.text(s):'';
 const allowed=p=>p&&!p.city&&p.tags?.['tower:type']!=='minaret'&&!['private','no'].includes(p.tags?.access)&&/^(node|way|relation):[1-9]\d{0,14}$/.test(p.type+':'+p.id)&&Number.isFinite(p.lat)&&Number.isFinite(p.lng)&&Math.abs(p.lat)<86&&Math.abs(p.lng)<=180;
 // Only named inventory records with their original coordinates can use secondary lookup.
 function secondary(p){
  if(!p||p.city||!['eren','geonames','konya'].includes(p.type)||p.cc!=='TR'||!Number.isSafeInteger(+p.id)||!(+p.id>0)||
     !(p.lat>35&&p.lat<43&&p.lng>25&&p.lng<45)||p.tags?.['tower:type']==='minaret'||['private','no'].includes(p.tags?.access))return false;
  const row=typeof Turkey20!=='undefined'&&Turkey20.region70(p);
  return !!row&&row.key===p.type[0]+p.id&&!!row.name&&row.name===p.n&&P.fold(p.n).length>=4
 }
 const eligible=p=>!!(allowed(p)||secondary(p));
 const specific72=name=>{
  const n=profile.normalized(name);
  return n.length>=4&&!/^(merkez|carsi|central|yeni|buyuk|fatih|ulu|isimsiz|unnamed|unknown|mosque|grand)$/.test(n)&&!/^isimsiz /.test(n)?n:''
 };
 function nearPhoto72(m,page){
  const n=specific72(m.name),g=page.coordinates?.[0];
  if(!n||!g||!Number.isFinite(g.lat)||!Number.isFinite(g.lon)||gap(m,g.lat,g.lon)>85)return;
  const t=' '+P.fold(file(page.title))+' ';
  if(!t.includes(' '+n+' ')||!/(?:^| )(?:camii?|camisi|mesci[dt]i?|mosque) /.test(t))return;
  const o=classify(m,page);
  if(o?.kind==='exterior'&&permitted(m.key,o,'exterior'))return {...o,candidate69:true}
 }
 async function get(url,signal){
  const res=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',redirect:'error',signal:AbortSignal.any([signal,AbortSignal.timeout(7500)])});
  if([429,503].includes(res.status))throw Error('rate');
  if(!res.ok||Number(res.headers.get('content-length'))>5500000)throw Error('offline');
  const raw=await res.text();if(raw.length>5500000)throw Error('size');
  const data=JSON.parse(raw);if(data.error)throw Error(['maxlag','ratelimited','cirrussearch-too-busy-error'].includes(data.error.code)?'rate':'response');
  return data
 }
 async function resolve(p,language,signal,request=get,emit=()=>{},deep=()=>false,hasCover=()=>!!p.photos?.length){
  const other=secondary(p);if(!other&&!allowed(p))throw Error('site');
  const lang=language.toLowerCase(),langs=[...new Set([lang,lang.split('-')[0],'en','tr'])].join('|');
  const r={wiki:{},tags:{},interior:[],exterior:[],errors:0,sources:[]};
  const paused=new Set();let limited=false;
  async function ask(url){
   signal.throwIfAborted();const host=new URL(url).hostname;
   if(paused.has(host))return;
   if(request===get&&cooldown.get(host)>Date.now()){
    paused.add(host);r.errors++;(r.missing69??=[]).push(host);if(host==='commons.wikimedia.org')limited=true;
    return
   }
   try{const j=await request(url,signal);signal.throwIfAborted();return j}
   catch(e){signal.throwIfAborted();r.errors++;(r.missing69??=[]).push(host===globalThis.location?.hostname?'Kültür Envanteri':host);if(e.message==='rate'){if(request===get)cooldown.set(host,Date.now()+90000);paused.add(host);if(host==='commons.wikimedia.org')r.rate=limited=true}}
  }
  const key=p.type+':'+p.id;
  let tags=other?{name:p.n}:{...p.tags};
  async function osm(){
   const o=(await ask('https://api.openstreetmap.org/api/0.6/'+p.type+'/'+p.id+'.json'))?.elements?.find(o=>o.type===p.type&&String(o.id)===String(p.id));
   if(o?.tags&&P.kind(o.tags)&&!(p.type==='node'&&!(gap(p,o.lat,o.lon)<70))){
    if(Q.test(tags.wikidata)&&Q.test(o.tags.wikidata)&&tags.wikidata!==o.tags.wikidata){r.mismatch=true;return}
    for(const k of ['wikidata','wikipedia','wikimedia_commons','start_date','building:start_date','architect','building:architect','architectural_style','building:style','operator','patron','renovated','access','name','name:en','name:tr','image','alt_name','official_name','name:ar','name:fr','name:de','old_name',
     'addr:city','addr:district','addr:suburb','addr:neighbourhood','addr:street','addr:housenumber','addr:postcode','addr:full',
     'building:material','building:levels','capacity','heritage','historic:period','denomination','religion','wheelchair','restoration_date','founder','builder','owner','building'])if(clean(o.tags[k]))r.tags[k]=clean(o.tags[k]);
    tags={...tags,...r.tags};r.sources.push('OSM');
    if(!eligible({...p,tags}))return r
   }
  }
  const osmJob=other?Promise.resolve():osm().catch(()=>{r.errors++});
  if(!Q.test(tags.wikidata))await osmJob;
  if(!eligible({...p,tags}))return r;
  const row=typeof Turkey20!=='undefined'&&Turkey20.region70(p);
  if(!tags.name&&p.n)tags.name=p.n;
  const m=other?{key,lat:p.lat,lng:p.lng,aliases:[p.n],name:p.n,city:row.area[0],cat:'',wd:''}:D.site({...p,aux:false,tags}),wp=tags.wikipedia?.match(/^([a-z]{2,3}):([^|]{1,190})$/);
  const preset=profile.known({...p,tags});
  let id=m.wd||preset?.qid,entity,matched69;
  const props69={props:'claims|sitelinks|labels|aliases',languages:langs,sitefilter:'trwiki|enwiki|commonswiki|frwiki|dewiki|zhwiki|arwiki'};
  if(row)m.aliases.push(...row.aliases.filter(x=>typeof x==='string'&&x.length<110));
  m.aliases.push(...[tags.alt_name,tags.official_name,tags.old_name,tags['name:fr'],tags['name:de'],preset?.alias].filter(Boolean));
  // Overlap geotag lookup with entity discovery. Do not emit until all identity
  // and access checks have passed. One request supplies both media paths.
  const geo={generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:other?85:100,ggsnamespace:6,ggslimit:other?12:18};
  if(other)geo.iiprop='url|sha1|size|extmetadata';
  const startGeo=()=>ask(api(geo));
  const earlyGeo=!id&&!wp&&!m.cat&&!preset&&!hasCover()&&specific72(m.name)?startGeo():null;
  // When a selection is cancelled while resolving its entity, this request may
  // reject before the consumer below has started awaiting it.
  earlyGeo?.catch(()=>{});
  if(!id&&!wp&&!limited){
   const langFor={TR:'tr',FR:'fr',DE:'de',CN:'zh',HK:'zh',AT:'de',EG:'ar',SA:'ar',ID:'id',MY:'ms'};
   const language=(!p.foreign?'tr':langFor[p.cc])||'en';
   const names=new Set(m.aliases.map(P.fold).filter(n=>n.length>=6&&D.match(m,n)&&!(/isimsiz|unnamed|unknown/.test(n))));
   if(names.size){
    const title=tags.name||tags.official_name;
    const term=title&&profile.normalized(title).length>=4&&title.length<110?title:'';
    const [nearby,search]=await Promise.all([
     ask(wiki({action:'query',generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:100,ggslimit:8,ggsnamespace:0,prop:'pageprops',ppprop:'wikibase_item'},language+'.wikipedia.org')),
     term?ask(wiki({action:'wbsearchentities',search:term,language,limit:4,type:'item'})):null
    ]);
    const hits=Object.values(nearby?.query?.pages||{}).filter(a=>names.has(P.fold(a.title))&&Q.test(a.pageprops?.wikibase_item));
    const options=new Set([...hits.map(v=>v.pageprops.wikibase_item),...(search?.search||[]).map(v=>v.id).filter(x=>Q.test(x))]);
    if(options.size){
     const wdHits=await ask(wd({ids:[...options].slice(0,6).join('|'),...props69}));
     matched69=profile.nearby(m,wdHits?.entities,val);
     if(matched69){id=matched69.id;r.nearby=true}
    }
   }
  }
  if(Q.test(id)||wp){
   const match=Q.test(id)?{ids:id}:{sites:wp[1]+'wiki',titles:wp[2].replaceAll('_',' ')};
   const j=matched69?null:await ask(wd({...match,...props69}));
   await osmJob;
   if(!eligible({...p,tags})||r.mismatch)return r;
   const e=matched69||(id?j?.entities?.[id]:Object.values(j?.entities||{})[0]);
   if(e&&Q.test(e.id)&&(!id||id===e.id)){
    const pt=val(e,'P625')[0];
    if(pt&&Number.isFinite(pt.latitude)&&Number.isFinite(pt.longitude)&&gap(m,pt.latitude,pt.longitude)<=(r.nearby?45:100)){
     if(p.type==='way'&&val(e,'P10689').length&&!val(e,'P10689').some(n=>String(n)===String(p.id))){r.entityMismatch73=true;r.mismatch=true;return r}
     entity=e;id=e.id;r.tags.wikidata=id;r.sources.push('Wikidata');
     r.wiki.year=years(e,'P571');r.wiki.open=years(e,'P1619');
     for(const l of ['tr','en','de','fr','zh','ar'])r.wiki[l]=clean(e.sitelinks?.[l+'wiki']?.title);
     m.cat=clean(val(e,'P373')[0]||e.sitelinks?.commonswiki?.title||m.cat).replace(/^Category:/i,'');
     r.wiki.commons=m.cat;m.aliases.push(...[m.cat,r.wiki.tr,r.wiki.en,label(e,lang)].filter(Boolean));
    }else {r.entityMismatch73=true;r.mismatch=true}
   }
  }
  if(r.mismatch||!eligible({...p,tags}))return r;
  // Secondary records have no OSM endpoint. A failed entity search must not end
  // the photo lookup. Keep geotagged candidates separate from indoor evidence.
  async function nearbyCover(){
   if(limited||hasCover()||r.exterior.length||!specific72(m.name))return;
   const result=await (earlyGeo||startGeo());
   const options=Object.values(result?.query?.pages||{}).map(page=>photos.rank(m,page,classify))
    .filter(o=>o&&permitted(m.key,o.value,'exterior')).sort((a,b)=>b.score-a.score);
   r.exterior=options.slice(0,2).map(o=>o.value)
  }
  if(other&&!entity){await nearbyCover();r.mediaDone69=true;emit(r);return r}
  emit(r);
  const inventory=async()=>{
   const ref=val(entity,'P11729')[0];
   if(typeof ref!=='string'||!/^\d{1,8}$/.test(ref))return;
   r.keId69=ref;

  };
  const refs={architect:'P84',style:'P149',patron:'P88',operator:'P137',material:'P186',heritage:'P1435'};
  const ids=[...new Set(Object.values(refs).flatMap(k=>val(entity,k).map(o=>o.id).filter(v=>Q.test(v))))].slice(0,24);
  const labels=async()=>{
   if(!ids.length)return;
   const j=await ask(wd({ids:ids.join('|'),props:'labels',languages:langs}));
   for(const [field,k] of Object.entries(refs))r.wiki[field]=[...new Set(val(entity,k).map(o=>label(j?.entities?.[o.id],lang)).filter(Boolean))].join(' · ');
   emit(r)
  };
  const extra=async()=>{
   if(r.mismatch||hasCover()||r.exterior.length||!eligible({...p,tags}))return;
   const name=[r.wiki.en,tags['name:en'],tags.name,r.wiki.tr].find(n=>n&&n.length>=8&&n.length<=100&&D.match(m,n)&&!/unnamed|isimsiz|unknown/.test(P.fold(n)));
   if(!name)return;
   const q=P.fold(name);
   const result=await ask('https://api.openverse.org/v1/images/?q='+encodeURIComponent(name)+'&license=by,by-sa,cc0&category=photograph&page_size=6');
   const matches=result?.results?.filter(v=>v.source==='flickr'&&['by','by-sa','cc0'].includes(v.license)&&v.creator&&!v.mature&&P.fold(clean(v.title))===q&&/^https:\/\/www\.flickr\.com\/photos\/[A-Za-z0-9@_.-]+\/\d+\/?$/.test(v.foreign_landing_url));
   // A title-only hit is a link. Prefer an image with a matching locality and usable dimensions.
   const ready=matches?.map(v=>profile.flickr(v,m)).find(Boolean);
   if(ready||matches?.length){r.open68={url:ready?.url||matches[0].foreign_landing_url};r.flickr69=ready;emit(r)}
  };
  const media=async()=>{
   const titles=new Map(),seen=new Set();
   for(const [k,kind] of [['P18','exterior'],['P5775','interior']])for(const a of val(entity,k).slice(0,2))if(file(a))titles.set(file(a),kind);
   if(!r.mismatch)for(const a of [p.wiki?.file,/^File:/i.test(tags.image)?tags.image:''])if(file(a)&&!titles.has(file(a)))titles.set(file(a),'exterior');
   async function load(options,category=false){
    const result=await (options===geo&&earlyGeo?earlyGeo:ask(api(options))),pages=Object.values(result?.query?.pages||{}),sub=[],batch=[];
    for(const page of pages){
     if(page.ns===14&&/interior|inside|prayer hall|innen|interieur|ic mekan/.test(P.fold(page.title)))sub.push(page.title);
     let o=classify(m,page,titles.get(file(page.title)),category);
     if(options===geo&&o?.kind!=='interior'){
      const hit=photos.rank(m,page,classify);
      if(hit)o=hit.value;
      else if(p.cc==='TR'&&o?.kind==='exterior')continue
     }
     if(!o||!permitted(m.key,o,o.kind))continue;
     const label=P.fold(o.title);
     if(o.kind==='exterior'&&category&&/\b(?:mezar\w*|hazire\w*|cesme\w*|minare\w*|praying|mimber|pulpit|library|kitabe\w*|cini\w*|gravestones?|museum)\b/.test(label))continue;
     const priority=titles.get(o.title)===o.kind?1000:o.kind==='interior'?(o.floor?4:0)+(o.front?2:0)-(rear(o)?5:0):
      (/\b(exterior|facade|dis cephe|disaridan)\b/.test(label)?10:0)+
      (photos.score(m,page)>0?5:0)-Math.abs(Math.log(o.meta.w/o.meta.h/1.8));
     batch.push({o,priority})
    }
    for(const {o} of batch.sort((a,b)=>b.priority-a.priority)){
     if(seen.has(o.hash)||r[o.kind].length>=(o.kind==='interior'&&deep()?4:3))continue;
     seen.add(o.hash);if(titles.get(o.title)===o.kind)r[o.kind].unshift(o);else r[o.kind].push(o)
    }
    if(seen.size)emit(r);return sub[0]
   }
   const category=name=>load({generator:'categorymembers',gcmtitle:name,gcmtype:'file|subcat',gcmlimit:24},true);
   async function wikiImage(){
    if(!entity||r.mismatch||limited||hasCover()||r.exterior.length)return;
    const editions=[...new Set([lang.split('-')[0],'en','tr','fr','de','zh','ar'])].filter(l=>r.wiki[l]&&['en','tr','fr','de','zh','ar'].includes(l));
    const limit=globalThis.navigator?.connection?.saveData?1:2;
    for(const l of editions.slice(0,limit)){
     if(limited||hasCover()||r.exterior.length)return;
     const j=await ask(wiki({action:'query',titles:r.wiki[l],prop:'pageimages|pageprops',piprop:'name',pilicense:'free',ppprop:'wikibase_item'},l+'.wikipedia.org'));
     const page=Object.values(j?.query?.pages||{}).find(v=>v.pageprops?.wikibase_item===id);
     const title=file(page?.pageimage);
     if(!title||titles.has(title))continue;
     if(limited||hasCover()||r.exterior.length)return;
     titles.set(title,'exterior');await load({titles:'File:'+title})
    }
   }
   const direct=titles.size?load({titles:[...titles.keys()].map(s=>'File:'+s).join('|')}):null;
   if(r.mismatch||limited){await direct;return}
   const cat=m.cat&&!m.cat.includes('|')&&(![...titles.values()].includes('interior')||!titles.size)?category('Category:'+m.cat):null;
   // A P18 image may fail the licence, quality or exterior checks.
   // Keep the free article illustration as a second independent choice.
   const hasP18=val(entity,'P18').length;
   const [,insideName]=await Promise.all([direct,cat,hasP18?null:wikiImage()]);
   if(hasP18&&!r.exterior.length)await wikiImage();
   if(insideName&&!r.interior.length)await category(insideName);
   if(!cat&&m.cat&&!m.cat.includes('|')&&(!r.exterior.length||!r.interior.length)){
    const alt=await category('Category:'+m.cat);
    if(alt&&!r.interior.length)await category(alt)
   }
   if(!limited&&!hasCover()&&entity&&!r.exterior.length&&!preset){
    await load({generator:'search',gsrsearch:'haswbstatement:P180='+id,gsrnamespace:6,gsrlimit:10},true)
   }
   if(deep()&&!limited&&r.interior.length<4&&entity&&m.cat&&m.cat.length<150&&!/[|"\\]/.test(m.cat)){
    await load({generator:'search',gsrsearch:'incategory:"'+m.cat+'" (interior OR mihrab OR carpet OR intérieur OR mihrap)',gsrnamespace:6,gsrlimit:12},true)
   }
   if((!r.exterior.length&&!hasCover()||!r.interior.length&&!p.interior?.length)&&!limited){
    await load(geo)
   }
  };
  async function primaryPhoto(){
   const title=file(val(entity,'P18')[0]);
   if(!title)return;
   const result=await ask(api({titles:'File:'+title}));
   for(const page of Object.values(result?.query?.pages||{})){
    if(file(page.title)!==title)continue;
    const photo=classify(m,page,'exterior');
    if(photo?.kind==='exterior'&&permitted(key,photo,'exterior')){
     r.exterior.push({...photo,candidate69:true});break
    }
   }
  }
  const mediaTask=(other?primaryPhoto().then(nearbyCover):media()).finally(()=>{if(!signal.aborted){r.mediaDone69=true;emit(r)}});
  await Promise.all([labels(),mediaTask,other?null:extra(),inventory()]);signal.throwIfAborted();return r
 }
 return {allowed,secondary,eligible,resolve,classify,nearPhoto72,years,val,permitted,rear,screen}
})();
if(typeof module==='object')module.exports=Live67;

;
/* selected67.js */
// Only a settled selection starts a lookup. Keep the local base immutable.
const Selected67=(()=>{
 const cache=new Map(),bad=new Map(),gallery=new Map();
 for(const m of [...(typeof Refine63==='undefined'?[]:Refine63),...(typeof Refine64==='undefined'?[]:Refine64),...(typeof Inside66==='undefined'?[]:Inside66)])gallery.set(m.key,m);
 let active;
 // A transient CDN error should not hide a photo for the entire session.
 function failed(url){
  if(!bad.has(url))return false;
  if(bad.get(url)>Date.now())return true;
  bad.delete(url);return false
 }
 const say=(...a)=>a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
 const current=s=>s===active&&cardOpen&&selectedPlace()===s.p&&!s.ctrl.signal.aborted;
 const state=p=>active?.p===p?active:null;
 const key=p=>[dbKey(p),p.lat,p.lng,p.tags?.wikidata,Locale52.current,read('live67',true)].join('/');
 const profileLabel=()=>say('Künye','Profile','Profil','Fiche','详情','詳情');
 const missing=()=>say('Fotoğraf bulunamadı','No photo found','Kein Foto','Photo indisponible','暂无照片','暫無相片');
 const waiting=()=>say('Kaynaklar taranıyor…','Checking sources…','Quellen werden geprüft…','Recherche en cours…','正在查询…','正在查詢…');
 function view(p){
  const s=state(p),r=s?.r;
  const wiki={...p.wiki},tags={...p.tags};
  const h=Fast70.valid(p,s);
  if(h){
   for(const [k,v] of Object.entries(h.f||{}))wiki[k]||=v;
   for(const [k,v] of Object.entries(h.t||{}))tags[k]||=v;
   if(h.q)tags.wikidata||=h.q;
   if(h.n)tags.alt_name||=h.n
  }
  if(r){
   for(const k in r.wiki)if(r.wiki[k])wiki[k]=r.wiki[k];
   for(const k in r.tags)if(r.tags[k])tags[k]=r.tags[k]
  }
  return {...p,tags,wiki,photos:display(p)}
 }
 function display(p){
  const s=state(p),local=(p.photos||[]).filter(o=>o.img&&!failed(o.img));
  if(local.some(o=>crops19[o.img]))return local;
  const pin=s?.auto&&!s.r?.mismatch&&Live67.allowed({...p,tags:{...p.tags,...s.r?.tags}})&&Profile69.preview(p);
  if(pin&&!failed(pin.img)){crops19[pin.img]=pin.meta;return [pin]}
  const featured=Local71.preview(p,s);
  if(featured&&!failed(featured.img)){crops19[featured.img]=featured.meta;return [featured]}
  const reviewed=Fast70.valid(p,s)?.cover||Fast70.cover72(p,s)||Fast70.cover73(p,s);
  if(reviewed&&!failed(reviewed.img)&&Evidence9.photo(reviewed.img)&&Live67.permitted(dbKey(p),reviewed,'exterior')){
   crops19[reviewed.img]=reviewed.meta;
   return [{...reviewed,file:'File:'+reviewed.title,facade65:true,candidate69:true}]
  }
  const fallback=(s?.r?.exterior||[]).filter(o=>!failed(o.img)).map(o=>{
   crops19[o.img]=o.meta;return {...o,file:'File:'+o.title,facade65:true}
  });
  if(fallback.length)return [fallback[0]];
  const photo=Fast70.valid(p,s)?.photo;
  if(photo&&!failed(photo.img)&&Evidence9.photo(photo.img)&&Live67.permitted(dbKey(p),photo,'exterior')){
   crops19[photo.img]=photo.meta;
   return [{...photo,file:'File:'+photo.title,facade65:true,candidate69:true}]
  }
  const candidate74=Lookup74.preview(p,s);
  if(candidate74&&!failed(candidate74.img)&&!local.length){
   crops19[candidate74.img]=candidate74.meta;return [candidate74]
  }
  const ke=s?.r?.ke69;
  if(ke?.preview&&!local.length){
   const img=ke.url.replace(/\/$/,'')+'/og-image';
   if(!failed(img)){
    crops19[img]={x:.5,y:.49,w:1200,h:630,quality:.75};
    return [{...ke.preview,img,url:ke.url,title:ke.name,facade65:true,provider69:'Kültür Envanteri',preview69:true,link:ke.preview.license==='CC BY 4.0'?'https://creativecommons.org/licenses/by/4.0/':'https://creativecommons.org/licenses/by-sa/4.0/'}]
   }
  }
  if(s?.r?.flickr69&&!local.length&&!failed(s.r.flickr69.img)){
   const o=s.r.flickr69;crops19[o.img]=o.meta;return [o]
  }
  if(s?.street&&!failed(s.street.img)&&!local.length)return [s.street];
  return local
 }
 function photoSource(p){
  const url=Lookup74.page(p,state(p));
  if(!url)return '';
  if(url.startsWith('https://yandex.com.tr/')){
   const title=say('Fotoğraflara bak','View photos','Fotos ansehen','Voir les photos','查看照片','查看相片');
   return link(url,ic('photo',19)+'<span>'+title+' ↗</span><small>Yandex Maps</small>','photoSource72')
  }
  if(url.startsWith('https://camiler.org/')){
   const text=say('Cami rehberinde aç','Open mosque guide','Moscheeführer öffnen','Ouvrir le guide','打开清真寺指南','開啟清真寺指南');
   return link(url,ic('photo',19)+'<span>'+text+' ↗</span><small>Camiler.org</small>','photoSource72')
  }
  const title=say('Fotoğrafları kaynağında gör','View photos at source','Fotos bei der Quelle','Photos sur le site source','前往来源查看照片','前往來源查看相片');
  return link(url,ic('photo',19)+'<span>'+title+' ↗</span><small>Kültür Envanteri</small>','photoSource72')
 }
 function placeholder(p){
  const s=state(p);
  if(s?.pending)return waiting();
  if(s?.r?.errors)return say('Bazı kaynaklara ulaşılamadı','Some sources unavailable','Einige Quellen fehlen','Certaines sources indisponibles','部分来源不可用','部分來源無法使用');
  return missing()
 }
 function failure(p,src){
  if(!src||failed(src)||p!==selectedPlace())return;
  bad.set(src,Date.now()+60000);if(bad.size>80)bad.delete(bad.keys().next().value);
  if(cardOpen){
   const s=state(p);
   if(s?.auto&&!s.pending&&!s.recovered77&&!s.r?.rate&&!display(p).length&&p.photos?.some(o=>o.img===src)){
    activate(p,true,false,true);if(active)active.recovered77=true
   }
   cardUI();street(state(p))
  }
 }
 function merge(p,list){
  const s=state(p);
  const local=gallery.get(dbKey(p))?.interior||[];
  for(const o of [...local.filter(o=>!o.check56).map(o=>({...o,img:o.local60,file:'File:'+o.title,model67:true})),...(s?.r?.interior||[])]){
   if(o.key!==dbKey(p)||o.review!=='candidate')continue;
   const ix=list.findIndex(x=>x.hash===o.hash||x.url===o.url);
   if(ix<0)list.push(o);else if(o.model67)list[ix]=o
  }
 }
 function candidates(p){
  const photos=[...(p.interior||[])];
  Media55.merge(p,photos);if(typeof Auto56!=='undefined')Auto56.merge(p,photos);merge(p,photos);
  for(const o of feed9.rows(p))if(!photos.some(a=>a.hash===o.hash||a.url===o.url))photos.push(o);
  return Multi77.unique(photos.filter(o=>o?.img&&!o.check56&&!failed(o.img)&&(!o.key||o.key===dbKey(p))&&Live67.permitted(dbKey(p),o,'interior')).sort((a,b)=>score(b)-score(a)))
 }
 function score(o){return (Live67.rear(o)?-10:0)+(o.probe16?.lines?.length?8:0)+(o.probe16?.x!=null?4:0)+(o.img.startsWith('https:')?0:2)+(o.front||o.floor?1:0)}
 async function street(s){
  if(!s||!current(s)||!s.auto||s.pending||s.checkedStreet||s.r?.mismatch||display(s.p).length||!Live67.allowed({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  if(!read('live67',true))return;
  s.checkedStreet=true;
  const o=await Street68.find(s.p,s.ctrl).catch(()=>null);
  if(!o||!current(s)||display(s.p).length)return;
  s.street=o;crops19[o.img]=o.meta;redraw(s)
 }
 function activate(p,force=false,manual=false,keepFailures=false){
  if(!Live67.eligible(p))p=null;
  const id=p?key(p):'';
  if(active&&p===active.p&&id===active.id&&!force)return;
  if(active){if(active.street)delete crops19[active.street.img];active.ctrl.abort();clearTimeout(active.timer);active.task?.terminate();active=null}
  if(!p)return;
  if(force&&!keepFailures)bad.clear();
  const cached=cache.get(id),auto=manual||read('live67',true);
  const fresh=!force&&cached&&cached.until>Date.now();
  const samples=fresh?[...(cached.samples||[])]:[];
  const s=active={p,id,manual,ctrl:new AbortController(),r:cached?.r,auto,pending:auto&&!fresh,samples,processed:samples.length,attempts:new Set(samples.map(a=>a.o.img)),analysis:Multi77.best(samples)};
  s.timer=setTimeout(()=>run(s),manual?0:180)
 }
 function redraw(s){
  if(!current(s))return;
  Process68.refresh(s);
  const ready=!!s.analysis?.rows?.length;
  if(ready&&!s.marked&&!s.p.aux&&!s.p.unknown){s.marked=true;cardUI()}
  const prev=card.querySelector('img.facade19,.pending65 img')?.getAttribute('src');
  const next=display(s.p)[0]?.img;
  const src72=next?null:Lookup74.page(s.p,s);
  const changed72=(card.querySelector('.photoSource72')?.getAttribute('href')||'')!==(src72||'');
  if(changed72||(prev!==next&&((!next&&prev)||crops19[next])&&!card.querySelector('[data-origin67]'))||(!s.pending&&s.p.unknown&&!s.updated)){s.updated=true;cardUI()}
  const tip=card.querySelector('.missing66 span');if(tip)tip.textContent=placeholder(s.p);
  const cue=card.querySelector('[data-cue67]');if(cue)cue.innerHTML=cueBadge(s.p);
  if(dlg.open&&modal==='detail'&&section===1){
   const main=dlg.querySelector('.rev-main');
   if(main){const scroll=main.scrollTop;main.innerHTML=facts(s.p);main.scrollTop=scroll;if(!s.pending)wikiRead(view(s.p))}
  }
  if(work?.p===s.p&&labNode.open){
   const n=work.photos.length;merge(s.p,work.photos);
   if(work.index<0&&work.photos.length&&!work.dirty&&!work.changed&&work.mode===0)pickPhoto(0);
   else if(n!==work.photos.length&&work.mode===0&&$('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 async function run(s){
  if(!current(s))return;
  if(s.auto){
   const showHint=h=>{
    if(h&&current(s)&&h!==s.hint){s.hint=h;redraw(s)}
   };
   Fast70.load(s.p,showHint).then(showHint);
   if(Live67.allowed(s.p)){
   s.radar=true;analyze(s);
   radar12.load().catch(()=>{}).finally(()=>{s.radar=false;if(current(s)){analyze(s);redraw(s)}});
   }
   if(!s.pending){redraw(s);street(s);return}
   const signal=AbortSignal.any([s.ctrl.signal,AbortSignal.timeout(26000)]);
   try{
    const r=await Live67.resolve(s.p,Locale52.current,signal,undefined,partial=>{
     if(!current(s))return;
     s.r=partial;s.mediaDone69=partial.mediaDone69;analyze(s);redraw(s)
    },()=>s.manual,()=>current(s)&&!!display(s.p).length);
    if(!current(s))return;
    s.r=r
   }catch{if(!current(s))return;s.r={...s.r,errors:1}}
   s.pending=false;if(read('live67',true))cache.set(s.id,{r:s.r,samples:[...s.samples],until:Date.now()+(s.r.errors?60000:900000)});
   if(cache.size>36){
    const id=cache.keys().next().value;
    const previous=cache.get(id).r;
    if(previous.flickr69)delete crops19[previous.flickr69.img];
    if(previous.ke69?.preview)delete crops19[previous.ke69.url.replace(/\/$/,'')+'/og-image'];
    for(const o of previous.exterior||[])if(crops19[o.img]===o.meta)delete crops19[o.img];
    cache.delete(id)
   }
   analyze(s);redraw(s);street(s)
  }else redraw(s)
 }
 // Only a photograph with lens metadata and three reference lines can yield
 // a conditional ground-plane estimate. It never enters saved measurements.
 function calculate(p,o,pred,w,h){
  const rows=pred.rows||[],x=pred.x;
  const slopes=rows.map(([a,b,c,d])=>Optics.ax(Math.atan2((d-b)*h,(c-a)*w)*180/Math.PI)).filter(Number.isFinite);
  const result={o,rows,x,slope:slopes.length?Optics.med(slopes):null};
  if(!p.aux&&Number.isFinite(p.axis)&&o.f>=12&&o.f<=250&&pred.refs?.length===3&&rows.length>=2){
   try{
    const lines=[...pred.refs,...rows].map(l=>l.map((v,i)=>v*(i%2?h:w)));
    const estimate=Optics.solve({w,h,f:o.f,ref:Optics.wrap(baseBearing(p)),err:3,lines});
    if(!estimate.unstable&&estimate.uncertainty<=12)result.fit=estimate
   }catch{}
  }
  return result
 }
 async function analyze(s){
  if(!Live67.allowed(s.p)||!current(s)||s.computing||s.attempts.size>=(s.manual?4:globalThis.navigator?.connection?.saveData?1:3))return;
  const o=candidates(s.p).find(o=>!s.attempts.has(o.img)&&!s.samples.some(a=>o.hash&&o.hash===a.o.hash||o.url&&o.url===a.o.url));if(!o)return;
  s.computing=true;s.attempts.add(o.img);
  const signal=AbortSignal.any([s.ctrl.signal,AbortSignal.timeout(10000)]);
  try{
   const im=new Image();im.referrerPolicy='no-referrer';
   if(/^https?:/.test(o.img)){if(!Evidence9.photo(o.img))throw Error('url');im.crossOrigin='anonymous'}
   const stop=new Promise((_,reject)=>signal.addEventListener('abort',()=>{im.removeAttribute('src');reject(Error('stop'))},{once:true}));
   const decode=url=>{im.src=url;return Promise.race([im.decode(),stop])};
   try{await decode(o.img)}catch(e){
    const retry=Evidence9.alternate75(o.img);
    if(!retry||signal.aborted||!current(s))throw e;
    await decode(retry)
   }
   if(!current(s)||signal.aborted)return;
   const w=im.naturalWidth,h=im.naturalHeight;
   if(!w||!h)throw Error('size');
   const size=Math.min(1,480/Math.max(w,h)),cv=document.createElement('canvas');
   const width=cv.width=Math.round(w*size),height=cv.height=Math.round(h*size),ctx=cv.getContext('2d');
   ctx.drawImage(im,0,0,width,height);
   const pixels=ctx.getImageData(0,0,width,height).data;
   const task=s.task=new Worker('worker14.js?v=80');
   let pred=await new Promise((resolve,reject)=>{
    signal.addEventListener('abort',()=>reject(Error('stop')),{once:true});
    task.onmessage=e=>resolve(e.data);task.onerror=reject;task.postMessage({width,height,pixels},[pixels.buffer])
   });
   if(!current(s))return;
   if(o.probe16?.lines?.length)pred={...pred,x:o.probe16.x,rows:o.probe16.lines};
   else if(o.probe16?.x!=null)pred={...pred,x:o.probe16.x};
   s.processed=(s.processed||0)+1;
   const a=calculate(s.p,o,Live67.screen(o,pred),w,h);
   s.samples.push(a);s.analysis=Multi77.best(s.samples);
   if(cache.has(s.id)&&!s.pending)cache.get(s.id).samples=[...s.samples]
  }catch{if(current(s))s.analysisError=true}
  finally{s.task?.terminate();s.task=null;s.computing=false;if(current(s)){analyze(s);redraw(s)}}
 }
 function cueBadge(p){
  const a=state(p)?.analysis;
  return a?.rows.length?'<b class="cue67">'+a.rows.length+'</b>':''
 }
 function status(p){
  const s=state(p);if(!s)return '';
  const r=s.r||{},a=s.analysis;
  const msg=!s.auto?say('Otomatik tarama kapalı','Auto scan is off','Automatik aus','Recherche désactivée','自动扫描已关闭','自動掃描已關閉'):s.pending?waiting():r.mismatch?T('Konum eşleşmedi','Location mismatch'):!r.errors&&Live67.secondary(p)&&!r.tags?.wikidata&&!Fast70.valid(p,s)?.q&&!Local71.match(p)?T('Güvenilir eşleşme bulunamadı','No reliable match'):r.errors?T('Bazı kaynaklara ulaşılamadı','Some sources unavailable'):T('Kaynaklar kontrol edildi','Sources checked');
  const h=Fast70.valid(p,s),q=r.sources?.includes('Wikidata')?r.tags.wikidata:h?.q;
  const sources=[Live67.allowed(p)?link('https://www.openstreetmap.org/'+p.type+'/'+p.id,'OpenStreetMap'):'',
   q?link('https://www.wikidata.org/wiki/'+q,'Wikidata ↗'):'',
   h?.k&&!r.keId69?link('https://kulturenvanteri.com/?p='+h.k,'Kültür Envanteri ↗'):''].filter(Boolean).join(' ');
  return '<label class="switch67"><input type="checkbox" id="live67" '+(read('live67',true)?'checked':'')+'>'+say('Seçilen caminin verilerini canlı getir','Fetch live data on selection','Daten beim Auswählen abrufen','Actualiser à la sélection','选中后获取实时数据','選取後取得即時資料')+'</label><div class="live67"><div>'+msg+(sources?' · '+sources:'')+'</div>'+
  (!s.pending&&s.auto?el('retry67',ic('retry67',16),'',T('Yenile','Refresh')):'')+'</div>'+
  (r.missing69?.length?'<small class="caption69">'+T('Eksik yanıt','No response')+' · '+esc([...new Set(r.missing69)].join(', '))+'</small>':'')+
  (r.open68?'<p>'+link(r.open68.url,'Openverse · Flickr · '+T('Fotoğraf adayı','Photo candidate')+' ↗')+'</p>':'')+
  (Live67.allowed(p)&&!a?.rows?.length?Process68.trigger():'')+
  (a?'<div class="model67"><b>'+T('Otomatik ön analiz','Automatic preview')+'</b><p>'+Multi77.summary(s.samples,Locale52.current)+'</p><p>'+
   (a.rows.length?T('Saf çizgisi','Row lines')+' · '+a.rows.length+' · '+T('Fotoğraftaki eğim','Image slope')+' '+signed(a.slope):T('Saf izi bulunamadı','No row cue'))+
   (a.x!=null?' · '+T('Mihrap adayı','Mihrab candidate'):'')+'</p>'+
   (a.fit?'<p>'+T('Ön duvar bina eksenine uyarsa tahmini saf yönü','Estimated bearing if the front wall follows the building axis')+' '+format(a.fit.axis)+' ±'+format(a.fit.uncertainty)+'</p>':'')+
   '<small>'+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.')+'</small>'+link(a.o.url,esc(a.o.by||'Commons')+' · '+esc(a.o.license)+' ↗')+(!p.aux&&!p.unknown?(s.samples.length>1?'<div class="frames77">'+s.samples.map((frame,i)=>el('preview67:'+i,
    '<span>'+ic('scan',16)+' '+(i+1)+'</span><span>'+esc([frame.rows.length?T('Saf izi','Row cues')+' · '+frame.rows.length:'',frame.x!=null?T('Mihrap adayı','Possible mihrab'):''].filter(Boolean).join(' / ')||T('İz bulunamadı','No cues'))+'</span>'+ic('next',16),'frame77')).join('')+'</div>':el('preview67',labName()+' ↗','subaction')):'')+'</div>':
   '<p class="muted">'+(s.computing?waiting():s.analysisError?T('Görüntü analizi açılamadı','Image analysis unavailable'):T('İç mekan kanıtı bekleniyor','Interior evidence pending'))+'</p>')
 }
 document.addEventListener('change',e=>{
  if(e.target.id!=='live67')return;
  write('live67',e.target.checked);activate(selectedPlace(),true);cardUI();
  if(active)redraw(active)
 });
 function stop(){activate(null)}
 function preview(index){if(!active)return;const a=active.samples[Number(index)]||active.analysis;dlg.close();startLab(active.p,0,a?.o.hash)}
 return {activate,stop,view,merge,display,photoSource,placeholder,redraw,calculate,status,failure,cueBadge,profileLabel,preview,waiting,missing,state}
})();

;
/* street68.js */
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

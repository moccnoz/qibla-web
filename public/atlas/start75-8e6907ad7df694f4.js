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
 const name50=r=>r[1]&&!/^camii?$/i.test(r[1])?r[1]:(typeof Names50!=='undefined'&&Names50.label(r[0]))||r[1]||'';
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
   ko:['','지도 둘러보기','장소를 검색한 뒤 모스크를 눌러 정보를 확인하세요.','키블라 찾기','위치와 센서를 켜고 휴대전화를 수평으로 든 채 화살표를 맞추세요.','결과 읽기','건물 방향과 실내 예배 대열은 다를 수 있습니다. ≈는 제안된 이름입니다.','이름 제안','지도 검색','근거 보기'],
   tr:['Qible, bulunduğun noktadan Kabe yönünü bulmana ve camilerin yönünü incelemene yardımcı olur.','Haritada keşfet','Bir yer ara veya haritayı kaydır. Bir camiye dokunarak kartını aç.','Kıbleyi bul','Konumunu kullan ve sensörü aç. Telefonunu düz tutup ok hizalanana kadar dön.','Sonucu yorumla','Sapma bina ekseniyle kıble arasındaki açıdır. İçerideki saf yönü farklı olabilir. ≈ önerilen adı gösterir.','Ad öner','Haritada ara','Kanıtları incele'],
   en:['Qible shows the direction of the Kaaba and helps you explore how mosques are oriented.','Explore the map','Search or pan, then tap a mosque to open its card.','Find the Qibla','Use your location and start the sensor. Hold your phone flat and turn until aligned.','Read the result','Deviation compares the building axis with the Qibla. Prayer rows may differ. ≈ marks a suggested name.','Suggest a name','Search map','View evidence'],
   de:['Qible zeigt die Richtung zur Kaaba und die Ausrichtung von Moscheen.','Karte erkunden','Suche einen Ort oder verschiebe die Karte. Tippe auf eine Moschee.','Qibla finden','Standort und Sensor aktivieren. Halte das Handy flach und drehe dich, bis der Pfeil ausgerichtet ist.','Ergebnis lesen','Die Abweichung vergleicht Gebäudeachse und Qibla. Gebetsreihen können anders verlaufen. ≈ steht für einen Namensvorschlag.','Name vorschlagen','Karte durchsuchen','Belege ansehen'],
   fr:['Qible indique la direction de la Kaaba et permet de comparer l’orientation des mosquées.','Explorer la carte','Cherchez un lieu ou déplacez la carte. Touchez une mosquée pour ouvrir sa fiche.','Trouver la qibla','Activez la position et le capteur. Gardez le téléphone à plat et tournez pour aligner la flèche.','Lire le résultat','L’écart compare l’axe du bâtiment à la qibla. Les rangs peuvent différer. ≈ indique un nom proposé.','Proposer un nom','Rechercher','Voir les indices'],
   'zh-Hans':['Qible 帮助你找到天房的方向，并查看清真寺的建筑朝向。','浏览地图','搜索地点或移动地图，轻触清真寺查看详情。','寻找朝向','启用定位和传感器，将手机水平放置，转身直到箭头对准。','理解结果','偏差表示建筑轴线与礼拜方向的夹角。室内礼拜行列的方向可能不同。≈ 表示建议名称。','建议名称','搜索地图','查看依据'],
   'zh-Hant':['Qible 助你找出天房方向，並查看清真寺的建築朝向。','瀏覽地圖','搜尋地點或移動地圖，輕觸清真寺查看詳情。','尋找朝向','啟用定位及感應器，平放手機並轉身，直至箭頭對準。','了解結果','偏差指建築軸線與禮拜方向之間的夾角。室內禮拜行列的方向可能不同。≈ 表示建議名稱。','建議名稱','搜尋地圖','查看依據']
  }[Locale52.current];
  const host=panel(Locale52.intro[0],'<p class="intro84">'+Locale52.intro[1]+'</p>'+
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
 // Optional building context. Never assign this polygon to p.outline or p.axis.
 // OpenStreetMap contributors (ODbL), OpenFreeMap snapshot 20261227. Centimetres relative to the POI.
 const paris84={"n476278241":[48891668,2433699,[[-329,-748],[182,-512],[182,-552],[221,-473],[456,-355],[456,-395],[496,-316],[1831,391],[1202,1568],[-996,391]]],"n881090108":[48873521,2354738,[[-1807,-330],[-1022,-15],[-668,-762],[-904,-683],[-1532,-997],[-1768,-369],[-5578,-2058],[-4832,-3982],[-3693,-3511],[-3889,-3079],[-3614,-3000],[-3653,-2922],[-3536,-2765],[-3810,-2019],[-3575,-1901],[-3064,-3236],[-1022,-2372],[-1454,-1272],[431,-565],[-197,1006],[-2043,260]]],"n881308332":[48845432,2282672,[[3933,-9909],[6841,-10106],[4405,-5822],[3108,-6490],[2479,-5351],[3737,-4643],[3344,-3936],[2361,-4486],[2479,-4722],[2086,-4958],[1339,-3386],[1693,-3228],[1811,-3386],[2715,-2914],[2282,-2167],[1339,-2678],[1418,-2835],[1103,-2993],[160,-1146],[200,-831],[1103,-124],[671,701],[-783,-595],[-822,-871],[-154,-1892]]],"n1310649550":[48905392,2381900,[[6108,1160],[4146,885],[4067,1435],[1594,1082],[1673,571],[-1467,100],[-1781,22],[-1977,-135],[-2252,-528],[-2370,-999],[-2134,-2804],[-3979,-3079],[-3822,-3982],[-4058,-4021],[-4019,-4453],[-3940,-4453],[-3901,-4649],[-3744,-4649],[-3077,-9477],[-2684,-9399],[-2606,-10027],[7482,-8574]]],"n1504613681":[48735488,2449800,[[719,305],[246,266],[286,148],[89,148],[89,266],[-344,226],[-187,-1782],[1073,-1743],[955,69]]],"n2757989574":[48887620,2360651,[[-634,-701],[701,-701],[937,791],[-2951,555],[-2951,202],[-3147,-151],[-3108,-662]]],"n2845158157":[48807614,2296180,[[-472,-4894],[276,-5602],[1219,-4894],[511,-3715],[1534,-3164],[1377,-2849],[1534,-2731],[944,-1630],[2793,-647],[2635,-372],[2793,-254],[2203,887],[2006,808],[1849,1084],[-157,22],[0,-293],[-157,-411],[393,-1433],[-1416,-2417],[-2124,-1119],[-3775,-2023]]],"n2851874968":[48894947,2299346,[[-555,-248],[1487,-1661],[2351,-876],[1330,-91],[2037,891],[3332,-12],[4863,1323],[3214,2540],[4274,3953],[4549,3717],[4549,3678],[6159,2500],[8397,4463],[7690,5327],[7415,5091],[6983,5602],[5884,4660],[4667,5523],[5020,6034],[4196,6662],[859,1794],[937,1754],[545,1165],[427,1244]]],"n3360104858":[48859501,2380148,[[-931,301],[-577,105],[-656,-52],[51,-445],[405,183],[-341,537],[-420,301],[-656,458],[-577,655],[-695,733]]],"n3481534880":[48949108,2412972,[[-1162,-352],[-1084,-430],[-1476,-862],[-1280,-1019],[-692,-313],[-300,-626],[14,-234],[249,-430],[446,-195],[-378,511]]],"n4137253290":[48763224,2329822,[[69,838],[-1033,405],[-679,-540],[463,-107]]],"n4387252301":[48858575,2425815,[[-1954,523],[-2229,-3052],[-107,-3248],[207,209]]],"n5302916125":[48905211,2554945,[[2145,438],[2145,3461],[-1348,3500],[-1387,-425],[2145,-425]]],"n5581294821":[48812584,2313152,[[404,949],[-1248,241],[-855,-664],[600,-74],[718,201]]],"n5993664558":[48887234,2354084,[[741,-3071],[1016,149],[-280,306],[-515,-2992],[741,-3110]]],"n6192592598":[48996230,2151192,[[932,-1062],[-439,2072],[-1301,1719],[-1772,2738],[-6042,818],[-5611,-161],[-1458,1641],[-48,-1493]]],"n6259836331":[48888441,2356285,[[-169,-2394],[1245,-2590],[1598,198],[-601,512],[-837,-1137],[-51,-1255]]],"n7284891202":[48701555,2386760,[[-206,831],[-639,397],[464,-549],[858,-115],[543,121],[346,-76],[-127,318],[70,555]]],"n7922642237":[48917582,2304354,[[9977,3728],[4915,-2943],[4797,-2864],[4719,-2982],[-226,825],[-815,40],[873,-1295],[755,-1452],[991,-1608],[1108,-1452],[1461,-1765],[1383,-1883],[1618,-2079],[1736,-1962],[2050,-2197],[1932,-2354],[2168,-2511],[2286,-2354],[2639,-2629],[2521,-2786],[2756,-2982],[2874,-2825],[3188,-3100],[3110,-3257],[3345,-3414],[3424,-3296],[3816,-3571],[3698,-3688],[3934,-3885],[4051,-3767],[4522,-4120],[4876,-3649],[4797,-3571],[5111,-3100],[5660,-3571],[10801,3101]]],"n8300776165":[48876460,2444982,[[524,61],[13,729],[-3953,-4220],[-2854,-5084],[-772,-2453],[-1243,-2060]]],"n11129717274":[48930364,2332689,[[-266,-417],[-227,-770],[2559,-535],[2480,-181],[2755,54],[2951,93],[3029,289],[2990,446],[2872,525],[2637,485],[2519,525],[2872,564],[2872,878],[3382,995],[3226,1466],[-345,1074],[-462,878],[-345,172],[-462,-142]]],"n11425379692":[48949149,2385239,[[-3563,-1583],[2673,-3426],[3731,-2838],[3261,-1936],[3026,-2014],[2555,-1151],[1457,-1740],[712,-1504],[751,-1073],[1849,-485],[594,1751],[712,1829],[359,2457],[45,2300],[359,1711],[-1367,653],[-622,-563],[-1171,-877],[-1406,-446],[-3524,143],[-3955,-642]]],"n11465398758":[48948045,2376237,[[-264,-267],[874,-581],[1344,-346],[1384,-189],[-146,203]]],"n11712376101":[48731316,2303525,[[310,-1703],[3343,-3594],[4170,-2767],[2910,-1625],[-84,266],[-556,-443],[625,-1191]]],"n12605197972":[48856652,2422758,[[322,-767],[754,-846],[1068,412],[-307,726],[-582,-571]]],"n12999106720":[48865302,2514052,[[267,-1907],[1013,97],[-479,647],[-1619,-2339],[-244,-2849],[110,-1828]]],"n13174310979":[48867877,2405510,[[371,79],[-336,825],[-808,432],[213,-668],[410,-432],[292,-235],[410,-118],[292,0]]],"n13288190534":[48939897,2029583,[[1657,1196],[-382,2176],[-2226,-1628],[-2108,-2021],[-265,-2884]]],"n13378888982":[48898495,2547868,[[473,-247],[276,1520],[-548,1441],[-391,-365]]],"n13481497009":[48900503,2553397,[[-1675,-1763],[1740,-1371],[1426,1613],[-1990,1220]]],"n13781687441":[48777629,2612042,[[1461,-757],[1736,-797],[1894,-167],[1185,-49],[1225,109],[-1019,541],[-1176,-206],[319,-482],[319,-521],[1028,-678],[1028,-915],[1421,-993]]],"n14229044755":[48874374,2356243,[[-334,3516],[-1237,3162],[-923,1473],[-844,-608],[570,-1040],[1041,609],[452,3791]]],"n14367531368":[48910708,2385863,[[-1180,986],[-1023,-309],[1607,44],[1411,1261],[-670,986]]]};
 const contextual=new WeakMap();
 const satellite84={"n10095209882":[51463479,-363472,-10000,[[-363303,51463502],[-363708,51463631],[-363635,51463720],[-363930,51463814],[-363944,51463797],[-364074,51463839],[-364153,51463742],[-364067,51463715],[-364083,51463696],[-363958,51463656],[-363942,51463676],[-363772,51463622],[-363855,51463521],[-363405,51463377]]],"n10158051418":[51426251,-569061,-10000,[[-569391,51426280],[-569292,51426129],[-568892,51426231],[-568905,51426251],[-568869,51426261],[-568954,51426391]]],"n10223800810":[30059620,31221633,-10000,[[31221474,30059580],[31221628,30059518],[31221671,30059598],[31221674,30059597],[31221719,30059682],[31221562,30059745]]],"n10226096081":[51522790,23464,-10000,[[23561,51522893],[23287,51522808],[23326,51522759],[23365,51522771],[23385,51522745],[23695,51522842],[23662,51522884],[23739,51522908],[23753,51522890],[23781,51522899],[23720,51522975],[23757,51522986],[23720,51523032],[23668,51523016],[23629,51523064],[23465,51523013]]],"n10227859582":[30056365,31246010,-10000,[[31245992,30056103],[31246038,30056405],[31245768,30056435],[31245757,30056364],[31245922,30056345],[31245917,30056313],[31245786,30056328],[31245777,30056269],[31245744,30056273],[31245734,30056202],[31245606,30056217],[31245596,30056148]]],"n10258104530":[51523030,57592,-10000,[[57492,51523103],[57775,51522618],[57915,51522649],[57903,51522670],[58002,51522693],[57959,51522766],[58021,51522780],[58055,51522721],[58017,51522713],[58036,51522682],[58149,51522707],[57869,51523188]]],"n10268709237":[51532691,51318,-10000,[[50717,51532542],[51063,51532592],[51034,51532671],[51100,51532680],[51122,51532620],[51542,51532681],[51511,51532763],[51437,51532753],[51421,51532797],[51485,51532806],[51457,51532881],[51388,51532871],[51377,51532901],[50993,51532845],[50880,51533146],[50483,51533088],[50522,51532984],[50466,51532976],[50491,51532909],[50522,51532914],[50610,51532676],[50664,51532684]]],"n10270184270":[51531087,43801,-10000,[[43531,51531061],[43620,51530838],[43697,51530850],[43690,51530870],[43749,51530879],[43723,51530943],[43789,51530953],[43762,51531019],[43797,51531025],[43829,51530947],[43928,51530963],[43955,51530896],[44295,51530949],[44267,51531019],[44228,51531013],[44217,51531040],[44256,51531046],[44207,51531166]]],"n1057833166":[30046803,31339948,-10000,[[31340217,30046216],[31340519,30046367],[31340510,30046513],[31340406,30046508],[31340399,30046626],[31340217,30046618],[31340212,30046697],[31340103,30046692],[31340095,30046815],[31339836,30046803],[31339843,30046686],[31339936,30046690],[31339947,30046518],[31340230,30046530],[31340228,30046571],[31340371,30046502],[31340295,30046499],[31340307,30046303],[31340138,30046295],[31340132,30046410],[31339872,30046398],[31339878,30046300],[31339976,30046253],[31339989,30046030],[31339956,30046028],[31339964,30045886],[31340209,30045897],[31340201,30046024],[31340291,30046164],[31340220,30046161]]],"n10599872965":[52519276,13290768,8936,[[13291166,52519171],[13290844,52519369],[13290744,52520447],[13290111,52520426],[13290048,52521112],[13288764,52521068],[13288776,52520942],[13289722,52520974],[13289785,52520298],[13290416,52520319],[13290456,52519882],[13289972,52519865],[13289980,52519779],[13290499,52519797],[13290532,52519430],[13289297,52519388],[13289278,52519595],[13288846,52519712],[13288860,52519556],[13288684,52519550],[13288693,52519455],[13289141,52519470],[13289163,52519230],[13288883,52519220],[13289002,52519382],[13288731,52519373],[13288749,52519172],[13286933,52519111],[13286881,52519668],[13286651,52519660],[13286689,52519253],[13286870,52519024]]],"n10685229405":[30067098,31390551,-10000,[[31390298,30067125],[31390477,30066988],[31390527,30067036],[31390617,30066968],[31390720,30067069],[31390637,30067132],[31390671,30067165],[31390578,30067237],[31390558,30067218],[31390522,30067246],[31390497,30067221],[31390440,30067264]]],"n10893575545":[51464419,-385091,-10000,[[-384962,51464207],[-385013,51464333],[-385119,51464316],[-385145,51464380],[-385090,51464389],[-385076,51464356],[-384979,51464371],[-385030,51464495],[-385230,51464463],[-385198,51464384],[-385232,51464378],[-385242,51464404],[-385362,51464385],[-385348,51464350],[-385426,51464338],[-385401,51464278],[-385345,51464287],[-385302,51464182],[-385125,51464210],[-385114,51464183]]],"n11035645265":[51528630,-48281,-10000,[[-48146,51528340],[-48492,51528267],[-48451,51528191],[-48057,51528274],[-48113,51528378],[-48045,51528393],[-48206,51528689],[-49148,51528491],[-49133,51528464],[-49509,51528386],[-49463,51528302],[-49016,51528396],[-49012,51528388],[-48318,51528534],[-48312,51528522],[-48251,51528535]]],"n11037392585":[51515928,-57003,-10000,[[-56540,51516277],[-57054,51516269],[-57048,51516083],[-56828,51516086],[-56831,51516187],[-56762,51516188],[-56757,51516064],[-56789,51516063],[-56786,51515956],[-57021,51515953],[-57017,51515836],[-56779,51515839],[-56779,51515853],[-56696,51515854],[-56697,51515882],[-56638,51515883],[-56639,51515901],[-56526,51515903]]],"n11073975705":[30129202,31296177,-10000,[[31296044,30129388],[31295964,30129136],[31295995,30129129],[31296076,30129077],[31296128,30129064],[31296289,30129252],[31296275,30129261],[31296283,30129288],[31296329,30129341],[31296364,30129332],[31296396,30129431],[31296277,30129460],[31296250,30129376],[31296227,30129390],[31296195,30129352]]],"n11073975805":[30131879,31282869,-10000,[[31282713,30131768],[31282950,30131717],[31283006,30131911],[31282768,30131961]]],"n11129717274":[48930364,2332689,-10000,[[2333191,48930404],[2332666,48930432],[2332663,48930405],[2332588,48930409],[2332581,48930347],[2332648,48930344],[2332637,48930260],[2333142,48930234],[2333149,48930290],[2333177,48930288]]],"n11223080879":[51466511,-101125,-10000,[[-100794,51466627],[-100915,51466759],[-101063,51466706],[-101026,51466666],[-101024,51466642],[-101327,51466534],[-101336,51466534],[-101339,51466569],[-101369,51466601],[-101401,51466600],[-101384,51466410],[-101361,51466411],[-101298,51466434],[-101340,51466432]]],"n11228293259":[30061303,31395131,-10000,[[31395441,30061517],[31395440,30061537],[31395352,30061604],[31395294,30061623],[31395225,30061554],[31395226,30061534],[31395200,30061509],[31395202,30061469],[31395173,30061440],[31395229,30061398],[31395131,30061430],[31395108,30061407],[31395037,30061430],[31395003,30061396],[31394961,30061410],[31394921,30061408],[31394885,30061373],[31394863,30061372],[31394867,30061297],[31394817,30061247],[31394806,30061221],[31394880,30061197],[31394858,30061176],[31394860,30061154],[31394835,30061098],[31394886,30061060],[31394938,30061062],[31394977,30061100],[31395022,30061102]]],"n11425379692":[48949149,2385239,-10000,[[2384978,48949185],[2385068,48949154],[2385028,48949102],[2385034,48949081],[2385251,48949008],[2385208,48948954],[2385289,48948927],[2385317,48948962],[2385308,48948991],[2385299,48948999],[2385351,48949067],[2385399,48949073],[2385422,48949102],[2385416,48949122],[2385473,48949196],[2385260,48949268],[2385242,48949284],[2385446,48949311],[2385424,48949382],[2385519,48949394],[2385537,48949403],[2385546,48949373],[2385690,48949325],[2385754,48949407],[2385633,48949447],[2384764,48949330],[2384674,48949215],[2384753,48949146],[2384780,48949150],[2384820,48949170],[2384833,48949165]]],"n11451316537":[51577689,-239087,-10000,[[-239181,51577694],[-238985,51577405],[-238847,51577441],[-238953,51577598],[-238905,51577611],[-238966,51577702],[-238771,51577753],[-238760,51577737],[-238835,51577717],[-238818,51577692],[-238739,51577713],[-238716,51577679],[-238604,51577708],[-238683,51577824]]],"n11465398758":[48948045,2376237,-10000,[[2376439,48948005],[2376387,48948152],[2375877,48948073],[2375897,48948018],[2375932,48948024],[2375965,48947932]]],"n1152871124":[30023933,31237795,-10000,[[31237581,30023797],[31238215,30023859],[31238203,30023955],[31238058,30023941],[31238049,30024010],[31237987,30024004],[31237976,30024089],[31237683,30024060],[31237689,30024017],[31237634,30024011],[31237639,30023972],[31237599,30023968],[31237605,30023925],[31237552,30023920],[31237557,30023881],[31237570,30023882]]],"n1154239892":[30019761,31268181,-10000,[[31268015,30019839],[31268114,30019710],[31268353,30019847],[31268300,30019916],[31268262,30019895],[31268217,30019955]]],"n1154239905":[30007497,31274617,-10000,[[31274564,30007514],[31274707,30007429],[31274810,30007557],[31274667,30007643]]],"n1154239909":[30018566,31267545,-10000,[[31267520,30018509],[31267614,30018559],[31267557,30018638],[31267463,30018587]]],"n11543657111":[51569602,124498,-10000,[[125841,51569721],[125808,51569849],[125658,51569861],[126594,51569955],[126575,51570028],[125835,51569954],[125310,51569995],[125467,51569804],[125411,51569798],[125393,51569870],[125270,51569858],[125295,51569760],[125258,51569756],[125220,51569903],[124986,51569879],[124951,51569706],[124897,51569700],[124880,51569765],[124763,51569754],[124781,51569682],[124732,51569667],[124715,51569732],[124611,51569722],[124593,51569635],[124501,51569748],[124546,51569762],[124531,51569819],[124337,51569799],[124305,51569643],[124083,51569621],[124068,51569546],[124069,51569544]]],"n11594278002":[30032403,31188140,-10000,[[31187997,30032373],[31188115,30032367],[31188116,30032392],[31188201,30032410],[31188209,30032536],[31188244,30032535],[31188253,30032669],[31188210,30032671],[31188214,30032738],[31188276,30032735],[31188286,30032890],[31188345,30032887],[31188347,30032927],[31188405,30032924],[31188398,30032947],[31188295,30032952],[31188286,30032983],[31188284,30032983],[31188292,30033106],[31188203,30033110],[31188193,30033146],[31188115,30033149],[31188112,30033098],[31188064,30033101],[31188045,30032821],[31188092,30032818],[31188026,30032804]]],"n11693072809":[30052586,31259507,-10000,[[31259548,30052628],[31259336,30052670],[31259290,30052498],[31259501,30052456]]],"n11693072811":[30051111,31260774,-10000,[[31260794,30051155],[31260606,30051189],[31260605,30051187],[31260539,30051198],[31260542,30051209],[31260436,30051228],[31260403,30051086],[31260601,30051050],[31260614,30051108],[31260676,30051097],[31260656,30051010],[31260755,30050993]]],"n11712376101":[48731316,2303525,-10000,[[2303758,48731399],[2303697,48731468],[2303427,48731365],[2303487,48731296]]],"n11879120263":[52429941,13464886,9482,[[13464996,52429971],[13464855,52430035],[13464701,52429910],[13464842,52429845]]],"n12125520494":[48859546,2446181,-10000,[[2445307,48859941],[2445292,48859926],[2446355,48859452],[2446453,48859547],[2446413,48859564],[2447257,48860383],[2447457,48860482],[2447490,48860514],[2447538,48860492],[2447648,48860599],[2447464,48860682],[2447370,48860591],[2447077,48860722],[2447028,48860674],[2447260,48860570],[2446293,48859631],[2445285,48860080],[2445624,48860246],[2445656,48860218],[2445744,48860261],[2445797,48860313],[2446221,48860520],[2446122,48860607],[2446074,48860583],[2446055,48860600],[2445146,48860154],[2445051,48860062],[2445068,48860047]]],"n12169889359":[51539183,-250805,-10000,[[-251163,51539217],[-250829,51539131],[-250764,51539228],[-250931,51539271],[-250867,51539366],[-250948,51539387],[-250961,51539368],[-251047,51539390]]],"n12222985658":[30086647,31345343,-10000,[[31345406,30086459],[31345619,30086538],[31345524,30086730],[31345311,30086651]]],"n12292045553":[51446551,215725,-10000,[[215793,51446448],[215879,51446649],[215748,51446671],[215663,51446470]]],"n12334312252":[29994625,31157469,-10000,[[31157350,29994701],[31157390,29994700],[31157383,29994568],[31157465,29994564],[31157357,29994536],[31157339,29994221],[31157422,29994218],[31157435,29994447],[31157460,29994374],[31157450,29994183],[31157848,29994287],[31157849,29994306],[31157704,29994724],[31157408,29994736],[31157406,29994742],[31157408,29994783],[31157442,29994792],[31157409,29994793],[31157411,29994820],[31157313,29994824],[31157321,29994979],[31157399,29994999],[31157397,29994999],[31157399,29995039],[31157276,29995007],[31157274,29994963],[31157215,29994965],[31157234,29995297],[31157127,29995270],[31157109,29994949],[31157200,29994945],[31157188,29994726],[31157354,29994769]]],"n12343874861":[30034910,31257173,-10000,[[31256936,30034374],[31256985,30034497],[31257035,30034482],[31257083,30034602],[31257080,30034603],[31257160,30034803],[31257207,30034789],[31257267,30034938],[31257183,30034964],[31257204,30035016],[31257201,30035017],[31257236,30035103],[31257115,30035139],[31257072,30035032],[31257044,30035040],[31256956,30034820],[31256868,30034847],[31256727,30034495],[31256808,30034471],[31256834,30034536],[31256819,30034541],[31256899,30034741],[31256971,30034719],[31256873,30034475],[31256830,30034488],[31256800,30034414]]],"n1240978825":[30035871,31260191,-10000,[[31260335,30036084],[31260084,30036190],[31260024,30036185],[31260030,30036130],[31260182,30036066],[31260118,30036061],[31260077,30035987],[31260081,30035951],[31260130,30035955],[31260102,30035906],[31260106,30035876],[31260123,30035869],[31260142,30035704],[31260209,30035675],[31260279,30035681],[31260245,30035968],[31260430,30035890],[31260453,30035931],[31260460,30035874],[31260613,30035810],[31260624,30035811],[31260696,30035938],[31260634,30035964],[31260632,30035983],[31260494,30035971],[31260564,30036096],[31260638,30036102],[31260605,30036116],[31260680,30036249],[31260476,30036335]]],"n1241056164":[30041119,31257437,-10000,[[31257693,30041359],[31257562,30041388],[31257554,30041359],[31257481,30041375],[31257457,30041295],[31257558,30041272],[31257546,30041233],[31257517,30041240],[31257525,30041266],[31257443,30041284],[31257415,30041190],[31257395,30041195],[31257361,30041078],[31257524,30041042],[31257535,30041078],[31257585,30041067],[31257633,30041228],[31257653,30041224]]],"n1241056176":[30039766,31256994,-10000,[[31256983,30039731],[31257045,30039713],[31257079,30039803],[31257048,30039812],[31257082,30039901],[31257034,30039914],[31257036,30039921],[31256928,30039951],[31256909,30039901],[31256902,30039903],[31256826,30039701],[31256842,30039697],[31256820,30039640],[31256936,30039607]]],"n1241056189":[30007894,31227977,-10000,[[31228033,30007956],[31227942,30008005],[31227881,30007920],[31228048,30007829],[31228150,30007969],[31228168,30007960],[31228199,30008003],[31228104,30008055]]],"n1241056193":[30002647,31227712,-10000,[[31227765,30002795],[31227987,30002869],[31228000,30002988],[31227964,30003012],[31227841,30003022],[31227836,30002972],[31227783,30003009],[31227711,30002985],[31227565,30002997],[31227554,30002892],[31227514,30002895],[31227508,30002841],[31227448,30002846],[31227443,30002797],[31227470,30002778],[31227488,30002777],[31227553,30002798],[31227549,30002765],[31227597,30002732],[31227547,30002716],[31227537,30002626],[31227548,30002601],[31227582,30002598],[31227578,30002560],[31227629,30002556],[31227642,30002527],[31227731,30002466],[31227773,30002512],[31227768,30002515],[31227785,30002674],[31227780,30002677],[31227787,30002744]]],"n1241056213":[30029636,31247251,-10000,[[31247696,30029553],[31247690,30029578],[31247678,30029576],[31247640,30029723],[31247561,30029708],[31247532,30029679],[31247497,30029705],[31247405,30029688],[31247370,30029653],[31247281,30029636],[31247226,30029677],[31247203,30029673],[31247164,30029635],[31247047,30029723],[31247002,30029679],[31247125,30029586],[31247163,30029593],[31247177,30029608],[31247291,30029630],[31247259,30029598],[31247149,30029577],[31247076,30029504],[31247080,30029489],[31247116,30029496],[31247147,30029527],[31247162,30029470],[31247241,30029485],[31247253,30029440],[31247291,30029447],[31247326,30029482]]],"n1241056217":[30029162,31246126,-10000,[[31246214,30029067],[31246324,30029201],[31246102,30029338],[31245992,30029204]]],"n1241056222":[30008779,31229591,-10000,[[31229762,30009037],[31229526,30009048],[31229522,30008981],[31229429,30008985],[31229425,30008931],[31229581,30008925],[31229578,30008883],[31229527,30008885],[31229524,30008820],[31229478,30008822],[31229481,30008867],[31229392,30008871],[31229382,30008700],[31229487,30008695],[31229489,30008731],[31229556,30008728],[31229557,30008756],[31229622,30008753],[31229619,30008705],[31229672,30008702],[31229682,30008876],[31229717,30008874],[31229721,30008944],[31229756,30008942]]],"n1244550034":[30052968,31260732,-10000,[[31260534,30052985],[31260533,30052940],[31260600,30052938],[31260599,30052920],[31260803,30052915],[31260805,30052992],[31260811,30052992],[31260812,30053043],[31260657,30053046],[31260654,30052970],[31260598,30052971],[31260598,30052984]]],"n1244550075":[30051670,31263733,-10000,[[31263692,30051637],[31263909,30051601],[31263936,30051724],[31263861,30051737],[31263880,30051821],[31263841,30051827],[31263852,30051875],[31263652,30051909],[31263620,30051766],[31263659,30051759],[31263654,30051737],[31263726,30051725],[31263714,30051671],[31263700,30051673]]],"n1259516979":[30040436,31262038,-10000,[[31262082,30040653],[31262116,30040686],[31262064,30040724],[31261887,30040544],[31262063,30040414],[31262207,30040561]]],"n12605197972":[48856652,2422758,-10000,[[2422922,48855858],[2424151,48855941],[2424057,48856550],[2424104,48856554],[2424097,48856601],[2423938,48856590],[2423975,48856352],[2423592,48856327],[2423610,48856215],[2424016,48856242],[2424037,48856106],[2423657,48856081],[2423669,48856004],[2423467,48855990],[2423411,48856355],[2423307,48856348],[2423331,48856195],[2423259,48856190],[2423242,48856300],[2423131,48856292],[2423156,48856133],[2422897,48856194],[2422858,48856443],[2423095,48856459],[2422850,48856517],[2422897,48856520],[2422839,48856896],[2422688,48856886],[2422835,48855934],[2423000,48855945],[2423007,48855896],[2422917,48855890]]],"n12729760351":[30011119,31222828,-10000,[[31222696,30011372],[31222714,30011090],[31222880,30011098],[31222876,30011159],[31222933,30011022],[31223111,30011030],[31223108,30011029],[31223106,30011029],[31223110,30010969],[31223150,30010971],[31223086,30010952],[31223081,30010966],[31222943,30010959],[31222954,30010785],[31223143,30010794],[31223154,30010620],[31223442,30010634],[31223426,30010887],[31223221,30010877],[31223186,30010867],[31223182,30010937],[31223185,30010938],[31223405,30010949],[31223393,30011131],[31223023,30011113],[31223020,30011167],[31223202,30011176],[31223205,30011130],[31223424,30011140],[31223407,30011405]]],"n12730196526":[30012931,31224712,-10000,[[31224743,30012823],[31224896,30012823],[31224896,30012964],[31224612,30012964],[31224612,30012911],[31224743,30012911]]],"n12730239172":[30013789,31223944,-10000,[[31224000,30013759],[31223994,30014009],[31223813,30014006],[31223813,30014011],[31223768,30014010],[31223769,30013952],[31223723,30013951],[31223725,30013861],[31223690,30013860],[31223693,30013754]]],"n12732127599":[30011852,31224826,-10000,[[31224881,30011833],[31224872,30012021],[31224767,30012017],[31224769,30011986],[31224706,30011984],[31224705,30012015],[31224607,30012011],[31224609,30011967],[31224566,30011966],[31224568,30011926],[31224615,30011928],[31224617,30011886],[31224614,30011886],[31224617,30011821],[31224755,30011826],[31224755,30011829]]],"n12732137013":[30012719,31225740,-10000,[[31225790,30012747],[31225672,30012750],[31225669,30012678],[31225788,30012675]]],"n12732149472":[30065596,31262321,-10000,[[31262257,30065380],[31262304,30065398],[31262361,30065374],[31262374,30065349],[31262417,30065331],[31262461,30065244],[31262390,30065274],[31262356,30065214],[31262424,30065185],[31262431,30065170],[31262583,30065107],[31262617,30065169],[31262551,30065196],[31262588,30065262],[31262633,30065243],[31262795,30065532],[31262604,30065613],[31262499,30065427],[31262416,30065463],[31262482,30065581],[31262425,30065605],[31262539,30065648],[31262497,30065731],[31262289,30065651],[31262332,30065567],[31262276,30065467],[31262290,30065439]]],"n12734613100":[30046780,31254445,-10000,[[31254248,30046514],[31254475,30046444],[31254597,30046743],[31254528,30046764],[31254636,30047026],[31254425,30047092],[31254353,30046917],[31254426,30046894],[31254415,30046866],[31254327,30046893],[31254267,30046747],[31254336,30046726]]],"n12734648690":[30039214,31248135,-10000,[[31248250,30039269],[31248072,30039321],[31248046,30039256],[31248007,30039268],[31247991,30039226],[31248042,30039211],[31248033,30039188],[31248199,30039140]]],"n12757104601":[48899383,2352111,-10000,[[2349716,48899480],[2349724,48899313],[2350962,48899336],[2350964,48899296],[2351100,48899298],[2351099,48899334],[2351190,48899336],[2351191,48899307],[2351298,48899309],[2351297,48899336],[2351413,48899338],[2351414,48899310],[2351516,48899312],[2351514,48899350],[2352085,48899361],[2352086,48899337],[2352123,48899337],[2352122,48899371],[2352151,48899371],[2352144,48899527]]],"n12830228966":[51557833,-246931,-10000,[[-247119,51557798],[-247018,51557731],[-246781,51557871],[-246882,51557937]]],"n12839646448":[30103603,31213453,-10000,[[31213407,30103758],[31213374,30103729],[31213338,30103759],[31213283,30103711],[31213314,30103685],[31213273,30103650],[31213529,30103430],[31213604,30103496],[31213574,30103522],[31213627,30103569]]],"n1290899327":[51492453,-187687,-10000,[[-188637,51491952],[-187404,51492310],[-187505,51492445],[-187594,51492444],[-187596,51492498],[-187852,51492424],[-187777,51492325],[-187931,51492323],[-187934,51492401],[-188068,51492362],[-188065,51492282],[-188100,51492328],[-188101,51492355],[-188302,51492296],[-188204,51492298],[-188203,51492267],[-188193,51492253],[-188116,51492275],[-188114,51492209],[-188284,51492207],[-188313,51492198],[-188312,51492151],[-188384,51492130],[-188416,51492172],[-188473,51492171],[-188478,51492178],[-188274,51492237],[-188275,51492241],[-188316,51492296],[-188792,51492158]]],"n12995998681":[30035164,31212373,-10000,[[31212071,30035174],[31212096,30034975],[31212084,30034974],[31212100,30034850],[31212234,30034863],[31212229,30034900],[31212264,30034903],[31212257,30034953],[31212227,30034951],[31212219,30035010],[31212444,30035032],[31212422,30035208]]],"n12999022001":[51338834,-266812,-10000,[[-266880,51338719],[-266726,51338752],[-266761,51338817],[-266733,51338822],[-266774,51338898],[-266817,51338889],[-266846,51338941],[-266984,51338912]]],"n13039856634":[30015719,31229912,-10000,[[31229613,30015749],[31229617,30015635],[31229665,30015637],[31229637,30015596],[31229413,30015591],[31229415,30015527],[31229375,30015526],[31229353,30015494],[31229354,30015466],[31229379,30015467],[31229418,30015446],[31229435,30015470],[31229504,30015472],[31229504,30015489],[31229531,30015529],[31229699,30015533],[31229744,30015597],[31229744,30015599],[31229762,30015625],[31229741,30015636],[31229795,30015638],[31229814,30015666],[31229903,30015668],[31229980,30015629],[31230023,30015630],[31230019,30015760]]],"n13060164156":[30010313,31224903,-10000,[[31224971,30010421],[31224756,30010416],[31224760,30010298],[31224975,30010304]]],"n1310649550":[48905392,2381900,-10000,[[2382766,48905520],[2382090,48905577],[2382072,48905482],[2382037,48905467],[2381942,48905475],[2381928,48905489],[2381892,48905474],[2381859,48905477],[2381884,48905603],[2381578,48905629],[2381547,48905471],[2381606,48905412],[2381634,48905409],[2381661,48905382],[2381657,48905361],[2381506,48905296],[2381653,48905148],[2381675,48905147],[2381860,48904960],[2381916,48904985],[2381921,48905006],[2381947,48905004],[2382029,48905039],[2382076,48905282],[2382438,48905252],[2382449,48905309],[2382721,48905286]]],"n13174310979":[48867877,2405510,-10000,[[2404459,48868523],[2404751,48868139],[2404856,48868209],[2404764,48868269],[2405176,48868404],[2405358,48868163],[2405246,48868089],[2405039,48868224],[2404814,48868075],[2405405,48867688],[2405594,48867814],[2405552,48868073],[2405348,48867938],[2405307,48867965],[2405546,48868123],[2405473,48868219],[2405604,48868262],[2405430,48868492],[2405565,48868582],[2405309,48868749],[2405466,48868853],[2405452,48868942],[2405382,48869034],[2405205,48868976],[2405161,48869005],[2405067,48868943],[2405169,48868877],[2405102,48868833],[2404989,48868907],[2404845,48868811],[2404870,48868795]]],"n13182026849":[30015673,31228890,-10000,[[31229102,30015578],[31229150,30015565],[31229179,30015567],[31229177,30015605],[31229189,30015640],[31229140,30015653],[31229143,30015663],[31229138,30015738],[31229124,30015742],[31228944,30015732],[31228933,30015698],[31228877,30015713],[31228854,30015711],[31228839,30015669],[31228843,30015618],[31228873,30015610],[31229001,30015617],[31228982,30015622],[31229021,30015624],[31229020,30015634],[31229034,30015674],[31229096,30015658]]],"n13184998611":[30020065,31229790,-10000,[[31229993,30019778],[31230029,30019915],[31229925,30019936],[31229915,30019898],[31229864,30019908],[31229918,30020111],[31229798,30020135],[31229787,30020094],[31229744,30020103],[31229729,30020049],[31229788,30020037],[31229766,30019955],[31229731,30019962],[31229721,30019925],[31229705,30019928],[31229682,30019840]]],"n13190533839":[30018690,31225593,-10000,[[31225824,30018557],[31225853,30018758],[31225649,30018780],[31225656,30018826],[31225625,30018829],[31225632,30018877],[31225386,30018904],[31225381,30018866],[31225324,30018872],[31225311,30018778],[31225407,30018768],[31225384,30018604]]],"n13288190534":[48939897,2029583,9732,[[2030191,48939901],[2029783,48939791],[2029558,48940150],[2029283,48940076],[2029523,48939691],[2029608,48939714],[2029685,48939592],[2030284,48939754]]],"n13305548488":[29984306,31331592,-10000,[[31331284,29984045],[31331410,29984063],[31331416,29984029],[31331523,29984044],[31331579,29984113],[31331629,29984120],[31331690,29984195],[31331687,29984209],[31331652,29984230],[31331696,29984237],[31331749,29984302],[31331722,29984319],[31331714,29984361],[31331665,29984391],[31331661,29984413],[31331597,29984452],[31331487,29984317],[31331516,29984299],[31331436,29984201],[31331424,29984265],[31331360,29984304],[31331322,29984258],[31331261,29984249],[31331270,29984203],[31331226,29984196],[31331259,29984177]]],"n13334155860":[29985098,31207417,-10000,[[31207362,29984855],[31207534,29984837],[31207541,29984885],[31207578,29984896],[31207535,29985007],[31207539,29985038],[31207524,29985078],[31207539,29985082],[31207682,29985067],[31207708,29985074],[31207689,29985125],[31207500,29985144],[31207476,29985137],[31207408,29985144],[31207341,29985125],[31207333,29985072],[31207346,29985038],[31207347,29985043],[31207375,29984971],[31207370,29984935],[31207372,29984927]]],"n13334192107":[29975552,31175801,-10000,[[31175724,29975422],[31176017,29975533],[31175897,29975773],[31175604,29975663]]],"n13334192108":[29984986,31183373,-10000,[[31183242,29985022],[31183304,29984886],[31183462,29984940],[31183394,29985088],[31183287,29985052],[31183293,29985040]]],"n13334195566":[29980378,31231481,-10000,[[31231404,29980336],[31231449,29980345],[31231466,29980286],[31231586,29980312],[31231559,29980406],[31231517,29980397],[31231500,29980459],[31231376,29980433]]],"n13336042302":[29965175,31147500,-10000,[[31147439,29965071],[31147634,29965179],[31147474,29965397],[31147279,29965290]]],"n13378888982":[48898495,2547868,9506,[[2547926,48898541],[2547611,48898554],[2547604,48898479],[2547611,48898479],[2547564,48898392],[2547585,48898357],[2547597,48898379],[2547704,48898354],[2547706,48898375],[2547730,48898335],[2547869,48898303],[2547773,48898278],[2547768,48898224],[2547824,48898221],[2547822,48898198],[2547886,48898196],[2547938,48898292],[2547973,48898235],[2547935,48898225],[2548021,48898205],[2548033,48898335],[2548099,48898333],[2548102,48898368],[2548142,48898367],[2548157,48898522],[2547943,48898531],[2547934,48898433],[2548045,48898428],[2548040,48898379],[2547911,48898384]]],"n13383471802":[51553373,-52897,-10000,[[-53017,51553136],[-52767,51553199],[-53009,51553572],[-53103,51553548],[-53158,51553557],[-53054,51553583],[-53134,51553705],[-53163,51553698],[-53187,51553735],[-53298,51553753],[-53224,51553771],[-53263,51553831],[-53273,51553829],[-53300,51553870],[-53420,51553889],[-53340,51553909],[-53372,51553958],[-53432,51553942],[-53479,51553950],[-53391,51553972],[-53414,51554006],[-53522,51554023],[-53449,51554042],[-53488,51554102],[-53501,51554099],[-53539,51554157],[-53613,51554139],[-53618,51554148],[-53666,51554136]]],"n13387122101":[51529361,-46619,-10000,[[-46177,51529501],[-46734,51529381],[-46703,51529326],[-45500,51529586],[-45546,51529668],[-46193,51529529]]],"n13437720452":[51490156,-96655,-10000,[[-96413,51489654],[-95943,51489751],[-95979,51489819],[-96043,51489806],[-96085,51489885],[-96183,51489865],[-96152,51489806],[-96177,51489801],[-96254,51489945],[-96254,51489948],[-96220,51489955],[-96226,51490028],[-96039,51490034],[-96013,51489984],[-95737,51489993],[-95672,51489869],[-95738,51489855],[-95724,51489829],[-95580,51489859],[-95712,51490107],[-95776,51490105],[-95801,51490151],[-96062,51490097],[-96173,51490307],[-96258,51490290],[-96248,51490179],[-96283,51490178],[-96347,51490299],[-96488,51490270],[-96565,51490417],[-96793,51490370]]],"n13478914593":[51656373,-201202,-10000,[[-200937,51656472],[-201030,51656477],[-201031,51656470],[-201369,51656490],[-201407,51656235],[-201341,51656231],[-201333,51656283],[-201097,51656270],[-201109,51656196],[-201231,51656203],[-201239,51656150],[-200988,51656135]]],"n13481497009":[48900503,2553397,9920,[[2553110,48900382],[2553583,48900354],[2553621,48900625],[2553147,48900653]]],"n13503691301":[51594403,59368,-10000,[[59527,51594387],[59432,51594492],[59342,51594461],[59270,51594540],[59148,51594498],[59315,51594313]]],"n13512667712":[51511506,-9810,-10000,[[-10969,51511430],[-9331,51511504],[-9272,51511517],[-9293,51511697],[-9364,51511693],[-9354,51511608],[-9382,51511601],[-9778,51511584],[-9783,51511629],[-9788,51511638],[-9987,51511629],[-9984,51511606],[-10126,51511600],[-10132,51511658],[-10056,51511661],[-10058,51511677],[-9995,51511680],[-10002,51511733],[-9969,51511740],[-9959,51511723],[-9954,51511682],[-9850,51511687],[-9863,51511798],[-10412,51511774],[-10558,51511741],[-10566,51511754],[-10631,51511751],[-10750,51511725],[-10757,51511736],[-11004,51511725]]],"n13531497017":[51429957,-101687,-10000,[[-102720,51430268],[-102724,51430053],[-102369,51430050],[-102369,51430052],[-102297,51430051],[-102272,51429999],[-102210,51430011],[-102163,51430010],[-102103,51430022],[-102103,51429997],[-102087,51430000],[-102083,51430213],[-102024,51430212],[-101929,51430230],[-101904,51430181],[-102019,51430181],[-102059,51430174],[-102060,51430142],[-101973,51430142],[-101959,51430114],[-101833,51430113],[-101931,51430095],[-101932,51430052],[-101886,51430052],[-101888,51429974],[-101927,51429966],[-101893,51429898],[-101641,51429946],[-101808,51430287],[-102085,51430234],[-102099,51430263]]],"n13550935676":[30013237,31281736,-10000,[[31281701,30013263],[31281889,30013074],[31282030,30013178],[31281842,30013368]]],"n13565673203":[30037519,31203907,-10000,[[31203865,30037367],[31204015,30037392],[31203983,30037538],[31203833,30037513]]],"n13599560425":[51550431,48022,-10000,[[47722,51550704],[47891,51550263],[47895,51550259],[47909,51550261],[47953,51550146],[48275,51550194],[48231,51550309],[48127,51550294],[48105,51550350],[48072,51550346],[48052,51550400],[48075,51550403],[48145,51550429],[48130,51550468],[48109,51550491],[48089,51550484],[48017,51550671],[48051,51550683],[48030,51550707],[48071,51550721],[48107,51550727],[48138,51550738],[48163,51550711],[48325,51550735],[48345,51550714],[48401,51550734],[48416,51550736],[48343,51550927],[48120,51550894],[48131,51550863],[48191,51550872]]],"n13606717615":[51321725,-550180,-10000,[[-549803,51321800],[-549861,51321865],[-550114,51321776],[-550175,51321844],[-550354,51321781],[-550235,51321648]]],"n13671446726":[30001233,31191102,-10000,[[31191191,30001602],[31190524,30001549],[31190559,30001211],[31190683,30001221],[31190695,30001115],[31191148,30001151],[31191129,30001332],[31191218,30001339]]],"n13704195238":[30118168,31340456,-10000,[[31340414,30118006],[31340534,30118042],[31340475,30118191],[31340354,30118156]]],"n1373306821":[30084370,31330330,-10000,[[31330070,30084476],[31330033,30084404],[31330033,30084404],[31329991,30084322],[31330165,30084255],[31330201,30084258],[31330182,30084265],[31330265,30084271],[31330303,30084344],[31330356,30084348],[31330411,30084456],[31330312,30084494]]],"n13803264702":[51518442,-166453,-10000,[[-165396,51518683],[-165634,51518812],[-165628,51518817],[-165710,51518861],[-165766,51518821],[-166013,51518955],[-166372,51518698],[-166355,51518688],[-166532,51518562],[-166495,51518542],[-166538,51518511],[-166606,51518547],[-166653,51518513],[-166626,51518498],[-167121,51518144],[-167053,51518108],[-167132,51518051],[-166647,51517789]]],"n13859056955":[51492363,-83599,-10000,[[-83468,51492332],[-83730,51492555],[-83969,51492446],[-83859,51492353],[-83783,51492387],[-83680,51492299],[-83702,51492289],[-83731,51492314],[-83886,51492243],[-83843,51492206],[-83881,51492189],[-84021,51492308],[-83949,51492341],[-84027,51492406],[-84209,51492323],[-83904,51492063],[-83795,51492113],[-83848,51492159]]],"n13859056964":[51490791,-81488,-10000,[[-81397,51490754],[-82034,51491248],[-82251,51491139],[-82092,51491016],[-82066,51491029],[-81588,51490658]]],"n13942619957":[29991319,31145854,-10000,[[31145746,29991347],[31145773,29991258],[31146007,29991312],[31145980,29991401]]],"n14019871418":[51594351,62025,-10000,[[62104,51594343],[61974,51594455],[61872,51594409],[62042,51594263],[62021,51594254],[62059,51594221],[62157,51594265],[62119,51594298],[62200,51594334],[62160,51594368]]],"n14097334088":[30064176,31244687,-10000,[[31244658,30063785],[31244690,30063909],[31244719,30063903],[31244733,30063959],[31244697,30063966],[31244762,30064217],[31244689,30064231],[31244659,30064111],[31244597,30064123],[31244558,30063971],[31244480,30063986],[31244454,30063886],[31244398,30063897],[31244382,30063833],[31244435,30063823],[31244450,30063880],[31244515,30063868],[31244502,30063815]]],"n14097365965":[30061409,31243721,-10000,[[31243692,30061611],[31243620,30061345],[31243512,30061367],[31243446,30061125],[31243595,30061095],[31243658,30061325],[31243671,30061329],[31243748,30061313],[31243708,30061167],[31243664,30061176],[31243637,30061075],[31243886,30061024],[31243889,30061025],[31243938,30061015],[31244198,30061089],[31244233,30061216],[31244275,30061228],[31244345,30061487],[31244341,30061499],[31244451,30061905],[31244514,30061923],[31244579,30062163],[31244278,30062225],[31244084,30061512],[31244076,30061533]]],"n14099245941":[30042381,31211139,-10000,[[31211042,30042289],[31211102,30042315],[31211114,30042294],[31211262,30042359],[31211170,30042518],[31211208,30042534],[31211170,30042600],[31210945,30042502],[31210976,30042450],[31210954,30042440]]],"n14107186503":[30037183,31212745,-10000,[[31212888,30037187],[31212731,30037312],[31212549,30037141],[31212641,30037068],[31212702,30037126],[31212778,30037065],[31212845,30037128],[31212887,30037095],[31212920,30037126],[31212868,30037168]]],"n14108088480":[30030938,31215291,-10000,[[31215291,30030884],[31215337,30030925],[31215283,30030970],[31215237,30030929]]],"n14114073173":[30047058,31269886,-10000,[[31269634,30047017],[31269817,30046813],[31270120,30047016],[31270082,30047059],[31270156,30047109],[31270029,30047251],[31269922,30047179],[31269904,30047199]]],"n14116128092":[29975521,31164548,-10000,[[31164481,29975991],[31164276,29976074],[31164328,29975911],[31164260,29975895],[31164243,29975950],[31164191,29975937],[31164150,29976064],[31163997,29976126],[31164463,29974652],[31164560,29974675],[31164508,29974840],[31164569,29974855],[31164382,29975448],[31164434,29975545],[31164831,29974290],[31165096,29974353],[31165103,29974415],[31165059,29974432],[31165051,29974358],[31164897,29974322],[31164849,29974474],[31164896,29974485],[31164849,29974633],[31164965,29974661],[31164829,29974716],[31164814,29974761],[31164905,29974931],[31164882,29975007],[31164801,29975013],[31164764,29975130],[31164753,29975131]]],"n14116154117":[30044751,31260676,-10000,[[31260492,30044177],[31260725,30044091],[31260738,30044117],[31260763,30044117],[31260842,30044275],[31260798,30044276],[31260801,30044354],[31260753,30044333],[31260742,30044336],[31260763,30044379],[31260850,30044377],[31260772,30044508],[31260824,30044507],[31260859,30044577],[31260788,30044603],[31260760,30044545],[31260731,30044555],[31260762,30044618],[31260713,30044619],[31260731,30044654],[31260785,30044653],[31260851,30044785],[31260815,30044798],[31260817,30044854],[31260610,30044931],[31260449,30044606],[31260559,30044603],[31260591,30044667],[31260685,30044632],[31260617,30044495],[31260464,30044551],[31260502,30044489]]],"n14116244164":[30050698,31263219,-10000,[[31263301,30050839],[31263148,30050856],[31263153,30050893],[31262923,30050994],[31262773,30050737],[31262721,30050743],[31262625,30050785],[31262534,30050795],[31262521,30050704],[31262469,30050710],[31262455,30050616],[31262587,30050601],[31262619,30050656],[31262664,30050636],[31262620,30050560],[31262756,30050545],[31262817,30050650],[31262810,30050601],[31262771,30050534],[31262989,30050510],[31263001,30050589],[31263062,30050693],[31263048,30050601],[31263068,30050635],[31263100,30050621],[31263094,30050584],[31263048,30050589],[31263036,30050507],[31263094,30050501],[31263164,30050621],[31263267,30050609]]],"n14124205770":[29988370,31144120,-10000,[[31143730,29988349],[31143970,29987982],[31144062,29988027],[31143984,29988146],[31144026,29988166],[31144022,29988174],[31144064,29988194],[31144078,29988173],[31144322,29988293],[31144163,29988536],[31144033,29988472],[31144020,29988492]]],"n14124243665":[29997186,31157954,-10000,[[31157725,29997625],[31157804,29997365],[31157796,29997087],[31157811,29997037],[31158046,29997091],[31157968,29997093],[31158048,29997111],[31158050,29997175],[31158022,29997266],[31157979,29997267],[31157961,29997324],[31157961,29997327],[31158008,29997338],[31157931,29997590],[31157930,29997546],[31157894,29997663],[31157878,29997664],[31157766,29997638],[31157782,29997638]]],"n14124244541":[30010958,31204652,-10000,[[31205233,30011047],[31205180,30011250],[31204967,30011208],[31204995,30011103],[31205016,30011092],[31204987,30011051],[31204958,30011045],[31204910,30011227],[31204842,30011214],[31204832,30011252],[31204717,30011230],[31204679,30011176],[31204660,30011247],[31204579,30011231],[31204546,30011185],[31204592,30011161],[31204602,30011123],[31204550,30011113],[31204545,30011131],[31204447,30011111],[31204470,30011022],[31204500,30011007],[31204562,30011019],[31204497,30010927],[31204503,30010906],[31204463,30010898],[31204524,30010866],[31204870,30010935],[31204840,30011049],[31204950,30010991]]],"n14124349574":[30005605,31179369,-10000,[[31179255,30005485],[31179346,30005504],[31179336,30005542],[31179437,30005562],[31179407,30005675],[31179125,30005617],[31179151,30005520],[31179240,30005538]]],"n14125016372":[29978987,31150835,-10000,[[31150838,29979057],[31150770,29979046],[31150761,29979085],[31150712,29979077],[31150758,29978867],[31150875,29978887]]],"n14128693144":[29992077,31133064,-10000,[[31132946,29992015],[31133110,29992011],[31133113,29992124],[31132950,29992129]]],"n14128707319":[29990821,31133910,-10000,[[31133904,29990713],[31133993,29990754],[31133828,29991017],[31133740,29990976]]],"n14136936419":[30013820,31198206,-10000,[[31198292,30013776],[31198294,30013906],[31197990,30013911],[31197987,30013767],[31198251,30013762],[31198251,30013776]]],"n14155947747":[30105470,31340058,-10000,[[31339827,30105443],[31339899,30105318],[31340111,30105410],[31340039,30105535]]],"n14156291589":[30098082,31344481,-10000,[[31344915,30097531],[31344125,30098604],[31343789,30098582],[31343872,30098469],[31344055,30098481],[31344086,30098439],[31344037,30098371],[31344130,30098377],[31344179,30098311],[31344156,30098280],[31344198,30098222],[31344254,30098253],[31344339,30098137],[31344009,30097955],[31344106,30097823],[31344136,30097825],[31344090,30097888],[31344391,30098054],[31344566,30097817],[31344511,30097741],[31344549,30097743],[31344847,30097583],[31344818,30097543],[31344779,30097595],[31344348,30097358],[31344354,30097292],[31344324,30097334],[31344248,30097292],[31344351,30097236],[31344812,30097490],[31344809,30097522],[31344854,30097498]]],"n14158343182":[30000433,31331156,-10000,[[31330783,30000477],[31330846,30000294],[31330946,30000320],[31330974,30000240],[31331472,30000369],[31331386,30000618],[31331063,30000534],[31331058,30000549]]],"n14164696141":[29992438,31134689,-10000,[[31134742,29992285],[31134806,29992463],[31134784,29992469],[31134820,29992570],[31134652,29992616],[31134551,29992336]]],"n14165006671":[30011714,31138612,-10000,[[31138490,30011593],[31138610,30011558],[31138623,30011589],[31138755,30011551],[31138785,30011627],[31138667,30011661],[31138709,30011771],[31138575,30011810]]],"n14178877175":[51513290,-134533,-10000,[[-133736,51512975],[-134509,51514033],[-134735,51513969],[-134429,51513551],[-134437,51513586],[-134437,51513586],[-134416,51513557],[-134432,51513524],[-134399,51513518],[-134423,51513467],[-134477,51513477],[-134811,51513935],[-135040,51513870],[-134463,51513081],[-134348,51513060],[-134339,51513080],[-134413,51513073],[-134323,51513098],[-134354,51513104],[-134311,51513195],[-134314,51513208],[-134095,51513228],[-134091,51513211],[-134179,51513186],[-134195,51513151],[-134160,51513145],[-134095,51513056],[-134071,51513058],[-134040,51513016],[-134264,51512952],[-134187,51512847]]],"n14197354807":[30010516,31224648,-10000,[[31224316,30010166],[31224528,30010174],[31224528,30010176],[31224710,30010184],[31224704,30010297],[31224653,30010295],[31224648,30010381],[31224715,30010384],[31224704,30010595],[31224550,30010588],[31224561,30010384],[31224498,30010382],[31224502,30010312],[31224486,30010312],[31224482,30010370],[31224306,30010363]]],"n14197354828":[30111256,31329713,-10000,[[31329319,30111386],[31329479,30111238],[31329473,30111233],[31329596,30111119],[31329791,30111277],[31329644,30111412],[31329773,30111516],[31329636,30111643]]],"n14202583111":[29978490,31401570,-10000,[[31401730,29978583],[31401619,29978719],[31401459,29978620],[31401442,29978640],[31401387,29978606],[31401412,29978575],[31401368,29978548],[31401397,29978512],[31401353,29978485],[31401445,29978372],[31401500,29978406],[31401518,29978385],[31401678,29978484],[31401641,29978528]]],"n14205344029":[30009952,31136409,-10000,[[31136217,30010367],[31136067,30010306],[31136013,30010330],[31136020,30010240],[31135898,30010191],[31136039,30009930],[31136066,30009918],[31136070,30009854],[31136075,30009861],[31136154,30009715],[31136323,30009640],[31136354,30009642],[31136493,30009879],[31136368,30010110],[31136422,30010202],[31136585,30009899],[31136703,30009947],[31136498,30010327],[31136304,30010248],[31136253,30010342],[31136405,30010404],[31136322,30010558],[31136349,30010569],[31136346,30010610],[31136287,30010718],[31136247,30010736],[31136148,30010730],[31136126,30010693],[31136206,30010544],[31136137,30010516]]],"n14229044755":[48874374,2356243,-10000,[[2355430,48874291],[2355365,48874146],[2356620,48873902],[2356836,48874384],[2356853,48874337],[2356932,48874513],[2356814,48874536],[2356758,48874528],[2356763,48874527],[2356654,48874509],[2356646,48874530],[2356313,48874477],[2356303,48874455],[2355872,48874387],[2355852,48874343],[2355642,48874310],[2355602,48874318]]],"n14256266226":[51652576,-80461,-10000,[[-80372,51652383],[-79905,51652384],[-79905,51652449],[-79983,51652449],[-79983,51652469],[-80074,51652469],[-80074,51652462],[-80268,51652462],[-80269,51652668],[-80317,51652668],[-80317,51652687],[-80521,51652687],[-80521,51652626],[-80561,51652626],[-80559,51652378],[-80372,51652378]]],"n14301357800":[30045758,31339371,-10000,[[31339083,30045808],[31339096,30045688],[31339380,30045711],[31339367,30045831]]],"n14367531368":[48910708,2385863,-10000,[[2386824,48910649],[2385618,48910746],[2385597,48910633],[2386034,48910598],[2386008,48910461],[2385961,48910440],[2385950,48910381],[2385829,48910390],[2385833,48910412],[2385711,48910527],[2385586,48910470],[2385716,48910347],[2385779,48910341],[2385775,48910319],[2385810,48910316],[2385802,48910276],[2385924,48910266],[2385940,48910353],[2386191,48910333],[2386137,48910045],[2386169,48910042],[2386161,48910001],[2386394,48909982],[2386382,48909916],[2386575,48909900],[2386579,48909923],[2386632,48909919],[2386612,48909815],[2386746,48909804],[2386785,48909822],[2386849,48910168],[2386736,48910177]]],"n14404117120":[30111283,31341294,-10000,[[31341084,30111265],[31341259,30111102],[31341399,30111214],[31341411,30111203],[31341492,30111268],[31341476,30111284],[31341508,30111310],[31341339,30111469]]],"n14404396224":[30113106,31338666,-10000,[[31338756,30113093],[31338673,30113156],[31338674,30113176],[31338636,30113206],[31338579,30113208],[31338518,30113148],[31338480,30113149],[31338454,30113124],[31338498,30113090],[31338436,30113030],[31338432,30112947],[31338464,30112946],[31338461,30112892],[31338587,30112887],[31338586,30112867],[31338661,30112864],[31338663,30112909],[31338737,30112981],[31338716,30112997],[31338753,30113034]]],"n14423365164":[30101092,31379100,-10000,[[31378984,30101002],[31379083,30100909],[31379233,30101027],[31379134,30101121]]],"n1444905199":[29966355,31174376,-10000,[[31174222,29966289],[31174313,29966244],[31174416,29966400],[31174313,29966451],[31174245,29966348],[31174257,29966342]]],"n14454254299":[30125943,31288721,-10000,[[31288594,30125715],[31288648,30125704],[31288670,30125779],[31288728,30125767],[31288800,30126020],[31288754,30126029],[31288779,30126117],[31288708,30126132],[31288689,30126066],[31288694,30126065]]],"n14498777211":[30022076,31366759,-10000,[[31366629,30022061],[31366785,30021932],[31366916,30022051],[31366761,30022180]]],"n1479227949":[30066718,31349432,-10000,[[31349590,30066459],[31349546,30066814],[31349303,30066791],[31349303,30066789],[31349173,30066777],[31349197,30066589],[31349307,30066599],[31349306,30066611],[31349353,30066615],[31349376,30066438]]],"n1642286441":[30110322,31309549,-10000,[[31309773,30110241],[31309505,30110462],[31309429,30110393],[31309489,30110344],[31309462,30110319],[31309560,30110238],[31309541,30110221],[31309650,30110130]]],"n1788276382":[29981767,31315691,-10000,[[31315609,29981480],[31315890,29981156],[31315978,29981143],[31315958,29981040],[31316118,29980856],[31316191,29980845],[31316278,29981295],[31316484,29981265],[31316540,29981345],[31316668,29981327],[31317058,29983347],[31316878,29983373],[31316843,29983190],[31316780,29983199],[31316828,29983447],[31315594,29983626],[31315460,29982935],[31315677,29982904],[31315656,29982793],[31315645,29982795],[31315656,29982849],[31315564,29982862],[31315528,29982674],[31315622,29982661],[31315603,29982564],[31315487,29982581],[31315376,29982422],[31315341,29982427],[31315286,29982143],[31315748,29982076],[31315642,29981526]]],"n1920560698":[30048331,31191309,-10000,[[31191086,30048059],[31191134,30048062],[31191143,30047942],[31191187,30047944],[31191189,30047924],[31191397,30047936],[31191386,30048084],[31191357,30048083],[31191350,30048170],[31191375,30048172],[31191362,30048347],[31191319,30048344],[31191316,30048388],[31191093,30048375],[31191098,30048308],[31191067,30048307]]],"n1927126655":[29985470,31236067,-10000,[[31235621,29985601],[31235585,29985488],[31235650,29985473],[31235565,29985202],[31235645,29985212],[31235634,29985278],[31235706,29985318],[31235674,29985215],[31235764,29985226],[31235732,29985427],[31235794,29985434],[31235764,29985340],[31235829,29985348],[31235822,29985395],[31235854,29985413],[31235866,29985336],[31235968,29985349],[31235974,29985367],[31236094,29985338],[31236147,29985507],[31236197,29985495],[31236298,29985550],[31236199,29985687],[31236050,29985606],[31236034,29985629],[31235989,29985623],[31235996,29985577],[31235813,29985478],[31235827,29985524],[31235891,29985532],[31235874,29985632]]],"n1954835300":[29987761,31214220,-10000,[[31213777,29987761],[31214098,29987705],[31214098,29987707],[31214270,29987677],[31214303,29987822],[31214225,29987836],[31214231,29987866],[31214082,29987892],[31214060,29987798],[31213965,29987814],[31213965,29987817],[31213796,29987846]]],"n1954843317":[29992107,31213933,-10000,[[31213997,29992145],[31213903,29992142],[31213905,29992091],[31213999,29992094]]],"n1954902017":[29995044,31211860,-10000,[[31211921,29995009],[31211920,29995147],[31211958,29995147],[31211958,29995178],[31211994,29995178],[31211994,29995211],[31211784,29995210],[31211784,29995179],[31211821,29995179],[31211821,29995008]]],"n1954904037":[29994421,31211927,-10000,[[31212032,29994406],[31212026,29994468],[31212059,29994470],[31212050,29994569],[31211910,29994560],[31211908,29994583],[31211836,29994578],[31211852,29994409],[31211941,29994416],[31211943,29994399]]],"n1954907861":[29994631,31207824,-10000,[[31207908,29994456],[31207904,29994627],[31207968,29994629],[31207966,29994733],[31207687,29994728],[31207691,29994549],[31207796,29994551],[31207797,29994521],[31207751,29994520],[31207753,29994453]]],"n1954938145":[29997499,31209628,-10000,[[31209704,29997103],[31209789,29997118],[31209683,29997552],[31209598,29997536]]],"n1954942595":[30000760,31209079,-10000,[[31209084,30000329],[31209329,30000346],[31209311,30000540],[31209201,30000532],[31209198,30000567],[31209529,30000590],[31209523,30000665],[31209261,30000647],[31209254,30000731],[31209494,30000748],[31209479,30000911],[31209212,30000893],[31209212,30000892],[31209034,30000880]]],"n1954972474":[29998184,31204672,-10000,[[31205025,29997927],[31205005,29998330],[31204679,29998318],[31204682,29998259],[31204539,29998254],[31204547,29998090],[31204824,29998100],[31204827,29998040],[31204743,29998037],[31204749,29997917]]],"n2091858879":[30078327,31255183,-10000,[[31255343,30078460],[31255217,30078462],[31255215,30078418],[31255156,30078420],[31255152,30078272],[31255337,30078268]]],"n2108918480":[29957649,31256567,-10000,[[31256743,29957622],[31256582,29957758],[31256439,29957631],[31256525,29957559],[31256553,29957584],[31256629,29957520]]],"n2228590377":[29986315,31289470,-10000,[[31289490,29986195],[31289602,29986219],[31289584,29986280],[31289622,29986288],[31289583,29986424],[31289358,29986376],[31289371,29986333],[31289332,29986325],[31289350,29986261],[31289331,29986257],[31289353,29986177],[31289487,29986206]]],"n2228844309":[29993162,31387742,-10000,[[31387575,29993133],[31387719,29993000],[31387794,29993062],[31387772,29993082],[31387892,29993179],[31387769,29993292]]],"n2287912481":[51550423,-331090,-10000,[[-331289,51550438],[-331419,51550373],[-331303,51550282],[-331137,51550318],[-331116,51550281],[-331183,51550247],[-331160,51550207],[-331018,51550238],[-330990,51550189],[-330943,51550152],[-330935,51550137],[-330949,51550148],[-330772,51549834],[-330648,51549861],[-330759,51550059],[-330738,51550069],[-330852,51550272],[-331137,51550493],[-331167,51550486],[-331538,51550773],[-331649,51550718]]],"n2319490820":[30051790,31279002,-10000,[[31278796,30051753],[31278599,30051509],[31278647,30051480],[31278680,30051486],[31278830,30051672],[31279001,30051704],[31278993,30051736],[31279035,30051744],[31279067,30051784],[31279051,30051848],[31279032,30051860],[31279154,30052012],[31279045,30052078],[31279015,30052040],[31278911,30052103],[31278814,30051983],[31278856,30051958],[31278783,30051867],[31278732,30051858],[31278697,30051813]]],"n2404125477":[51511377,-43675,-10000,[[-42433,51511205],[-42643,51511555],[-43747,51511489],[-43738,51511491],[-44161,51511466],[-44148,51511379],[-44144,51511373],[-44135,51511311],[-43991,51511319],[-43996,51511351],[-43946,51511354],[-43951,51511388],[-43754,51511400],[-43744,51511334],[-43590,51511343],[-43595,51511373],[-43423,51511383],[-43357,51511399],[-43347,51511329],[-43458,51511323],[-43417,51511056],[-43096,51511076],[-42932,51511114],[-42787,51511122]]],"n2448358088":[30124473,31370805,-10000,[[31370927,30124440],[31370846,30124578],[31370680,30124505],[31370761,30124367]]],"n2448363020":[30122162,31364346,-10000,[[31364335,30122268],[31364175,30122227],[31364156,30122283],[31364095,30122267],[31364162,30122071],[31364248,30122093],[31364271,30122027],[31364458,30122075],[31364419,30122188],[31364368,30122175]]],"n2478866162":[52526582,13183828,9772,[[13183771,52526197],[13184173,52526278],[13184139,52526339],[13184368,52526385],[13184348,52526421],[13184296,52526411],[13184205,52526577],[13184185,52526573],[13184160,52526619],[13184203,52526627],[13184166,52526695],[13183565,52526573]]],"n2621105606":[30146130,31395365,-10000,[[31395741,30146375],[31395626,30146460],[31395682,30146517],[31395546,30146617],[31395115,30146180],[31395366,30145995]]],"n26756585":[51436491,-197246,-10000,[[-197357,51436488],[-197293,51436344],[-197240,51436353],[-197079,51435988],[-197010,51435999],[-196985,51435942],[-196872,51435961],[-197124,51436528]]],"n2757989574":[48887620,2360651,-10000,[[2359925,48887377],[2360282,48887362],[2360306,48887609],[2360116,48887578],[2360127,48887692],[2360416,48887680],[2360365,48887632],[2360527,48887557],[2360509,48887363],[2360266,48887324],[2360262,48887274],[2360779,48887358],[2360693,48887585],[2360690,48887584],[2360434,48887866],[2360534,48887961],[2360635,48887694],[2360782,48887688],[2360637,48888074],[2360443,48888163],[2360138,48888114],[2360147,48888203],[2360655,48888286],[2360442,48888853],[2360375,48888842],[2360350,48888586],[2360224,48888591],[2360266,48889026],[2360530,48889015],[2360179,48889949],[2360172,48889948]]],"n2845158157":[48807614,2296180,-10000,[[2296328,48807756],[2296426,48807897],[2296123,48807989],[2296107,48807966],[2296074,48807976],[2296003,48807875],[2296023,48807869],[2295997,48807831],[2296252,48807754],[2296153,48807613],[2296456,48807521],[2296472,48807543],[2296503,48807533],[2296578,48807641],[2296560,48807647],[2296583,48807679]]],"n2848134843":[52424788,13402553,9458,[[13402258,52424456],[13402413,52424418],[13402666,52424810],[13402510,52424847]]],"n2851874968":[48894947,2299346,-10000,[[2300777,48893847],[2301388,48894355],[2301299,48894402],[2300432,48894115],[2300337,48894164],[2301392,48894513],[2300147,48894672],[2300137,48894686],[2299936,48894620],[2299777,48894702],[2299824,48894718],[2299933,48895084],[2300350,48894867],[2300900,48895324],[2299483,48896061],[2299229,48895977],[2298526,48896897],[2298393,48896448],[2299090,48896086],[2298662,48896141],[2298487,48896370],[2298215,48896144],[2298548,48895709],[2298848,48895959],[2298786,48895749],[2299049,48895612],[2298908,48895495],[2299857,48894253],[2300160,48894505],[2300323,48894420],[2299928,48894289]]],"n286479004":[51446534,-149166,-10000,[[-147855,51446216],[-148399,51446346],[-148393,51446356],[-148969,51446494],[-148946,51446531],[-149322,51446621],[-149615,51446144],[-149398,51446092],[-149354,51446163],[-149238,51446135],[-149135,51446303],[-149069,51446287],[-149013,51446378],[-148541,51446266],[-148513,51446311],[-148438,51446293],[-148468,51446244],[-148414,51446231],[-148429,51446208],[-148288,51446174],[-148306,51446143],[-148137,51446103],[-148127,51446119],[-147991,51446087],[-147983,51446100],[-147933,51446089]]],"n29040731":[52534775,13358776,9572,[[13357969,52535532],[13359158,52534167],[13359234,52534163],[13359238,52534196],[13359382,52534242],[13359301,52534461],[13359245,52534479],[13359227,52534458],[13359178,52534473],[13359210,52534511],[13359160,52534648],[13359023,52534654],[13358963,52534723],[13358996,52534762],[13358864,52534803],[13358846,52534854],[13359014,52534846],[13359019,52534890],[13359100,52534916],[13359107,52534972],[13358871,52534983],[13358760,52534947],[13358717,52534996],[13358675,52535009],[13358642,52534999],[13358594,52535054],[13358623,52535045],[13358678,52535063],[13358640,52535107],[13358514,52535146],[13358132,52535585]]],"n293505032":[51478726,-94405,-10000,[[-95108,51478734],[-95051,51478274],[-94964,51478278],[-95010,51478649],[-94863,51478656],[-94810,51478222],[-95096,51478208],[-95083,51478106],[-95022,51478108],[-95020,51478089],[-94244,51478126],[-94260,51478254],[-94665,51478234],[-94718,51478664],[-94324,51478683],[-94334,51478771]]],"n294745606":[51527302,-137452,-10000,[[-136973,51527488],[-137030,51527549],[-137675,51527317],[-137341,51526958],[-137209,51527005],[-137452,51527266],[-137331,51527309],[-137366,51527347]]],"n295455008":[30050255,31340259,-10000,[[31340056,30050713],[31340071,30050682],[31340082,30050600],[31340089,30050585],[31340101,30050493],[31340118,30050488],[31340104,30050452],[31340107,30050446],[31340069,30050348],[31340074,30050313],[31340179,30050097],[31340177,30050118],[31340235,30050139],[31340255,30050098],[31340414,30050113],[31340424,30050137],[31340414,30050214],[31340376,30050211],[31340403,30050278],[31340403,30050276],[31340425,30050333],[31340422,30050355],[31340408,30050384],[31340402,30050424],[31340379,30050431],[31340355,30050481],[31340325,30050715],[31340314,30050737]]],"n2990261223":[51473754,-67741,-10000,[[-68132,51473849],[-68096,51473678],[-67657,51473714],[-67667,51473759],[-67586,51473765],[-67615,51473905],[-67874,51473884],[-67874,51473883],[-68061,51473868],[-68058,51473855]]],"n3046565061":[51473967,-113042,-10000,[[-112909,51473892],[-112899,51474070],[-113081,51474074],[-113090,51473926],[-113060,51473925],[-113062,51473895]]],"n3145126656":[52471600,13336832,9867,[[13337243,52471574],[13337252,52471706],[13337016,52471712],[13337015,52471686],[13336963,52471671],[13336965,52471705],[13336883,52471707],[13336885,52471734],[13336863,52471763],[13336713,52471767],[13336727,52471749],[13336725,52471724],[13336706,52471719],[13336716,52471865],[13336595,52471868],[13336600,52471938],[13336406,52471943],[13336396,52471793],[13336469,52471791],[13336469,52471788],[13336499,52471749],[13336494,52471680],[13336325,52471684],[13336303,52471713],[13336246,52471697],[13336128,52471700],[13336124,52471651],[13336131,52471643],[13336183,52471642],[13336214,52471600]]],"n3157857727":[30101036,31324325,-10000,[[31324037,30101020],[31324043,30101005],[31324063,30100986],[31324099,30100890],[31323993,30100989],[31323935,30100943],[31324065,30100821],[31324084,30100826],[31324166,30100749],[31324200,30100758],[31324209,30100765],[31324294,30100789],[31324637,30101064],[31324386,30101299]]],"n3179642883":[51522870,-14656,-10000,[[-14235,51522528],[-14347,51522944],[-14378,51522940],[-14389,51522984],[-14505,51522972],[-14500,51522951],[-14653,51522935],[-14658,51522950],[-14731,51522943],[-14691,51522796],[-14532,51522813],[-14549,51522876],[-14471,51522884],[-14369,51522506],[-14301,51522513],[-14284,51522450],[-14138,51522465],[-14157,51522536]]],"n321398024":[29989617,31268914,-10000,[[31268649,29989525],[31268770,29989505],[31268776,29989534],[31268890,29989514],[31268900,29989557],[31269016,29989537],[31269035,29989620],[31268978,29989629],[31268992,29989692],[31268867,29989713],[31268861,29989686],[31268775,29989701],[31268762,29989648],[31268667,29989664],[31268658,29989626],[31268671,29989624]]],"n3220069418":[30004698,31229822,-10000,[[31229819,30004508],[31229986,30004634],[31229790,30004829],[31229714,30004772],[31229796,30004690],[31229705,30004621]]],"n3247084973":[51532653,-119568,-10000,[[-119429,51532184],[-119276,51532194],[-119285,51532250],[-119359,51532244],[-119330,51532269],[-119288,51532272],[-119294,51532305],[-119330,51532302],[-119339,51532354],[-119317,51532373],[-119322,51532402],[-119350,51532415],[-119378,51532574],[-119333,51532577],[-119328,51532581],[-119332,51532605],[-119378,51532602],[-119415,51532619],[-119509,51532613],[-119421,51532686],[-119530,51532737],[-119628,51532656],[-119503,51532597]]],"n329979223":[30039166,31260886,-10000,[[31261018,30038972],[31261151,30039133],[31261122,30039151],[31261123,30039153],[31261203,30039135],[31261215,30039149],[31261346,30039119],[31261359,30039159],[31261141,30039209],[31260834,30039399],[31260845,30039434],[31260701,30039523],[31260655,30039468],[31260650,30039451],[31260613,30039406],[31260564,30039436],[31260514,30039375],[31260613,30039314],[31260554,30039242],[31260636,30039192],[31260731,30039307],[31260756,30039301],[31260753,30039292],[31260645,30039161],[31260793,30039070],[31260841,30039058],[31260957,30038986]]],"n329985084":[30026838,31252114,-10000,[[31251944,30027121],[31251955,30026789],[31252062,30026791],[31252065,30026691],[31252234,30026695],[31252225,30026990],[31252246,30026991],[31252239,30027209],[31252143,30027206],[31252143,30027220],[31251931,30027215],[31251933,30027146],[31252035,30027148],[31252036,30027123]]],"n329992729":[30094032,31331589,-10000,[[31331506,30093924],[31331611,30094012],[31331638,30093988],[31331701,30094040],[31331503,30094217],[31331522,30094232],[31331417,30094325],[31331231,30094170]]],"n330166895":[30048129,31254778,-10000,[[31254832,30048074],[31254897,30048251],[31254707,30048303],[31254662,30048181],[31254681,30048176],[31254661,30048121]]],"n3332061408":[52558761,13374647,9499,[[13375007,52558587],[13375116,52558776],[13374904,52558821],[13374993,52558977],[13375129,52558948],[13375166,52559010],[13375137,52559016],[13375156,52559050],[13375137,52559054],[13375215,52559189],[13375193,52559193],[13375270,52559326],[13374939,52559397],[13374531,52558689]]],"n3368904718":[51533865,24523,-10000,[[24215,51533986],[24230,51533798],[24588,51533809],[24569,51534059],[24406,51534054],[24411,51533992]]],"n373837499":[51509894,-578637,-10000,[[-578501,51510017],[-578727,51509892],[-578744,51509904],[-578823,51509860],[-578802,51509845],[-578888,51509797],[-578848,51509769],[-578911,51509734],[-578874,51509708],[-578899,51509694],[-578846,51509657],[-578672,51509753],[-578663,51509746],[-578342,51509925],[-578371,51509945],[-578280,51509996],[-578373,51510061],[-578402,51510045],[-578474,51510095],[-578551,51510052]]],"n3859839725":[30008861,31315828,-10000,[[31315699,30009044],[31315740,30008897],[31315738,30008895],[31315764,30008869],[31315777,30008823],[31315851,30008747],[31315852,30008743],[31315888,30008707],[31315955,30008756],[31315948,30008781],[31315992,30008790],[31316042,30008826],[31315892,30008978],[31316090,30009019],[31316062,30009119]]],"n3859844819":[30008377,31304895,-10000,[[31304557,30008450],[31304758,30008221],[31304796,30008246],[31304919,30008106],[31305107,30008230],[31305064,30008279],[31305106,30008307],[31305042,30008380],[31304996,30008349],[31304777,30008596]]],"n3859846957":[30011709,31312995,-10000,[[31312756,30011746],[31312727,30011728],[31312680,30011675],[31312738,30011603],[31312768,30011583],[31312813,30011610],[31312847,30011588],[31312757,30011535],[31312765,30011525],[31312817,30011490],[31312879,30011527],[31312845,30011569],[31312889,30011540],[31312909,30011563],[31312930,30011536],[31312990,30011496],[31313083,30011552],[31313109,30011581],[31313142,30011600],[31312995,30011787],[31312959,30011766],[31312934,30011783],[31312850,30011734],[31312824,30011704],[31312800,30011690]]],"n3859851678":[30011102,31302050,-10000,[[31301881,30011097],[31302014,30010932],[31302199,30011045],[31302088,30011182],[31302029,30011146],[31302006,30011174]]],"n3905387800":[30061974,31242280,-10000,[[31242190,30061797],[31242500,30061849],[31242473,30061968],[31242531,30061978],[31242551,30061890],[31242612,30061900],[31242598,30061960],[31242624,30061965],[31242600,30062073],[31242380,30062036],[31242404,30061928],[31242332,30061916],[31242309,30062019],[31242146,30061991]]],"n412052457":[30091270,31315229,-10000,[[31315168,30091235],[31315264,30091146],[31315471,30091312],[31315362,30091413],[31315288,30091354],[31315301,30091342]]],"n4137253290":[48763224,2329822,-10000,[[2329839,48763064],[2329909,48763201],[2329894,48763204],[2329915,48763246],[2329709,48763292],[2329617,48763113]]],"n4302123493":[30088936,31309386,-10000,[[31309514,30088755],[31309502,30088743],[31309554,30088706],[31309923,30089100],[31309837,30089160],[31309731,30089047],[31309510,30089201],[31309259,30088933]]],"n4302124992":[30091978,31306216,-10000,[[31306102,30091846],[31306434,30092185],[31306554,30092140],[31306458,30092211],[31306480,30092254],[31306567,30092221],[31306692,30092349],[31306525,30092472],[31306615,30092564],[31306612,30092566],[31306792,30092750],[31306746,30092784],[31306618,30092653],[31306580,30092668],[31306460,30092545],[31306331,30092287],[31306259,30092314],[31306164,30092217],[31306075,30092251],[31306106,30092314],[31306067,30092342],[31306078,30092366],[31305979,30092403],[31305909,30092263],[31305980,30092211],[31305872,30092251],[31305748,30092126],[31305872,30092035],[31305921,30092085],[31305882,30092007]]],"n4302128090":[30089166,31305967,-10000,[[31305781,30089140],[31305949,30089135],[31305979,30089163],[31306006,30089162],[31306041,30089195],[31306044,30089262],[31306024,30089278],[31306026,30089327],[31305963,30089377],[31305964,30089393],[31306047,30089473],[31305937,30089559],[31305906,30089529],[31305859,30089531],[31305756,30089433],[31305822,30089381],[31305876,30089433],[31305908,30089432],[31305793,30089322],[31305795,30089385],[31305746,30089387],[31305743,30089308],[31305785,30089348],[31305783,30089310],[31305819,30089309],[31305787,30089279]]],"n4302291690":[30092999,31312906,-10000,[[31313219,30093008],[31313223,30093009],[31313186,30093104],[31313067,30093070],[31313069,30093063],[31312882,30093009],[31312941,30092856],[31313117,30092907],[31313142,30092844],[31313268,30092881]]],"n4309201189":[30100878,31310152,-10000,[[31310102,30100959],[31310066,30100880],[31310097,30100870],[31310069,30100807],[31310138,30100784],[31310209,30100944],[31310161,30100960],[31310153,30100942]]],"n4313084460":[30096129,31311166,-10000,[[31311816,30096639],[31311720,30096727],[31311649,30096721],[31311654,30096683],[31311615,30096651],[31311561,30096741],[31311622,30096746],[31311578,30096754],[31311605,30096775],[31311515,30096925],[31311512,30096950],[31311427,30097028],[31311235,30096942],[31311203,30096799],[31311375,30096640],[31311316,30096593],[31311320,30096562],[31311198,30096463],[31311211,30096350],[31311185,30096347],[31311087,30096437],[31311048,30096434],[31311046,30096450],[31310992,30096445],[31310986,30096419],[31311077,30096404],[31310973,30096320],[31310991,30096290],[31310897,30096214],[31311030,30096091],[31311035,30096114],[31311096,30096057]]],"n4313092999":[30102028,31311777,-10000,[[31312008,30102409],[31311866,30102471],[31311797,30102353],[31311789,30102357],[31311569,30101978],[31311720,30101912]]],"n4358105191":[29993808,31319694,-10000,[[31319876,29993855],[31319638,29993888],[31319609,29993729],[31319846,29993695]]],"n4387252301":[48858575,2425815,-10000,[[2427058,48858657],[2427053,48858692],[2423477,48859565],[2423532,48859203],[2423762,48859218],[2423808,48859300],[2423945,48859115],[2423616,48859093],[2423671,48859190],[2423460,48859176],[2423520,48858785],[2423632,48858792],[2423659,48858619],[2423611,48858615],[2423593,48858732],[2423487,48858725],[2423544,48858345],[2424076,48858380],[2424057,48858502],[2423824,48858427],[2423685,48858461],[2423805,48858542],[2424118,48858562],[2424143,48858398],[2424445,48858418],[2424372,48858900],[2424478,48858934],[2424577,48858941],[2424649,48858467],[2426538,48858591],[2426616,48858729],[2426688,48858633]]],"n443368252":[30058031,31350782,-10000,[[31351105,30058030],[31350793,30058273],[31350765,30058247],[31350724,30058259],[31350709,30058224],[31350683,30058199],[31350636,30058195],[31350602,30058113],[31350557,30058109],[31350551,30058166],[31350473,30058159],[31350571,30058253],[31350565,30058304],[31350628,30058309],[31350722,30058400],[31350715,30058464],[31350360,30058434],[31350391,30058155],[31350456,30058135],[31350431,30058075],[31350515,30058010],[31350581,30058074],[31350634,30058057],[31350656,30058040],[31350574,30057961],[31350631,30057943],[31350602,30057872],[31350643,30057841],[31350675,30057871],[31350782,30057787],[31350811,30057779],[31350846,30057782]]],"n4439805189":[51407485,-164117,-10000,[[-164231,51407456],[-164283,51407350],[-164175,51407330],[-164039,51407607],[-164136,51407625],[-164185,51407525],[-164255,51407538],[-164242,51407565],[-164307,51407577],[-164355,51407479]]],"n452377622":[30094013,31318015,-10000,[[31317862,30094014],[31317899,30093970],[31317798,30093907],[31317894,30093790],[31318156,30093953],[31318137,30093977],[31318176,30094001],[31318062,30094138]]],"n452377803":[30094645,31325484,-10000,[[31325324,30094592],[31325431,30094493],[31325690,30094702],[31325583,30094801]]],"n452377807":[30096472,31328386,-10000,[[31328728,30096302],[31328702,30096320],[31328764,30096386],[31328732,30096408],[31328771,30096450],[31328629,30096551],[31328651,30096575],[31328491,30096689],[31328255,30096440],[31328275,30096425],[31328239,30096387],[31328579,30096146]]],"n4557872890":[30095533,31335954,-10000,[[31336075,30095534],[31335958,30095629],[31335817,30095499],[31335893,30095437],[31335928,30095470],[31335970,30095436]]],"n4614045403":[30132432,31224005,-10000,[[31223923,30132571],[31223851,30132514],[31223993,30132377],[31224008,30132389],[31224040,30132358],[31224107,30132410],[31224105,30132411],[31224151,30132447],[31224078,30132517],[31224023,30132474]]],"n4638703648":[51620682,-62325,-10000,[[-62772,51620706],[-62580,51620674],[-62570,51620696],[-62318,51620654],[-62263,51620781],[-62471,51620816],[-62420,51620935],[-62522,51620952],[-62548,51620893],[-62579,51620899],[-62592,51620869],[-62567,51620865],[-62578,51620839],[-62706,51620860]]],"n4696054189":[30046490,31311888,-10000,[[31312177,30046665],[31311994,30046780],[31311892,30046658],[31311914,30046644],[31311673,30046357],[31311597,30046405],[31311553,30046353],[31311785,30046208],[31311841,30046274],[31311789,30046308],[31311959,30046511],[31312017,30046475]]],"n4705680490":[30050882,31381755,-10000,[[31381455,30050911],[31381434,30050766],[31381480,30050701],[31381497,30050699],[31381571,30050737],[31381574,30050737],[31381633,30050767],[31381734,30050756],[31381797,30050789],[31381800,30050816],[31381723,30050928],[31381724,30050934],[31381685,30050938],[31381602,30050895]]],"n475367905":[29966320,31254121,-10000,[[31253947,29966378],[31253950,29966344],[31254114,29966127],[31254206,29966133],[31254152,29966102],[31254195,29966045],[31254196,29966026],[31254285,29965908],[31254332,29965934],[31254320,29966093],[31254287,29966136],[31254272,29966340],[31254290,29966350],[31254286,29966402],[31254143,29966394],[31254134,29966389]]],"n476278241":[48891668,2433699,-10000,[[2433939,48891645],[2433659,48891735],[2433694,48891782],[2433523,48891837],[2433538,48891857],[2433460,48891882],[2433400,48891802],[2433431,48891792],[2433379,48891722],[2433526,48891675],[2433506,48891649],[2433858,48891536]]],"n478688703":[51528205,-121217,-10000,[[-121525,51528507],[-121476,51528382],[-121377,51528397],[-121278,51528147],[-121301,51528144],[-121286,51528107],[-121256,51528112],[-121243,51528079],[-121119,51528098],[-121295,51528542]]],"n4950527020":[30078522,31190021,-10000,[[31189813,30078586],[31189888,30078417],[31190127,30078496],[31190106,30078545],[31190190,30078572],[31190172,30078611],[31190112,30078592],[31190076,30078674],[31189957,30078635],[31189924,30078708],[31189757,30078653],[31189790,30078578]]],"n5102322080":[52482989,13452399,9749,[[13452422,52482783],[13452830,52482782],[13452616,52482878],[13452667,52482919],[13452667,52482953],[13452302,52483118],[13452127,52482974],[13452467,52482820]]],"n5102337476":[52500017,13443414,9843,[[13443491,52499992],[13443441,52500022],[13443398,52500034],[13443247,52500124],[13443252,52500122],[13443207,52500149],[13443201,52500151],[13443156,52500178],[13443064,52500061],[13443114,52500031],[13443098,52500010],[13443292,52499953],[13443265,52499919],[13443226,52499894],[13443136,52499781],[13443097,52499792],[13443040,52499756],[13443023,52499735],[13443048,52499719],[13443000,52499689],[13442932,52499602],[13442890,52499614],[13442852,52499565],[13443100,52499493]]],"n5302916125":[48905211,2554945,9801,[[2554763,48904710],[2555068,48904715],[2555065,48904801],[2554845,48904797],[2554841,48904892],[2555248,48904900],[2555244,48905014],[2555297,48905015],[2555291,48905170],[2555243,48905169],[2555238,48905286],[2554710,48905276],[2554726,48904896],[2554755,48904896]]],"n5314819479":[30111389,31347000,-10000,[[31347074,30111649],[31346993,30111586],[31347035,30111545],[31346883,30111428],[31346918,30111394],[31346894,30111376],[31347007,30111265],[31347352,30111528],[31347306,30111573],[31347357,30111612],[31347131,30111833],[31346993,30111728]]],"n535628093":[52498127,13401280,9556,[[13400395,52498104],[13400733,52498101],[13400625,52498084],[13400772,52498082],[13400680,52498068],[13400887,52498066],[13400888,52498081],[13401145,52498079],[13401142,52497963],[13401316,52497961],[13401319,52498067],[13401389,52498067],[13401392,52498209],[13400863,52498214],[13400859,52498222],[13400256,52498228],[13400169,52498214],[13400169,52498183],[13399793,52498124],[13399769,52498124],[13399767,52498041],[13399813,52498041],[13400147,52498093],[13400394,52498091]]],"n5581294821":[48812584,2313152,-10000,[[2313128,48812346],[2313266,48812599],[2312943,48812675],[2312907,48812609],[2312962,48812596],[2312938,48812554],[2312976,48812545],[2312940,48812479],[2313014,48812462],[2312949,48812343],[2313091,48812309],[2313113,48812350]]],"n5897451270":[51544315,-46923,-10000,[[-46680,51544594],[-46986,51544671],[-47013,51544629],[-46948,51544612],[-47041,51544469],[-47048,51544471],[-47091,51544403],[-47185,51544426],[-47222,51544368],[-46882,51544283]]],"n5931064082":[51529497,-83677,-10000,[[-83784,51529354],[-83642,51529353],[-83635,51529793],[-83777,51529794]]],"n5976087510":[52548720,13202384,9290,[[13203663,52548703],[13203542,52549597],[13203441,52549592],[13203434,52549648],[13203539,52549653],[13203527,52549743],[13203230,52549728],[13203275,52549392],[13203034,52549380],[13203083,52549021],[13203230,52549072],[13203310,52548986],[13203428,52548992],[13203451,52548819],[13203127,52548803],[13203116,52548886],[13202988,52548880],[13203001,52548785],[13202557,52548763],[13202547,52548836],[13202554,52548829],[13202677,52548835],[13202655,52549000],[13202167,52548976],[13202273,52548863],[13202434,52548919],[13202455,52548763],[13201811,52548730],[13201797,52548833],[13201482,52548818],[13201512,52548596]]],"n5988221849":[52457526,13395050,9691,[[13394690,52457526],[13394966,52457028],[13395143,52457032],[13394974,52456998],[13394935,52457068],[13394371,52456952],[13394441,52456826],[13394393,52456816],[13394418,52456771],[13394490,52456773],[13394518,52456721],[13395765,52456977],[13395759,52457079],[13395704,52457177],[13395324,52457099],[13395324,52457111],[13395307,52457141],[13395519,52457185],[13395373,52457449],[13395065,52457386],[13395066,52457369],[13395091,52457325],[13395043,52457324],[13395019,52457318],[13394959,52457426],[13396070,52457654],[13395993,52457794]]],"n5993664558":[48887234,2354084,-10000,[[2354706,48887865],[2354716,48887802],[2354433,48887783],[2354426,48887828],[2354026,48887801],[2354028,48887789],[2353789,48887773],[2353786,48887794],[2353672,48887786],[2353675,48887767],[2353477,48887753],[2353568,48887174],[2354043,48887207],[2354040,48887224],[2356207,48887371],[2356112,48887983],[2355943,48887971],[2355946,48887949]]],"n599377837":[29995769,31161196,-10000,[[31160954,29995239],[31161111,29995278],[31161042,29995489],[31161343,29995563],[31161202,29995995],[31160914,29995925],[31160900,29995968],[31160736,29995928],[31160822,29995663],[31160842,29995668],[31160892,29995514],[31160867,29995508]]],"n6001713409":[30058159,31374423,-10000,[[31374422,30058364],[31374482,30058416],[31374315,30058558],[31374221,30058475],[31374342,30058373],[31374242,30058285],[31374271,30058260],[31374280,30058198],[31374302,30058180],[31374307,30058147],[31374374,30058090],[31374316,30058083],[31374328,30057997],[31374434,30058009],[31374427,30058055],[31374472,30058017],[31374504,30058045],[31374499,30058074],[31374516,30058076],[31374614,30058163],[31374607,30058207]]],"n6019922909":[51559571,-250489,-10000,[[-250114,51559479],[-250729,51559711],[-250803,51559636],[-250794,51559627],[-250568,51559541],[-250638,51559469],[-250589,51559450],[-250548,51559493],[-250565,51559512],[-250523,51559527],[-250172,51559394],[-250217,51559348],[-250208,51559338],[-250303,51559304],[-250345,51559261],[-250328,51559243],[-250195,51559291],[-250163,51559279],[-250133,51559309],[-250094,51559294],[-250071,51559270],[-250061,51559266],[-249926,51559120],[-249818,51559158]]],"n6133405743":[52397856,13064802,9365,[[13064104,52397843],[13064136,52397740],[13065020,52397843],[13064988,52397946]]],"n6185862030":[30108646,31380333,-10000,[[31380074,30108574],[31380186,30108441],[31380295,30108509],[31380355,30108438],[31380419,30108479],[31380359,30108551],[31380476,30108625],[31380449,30108658],[31380484,30108680],[31380516,30108641],[31380607,30108699],[31380581,30108730],[31380602,30108744],[31380480,30108890],[31380290,30108770],[31380322,30108731]]],"n6192592598":[48996230,2151192,9763,[[2150976,48996066],[2151140,48996025],[2151317,48996327],[2151154,48996369]]],"n6259836331":[48888441,2356285,-10000,[[2356208,48888681],[2356618,48886171],[2357038,48886200],[2357015,48886340],[2356932,48886334],[2356901,48886287],[2356747,48886276],[2356738,48886328],[2356786,48886331],[2356761,48886487],[2356822,48886492],[2356839,48886388],[2357014,48886400],[2356983,48886587],[2356813,48886575],[2356784,48886752],[2356566,48886815],[2356685,48886870],[2356598,48887400],[2356533,48887460],[2356669,48887470],[2356650,48887585],[2356831,48887597],[2356777,48887516],[2357034,48887534],[2356952,48888034],[2356443,48888179],[2356432,48888246],[2356717,48888267],[2356699,48888376],[2356900,48888319],[2356834,48888725]]],"n6582033047":[30015827,31288688,-10000,[[31288605,30015954],[31288601,30015820],[31288796,30015815],[31288801,30015949]]],"n6620732549":[30132733,31328559,-10000,[[31328372,30133205],[31328374,30133158],[31328397,30133159],[31328400,30133083],[31328412,30133057],[31328460,30133059],[31328463,30132972],[31328513,30132973],[31328517,30132873],[31328476,30132859],[31328481,30132740],[31328518,30132665],[31328621,30132668],[31328614,30132834],[31328657,30132850],[31328665,30132655],[31328737,30132658],[31328726,30132926],[31328729,30132927],[31328715,30133284],[31328742,30133293],[31328500,30133286],[31328502,30133233],[31328568,30133235],[31328570,30133192],[31328562,30133207],[31328573,30132934],[31328470,30133149],[31328467,30133208]]],"n663393743":[30007492,31225260,-10000,[[31225119,30007465],[31225254,30007452],[31225251,30007423],[31225285,30007420],[31225258,30007209],[31225350,30007200],[31225369,30007344],[31225430,30007338],[31225444,30007444],[31225415,30007447],[31225419,30007477],[31225323,30007486],[31225347,30007667],[31225148,30007686]]],"n6666493460":[52481724,13429059,8597,[[13427722,52481246],[13429235,52481395],[13429124,52481814],[13428983,52481800],[13428947,52481935],[13428868,52481927],[13428826,52482086],[13428875,52482091],[13428833,52482251],[13428783,52482246],[13428731,52482443],[13427396,52482311],[13427427,52482195],[13427457,52482198],[13427477,52482126],[13427733,52482151],[13427712,52482228],[13428616,52482317],[13428667,52482128],[13428319,52482094],[13428332,52482046],[13427530,52481967]]],"n6749821330":[30122851,31193664,-10000,[[31193570,30122698],[31193671,30122698],[31193671,30122915],[31193610,30122915],[31193610,30122985],[31193538,30122984],[31193538,30122899],[31193570,30122899]]],"n6749821410":[30122575,31191926,-10000,[[31191839,30122487],[31191990,30122484],[31191994,30122631],[31191843,30122634]]],"n678457933":[30083266,31321756,-10000,[[31321530,30083317],[31321687,30083145],[31321894,30083286],[31321860,30083322],[31321892,30083344],[31321826,30083416],[31321790,30083392],[31321759,30083426],[31321726,30083404],[31321699,30083433]]],"n678457944":[30082290,31340828,-10000,[[31340900,30082570],[31340793,30082553],[31340827,30082586],[31340768,30082631],[31340775,30082598],[31340746,30082570],[31340678,30082560],[31340699,30082461],[31340743,30082468],[31340670,30082396],[31340682,30082338],[31340695,30082328],[31340701,30082298],[31340831,30082198],[31340894,30082208],[31340932,30082245],[31340927,30082269],[31340997,30082338],[31341013,30082340],[31341038,30082365],[31341028,30082413],[31341062,30082446]]],"n6873406885":[30037479,31338028,-10000,[[31337562,30037344],[31337791,30037363],[31337817,30037398],[31337932,30037334],[31337949,30037356],[31337986,30037335],[31338054,30037359],[31338058,30037359],[31338029,30037319],[31338092,30037325],[31338080,30037351],[31338055,30037365],[31338077,30037395],[31338093,30037386],[31338111,30037410],[31338095,30037445],[31338096,30037437],[31338059,30037518],[31338020,30037540],[31337987,30037538],[31337971,30037574],[31337933,30037561],[31337936,30037538],[31337884,30037469],[31337813,30037463],[31337809,30037492],[31337781,30037554],[31337541,30037534]]],"n687745922":[30066124,31195589,-10000,[[31195436,30066163],[31195707,30066044],[31195786,30066179],[31195515,30066298]]],"n6899520586":[30116980,31320335,-10000,[[31320343,30117658],[31320337,30117462],[31320275,30117424],[31320349,30117423],[31320337,30117028],[31320268,30116986],[31320267,30116960],[31320347,30116861],[31320350,30116949],[31320368,30116949],[31320370,30116993],[31320405,30117015],[31320406,30117033],[31320470,30117072],[31320441,30117107],[31320442,30117146],[31320524,30117196],[31320525,30117229],[31320573,30117227],[31320575,30117300],[31320527,30117301],[31320530,30117407],[31320573,30117406],[31320577,30117544],[31320552,30117575],[31320676,30117651]]],"n7284891202":[48701555,2386760,-10000,[[2386798,48701431],[2386953,48701521],[2386829,48701614],[2386674,48701524]]],"n7548668191":[52564359,13370235,9473,[[13369186,52565378],[13369313,52564502],[13369504,52564513],[13369395,52565274],[13369919,52565302],[13370025,52564565],[13370011,52564565],[13370028,52564441],[13370173,52564449],[13370182,52564389],[13370082,52564384],[13370092,52564316],[13368744,52564244],[13368761,52564126],[13370274,52564207],[13370098,52565427]]],"n7687610864":[51547973,-44220,-10000,[[-44352,51548102],[-44258,51547886],[-44110,51547911],[-44205,51548127]]],"n7922642237":[48917582,2304354,-10000,[[2304325,48917497],[2305051,48917831],[2305690,48917232],[2305761,48917248],[2305892,48917125],[2305837,48917100],[2305815,48917121],[2305673,48917056],[2305728,48917004],[2305726,48917007],[2305774,48916962],[2305925,48917032],[2305941,48917017],[2305974,48917033],[2306051,48917050],[2306278,48917155],[2306038,48917379],[2305872,48917341],[2305235,48917938],[2305123,48917886],[2305083,48917924],[2305079,48917932],[2305048,48917961],[2304231,48917585]]],"n7968247692":[30124402,31191851,-10000,[[31191980,30124549],[31191874,30124583],[31191849,30124525],[31191821,30124534],[31191727,30124317],[31191861,30124274]]],"n8026594015":[51529195,-14517,-10000,[[-14378,51529138],[-14519,51529285],[-14675,51529227],[-14656,51529206],[-14680,51529197],[-14559,51529071]]],"n8570055807":[52598600,13343357,9036,[[13341608,52599635],[13341720,52598930],[13342513,52598976],[13342538,52598817],[13342317,52598804],[13342341,52598656],[13342463,52598663],[13342479,52598560],[13342644,52598434],[13343221,52598468],[13343207,52598558],[13343459,52598573],[13343431,52598750],[13343133,52598817],[13343126,52598864],[13342791,52598845],[13342759,52599050],[13342611,52599041],[13342602,52599101],[13342146,52599075],[13342086,52599046],[13342015,52599496],[13341810,52599484],[13341776,52599703],[13341590,52599692],[13341581,52599745],[13340834,52599702],[13340847,52599619],[13340656,52599608],[13340686,52599421],[13340941,52599436],[13340916,52599595]]],"n8634306003":[51506599,-233904,-10000,[[-234474,51506579],[-232816,51506531],[-232808,51506639],[-233130,51506649],[-233129,51506650],[-233295,51506655],[-233297,51506638],[-234169,51506663],[-234163,51506753],[-234224,51506755],[-234223,51506773],[-234239,51506774],[-234243,51506720],[-234306,51506721],[-234310,51506666],[-234468,51506671]]],"n881308332":[48845432,2282672,-10000,[[2283207,48846379],[2282498,48845514],[2282593,48845449],[2282788,48845380],[2282784,48845685],[2282966,48845620],[2283036,48845705],[2282888,48845757],[2282935,48845815],[2283307,48845817],[2283321,48845833],[2282990,48845951],[2283288,48846019],[2283161,48846106],[2283266,48846235],[2283386,48846236],[2283430,48846205],[2284413,48846211],[2284503,48846321],[2284844,48846200],[2284698,48846021],[2284471,48846101],[2284228,48845805],[2284034,48845804],[2284091,48845873],[2283836,48845963],[2283601,48845909],[2284506,48845588],[2284588,48845688],[2284326,48845686],[2284862,48846025],[2285161,48846390]]],"n8938826920":[51517527,-39273,-10000,[[-39346,51517899],[-39277,51517497],[-39110,51517508],[-39119,51517558],[-39167,51517555],[-39174,51517591],[-39162,51517592],[-39186,51517733],[-39112,51517738],[-39119,51517781],[-39204,51517776],[-39213,51517828],[-38848,51517852],[-38865,51517953],[-38965,51517946],[-38961,51517925]]],"n8968175244":[51529070,2937,-10000,[[3216,51529150],[2979,51529262],[2823,51529133],[2754,51529165],[2333,51528818],[2377,51528798],[2345,51528772],[2608,51528648]]],"n963410248":[30082283,31334821,-10000,[[31334946,30082367],[31335134,30082276],[31335229,30082424],[31335175,30082476],[31335140,30082423],[31335096,30082466],[31335117,30082499],[31334902,30082602],[31334794,30082435],[31334649,30082505],[31334591,30082415],[31334714,30082356],[31334693,30082324],[31334568,30082384],[31334545,30082349],[31334588,30082308],[31334569,30082316],[31334646,30082242],[31334681,30082225],[31334719,30082188],[31334751,30082173],[31334784,30082141],[31334826,30082206],[31334858,30082231]]],"n9642835960":[30084046,31328158,-10000,[[31328405,30084122],[31328309,30084210],[31328217,30084136],[31328173,30084177],[31328022,30084054],[31328163,30083925]]],"n971664455":[30101709,31339837,-10000,[[31339646,30101406],[31339838,30101436],[31340052,30101570],[31340008,30101779],[31339998,30101791],[31340068,30101835],[31340019,30101893],[31340004,30101965],[31339829,30101938],[31339897,30101981],[31339943,30101988],[31339929,30102057],[31339636,30102011],[31339653,30101929],[31339690,30101935],[31339563,30101855],[31339577,30101791],[31339527,30101760],[31339537,30101711],[31339597,30101639]]],"n9746962406":[51605111,-54232,-10000,[[-53698,51605487],[-54104,51605493],[-54104,51605491],[-54084,51605491],[-54088,51605380],[-54273,51605383],[-54290,51604855],[-54143,51604853],[-54138,51605006],[-54079,51605005],[-54084,51604845],[-53559,51604839],[-53553,51604993],[-53934,51604998],[-53932,51605068],[-54174,51605071],[-54173,51605091],[-54045,51605090],[-54044,51605103],[-53719,51605099],[-53718,51605124],[-53710,51605124]]],"n9918944650":[29962220,31257296,-10000,[[31257180,29962023],[31257442,29962151],[31257338,29962309],[31257077,29962182]]],"n9924600491":[30125344,31297898,-10000,[[31297887,30125123],[31297954,30125164],[31297915,30125212],[31298019,30125274],[31297929,30125388],[31297769,30125292],[31297850,30125190],[31297839,30125183]]],"n9942557721":[30069769,31202160,-10000,[[31202368,30069745],[31202094,30069936],[31201868,30069692],[31202142,30069502]]],"n9961250545":[30052954,31246131,-10000,[[31246355,30052862],[31246367,30053175],[31246041,30053184],[31246041,30053204],[31245844,30053209],[31245840,30053104],[31245818,30053105],[31245816,30053059],[31245741,30053061],[31245738,30052983],[31245823,30052980],[31245820,30052877]]]};
 const eligible=p=>p?.unknown&&!p.city&&!p.outline&&['node','way','relation'].includes(p.type)&&
  !['private','no','customers'].includes(p.tags?.access)&&p.tags?.['tower:type']!=='minaret'&&
  Number.isFinite(p.lat)&&Math.abs(p.lat)<84&&Number.isFinite(p.lng)&&Math.abs(p.lng)<180;
 function contains(poly,x=0,y=0){
  let inside=false;
  for(let i=0,j=poly.length-1;i<poly.length;j=i++){
   const [a,b]=poly[i],[c,d]=poly[j];
   if((b>y)!==(d>y)&&x<(c-a)*(y-b)/(d-b)+a)inside=!inside
  }
  return inside
 }
 function outline84(poly,source){
  if(!Array.isArray(poly)||poly.length<3||poly.length>180||poly.some(p=>p.length!==2||!p.every(Number.isFinite))||!contains(poly))return;
  let twice=0,radius=0,edge=Infinity;
  for(let i=0;i<poly.length;i++){
   const [x,y]=poly[i],[a,b]=poly[(i+1)%poly.length],dx=a-x,dy=b-y;
   const t=Math.max(0,Math.min(1,-(x*dx+y*dy)/(dx*dx+dy*dy||1)));
   edge=Math.min(edge,Math.hypot(x+dx*t,y+dy*t));twice+=x*b-y*a;radius=Math.max(radius,Math.hypot(x,y))
  }
  if(edge<.75||radius>180||Math.abs(twice)<50||Math.abs(twice)>36000)return;
  const scale=70/radius,path='M'+poly.map(([x,y])=>(x*scale).toFixed(2)+','+(y*scale).toFixed(2)).join(' ')+'Z';
  const shape=parse(path);if(shape)return {...shape,poly,source}
 }
 function spatial(p){
  const n=1<<14,u=(p.lng+180)/360*n,v=(1-Math.asinh(Math.tan(p.lat*Math.PI/180))/Math.PI)*n/2;
  const x=Math.floor(u),y=Math.floor(v);
  return {tile:'14/'+x+'/'+y+'.pbf',x:(u-x)*4096,y:(v-y)*4096,m:40075016.686*Math.cos(p.lat*Math.PI/180)/n/4096}
 }
 function vector(p,buildings){
  const {x,y,m}=spatial(p),found=[];
  for(const b of buildings||[]){
   if(b.kind!==3||b.tags?.render_min_height>0||!b.lines?.length)continue;
   const rings=b.lines.map(line=>{
    const pts=[];for(let i=0;i<line.length;i+=2)pts.push([(line[i]-x)*m,(line[i+1]-y)*m]);return pts
   });
   const hits=rings.filter(r=>contains(r));
   if(!hits.length)continue;
   if(hits.length!==1)return;
   const ring=hits[0],line=b.lines[rings.indexOf(ring)];
   // Reject truncated polygons on the tile seam, courtyards and overlapping blocks.
   if(line.some(v=>v<=0||v>=4096))continue;
   // MVT exteriors wind clockwise in screen coordinates. A layer feature can
   // group thousands of disconnected buildings at the same display height.
   const signed=ring.reduce((z,[u,v],i)=>{const w=ring[(i+1)%ring.length];return z+u*w[1]-v*w[0]},0);
   if(signed<=0)continue;
   const o=outline84(ring,'OpenStreetMap');if(o)found.push(o)
  }
  if(found.length===1)return found[0]
 }
 function satellite(p){
  const item=satellite84[p.type[0]+p.id];if(!item)return;
  const [y,x,score,ring]=item;
  if(Math.hypot(y-p.lat*1e6,x-p.lng*1e6)>16)return;
  const a=outline84(ring.map(([u,v])=>[(u-p.lng*1e6)*.11132*Math.cos(p.lat*Math.PI/180),(p.lat*1e6-v)*.11132]),'Microsoft Global ML Building Footprints');
  if(a)return {...a,score}
 }
 function agreement(a,b){
  let both=0,total=0;
  const size=Math.max(...[...a.poly,...b.poly].map(([x,y])=>Math.max(Math.abs(x),Math.abs(y))));
  for(let i=-24;i<=24;i++)for(let j=-24;j<=24;j++){
   const x=size*i/24,y=size*j/24,A=contains(a.poly,x,y),B=contains(b.poly,x,y);
   if(A||B)total++;if(A&&B)both++
  }
  return total>=24?both/total:0
 }
 function context(p){
  const hit=contextual.get(p);
  return eligible(p)&&hit?.lat===p.lat&&hit.lng===p.lng&&hit.id===p.type+p.id?hit.shape:null
 }
 async function lookup(p,signal,get){
  if(!eligible(p)||context(p)||signal.aborted)return;
  const a=satellite(p),loc=spatial(p);
  const local=paris84[p.type[0]+p.id];
  let b;
  if(local&&Math.hypot(p.lat*1e6-local[0],p.lng*1e6-local[1])<=6)b=outline84(local[2].map(([x,y])=>[x/100,y/100]),'OpenStreetMap');
  if(!b)try{b=vector(p,await get(loc.tile,signal))}catch{if(signal.aborted)return}
  if(signal.aborted||!eligible(p))return;
  let shape=b;
  if(a&&b){
   const overlap=agreement(a,b);
   shape=overlap<.58?{...b,disputed:true}:{...b,source:'OpenStreetMap + Microsoft Global ML Building Footprints'}
  }else if(a&&a.score>=8500)shape=a;
  if(!shape)return;
  contextual.set(p,{shape,lat:p.lat,lng:p.lng,id:p.type+p.id});return shape
 }
 function note(p){
  const o=context(p);if(!o)return '';
  return '<div class="note9 footprint84"><b>'+(o.disputed?T('Yapı sınırları farklı','Building outlines differ'):T('Bina izi adayı','Possible building footprint'))+'</b><br>'+(o.disputed?T('Haritada, işareti çevreleyen yapı gösteriliyor. İbadet alanının sınırları ve yönü bilinmiyor.','The map shows the surrounding building. The prayer space and its orientation are unknown.'):T('İşaret bu binanın içinde. Saf yönü henüz bilinmiyor.','The marker lies inside this building. Prayer row direction is unknown.'))+'<br><small>'+o.source+'</small></div>'
 }
 return {model,svg,context,lookup,note,spatial,vector,satellite,agreement,outline84}
})();
if(typeof module==='object')module.exports=Footprint66;

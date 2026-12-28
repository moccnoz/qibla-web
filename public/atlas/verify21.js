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

const inspection10=(()=>{
 let siteKey='',filter11='',oldReport,baseline13,manifest,results,pending,worker,page='ist',serial=0,deepTask=null;
 const featured=city=>city==='ist'?'17':'p7';
 const list=city=>(manifest||[]).filter(o=>o.city===city);
 const label=()=>T('Görüntü analizi','Image analysis');
 const title=city=>city==='ist'?T('İstanbul','Istanbul'):'Paris';
 const btn=(a,s,c='')=>el('v10:'+a,s,c);
 function read(){
  if(!pending)pending=Promise.all(['samples10','results16','results15','results11'].map(n=>fetch(n+'.json').then(r=>r.json()))).then(([samples,report,old,previous])=>{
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
  return (r.features11||[]).map(({type,box:[x,t,width,b]})=>{
   const l=Math.max(0,x-width/2)*w,right=Math.min(1,x+width/2)*w;
   const c=type==='m'?'#ccb0ff':'#81deff';
   return `<g><title>${name11(type)}</title><rect x="${l}" y="${h*t}" width="${right-l}" height="${h*(b-t)}" fill="${c}" fill-opacity=".08" stroke="${c}" stroke-width="${1.5*s}" rx="${4*s}" stroke-dasharray="${4*s} ${2*s}"/></g>`
  }).join('')
 }
 function context11(r,p){
  const captions=(r.features11||[]).map(a=>name11(a.type));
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
  return `<details class="more11 compare13" ${page==='par'?'open':''}><summary>${T('Saf çizgileri','Prayer rows')} · V15 → V16</summary>
   <div class="compare11"><span>${T('Fotoğraf','Frames')}</span><b>V15</b><b>V16</b>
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
  return `<details class="more11"><summary>${T('Mihrap merkezi · V15 → V16','Niche centre · V15 → V16')}</summary>
   <div class="compare11"><span>${T('Mihrap','Mihrab')}</span><b>V15</b><b>V16</b>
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
  if(!['site11','filter11'].includes(e.target.id)||!dlg.contains(e.target))return;
  if(e.target.id==='site11')siteKey=e.target.value;else filter11=e.target.value;
  const top=dlg.scrollTop,id=e.target.id;draw();dlg.scrollTop=top;$('#'+id).focus({preventScroll:true})
 });
 function overlay(r,w,h){
  if(!r)return '';
  const u=Math.max(w,h)/480;
  const x=(r.x??r.x13)*w;
  const path=(d,c,t,dash='')=>`<path d="${d}" fill="none" stroke="#100a1a88" stroke-width="${u*(t+2)}" ${dash}/><path d="${d}" fill="none" stroke="${c}" stroke-width="${u*t}" ${dash}/>`;
  const row=r.rows.map(([a,b,c,d],i)=>path(`M${a*w} ${b*h}L${c*w} ${d*h}`,'#ffcf55',i?1.8:3,i?`stroke-dasharray="${5*u} ${3*u}"`:'')).join('');
  return `<g pointer-events="none">${regions(r,w,h)}${row}${r.reviewing&&r.reviewX!=null?path(`M${w*r.reviewX} ${h*.3}V${h*.94}`,'#ff9660',2,`stroke-dasharray="${3*u} ${4*u}"`):''}${r.x==null&&(r.score15!=null||r.x13==null)?'':path(`M${x} ${h*.32}V${h*.87}`,'#c2a2ff',2,`stroke-dasharray="${5*u} ${3*u}"`)+path(`M${x-7*u} ${h*.63}l${7*u} ${-7*u}l${7*u} ${7*u}l${-7*u} ${7*u}Z`,'#e4d6ff',2.5)}</g>`
 }
 function marks(){return work?.show10?overlay(work.pred10,work.w,work.h):''}
 function cancel(){worker?.terminate();worker=null;deepTask?.terminate();deepTask=null}
 async function deep(){
  const w=work,r=w?.pred10,img=$('#sourcephoto');
  if(!r||deepTask||!img)return;
  let task;try{task=deepTask=new Worker('worker15.js')}catch{toast(T('Model başlatılamadı.','Could not start model.'));return}
  const current=()=>work===w&&w.pred10===r&&img.isConnected&&deepTask===task;
  const end=(result)=>{
   clearTimeout(deadline);task.terminate();if(deepTask!==task)return;
   deepTask=null;
   if(work!==w||w.pred10!==r||!img.isConnected)return;
   if(result){w.pred10=Probe16.apply(r,result);w.show10=true}
   else toast(T('V16 açılamadı. Hızlı analiz korundu.','V16 unavailable. Quick results retained.'));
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
    const pixels=g.getImageData(0,0,336,336).data;task.postMessage({pixels,rows:r.rows,x14:r.x},[pixels.buffer])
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
    const task=worker=new Worker('worker14.js');
    try{
     pred=await new Promise((resolve,reject)=>{
      task.onmessage=e=>resolve(e.data);task.onerror=reject;task.postMessage({width,height,pixels},[pixels.buffer])
     })
    }finally{task.terminate();if(task===worker)worker=null}
   }
   if(!current())return;
   const saved=results?.catalogue?.[o.hash]||results?.catalogue?.[o.img];
   if(pred.id==null&&(saved?.keep||o.detector===16&&o.probe16))pred=Probe16.apply(pred,saved?.keep?saved:o.probe16);
   else if(pred.id==null&&Array.isArray(saved))pred=Probe15.apply(pred,saved);
   else if(pred.id==null&&o.detector===15&&(o.niche15===null||Number.isFinite(o.niche15)))pred=Probe15.apply(pred,[o.niche15,null,'feed']);
   w.pred10=pred;w.show10=!w.lines.length;render();drawMarks()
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
  node.innerHTML=`<div class="top10"><strong>${label()} <small>${r.context16!=null?'V16 · DINOv2':r.score15!=null?'V15 · DINOv2':'V14'}</small></strong>${yes||r.score15==null&&r.x13!=null||n||r.features11?.length?btn('toggle',w.show10?T('Gizle','Hide'):T('Göster','Show')):''}</div>
   <div>${tag(T('Halı','Carpet'),'gold')} ${n?`${n} ${T('çizgi','lines')} · ${signed(angle)}`:missing}${result(r.row,r.hasRow,n)}</div>
   <div>${tag(T('Mihrap','Mihrab'),'violet')} ${yes?`${T('Soldan %','From left · ')}${Math.round(100*r.x)}${T('','%')}${offset==null?'':' · '+signed(offset)}`:missing}${result(r.front,r.hasFront,yes)}</div>
   ${r.reviewX!=null?`<aside class="review16">${T('İkinci inceleme · çevre kontrolü zayıf','Second review · weak context')} ${btn('review',r.reviewing&&w.show10?T('Adayı gizle','Hide candidate'):T('Adayı göster','Show candidate'))}</aside>`:''}
   ${r.score15!=null?'<small>'+T('Görsel aday. Yön için saha referansı gerekli.','Visual cue. A field reference is required for bearings.')+'</small>':deepTask?'<small>'+T('DINOv2 cihazda hazırlanıyor…','Preparing DINOv2 locally…')+'</small>':btn('deep',T('V16 ile incele · ilk yükleme 36 MB','Run V16 · 36 MB first download'),'use10')}
   ${r.score15!=null?'':r.cue14==='abstain'?'<small>'+T('İncele · V13 adayı mor çizgiyle gösteriliyor. V14 bu konumu desteklemiyor.','Review · V13 candidate in purple. V14 abstained.')+'</small>':r.cue14==='symmetry'?'<small>'+T('İncele · Merkez tahmini saf ve simetriye dayanıyor. Nişi fotoğrafta kontrol et.','Review · Centre inferred from rows and symmetry. Check the niche visually.')+'</small>':''}
   ${r.method13==='strip'?'<small>'+T('Dar zemin şeridi algılandı. Duvar ve halı sınırını kontrol et.','Narrow floor strip. Check the wall and carpet boundary.')+'</small>':''}
   ${context11(r,w.p)}${yaw(w,r)}<small>${T('Açılar fotoğraftaki çizgi eğimini ve varsa kamera merkezinden mihraba yatay bakışı gösterir. Mihrap ekseni, ön duvar varsayımına dayanır. ± değeri çizgi ve odak duyarlılığıdır. Coğrafi yön için referansları doğrula.','Angles show image slope and, with lens data, horizontal sight offset to the niche. Axis assumes the front wall. ± shows sensitivity to line and lens errors. Verify references for a compass bearing.')}</small>
   ${w.autoWall10&&w.autoWall10===w.lines[2]?'<b>'+T('Mavi çizgi tahminidir. Duvarı seçip iki noktayı yeniden işaretle.','The blue line is provisional. Select Wall and mark both endpoints.')+'</b>':''}
   <div class="act10">${(n&&(r.refs.length===3||w.lines.length>=3)||!n&&r.refs.length===3&&!w.lines.length)?btn('apply',w.lines.length>=3?T('Safları değiştir','Replace rows'):T('Çizgileri dene','Try lines'),'use10'):''}${btn('bench:'+city,T('Test sonuçları','Test results'))}</div>`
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
 function draw(){
  const rows=filtered(),demo=list(page).find(a=>a.id===featured(page)),get=o=>results.items.find(a=>a.hash===o.hash);
  const [a,b]=results[page];
  dlg.innerHTML=`<div class="view10">
   <div class="row"><h2>${label()} <small>V16</small></h2>${ib('close','x',T('Kapat','Close'))}</div>
   <div class="tabs10">${['ist','par'].map(c=>btn('bench:'+c,title(c)+' · '+list(c).length,page===c?'sel':'')).join('')}</div>
   <div class="hero10"><div><button class="lens10" data-a="v10:photo:${demo.id}"><img src="${demo.img}" alt="${esc(demo.title)}"><svg viewBox="0 0 480 340" preserveAspectRatio="none">${overlay(get(demo),480,340)}</svg><span>${ic('scan',18)} ${T('İncele','Inspect')}</span></button>
    <small>${link(demo.url,esc(demo.by))} · ${link(demo.link,esc(demo.license))}</small></div>
    <div class="scores10">${metric(a,T('Halı çizgisi','Carpet line'),'gold')}${metric(b,T('Mihrap merkezi','Mihrab centre'),'violet')}</div></div>
    <p>${page==='ist'?T('7 cami · Mihrap testinde her cami sırayla eğitim dışında tutuldu.','7 mosques · Each was held out for its niche test.'):T('Paris Büyük Camii · İstanbul ağırlıklarıyla yeniden test.','Grand Mosque of Paris · Retested with Istanbul weights.')} ${T('Bu test, çizgi ve nişin karedeki konumunu ölçer. Kıble yönü için saha ölçümü gerekir.','This evaluates image position. Compass accuracy requires field measurements.')}</p>
    ${summary16(results,page,btn)}${compareRows13(a)}<details><summary>${T('Nasıl ölçtük?','Method')}</summary><p>${T('Elle işaretlenmiş örneklerle karşılaştırmada ilk halı çizgisi ±3° eğim ve orta noktada ±%4 kare yüksekliği içinde olmalı. Ana mihrapta tolerans kare genişliğinin ±%12’si. Çizgi veya mihrap yokken yapılan öneriler de hatalara dahil. İstanbul verisi yöntemi geliştirmek için kullanıldı.','One visual annotation pass, reviewed. Top line must match within 3° and 4% of image height at centre. Niche tolerance is 12% of image width. Errors include proposals on negatives. Istanbul was used for development.')}</p></details>
    ${comparison11(a,b)}${trial15(results)}${controls11()}<div class="top10"><strong>${rows.length} / ${list(page).length} ${T('fotoğraf','photos')}</strong>${btn('csv',ic('save8',16)+' CSV')}</div>
    <div class="table10"><header><span>${T('Kaynak','Source')}</span>${legend()}<i></i></header>${rows.map(o=>{
     const r=get(o),p=places[idx5.get(o.key)];
     return btn('photo:'+o.id,`<span>${esc(p?.n||title(page))}<small>#${o.id} · ${o.date||'—'}</small></span><span>${verdict(r.row,r.hasRow,r.rows.length)}</span><span>${verdict(r.front,r.hasFront,r.x!=null)}</span>${ic('next',15)}`)
    }).join('')}${rows.length?'':'<p>'+T('Bu filtreye uyan fotoğraf yok.','No matching photos.')+'</p>'}</div></div>`
 }
 async function show(city){
  siteKey='';filter11='';const id=++serial;page=city==='par'?'par':'ist';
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
  csv8('qible-v16-'+page,[['id','osm','photo','source','author','license','sha1','slope_deg','niche_x_fraction','row_visible','row_match','niche_visible','niche_match','structure_candidates','row_detector','previous_row_match','x13','cue14','x14','dino_score','x15','review_x','context_score','row_v15'],...filtered().map(o=>{
   const r=photoData(o);return [o.id,o.key,o.title,o.url,o.by,o.license,o.hash,r.angle,r.x,r.hasRow,r.row,r.hasFront,r.front,r.features11.map(a=>name11(a.type)).join(' / '),r.method13,baseline13.items.find(a=>a.hash===o.hash)?.row,r.x13,r.cue14,r.x14,r.score15,r.x15,r.reviewX,r.context16,oldReport.items.find(a=>a.hash===o.hash)?.row]
  })])
 }
 document.addEventListener('click',e=>{
  const [a,k,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];if(a!=='v10')return;
  if(k==='bench')show(id);if(k==='photo')openPhoto(id);if(k==='csv')csv();
  if(k==='toggle'&&work){work.show10=!work.show10;render();drawMarks()}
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
  if(/-(paris|goruntu)$/.test(location.hash))history.replaceState({},'',hash5(selectedPlace()))
 }});
 return {show,start,marks,render,paris,read,cancel}
})();
function trial15(report){
 const hit=(x,t)=>x!=null&&Math.abs(x-t)<=.12000001;
 const block=(k,title)=>{
  const list=report.scores[k].slice(1),s=list[2],n=s.total-s.unscored;
  const line=(name,fn)=>`<span>${name}</span>`+list.map(o=>`<b>${fn(o)}</b>`).join('');
  return `<section class="panel15"><strong>${title} · ${s.total}</strong>
   <div class="grid15"><span>${n} ${T('puanlandı','scored')}</span><b>V14</b><b>V15</b><b>V16</b>
   ${line(T('Bulunan','Found')+' / '+s.visible,o=>o.match)}
   ${line(T('Yanlış alarm','False alarm')+' / '+(n-s.visible),o=>o.falseOnEmpty)}
   ${line(T('Toplam öneri','Proposals'),o=>o.proposed)}</div></section>`
 };
 const recovered=report.cases.filter(o=>!hit(o.x15,o.t)&&hit(o.x,o.t));
 const lost=report.cases.filter(o=>hit(o.x15,o.t)&&!hit(o.x,o.t));
 const frame=o=>{
  const pos=x=>x==null?'—':Math.round(100*x)+'%';
  return `<figure><a href="${esc(o.url)}" target="_blank" rel="noreferrer"><img alt="${esc(o.name)}" referrerpolicy="no-referrer" src="${esc(o.img)}" loading="lazy"><i style="left:${100*o.t}%"></i>${o.x==null?'':`<i class="pred15" style="left:${100*o.x}%"></i>`}</a>
   <figcaption><strong>#${o.id} · ${esc(o.name)}</strong><br>V15 ${pos(o.x15)} → V16 ${pos(o.x)}<br>${link(o.url,esc(o.by))} · ${o.link?link(o.link,esc(o.license)):esc(o.license)}</figcaption></figure>`
 };
 return `<details class="more11 compare13"><summary>${T('Eğitim dışında','Held out')} · 200 + 35 + 64 ${T('görsel','images')}</summary>
 ${block('blind',T('V14 test seti','V14 test set'))}
 <p>${T('Sarı kesik çizgi görsel etiketi, mor çizgi V16 tahminini gösterir. Konumlar soldan ölçülür. Fotoğrafı açmak için dokun.','Dashed gold is the annotation, purple is V16. Positions are measured from the left. Tap a photo for its source.')}</p>
 ${recovered.length?`<details><summary>V16 +${recovered.length}</summary><div class="cases15">${recovered.map(frame).join('')}</div></details>`:''}
 <details><summary>${T('V16’da incelemeye ayrılan doğru adaylar','Correct proposals held for review in V16')} · ${lost.length}</summary><div class="cases15">${lost.map(frame).join('')}</div></details>
 <details><summary>${T('Saf varlığı · 172 kare','Row presence · 172 frames')}</summary><p>${T('34 pozitif karede 13 eşleşme korundu. 138 negatif karede yanlış alarm 24’ten 9’a indi. 28 belirsiz kare hariç. Bu sette eğim ölçülmedi.','13 of 34 positives retained. False alarms dropped from 24 to 9 in 138 negatives. 28 unclear frames excluded. No slope labels here.')}</p></details>
 <details><summary>${T('İkinci inceleme · tüm gruplar','Second review · all sets')} · ${report.review.length}</summary><p>${T('V15 önerileri. Yıldız, görsel etiketle eşleşmeyi gösterir.','V15 proposals. A star marks an annotation match.')}</p><div class="reviewList16">${report.review.map(o=>link(o.url,esc(o.id)+' · '+Math.round(o.x15*100)+'%'+(hit(o.x15,o.t)?' ★':''))).join('')}</div></details>
 ${block('extra',T('Ek arşiv','Additional archive'))}${block('fresh',T('Yeni kontrol grubu','New control set'))}
 <p>${T('Belirsiz kareler puan dışında. Tek görsel değerlendirme kullanıldı. Benzer çekimler var. Yanlış alarm, görünür mihrap bulunmayan karede yapılan öneridir.','Ambiguous frames excluded. Single visual annotation pass, with similar views. A false alarm is a proposal without a visible niche.')}</p></details>`
}
function summary16(report,page,btn){
 const [,,,s]=report.scores[page],old=report.scores[page][2];
 const held=report.items.filter(r=>r.id.startsWith('p')===(page==='par')&&r.reviewX!=null);
 return `<section class="panel15 checks16"><strong>${T('Mihrap · yanlış alarm','Mihrab · false alarms')}</strong>
 <div class="delta16"><span>V15 <b>${old.falseOnEmpty}</b></span><span>→</span><span>V16 <b>${s.falseOnEmpty}</b></span><small>${s.match} / ${s.visible} ${T('eşleşti','matched')}</small></div>
 <p>${page==='par'?T('İki sütunlu görünüm, iki kapı ve bir avizeli kare ikinci incelemeye ayrıldı.','Two views with columns, two doors and a chandelier view were flagged for review.'):T('Çevre kontrolünden geçmeyen adayları turuncu çizgiyle inceleyebilirsin.','Inspect held candidates with an orange guide.')}</p>
 <div class="act10">${held.map(r=>btn('photo:'+r.id,'#'+r.id)).join('')}</div></section>`
}

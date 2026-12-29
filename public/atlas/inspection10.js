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
  const row=Multi77.family(r.rows,w,h).map(([a,b,c,d],i)=>path(`M${a*w} ${b*h}L${c*w} ${d*h}`,'#ffcf55',i?1.8:3,i?`stroke-dasharray="${5*u} ${3*u}"`:'')).join('');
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
  const seen=Multi77.inspect(r,w.w,w.h,w.f),yes=r.x!=null,n=seen.rows.length,angle=seen.slope;
  const offset=yes&&w.f>=12&&w.f<=250?Math.atan((r.x-.5)*w.w*Math.hypot(36,24)/(w.f*Math.hypot(w.w,w.h)))*180/Math.PI:null;
  const test=r.id!=null,city=r.id?.startsWith('p')?'par':'ist';
  const result=(ok,visible,guess)=>test?' · '+T('Arşiv etiketi','Archive label')+' · '+verdict(ok,visible,guess):'';
  const missing=T('Aday yok','No candidate');
  node.innerHTML=`<div class="top10"><strong>${label()} <small>${r.action40?'V41 · DINOv2':r.action39?'V39 · DINOv2':r.action38?'V38 · DINOv2':r.action27?'V27 · DINOv2':r.action26?'V26 · DINOv2':r.action25?'V25 · DINOv2':r.action24?'V24 · DINOv2':r.action23?'V23 · DINOv2':r.views17?'V17 · DINOv2':r.context16!=null?'V16 · DINOv2':r.score15!=null?'V15 · DINOv2':'V14'}</small></strong>${yes||r.score15==null&&r.x13!=null||n||(r.features25||r.features11)?.length?btn('toggle',w.show10?T('Gizle','Hide'):T('Göster','Show')):''}</div>
   <div>${tag(T('Halı','Carpet'),'gold')} ${n?`${n} ${T('çizgi','lines')} · ${signed(angle)}`:missing}${result(r.row,r.hasRow,n)}</div>
   <small>${T('Otomatik analiz','Automatic analysis')} · ${Multi77.describe(seen)}</small>
   <div>${tag(T('Mihrap','Mihrab'),'violet')} ${yes?`${T('Soldan %','From left · ')}${Math.round(100*r.x)}${T('','%')}${offset==null?'':' · '+signed(offset)}`:missing}${result(r.front,r.hasFront,yes)}</div>
   ${r.hint41?`<aside class="review16">${T('Olası mihrap bölgesi · ölçüme eklenmedi','Possible niche area · excluded from measurements')} ${btn('crop41',r.show41&&w.show10?T('Gizle','Hide'):T('İncele','Inspect'))}</aside>`:''}
   ${r.action40?.check?'<aside class="review16">'+(r.action40.state==='motif'?T('Tekrarlayan desen bulundu. Saf çizgilerini elle kontrol et.','Repeating pattern found. Check the rows manually.'):T('Saf izi zayıf. Ölçümden önce çizgileri kontrol et.','Weak row cue. Review the lines before measuring.'))+'</aside>':''}
   ${(r.rows24??r.rows23)?`<aside class="review16">${T('İki olası saf çizgisi · ölçüme eklenmedi','Two possible bands · excluded from readings')} ${btn('weak',r.show23&&w.show10?T('Gizle','Hide'):T('İncele','Inspect'))}</aside>`:''}
   ${Review25.reason(r)?'<small>'+Review25.reason(r)+'</small>':r.action25==='door'?'<small>'+T('Kapı olasılığı nedeniyle incelemeye ayrıldı','Held for a possible doorway')+'</small>':['aligned','arch','flanked'].includes(r.action25)?'<small>'+T('Mimari çevreyle desteklenen aday','Candidate supported by surrounding architecture')+'</small>':['detail','spatial'].includes(r.action24)?'<small>'+T('İki yakın planda aynı mihrap adayı','Consistent niche across two close-ups')+'</small>':r.action23==='recover'?'<small>'+T('Ek modelin desteklediği mihrap adayı','Niche candidate supported by the extra model')+'</small>':r.method17&&r.x!=null?`<small>${explain17(r.method17)}</small>`:''}
   ${r.reviewX!=null?`<aside class="review16">${r.action23==='hold'?T('Modeller uyuşmadı','Models disagree'):r.method17?explain17(r.method17):T('İkinci inceleme · çevre kontrolü zayıf','Second review · weak context')} ${btn('review',r.reviewing&&w.show10?T('Adayı gizle','Hide candidate'):T('Adayı göster','Show candidate'))}</aside>`:''}
   ${r.score15!=null?'<small>'+T('Görsel aday. Yön için saha referansı gerekli.','Visual cue. A field reference is required for bearings.')+'</small>':deepTask?'<small>'+T('DINOv2 cihazda hazırlanıyor…','Preparing DINOv2 locally…')+'</small>':btn('deep',T('V41 ile incele · ilk yükleme 36 MB','Run V41 · 36 MB first download'),'use10')}
   ${r.score15!=null?'':r.cue14==='abstain'?'<small>'+T('İncele · V13 adayı mor çizgiyle gösteriliyor. V14 bu konumu desteklemiyor.','Review · V13 candidate in purple. V14 abstained.')+'</small>':r.cue14==='symmetry'?'<small>'+T('İncele · Merkez tahmini saf ve simetriye dayanıyor. Nişi fotoğrafta kontrol et.','Review · Centre inferred from rows and symmetry. Check the niche visually.')+'</small>':''}
   ${r.method13==='strip'?'<small>'+T('Dar zemin şeridi algılandı. Duvar ve halı sınırını kontrol et.','Narrow floor strip. Check the wall and carpet boundary.')+'</small>':''}
   ${Review25.strip(seen.rows)}${context11(r,w.p)}${yaw(w,r)}<small>${T('Açılar fotoğraftaki çizgi eğimini ve varsa kamera merkezinden mihraba yatay bakışı gösterir. Mihrap ekseni, ön duvar varsayımına dayanır. ± değeri çizgi ve odak duyarlılığıdır. Coğrafi yön için referansları doğrula.','Angles show image slope and, with lens data, horizontal sight offset to the niche. Axis assumes the front wall. ± shows sensitivity to line and lens errors. Verify references for a compass bearing.')}</small>
   ${w.autoWall10&&w.autoWall10===w.lines[2]?'<b>'+T('Mavi çizgi tahminidir. Duvarı seçip iki noktayı yeniden işaretle.','The blue line is provisional. Select Wall and mark both endpoints.')+'</b>':''}
   <div class="act10">${(n&&(r.refs.length===3||w.lines.length>=3)||!n&&r.refs.length===3&&!w.lines.length)?btn('apply',w.lines.length>=3?T('Safları değiştir','Replace rows'):T('Çizgileri dene','Try lines'),'use10'):''}${btn('bench:'+city,T('Test sonuçları','Test results'))}</div>`;
  Review25.connect(node,$('#sourcephoto'),seen.rows)
 }
 function apply(){
  const w=work,r=w.pred10;
  if(!r||!w.w||w.tmp||w.lines.length>0&&w.lines.length<3){toast(T('Önce eksik referansları tamamla.','Complete reference lines first.'));return}
  const px=l=>l.map((v,i)=>v*(i%2?w.h:w.w));
  const refs=w.lines.length>=3?w.lines.slice(0,3):r.refs.map(px);
  if(refs.length!==3)return;
  w.undo={lines:w.lines.slice(),which:w.which,assisted11:w.assisted11,autoWall10:w.autoWall10,show10:w.show10};
  if(!w.lines.length)w.autoWall10=refs[2];
  wChange();w.assisted11=true;w.lines=[...refs,...Multi77.family(r.rows,w.w,w.h).map(px)];w.which=refs[2]===w.autoWall10?2:3;w.show10=false;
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

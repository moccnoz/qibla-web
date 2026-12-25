const inspection10=(()=>{
 let manifest,results,pending,worker,page='ist',serial=0;
 const featured=city=>city==='ist'?'17':'p7';
 const list=city=>(manifest||[]).filter(o=>o.city===city);
 const label=()=>T('Görüntü analizi','Image analysis');
 const title=city=>city==='ist'?T('İstanbul','Istanbul'):'Paris';
 const btn=(a,s,c='')=>el('v10:'+a,s,c);
 function read(){
  if(!pending)pending=Promise.all(['samples10','results10'].map(n=>fetch(n+'.json').then(r=>r.json()))).then(([samples,report])=>{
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
 function overlay(r,w,h){
  if(!r)return '';
  const u=Math.max(w,h)/480;
  const x=r.x*w;
  const path=(d,c,t,dash='')=>`<path d="${d}" fill="none" stroke="#100a1a88" stroke-width="${u*(t+2)}" ${dash}/><path d="${d}" fill="none" stroke="${c}" stroke-width="${u*t}" ${dash}/>`;
  const row=r.rows.map(([a,b,c,d],i)=>path(`M${a*w} ${b*h}L${c*w} ${d*h}`,'#ffcf55',i?1.8:3,i?`stroke-dasharray="${5*u} ${3*u}"`:'')).join('');
  return `<g pointer-events="none">${row}${r.x==null?'':path(`M${x} ${h*.32}V${h*.87}`,'#c2a2ff',2,`stroke-dasharray="${5*u} ${3*u}"`)+path(`M${x-7*u} ${h*.63}l${7*u} ${-7*u}l${7*u} ${7*u}l${-7*u} ${7*u}Z`,'#e4d6ff',2.5)}</g>`
 }
 function marks(){return work?.show10?overlay(work.pred10,work.w,work.h):''}
 function cancel(){worker?.terminate();worker=null}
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
    const task=worker=new Worker('vision10.js');
    try{
     pred=await new Promise((resolve,reject)=>{
      task.onmessage=e=>resolve(e.data);task.onerror=reject;task.postMessage({width,height,pixels},[pixels.buffer])
     })
    }finally{task.terminate();if(task===worker)worker=null}
   }
   if(!current())return;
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
  node.innerHTML=`<div class="top10"><strong>${label()} <small>β</small></strong>${yes||n?btn('toggle',w.show10?T('Gizle','Hide'):T('Göster','Show')):''}</div>
   <div>${tag(T('Halı','Carpet'),'gold')} ${n?`${n} ${T('çizgi','lines')} · ${signed(angle)}`:missing}${result(r.row,r.hasRow,n)}</div>
   <div>${tag(T('Mihrap','Mihrab'),'violet')} ${yes?`${T('Soldan %','From left · ')}${Math.round(100*r.x)}${T('','%')}${offset==null?'':' · '+signed(offset)}`:missing}${result(r.front,r.hasFront,yes)}</div>
   ${yaw(w,r)}<small>${T('Açılar fotoğraftaki çizgi eğimini ve varsa kamera merkezinden mihraba yatay bakışı gösterir. Mihrap ekseni, ön duvar varsayımına dayanır. ± değeri çizgi ve odak duyarlılığıdır. Coğrafi yön için referansları doğrula.','Angles show image slope and, with lens data, horizontal sight offset to the niche. Axis assumes the front wall. ± shows sensitivity to line and lens errors. Verify references for a compass bearing.')}</small>
   ${w.autoWall10&&w.autoWall10===w.lines[2]?'<b>'+T('Mavi çizgi tahminidir. Duvarı seçip iki noktayı yeniden işaretle.','The blue line is provisional. Select Wall and mark both endpoints.')+'</b>':''}
   <div class="act10">${(n&&(r.refs.length===3||w.lines.length>=3)||!n&&r.refs.length===3&&!w.lines.length)?btn('apply',w.lines.length>=3?T('Safları değiştir','Replace rows'):T('Çizgileri dene','Try lines'),'use10'):''}${btn('bench:'+city,T('Test sonuçları','Test results')+' ↗')}</div>`
 }
 function apply(){
  const w=work,r=w.pred10;
  if(!r||!w.w||w.tmp||w.lines.length>0&&w.lines.length<3){toast(T('Önce eksik referansları tamamla.','Complete reference lines first.'));return}
  const px=l=>l.map((v,i)=>v*(i%2?w.h:w.w));
  const refs=w.lines.length>=3?w.lines.slice(0,3):r.refs.map(px);
  if(refs.length!==3)return;
  w.undo={lines:w.lines.slice(),which:w.which,autoWall10:w.autoWall10,show10:w.show10};
  if(!w.lines.length)w.autoWall10=refs[2];
  wChange();w.lines=[...refs,...r.rows.map(px)];w.which=refs[2]===w.autoWall10?2:3;w.show10=false;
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
  const rows=list(page),demo=rows.find(a=>a.id===featured(page)),get=o=>results.items.find(a=>a.hash===o.hash);
  const [a,b]=results[page];
  dlg.innerHTML=`<div class="view10">
   <div class="row"><h2>${label()} <small>V10</small></h2>${ib('close','x',T('Kapat','Close'))}</div>
   <div class="tabs10">${['ist','par'].map(c=>btn('bench:'+c,title(c)+' · '+list(c).length,page===c?'sel':'')).join('')}</div>
   <div class="hero10"><div><button class="lens10" data-a="v10:photo:${demo.id}"><img src="${demo.img}" alt="${esc(demo.title)}"><svg viewBox="0 0 480 340" preserveAspectRatio="none">${overlay(get(demo),480,340)}</svg><span>${ic('scan',18)} ${T('İncele','Inspect')}</span></button>
    <small>${link(demo.url,esc(demo.by))} · ${link(demo.link,esc(demo.license))}</small></div>
    <div class="scores10">${metric(a,T('Halı çizgisi','Carpet line'),'gold')}${metric(b,T('Mihrap merkezi','Mihrab centre'),'violet')}</div></div>
    <p>${page==='ist'?T('7 cami · Her cami, diğer altı camiyle eğitilen modelle sınandı.','7 mosques · Each tested on a model trained on the other six.'):T('Paris Büyük Camii · İstanbul modeli ile ayrı test.','Grand Mosque of Paris · Separate test with the Istanbul model.')} ${T('Bu test, çizgi ve nişin karedeki konumunu ölçer. Kıble yönü için saha ölçümü gerekir.','This evaluates image position. Compass accuracy requires field measurements.')}</p>
    <details><summary>${T('Nasıl ölçtük?','Method')}</summary><p>${T('Elle işaretlenmiş örneklerle karşılaştırmada ilk halı çizgisi ±3° eğim ve orta noktada ±%4 kare yüksekliği içinde olmalı. Ana mihrapta tolerans kare genişliğinin ±%12’si. Çizgi veya mihrap yokken yapılan öneriler de hatalara dahil. İstanbul verisi yöntemi geliştirmek için kullanıldı.','One visual annotation pass, reviewed. Top line must match within 3° and 4% of image height at centre. Niche tolerance is 12% of image width. Errors include proposals on negatives. Istanbul was used for development.')}</p></details>
    <div class="top10"><strong>${rows.length} ${T('fotoğraf','photos')}</strong>${btn('csv',ic('save8',16)+' CSV')}</div>
    <div class="table10"><header><span>${T('Kaynak','Source')}</span>${legend()}<i></i></header>${rows.map(o=>{
     const r=get(o),p=places[idx5.get(o.key)];
     return btn('photo:'+o.id,`<span>${esc(p?.n||title(page))}<small>#${o.id} · ${o.date||'—'}</small></span><span>${verdict(r.row,r.hasRow,r.rows.length)}</span><span>${verdict(r.front,r.hasFront,r.x!=null)}</span>${ic('next',15)}`)
    }).join('')}</div></div>`
 }
 async function show(city){
  const id=++serial;page=city==='par'?'par':'ist';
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
  csv8('qible-v10-'+page,[['id','osm','photo','source','author','license','sha1','slope_deg','niche_x_fraction','row_visible','row_match','niche_visible','niche_match'],...list(page).map(o=>{
   const r=photoData(o);return [o.id,o.key,o.title,o.url,o.by,o.license,o.hash,r.angle,r.x,r.hasRow,r.row,r.hasFront,r.front]
  })])
 }
 document.addEventListener('click',e=>{
  const [a,k,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];if(a!=='v10')return;
  if(k==='bench')show(id);if(k==='photo')openPhoto(id);if(k==='csv')csv();
  if(k==='toggle'&&work){work.show10=!work.show10;render();drawMarks()}
  if(k==='apply'&&work)apply()
 });
 labNode.addEventListener('close',()=>{if(!labNode.open)cancel()});
 dlg.addEventListener('close',()=>{if(!dlg.open&&dlg.classList.contains('bench10')){
  dlg.classList.remove('bench10');serial++;
  if(/-(paris|goruntu)$/.test(location.hash))history.replaceState({},'',hash5(selectedPlace()))
 }});
 return {show,start,marks,render,paris,read,cancel}
})();

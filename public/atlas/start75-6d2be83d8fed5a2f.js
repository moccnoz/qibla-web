/* process68.js */
const Process68=(()=>{
 let timer,session;
 const tr=(...a)=>a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
 const label=()=>tr('Saf analizini başlat','Start row analysis','Reihenanalyse starten','Analyser les rangs','开始排线分析','開始排線分析');
 const trigger=(compact=false)=>el('start68',ic('scan',20)+(compact?'':label()),compact?'secondary rowIcon69':'start68 secondary',label());
 function action(p){
  if(p.aux||p.unknown)return Live67.allowed(p)?trigger(true):'';
  if(!Live67.allowed(p)||Selected67.state(p)?.analysis?.rows?.length)return el('lab',ic('scan',20)+'<i data-cue67>'+Selected67.cueBadge(p)+'</i>','secondary openLab rowIcon69',labName());
  return trigger(true)
 }
 function start(p){
  if(!Live67.allowed(p))return;
  const time=performance.now();
  let s=Selected67.state(p);
  if(!s||!s.auto||(!s.pending&&!s.computing&&!s.analysis?.rows.length)){
   Selected67.activate(p,true,true);s=Selected67.state(p)
  }else s.joined=true;
  s.manual=true;
  clearInterval(timer);
  const panel=Center33.panel(tr('Saf analizi','Row analysis','Reihenanalyse','Analyse des rangs','排线分析','排線分析'),
   '<div class="process68"><b>'+esc(Locale52.label(p))+'</b><div class="track68"></div><div role="status" aria-live="polite"></div><div class="time68" aria-live="off"></div><footer></footer></div>');
  session={s,panel,time};
  timer=setInterval(()=>refresh(s),100);refresh(s)
 }
 function refresh(s){
  if(session?.s!==s)return;
  const {panel,time}=session;
  if(!panel.isConnected||!dlg.open||s!==Selected67.state(s.p)){
   clearInterval(timer);session=null;
   if(panel.isConnected&&dlg.open)dlg.close();
   return
  }
  const a=s.analysis,n=a?.rows?.length||0,done=!(s.pending&&!s.mediaDone69||s.computing||s.radar);
  const phase=!done&&n?tr('Diğer fotoğraflar inceleniyor…','Checking other photos…','Weitere Fotos werden geprüft…','Analyse des autres photos…','正在检查其他照片…','正在檢查其他照片…'):n?n+' '+T('olası saf çizgisi bulundu','possible row lines found'):
   s.computing?T('Halı çizgileri ve mihrap aranıyor…','Looking for carpet lines and a mihrab…'):
   !done?T('İç mekan fotoğrafları aranıyor…','Looking for interior photos…'):
   a?T('Belirgin saf çizgisi bulunamadı','No clear row lines found'):
   s.analysisError?T('Fotoğraf işlenemedi','Photo processing failed'):
   s.r?.errors?T('Bazı kaynaklara erişilemedi. Uygun fotoğraf bulunamadı.','Some sources unavailable. No suitable photo found.'):
   T('Uygun iç mekan fotoğrafı bulunamadı','No suitable interior photo found');
  const msg=panel.querySelector('[role=status]');
  if(session.phase!==phase||session.processed!==s.processed){
   session.processed=s.processed;
   session.phase=phase;
   msg.innerHTML='<strong>'+phase+'</strong><p>'+(done?(a?Multi77.summary(s.samples,Locale52.current)+'<br>':'')+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.'):T('İç mekandaki saf çizgilerini ve mihrap izlerini kontrol ediyoruz.','Checking the interior for prayer rows and mihrab cues.'))+'</p>'
  }
  const elapsed=((performance.now()-time)/1000).toLocaleString(english?'en':'tr',{minimumFractionDigits:2,maximumFractionDigits:2});
  panel.querySelector('.time68').textContent=elapsed+T(' sn',' s')+' · '+(s.processed||0)+T(' fotoğraf işlendi',' photos processed')+(s.manual&&s.joined?T(' · Devam eden tarama',' · Joined active scan'):'');
  if(done){
   clearInterval(timer);session=null;
   panel.querySelector('.track68').classList.add('done68');
   const gallery=!n&&!s.r?.mismatch&&Profile69.known(s.p)?.gallery;
   panel.querySelector('footer').innerHTML=(gallery?link(gallery,T('Yandex’te iç mekanı incele ↗','View interior on Yandex ↗')):'')+(a?link(a.o.url,esc(a.o.by||'Commons')+' ↗'):'')+(!s.p.aux&&!s.p.unknown?el('preview67',n?T('Çizgileri incele','Inspect lines'):T('Manuel incele','Review manually'),'primary'):'')+(!n?el('start68',T('Tekrar dene','Retry'),'secondary'):'')
  }
 }
 return {action,label,start,trigger,refresh}
})();

// Each image stays in its own camera frame. Never combine slopes or write a bearing.
const Multi77=(()=>{
 function usable(o){
  const t=(o.title||o.file||'').toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/ı/g,'i').replace(/_/g,' ');
  return !/\b(hazire\w*|mezar\w*|gravestones?|graves?|graveyard|tombstones?|cemetery|burial ground)\b/.test(t)&&
   (!/\b(minber\w*|minbar\w*|mimber\w*|pulpit)\b/.test(t)||/mihr[ae][bp]|prayer hall|general view|genel gorunum|محراب/.test(t))
 }
 function unique(items){
  const seen=new Set();
  return items.filter(o=>{
   if(!usable(o))return false;
   const ids=[o.hash,o.url,o.img].filter(Boolean);
   if(!ids.length||ids.some(k=>seen.has(k)))return false;
   ids.forEach(k=>seen.add(k));return true
  })
 }
 function best(frames){
  const score=a=>(a.rows.length?100:0)+(a.fit?20:0)+(a.x!=null?10:0)+Math.min(6,a.rows.length);
  return frames.reduce((a,b)=>!a||score(b)>score(a)?b:a,null)
 }
 function summary(frames,lang){
  const n=frames.length,r=frames.filter(a=>a.rows.length).length,m=frames.filter(a=>a.x!=null).length;
  const [photo,row,niche]=({tr:['Fotoğraf','Saf izi','Mihrap adayı'],de:['Fotos','Reihenspuren','Möglicher Mihrab'],fr:['Photos','Traces de rangs','Mihrab possible'],'zh-Hans':['照片','排线线索','疑似米哈拉布'],'zh-Hant':['照片','排線線索','疑似米哈拉布']})[lang]||['Photos','Row cues','Possible mihrab'];
  return n?photo+' '+n+' · '+row+' '+r+'/'+n+' · '+niche+' '+m+'/'+n:''
 }
 return {usable,unique,best,summary}
})();
if(typeof module==='object')module.exports=Multi77;

;
/* sources.js */

const curated=[
 [1, "", "Istanbul Suleymaniye Mosque Interior Entrance side 2015 1287.jpg", "Istanbul Suleymaniye Mosque Interior Entrance side 2015 1287.jpg", "https://commons.wikimedia.org/wiki/File:Istanbul_Suleymaniye_Mosque_Interior_Entrance_side_2015_1287.jpg", "2015-06-30"],
 [1, "", "Istanbul Suleymaniye Mosque Interior 2015 1303.jpg", "Istanbul Suleymaniye Mosque Interior 2015 1303.jpg", "https://commons.wikimedia.org/wiki/File:Istanbul_Suleymaniye_Mosque_Interior_2015_1303.jpg", "2015-06-30"],
 [1, "", "Istanbul IMG 1035 (6293927983).jpg", "Istanbul IMG 1035 (6293927983).jpg", "https://commons.wikimedia.org/wiki/File:Istanbul_IMG_1035_(6293927983).jpg", "2011-09-26"],
 [1, "", "Istanbul Feb 2020 11 30 44 639000.jpeg", "Istanbul Feb 2020 11 30 44 639000.jpeg", "https://commons.wikimedia.org/wiki/File:Istanbul_Feb_2020_11_30_44_639000.jpeg", "2020-02-27"],
 [1, "", "Istanbul Süleymaniye Mosque interior Imam preaching 2012 6045.jpg", "Istanbul Süleymaniye Mosque interior Imam preaching 2012 6045.jpg", "https://commons.wikimedia.org/wiki/File:Istanbul_S%C3%BCleymaniye_Mosque_interior_Imam_preaching_2012_6045.jpg", "2012-12-09"],
 [1, "", "Süleymaniye · Mihrap", "Süleymaniye · Mihrab", "https://commons.wikimedia.org/wiki/File:Istanbul_Suleymaniye_Mosque_Interior_Mihrab_2015_1283.jpg", "2015-06-30"], [1, "", "Süleymaniye · Halı detayı", "Süleymaniye · Carpet detail", "https://commons.wikimedia.org/wiki/File:S%C3%BCleymaniye_Mosque_carpet.jpg", "2011-09-26"], [1, "", "Süleymaniye · İç mekan", "Süleymaniye · Interior", "https://commons.wikimedia.org/wiki/File:Istanbul_Feb_2020_11_30_44_639000.jpeg", "2020-02-27"],
 [7,'','G. Dall’Orto · Mihrap yönü · Otomatik tarama','G. Dall’Orto · Mihrab view · Automated search','https://commons.wikimedia.org/wiki/File:DSC04649_Istanbul_-_Sehzade_camii_-_Foto_G._Dall%27Orto_29-5-2006.jpg','2006-05-29'],
 [1,'2026-01-04','Fera · Süleymaniye iç turu','Fera · Süleymaniye interior','https://www.youtube.com/watch?v=yZmHIUViQd4'],
 [2,'2023-11-16','Fera · Restorasyon sonrası iç tur','Fera · Post-restoration tour','https://www.youtube.com/watch?v=jYQeCt8j81A'],
 [2,'2024-11-14','OFW Connect · İç mekan gezisi','OFW Connect · Interior tour','https://www.youtube.com/watch?v=sM6C7FEVM48'],
 [2,'2023-04-19','DHA · Halı yenilemesi','DHA · Carpet replacement','https://www.dha.com.tr/foto-galeri/sultanahmet-camiinde-5-yil-suren-restorasyonda-sona-gelindi-2238547'],
 [3,'2025-02-04','MG Production · Ayasofya iç turu','MG Production · Hagia Sophia tour','https://www.youtube.com/watch?v=0xxx6mLMPZM'],
 [3,'2020-07-25','TRT Haber · Halı kaplaması','TRT Haber · Carpet installation','https://www.trthaber.com/foto-galeri/ayasofya-camiinde-imparatorlarin-tac-giyme-alanina-hali-serilmedi/27560.html'],
 [7,'2024-11-10','Places Visit Turkey · Cami turu','Places Visit Turkey · Interior tour','https://www.youtube.com/watch?v=ViNDJo9_jUs'],
 [7,'2013-10-02','Mihrap ve minber','Mihrab and minbar','https://www.flickr.com/photos/one1stanbul/10059587745','2012-12-15'],
 [7,'2011-05-30','AJ Brustein · İç mekan','AJ Brustein · Interior','https://www.flickr.com/photos/ajbrustein/5774528554/','2011-05-14']
];
const catalogueRows=()=>places.flatMap((p,i)=>p.aux?[]:[[i+1,dbKey(p),p.n,p.wiki.en||p.n,p.lat,p.lng,p.foreign?loc5(p):'Istanbul']]);
const via=(url)=>{let h=new URL(url).hostname.replace(/^www\./,'');return ({'youtube.com':'YouTube','instagram.com':'Instagram','x.com':'X','tiktok.com':'TikTok','yelp.com':'Yelp','flickr.com':'Flickr','commons.wikimedia.org':'Commons','trthaber.com':'TRT Haber','dha.com.tr':'DHA'})[h]||h};
const labels4=()=>T('Kaynak bul','Sources');
const discoveryDB=read('discovery4',{});
const statusDB=read('scanStatus4',{});
function scanLinks(p){
 const area=loc5(p),term=p.n+' '+area+' '+T('iç mekan mihrap halı','mihrab prayer carpet'),en=(p.wiki.en||p.n)+' '+area+' interior',u=encodeURIComponent;
 return [
 ['YouTube','https://www.youtube.com/results?search_query='+u(en+' walking tour')],
 ['Instagram','https://www.google.com/search?q='+u('site:instagram.com "'+p.n+'" '+area+' mihrap')],
 ['TikTok','https://www.tiktok.com/search?q='+u(term)],
 ['X','https://x.com/search?q='+u('"'+p.n+'" (halı OR mihrap) filter:media')+'&f=media'],
 ['Yelp','https://www.yelp.com/search?find_desc='+u(p.n)+'&find_loc='+u(area)],
 ['Flickr','https://www.flickr.com/search/?text='+u(en+' carpet')],
 ['Commons','https://commons.wikimedia.org/wiki/Special:MediaSearch?type=image&search='+u(en)],
 ['Google Maps','https://www.google.com/maps/search/?api=1&query='+u(p.n+' '+area)]
 ]
}
function collectSources(p){
 const all=curated.filter(x=>x[0]===selected+1).map(([,published,tr,en,url,captured])=>({published,url,captured,title:T(tr,en),seed:true}));
 for(const [i,o] of work.photos.entries())if(o.url&&!o.hash?.match(/^[\da-f]{64}$/))all.push({url:o.url,title:photoTitle(o),captured:o.date,index:i,auto:o.review==='candidate',floor:o.floor,front:o.front,pixels:o.pixels,by:o.by,license:o.license});
 const seen=new Set();return [...all.filter(x=>x.index!=null),...all.filter(x=>x.index==null),...(discoveryDB[dbKey(p)]||[])].filter(x=>{const norm=canonical(x.url);if(!norm||seen.has(norm))return false;seen.add(norm);return true}).sort((a,b)=>(b.captured||b.published||'').localeCompare(a.captured||a.published||''))
}
function cards4(){
 const list=collectSources(work.p);work.cards=list;
 const m=work.sourceFilter||'all',filtered=list.map((o,i)=>[o,i]).filter(([o])=>m==='all'||via(o.url)===m);
 return `<div class="filter4">${['all',...new Set(list.map(v=>via(v.url)))].map(k=>lb('filter:'+encodeURIComponent(k),esc(k==='all'?T('Tümü','All')+' · '+list.length:k),k===m?'active':'')).join('')}</div>
 ${filtered.length?`<div class="rows4">${filtered.map(([o,i])=>{
 const name=via(o.url);
 return `<section class="item4"><div class="sourceLead"><div class="stamp4 ${name==='YouTube'?'youtube':''}">${o.index!=null?`<img alt="" loading="lazy" src="${esc(work.photos[o.index].img)}">`:name==='YouTube'?'<svg width="22" height="22" fill="currentColor" viewBox="0 0 24 24"><path d="M7 4L21 12 7 20Z"/></svg>':ic('photo',19)}</div><div><small>${esc(name)}${o.published?' · '+T('Yayın','Published')+' '+esc(o.published):''}${o.captured?' · '+T('Çekim','Taken')+' '+esc(o.captured):''}</small><b>${esc(o.title)}</b>${o.auto?`<small class="meta9">${T('Aday','Candidate')} · ${o.pixels!=null?radar12.cue(o.pixels):o.floor?T('Halı / zemin','Carpet / floor'):o.front?T('Mihrap / minber','Mihrab / minbar'):T('İç mekan','Interior')} · ${esc(o.by)} · ${esc(o.license)}</small>`:''}</div></div>
 <div class="src-actions">${link(o.url,T('Aç','Open'),'external4')}${lb('attach:'+i,o.index!=null?T('Analize al','Measure'):T('Kaynağı seç','Select'))}</div></section>`
 }).join('')}</div>`:`<div class="empty4">${ic('photo',34)}<h3>${T('Henüz eşleşme yok','No matches yet')}</h3><p>${T('Commons’ta ara, bir bağlantı ekle veya tarama raporu yükle.','Search Commons, add a link or import scan results.')}</p></div>`}`
}
function status4(h){
 const status=String(h.status);
 const label=status.startsWith('missing ')?T('API anahtarı eksik','Missing key'):({busy:T('Servis yoğun','Service busy'),unavailable:T('Erişilemedi','Unavailable'),empty:T('Eşleşme yok','No matches'),budget:T('İstek sınırı','Request limit'),timeout:T('Zaman aşımı','Timeout'),ok:h.count+T(' aday',' candidates')})[status]||status;
 const provider=({nearby:T('Commons · yakın çevre','Commons · nearby'),commons:T('Commons · ad','Commons · name')})[h.provider]||h.provider;
 return '<div class="reading"><span>'+esc(provider)+'</span><span>'+esc(String(label))+'</span></div>'
}
function sourceView(p){
 const hist=statusDB[dbKey(p)]||[];
 return `<div class="lab-layout research"><div class="lab-left">
 <div class="source-title"><h3>${T('İç mekan adayları','Interior candidates')}</h3>${lb('scan4',ic('search',16)+T('Commons’ta tara','Search Commons'),'black4')}</div>
 <p>${T('Yayın ve çekim tarihlerini ayrı değerlendir. Bir kaydı ölçüme almak için camiyi, mihrabı ve saf çizgilerini kontrol et.','Check the location, mihrab and floor. Publication dates may differ from capture dates.')}</p>
 <div id="feednote9">${feed9.note(p)}</div><label class="auto5"><input type="checkbox" id="auto5" ${read('auto5',!!radar12.eligible(p))?'checked':''}> ${radar12.eligible(p)?T('Saf analizi açıldığında Commons’ı tara','Scan Commons when opening row analysis'):T('Kaynaklar açıldığında Commons’ı otomatik tara','Search Commons when opening sources')}</label>
 <div id="lab-status" role="status"></div><div id="candidates">${cards4()}</div>
 <div class="linkbox"><input id="paste4" type="url" aria-label="${T('Kaynak bağlantısı','Source link')}" placeholder="https://…">${lb('add4',ic('plus',16)+T('Ekle','Add'),'subaction')}</div>
 <div id="media4"><div class="videoActions">${lb('local4',ic('photo',17)+T('Fotoğraf seç','Choose photo'),'subaction')}${lb('video4',ic('scan',17)+T('Videodan kare al','Extract frame'),'subaction')}</div>
 <input type="file" id="videoFile4" hidden accept="video/mp4,video/webm,video/quicktime"><input id="photoFile4" type="file" hidden accept="image/jpeg,image/webp,image/png">
 <div id="player4"></div><div id="videoMsg" class="tip" role="status"></div>
 <p class="tip">${T('Kullanım iznin olan yerel dosyayı seç. Fotoğraf ve video tarayıcında kalır.','Select a local file you may use. Media stays on this device.')}</p></div></div>
 <aside class="lab-aside"><h3>${T('Platformlarda ara','Search by platform')}</h3><p>${T('Seçili caminin adıyla arama sayfası açılır.','Open a search page with this mosque’s name.')}</p>
 <div class="networks4">${scanLinks(p).map(([name,url])=>link(url,ic('search',15)+name,'ext4')).join('')}</div>
 <div class="script4"><h3>${T('Otomatik tarama','Automated scans')}</h3><p>${T('Sekiz caminin Commons adayları otomatik yüklenir. Başka camiler ve ek platformlar için tarama dosyası ekleyebilirsin.','Commons candidates for eight sites load automatically. Import a report for other sites or networks.')}</p>
 ${lb('import4',ic('plus',17)+T('JSON raporu yükle','Import JSON report'),'subaction')}
 <input hidden id="scanFile" type="file" accept=".json,application/json"><div id="importMsg" role="status" class="tip"></div>
 <details class="explain"><summary>${T('Betik ve kurulum','Script and setup')}</summary>
 <p>${T('Node.js 22 veya üzeri. Betiği ve kataloğu aynı klasöre indir. Aşağıdaki komut seçili yapıyı bir kez tarar.','Use Node.js 22+. Download both files into one folder. This command runs a single scan for the selected site.')}</p>
 <a class="subaction" download="scan.cjs" href="scan.cjs">scan.cjs</a>${lb('catalog','atlas.json','subaction')}
 <code>node scan.cjs --catalog atlas.json --ids ${selected+1} --providers commons,nearby,web,youtube,x,yelp --max-requests 12 --out adaylar.json</code>
 <p>${T('Commons’ta ada ve konuma göre arama anahtarsız çalışır. Diğerleri için ortam değişkenlerini yalnız yerel terminalde tanımla. YouTube, X ve Yelp kendi API’lerini kullanır. Brave, Instagram ve TikTok dahil herkese açık dizinleri arar. Kota ve ücretler sağlayıcıya bağlıdır.','Commons needs no key. Use environment variables in your terminal only. YouTube, X and Yelp use native APIs. Brave searches indexed public pages including Instagram and TikTok. Provider fees and quotas may apply.')}</p>
 <code>YOUTUBE_API_KEY<br>X_BEARER_TOKEN<br>YELP_API_KEY<br>BRAVE_SEARCH_API_KEY</code>
 <p>${T('Her çalıştırmada önceki dosyayla birleştirir. Planlı çalıştırma için aynı komut zamanlayıcıda kullanılabilir.','Each run merges the previous file. Use the same command in a scheduler.')}</p></details>
 ${hist.length?`<details class="explain"><summary>${T('Son tarama','Last scan')}</summary>${hist.map(status4).join('')}</details>`:''}</div></aside></div>`
}
function storeCandidates(items,status=[]){
 let n=0,miss=0;const allowed=new Map(catalogueRows().map(m=>[m[1],m])),copy={...discoveryDB};
 const validDate=d=>typeof d==='string'&&/^\d{4}-\d{2}-\d{2}$/.test(d||'')?d:'';
 for(const a of items){
  const m=allowed.get(a?.key),url=canonical(a?.url);if(!m||!url||url.length>1900||!a.title||typeof a.title!=='string'||!keep(m,a)){miss++;continue}
  const rows=copy[a.key]||[];
  if(rows.some(row=>row.url===url)||curated.some(o=>o[0]===m[0]&&canonical(o[4])===url)||rows.length>=80){miss++;continue}
  copy[a.key]=[{url,title:a.title.slice(0,170),published:validDate(a.published),captured:dateOf(a.dateHint)},...rows];n++
 }
 const hist={...statusDB};
 for(const k of new Set(status.filter(x=>allowed.has(x?.key)).map(x=>x.key)))hist[k]=status.filter(x=>x?.key===k).slice(0,20).map(x=>({provider:String(x.provider).slice(0,35),status:String(x.status).slice(0,42),count:Number(x.count)||0}));
 localStorage.setItem('qible-discovery4',JSON.stringify(copy));localStorage.setItem('qible-scanStatus4',JSON.stringify(hist));
 Object.assign(discoveryDB,copy);Object.assign(statusDB,hist);
 return {n,miss}
}
function bindSources(){
 const w=work;
 const scan=async()=>{
  if(w!==work||w.mode!==3||!$('#auto5')?.checked)return;
  if(radar12.eligible(w.p))return radar12.attach(w);
  const prior=read('commons5',{})[dbKey(w.p)];
  if(prior&&Date.now()-prior.at<(prior.failed?900000:86400000)){$('#lab-status').textContent=prior.failed?T('Önceki tarama kısmi. Elle tekrar deneyebilirsin.','Last scan partial. You can retry manually.'):T('Son 24 saatin sonuçları kullanılıyor.','Using results from the past day.');return}
  if(w.scanned)return;
  w.scanned=true;
  await discover($('[data-a="lab-scan4"]'));
  if(work===w&&w.mode===3)$('#candidates').innerHTML=cards4()
 };
 $('#auto5').onchange=e=>{write('auto5',e.target.checked);if(!e.target.checked)radar12.stop();scan()};
 queueMicrotask(scan);
 if(w.pending){$('#paste4').value=w.pending.url;$('#videoMsg').textContent=via(w.pending.url)+' · '+T('Kaynak seçildi.','Selected.')}
 $('#paste4').oninput=()=>{w.pending=null;$('#videoMsg').textContent=T('Bağlantıyı kullanmak için Ekle’ye bas.','Press Add to use this link.')};
 $('#scanFile').onchange=async e=>{
  const file=e.target.files[0];if(!file)return;
  try{if(file.size>4e6)throw Error();const o=JSON.parse(await file.text());if(o.schema!=='qible-candidates/1'||!Array.isArray(o.items)||o.items.length>4800)throw Error();
   if(o.status&&(!Array.isArray(o.status)||o.status.length>6500))throw Error();const {n,miss}=storeCandidates(o.items,o.status);if(w!==work||w.mode!==3)return;w.sourceFilter='all';renderLab();
   $('#importMsg').textContent=T(`${n} yeni aday eklendi. ${miss} kayıt atlandı.`,`${n} new candidates. ${miss} skipped.`)
  }catch{if($('#importMsg'))$('#importMsg').textContent=T('Rapor okunamadı veya depolama yetersiz.','Invalid report or storage full.')}
 };
 $('#photoFile4').onchange=e=>loadLocal(e.target.files[0],w.pending||{});
 $('#videoFile4').onchange=e=>{
  const file=e.target.files[0];if(!file)return;
  const url=URL.createObjectURL(file);w.local.push(url);
  const videoKey=Promise.all([file.slice(0,65536).arrayBuffer(),file.slice(-65536).arrayBuffer()]).then(([first,last])=>new Blob([first,last,String(file.size)]).arrayBuffer()).then(bytes=>crypto.subtle.digest('SHA-256',bytes)).then(d=>Array.from(new Uint8Array(d)).join('-'));w.videoKey=videoKey;
  $('#player4').innerHTML=`<video playsinline muted preload="metadata" src="${esc(url)}"></video><div class="videoActions">${lb('seekBack','− 0,1 s','subaction')}${lb('capture',ic('scan',16)+T('Kareyi al','Use frame'),'subaction')}${lb('seekNext','+ 0,1 s','subaction')}</div><input type="range" id="clipSlider" aria-label="${T('Video zamanı','Video time')}" min="0" step="0.01" value="0" disabled><div class="tip" id="clipTime"></div>`;
  const v=$('#player4 video'),slider=$('#clipSlider'),time=$('#clipTime');
  v.onloadedmetadata=()=>{slider.max=v.duration;slider.disabled=!Number.isFinite(v.duration);v.currentTime=Math.min(.02,v.duration/2)};
  v.onseeked=()=>{slider.value=v.currentTime;time.textContent=v.currentTime.toFixed(2)+' s / '+v.duration.toFixed(2)+' s'};
  slider.oninput=()=>{v.currentTime=+slider.value};v.onerror=()=>{time.textContent=T('Bu video biçimi desteklenmiyor.','Video format unsupported.')};
  v.scrollIntoView({block:'nearest'})
 }
}
document.addEventListener('click',async e=>{
 const a=e.target.closest('[data-a]')?.dataset.a||'',w=work;if(!w||w.mode!==3)return;
 const [cmd,id]=a.split(':'),refresh=()=>{$('#candidates').innerHTML=cards4()};
 if(cmd==='lab-filter'){w.sourceFilter=decodeURIComponent(id);refresh()}
 if(cmd==='lab-scan4'){w.sourceFilter='all';await discover(e.target.closest('button'));if(work===w&&w.mode===3)refresh()}
 if(cmd==='lab-catalog'){
  const tag=document.createElement('a');tag.href=URL.createObjectURL(new Blob([JSON.stringify(catalogueRows())],{type:'application/json'}));tag.download='atlas.json';tag.click();setTimeout(()=>URL.revokeObjectURL(tag.href),2000)
 }
 if(cmd==='lab-import4')$('#scanFile').click();
 if(cmd==='lab-video4')$('#videoFile4').click();
 if(cmd==='lab-local4')$('#photoFile4').click();
 if(cmd==='lab-add4'){
  const i=$('#paste4'),url=canonical(i.value.trim());
  if(!url||url.length>1900){$('#videoMsg').textContent=T('Geçerli bir HTTPS içerik bağlantısı gir.','Use an HTTPS content URL.');return}
  try{storeCandidates([{key:dbKey(w.p),url,title:w.p.n+' · '+via(url),provider:'manual'}]);w.sourceFilter='all';refresh();w.pending={url};i.value=url;$('#videoMsg').textContent=T('Kaynak seçildi. Yerel görsel veya video ekle.','Source selected. Add a local image or video.')}catch{$('#videoMsg').textContent=T('Bağlantı kaydedilemedi.','Could not save link.')}
 }
 if(cmd==='lab-attach'){
  const o=w.cards[+id];if(!o)return;if(o.index!=null){pickPhoto(o.index);return}
  w.pending={url:o.url,date:o.captured||'',title:o.title};$('#paste4').value=o.url;
  $('#videoMsg').textContent=via(o.url)+' · '+T('Kaynak seçildi. Cihazından fotoğraf veya video ekle.','Source selected. Choose a local photo or video.');
  $('#media4').scrollIntoView({block:'nearest',behavior:matchMedia('(prefers-reduced-motion: reduce)').matches?'auto':'smooth'})
 }
 if(cmd==='lab-seekBack'||cmd==='lab-seekNext'){
  const v=$('#player4 video');v.currentTime=Math.max(0,Math.min(v.duration,v.currentTime+(cmd.endsWith('Next')?.1:-.1)))
 }
 if(cmd==='lab-capture'){
  const v=$('#player4 video');if(v.seeking||v.readyState<2){$('#videoMsg').textContent=T('Kare yükleniyor. Tekrar dene.','Frame loading. Try again.');return}
  const c=document.createElement('canvas'),k=Math.min(1,2048/Math.max(v.videoWidth,v.videoHeight));c.width=Math.round(v.videoWidth*k);c.height=Math.round(v.videoHeight*k);c.getContext('2d').drawImage(v,0,0,c.width,c.height);
  const meta={...w.pending,frame:v.currentTime,title:(w.pending?.title||T('Yerel video','Local video'))+' · '+v.currentTime.toFixed(2)+' s'};
  const key=w.videoKey;c.toBlob(async blob=>{meta.video=await key;if(blob&&w===work&&w.mode===3)loadLocal(blob,meta)},'image/jpeg',.97)
 }
});
function applyDeep(target){
 if(target!=='3d'&&orbitUI.active)orbitUI.flip(false);
 if(target==='merkez')return Center33.scans();
 if(target==='guven')return Center33.trust();
 if(target==='oneriler')return Center33.reports();
 if(target==='ekle')return Center33.form('new');
 if(target==='avm')return Malls30.show();
 if(target==='turkiye')return Turkey20.open();
 if(target==='foto28')return gallery28();
 if(target==='tarama')return radar12.show();
 if(target==='test27'||target==='incele27')return inspection10.show(target==='test27'?'v27':'miss27');
 if(target==='yeni')return inspection10.show('new');
 if(target==='deney')return inspection10.show('tr');
 if(target==='goruntu'||target==='paris')return inspection10.show(target==='paris'?'par':'ist');
 if(target==='siralama')return showBoard8();
 if(target==='rapor')return showReport8();
 if(target==='pusula')return compass7();
 if(['analiz','tarih','kanit'].includes(target))return openInfo7(({analiz:'lab',tarih:'history',kanit:'proof'})[target]);
 if(target==='kiyas'){hideMenus();modal='compare';dlg.classList.remove('review');return compare6(false)}
 if(target==='sayilar')return openModal('compare');
 if(target==='sehir'){hideMenus();modal='compare';dlg.classList.remove('review');return compare6()}
 if(['ic','3d'].includes(target)){
  if(orbitUI.supported(selected))orbitUI.flip(true,target==='ic');
  else if(selectedPlace().foreign||!selectedPlace().poly)history.replaceState({},'',location.pathname+location.search+hash5(selectedPlace())+'-'+target)
 }
 else if(target==='saf'||target==='kaynak')startLab(selectedPlace(),target==='kaynak'?3:0)
}
init();applyDeep(location.hash.split('-').at(-1))
if(['?mobil=39','?mobil=41','?mobil=42','?mobil=45','?mobil=47','?mobil=48','?mobil=49','?mobil=61','?mobil=62','?mobil=63','?mobil=64','?mobil=65'].includes(location.search)){
 const diagnostic=document.createElement('script');diagnostic.src='mobile39.js?v=65';document.head.append(diagnostic)
}

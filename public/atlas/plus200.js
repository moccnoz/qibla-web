// Session-only map anchors. Only explicit visits are persisted.
const Plus200=(()=>{
 const btn=(id,name,cls='')=>'<button type="button" class="'+cls+'" data-plus="'+id+'">'+name+'</button>';
 const wrap=s=>'<section class="plus200">'+s+'</section>';
 const panel=(name,s)=>Center33.panel(name,wrap(s)).querySelector('.plus200');
 const names=()=>[T('Kamera ile kıble','Camera qibla'),T('Yol üzerindeki camiler','Mosques along a route'),T('Ziyaret haritam','Visit map')];
 const title=()=>T('Günlük araçlar','Daily tools');
 const control=()=>'<button class="line87" data-plus="home">'+ic('compass',21)+'<span>'+title()+'<small>'+T('Kamera, rota ve ziyaretler','Camera, route and visits')+'</small></span></button>';
 const center=()=>({lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180});
 const source=()=>Location76.get()||center();
 const sourceName=()=>{const p=Location76.get();return p?.manual?Location76.manualName():p?Location76.here()+(p.accuracy?' · ±'+Math.round(p.accuracy)+' m':''):T('Harita merkezi','Map center')};
 const back=()=>btn('home','← '+title());
 const identify=p=>p.type+':'+p.id;
 const visits=()=>{try{const v=JSON.parse(localStorage.getItem('visits200'));return Array.isArray(v)?v.filter(p=>p&&Number.isFinite(p.lat)&&Number.isFinite(p.lng)&&typeof p.name==='string'):[]}catch{return []}};
 const currentVisit=p=>visits().some(x=>identify(x)===identify(p));
 function home(){
  Tools87.leave();
  panel(title(),'<p>'+T('Başlangıç','Starting point')+' · '+sourceName()+'</p><div class="tiles200">'+names().map((n,i)=>btn(['camera','route','visits'][i],ic(['compass','route67','bookmark'][i],18)+n)).join('')+'</div>'+
   '<details><summary>'+T('Başlangıç noktasını nasıl seçerim?','How do I choose the start?')+'</summary><p>'+T('Konumum ile bulunduğun noktayı kullan veya haritadan bir yer seç. Konum yoksa harita merkezi kullanılır. Kamera için yön sensörü gerekir.','Use My location or pick a point. Without a fix the map center is used. Camera mode needs a heading sensor.')+'</p><button data-a="theme">'+T('Temayı değiştir','Switch theme')+'</button></details>'+
   '<a href="/yon/?lang='+(english?'en':'tr')+'">'+T('Evde kıble · Gölge ve çevrimdışı hesap','Home qibla · Shadow and offline calculation')+' ↗</a>'+
   '<a href="/tr/camiler/" lang="tr">Cami rehberi ↗</a>'+btn('pick',T('Haritadan başlangıç seç','Pick a starting point'))+btn('gps',T('Konumumu kullan','Use my location'),'blue200'))
 }
 let shutdown=()=>{};
 async function camera(){
  const p={...source()};calc(p);
  const host=panel(names()[0],'<p>'+sourceName()+' · '+format(p.q)+'</p><div class="lens200"><video playsinline muted autoplay></video><b>↑</b></div><p role="status">'+T('Kamera ve yön sensörü bekleniyor…','Waiting for camera and heading…')+'</p><small>'+T('Telefonu dikey ve dik tut. Manyetik parazit yönü etkileyebilir. Görüntü kaydedilmez.','Hold upright in portrait. Magnetic interference can affect heading. Video is not recorded.')+'</small>'+btn('home',T('Kapat','Close')));
  const video=host.querySelector('video'),arrow=host.querySelector('b'),status=host.querySelector('[role=status]');
  let stream,ended=false,timeout,absolute=false;
  arrow.hidden=true;
  function sample(e){
   if(ended||!host.isConnected)return;
   if(e.type==='deviceorientationabsolute')absolute=true;
   const apple=Number.isFinite(e.webkitCompassHeading)&&e.webkitCompassHeading>=0;
   if(!apple&&(!e.absolute||absolute&&e.type!=='deviceorientationabsolute'||!Number.isFinite(e.alpha)))return;
   clearTimeout(timeout);
   timeout=setTimeout(()=>{arrow.hidden=true;status.textContent=T('Yön verisi kesildi. Telefonu hafifçe hareket ettir.','Heading paused. Move the phone slightly.')},4500);
   if(!Number.isFinite(e.beta)||!Number.isFinite(e.gamma)||(screen.orientation?.angle??window.orientation??0)!==0||Math.abs(e.gamma)>25||e.beta<50||e.beta>125||e.webkitCompassAccuracy<0||e.webkitCompassAccuracy>25){
    arrow.hidden=true;status.textContent=T('Telefonu dik tut ve pusulayı kalibre et.','Hold upright and calibrate your compass.');return
   }
   const delta=Optics.diff(p.q,apple?e.webkitCompassHeading:-e.alpha);
   arrow.hidden=false;arrow.style.transform='translate(-50%,-50%) rotate('+delta+'deg)';
   status.textContent=Math.abs(delta)<4?T('Kıble yönündesin','Aligned'):format(Math.abs(delta))+' '+(delta>0?T('sağa dön','turn right'):T('sola dön','turn left'))
  }
  const observer=new MutationObserver(()=>{if(!host.isConnected)stop()});
  observer.observe(dlg,{childList:true});
  const stop=shutdown=()=>{
   observer.disconnect();
   ended=true;clearTimeout(timeout);stream?.getTracks().forEach(t=>t.stop());video.srcObject=null;arrow.hidden=true;
   for(const k of ['deviceorientation','deviceorientationabsolute'])window.removeEventListener(k,sample);
   shutdown=()=>{}
  };
  try{
   const sensor=window.DeviceOrientationEvent;
   if(!sensor||!navigator.mediaDevices?.getUserMedia)throw Error();
   if(sensor.requestPermission&&await sensor.requestPermission()!=='granted')throw Error();
   if(ended)return;
   stream=await navigator.mediaDevices.getUserMedia({video:{facingMode:{ideal:'environment'}},audio:false});
   if(ended||!host.isConnected||document.hidden){stop();return}
   video.srcObject=stream;await video.play();if(ended)return;
   for(const k of ['deviceorientation','deviceorientationabsolute'])window.addEventListener(k,sample);
   timeout=setTimeout(()=>{stop();status.textContent=T('Mutlak yön alınamadı. Haritayı kullan.','No absolute heading. Use the map.')},9000)
  }catch{stop();status.textContent=T('Kamera veya pusula kullanılamıyor. Haritayı kullan.','Camera or compass unavailable. Use the map.')}
 }
 const cleanup=()=>shutdown();
 document.addEventListener('visibilitychange',()=>{if(document.hidden&&document.querySelector('.lens200 video')){
 cleanup();document.querySelector('.lens200').nextElementSibling.textContent=T('Kamera durdu. Geri dönüp yeniden aç.','Camera stopped. Go back and reopen.')
 }});
 window.addEventListener('pagehide',cleanup);
 function visit(p){
  const list=visits(),exists=currentVisit(p);
  const row={type:p.type,id:p.id,lat:p.lat,lng:p.lng,name:Locale52.label(p),date:new Date().toISOString()};
  try{localStorage.setItem('visits200',JSON.stringify(exists?list.filter(o=>identify(o)!==identify(p)):[row,...list]))}
  catch{toast(T('Kayıt yapılamadı','Storage unavailable'));return}
  showDetail(section)
 }
 function go(p){
  dlg.close();
  if(p.j!=null)return Turkey20.pick(p.j);
  const i=add5({...p,n:p.name||p.n});if(i>=0)moveTo(i)
 }
 function journal(){
  const list=visits();
  const host=panel(names()[2],'<p>'+list.length+' · '+T('Liste bu tarayıcıda saklanır. Harita altlığı OpenStreetMap üzerinden yüklenir. Cami detayından ekle veya kaldır.','Visits are stored in this browser. Tiles load from OpenStreetMap. Add or remove in mosque details.')+'</p>'+(list.length?'<div id="journal200"></div>':'')+'<div class="list200">'+list.map((p,i)=>btn('item',esc(p.name)+'<small>'+new Date(p.date).toLocaleDateString()+'</small>')).join('')+'</div>'+back());
  if(!list.length)return;
  host.querySelectorAll('[data-plus=item]').forEach((b,i)=>b.onclick=()=>go(list[i]));
  const box=host.querySelector('#journal200');
  const plot=()=>{
   if(!box.isConnected||!window.L)return;
   const view=L.map(box,{attributionControl:false}).fitBounds(list.map(p=>[p.lat,p.lng]),{maxZoom:14,padding:[20,20]});
   L.control.attribution({prefix:false}).addTo(view);
   L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'© <a href="https://openstreetmap.org/copyright">OpenStreetMap</a>'}).addTo(view);
   for(const p of list)L.circleMarker([p.lat,p.lng],{radius:8,color:'#fff',fillColor:'#284acb',fillOpacity:1,weight:2}).addTo(view).on('click',()=>go(p));
   shutdown=()=>{view.remove();shutdown=()=>{}}
  };
  if(window.L)plot();else{
   const style=document.createElement('link');style.rel='stylesheet';style.href='/atlas/vendor/leaflet/leaflet.css';document.head.append(style);
   const js=document.createElement('script');js.src='/atlas/vendor/leaflet/leaflet.js';js.onload=plot;document.head.append(js)
  }
 }
 function parseTrack(xml){
  if(xml.length>4000000||/<!DOCTYPE|<!ENTITY/i.test(xml))throw Error();
  const doc=new DOMParser().parseFromString(xml,'application/xml');
  const nodes=(d,name)=>Array.from(d.getElementsByTagNameNS('*',name));
  if(doc.documentElement.localName!=='gpx'||nodes(doc,'parsererror').length)throw Error();
  const segments=nodes(doc,'trkseg');
  if(segments.length!==1)throw Error();
  const path=[];
  let length=0;
  for(const n of nodes(segments[0],'trkpt')){
   if(!n.getAttribute('lat')?.trim()||!n.getAttribute('lon')?.trim())throw Error();
   const p={lat:Number(n.getAttribute('lat')),lng:Number(n.getAttribute('lon'))};
   if(!Number.isFinite(p.lat+p.lng)||Math.abs(p.lat)>80||Math.abs(p.lng)>180)throw Error();
   if(path.length){
    const d=metric6(path.at(-1),p).m;
    if(d<5)continue;
    if(d>5000||Math.abs(path.at(-1).lng-p.lng)>180)throw Error();
    length+=d
   }
   path.push(p);if(path.length>5000||length>2000000)throw Error()
  }
  if(path.length<2)throw Error();
  return path
 }
 let line=[];
 function route(){
  if(!line.length)line=[{...source(),label:sourceName()}];
  const host=panel(names()[1],'<p>'+T('Haritayı bir sonraki durağa kaydırıp ekle. Her iki nokta arasındaki düz hattın çevresi taranır. Yol veya sürüş süresi hesaplanmaz.','Pan to each stop and add it. Searches straight segments, without road or driving-time estimates.')+'</p><div class="list200">'+line.map((o,i)=>btn('remove',esc((i+1)+'. '+o.label)+'<small>'+T('Kaldır','Remove')+'</small>')).join('')+'</div><div class="tiles200">'+btn('pan',T('Haritaya dön','Pan map'))+btn('add',T('Merkezi ekle','Add center'))+(cardOpen?btn('target',T('Seçili camiyi ekle','Add mosque')):'')+btn('reset',T('Sıfırla','Reset'))+'</div><label>'+T('Hatta uzaklık','Distance to line')+'<select><option value="500">500 m</option><option value="1500" selected>1,5 km</option><option value="3000">3 km</option></select></label>'+btn('run',T('Hat boyunca ara','Find along route'),'blue200')+'<div role="status"></div><div class="list200" id="along200"></div>'+back());
  const report=host.querySelector('[role=status]'),out=host.querySelector('#along200');
  host.querySelectorAll('[data-plus=remove]').forEach((b,i)=>b.onclick=()=>{line.splice(i,1);line=line.filter((p,j,a)=>!j||metric6(a[j-1],p).m>=20);route()});
  host.querySelector('[data-plus=pan]').onclick=()=>dlg.close();
  host.querySelector('[data-plus=reset]').onclick=()=>{line=[];route()};
  for(const k of ['add','target']){
   const b=host.querySelector('[data-plus='+k+']');if(!b)continue;
   b.onclick=()=>{
    const p=k==='target'?selectedPlace():center();
    if(metric6(line.at(-1),p).m<20||line.length>=12){report.textContent=T('Farklı bir nokta seç. En fazla 12 durak.','Choose a different point. Maximum 12 stops.');return}
    line.push({lat:p.lat,lng:p.lng,label:k==='target'?Locale52.label(p):T('Harita noktası','Map point')+' · '+p.lat.toFixed(3)+', '+p.lng.toFixed(3)});route()
   }
  }
  const run=host.querySelector('[data-plus=run]');
  const importBox=document.createElement('details');
  importBox.className='track217';
  importBox.innerHTML='<summary>'+T('GPX rotası kullan','Use a GPX track')+'</summary><label>'+T('Tek iz bölümü · En fazla 4 MB ve 5.000 nokta. Dosya cihazda kalır.','One track segment · Up to 4 MB and 5,000 points. File stays on device.')+'<input type="file" accept=".gpx,application/gpx+xml"></label><button type="button">'+T('Manuel duraklara dön','Use manual stops')+'</button>';
  run.before(importBox);
  let track=null;
  const input=importBox.querySelector('input');
  const clearTrack=()=>{track=null;input.value='';report.textContent='';out.replaceChildren();run.disabled=line.length<2};
  importBox.querySelector('button').onclick=clearTrack;
  input.onchange=async()=>{
   const file=input.files[0];if(!file)return;
   track=null;out.replaceChildren();run.disabled=input.disabled=true;
   try{
    if(file.size>4000000)throw Error();
    const xml=await file.text();if(input.files[0]!==file||!host.isConnected)return;
    track=parseTrack(xml);report.textContent='GPX · '+track.length+T(' nokta. Manuel duraklar bu aramada kullanılmaz.',' points. Manual stops are ignored for this search.');run.disabled=false
   }catch{report.textContent=T('GPX okunamadı. Tek parça ve kesintisiz bir iz seç.','Invalid GPX. Select a continuous, single-segment track.')}
   finally{input.disabled=false}
  };
  run.disabled=line.length<2;
  run.onclick=async()=>{
   run.disabled=input.disabled=importBox.querySelector('button').disabled=true;out.replaceChildren();report.textContent=T('Taranıyor…','Scanning…');
   try{
    const radius=+host.querySelector('select').value,all=new Map();
    const tr=await Turkey20.start();if(!host.isConnected)return;
    const pts=track||line.slice();let total=0;
    for(let i=1;i<pts.length;i++){
     if(i%15===0){await new Promise(resolve=>setTimeout(resolve,0));if(!host.isConnected)return}
     const a=pts[i-1],b=pts[i],len=metric6(a,b).m;
     if(total+len>2000000||Math.abs(a.lng-b.lng)>180||Math.max(Math.abs(a.lat),Math.abs(b.lat))>80)throw Error('range');
     if(!Number.isFinite(len)||len<1)continue;
     const count=Math.ceil(len/3000),pool=[];
     for(let j=0;j<=count;j++){
      const p={lat:a.lat+(b.lat-a.lat)*j/count,lng:a.lng+(b.lng-a.lng)*j/count};
      Turkey20.near(p,radius+1800,pool);
      if(j%40===39)await new Promise(resolve=>setTimeout(resolve,0));
      if(!host.isConnected)return
     }
     const scale=111195*Math.cos((a.lat+b.lat)*rad/2),dx=(b.lng-a.lng)*scale,dy=(b.lat-a.lat)*111195;
     function consider(p){
      if(!Routes67.available(p)||!Locale52.name102(p))return;
      const x=(p.lng-a.lng)*scale,y=(p.lat-a.lat)*111195,t=Math.max(0,Math.min(1,(dx*x+dy*y)/(dx*dx+dy*dy)));
      const m=Math.hypot(x-dx*t,y-dy*t),k=identify(p);
      if(m<=radius&&(!all.has(k)||all.get(k).m>m))all.set(k,{p,m,along:total+t*len})
     }
     pool.forEach(o=>consider(o.p));
     for(const p of places){
      if(Math.abs(p.lat-a.lat)*111195<=len+radius&&Math.abs(p.lng-a.lng)*scale<=len+radius)consider(p)
     }
     total+=len
    }
    const found=[];
    for(const row of [...all.values()].sort((a,b)=>a.m-b.m)){
     if(!found.some(v=>Routes67.same97(v.p,row.p,metric6(v.p,row.p).m)))found.push(row);
     if(found.length===60)break
    }
    found.sort((a,b)=>a.along-b.along);
    report.textContent=found.length+T(' sonuç · Hatta en yakın 60 kayıt. Türkiye envanteri ve yüklenmiş dünya kayıtları.',' results · Up to 60 closest. Turkish inventory and loaded world records.')+(tr?'':T(' Türkiye kısmen yüklendi.',' Partial Turkish data.'));
    if(track){
     report.textContent='GPX · '+range6(total)+' · '+report.textContent;
     const time=document.createElement('p'),duration=kmh=>Math.ceil(total*.06/kmh);
     time.textContent=T('Tüm iz için tahmin · Yaya (4,5 km/sa) ','Whole track estimate · Walk (4.5 km/h) ')+duration(4.5)+T(' dk · Araç (50 km/sa) ',' min · Drive (50 km/h) ')+duration(50)+T(' dk. Trafik ve camiye sapma dahil değil.',' min. Excludes traffic and detours.');
     out.append(time)
    }
    for(const {p,m,along} of found){
     const b=document.createElement('button');b.innerHTML='<span>'+esc(Locale52.label(p))+'</span><small>'+range6(along)+' · '+T('hatta ','offset ')+range6(m)+'</small>';
     b.onclick=()=>go({...p,j:Turkey20.number(p)});out.append(b)
    }
   }catch(e){report.textContent=e?.message!=='range'?T('Tarama tamamlanamadı. Yeniden dene.','Scan failed. Please retry.'):T('Daha kısa bir rota seç. En fazla 2.000 km.','Choose a shorter route, up to 2,000 km.')}
   finally{run.disabled=input.disabled=importBox.querySelector('button').disabled=false}
  }
 }
 const plates={"w255550130": {"title": "Yavaşça Şahin Mescidi (93792).jpg", "url": "https://commons.wikimedia.org/wiki/File:Yava%C5%9F%C3%A7a_%C5%9Eahin_Mescidi_(93792).jpg", "link": "https://creativecommons.org/licenses/by-sa/4.0", "license": "CC BY-SA 4.0", "by": "Özgür Arda BAYRAM", "hash": "8fe0443067003eb1dcc72be9b8173a10b12664df", "y": 41.015865, "x": 28.967719, "tr": "Fatih Belediyesi levhasına göre Yavaşçı Şahin Mehmet Ali Paşa Camii, II. Mehmed dönemine tarihlenir. Bugünkü yapı 1950’de yeniden inşa edildi.", "en": "The Fatih Municipality sign dates the original mosque to the reign of Mehmed II. It was rebuilt in 1950."}, "w523266742": {"title": "Hoca Üvey complex Text in 2015 9193.jpg", "url": "https://commons.wikimedia.org/wiki/File:Hoca_%C3%9Cvey_complex_Text_in_2015_9193.jpg", "link": "https://creativecommons.org/licenses/by-sa/4.0", "license": "CC BY-SA 4.0", "by": "Dosseman", "hash": "d0f51e051472d426be13df831d75c96d91e5a920", "y": 41.020274, "x": 28.944493, "tr": "Fatih Belediyesi levhasına göre Hoca Üveys bin Kayser camiyi 15. yüzyılın sonlarına doğru yaptırdı. Cami ve türbe 1992’de yeniden inşa edildi.", "en": "The Fatih Municipality sign identifies Hoca Üveys bin Kayser as the patron in the late 15th century. The mosque and tomb were rebuilt in 1992."}, "w235332175": {"title": "Niğde Alaadin mosque 1232.jpg", "url": "https://commons.wikimedia.org/wiki/File:Ni%C4%9Fde_Alaadin_mosque_1232.jpg", "link": "https://creativecommons.org/licenses/by-sa/4.0", "license": "CC BY-SA 4.0", "by": "Dosseman", "hash": "9d8adabaca50346ef0f69c44cb6905f3c4f9a3a3", "y": 37.966382, "x": 34.678762, "tr": "Niğde Alâeddin Camii levhasında yapım tarihi 1223 (Hicri 620), yaptıran kişi Zeyneddin Beşare olarak belirtiliyor.", "en": "The sign at Niğde Alâeddin Mosque lists 1223 (AH 620) as the construction year and Zeyneddin Beşare as the patron."}};
 function inscription(p){
  const plate=plates[p.type[0]+p.id];
  if(!plate||Math.hypot((p.lat-plate.y)*111200,(p.lng-plate.x)*84000)>35)return '';
  const title=T('Bilgi levhası','Information board');
  return '<section class="plus200"><strong>'+title+'</strong><p>'+esc(T(plate.tr,plate.en))+'</p><details><summary>'+T('Levha fotoğrafını göster','Show the information board')+'</summary><figure style="margin:8px 0;min-width:0">'+
   link(plate.url,'<img loading="lazy" alt="'+title+'" style="display:block;width:100%;height:auto;max-height:none;object-fit:contain" src="/atlas/facades102/'+plate.hash+'.webp">')+
   '<figcaption>'+link(plate.url,esc(plate.by)+' ↗')+' · '+link(plate.link,esc(plate.license))+' · WebP</figcaption></figure></details></section>'
 }
 function detail(p){
  const r=resultFor(p),key=p.type[0]+p.id,extra=Turkey20.update142?.(key);
  const a=baseBearing(p),usable=Number.isFinite(r.axis)&&!['unknown','conflict','empty'].includes(r.kind);
  const cell=(name,val)=>'<div>'+name+'<strong>'+val+'</strong></div>';
  return wrap('<div class="angles200">'+cell(qLabel(),format(p.q))+cell(bLabel(),a==null?'—':format(a))+cell(T('Saf yönü','Prayer rows'),usable?format(r.axis):'—')+'</div>'+
    '<small>'+ (usable?T('Saf kanıt puanı','Row evidence score')+' · '+r.score+'/100 · '+T('Kıble farkı','Qibla gap')+' '+format(r.gap):T('Saf yönü için yeterli bağımsız ölçüm yok. Bina farkı tek başına saf yönünü göstermez.','Insufficient independent row readings. A building axis alone does not establish prayer direction.'))+'</small>'+
    (extra?.estimated201?'<small>'+T('Cami noktası bu binanın içinde. OSM’de bina türü doğrulanmadığı için eksen yaklaşık.','The mosque point is inside this footprint. The building type is unconfirmed, so the axis is approximate.')+'</small>':'')+
    (extra?.way?'<a href="https://www.openstreetmap.org/way/'+extra.way.slice(1)+'" target="_blank" rel="noopener">'+T('Eksen tahmini · OSM bina izi','Axis estimate · OSM footprint')+' ↗</a>':'')+
    (extra?.q259&&Turkey20.suggestion103(p)?'<small>'+T('Olası ad','Suggested name')+' · '+esc(extra.hint)+' · '+(extra.direct259?T('Bina kimliği eşleşti','Building ID match'):T('Bina içinde kayıtlı nokta','Point within footprint'))+' · <a href="https://www.wikidata.org/wiki/'+extra.q259+'" rel="noopener" target="_blank">Wikidata ↗</a></small>':'')+
    (extra?.municipal271&&Turkey20.suggestion103(p)?'<small>'+T('Olası ad','Suggested name')+' · '+esc(extra.municipal271)+' · '+extra.distance271+' m · <a href="https://acikveri.konya.bel.tr/dataset/camiler">Konya BŞB</a> · <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a> · <a href="https://www.openstreetmap.org/way/'+extra.peer.slice(1)+'">OSM</a></small>':'')+
    (extra?.office284&&Turkey20.suggestion103(p)?'<small>'+T('Olası ad','Suggested name')+' · '+esc(extra.hint)+' · '+T('Adres ve ilçe listesi eşleşti. Bina doğrulanmadı.','Address and district directory match. Building unconfirmed.')+' <a href="'+esc(extra.office284)+'">'+T('İlçe müftülüğü','District mufti office')+'</a> · <a href="https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k">'+T('Adres kaydı','Address record')+' #'+p.id+'</a></small>':'')+
    ((extra?.office278||extra?.office283)&&Turkey20.suggestion103(p)?'<small>'+T('Olası ad','Suggested name')+' · '+esc(extra.hint)+' · '+T('Yerleşim merkezine uzaklık','Distance to locality center')+' '+extra.d+' m · <a href="'+esc(extra.office278||extra.office283)+'">'+T('İlçe müftülüğü','District mufti office')+'</a> · GeoNames CC BY 4.0</small>':'')+
    (extra?.reverse278&&Turkey20.suggestion103(p)?'<small>'+T('Olası ad','Suggested name')+' · '+esc(extra.hint)+' · '+extra.d+' m · <a href="https://www.openstreetmap.org/way/'+extra.peer.slice(1)+'">OSM</a></small>':'')+
    (extra?.peer&&!extra.reverse278&&!extra.municipal271&&Turkey20.suggestion103(p)?'<small>'+T('Olası ad eşleşmesi','Possible name match')+' · '+esc(extra.hint)+' · '+extra.d+' m · <a href="https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k">erenfazlioglu</a></small>':'')+
    '<div class="tiles200">'+(Routes67.available(p)?btn('visit',currentVisit(p)?T('Ziyareti kaldır','Remove visit'):T('Ziyaret ettim','Visited')):'')+btn('route',names()[1])+'</div>')
 }
 document.addEventListener('click',e=>{
  const k=e.target.closest('[data-plus]')?.dataset.plus;
  const f={home,camera,route,visits:journal,visit:()=>visit(selectedPlace()),pick:()=>Location76.pick(),gps:()=>{dlg.close();Location76.mapRequest()}};
  if(Object.hasOwn(f,k)){
   if(['route','visits','camera'].includes(k))metric80('daily_tool_open',{tool:k});
   cleanup();f[k]()
  }
 });
 document.addEventListener('DOMContentLoaded',()=>{dlg.addEventListener('close',cleanup)});
 // Match each detected band to at most one line after horizontal reflection.
 function repeat274(rows,reverse){
  const pool=reverse.map(([x,y,u,v])=>[1-u,v,1-x,y]);
  const at=([x,y,u,v],p)=>y+(v-y)*(p-x)/(u-x);
  return rows.map(line=>{
   const i=pool.findIndex(b=>{
    const l=Math.max(line[0],b[0]),r=Math.min(line[2],b[2]);
    return r-l>=.16&&[l,r].every(x=>Math.abs(at(line,x)-at(b,x))<=.025)
   });
   if(i<0)return false;
   pool.splice(i,1);return true
  })
 }
 function overlay268(f){
  const figure=document.createElement('figure'),img=document.createElement('img'),wrap=document.createElement('div');
  figure.className='rows268';img.src=f.o.img;img.alt=T('İç mekân','Interior')+' '+(f.index+1);
  const ns='http://www.w3.org/2000/svg',svg=document.createElementNS(ns,'svg');
  svg.setAttribute('viewBox','0 0 1 1');svg.setAttribute('preserveAspectRatio','none');svg.setAttribute('aria-hidden','true');
  for(const [j,[x,y,u,v]] of f.rows.entries()){
   const line=document.createElementNS(ns,'line');
   for(const [k,n] of Object.entries({x1:x,y1:y,x2:u,y2:v}))line.setAttribute(k,n);
   if(!f.matches[j])line.setAttribute('stroke-dasharray','6 5');line.setAttribute('vector-effect','non-scaling-stroke');svg.append(line)
  }
  const btn=document.createElement('button');btn.type='button';
  function toggle(on){
   svg.style.display=on?'':'none';btn.setAttribute('aria-pressed',String(on));
   btn.textContent=on?T('Çizgileri gizle','Hide lines'):T('Çizgileri göster','Show lines')
  }
  toggle(true);btn.onclick=()=>toggle(svg.style.display==='none');
  wrap.append(img,svg);figure.append(wrap,btn);
  return figure
 }
 async function batch(photos,current){
  const frames=[],status=document.querySelector('#lab-status');
  if(!status)return;
  let failed=0;
  for(const [index,o] of photos.entries()){
   if(!current()||!status.isConnected)return;
   let worker,timer;
   try{
    const im=new Image();im.src=o.img;await im.decode();
    if(!current())return;
    const w=im.naturalWidth,h=im.naturalHeight,s=Math.min(1,480/Math.max(w,h));
    const cv=document.createElement('canvas'),width=cv.width=Math.max(1,Math.round(w*s)),height=cv.height=Math.max(1,Math.round(h*s)),ctx=cv.getContext('2d');
    ctx.drawImage(im,0,0,width,height);
    const pixels=ctx.getImageData(0,0,width,height).data,signature=Multi77.signature(pixels,width,height);
    if(signature&&frames.some(a=>a.signature&&Multi77.samePhoto(signature,a.signature)))continue;
    worker=new Worker('/atlas/worker14.js?v=84');
    const infer=(pixels,w0=width,h0=height)=>new Promise((ok,no)=>{
     timer=setTimeout(no,10000);worker.onmessage=e=>ok(e.data);worker.onerror=no;
     worker.postMessage({width:w0,height:h0,pixels},[pixels.buffer])
    });
    const pred=await infer(pixels);clearTimeout(timer);
    if(!current())return;
    const analysis=Multi77.inspect(pred,w,h,o.f);
    let matches=[];
    if(analysis.rows.length){
     ctx.setTransform(-1,0,0,1,width,0);ctx.drawImage(im,0,0,width,height);
     try{
      const flipped=await infer(ctx.getImageData(0,0,width,height).data);
      matches=repeat274(analysis.rows,Multi77.family(flipped.rows,w,h))
     }catch{}
     if(analysis.fit){
      const stable=analysis.rows.filter((_,i)=>matches[i]);
      const verified=Multi77.inspect({...pred,rows:stable},w,h,o.f);
      if(verified.fit)analysis.fit=verified.fit;
      else{delete analysis.fit;analysis.reason='unstable'}
     }
    }
    // Rescue only visual row candidates. A resized pass cannot supply a bearing.
    if(current()&&Math.max(width,height)>256&&matches.filter(Boolean).length<2){
     const scale=256/Math.max(w,h),sw=Math.round(w*scale),sh=Math.round(h*scale);
     const reduced=async flip=>{
      cv.width=sw;cv.height=sh;
      ctx.setTransform(flip?-1:1,0,0,1,flip?sw:0,0);ctx.drawImage(im,0,0,sw,sh);
      const pred=await infer(ctx.getImageData(0,0,sw,sh).data,sw,sh);clearTimeout(timer);
      return Multi77.family(pred.rows,w,h)
     };
     try{
      const small=await reduced(false);
      if(small.length>=2&&current()){
       const checks=repeat274(small,await reduced(true));
       if(checks.filter(Boolean).length>=2){
        analysis.rows=small;analysis.reason='scale279';analysis.resized=true;
        delete analysis.fit;matches=checks
       }
      }
     }catch{}
    }
    frames.push({index,...analysis,matches,signature,o})
   }catch{failed++}finally{clearTimeout(timer);worker?.terminate()}
  }
  if(current()&&status.isConnected)status.textContent=frames.length+T(' ayrı kare · Saf çizgisi adayı olan kare ',' distinct views · Views with row cues ')+frames.filter(a=>a.rows.length).length+
   T(' · Mihrap adayı olan kare ',' · Views with niche cues ')+frames.filter(a=>a.x!=null).length+
   (failed?' · '+failed+T(' okunamadı',' failed'):'')+T('. Mutlak yön için kuzey referansını doğrula.','. Verify north before measuring a bearing.')
  if(current()&&status.isConnected&&frames.length){
   const box=document.createElement('details'),label=document.createElement('summary');
   label.textContent=T('Kareleri karşılaştır','Compare views');box.append(label);
   if(frames.some(f=>f.rows.length)){
    const note=document.createElement('p');
    note.textContent=T('Düz çizgi iki taramada da bulundu. Kesikli çizgi tek taramada görüldü. Bunlar saf adayıdır.','Solid lines were found in both passes. Dashed lines appeared in one pass. These are only row candidates.');
    box.append(note)
   }
   for(const f of frames){
    const item=document.createElement('p');
    item.textContent='#'+(f.index+1)+' · '+f.rows.length+T(' saf çizgisi adayı',' candidate row lines')+
     (f.rows.length?' · '+f.matches.filter(Boolean).length+T(' tekrarlı',' repeated'):'')+(f.x==null?'':T(' · Mihrap adayı',' · Possible niche'))+' · '+(f.resized?T('İkinci boyutta eşleşti. Yön hesaplanmadı.','Matched at a second size. No bearing calculated.'):Multi77.describe(f));
    box.append(item);
    if(f.rows.length)box.append(overlay268(f))
   }
   status.append(box)
  }
 }
 return {control,detail,home,batch,inscription,parseTrack,repeat274}
})();

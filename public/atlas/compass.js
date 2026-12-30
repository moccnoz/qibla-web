let nav7=null;
// Horizontal top-of-screen heading. WebKit reports degrees clockwise, absolute alpha is counterclockwise.
function heading7(e,angle=0){
 if([e.beta,e.gamma].some(v=>Number.isFinite(v)&&Math.abs(v)>24))return {error:'tilt'};
 const apple=Number.isFinite(e.webkitCompassHeading)&&e.webkitCompassHeading>=0;
 if(apple&&Number.isFinite(e.webkitCompassAccuracy)&&(e.webkitCompassAccuracy<0||e.webkitCompassAccuracy>30))return {error:'weak'};
 const value=apple?e.webkitCompassHeading:(e.absolute===true||e.type==='deviceorientationabsolute')&&Number.isFinite(e.alpha)?-e.alpha:null;
 return value===null?null:{angle:Optics.wrap(value+angle),accuracy:apple&&Number.isFinite(e.webkitCompassAccuracy)?e.webkitCompassAccuracy:null}
}
const smooth7=(prev,next,f=.28)=>prev===null?next:prev+Optics.diff(next,prev)*f;
function compass7(ask=false){
 if(nav7)exit76();
 if(typeof Tools87!=='undefined')Tools87.leave();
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
 <div class="status7" role="status"></div>${UX120.link()}
 <button data-a="pick141" class="fallback87 pick141" hidden>${ic('map',16)}${T('Haritadan konum seç','Pick location on map')}</button><button data-a="nav7:center"  class="fallback87" hidden>${ic('map',16)}${T('Harita merkezini kullan','Use map center')}</button><p class="note7">${T('Telefonu düz tut. Kıble gerçek kuzeye göredir. Cihaz manyetik kuzeyi kullanıyorsa yerel sapma sonucu etkiler.','Keep your phone flat. Qibla uses true north. Local declination affects devices using magnetic north.')}</p></div>`;
 $('.manual7 input').oninput=e=>{v.manual=v.heading=+e.target.value;renderCompass7()};
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0;
 renderCompass7();
 if(ask){
  const tracking=Location76.following();
  if(tracking)applyFix141(v,tracking);else locate7();
  if(window.DeviceOrientationEvent||'ondeviceorientationabsolute' in window)startSensor7();
  else v.status=T('Pusula sensörü bulunamadı. Yönü elle ayarlayabilirsin.','No compass sensor. Set your heading manually.');
 }
}
function renderCompass7(){
 const v=nav7;if(!v||!dlg.open)return;
 const p=v.point,ok=Number.isFinite(v.heading),a=ok?v.heading:0,d=Optics.diff(p.q,a),near=metric6(p,{lat:21.4225,lng:39.8262}).m<=Math.max(1,v.geoAcc||0);
 const live=v.live||v.waiting;
 $('.point7 span').textContent=v.gps&&p.manual?Location76.manualName():v.gps?T('Konumum','My location')+' · ±'+range6(v.geoAcc):(p.type==='point'?p.n:Locale52.label(p))+' · '+(loc5(p)||coords(p));
 const label=v.locating?Location76.locating():near?T('Konum belirsiz','Uncertain position'):!live&&v.manual==null?T('Kuzeyden saat yönünde','Clockwise from north'):!ok?T('Ölçüm bekleniyor','Awaiting reading'):Math.abs(d)<2?T('Hizada','Aligned'):d>0?T('Sağa dön','Turn right'):T('Sola dön','Turn left');
 $('.aim7 small').textContent=!live?v.manual==null?T('KIBLE','QIBLA'):T('ELLE AYAR','MANUAL'):v.live&&ok?T('SENSÖR','SENSOR'):T('KIBLE','QIBLA');
 $('.aim7 strong').textContent=!v.locating&&!near?format(!ok||!live&&v.manual==null?p.q:Math.abs(d)):'—';
 $('.aim7 span').textContent=label;
 const needle=$('.needle7');
 needle.style.opacity=!v.locating&&ok&&!near?1:0;needle.style.color=Math.abs(d)<2?'var(--good)':'var(--bad)';
 v.rotation=smooth7(v.rotation,d,1);needle.style.transform='rotate('+v.rotation+'deg)';
 $('.wheel7').style.transform='rotate('+(-a)+'deg)';
 const data=(name,val)=>`<div>${name}<b>${val}</b></div>`;
 $('.read7').innerHTML=data(T('Kıble','Qibla'),near?'—':format(p.q))+data(T('Yön','Heading'),ok&&(live||v.manual!=null)?format(Optics.wrap(a)):'—')+data(T('Kabe’ye','Distance'),range6(metric6(p,{lat:21.4225,lng:39.8262}).m));
 $('.manual7 input').disabled=live;
 $('.manual7 input').value=Math.round(Optics.wrap(a))%360;
 const toggle=$('[data-a="nav7:sensor"]');toggle.innerHTML=ic('compass',17)+(live?T('Elle ayarla','Manual'):T('Sensörü aç','Start sensor'));
 const gps=$('[data-a="nav7:gps"]');
 gps.disabled=!!v.locating;
 const actions=$('.mapActions76');actions.hidden=!v.gps;
 gps.innerHTML=ic('center',17)+(v.locating?Location76.locating():v.gps?Location76.t('Konumu kapat','Clear location','Standort löschen','Effacer la position','清除位置','清除位置'):T('Konumumu kullan','My location'));
 for(const fallback of dlg.querySelectorAll('.fallback87'))fallback.hidden=!v.failed87||v.locating||v.gps;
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
 const sample=heading7(e,window.screen?.orientation?.angle??window.orientation??0);if(!sample)return;
 if(e.type==='deviceorientation'&&v.absolute87&&!Number.isFinite(e.webkitCompassHeading))return;
 if(e.type==='deviceorientationabsolute'&&!sample.error)v.absolute87=true;
 const now=performance.now();if(now-v.tick<55)return;v.tick=now;
 clearTimeout(v.timer);v.timer=setTimeout(()=>{if(v===nav7)stopSensor7(T('Sensör durdu. Elle ayar açık.','Sensor stopped. Manual mode.'))},5000);
 if(sample.error){v.heading=null;v.status=sample.error==='tilt'?T('Cihazı yatay tut.','Hold the phone flat.'):T('Manyetik parazitten uzaklaş.','Move away from magnetic interference.')}
 else{
  if(!v.measured120){metric80('compass_ready');v.measured120=true}v.heading=smooth7(v.heading,sample.angle);
  v.status=T('Cihaz yönü','Device heading')+(sample.accuracy===null?'':' · ±'+format(sample.accuracy))
 }
 renderCompass7()
}
async function startSensor7(){
 const v=nav7;if(!v)return;
 if(v.live||v.waiting)return stopSensor7();
 v.measured120=false;
 const token=++v.version;v.heading=null;v.waiting=true;v.status=T('Sensör bekleniyor…','Waiting for sensor…');renderCompass7();
 try{
  if(window.isSecureContext===false||!window.DeviceOrientationEvent&&!('ondeviceorientationabsolute' in window))throw Error();
  const device=window.DeviceOrientationEvent;
  if(typeof device?.requestPermission==='function'){
   let grant;
   try{grant=await device.requestPermission(true)}catch(e){if(e.name!=='TypeError')throw e;grant=await device.requestPermission()}
   if(grant!=='granted')throw Error()
  }
  if(nav7!==v||!dlg.open||token!==v.version)return;
  v.live=true;v.waiting=false;v.absolute87=false;v.tick=-Infinity;renderCompass7();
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
 const error=e=>e?.code===6?T('Site izni açık ancak cihaz konumu paylaşamadı. Sistem ayarlarında Konum Servisleri’ni ve tarayıcının konum erişimini kontrol et.','Site permission is granted. Check system Location Services and browser access.'):e?.code===2?T('Cihaz konum belirleyemedi. Konum Servisleri’ni ve bağlantını kontrol edip tekrar dene.','Position unavailable. Check Location Services and connectivity and retry.'):e?.code===4?T('Konum için sayfayı HTTPS üzerinden ayrı sekmede aç.','Open this page over HTTPS in its own tab.'):e?.code===5?T('Tarayıcı konum hizmeti sunmuyor.','Location services unavailable in this browser.'):e?.code===3?T('Konum zaman aşımına uğradı. Cihaz konumunu açıp tekrar dene.','Location timed out. Enable location and retry.'):e?.code===1?t('Tarayıcı konum erişimini sağlayamadı.','The browser could not provide location access.','Standort im Browser zulassen.','Autorisez la position dans le navigateur.','请在浏览器中允许定位。','請在瀏覽器中允許定位。'):t('Konum alınamadı. Tekrar dene.','Location unavailable. Try again.','Standort nicht verfügbar. Erneut versuchen.','Position indisponible. Réessayez.','无法定位，请重试。','無法定位，請重試。');
 function guidance101(){
  const ios=/iP(ad|hone|od)/.test(navigator.userAgent+' '+navigator.platform)||navigator.platform==='MacIntel'&&navigator.maxTouchPoints>1;
  if(ios)return T('Safari’de sayfa menüsünden Web Sitesi Ayarları → Konum → Sor veya İzin Ver’i seç. Ayarlar → Gizlilik ve Güvenlik → Konum Servisleri → Safari Web Siteleri seçeneğini de kontrol et.','In Safari’s page menu, open Website Settings → Location → Ask or Allow. Also check Settings → Privacy & Security → Location Services → Safari Websites.');
  if(/Safari/.test(navigator.userAgent)&&!/Chrom(e|ium)|Android/.test(navigator.userAgent))return T('Safari → Ayarlar → Web Siteleri → Konum bölümünde bu siteyi kontrol et. Sistem Ayarları → Gizlilik ve Güvenlik → Konum Servisleri bölümünde Safari’ye izin ver.','Check Safari → Settings → Websites → Location and System Settings → Privacy & Security → Location Services → Safari.');
  return T('Adres çubuğundaki site ayarlarında Konum’u ve cihazındaki Konum Servisleri’ni kontrol et.','Check Location in the browser’s site settings and Location Services on your device.')
 }
 function help101(e){
  if(![1,2,3,4,5,6].includes(e?.code))e={code:2};
  clearTimeout(toastTimer);$('#toast').style.display='none';
  modal='location101';dlg.classList.remove('review');
  dlg.innerHTML='<div class="help101"><h2>'+T('Konum alınamadı','Location unavailable')+'</h2><p>'+error(e)+'</p>'+(e.code===1?'<p>'+guidance101()+'</p>':'')+UX120.link()+
   el('pick141',T('Haritadan konum seç','Pick location on map'),'secondary')+
   el('retryGPS101',T('Konumumu tekrar iste','Request location again'),'primary')+
   el('v33:find52',T('Yer adıyla ara','Search by place name'),'secondary')+el('close',T('Haritaya dön','Back to map'),'secondary')+'</div>';
  dlg.showModal()
 }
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
 let bar,aim,mode='',cancelWatch;
 const manualName=()=>T('Seçilen nokta','Picked point');
 const labelFor=p=>p.manual?manualName():(mode==='follow'?T('Canlı takip','Live tracking'):here())+' · ±'+range6(p.accuracy);
 function stop(){
  cancelWatch?.();cancelWatch=null;mode='';aim?.remove();aim=null;
  controls()
 }
 function controls(){
  if(!bar){
   bar=document.createElement('div');bar.id='geo141';bar.hidden=true;
   map.parentElement.append(bar);
   bar.onclick=e=>{
    const action=e.target.closest('button')?.dataset.geo;
    if(action==='clear')clear();
    if(action==='stop'){stop();draw()}
    if(action==='follow'||action==='refine')monitor(action);
    if(action==='pick')pick();
    if(action==='cancel')stop();
    if(action==='confirm'){
     const fix={lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180,manual:true,time:Date.now(),accuracy:null};
     stop();save(fix);focus();metric80('location_recovery',{method:'manual'})
    }
   }
  }
  const button=(key,text,primary=false)=>'<button type="button" data-geo="'+key+'" class="'+(primary?'accent141':'')+'">'+text+'</button>';
  const pickBtn=button('pick',T('Haritadan seç','Pick on map'));
  bar.hidden=!mode&&!point;
  bar.innerHTML=mode==='pick'?'<span>'+T('Haritayı kaydır, hedefi hizala','Move map to align target')+'</span>'+button('confirm',T('Seç','Use'),true)+button('cancel',T('Vazgeç','Cancel')):
   mode?'<span role="status">'+(mode==='follow'?T('Canlı takip açık','Tracking on'):T('Doğruluk artırılıyor…','Refining…'))+'</span>'+button('stop',T('Durdur','Stop'),true):
   (point?.manual?'':button('follow',T('Takip et','Follow'),true)+button('refine',T('İyileştir','Refine')))+pickBtn+
   '<button type="button" data-geo="clear" aria-label="'+T('Konumu temizle','Clear location')+'">'+ic('x',16)+'</button>'
 }
 function pick(){
  serial++;
  if($('#toast').querySelector('[data-a=pick141]'))$('#toast').style.display='none';
  if(dlg.open)dlg.close();
  if(orbitUI.active)orbitUI.flip(false);
  hideMenus();stopFly();endPair();stop();locked=false;cardOpen=false;cardUI();size();
  mode='pick';aim=document.createElement('div');aim.id='aim141';aim.setAttribute('aria-hidden','true');map.append(aim);
  controls();paint();map.focus({preventScroll:true})
 }
 function monitor(kind){
  if(!get()||point.manual||document.hidden)return;
  stop();mode=kind;controls();draw();
  const initial=point.accuracy;
  const cancel=Geo139.observe(kind,fix=>{
   if(mode!==kind||!point||document.hidden)return true;
   if(fix.time<point.time||kind==='refine'&&fix.accuracy>=point.accuracy)return false;
   if(kind==='follow'&&fix.accuracy>Math.max(100,point.accuracy*3)&&fix.time-point.time<15000)return false;
   save(fix);
   if(nav7?.gps&&dlg.open&&modal==='compass')applyFix141(nav7,fix);
   if(kind==='follow'&&!cardOpen&&!dlg.open&&!drag.size&&!orbitUI.active&&Math.abs(fix.lat)<=85.05){
    locked=false;[cx,cy]=xy5(fix.lat,fix.lng);paint()
   }
   return kind==='refine'&&fix.accuracy<=15
  },e=>{
   if(mode!==kind)return;
   stop();
   if(e?.code===1){
    clear();
    if(nav7?.gps&&modal==='compass'&&dlg.open){
     nav7.gps=false;nav7.point=selectedPlace();nav7.failed87=true;nav7.geoAcc=0;nav7.geoMessage=error(e);renderCompass7()
    }
   }else draw();
   if(e)toast(error(e),5000);
   else if(point&&kind==='refine')toast((point.accuracy<initial?T('Doğruluk arttı','Accuracy improved'):T('En iyi ölçüm','Best fix'))+' · ±'+range6(point.accuracy))
  });
  if(mode===kind)cancelWatch=cancel;else cancel()
 }
 document.addEventListener('visibilitychange',()=>{if(document.hidden&&cancelWatch){stop();draw()}});
 window.addEventListener('pagehide',()=>{if(cancelWatch){stop();draw()}});
 window.addEventListener('keydown',e=>{if(e.key==='Escape'&&mode==='pick')stop()});
 function clear(cancel=true){
  endPair();if(cancel)serial++;clearTimeout(expiry);point=null;stop();marker?.remove();marker=null;
  const btn=document.querySelector('.locate87');
  if(btn){btn.classList.remove('found87');btn.title=T('Konumumu kullan','My location');btn.setAttribute('aria-label',btn.title)}
 }
 async function request(){
  const id=serial;
  metric80('location_request');
  let fix;
  try{fix=await Geo139.request()}
  catch(e){
   if(id!==serial)throw Error('cancelled');
   metric80('location_result',{result:({1:'denied',2:'unavailable',3:'timeout',4:'insecure',5:'unsupported',6:'unavailable'})[e?.code]||'error'});
   if(e?.code===1&&!point?.manual)clear();
   throw e
  }
  if(id!==serial)throw Error('cancelled');
  metric80('location_result',{result:'ok'});
  return fix
 }
 async function mapRequest(){
  const btn=document.querySelector('.locate87');
  if(btn?.disabled)return;
  if(mode)stop();

  if(btn){btn.disabled=true;btn.setAttribute('aria-busy','true')}
  toast(locating(),80000);
  const slow=setTimeout(()=>{
   if(!dlg.open&&$('#toast').textContent===locating()){
    $('#toast').insertAdjacentHTML('beforeend',el('pick141',T('Haritadan seç','Pick on map'),'secondary'))
   }
  },5000);
  try{
   const fix=await request();
   if(dlg.open)return;
   save(fix);focus();if(fix.accuracy>100)monitor('refine')
  }catch(e){if(e?.message!=='cancelled'&&!dlg.open)help101(e)}
  finally{
   clearTimeout(slow);
   if($('#toast').querySelector('[data-a=pick141]')||$('#toast').textContent===locating())$('#toast').style.display='none';
   if(btn){btn.disabled=false;btn.removeAttribute('aria-busy')}}
 }
 function save(fix){
  clearTimeout(expiry);point=fix;if(!mode)controls();
  expiry=setTimeout(()=>{
   clear(false);
   if(nav7?.gps&&dlg.open&&modal==='compass'){
    nav7.gps=false;nav7.point=selectedPlace();nav7.geoAcc=0;nav7.geoMessage=error();renderCompass7()
   }
  },Math.max(0,fix.time+300000-Date.now()));
  draw()
 }
 function draw(){
  if(mode&&(cardOpen||orbitUI.active))stop();
  if(!point)return;
  if(!get())return clear(false);
  const p=point;
  if(!marker){
   marker=document.createElement('div');marker.className='fix76';
   marker.setAttribute('role','img');marker.innerHTML='<i></i><span></span>';map.append(marker)
  }
  const control=$('.locate87');
  control?.classList.toggle('found87',true);
  const label=labelFor(p);
  marker.classList.toggle('manual141',!!p.manual);
  if(marker.getAttribute('aria-label')!==label){
   marker.setAttribute('aria-label',label);marker.lastElementChild.textContent=label
  }
  if(control&&control.title!==label){control.title=label;control.setAttribute('aria-label',label)}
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
 return {following:()=>mode==="follow"&&get(),pick,stop,manualName,guidance101,get,request,mapRequest,save,clear,focus,draw,t,here,show,locating,error,fit,both,overlay,endPair,paired:()=>!!pair}
})();
function applyFix141(v,fix){
 v.point={...fix,axis:0};calc(v.point);
 v.geoAcc=fix.accuracy||0;v.gps=true;v.geoMessage=fix.accuracy>100?T('Konum yaklaşık. Haritada kontrol et.','Approximate location. Check the map.'):'';v.locating=false;renderCompass7()
}
function locate7(){
 const v=nav7;if(!v||v.locating)return;
 if(v.gps){Location76.clear();v.point=selectedPlace();v.gps=false;v.geoAcc=0;v.geoMessage='';return renderCompass7()}
 v.failed87=false;v.locating=true;v.geoMessage=Location76.locating();renderCompass7();
 const active=()=>nav7===v&&dlg.open&&modal==='compass';
 const last=Location76.get();
 if(last?.manual){applyFix141(v,last);return}
 Location76.request().then(fix=>{
  if(!active())return;
  Location76.save(fix);applyFix141(v,fix)
 },e=>{
  if(!active())return;
  v.failed87=true;v.locating=false;v.geoMessage=Location76.error(e)+(e?.code===1?' '+Location76.guidance101():'')+' '+T('Seçili nokta kullanılıyor.','Using the selected point.');renderCompass7()
 })
}
function exit76(){
 stopSensor7();nav7=null;dlg.classList.remove('compass7')
}
document.addEventListener('click',e=>{
 const key=e.target.closest('[data-a]')?.dataset.a;
 if(key==='pick141')Location76.pick();
 if(key==='nav7:sensor')startSensor7();
 if(key==='nav7:gps')locate7();
 if(key==='nav7:map')Location76.focus();
 if(key==='nav7:center'&&nav7?.failed87){
  const p={lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180,axis:0,n:T('Harita merkezi','Map center'),type:'point',foreign:true};
  calc(p);metric80('location_recovery',{method:'center'});nav7.point=p;nav7.failed87=false;nav7.geoMessage=T('Harita merkezi kullanılıyor.','Using the map center.');renderCompass7()
 }
 if(key==='nav7:near'){exit76();Routes67.open(true)}
 if(key==='nav7:route'){exit76();Routes67.open()}
});
document.addEventListener('visibilitychange',()=>{
 if(!nav7)return;
 if(document.hidden&&nav7.live){nav7.resume87=true;stopSensor7()}
 else if(!document.hidden&&nav7.resume87&&dlg.open){nav7.resume87=false;startSensor7()}
});
dlg.addEventListener('close',()=>{if(nav7&&!dlg.open){exit76()}});

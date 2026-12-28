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
function compass7(){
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
 <label class="manual7">${T('Elle yön ayarı','Manual heading')}<input type="range" min="0" max="359" value="0" aria-label="${T('Yönü elle ayarla','Adjust heading manually')}"></label>
 <div class="act7">${el('nav7:sensor',ic('compass',17)+T('Sensörü aç','Start sensor'))}${el('nav7:gps',ic('center',17)+T('Konumumu kullan','My location'))}</div>
 <div class="status7" role="status"></div><p class="note7">${T('Telefonu düz tut. Kıble gerçek kuzeye göredir. Cihaz manyetik kuzeyi kullanıyorsa yerel sapma sonucu etkiler.','Keep your phone flat. Qibla uses true north. Local declination affects devices using magnetic north.')}</p></div>`;
 $('.manual7 input').oninput=e=>{v.manual=v.heading=+e.target.value;renderCompass7()};
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0;
 renderCompass7()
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
 $('[data-a="nav7:gps"]').innerHTML=ic('center',17)+(v.gps?T('Seçili konum','Selected place'):T('Konumumu kullan','My location'));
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
function locate7(){
 const v=nav7;if(!v||v.locating)return;
 if(v.gps){v.point=selectedPlace();v.gps=false;v.geoAcc=0;v.geoMessage='';return renderCompass7()}
 const fail=()=>{if(v===nav7){v.locating=false;v.geoMessage=T('Konum alınamadı. Seçili noktayı kullanıyorum.','Using selected place. Location unavailable.');renderCompass7()}};
 if(!navigator.geolocation)return fail();
 v.locating=true;v.geoMessage=T('Konum aranıyor…','Locating…');renderCompass7();
 navigator.geolocation.getCurrentPosition(({coords:c})=>{
  if(v!==nav7||!dlg.open)return;
  if(!Number.isFinite(c.latitude)||!Number.isFinite(c.longitude))return fail();
  v.point={lat:c.latitude,lng:c.longitude,axis:0};calc(v.point);
  v.geoAcc=c.accuracy;v.gps=true;v.geoMessage='';v.locating=false;renderCompass7()
 },fail,{enableHighAccuracy:true,timeout:10000,maximumAge:20000})
}
document.addEventListener('click',e=>{
 const key=e.target.closest('[data-a]')?.dataset.a;
 if(key==='nav7:sensor')startSensor7();
 if(key==='nav7:gps')locate7()
});
document.addEventListener('visibilitychange',()=>{if(document.hidden&&nav7)stopSensor7()});
dlg.addEventListener('close',()=>{if(nav7&&!dlg.open){stopSensor7();nav7=null;dlg.classList.remove('compass7')}});

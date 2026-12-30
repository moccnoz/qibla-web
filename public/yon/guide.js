'use strict';
(()=>{
const $=id=>document.getElementById(id),params=new URLSearchParams(location.search);
const en=params.get('lang')==='en',T=(a,b)=>en?b:a,lang=en?'en':'tr',D=Direction120;
document.documentElement.lang=lang;
const text=(id,a,b)=>$(id).textContent=T(a,b);
document.title=document.querySelector('h1').textContent=T('Pusulasız kıble','Qibla without a compass');
$('back').href='/'+lang+'/';
$('back').onclick=e=>{if(document.referrer.startsWith(location.origin+'/')&&history.length>1){e.preventDefault();history.back()}};
text('gps','Konumumu kullan','My location');text('select','Haritadan seç','Pick on map');
text('il','İl','Province');text('ilce','İlçe','District');text('coords','Koordinat gir','Enter coordinates');
text('apply','Hesapla','Calculate');text('north','Gerçek kuzeyden saat yönünde','Clockwise from true north');
text('look','Yapı','Landmark');text('wall','Evim','Home');text('sun','Gölge','Shadow');
text('base','Merkezi başlangıç yap','Start at center');text('mark','Hedefi işaretle','Mark target');
text('save','Cihaza kaydet','Save locally');text('restore','Kayıtlı yön','Recall');text('clear','Sil','Delete');
text('atlas','Cami haritası','Mosque map');text('sat','Uydu görüntüsü','Satellite image');
text('credit','Şehir ve ilçe noktaları yaklaşık değerlerdir. İlçe noktası, envanterdeki cami koordinatlarının ortanca değeridir. Harita ve adresler internet gerektirir. Harita açılırsa OpenStreetMap, uydu görünümünde Esri görünür alanı alır.','City and district points are approximate. Districts use median mosque coordinates. Map tiles require a connection and share the visible area with OSM or Esri for satellite imagery.');
for(const [k,a,b] of [['lat','Enlem','Latitude'],['lng','Boylam','Longitude']]){
 $(k).placeholder=T(a,b);$(k).setAttribute('aria-label',T(a,b))
}
let origin=[41.0082,28.9784],target=null,accuracy=0,mode='look',map,layer,points,version=0,label='İstanbul';
const valid=p=>Array.isArray(p)&&p.length===2&&p.every(Number.isFinite)&&Math.abs(p[0])<90&&Math.abs(p[1])<=180;
const number=s=>s.trim()?Number(s.replace(',','.')):NaN;
const angle=x=>x.toLocaleString(lang,{minimumFractionDigits:1,maximumFractionDigits:1})+'°';
const steer=x=>Math.abs(x)<.5?T('Hizada','Aligned'):angle(Math.abs(x))+T(x>0?' sağa dön':' sola dön',x>0?' right':' left');
const note=()=>T('Haritada noktaları dikkatle seç. Sonuç yaklaşık.','Pick points carefully. Approximate result.');
const hint=()=>mode==='sun'?T('Dik bir çubuğun tabanından gölge ucuna doğru bak. Cihaz saatini kontrol et. Güneşe bakma.','Face along the shadow of a vertical stick, from base to tip. Check your clock. Never look at the sun.'):
mode==='wall'?T('Duvarın ilk ucunu başlangıç yap. Sonra diğer ucuna dokun. İlk uçtan ikinciye bakarak dön.','Set the first end of a wall as your start, then tap the other. Face from the first end to the second.'):
T('Başlangıcını seç. Sonra gördüğün uzak bir yapıya haritada dokun. Mavi çizgi kıbleyi gösterir.','Set your start. Tap a distant visible landmark. Blue shows Qibla.');
function render(){
 const q=D.vector(origin,[21.4225,39.8262]),ok=q.bearing!==null&&q.meters>Math.max(1,accuracy)&&20015087-q.meters>Math.max(1,accuracy);
 $('place').textContent=label+(accuracy?' · ±'+Math.ceil(accuracy)+' m':'');
 $('value').textContent=ok?angle(q.bearing):'—';
 $('dial').hidden=!ok;$('dial').firstChild.style.transform='rotate('+q.bearing+'deg)';
 $('hint').textContent=hint();
 $('atlas').href='/'+lang+'/#point/'+origin.map(x=>x.toFixed(6)).join('/')+'/16';
 $('atlas').hidden=Math.abs(origin[0])>85;
 for(const key of ['look','wall','sun'])$(key).setAttribute('aria-pressed',key===mode);
 $('mark').disabled=mode==='sun';
 let message=ok?'':T('Bu noktada yön belirsiz.','Direction uncertain here.');
 if(ok&&mode==='sun'){
  const now=new Date(),s=D.sun(origin,now);
  message=s.elevation<=5||s.elevation>=85?T('Güneş ufka çok yakın, ufkun altında veya tepede. Yapı yöntemini dene.','Sun too low or overhead. Try a landmark.'):
  now.toLocaleTimeString(lang,{hour:'2-digit',minute:'2-digit'})+' · '+T('Gölge','Shadow')+' ≈ '+angle(s.shadow)+' · '+steer(D.turn(q.bearing,s.shadow))
 }else if(ok&&target){
  const ref=D.vector(origin,target);
  message=ref.meters<Math.max(mode==='wall'?3:20,accuracy*6)||ref.bearing===null?T('Referans belirsiz. Daha uzak bir nokta seç.','Uncertain reference. Choose a farther point.'):
   T('Turuncu çizgi yönünde dur. ','Face along the orange line. ')+steer(D.turn(q.bearing,ref.bearing))+' · '+Math.round(ref.meters)+' m. '+note()
 }
 $('answer').textContent=message;
 if(!layer)return;
 layer.clearLayers();
 const point=(p,c)=>L.circleMarker(p,{radius:6,color:'white',fillColor:c,fillOpacity:1,weight:2}).addTo(layer);
 if(ok){
  const r=q.bearing*Math.PI/180,xy=map.latLngToLayerPoint(origin),end=map.layerPointToLatLng(xy.add([Math.sin(r)*350,-Math.cos(r)*350]));
  L.polyline([origin,end],{color:'#2453e6',weight:4}).addTo(layer)
 }
 if(target&&mode!=='sun'){L.polyline([origin,target],{color:'#a84c00',dashArray:'6 5'}).addTo(layer);point(target,'#a84c00')}
 point(origin,'#2453e6')
}
function set(p,name,acc=0){
 if(!valid(p))return text('status','Koordinatları kontrol et.','Check coordinates.');
 version++;$('gps').disabled=false;origin=p;target=null;label=name;accuracy=acc;
 $('lat').value=p[0];$('lng').value=p[1];$('status').textContent='';
 if(map)map.setView(p,mode==='wall'?20:17);
 render()
}
function openMap(){
 if(!window.L)return text('status','Harita yüklenemedi. Koordinat gir.','Map unavailable. Enter coordinates.');
 if(!map){
  $('actions').hidden=$('sat').hidden=false;
  map=L.map('map',{maxZoom:21,minZoom:2}).setView(origin,17);
  const streets=L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxNativeZoom:19,maxZoom:21,attribution:'© <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a>'}).addTo(map);
  layer=L.layerGroup().addTo(map);
  const sat=L.tileLayer('https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',{maxNativeZoom:19,maxZoom:21,attribution:'Esri · Maxar · Earthstar Geographics · GIS User Community'});
  for(const tiles of [streets,sat])tiles.on('tileerror',()=>text('status','Bazı harita kareleri alınamadı. Katmanı değiştir veya ilçe seç.','Some tiles are missing. Switch layer or select a district.'));
  $('sat').onclick=()=>{
   const show=!map.hasLayer(sat);
   map.removeLayer(show?streets:sat);(show?sat:streets).addTo(map);
   $('sat').setAttribute('aria-pressed',show);
   text('sat',show?'Sokak haritası':'Uydu görüntüsü',show?'Street map':'Satellite image')
  };
  map.on('zoomend moveend',render);
  map.on('click',e=>{if(mode!=='sun')mark(e.latlng)});
  render()
 }
 $('map').scrollIntoView({block:'center'})
}
function pair(p){return [p.lat,p.wrap().lng]}
function mark(p){target=pair(p);render();$('answer').scrollIntoView({block:'center'})}
$('map').hidden=true;
$('select').onclick=()=>{$('map').hidden=false;openMap()};
$('base').onclick=()=>map?set(pair(map.getCenter()),T('Harita merkezi','Map center')):$('select').click();
$('mark').onclick=()=>map?mark(map.getCenter()):$('select').click();
for(const k of ['look','wall','sun'])$(k).onclick=()=>{mode=k;target=null;render();if(k!=='sun'){$('select').click();if(map&&k==='wall')map.setView(origin,20)}};
document.querySelector('form').onsubmit=e=>{e.preventDefault();set([number($('lat').value),number($('lng').value)],T('Seçilen nokta','Selected point'))};
$('gps').onclick=()=>{
 const id=++version;let retried=false;
 const fail=e=>{if(id!==version)return;
 if(!retried&&[2,3].includes(e.code)){retried=true;request(false);return}
 $('gps').disabled=false;
 $('status').textContent=({1:T('Konum iznini tarayıcının site ayarlarında kontrol et.','Check site location permissions.'),3:T('Konum isteği zaman aşımına uğradı.','Location timed out.')})[e.code]||T('Konum alınamadı.','Location unavailable.');
 $('status').textContent+=T(' Harita veya ilçe seçebilirsin.',' Pick a point or district instead.')};
 $('gps').disabled=true;text('status','Konum aranıyor…','Locating…');
 function request(precise){
  try{navigator.geolocation.getCurrentPosition(({coords:c})=>{
   if(id!==version)return;
   if(!valid([c.latitude,c.longitude])||!Number.isFinite(c.accuracy))return fail({code:2});
   set([c.latitude,c.longitude],T('Konumum','My location'),c.accuracy)
  },fail,{enableHighAccuracy:precise,timeout:precise?9000:5000,maximumAge:precise?0:30000})}catch{fail({})}
 }
 request(true)
};
const key='qible-home120';
function stored(){try{return JSON.parse(localStorage.getItem(key))}catch{return null}}
function buttons(){$('restore').hidden=$('clear').hidden=!stored()}
$('save').onclick=()=>{try{localStorage.setItem(key,JSON.stringify({origin,target,mode,accuracy}));buttons();text('status','Noktalar bu cihazda kaydedildi.','Points saved on this device.')}catch{text('status','Kaydedilemedi.','Unable to save.')}};
$('restore').onclick=()=>{const r=stored();if(valid(r?.origin)){mode=r.mode;set(r.origin,T('Kayıtlı nokta','Saved point'),r.accuracy);target=valid(r.target)?r.target:null;render()}};
$('clear').onclick=()=>{localStorage.removeItem(key);buttons();text('status','Kayıt silindi.','Saved copy deleted.')};
buttons();set(origin,label);
fetch('points.json').then(r=>r.json()).then(data=>{
 points=data;
 const cities=Object.keys(data).sort((a,b)=>a.localeCompare(b,'tr'));
 for(const city of cities)$('city').add(new Option(city,city));
 $('city').value=cities.includes(params.get('il'))?params.get('il'):'İstanbul';
 $('city').onchange=()=>{
  const towns=points[$('city').value];$('town').replaceChildren(new Option(T('İl geneli','Province'),''));
  for(const name of Object.keys(towns).filter(Boolean).sort((a,b)=>a.localeCompare(b,'tr')))$('town').add(new Option(name,name));
  $('town').onchange()
 };
 $('town').onchange=()=>{const a=$('city').value,b=$('town').value;set(points[a][b],(b||a)+T(' · yaklaşık',' · approximate'))};
 if(version===1){
  $('city').onchange();
  const town=params.get('ilce');
  if(town&&Object.hasOwn(points[$('city').value],town)){$('town').value=town;$('town').onchange()}
 }
}).catch(()=>text('status','İlçe listesi alınamadı.','District list unavailable.'));
setInterval(()=>{if(mode==='sun'&&!document.hidden)render()},30000);
if('serviceWorker'in navigator)navigator.serviceWorker.register('sw.js').then(()=>navigator.serviceWorker.ready).then(()=>text('offline','Çevrimdışı hesap hazır','Offline calculator ready')).catch(()=>{});
})();

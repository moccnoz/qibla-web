
const xy5=(lat,lng)=>[(lng+180)*16384/360-9506,(1-Math.asinh(Math.tan(lat*rad))/Math.PI)*8192-6138];
const coord5=(a,b)=>Number.isFinite(a)&&Number.isFinite(b)&&Math.abs(a)<=85.05&&Math.abs(b)<=180;
const tr5=new Intl.DisplayNames(['tr'],{type:'region'}),en5=new Intl.DisplayNames(['en'],{type:'region'});
const loc5=p=>p.foreign?[p.d,/^[A-Z]{2}$/.test(p.cc)?(english?en5:tr5).of(p.cc):''].filter(Boolean).join(', '):[p.d,'İstanbul'].filter(Boolean).join(', ');
const fold5=s=>norm(String(s)).replace(/[^\p{L}\p{N}]+/gu,' ').trim();
const atlasN=atlasData.length,idx5=new Map(),memo5=new Map();
let cities5=[],land5=[],remote5=[],token5=0,last5=0,ctrl5=null,querying5=false;
function hash5(p){return p.foreign?'#geo/'+p.type+'/'+p.id+'/'+p.lat+'/'+p.lng+'/'+tol+'/'+encodeURIComponent(p.n.slice(0,92))+'/'+encodeURIComponent((p.d||'').slice(0,90))+'/'+(p.cc||''):'#'+(selected+1)+'-'+tol}
function shape5(poly,q){
 if(!poly||poly.length<4||poly.length>1200||poly.some(p=>!coord5(...p)))return null;
 const [[lat,lon]]=poly,[a,b]=poly.at(-1);if(a!==lat||b!==lon)return null;
 const pts=poly.map(([x,y])=>[(y-lon)*Math.cos(lat*rad)*111320,(x-lat)*111320]);
 const cross=([x,y],[a,b],[c,d])=>(a-x)*(d-y)-(b-y)*(c-x);
 const chain=points=>{const h=[];for(const p of points){while(h.length>1&&cross(h.at(-2),h.at(-1),p)<=0)h.pop();h.push(p)}h.pop();return h};
 const sorted=pts.slice().sort(([a,b],[x,y])=>a-x||b-y),h=chain(sorted).concat(chain(sorted.reverse()));if(h.length<3)return null;
 let area=Infinity,axis;
 for(let i=0;i<h.length;i++){
  const [x,y]=h[i],[a,b]=h[(i+1)%h.length],angle=Math.atan2(a-x,b-y),c=Math.cos(angle),s=Math.sin(angle);
  const u=h.map(([X,Y])=>X*s+Y*c),v=h.map(([X,Y])=>X*c-Y*s),cost=(Math.max(...u)-Math.min(...u))*(Math.max(...v)-Math.min(...v));
  if(cost<area){area=cost;axis=(angle/rad+180)%180}
 }
 if(area<6||area>1500000)return null;
 if(Math.abs(Optics.ax(axis-q))>45)axis=(axis+90)%180;
 const X=pts.map(p=>p[0]),Y=pts.map(p=>p[1]),x=(Math.max(...X)+Math.min(...X))/2,y=(Math.max(...Y)+Math.min(...Y))/2;
 const k=100/Math.max(Math.max(...X)-Math.min(...X),Math.max(...Y)-Math.min(...Y));
 return {axis,poly,outline:'M'+pts.map(([u,v])=>((u-x)*k).toFixed(2)+','+((y-v)*k).toFixed(2)).join(' ')+'Z'}
}
function add5(o){
 if(!coord5(o.lat,o.lng)||!['city','point','way','relation','node'].includes(o.type)||!Number.isSafeInteger(o.id))return -1;
 const old=idx5.get(dbKey(o));if(old!=null&&(!o.poly||!places[old].unknown))return old;
 const [x,y]=xy5(o.lat,o.lng),p={n:o.n||T('İsimsiz cami','Unnamed mosque'),type:o.type,id:o.id,tags:o.tags||{},lat:o.lat,lng:o.lng,d:o.d||'',cc:o.cc||'',foreign:true,featured:true,x,y,axis:null,outline:'',poly:null};
 calc(p);
 const shape=shape5(o.poly,p.q);
 if(shape)Object.assign(p,shape);
 p.unknown=!shape;p.city=o.city===true||['city','point'].includes(p.type);
 inputModel(p);
 p.words=fold5([p.n,p.d,loc5(p),p.id,...Object.entries(p.tags).filter(([s])=>s.includes('name')).map(a=>a[1])].join(' '));
 if(p.unknown){p.aux=true;p.axis=null;p.delta=null}
 const i=old??places.length;places[i]=p;idx5.set(dbKey(p),i);return i
}
function parse5(o,d='',cc=''){
 const g=o.geometry||o.members?.filter(m=>m.role==='outer'&&m.geometry).sort((a,b)=>b.geometry.length-a.geometry.length)[0]?.geometry;
 const poly=g?.filter(Boolean).map(pt=>[pt.lat,pt.lon]),lat=o.lat??o.center?.lat??(poly?.reduce((s,p)=>s+p[0],0)/poly?.length),lng=o.lon??o.center?.lon??(poly?.reduce((s,p)=>s+p[1],0)/poly?.length);
 const tags=o.tags||{};
 return {type:o.type,id:o.id,lat,lng,tags,n:tags['name:tr']||tags.name||tags['name:en'],d:tags['addr:city']||d,cc,poly}
}
function link5(){
 if(!location.hash.startsWith('#geo/'))return false;
 try{
  const [,type,id,x,y,t,n,d,cc]=location.hash.split('/');
  const i=add5({type,id:+id,lat:+x,lng:+y,n:decodeURIComponent(n),d:decodeURIComponent(d),cc:/^[A-Z]{2}$/.test(cc)?cc:''});
  if(i<0)return false;
  tol=+t>=1&&+t<=45?+t:tol;selected=i;return true
 }catch{return false}
}
function remember5(){
 const p=selectedPlace();if(!p?.foreign)return;
 const list=read('world5',[]).filter(o=>dbKey(o)!==dbKey(p)),keys=read('savedWorld5',[]);
 write('world5',[p,...list].filter((o,k)=>o.type==='point'&&o.id===0?keys.includes(dbKey(o)):k<30||keys.includes(dbKey(o))))
}
const bundled8=new Set(atlasData.map(dbKey));
function importGlobal8(list){
 for(const [city,cc,o] of list){
  const i=add5(parse5(o,city,cc));
  if(i>=0)bundled8.add(dbKey(places[i]))
 }
}
function init5(){
 places.forEach((p,i)=>idx5.set(dbKey(p),i));
 for(const o of read('world5',[]))add5(o);
 saved=[...new Set([...saved.filter(i=>i<atlasN),...read('savedWorld5',[]).map(k=>idx5.get(k)).filter(i=>i!=null)])];
 const json=s=>fetch(s+'.json').then(r=>r.json());
 json('cities').then(async list=>{
  const codes={},cities=[];
  // Yield to input and first paint while building the multilingual index.
  for(let i=0;i<list.length;i+=1500){
   cities.push(...list.slice(i,i+1500).map(row=>city6(row,codes)));
   if(i+1500<list.length)await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
  }
  cities5=cities;ready8();
  refresh6();
  if(!results.hidden&&!querying5&&$('#query').value)showResults();queuePaint()
 }).catch(()=>{refresh6(true);ready8()});
 json('land').then(a=>{land5=a.map(([l,t,r,b,d])=>[l,t,r,b,new Path2D(d)]);queuePaint()}).catch(()=>{});
 json('global').then(importGlobal8).catch(()=>{globalError8=true}).then(()=>{restore6();globalReady8=true;ready8();refresh6();updateInfo7();if(!results.hidden&&!querying5&&$('#query').value)showResults();else if(!results.hidden&&near6&&!querying5)nearList5(near6);cardUI();queuePaint()}).catch(()=>{});
}


function row5(o,i){return el('remote:'+i,`<i>${ic(o.type==='city'?'location':'world',19)}</i><span>${esc(o.n)}<small>${esc(loc5({...o,foreign:true}))}</small></span>`,'searchrow')}
function stop5(){if(querying5&&$('#near5')?.disabled)cardUI();token5++;ctrl5?.abort();querying5=false}
async function get5(url,signal,timeout=10000){
 const resp=await fetch(url,{signal:AbortSignal.any([signal,AbortSignal.timeout(timeout)]),headers:{Accept:'application/json'}});
 if(!resp.ok)throw Error(resp.status);return resp.json()
}
async function osm5(query,signal){
 let err;
 for(const server of ['overpass-api.de','overpass.private.coffee']){
  if(signal.aborted)break;
  try{const data=await get5('https://'+server+'/api/interpreter?data='+encodeURIComponent('[out:json][timeout:12];'+query+'out geom qt 65;'),signal,13500);if(!Array.isArray(data.elements)||data.remark&&!data.elements.length)throw Error('busy');data.elements.partial=!!data.remark;return data.elements}catch(e){err=e}
 }throw err
}
function task5(){stop5();ctrl5=new AbortController();querying5=true;return [token5,ctrl5.signal]}
async function lookup5(){
 const q=$('#query').value.trim().slice(0,180);if(!q)return;
 const [ticket,signal]=task5();cursor=-1;results.hidden=false;results.scrollTop=0;
 results.innerHTML=el('world:cancel',T('Dünya genelinde aranıyor · İptal','Searching worldwide · Cancel'),'wide5');
 try{
  const direct=q.match(/^(way|node|relation)[ /:#]+(\d+)$/i),key=q+english;
  let data=memo5.get(key);
  if(!data){
   if(direct){data=(await osm5(direct[1].toLowerCase()+'('+direct[2]+');',signal)).filter(o=>o.tags?.building==='mosque'||o.tags?.religion==='muslim'||o.tags?.amenity==='mosque').map(o=>parse5(o))}
   else{
    const due=Math.max(Date.now(),last5+1100);last5=due;
    await new Promise(r=>setTimeout(r,due-Date.now()));if(signal.aborted)return;
    const items=await get5('https://nominatim.openstreetmap.org/search?'+new URLSearchParams({q,format:'jsonv2',limit:8,addressdetails:1,namedetails:1,...(/mosque|camii?|masjid|جامع|مسجد|mescit|mosquée|mezquita/i.test(q)?{polygon_geojson:1}:{}),'accept-language':T('tr,en','en,tr')}),signal);
    data=items.filter(a=>a.osm_id&&coord5(+a.lat,+a.lon)).map(a=>({n:a.name||a.display_name.split(',')[0],d:[a.address?.city||a.address?.town||a.address?.province||a.address?.state,a.osm_type+' '+a.osm_id].filter(Boolean).join(' · '),cc:a.address?.country_code?.toUpperCase()||'',type:a.osm_type,id:a.osm_id,lat:+a.lat,lng:+a.lon,tags:a.namedetails||{},poly:a.category==='amenity'&&a.type==='place_of_worship'&&a.geojson?.type==='Polygon'&&/mosque|camii?|مسجد|جامع|masjid|mescit/i.test(a.name||'')?a.geojson.coordinates[0].map(([x,y])=>[y,x]):null,lookup:/mosque|camii?|mescit|masjid|مسجد|جامع|mezquita|mosquée/i.test(a.name||'')&&['amenity','building','historic'].includes(a.category)}))
   }
   if(memo5.size>45)memo5.clear();memo5.set(key,data)
  }
  if(token5!==ticket)return;remote5=data;
  results.innerHTML=`<div class="sectiontitle">OpenStreetMap · ${data.length}</div>`+remote5.map(row5).join('')+(!data.length?el('world:cancel',T('Eşleşme yok · Yerel sonuçlara dön','No matches · Back to local results'),'wide5'):'')
 }catch{if(ticket===token5)results.innerHTML=el('world:lookup',T('Servise ulaşılamadı · Tekrar dene','Service unavailable · Retry'),'wide5')+el('world:cancel',T('Yerel sonuçlar','Local results'),'wide5')}
 finally{if(ticket===token5)querying5=false}
}
async function around5(p,one=false){
 const [ticket,signal]=task5(),focus=selected;
 const at='(around:3000,'+p.lat+','+p.lng+')';
 const prompt=$('#near5');if(prompt){prompt.textContent=T('Aranıyor…','Searching…');prompt.disabled=true}
 try{
  const query=one?p.type+'('+p.id+');':'(nwr["building"="mosque"]'+at+';nwr["amenity"="place_of_worship"]["religion"="muslim"]'+at+';);';
  const rows=await osm5(query,signal);if(token5!==ticket||focus!==selected)return;
  const indexes=rows.filter(o=>o.tags?.building==='mosque'||o.tags?.religion==='muslim'||/mosque|camii?|مسجد|جامع|masjid|mescit/i.test(o.tags?.name||'')).map(o=>add5(parse5(o,p.city?p.n:p.d,p.cc))).filter(n=>n>=0);
  const n=indexes.length;
  toast(one?(places[focus].unknown?T('Bina izi bulunamadı','No building footprint'):T('Bina izi alındı','Footprint loaded')):n+T(' kayıt bulundu',' records found'));
  if(!one&&n)nearList5(p);
  remember5()
 }catch{if(ticket===token5)toast(T('Cami servisine ulaşılamadı.','Mosque service unavailable.'))}
 finally{if(ticket===token5){querying5=false;cardUI();paint()}}
}
function profile5(p){
 const retry=!p.city&&p.unknown&&p.type!=='node'&&(p.tags['name']?.match(/mosque|camii?|مسجد|جامع|masjid|mescit/i)||p.tags.building==='mosque');
 return `<div class="panel geo5"><div class="row cardtitle"><div><h1>${esc(p.type==='city'?name6(p):p.n)}</h1><div class="location">${ic('location',15)}${esc(loc5(p)||coords(p))}</div></div>${ib('closecard','x',T('Kapat','Close'),'icon',18)}</div><div class="geoNumbers"><span>${qLabel()}<b>${format(p.q)}</b></span><span>${T('Kabe’ye','To Kaaba')}<b>${p.km.toLocaleString(english?'en':'tr')} km</b></span></div><div class="flex cardactions"><button data-a="${retry?'world:shape':'world:list'}" id="near5" class="primary">${ic('search',16)}${retry?T('Yapı izini getir','Find footprint'):T('Yakındaki camiler','Nearby mosques')}</button>${ib('save','bookmark',T('Kaydet','Save'),'secondary'+(saved.includes(selected)?' saved':''),19,saved.includes(selected))}${ib('share','share',T('Paylaş','Share'),'secondary',19)}</div></div>`
}
document.addEventListener('click',e=>{
 const [a,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='remote'){
  const p=remote5[+id];if(!p)return;
  if(orbitUI.active)orbitUI.flip(false);
  const k=add5(p.lookup===false?{...p,type:'point',id:Math.round((p.lat+90)*1e5)*36000001+Math.round((p.lng+180)*1e5)}:p);if(k<0)return;moveTo(k);if(p.lookup&&places[k].unknown)around5(places[k],true)
 }
 if(a!=='world')return;
 if(id==='lookup')lookup5();if(id==='cancel')showResults();
 if(id==='list')nearList5(selectedPlace());
 if(id==='shape'){results.hidden=true;around5(selectedPlace(),true)}
});


const background5=document.createElement('canvas'),retry5=document.createElement('button');
background5.id='backup5';map.prepend(background5);retry5.id='retry5';retry5.hidden=true;map.after(retry5);
let delay5=0,save5='';
function backup5(){
 const k=[W,H,cx,cy,S,dark,english,cities5.length,land5.length,layers.labels].join('|');if(k===save5)return;
 save5=k;
 background5.width=W;background5.height=H;
 const ctx=background5.getContext('2d');
 ctx.fillStyle=dark?'#303844':'#d8e5ec';ctx.fillRect(0,0,W,H);
 ctx.save();ctx.translate(screenX-cx*S,screenY-cy*S);ctx.scale(S,S);
 ctx.fillStyle=dark?'#464648':'#eeede9';
 for(const [x,y,r,b,path] of land5)if(x<=cx+screenX/S&&r>=cx-screenX/S&&y<=cy+screenY/S&&b>=cy-screenY/S)ctx.fill(path);
 ctx.restore();ctx.strokeStyle=dark?'#ffffff13':'#65677920';ctx.beginPath();
 for(let x=(screenX-cx*S)%100;x<W;x+=100){ctx.moveTo(x,0);ctx.lineTo(x,H)}
 for(let y=(screenY-cy*S)%100;y<H;y+=100){ctx.moveTo(0,y);ctx.lineTo(W,y)}
 ctx.stroke();
 if(layers.labels){
  ctx.fillStyle=dark?'#dedee1':'#64636b';ctx.font='500 13px Inter';const drawn=[];
  for(const p of cities5){
   if(Math.abs(p.x-cx)*S>screenX||Math.abs(p.y-cy)*S>screenY)continue;
   const [x,y]=position(p.x,p.y);
   if(drawn.every(([a,b])=>Math.abs(x-a)>113||Math.abs(y-b)>30)){ctx.fillText(name6(p),x,y);drawn.push([x,y])}if(drawn.length>70)break
  }
 }
}
function tiles5(){
 if(!$('#esri5'))$('#attribution').insertAdjacentHTML('afterbegin','<span id="esri5">Esri World Imagery · </span>');
 $('#esri5').hidden=!featureState.satellite;
 const z=Math.min(18,Math.max(2,Math.round(14+Math.log2(S/256)))),factor=2**(z-14),step=S/factor;
 let live=new Set();
 const local=!featureState.satellite&&S>140&&cx-screenX/S>=0&&cx+screenX/S<=10&&cy-screenY/S>=-2&&cy+screenY/S<=8;
 const n=local?1:factor,w=local?S:step,startX=(cx+(local?0:9506))*n,startY=(cy+(local?0:6138))*n;
 if(!local){clearTimeout(delay5);delay5=setTimeout(backup5,65);if(!save5||Math.hypot(cx-(background5.center5??cx),cy-(background5.y5??cy))*S>W/2||!background5.width)backup5();background5.center5=cx;background5.y5=cy}
 function update(){
  retry5.hidden=![...cache.values()].some(i=>i.dataset.fail);
  retry5.textContent=T('Kısmi harita · Yenile','Partial map · Retry')
 }
 for(let x=Math.floor(startX-screenX/w);x<startX+screenX/w;x++)for(let y=Math.floor(startY-screenY/w);y<startY+screenY/w;y++){
  if(!local&&(y<0||y>=2**z))continue;
  const k=featureState.satellite?'https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/'+z+'/'+y+'/'+((x+2**z)%2**z):local?(dark?'night/':'atlas/')+x+y+'.webp':`https://tile.openstreetmap.org/${z}/${(x+2**z)%2**z}/${y}.png`;
  live.add(k);let img=cache.get(k);
  if(!img){
   img=new Image();img.alt='';img.decoding='async';img.draggable=false;img.className=local?'':'osm5';img.style.opacity='0';
   img.fetchPriority=Math.abs(x+.5-startX)<1.25&&Math.abs(y+.5-startY)<1.25?'high':'auto';
   img.onload=()=>{img.style.opacity='1';delete img.dataset.fail;clearTimeout(img.wait5);update()};
   img.onerror=()=>{if(!img.isConnected)return;img.dataset.fail='1';backup5();update()};
   img.wait5=setTimeout(()=>{if(img.isConnected&&!img.complete)img.onerror()},9000);
   if(local)img.src=k;else img.kick5=setTimeout(()=>{if(img.isConnected)img.src=k},100);cache.set(k,img);grid.append(img)
  }
  const l=screenX+(x-startX)*w,t=screenY+(y-startY)*w;
  Object.assign(img.style,{left:Math.round(l)+'px',top:Math.round(t)+'px',width:Math.round(l+w)-Math.round(l)+'px',height:Math.round(t+w)-Math.round(t)+'px'})
 }
 cache.forEach((img,k)=>{if(!live.has(k)){clearTimeout(img.wait5);clearTimeout(img.kick5);img.remove();cache.delete(k)}});update()
}
retry5.onclick=()=>{cache.forEach((im,k)=>{if(im.dataset.fail){im.remove();cache.delete(k)}});paint()};

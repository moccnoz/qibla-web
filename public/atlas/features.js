
paths.tools='M4 4h6v6H4zM14 4h6v6h-6zM4 14h6v6H4zM14 17h6m-3-3v6';
const featureState={heat:false,satellite:false};
function inFrame(all=true){
 const base=[];
 pins28.each(places,cx,cy,W/(2*S),H/(2*S),p=>{if(!p.city&&!p.duplicate20&&Math.abs(p.x-cx)*S<W/2&&Math.abs(p.y-cy)*S<H/2)base.push(p)});
 return all?Turkey20.frame(base):base
}
function tools5(){return Tools87.open()}
function entries87(){
 return [
  ['center33','layers','Tarama merkezi','Scan center'],['trust33','analysis','Kanıt düzeyi','Evidence level'],
  ['nearest67','route67',Routes67.nearest(),Routes67.nearest()],['geo','center','Konumum','My location'],['satellite','layers','Uydu görünümü','Satellite view'],['heat','angle','Sapma yoğunluğu','Deviation map'],['compass','compass','Canlı pusula','Live compass'],
  ['malls30','building','AVM mescitleri','Mall prayer rooms'],['turkey20','map','Türkiye envanteri','Türkiye inventory'],['totals','world','Cami sayıları','Mosque counts'],['compare','compare','Çevre karşılaştır','Compare areas'],['history','building','Tarihsel analiz','History'],['leader','analysis','Şehir sıralaması','City rankings'],['lab','scan','İstatistikler','Insights'],
  ['photos28','photo','İç ve dış görseller','Interior & exterior'],['radar','scan','Küresel tarama','Global scan'],['vision10','photo','Görüntü analizi','Image analysis'],['classic','map','Tüm araçlar','All tools'],['export','share','Rapor ve paylaşım','Reports & sharing']
 ];
}
async function areaExport(ext){
 if(!await Turkey20.start()){toast(T('Dizin yüklenemedi','Index unavailable'));return}
 const list=inFrame();if(!list.length){toast(T('Görünür kayıt yok.','No visible records.'));return}
 const rows=list.map(p=>({id:dbKey(p),name:p.n,location:loc5(p),lat:p.lat,lon:p.lng,qibla:p.q,axis:p.aux?null:Optics.wrap(p.q+sign(p)),deviation:p.aux?null:p.delta,tolerance:tol,rows:p.unknown?'unknown':resultFor(p).kind,source:Turkey20.provenance(p)}));
 const csv=s=>{let v=String(s??'');if(typeof s==='string'&&/^\s*[=+\-@\t\r]/.test(v))v="'"+v;return '"'+v.replaceAll('"','""')+'"'};
 const body=ext==='CSV'?'\uFEFF'+[Object.keys(rows[0]),...rows.map(Object.values)].map(r=>r.map(csv).join(',')).join('\r\n'):JSON.stringify({type:'FeatureCollection',features:rows.map((properties,i)=>({type:'Feature',properties,geometry:list[i].poly?.length>=4?{type:'Polygon',coordinates:[list[i].poly.map(([y,x])=>[x,y])]}:{type:'Point',coordinates:[properties.lon,properties.lat]}}))});
 const a=document.createElement('a');a.download='qible.'+ext.toLowerCase();a.href=URL.createObjectURL(new Blob([body],{type:ext==='CSV'?'text/csv':'application/geo+json'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function heat5(){
 let pane=$('#heat5');
 if(!pane){pane=document.createElement('canvas');pane.id='heat5';grid.after(pane)}
 pane.hidden=!featureState.heat;
 if(pane.hidden)return;
 if(pane.width!==W||pane.height!==H){pane.width=W;pane.height=H}
 const ctx=pane.getContext('2d');ctx.clearRect(0,0,W,H);
 for(const p of inFrame(false).filter(p=>!p.aux&&p.delta>tol)){
  const [x,y]=position(p.x,p.y),r=Math.max(24,Math.min(86,S*.17));
  const g=ctx.createRadialGradient(x,y,0,x,y,r);g.addColorStop(0,`rgba(253,75,36,${Math.min(.65,.25+p.delta/100)})`);g.addColorStop(1,'rgba(248,93,29,0)');ctx.fillStyle=g;ctx.fillRect(x-r,y-r,2*r,2*r)
 }
}
document.addEventListener('click',e=>{
 const [a,k]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='tools5')return tools5();
 if(a==='cut5'){dlg.close();orbitUI.flip(true,true);return}
 if(a!=='feature')return;
 if(k!=='CSV'&&k!=='GeoJSON')Tools87.leave();
 if(k==='nearest67')return Routes67.open(true);
 if(k==='center33')return Center33.scans();
 if(k==='add33')return Center33.form('new');
 if(k==='reports33')return Center33.reports();
 if(k==='trust33')return Center33.trust();
 if(k==='malls30')return Malls30.show();
 if(k==='turkey20')return Turkey20.open(null,'');
 if(k==='photos28')return gallery28();
 if(k==='radar')return radar12.show();
 if(k==='vision10')return inspection10.show('ist');
 if(k==='leader')return showBoard8();
 if(k==='export')return showReport8();
 if(k==='compass')return compass7(true);
 if(['history','lab','proof'].includes(k))return openInfo7(k);
 if(k==='totals')return openModal('compare');
 if(k==='compare')return compare6();
 if(k==='CSV'||k==='GeoJSON')return areaExport(k);
 dlg.close();
 if(k in featureState){
  featureState[k]=!featureState[k];map.classList.toggle('sat5',featureState.satellite);
  if(orbitUI.active)orbitUI.flip(false);
  if(k==='heat'&&featureState.heat)toast(T('Turuncu alanlar toleransı aşan bina eksenlerini gösterir.','Orange marks building axes beyond tolerance.'));
  paint();return
 }
 if(k==='geo')return Location76.mapRequest();
 const p=selectedPlace();
 const params=new URLSearchParams({tool:k,lat:p.lat.toFixed(6),lon:p.lng.toFixed(6),lang:T('tr','en'),tol});
 location.assign('tools/?'+params)
});
async function gallery28(){
 hideMenus();modal='photos28';dlg.classList.remove('review');
 dlg.innerHTML=`<div class="dialogbody gallery28"><div class="row"><h2>${T('İç ve dış görseller','Interior & exterior')}</h2>${ib('close','x',T('Kapat','Close'))}</div><div id="shelf28" aria-live="polite">${T('Görseller alınıyor…','Loading images…')}</div></div>`;
 if(!dlg.open)dlg.showModal();
 dlg.scrollTop=0;
 const host=$('#shelf28');
 try{
  const offline=true,db=await (await fetch('photos29.json')).json();
  const data=db.data.map(m=>{
   const valid=k=>m[k].filter(o=>o.key===m.key&&o.kind===k&&Discovery12.safe(o));
   return {...m,interior:valid('interior'),exterior:valid('exterior')}
  });
  if(typeof Photos54!=='undefined'){
   try{
    const seed=await Photos54.snapshot();
    const joined=Photos54.combine({data},seed);Photos54.remember(joined);
    data.splice(0,data.length,...joined)
   }catch{}
  }
  const partial=!!db.partial;
  const stats=k=>data.filter(m=>m[k].length).length;
  const pairs=data.filter(m=>m.interior.length&&m.exterior.length);
  const label=k=>k==='interior'?T('İç mekan','Interior'):T('Dış cephe','Exterior');
  const card=(m,k)=>{
   const images=m[k];
   if(!images.length)return `<div><b>${label(k)}</b><span>${m.failed?T('Tarama eksik','Incomplete scan'):T('Aday bulunamadı','No candidate')}</span></div>`;
   return `<div><b>${label(k)} · ${images.length}</b>`+images.map((o,i)=>`<a href="${esc(o.url)}" target="_blank" rel="noopener noreferrer" title="${esc(o.title)}">${i===0?`<img src="${esc(o.img)}" loading="lazy" decoding="async" referrerpolicy="no-referrer" alt="${esc(o.title)}">`:''}${esc(o.by)} · ${esc(o.license)} ↗</a>`).join('')+'</div>'
  };
  host.innerHTML=`<p>Wikimedia Commons · ${data.length} ${T('cami','mosques')} · ${esc(db.date)} · ${offline?T('Kayıtlı kopya','Snapshot'):T('Tarama günlüğü','Scan log')}</p>
  <div class="counts28">${[[stats('interior'),label('interior')],[stats('exterior'),label('exterior')],[pairs.length,T('Her ikisi','Both')]].map(([v,k])=>`<div><strong>${v}</strong>${k}</div>`).join('')}</div>
  <p>${T('Görseller inceleme bekliyor. Kıble ve saf ölçümleri bu adaylardan etkilenmez.','Pending review. These candidates do not affect bearings.')}</p>
  ${typeof Photos54==='undefined'?'':'<button class="act33" data-a="v33:photos54">'+Photos54.title()+' ↗</button>'}
  <input id="lookup29" type="search" aria-label="${T('Görsellerde ara','Find photos')}" placeholder="${T('Cami veya şehir ara','Mosque or city')}">
  ${partial?'<p>'+T('Son taramada bazı kaynaklara ulaşılamadı.','Some sources were unavailable during the last scan.')+'</p>':''}
  <div class="filters32" role="group" aria-label="${T('Görsel kapsamı','Image coverage')}">${[T('Tümü','All'),T('İkisi de','Both'),T('Tek tür','One type'),T('Eksik tarama','Partial scan')].map((title,i)=>`<button type="button" aria-pressed="${i===0}">${title}</button>`).join('')}</div>
  <div id="list29"></div><button class="more32" hidden>${T('Devamını göster','Show more')}</button>`;
  const list=host.querySelector('#list29'),input=host.querySelector('input');
  const both=new Set(pairs),ordered=[...pairs,...data.filter(m=>!both.has(m))];
  const filters=[...host.querySelectorAll('.filters32 button')],more=host.querySelector('.more32');
  let mode=0,limit=20;
  const render=()=>{
   const q=normalize6(input.value),subset=ordered.filter(m=>(!mode||(mode===1?both.has(m):mode===2?!!m.interior.length!==!!m.exterior.length:!!m.failed))&&(!q||normalize6(m.city+' '+m.name).includes(q)));
   more.hidden=subset.length<=limit;
   list.innerHTML=subset.length?`${subset.slice(0,limit).map((m,i)=>`<details ${i?'':'open'}><summary>${esc(m.name)}<small>${esc(m.city)}${m.failed?T(' · Kısmi tarama',' · Partial scan'):''}</small></summary><div class="pair28">${card(m,'interior')+card(m,'exterior')}</div></details>`).join('')}`:T('Eşleşme yok','No matches')
  };
  filters.forEach((button,i)=>button.onclick=()=>{
   mode=i;filters.forEach((b,j)=>b.setAttribute('aria-pressed',String(i===j)));limit=20;render()
  });
  input.oninput=()=>{limit=20;render()};
  more.onclick=()=>{
   const open=[...list.querySelectorAll('details')].map(d=>d.open),first=limit;
   limit+=20;render();
   const rows=list.querySelectorAll('details');
   open.forEach((v,i)=>{rows[i].open=v});
   rows[first]?.querySelector('summary').focus({preventScroll:true})
  };
  render()
 }catch{host.textContent=T('Tarama verileri yüklenemedi.','Scan data unavailable.')}
}
async function readPhotos54(){return {...await (await fetch('photos29.json')).json(),offline:true}}
const Tools87=(()=>{
 const copy={
  province:['İller','Provinces','Provinzen','Provinces','省份','省份','주'],
  country:['Ülkeler','Countries','Länder','Pays','国家','國家','국가'],
  city:['Dünya şehirleri','World cities','Städte','Villes','城市','城市','세계 도시'],
  total:['Toplam kayıt','Total records','Einträge','Total','总记录','總記錄','전체 기록'],
  m:['Cami','Mosques','Moscheen','Mosquées','清真寺','清真寺','모스크'],
  r:['Mescit','Prayer rooms','Gebetsräume','Salles de prière','祈祷室','祈禱室','기도실'],
  gps:['İlimi bul','Locate me','Mein Standort','Me localiser','定位','定位','내 위치'],
  compare:['İlleri karşılaştır','Compare provinces','Provinzen vergleichen','Comparer les provinces','比较省份','比較省份','주 비교'],
  list:['Ülke envanteri','Country inventory','Länderverzeichnis','Pays et territoires','国家名录','國家名錄','국가 목록'],
  tr:['Türkiye envanteri','Türkiye inventory','Türkei','Turquie','土耳其','土耳其','튀르키예'],
  more:['Diğer araçlar','More tools','Weitere Tools','Autres outils','更多工具','更多工具','도구 더보기'],
  rate:['100 bin kişide','Per 100k people','Je 100.000','Pour 100 000 hab.','每10万人','每10萬人','10만 명당'],
  pop:['Nüfus','Population','Bevölkerung','Population','人口','人口','인구'],
  search:['Ara','Search','Suche','Rechercher','搜索','搜尋','검색'],
  map:['Harita merkezi','Map center','Kartenmitte','Centre de la carte','地图中心','地圖中心','지도 중심'],
  detail:['Kaynaklar ve ayrıntılı analiz','Sources & detailed analysis','Quellen und Analyse','Sources et analyse','来源和分析','來源與分析','자료 및 분석'],
  source:['Konumum','My location','Mein Standort','Ma position','我的位置','我的位置','내 위치']
 };
 const tr=k=>copy[k][['tr','en','de','fr','zh-Hans','zh-Hant','ko'].indexOf(Locale52.current)]||copy[k][1];
 const fmt=n=>Number.isFinite(n)?n.toLocaleString(Locale52.current,{maximumFractionDigits:2}):'—';
 const btn=(key,body,cls='')=>el('hub87:'+key,body,cls);


 const provinces=()=>Totals19.entries('provinces');
 const countNote=()=>T('16 Kasım 2026 · Diyanet cami listesi','16 Nov 2026 · Diyanet mosque list');
 function summary(id){
  const o=Totals19.registry137(id||'TR');
  if(!o)return '';
  return '<div class="counts87"><div><small>'+countNote()+'</small><strong>'+fmt(o.total)+'</strong></div></div>'
 }
 function breakdown137(id){
  const o=Totals19.registry137(id),a=o.refs[1],extra=a.total-o.total;
  const pair=(title,n)=>'<div class="line137"><span>'+title+'</span><b>'+fmt(n)+'</b></div>';
  return '<section class="split137"><h3>'+T('Qible sınıflandırması','Qible classification')+'</h3>'+
   pair(T('Cami olarak sınıflandırılan','Classified as mosques'),a.m)+pair(T('Mescit olarak sınıflandırılan','Classified as prayer rooms'),a.r)+
   pair(T('Envanter toplamı','Inventory total'),a.total)+
   '<p>'+T('Ad ve işletme bilgilerine göre ayrım.','Based on names and venue data.')+' '+(extra?fmt(o.total)+' + '+fmt(extra)+T(' ek mescit kaydı.',' extra prayer room entries.'):'')+'</p>'+
   '<details><summary>'+T('Harita kayıtları','Map records')+' · '+fmt(o.mapped)+'</summary>'+
   pair(T('Ham konum','Raw points'),o.rawMap)+pair(T('Birlikte sayılan ek kayıt','Grouped entries'),o.rawMap-o.mapped)+pair(T('Gruplama sonrası','After grouping'),o.mapped)+
   '<p>'+T('Konumlar liste toplamına eklenmez.','Map points are not added to the list.')+'</p></details></section>'
 }
 function inventory(id){
  return '<div class="nav87">'+btn('home',T('Araçlar','Tools'))+btn('provinces',tr('compare'))+btn('countries',tr('list'))+'</div><div class="tr87">'+summary(id)+'<p>'+countNote()+'</p></div>'
 }
 function inside(x,y,ring){
  let hit=false;
  for(let i=0,j=ring.length-1;i<ring.length;j=i++){
   const [a,b]=ring[i],[c,d]=ring[j];
   if((b>y)!==(d>y)&&x<(c-a)*(y-b)/(d-b)+a)hit=!hit
  }
  return hit
 }
 function province(p,outline){
  const x=p.lng*1e4,y=p.lat*1e4;
  for(const [name,polys] of Object.entries(outline))if(polys.some(([outer,...holes])=>inside(x,y,outer)&&!holes.some(r=>inside(x,y,r))))return name
 }
 const assets={};
 function load(key){
  return assets[key]??=fetch(key==='rank136'?'rank136.json':key==='global129'?'global129.json?v=129':key.endsWith('95')?key+'.json':key==='trCities'?'trCities88.json':key+'87.json',{signal:AbortSignal.timeout(9000)}).then(r=>{
   if(!r.ok)throw Error('Network');return r.json()
  }).catch(e=>{delete assets[key];throw e})
 }
 const center=()=>({lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180});
 function nearby(p,rows){
  let best=30000,item;
  for(const row of rows){
   if(Math.abs(row[2]-p.lat)>.3)continue;
   const d=metric6(p,{lat:row[2],lng:row[3]}).m;
   if(d<best){best=d;item=row}
  }
  return item
 }
 const labels={
  stats:['İstatistikler','Statistics','Statistik','Statistiques','统计','統計','통계'],
  vs:['Karşılaştır','Compare','Vergleichen','Comparer','比较','比較','비교'],
  layers:['Harita araçları','Map tools','Kartenwerkzeuge','Outils de carte','地图工具','地圖工具','지도 도구'],
  pro:['Gelişmiş araçlar','Advanced tools','Erweiterte Werkzeuge','Outils avancés','高级工具','進階工具','고급 도구'],
  back:['Geri','Back','Zurück','Retour','返回','返回','뒤로'],
  count:['Sayı','Count','Anzahl','Nombre','数量','數量','개수'],
  per:['Kayıt başına kişi','People per record','Menschen je Eintrag','Habitants par fiche','每条记录人口','每筆紀錄人口','기록당 인구'],
  add:['Yer ekle','Add place','Ort hinzufügen','Ajouter un lieu','添加地点','加入地點','장소 추가'],
  all:['Tümü','All','Alle','Tout','全部','全部','전체'],
  kinds:['Kayıt türü','Category','Kategorie','Catégorie','类型','類型','유형'],
  unit:['Ölçü','Measure','Maß','Mesure','指标','指標','단위']
 };
 Object.assign(copy,labels);
 const modes=['provinces','countries','cities'];
 const titleFor=k=>k==='cities'?T('Şehirler','Cities')+' · 5 km':tr(k==='countries'?'country':'province');
 const totalNote=()=>T('Qible sınıflandırması.','Qible classification.');
 const cityNote=()=>T('Şehir merkezinin 5 km çevresindeki OpenStreetMap kayıtları. Kapsam kısmi, aynı yer birden çok kez sayılabilir.','OpenStreetMap records within 5 km of each city center. Partial coverage, possibly including duplicates.');
 const metro=r=>({id:String(r[4]),name:r[0]+' · '+r[1],cc:r[1],total:r[5],kind:'city',by:'OpenStreetMap',y:r[2],x:r[3]});
 let seq=0,metros=[],scope='provinces',page='home',trail=[],area='',foreign=null,origin='',status='',pending=false;
 let choices={},sets={},last={},category='total',unit='count',editing=-1;
 const selectedScope=()=>foreign?'cities':area?'provinces':'countries';
 const leave=()=>{seq++;pending=false};
 dlg.addEventListener('close',()=>{if(!dlg.open)leave()});
 const tag=(s,cls='')=>'<span class="tag88 '+cls+'">'+esc(s)+'</span>';
 const activeBtn=(k,s,on)=>'<button type="button" data-a="hub87:'+k+'" aria-pressed="'+on+'">'+s+'</button>';
 function tabs(keys,cur,label,format,prefix=''){
  return '<div role="group" aria-label="'+esc(label)+'" class="toggle88">'+keys.map(k=>activeBtn(prefix+k,format(k),k===cur)).join('')+'</div>'
 }
 function show(title,html){
  modal='tools87';hideMenus();dlg.classList.remove('review','compare6');
  dlg.innerHTML='<div class="hub87 ui88"><header>'+(page==='home'?'':btn('back',tr('back'),'back87'))+'<h2>'+title+'</h2>'+ib('close','x',T('Kapat','Close'))+'</header>'+html+'</div>';
  if(!dlg.open)dlg.showModal();
  dlg.scrollTop=0
 }
 function navigate(next,s=scope){
  if(next!==page)trail.push({page,scope,scroll:dlg.scrollTop});
  page=next;scope=s;editing=-1;paintHub()
 }
 function back(){
  const prev=trail.pop()||{page:'home',scope:selectedScope()};
  page=prev.page;scope=prev.scope;editing=-1;paintHub();dlg.scrollTop=prev.scroll||0
 }
 function home(){
  const task=(key,i,t,d)=>btn(key,ic(i,21)+'<span>'+t+'<small>'+d+'</small></span>','line87');
  show(T('Araçlar','Tools'),'<section id="where87" aria-live="polite"></section><div class="tasks88">'+
   el('feature:nearest67',ic('route67',21)+'<span>'+Routes67.nearest()+'<small>'+T('Konumuma göre listele ve yol tarifi al','List by distance and get directions')+'</small></span>','line87')+
   Plus200.control()+UX120.link()+task('location','center',tr('source'),T('Haritada göster · Canlı kıble','Show on map · Live Qibla'))+
   task('stats','analysis',tr('stats'),T('İl, ülke ve şehir kayıtları','Provinces, countries and cities'))+
   task('rank','world',rankName(),T('Ülkeler, şehir merkezleri ve iller','Countries, city centers and provinces'))+
   task('world:old','world',globalName129(),T('En eski ve en büyük camiler','Oldest and largest mosques'))+
   task('vs','compare',tr('vs'),T('Sayı ve nüfusa oran','Counts and population ratios'))+
   Extend250.controls()+task('layers','layers',tr('layers'),T('Uydu, sapma ve AVM mescitleri','Satellite, deviations, mall prayer rooms'))+
   '</div>'+UX120.measure()+'<div class="shortcuts97">'+
    el('bookmarks',ic('bookmark',17)+T('Kaydedilenler','Saved'))+
    el('theme',ic(dark?'sun':'moon',17)+T('Tema','Theme'))+
    el('lang',ic('world',17)+T('Dil','Language'))+
    el('v33:guide',ic('help',17)+T('Yardım','Help'))+
   '</div>'+btn('pro',tr('pro'),'pro88'));
  locationBox()
 }
 function locationBox(){
  const box=dlg.querySelector('#where87');if(!box)return;
  const label=origin==='gps'?tr('source')+' · '+T('Cihaz','Device'):origin==='map'?tr('map'):T('Manuel seçim','Manual selection');
  const head=foreign?esc(foreign.name):area?esc(area):T('Türkiye geneli','All of Türkiye');
  box.innerHTML='<div class="loc87"><div><small>'+esc(origin?label:T('Bölge seçimi','Area'))+'</small>'+btn('choose',head+ic('down',16),'pick88')+'</div>'+
   btn('gps',ic('center',16)+(pending?Location76.locating():T('Konumumu bul','Locate me')),'gps87')+'</div>'+
   (foreign?'<div class="world87"><strong>'+fmt(foreign.total)+'</strong>'+T('Şehir merkezi · 5 km · Kısmi kayıt','City center · 5 km · Partial records')+'</div>':summary(area))+
   '<small>'+(esc(status)||(!foreign?T('Konum sayıları ayrı tutulur.','Location counts are separate.'):cityNote()))+'</small>';
  box.querySelector('.gps87').disabled=pending
 }
 async function cities(){
  if(!metros.length)metros=(await Promise.all([load('metros'),load('trCities')])).flat().map(metro);
  return metros
 }
 const prime=()=>{
  if(area)choices.provinces=area;
  const mode=selectedScope(),id=foreign?.id||area||'TR';
  if(sets[mode]&&sets[mode][0]!==id)sets[mode]=[id,...sets[mode].filter(x=>x!==id)].slice(0,sets[mode].length);
  if(foreign)choices.cities=foreign.id;
  choices.countries=foreign?.cc||'TR'
 };
 async function discover(source){
  const id=++seq;
  pending=true;status='';locationBox();
  try{
   const fix=source==='gps'?Location76.get()||await Location76.request():null;
   if(id!==seq)return;
   if(fix)Location76.save(fix);
   const p=fix||center();
   const name=p.lat>35.6&&p.lat<42.3&&p.lng>25.5&&p.lng<45?province(p,(await load('provinces')).outline):null;
   const row=name?null:nearby(p,await load('metros'));
   if(id!==seq)return;
   area=name||'';foreign=row?metro(row):null;origin=source;
   if(!name&&!row){origin='';status=T('Bölge belirlenemedi. Türkiye geneli gösteriliyor.','Area unavailable. Showing Türkiye.')}
   else if(row)status=T('Yakın şehir merkezine uzaklık ','Distance to nearby city center ')+range6(metric6(p,{lat:row[2],lng:row[3]}).m);
   last={};prime()
  }catch(e){
   if(id===seq)status=e?.code?Location76.error(e):T('Bölge yüklenemedi. Listeden seçebilirsin.','Area unavailable. Select manually.')
  }finally{
   if(id===seq){pending=false;locationBox()}
  }
 }
 function misc(){
  const loc=page==='location',map=page==='layers';
  const groups=loc?[[tr('source'),['geo','nearest67','compass']]]:map?
   [[tr('layers'),['satellite','heat','malls30','compare']],[T('Katkılar','Contributions'),['add33','reports33']]]:
   [[T('Analiz ve kanıt','Analysis & evidence'),['trust33','leader','history','lab','photos28','vision10']],
    [T('Veri denetimi','Data audit'),['center33','radar']],[T('Dışa aktar','Export'),['export','CSV','GeoJSON']]];
  const names={geo:T('Konumumu haritada göster','Show me on the map'),compass:T('Canlı kıble','Live Qibla'),compare:T('Çevrede kıble uyumu','Local Qibla alignment'),leader:T('Şehirlerde kıble uyumu','City Qibla alignment'),lab:T('Yön istatistikleri','Direction statistics')};
  const extra=entries87();
  const render=k=>{
   const [,i,a,b]=extra.find(e=>e[0]===k)||[k,'share',k,k];
   return el('feature:'+k,ic(i,19)+'<span>'+(names[k]||T(a,b))+(featureState[k]?' ✓':'')+'</span>','line87')
  };
  show(loc?tr('source'):map?tr('layers'):tr('pro'),(loc?'<section id="where87" aria-live="polite"></section>':'')+groups.filter(([,keys])=>keys.some(k=>extra.some(e=>e[0]===k))).map(([name,keys],i)=>
   '<div class="tasks88">'+(!i&&(loc||map)?'':'<h3>'+name+'</h3>')+keys.filter(k=>extra.some(e=>e[0]===k)||k==='CSV'||k==='GeoJSON').map(render).join('')+
   (!i&&map?btn('return',ic('mosque',19)+T('Seçili camiye dön','Recenter on selected mosque'),'line87'):'')+
   (!i&&loc?btn('map',ic('map',19)+tr('map'),'line87'):'')+
   (!i&&!map&&!loc?btn('tables',ic('analysis',19)+T('Kaynak tabloları ve CSV','Source tables and CSV'),'line87')+btn('raw',ic('map',19)+T('Türkiye harita kayıtlarını incele','Inspect Türkiye map records'),'line87'):'')+'</div>').join(''));
  if(loc)locationBox()
 }
 // Use one source per metric, never impute a split or add catalogues together.
 function record(o,k){
  if(o.atlas&&o[k]==null){
   const a=o.refs.find(r=>!r.held&&r[k]!=null);
   if(a)return {...o,...a,alternate:true,local:a.kind==='local',estimate:a.kind==='estimate'}
  }
  return o
 }
 function measure(o,k,u){
  const a=record(o,k),n=a[k];
  if(u==='pop')return a.pop??null;
  if(n==null||a.local&&u!=='count')return null;
  if(u==='rate')return a.pop?n*100000/a.pop:null;
  if(u==='per')return n&&a.pop?a.pop/n:null;
  return n
 }
 function pretty(o,k,u){
  const n=measure(o,k,u),a=record(o,k);
  if(n==null)return '—';
  const flag=u==='pop'?'':a.local?'≥ ':a.estimate?'≈ ':'';
  return flag+(n>0&&n<.01?'&lt; '+fmt(.01):fmt(n))
 }
 function comparable(rows,k,u){
  if(rows.length<2||rows.some(o=>measure(o,k,u)==null))return false;
  if(u==='pop')return true;
  const a=rows.map(o=>record(o,k));
  return a.every(o=>!o.local&&!o.estimate&&o.kind===a[0].kind&&o.by===a[0].by&&o.date===a[0].date)
 }
 const placesFor=()=>scope==='cities'?metros:scope==='provinces'?provinces():Totals19.entries('atlas');
 const title=()=>page==='vs'?tr('vs'):page==='manual'?T('Yer seç','Select a place'):tr('stats');
 const kinds=k=>k==='total'?tr('all'):tr(k);
 function coverage(o){
  if(o.kind==='inventory')return tag(T('Qible sınıflandırması','Qible classification'),'bank88');
  if(o.kind==='missing'||o.total==null&&o.m==null&&o.r==null)return tag(T('Veri bekleniyor','Awaiting data'));
  if(o.local)return tag(T('Yerel kayıt · Toplam bilinmiyor','Local record · Total unknown'),'partial88');
  if(o.kind==='city'||['directory','osm','missingRooms'].includes(o.kind))return tag(T('Kısmi veri','Partial data'),'partial88');
  return tag(Totals19.description(o)||T('Kaynak kaydı','Source record'),'partial88')
 }
 const src=o=>[o.by,o.date].filter(Boolean).join(' · ');
 const sourceLink=(url,title)=>/^https?:\/\//.test(url||'')?'<a href="'+esc(url)+'" target="_blank" rel="noreferrer">'+esc(title)+'</a>':esc(title);
 function info(o,k,u){
  const a=record(o,k);
  if(a[k]==null&&u!=='pop')return tag(T('Veri bekleniyor','Awaiting data'));
  if(u==='pop')return tag(tr('pop')+' · 2025','bank88');
  return coverage(a)+'<small>'+esc([a.alternate?T('Alternatif kaynak','Alternate source'):'',src(a)].filter(Boolean).join(' · '))+'</small>'
 }
 function details(rows,k,u){
  const body=rows.map(o=>{
   const a=record(o,k);
   const refs=(o.refs||[o]).filter(x=>!x.held);
   return '<section><h3>'+esc(o.name)+'</h3>'+
    (o.kind==='city'?'<p>'+cityNote()+'</p><p>'+o.y+', '+o.x+' · © OpenStreetMap contributors</p>':
    refs.map(r=>'<p>'+sourceLink(r.url,src(r))+' · '+esc(Totals19.description(r)||r.kind)+'<br>'+
     (r.kind==='list137'?tr('total')+' '+fmt(r.total):[tr('total')+' '+fmt(r.total),tr('m')+' '+fmt(r.m),tr('r')+' '+fmt(r.r)].join(' · '))+(r.scope?'<br>'+esc(T(...r.scope)):'')+'</p>').join('')+
    '<p>'+sourceLink(o.popUrl,tr('pop')+' · 2025')+' · '+fmt(o.pop)+'</p>'+
    ((u==='rate'||u==='per')&&measure(o,k,u)!=null?'<p>'+(u==='rate'?fmt(a[k])+' × '+fmt(100000)+' ÷ '+fmt(o.pop):fmt(o.pop)+' ÷ '+fmt(a[k]))+' = '+pretty(o,k,u)+'</p>':''))+'</section>'
  }).join('');
  return '<details class="sources88"><summary>'+tr('detail')+'</summary>'+body+'</details>'
 }
 const keyName=k=>k==='total'?tr('total'):tr(k);
 function searchText(o){
  return Places18.fold([o.name,o.id,scope==='countries'?en5.of(o.id)+' '+tr5.of(o.id)+' '+({US:'abd usa amerika',GB:'ingiltere uk',AE:'bae uae',TR:'turkey'}[o.id]||''):o.cc||''].join(' '))
 }
 const getById=(list,id)=>list.find(o=>o.id===id);
 function primary(list){
  return getById(list,choices[scope])||getById(list,scope==='countries'?'TR':scope==='cities'?foreign?.id||'745044':area||'İstanbul')||list[0]
 }
 function defaults(list){
  const first=primary(list),key=scope==='countries'?(first.id==='TR'?'DE':'TR'):scope==='cities'?(first.id==='2988507'?'745044':'2988507'):(first.id==='Ankara'?'İstanbul':'Ankara');
  const b=getById(list,key);
  return [first.id,(b&&b.id!==first.id?b:list.find(o=>o!==first)).id]
 }
 function pickButton(o,i=-2){
  return btn('pick:'+i,esc(o.name)+ic('down',16),'pick88')
 }
 const rankName=()=>T('Cami sıralaması','Mosque rankings');
 const mapName=()=>T('Haritadan seç','Select on map');
 const rankLink=()=>btn('rank',ic('analysis',18)+rankName(),'plain88');
 const cityLink=()=>btn('pair95',ic('compare',18)+T('İstanbul ve Paris’i karşılaştır','Compare Istanbul and Paris'),'plain88');
 let centers95,rankState95=null;
 function map95(list,exclude){
  const host=dlg.querySelector('.map95');
  if(!host)return;
  const names=new Map(list.filter(o=>!exclude.includes(o.id)).map(o=>[o.id,o.name]));
  const active=page==='vs'?sets[scope][editing]:primary(list).id;
  load('countries95').then(paths=>{
   if(!host.isConnected)return;
   const svg=Object.entries(paths).map(([code,d])=>{
    const name=names.get(code);
    return '<path d="'+esc(d)+'" '+(name?'data-a="hub87:set:'+code+'" role="button" aria-label="'+esc(name)+'" aria-pressed="'+(code===active)+'"':'')+'><title>'+esc(name||'')+'</title></path>'
   }).join('');
   host.innerHTML='<div class="zoom95"><b>'+mapName()+'</b><button type="button" aria-label="'+T('Uzaklaştır','Zoom out')+'">−</button><button type="button" aria-label="'+T('Yakınlaştır','Zoom in')+'">+</button></div>'+
    '<div class="globe95"><svg viewBox="0 0 1800 730" fill-rule="evenodd" aria-label="'+mapName()+'">'+svg+'</svg></div>'+
    '<small>Natural Earth · '+T('Küçük ülkeler için yakınlaştır veya listeden seç.','Zoom in or use the list for small countries.')+'</small>';
   const box=host.querySelector('.globe95'),world=box.firstElementChild,buttons=host.querySelectorAll('button');
   let zoom=1;
   buttons[0].disabled=true;
   buttons.forEach((b,i)=>b.onclick=()=>{
    const x=(box.scrollLeft+box.clientWidth/2)/box.scrollWidth,y=(box.scrollTop+box.clientHeight/2)/box.scrollHeight;
    zoom*=i?2:.5;world.style.width=zoom*100+'%';
    box.scrollLeft=x*box.scrollWidth-box.clientWidth/2;box.scrollTop=y*box.scrollHeight-box.clientHeight/2;
    buttons[0].disabled=zoom===1;buttons[1].disabled=zoom===8
   });
   // Desktop drag pans a zoomed map without selecting the country on release.
   let drag=null,moved=false;
   box.onpointerdown=e=>{
    moved=false;
    if(e.pointerType==='mouse'&&zoom>1&&e.button===0)drag={x:e.clientX,y:e.clientY,l:box.scrollLeft,t:box.scrollTop}
   };
   box.onpointermove=e=>{
    if(!drag||!e.buttons)return;
    const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
    if(!moved&&Math.hypot(dx,dy)<5)return;
    if(!moved)box.setPointerCapture(e.pointerId);
    moved=true;box.scrollLeft=drag.l-dx;box.scrollTop=drag.t-dy
   };
   box.onpointerup=box.onpointercancel=()=>{drag=null};
   box.addEventListener('click',e=>{if(moved)e.stopPropagation()},true);
   const label=host.querySelector('b');
   world.onpointerover=e=>{label.textContent=e.target.getAttribute('aria-label')||mapName()};
   world.onpointerleave=()=>{label.textContent=mapName()}
  }).catch(()=>{if(host.isConnected)host.textContent=T('Harita yüklenemedi. Listeden seçebilirsin.','Map unavailable. Use the list.')})
 }
 // Worldwide lists are independent of the selected country and of count rankings.
 const globalName129=()=>T('Dünya camileri','World mosques');
 const mode129=m=>({
  old:T('En eskiler','Oldest'),area:T('En büyükler','Largest'),
  foot:T('Bina izi','Footprint'),total:T('Cami alanı','Mosque area'),site:T('Yerleşke','Grounds'),hall:T('Ana salon','Main hall')
 })[m];
 function entry129(){
  return '<section class="entry129"><strong>'+ic('world',17)+globalName129()+'</strong><div>'+
   ['old','total'].map(m=>btn('world:'+m,mode129(m==='old'?'old':'area')+ic('next',14))).join('')+'</div></section>'
 }
 let country136='',province136='',auto136=false;
 function map136(r){
  const [cc,,lat,lng,key]=r.geo,type=({w:'way',r:'relation',n:'node',e:'eren',p:'point'})[key[0]];
  const n=r.name[Locale52.current==='tr'?0:1],id=Number(key.slice(1));
  const obj={type,id,n,cc,lat,lng,d:r.location[Locale52.current==='tr'?0:1].split(',')[0]};
  if(type==='point'){
   if(r.name[0]==='Buhara İlk Cuma Camii')obj.n+=' · '+T('Yaklaşık bölge','Approximate area');
  }else if(type!=='eren')obj.tags={name:n,amenity:'place_of_worship',religion:'muslim'};
  if(orbitUI.active)orbitUI.flip(false);
  const j=cc==='TR'?Turkey20.number(obj):null;
  if(j!=null&&metric6(Turkey20.preview(j),obj).m<100)return Turkey20.pick(j);
  const i=add5(obj);
  if(i<0)return toast(T('Konum açılamadı','Location unavailable'));
  if(type==='point')places[i].zoom130=r.name[0]==='Buhara İlk Cuma Camii' ? .35 : 1.8;
  if(cc==='TR')Turkey20.start();
  moveTo(i)
 }
 let measure129='old',traditional129=false,query129='';
 function ranking129(){
  const attempt=++seq,metric=measure129,old=metric==='old';
  if(!assets.global129)show(globalName129(),'<p role="status">'+T('Yükleniyor…','Loading…')+'</p>');
  Promise.all([load('global129'),load('rank136')]).then(([data,extra])=>{
   if(attempt!==seq||!dlg.open||page!=='world')return;
   const loc=a=>a[Locale52.current==='tr'?0:1];
   const trMode=Locale52.current==='tr',geo=r=>r.geo||extra.locations[r.name[0]];
   const all=Object.values(data).flat().concat(extra.total,extra.started);
   const region=r=>geo(r)[1]||loc(r.location).split(',')[0];
   const sorted=values=>[...new Set(values)].sort((a,b)=>a.localeCompare(b,Locale52.current));
   const countryLabel=cc=>cc==='TR'?T('Türkiye','Türkiye'):(trMode?tr5:en5).of(cc);
   const countries=sorted(all.map(r=>geo(r)[0])).sort((a,b)=>countryLabel(a).localeCompare(countryLabel(b),Locale52.current));
   const regions=country136==='TR'?sorted(extra.foot.map(x=>x[2][1])):sorted(all.filter(r=>geo(r)[0]===country136).map(region));
   const options=(values,current,first,label)=>'<option value="">'+esc(first)+'</option>'+values.map(x=>'<option value="'+esc(x)+'"'+(x===current?' selected':'')+'>'+esc(label(x))+'</option>').join('');
   const filter136='<div class="filters136"><select aria-label="'+T('Ülke','Country')+'">'+options(countries,country136,T('Dünya geneli','Worldwide'),countryLabel)+'</select>'+
    '<select aria-label="'+T('İl veya şehir','Province or city')+'">'+options(country136?regions:sorted(extra.foot.map(x=>x[2][1])),province136,country136&&country136!=='TR'?T('Tüm şehirler','All cities'):country136?T('Tüm iller','All provinces'):T('İl seç (Türkiye)','Province (Türkiye)'),x=>x)+'</select></div>';
   const within=r=>(!country136||geo(r)[0]===country136)&&(!province136||region(r)===province136);
   if(auto136){
    auto136=false;
    if(metric==='total'&&country136==='TR'&&!data.total.concat(extra.total).some(within)){
     measure129='foot';return ranking129()
    }
   }
   const footprint=metric==='foot';
   const subset=footprint?extra.foot.filter(x=>!province136||x[2][1]===province136).map(([value,n,g,town])=>{
    const k=g[4],location=town+', '+g[1];
    return {value,name:[n,n],location:[location,location],geo:g,flag:'approx',source:'https://www.openstreetmap.org/'+(k[0]==='w'?'way/':'relation/')+k.slice(1),
     note:['Dış sınırdan tahmin. İç avlular dahil olabilir. © OpenStreetMap katkıcıları · ODbL','Exterior footprint estimate. May include courtyards. © OpenStreetMap contributors · ODbL']}
   }):data[metric].concat(old?extra.started:metric==='total'?extra.total:[]);
   const note={
    foot:T('Her ilden en fazla 20 büyük bina izi. Dış sınır tahminine avlular dahil olabilir. Katlar toplanmaz. © OpenStreetMap · ODbL','Up to 20 large footprints per province. Exterior estimates may include courtyards. Floors excluded. © OpenStreetMap · ODbL'),
    old:T('İlk kuruluş veya inşa yılı. Bazı yapılar sonradan camiye çevrildi.','Known founding or construction start. Today’s structure may be newer.'),
    total:T('Kat ve avlu kapsamı kaynağa göre değişir.','Floors and courts vary by source. Choose grounds or main hall to compare like areas.'),
    site:T('Açık alanlar ve yan yapılarla birlikte yerleşkenin arazi büyüklüğü.','Land occupied by the complex, including open spaces and ancillary buildings.'),
    hall:T('Ana ibadet mekânının alanı. Diğer salonlar ve avlular hariç.','Area of the main prayer space, excluding other halls and courtyards.')
   }[metric];
   const compare=old?1:-1;
   const rows=subset.filter(within).filter(r=>traditional129||r.flag!=='tradition').slice().sort((a,b)=>compare*(a.value-b.value));
   let place=0;
   const ranked=rows.map((r,i)=>{
    if(!i||rows[i-1].value!==r.value)place=i+1;
    return {...r,place,geo:geo(r)}
   });
   const unit=old?T('Yıl (MS)','Year (CE)'):'m²';
   const more=T('Ölçüt ve kapsam','Method and coverage');
   const qualifier=r=>r.flag==='tradition'?T('Rivayet','Tradition'):r.flag==='lower'?T('Alt sınır','Lower bound'):r.flag==='approx'?T('Yaklaşık','Approximate'):'';
   const scopeLabel=r=>r.scope==='closed'?T('Kapalı alan','Enclosed'):r.scope==='mixed'?T('Katlar ve avlular','Floors and courts'):r.scope==='reported'?T('Bildirilen alan','Reported area'):'';
   const source=r=>{
    const u=new URL(r.source);
    const host=u.hostname.replace(/^www\./,'');
    return '<p>'+esc(loc(r.note))+'</p>'+link(u.href,esc(T('Kaynak','Source')+' · '+host)+' ↗','source129')
   };
   const undated=data.undated.filter(within);
   const unranked=old&&undated.length?'<details class="method129 undated129"><summary>'+T('Tarihi kesin olmayan camiler','Undated mosques')+'</summary>'+
    undated.map((r,i)=>'<button class="undated136" data-undated="'+i+'">'+ic('location',16)+esc(loc(r.name))+'</button>'+source(r)).join('')+'</details>':'';
   const caption=old?T('Kuruluş veya inşa','Foundation or construction'):mode129(metric);
   show(globalName129(),'<div class="global129">'+tabs(['old','area'],old?'old':'area',globalName129(),mode129,'world:')+
    (old?'':tabs(country136==='TR'?['total','site','hall','foot']:['total','site','hall'],metric,tr('unit'),mode129,'world:'))+
    filter136+'<div class="intro129"><b>'+caption+' · '+unit+'</b><p>'+note+'</p></div>'+
    (old?'<label class="trad129"><input type="checkbox" '+(traditional129?'checked':'')+'>'+T('Rivayete dayalı tarihleri ekle','Include traditional dates')+'</label>':'')+
    '<div class="find88 download95"><label>'+ic('search',19)+'<input type="search" autocomplete="off" aria-label="'+tr('search')+'" placeholder="'+T('Cami veya yer ara','Mosque or place')+'"></label>'+
    '<button type="button" aria-label="'+T('Görünen listeyi CSV indir','Download visible rows as CSV')+'">CSV</button></div>'+
    '<div class="coverage129"><small role="status"></small><span>'+T('Adına dokun → Harita','Tap name → Map')+'</span></div>'+
    '<section class="list129"></section>'+unranked+
    '<details class="method129"><summary>'+more+'</summary><p>'+T('Bu liste dünya genelinden kaynaklı örnekler içerir. Eksiksiz bir dünya envanteri değildir. Eşit değerler aynı sırayı paylaşır. Arama sıraları değiştirmez.','This selection is not a complete world inventory. Ties share a rank. Searching preserves ranks.')+'</p><p>'+
    (old?T('Tarih aralıklarında başlangıç yılı kullanıldı. Tarihî kalıntılar ve sonradan başka amaçla kullanılan yapılar da dahildir.','For date ranges the earliest year is used. Ruins and converted buildings are included.'):
     T('Yalnız seçilen ölçü için verisi bulunan camiler gösterilir. 1 hektar 10.000 m² eder. Alanlar toplanmaz. Ölçüm kaynağı için sağdaki oku aç.','Only mosques with a published figure for the selected measure appear. One hectare equals 10,000 m². Measures are never added together. Open the arrow to see each source.'))+
    '</p><p>'+T('≈ yaklaşık değer · &gt; bildirilen alt sınır','≈ approximate · &gt; reported lower bound')+'</p></details></div>');
   const box=dlg.querySelector('.global129'),input=box.querySelector('input[type=search]'),download=box.querySelector('.download95 button');
   const list=box.querySelector('.list129'),status=box.querySelector('[role=status]');
   const [country,province]=box.querySelectorAll('.filters136 select');
   function change136(){
    query129='';
    if(country136!=='TR'&&measure129==='foot')measure129='total';
    if(country136==='TR'&&measure129==='total'&&!data.total.concat(extra.total).some(within))measure129='foot';
    ranking129()
   }
   country.onchange=()=>{country136=country.value;province136='';change136()};
   province.onchange=()=>{province136=province.value;if(!country136&&province136)country136='TR';change136()};
   box.querySelectorAll('[data-undated]').forEach(b=>b.onclick=()=>{const r=undated[+b.dataset.undated];map136({...r,geo:geo(r)})});
   input.value=query129;
   let filtered=[];
   function render(){
    query129=input.value;
    const terms=Places18.fold(query129).split(/\s+/).filter(Boolean);
    filtered=ranked.filter(r=>terms.every(t=>Places18.fold([...r.name,...r.location].join(' ')).includes(t)));
    const other=box.querySelector('.undated129');
    if(other){
     other.open=!!terms.length&&undated.some(r=>terms.every(t=>Places18.fold([...r.name,...r.location].join(' ')).includes(t)));
    }
    download.disabled=!filtered.length;
    status.textContent=(filtered.length===ranked.length?'':filtered.length+' / ')+ranked.length+' '+T('cami · seçki','mosques · selection');
    let limit=40;
    const rowHTML=(r,i)=>{
     const val=(r.flag==='lower'?'&gt;':r.flag==='approx'||r.flag==='tradition'?'≈':'')+(old?r.value:fmt(r.value));
     const label=esc(loc(r.name)),where=esc(loc(r.location));
     return '<article class="row136"><button type="button" class="map136" data-map136="'+i+'" title="'+T('Haritada göster','Show on map')+'" aria-label="'+label+' · '+where+' · '+val+(old?'':' m²')+' · '+T('Haritada göster','Show on map')+'"><i>'+r.place+'</i><span><strong>'+label+'</strong><small>'+where+'</small>'+
      (r.flag==='tradition'?'<em>'+qualifier(r)+'</em>':'')+'</span><b>'+val+(old?'':'<small>m²</small>')+'</b></button>'+
      '<details><summary aria-label="'+label+' · '+T('Kaynak ve kapsam','Source and scope')+'">'+ic('down',16)+'</summary><div>'+(r.scope?'<em>'+scopeLabel(r)+'</em>':'')+source(r)+'</div></details></article>'
    };
    list.innerHTML=filtered.slice(0,limit).map(rowHTML).join('')||'<p>'+(other?.open?T('Tarihi sıralanamayan kayıtlar aşağıda.','See the undated entries below.'):terms.length?T('Eşleşme yok. Başka bir ad veya şehir dene.','No matches. Try another name or city.'):T('Bu seçim için kaynaklı veri yok. Başka bir ölçüt veya bölge seç.','No documented entries. Try another measure or region.'))+'</p>';
    list.onclick=e=>{
     const b=e.target.closest('[data-map136]');
     if(b)return map136(filtered[+b.dataset.map136]);
     if(e.target.closest('.more136')){
      const more=list.querySelector('.more136');
      more.insertAdjacentHTML('beforebegin',filtered.slice(limit,limit+40).map((r,i)=>rowHTML(r,limit+i)).join(''));
      limit+=40;if(limit>=filtered.length)more.remove()
     }
    };
    if(filtered.length>limit)list.insertAdjacentHTML('beforeend','<button class="more136">'+T('Daha fazla göster','Show more')+'</button>')
   }
   input.oninput=render;render();
   download.onclick=()=>csv8('qible-world-'+metric,[[T('Sıra','Rank'),T('Cami','Mosque'),T('Yer','Place'),caption+' ('+unit+')',T('Nitelik','Qualifier'),T('Kapsam','Scope'),'URL'],...filtered.map(r=>[r.place,loc(r.name),loc(r.location),r.value,[qualifier(r),scopeLabel(r)].filter(Boolean).join(' · '),loc(r.note),r.source])]);
   if(old)box.querySelector('.trad129 input').onchange=e=>{traditional129=e.target.checked;ranking129()};
  }).catch(()=>{
   if(attempt===seq&&dlg.open&&page==='world')show(globalName129(),btn('world:'+metric,T('Tekrar dene','Retry'),'plain88'))
  })
 }
 function ranking95(list){
  const city=scope==='cities',country=scope==='countries',k=city?'total':'m';
  const caption=city?T('Şehir merkezleri · 5 km','City centers · 5 km'):T('Cami sayısı','Mosque count');
  const note=city?cityNote()+' '+T('Yalnız seçili idari merkezler. Şehir toplamı değildir.','Selected administrative centers only. Not citywide totals.'):
   country?T('Kaynak ve yıl değişir. Türkiye için mescit adlarını da içeren Diyanet listesi kullanılır. Kısmi veriler ve tahminler işaretlidir.','Sources and years vary. Türkiye’s Diyanet list includes some prayer rooms. Partial counts and estimates are marked.'):
   countNote()+' · '+T('Adında mescit geçen kayıtlar dahil.','Includes entries named prayer rooms.');
  const prior=rankState95?.scope===scope?rankState95:null;
  const restricted=country&&!!prior?.restricted;
  const partial=a=>['osm','directory','missingRooms'].includes(a.kind);
  const rows=list.filter(o=>!restricted||!partial(record(o,k))&&!record(o,k).estimate).filter(o=>city?centers95.has(o.id)&&Number.isFinite(o.total):Number.isFinite(record(o,k).m)&&!record(o,k).local)
   .sort((a,b)=>measure(b,k,'count')-measure(a,k,'count')||a.name.localeCompare(b.name,Locale52.current));
  let rank=0;
  const data=rows.map((o,i)=>{
   const n=measure(o,k,'count');
   if(!i||n!==measure(rows[i-1],k,'count'))rank=i+1;
   return {o,n,rank,text:searchText(o)}
  });
  show(rankName(),tabs(modes,scope,tr('stats'),titleFor)+entry129()+'<h3>'+fmt(rows.length)+' '+(city?T('şehir merkezi · 5 km','city centers · 5 km'):country?T('ülke ve bölge','countries and regions'):T('il','provinces'))+'</h3><p class="hint88">'+note+'</p>'+
   (country?'<label class="strict95"><input type="checkbox" '+(restricted?'checked':'')+'>'+T('Kısmi kayıtları ve tahminleri gizle','Hide partial counts and estimates')+'</label>':'')+
   '<div class="find88 download95"><label>'+ic('search',19)+'<input type="search" aria-label="'+tr('search')+'" placeholder="'+titleFor(scope)+'"></label><button type="button" aria-label="'+T('Tüm sıralamayı CSV olarak indir','Download complete ranking as CSV')+'">CSV ↓</button></div><div class="rank95"></div>'+
   (city?'<small>© OpenStreetMap contributors · <a href="https://www.geonames.org/" target="_blank" rel="noreferrer">GeoNames</a> · CC BY 4.0</small>':''));
  const input=dlg.querySelector('.find88 input'),out=dlg.querySelector('.rank95');
  dlg.querySelector('.download95 button').onclick=()=>{
   const rows=data.map(({rank,o,n})=>{
    const a=record(o,k);
    return [rank,o.name,o.id,n,city?cityNote():a.kind==='register'?T('Kayıttaki camiler','Registered mosques'):Totals19.description(a),a.by,a.date,a.url,o.y,o.x]
   });
   csv8('qible-'+scope+'-95',[[T('Sıra','Rank'),T('Yer','Place'),'ID',caption,T('Kapsam','Coverage'),T('Kaynak','Source'),T('Tarih','Date'),'URL',T('Enlem','Latitude'),T('Boylam','Longitude')],...rows])
  };
  if(country)dlg.querySelector('.strict95 input').onchange=e=>{
   rankState95={scope,restricted:e.target.checked,query:input.value};ranking95(list)
  };
  let limit=prior?.limit||30;
  input.value=prior?.query||'';
  function render(){
   rankState95={scope,limit,restricted,query:input.value};
   const q=Places18.fold(input.value),matches=q?data.filter(r=>r.text.includes(q)):data;
   out.innerHTML=matches.slice(0,limit).map(({o,n,rank})=>{
    const a=record(o,k),label=country?[a.by,a.date,a.estimate?T('Tahmin','Estimate'):partial(a)?T('Kısmi','Partial'):''].filter(Boolean).join(' · '):'';
    return btn('rankrow:'+o.id,'<i>'+fmt(rank)+'</i><span>'+esc(o.name)+(label?'<small>'+esc(label)+'</small>':'')+
     '<em style="width:'+100*n/(data[0].n||1)+'%"></em></span><b>'+pretty(o,k,'count')+'</b>'+ic('next',14),'rankrow95')
   }).join('')+(matches.length>limit?btn('more',T('Daha fazla göster','Show more'),'plain88'):'')||'<p>'+T('Sonuç bulunamadı','No matches')+'</p>';
   const more=out.querySelector('[data-a="hub87:more"]');
   if(more)more.onclick=()=>{limit+=30;render()}
  }
  input.oninput=()=>{limit=30;render()};render()
 }
 function picker(list){
  show(T('Yer seç','Select a place'),(page==='manual'?tabs(['provinces','cities'],scope,tr('stats'),titleFor):'')+(scope==='countries'?'<div class="map95"></div>':'')+'<div class="find88"><label>'+ic('search',20)+'<input type="search" autocomplete="off" aria-label="'+tr('search')+'" placeholder="'+titleFor(scope)+'"></label><div class="options87"></div></div>');
  const input=dlg.querySelector('.find88 input'),out=dlg.querySelector('.options87');
  const collator=new Intl.Collator(Locale52.current);
  const ordered=list.map(o=>[o,searchText(o)]).sort(([a],[b])=>collator.compare(a.name,b.name));
  const exclude=page==='vs'?sets[scope].filter((_,i)=>i!==editing):[];
  let matches=[],limit=80;
  function render(){
   const q=Places18.fold(input.value);
   matches=ordered.filter(([o,s])=>!exclude.includes(o.id)&&s.includes(q));
   if(q){
    const priority=s=>s.split(' · ')[0]===q?2:s.startsWith(q)?1:0;
    matches.sort(([a],[b])=>priority(Places18.fold(b.name.split(' · ')[0]))-priority(Places18.fold(a.name.split(' · ')[0])))
   }
   out.innerHTML=matches.slice(0,limit).map(([o])=>btn('set:'+o.id,'<span>'+esc(o.name)+'</span>'+ic('plus',16))).join('')+
    (matches.length>limit?btn('more',T('Daha fazla göster','Show more')):'')||'<p>'+T('Sonuç bulunamadı','No matches')+'</p>';
   const more=out.querySelector('[data-a="hub87:more"]');
   if(more)more.onclick=()=>{limit+=80;render()}
  }
  input.oninput=()=>{limit=80;render()};
  input.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing){e.preventDefault();out.querySelector('button')?.click()}};
  render();
  if(scope==='countries')map95(list,exclude);else input.focus()
 }
 function overview(o){
  const city=scope==='cities';
  const split=!city&&['m','r'].some(k=>record(o,k).alternate);
  const metrics=city?['total']:['total','m','r'];
  if(o.kind==='list137')return '<section class="card88">'+pickButton(o)+summary(o.id)+'</section>'+
   '<p class="hint88">'+esc(T(...o.scope))+'</p>'+breakdown137(o.id)+actions137(o,city)+details([o],'total','count');
  const card='<section class="card88">'+pickButton(o)+
    '<div class="counts87">'+metrics.map(k=>'<div><small>'+keyName(k)+'</small><strong>'+pretty(o,k,'count')+'</strong></div>').join('')+'</div>'+
    info(o,'total','count')+'</section>';
  const note=city?cityNote():split?T('Tür sayıları farklı kaynaklardan gelir. Birbirine eklenmez.','Category counts use different sources. Do not add them.'):
    o.kind==='inventory'?totalNote():T('Kapsam kaynağa bağlıdır. Çizgi, veri eksikliğini gösterir.','Coverage varies. A dash means unavailable.');
  const sources=split?'<div class="sub88">'+['m','r'].map(k=>{
   const a=record(o,k);return a.alternate?'<small>'+tr(k)+' · '+esc(src(a))+' · '+(a.kind==='inventory'?T('sınıflandırma','classification'):T('ayrı kaynak','separate source'))+'</small>':''
  }).join('')+'</div>':'';
  return card+sources+'<p class="hint88">'+note+'</p>'+actions137(o,city)+details([o],'total','count')
 }
 function actions137(o,city){
  return (!city?'<div class="pop88"><span>'+tr('pop')+' · 2025</span><b>'+fmt(o.pop)+'</b></div>':'')+
   '<div class="actions95">'+btn('fromstats',ic('compare',18)+tr('vs'),'action88')+rankLink()+'</div>'+
   entry129()+
   (scope==='countries'?btn('pick:-2',ic('map',18)+mapName(),'plain88'):'')+
   (city||scope==='provinces'&&o.id==='İstanbul'?cityLink():'')+
   (scope==='countries'&&o.id==='TR'?btn('provinces',tr('province')+' · 81','plain88'):scope==='provinces'?btn('nation',tr('tr'),'plain88'):'')
 }
 function comparison(list){
  const city=scope==='cities',ids=sets[scope]??=defaults(list),rows=ids.map(id=>getById(list,id));
  const k=city?'total':category,u=city?'count':unit;
  const filters=city?'':tabs(['total','m','r'],category,tr('kinds'),kinds,'kind:')+
    tabs(['count','rate','per'],u,tr('unit'),tr,'unit:');
  const axis=city?tr('total')+' · 5 km':k==='total'?tr('total'):keyName(k);
  const caption=u==='count'?axis:axis+' · '+tr(u);
  const chart=comparable(rows,k,u),max=Math.max(...rows.map(o=>measure(o,k,u)||0));
  const warning=!chart?T('Kapsam, tarih veya kaynak farklı ya da veri eksik. Değerler ayrı gösteriliyor.','Coverage, date or source differs, or data is missing. Values shown separately.'):city?cityNote():rows.some(o=>o.kind==='directory'||o.kind==='osm')?T('Karşılaştırma kısmi kayıtları kapsar.','Comparison uses partial records.'):k==='total'?totalNote():'';
  return filters+'<h3 class="caption88">'+caption+'</h3>'+
   (warning?'<p class="hint88">'+warning+'</p>':'')+
   '<div class="results88">'+rows.map((o,i)=>{
    const n=measure(o,k,u);
    return '<section><div class="row88">'+pickButton(o,i)+'<strong>'+pretty(o,k,u)+'</strong>'+
     (rows.length>2?ib('hub87:remove:'+i,'x',T('Kaldır','Remove')+' · '+esc(o.name),'icon',16):'')+'</div>'+
     (chart&&max?'<div class="bar87"><i style="width:'+100*n/max+'%"></i></div>':'')+
     '<div class="coverage88">'+info(o,k,u)+'</div>'+
     (city?'':'<small>'+tr('pop')+' · 2025 · '+fmt(o.pop)+'</small>')+'</section>'
   }).join('')+'</div>'+
   (!city?cityLink():'')+
   (rows.length<4?btn('pick:'+rows.length,ic('plus',17)+tr('add'),'plain88'):'')+details(rows,k,u)
 }
 function paintHub(){
  if(page==='world')return ranking129();
  if(page==='stats'||page==='vs')last[page]=scope;
  if(page==='home')return home();
  if(page==='location'||page==='layers'||page==='pro')return misc();
  if(page==='rank'&&scope==='cities'&&!centers95){
   const attempt=++seq;
   show(rankName(),'<p role="status">'+T('Yükleniyor…','Loading…')+'</p>');
   Promise.all([cities(),load('centers95')]).then(([,ids])=>{
    centers95=new Set(ids.map(String));if(attempt===seq&&dlg.open)paintHub()
   }).catch(()=>{if(attempt===seq)show(rankName(),btn('cities',T('Tekrar dene','Retry'))+btn('countries',tr('country')))});
   return
  }
  if(scope==='cities'&&!metros.length){
   const attempt=++seq;
   show(title(),'<p role="status">'+T('Yükleniyor…','Loading…')+'</p>');
   cities().then(()=>{if(attempt===seq&&dlg.open)paintHub()}).catch(()=>{
    if(attempt===seq)show(title(),btn('cities',T('Tekrar dene','Retry'))+btn('countries',tr('country')))
   });return
  }
  const list=placesFor();
  if(page==='rank')return ranking95(list);
  if(editing!==-1)return picker(list);
  const o=primary(list);
  show(title(),tabs(modes,scope,tr('stats'),titleFor)+(page==='vs'?comparison(list):overview(o)))
 }
 function closePicker(){
  if(page==='manual')return back();
  const focus=editing;editing=-1;paintHub();
  dlg.querySelector('[data-a="hub87:pick:'+focus+'"]')?.focus()
 }
 dlg.addEventListener('cancel',e=>{
  if(modal==='tools87'&&editing!==-1){e.preventDefault();closePicker()}
 });
 async function open(next='home',idFromSearch){
  leave();trail=[];editing=-1;page='home';scope='provinces';origin='';foreign=null;area='';status='';
  choices={};sets={};last={};unit='count';category='total';
  if(modes.includes(next)&&idFromSearch){
   choices[next]=idFromSearch;
   if(next==='provinces'){area=idFromSearch;origin='manual'}else status='';
   return navigate('stats',next)
  }
  home();
  const id=seq+1;
  await discover(Location76.get()?'gps':'map');
  if(next==='compare'&&id===seq&&dlg.open)navigate('vs',selectedScope())
 }
 function startHere(){
  trail.push({page,scope,scroll:dlg.scrollTop});
  page='manual';scope=foreign?'cities':'provinces';editing=-2;paintHub()
 }
 function select(id){
  const selectedRow=getById(placesFor(),id);
  if(!selectedRow)return;
  if(page==='manual'){
   origin='manual';status='';last={};
   area=scope==='provinces'?id:'';
   foreign=scope==='cities'?selectedRow:null;
   prime();return back()
  }
  if(page==='vs'){
   if(sets[scope].some((v,i)=>v===id&&i!==editing))return;
   sets[scope][editing]=id
  }else choices[scope]=id;
  closePicker()
 }
 document.addEventListener('click',e=>{
  const action=e.target.closest('[data-a]')?.dataset.a||'';
  if(!action.startsWith('hub87:'))return;
  const [,key,param]=action.split(':');
  if(key==='more')return;
  const wasPending=pending;
  leave();
  if(wasPending)locationBox();
  if(key==='back')return editing===-1?back():closePicker();
  if(key==='gps'||key==='map')return discover(key);
  if(key==='return'){dlg.close();return moveTo(selected)}
  if(key==='raw')return Turkey20.open(null,'');
  if(key==='tables'){modal='compare';return compare6(true,true,area||'TR')}
  if(key==='home'){document.querySelector('#tr20')?.close();trail=[];page='home';return home()}
  if(key==='choose')return startHere();
  if(key==='stats'||key==='vs')return navigate(key,last[key]||selectedScope());
  if(key==='world'){
   if(page!=='world'){traditional129=false;query129='';country136=province136=''}
   const next=param==='area'&&page==='world'&&measure129!=='old'?measure129:['old','site','hall','foot'].includes(param)?param:'total';
   if(next!==measure129)query129='';
   auto136=param==='area';measure129=next;return navigate('world')
  }
  if(key==='rank'){rankState95=null;return navigate('rank',page==='home'?'countries':scope)}
  if(key==='rankrow'){
   choices[scope]=param;return navigate('stats')
  }
  if(key==='pair95'){
   sets.cities=['745044','2988507'];return navigate('vs','cities')
  }
  if(key==='fromstats'){
   category='m';unit='count';
   const id=primary(placesFor()).id;
   const ids=sets[scope]||defaults(placesFor());
   sets[scope]=[id,...ids.filter(v=>v!==id)].slice(0,Math.max(2,ids.length));
   if(scope==='cities'&&['745044','2988507'].includes(id))sets.cities=[id,id==='745044'?'2988507':'745044'];
   return navigate('vs')
  }
  if(key==='location'||key==='layers'||key==='pro')return navigate(key);
  if(key==='nation'){choices.countries='TR';scope='countries';return paintHub()}
  if(modes.includes(key)){
   const panel=document.querySelector('#tr20');
   if(panel?.open){
    const name=panel.querySelector('#area20')?.value;
    panel.close();trail=[{page:'home',scope:selectedScope()}];
    if(key==='countries'){choices.countries='TR';page='stats'}
    else{if(name)choices.provinces=name;delete sets.provinces;page='vs'}
   }
   scope=key;editing=page==='manual'?-2:-1;return paintHub()
  }
  if(key==='kind')category=param;
  else if(key==='unit')unit=param;
  else if(key==='pick')editing=Number(param);
  else if(key==='set')return select(param);
  else if(key==='remove'&&sets[scope].length>2)sets[scope].splice(Number(param),1);
  else return;
  paintHub();
  if(key==='kind'||key==='unit')dlg.querySelector('[data-a="'+action+'"]')?.focus({preventScroll:true})
 });
 return {open,leave,summary,inventory,province,nearby,defaults,measure,record,comparable,pretty}
})();

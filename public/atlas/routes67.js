// Create the external route only on an explicit mode click.
const Routes67=(()=>{
 const languages=['tr','en','de','fr','zh-Hans','zh-Hant'];
 const t=(...a)=>Locale52.current==='ko'?Locale52.t(a[0],a[1]):a[languages.indexOf(Locale52.current)]||a[1];
 const title=()=>t('Yol tarifi','Directions','Route','Itinéraire','路线','路線');
 const nearest=()=>t('Yakındaki camiler','Nearby mosques','Moscheen in der Nähe','Mosquées à proximité','最近的清真寺','最近的清真寺');
 const here=()=>t('Konumum','My location','Mein Standort','Ma position','我的位置','我的位置');
 const center=()=>t('Harita merkezi','Map center','Kartenmitte','Centre de la carte','地图中心','地圖中心');
 const modes=()=>[['walking',t('Yaya','Walk','Zu Fuß','À pied','步行','步行')],['driving',t('Araç','Drive','Auto','Voiture','驾车','駕車')],['transit',t('Toplu taşıma','Transit','ÖPNV','Transports','公共交通','公共交通')]];
 const point=p=>p&&Number.isFinite(p.lat)&&Math.abs(p.lat)<=90&&Number.isFinite(p.lng)&&Math.abs(p.lng)<=180;
 const available=p=>point(p)&&!p.city&&!p.duplicate20&&!['city','point','geonames'].includes(p.type)&&!['private','no','customers'].includes(p.tags?.access)&&!['yes','true'].includes(p.tags?.disused)&&p.tags?.demolished!=='yes'&&p.tags?.['tower:type']!=='minaret'&&!p.tags?.['disused:amenity']&&p.tags?.building!=='construction';
 function url(p,mode,origin){
  if(!point(p)||!['walking','driving','transit'].includes(mode)||origin&&!point(origin))throw Error('destination');
  const pair=v=>v.lat.toFixed(6)+','+v.lng.toFixed(6);
  const params=new URLSearchParams({api:1,destination:pair(p),travelmode:mode});
  if(origin)params.set('origin',pair(origin));
  return 'https://www.google.com/maps/dir/?'+params
 }
 function nearLabel96(p){
  const j=Turkey20.number(p);
  const name=Locale52.label(p)||p.n;
  if(j!=null&&(!name||/#\d+$/.test(name)||/^(İsimsiz cami|Unnamed mosque)$/i.test(name))){
   const known=Turkey20.preview(j);
   if(known?.n&&metric6(p,known).m<100)return Locale52.label(known)||known.n
  }
  if(p.cc==='TR'&&name&&name===name.toLocaleLowerCase('tr'))return name.replace(/(^|\s)([a-zçğıöşü])/g,(_,space,c)=>space+c.toLocaleUpperCase('tr'));
  return name||T('İsimsiz cami','Unnamed mosque')
 }
 function rank(start,all,radius,metric=metric6){
  const unique=new Set(),rows=[];
  const blocked=new Set(all.filter(p=>p&&point(p)&&!p.duplicate20&&!available(p)).map(p=>p.type+':'+p.id));
  for(const p of all){
   if(!p)continue;const k=p.type+':'+p.id;
   if(!available(p)||blocked.has(k)||unique.has(k))continue;
   const {m}=metric(start,p);if(!(m>=0&&m<=radius))continue;
   unique.add(k);rows.push({m,p})
  }
  rows.sort((a,b)=>a.m-b.m);
  const result=[];
  for(const hit of rows){
   if(!result.some(v=>metric(v.p,hit.p).m<18))result.push(hit);
   if(result.length===10)break
  }
  return result
 }
 async function search(start,signal){
  if(!point(start)||Math.abs(start.lat)>85.05)throw Error('bounds');
  const [x,y]=xy5(start.lat,start.lng),isTR=start.lat>=35.6&&start.lat<=42.4&&start.lng>=25.4&&start.lng<=45.1;
  let partial=false,pack;
  const fetched=new Set(),extra=[];
  // A second catalogue holds metro records (e.g. central Paris). Startup
  // imports these asynchronously and the global cell index excludes them.
  const ready=async()=>{
   for(let i=0;i<60&&!globalReady8;i++){signal.throwIfAborted();await new Promise(done=>setTimeout(done,60))}
   if(!globalReady8||globalError8)partial=true
  };
  await Promise.all([ready(),isTR&&Turkey20.start().then(ok=>{if(!ok)partial=true}),Atlas45.prime().then(m=>pack=m).catch(()=>{partial=true})]);
  for(const radius of [2000,8000,25000]){
   signal.throwIfAborted();
   const span=radius*1.1/(2400*Math.cos(start.lat*Math.PI/180));
   const ids=new Set();
   for(const u of [x,...(x-span< -9506?[x+16384]:x+span>6878?[x-16384]:[])]){
    if(pack)for(const id of Geo30.wanted(pack,pack,u,y,span,span,true))ids.add(id);
    for(const id of Geo30.wanted(Packs30,Packs29,u,y,span,span,true))ids.add(id)
   }
   const files=[...ids].filter(id=>!fetched.has(id)&&!Geo30.loaded?.(id));
   if(files.length>16)partial=true;
   const queue=files.slice(0,16);
   async function next(){
    while(queue.length){
     signal.throwIfAborted();
     const id=queue.shift();fetched.add(id);
     try{
      const {records}=await Geo30.read(id,signal);
      for(const [o,d,cc,,flags45] of records){
       const pos=o.center||o;
       if(Math.abs(pos.lat-start.lat)>0.25)continue;
       if(!Number.isFinite(pos.lon))continue;
       extra.push({...parse5(o,d,cc),foreign:true,flags45})
      }
     }catch{partial=true}
    }
   }
   await Promise.all([next(),next(),next()]);signal.throwIfAborted();
   const rows=rank(start,area6(start,radius).map(r=>r.p).concat(extra),radius);
   if(rows.length>=5||radius===25000)return {rows,partial,radius}
  }
 }
 const routeButton=()=>el('route67',ic('route67',18)+'<span>'+title()+'</span>','route67',title());
 function open(find=false){
  const p=selectedPlace(),active=cardOpen&&available(p)&&!find;
  const middle={lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180};
  const host=Center33.panel(find?nearest():title(),'<div class="trip67"><div class="dest67"></div><div class="origin67"></div><div class="choices67" aria-live="polite"></div></div>');
  const dest=host.querySelector('.dest67'),choices=host.querySelector('.choices67'),origin=host.querySelector('.origin67');
  let ctrl;
  function cleanup(){
   if(dlg.open&&host.isConnected)return;
   dlg.removeEventListener('close',cleanup);
   ctrl?.abort()
  }
  dlg.addEventListener('close',cleanup);
  const L=Location76;
  const links=(to,from)=>{
   const hint=from?'<small>'+esc(from===middle?center():here())+' · '+range6(metric6(from,to).m)+' '+t('kuş uçuşu','straight line','Luftlinie','à vol d’oiseau','直线','直線')+'</small>':'';
   return hint+'<div class="modes67">'+modes().map(([k,name])=>'<button type="button" class="mode67" data-mode="'+k+'">'+ic(k,22)+'<span>'+name+'</span></button>').join('')+'</div><small>Google Maps ↗ · '+
   (from?t('Seçtiğin ulaşım türüyle başlangıç ve varış konumu paylaşılır.','Choosing a mode shares your start and destination.','Auswahl teilt Start und Ziel.','Le choix partage le départ et l’arrivée.','选择方式会分享起点和终点。','選擇方式會分享起點和終點。'):t('Başlangıç noktasını harita uygulaması belirler.','The maps app chooses the start.','Start in Maps wählen.','Départ choisi dans Maps.','地图应用选择起点。','地圖應用選擇起點。'))+'</small>'
  };
  function bind(node,to,from){
   node.querySelectorAll('[data-mode]').forEach(b=>b.onclick=()=>{
    if(from&&from!==middle&&from!==L.get()){
     b.closest('.modes67').parentElement.querySelector('small').textContent=L.error();
     return
    }
    const targetUrl=url(to,b.dataset.mode,from);
    window.open(targetUrl,'_blank','noopener,noreferrer');
    if(typeof metric80==='function')metric80('directions_request',{travel_mode:b.dataset.mode})
   })
  }
  const target=from=>{
   if(!active)return;
   dest.innerHTML='<b>'+esc(Locale52.label(p))+'</b><div class="start76"><button data-start="gps">'+ic('center',16)+here()+'</button><button data-start="map">'+ic('map',16)+center()+'</button></div><div role="status"></div>'+links(p,from);
   bind(dest,p,from);
   if(from&&from!==middle){
    const both=document.createElement('button');both.className='both78';
    both.innerHTML=ic('map',17)+t('Konumumu ve camiyi göster','Show me and the mosque','Standort und Moschee anzeigen','Voir ma position et la mosquée','显示我的位置和清真寺','顯示我的位置和清真寺');
    both.onclick=()=>L.both(from,p);dest.append(both)
   }
   const gps=dest.querySelector('[data-start="gps"]'),mapStart=dest.querySelector('[data-start="map"]'),status=dest.querySelector('[role="status"]');
   gps.setAttribute('aria-pressed',!!from&&from!==middle);
   mapStart.setAttribute('aria-pressed',from===middle);
   mapStart.onclick=()=>target(middle);
   gps.onclick=async()=>{
    gps.disabled=true;status.textContent=L.locating();
    try{
     const fix=await L.request();
     if(!gps.isConnected||!dlg.open||dest.hidden)return;
     L.save(fix);target(fix)
    }catch(e){
     if(!gps.isConnected||!dlg.open)return;
     target(null);dest.querySelector('[role="status"]').textContent=L.error(e)
    }
   }
  };
  target(L.get());
  origin.innerHTML='<h3>'+nearest()+'</h3><div><button class="primary">'+ic('center',17)+here()+'</button><button class="secondary">'+ic('map',17)+center()+'</button></div>';
  if(find)origin.querySelector('h3').remove();
  if(active){
   const details=document.createElement('details'),summary=document.createElement('summary');
   summary.textContent=nearest();origin.querySelector('h3').remove();
   origin.before(details);details.append(summary,origin,choices)
  }
  const buttons=origin.querySelectorAll('button');
  const locate=async (gps,refresh=false)=>{
   ctrl?.abort();ctrl=new AbortController();const signal=ctrl.signal;
   const current=()=>!signal.aborted&&host.isConnected&&dlg.open;
   dest.hidden=!active;buttons.forEach((b,i)=>b.setAttribute('aria-pressed',i===Number(!gps)));
   choices.textContent=t('Aranıyor…','Searching…','Suche…','Recherche…','搜索中…','搜尋中…');
   let start;
   try{
    const recent=gps&&!refresh&&L.get();
    start=gps?(recent||await L.request()):middle;
    if(!current())return;
    if(gps){if(!recent)L.save(start);target(start)}
    const local=rank(start,area6(start,2000).map(r=>r.p),2000);
    if(local.length){
     choices.innerHTML='<small>'+t('Yakındaki kayıtlar kontrol ediliyor…','Checking nearby places…','Suche in der Nähe…','Recherche à proximité…','正在核对附近地点…','正在核對附近地點…')+'</small>'+
      local.map(({p,m})=>'<div class="pending77"><span>'+esc(nearLabel96(p))+'</span><b>'+range6(m)+'</b></div>').join('')
    }
    const {rows,partial,radius}=await search(start,signal);
    if(!current())return;
    let expanded=false;
    const draw=i=>{
     const heading=t('Kuş uçuşu','Straight line','Luftlinie','À vol d’oiseau','直线距离','直線距離');
     const coords=gps?here():center();
     choices.innerHTML='<small>'+rows.length+' '+T('sonuç','results')+' · '+(radius/1000)+' km · '+heading+' · '+coords+(start.accuracy?' ±'+Math.round(start.accuracy)+' m':'')+'</small>'+
     (partial?'<p>'+t('Eksik veri · Yalnızca yüklenen kayıtlar','Partial data · Loaded places only','Unvollständige Daten','Données partielles','数据不完整','資料不完整')+'</p>':'')+
     (!rows.length?'<p>'+t('25 km içinde uygun kayıt bulunamadı.','No eligible result within 25 km.','Kein Treffer im Umkreis von 25 km.','Aucun résultat dans un rayon de 25 km.','25 公里内未找到结果。','25 公里內未找到結果。')+'</p>':
     rows.slice(0,expanded?10:4).map(({m,p},j)=>'<button data-stop="'+j+'" aria-pressed="'+(j===i)+'"><span>'+esc(nearLabel96(p))+'</span><b>'+(m<1000?Math.round(m)+' m':(m/1000).toLocaleString(Locale52.current,{maximumFractionDigits:1})+' km')+'</b></button>').join('')+
     (rows.length>4&&!expanded?'<button class="more96">'+T('Tümünü göster','Show all')+' ('+rows.length+')</button>':'')+
     '<div class="target96">'+esc(nearLabel96(rows[i].p))+'</div>'+links(rows[i].p,start));
     const more=choices.querySelector('.more96');
     if(more)more.onclick=()=>{expanded=true;draw(i);choices.querySelector('[data-stop="4"]').focus({preventScroll:true})};
     if(rows.length){
      const place=rows[i].p;
      bind(choices,place,start);
      const show=document.createElement('button');show.className='show77';
      show.innerHTML=ic('map',17)+L.show();choices.append(show);
      show.onclick=()=>{
       if(!current())return;
       const j=Turkey20.number(place),idx=j==null?add5(place):-1-j;
       if(j==null&&idx<0)return toast(L.error());
       if(orbitUI.active)orbitUI.flip(false);
       moveTo(idx)
      }
     }
     choices.querySelectorAll('[data-stop]').forEach(b=>b.onclick=()=>{const j=+b.dataset.stop;draw(j);choices.querySelector('[data-stop="'+j+'"]').focus({preventScroll:true})})
    };
    draw(0)
   }catch(e){
    if(!current())return;
    dest.hidden=!active;if(!start)target(L.get());
    choices.textContent=start?t('Arama tamamlanamadı. Tekrar dene.','Search failed. Try again.','Suche fehlgeschlagen.','Recherche interrompue.','搜索失败。','搜尋失敗。'):L.error(e)+' '+T('Harita merkezini de kullanabilirsin.','You can also use the map center.')
   }
  };
  buttons[0].onclick=()=>locate(true,true);buttons[1].onclick=()=>locate(false);
  if(find)locate(true)
 }
 return {open,available,rank,url,title,nearest,routeButton}
})();
if(typeof module==='object')module.exports=Routes67;

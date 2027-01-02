/* routes67.js */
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
 // Deduplicate for display only. A short distance alone is not evidence of identity.
 // Reviewed pairs of registry points and OSM footprints with joined Turkish words.
 const joined286=new Set(["e1826396:w308873889","e3723527:w490730515","e2657578:w304775257","e336756:w534895721","e626204:w717589857","k1983:w1563812919","k1951:w1559858186","k1949:w1558772442","k1942:w740903583","k1339:w1266719632","k1856:w791083186","k812:w311104813","k181:w288276899","e3098381:w166575626","e1699188:w357188219","e3359929:w674355319","e1744400:w247415301","e3384536:w1175592576","e1274642:w308029529"]);
 function same97(a,b,meters){
  if(a.type===b.type&&a.id===b.id)return true;
  if(meters>120||a.cc&&b.cc&&a.cc!==b.cc)return false;
  const qa=a.tags?.wikidata,qb=b.tags?.wikidata;
  if(qa&&qb&&qa!==qb)return false;
  const decision=typeof Turkey20!=='undefined'&&Turkey20.decision99?.(a,b);
  if(decision)return decision==='same';
  if(qa&&qb)return true;
  if(meters<=16&&a.cc==='TR'&&b.cc==='TR'&&a.d&&a.d===b.d&&!(a.poly&&b.poly)){
   const pair=[a.type[0]+a.id,b.type[0]+b.id].sort().join(':');
   if(joined286.has(pair)){
    const stem=p=>(p.n||'').toLocaleLowerCase('tr').replaceAll('ı','i').normalize('NFD').replace(/[^a-z0-9]/g,'').replace(/camii?$|camisi$/,'');
    if(stem(a).length>=6&&stem(a)===stem(b))return true
   }
  }
  if(meters<=19&&a.cc==='TR'&&b.cc==='TR'&&typeof Turkey20!=='undefined'){
   const linked=(p,q)=>{const v=Turkey20.update142?.(p.type[0]+p.id);return v?.related207&&v.way===q.type[0]+q.id};
   if(linked(a,b)||linked(b,a))return true
  }
  if(meters<=20&&a.cc==='TR'&&b.cc==='TR'&&typeof Turkey20!=='undefined'){
   const possible=(p,q)=>{const v=Turkey20.update142?.(p.type[0]+p.id);return v?.peer===q.type[0]+q.id&&Locale52.name102(p)==='≈ '+Locale52.name102(q)};
   if(possible(a,b)||possible(b,a))return true
  }
  const key=name=>name.toLocaleLowerCase('tr').replaceAll('ı','i')
   .normalize('NFD').replace(/\p{M}/gu,'').replace(/[^\p{L}\p{N}]+/gu,' ').trim()
   .replace(/\b(camii|camisi|cami|mosque|masjid|mosquee)\b/g,' ').replace(/\s+/g,' ').trim();

  const known=n=>n&&!/^(isimsiz|unnamed|unknown|yapi \d+|building \d+|mescit|mescid|prayer room)$/.test(n);
  const names=p=>[p.n,p.tags?.name,p.tags?.['name:tr'],typeof Turkey20!=='undefined'&&Turkey20.known102?.(p)].filter(Boolean).map(key).filter(known);
  const left=names(a),right=names(b);
  const inside=(p,poly)=>{
   if(!Array.isArray(poly)||poly.length<4||poly.length>2000)return false;
   let yes=false;
   for(let i=0,j=poly.length-1;i<poly.length;j=i++){
    const [u,v]=poly[i],[s,t]=poly[j];
    if((u>p.lat)!==(s>p.lat)&&p.lng<(t-v)*(p.lat-u)/(s-u)+v)yes=!yes
   }
   return yes
  };
  const enclosed=inside(a,b.poly)||inside(b,a.poly);
  if(left.length&&right.length){
   const x=left.find(n=>right.includes(n));
   if(!x){
    // Turkish registry prefixes and hyphen variants. Require the same district
    // and a named footprint or registry record. Never join two buildings.
    if(meters>100||a.cc!=='TR'||b.cc!=='TR'||!a.d||a.d!==b.d||
      ![a.type,b.type].includes('eren')||a.poly&&b.poly)return false;
    const bare=n=>n.replace(/^t c .{1,42}? muftulugu /,'').replace(/\s+/g,'');
    return left.some(l=>bare(l).length>=10&&right.some(r=>bare(l)===bare(r)))
   }
   if(a.poly&&b.poly&&!enclosed&&meters>5)return false;
   return enclosed||meters<=(/^(merkez|ulu|yeni|central|grand)$/.test(x)?12:45)
  }
  return enclosed||meters<=3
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
   if(!result.some(v=>same97(v.p,hit.p,metric(v.p,hit.p).m)))result.push(hit);
   if(result.length===10)break
  }
  return result
 }
 // Hide an unverified second label next to its named counterpart in named-only
 // results and when showing unnamed sites. This filter does not merge records.
 function visible103(all,includeMissing){

  const named=all.filter(p=>available(p)&&Locale52.name102(p));
  const exact=new Map();
  for(const p of named){
   const name=Locale52.name102(p);
   if(name.startsWith('≈ '))continue;
   if(!exact.has(name))exact.set(name,[]);
   exact.get(name).push(p)
  }
  return all.filter(p=>{
   if(!available(p))return true;
   const name=Locale52.name102(p);
   if(!name)return includeMissing;
   if(!name.startsWith('≈ '))return true;
   return !(exact.get(name.slice(2))||[]).some(x=>metric6(x,p).m<=25&&
    Turkey20.decision99(x,p)!=='different'&&!(p.tags?.wikidata&&x.tags?.wikidata&&p.tags.wikidata!==x.tags.wikidata))
  })
 }
 async function search(start,signal,includeMissing,filter){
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
   const all=area6(start,radius).map(r=>r.p).concat(extra);
   const eligible=visible103(all,includeMissing);
   const rows=rank(start,filter?eligible.filter(p=>p&&UX120.matches(p,filter)):eligible,radius);
   if(rows.length>=5||radius===25000)return {rows,partial,radius,missing:new Set(all.filter(p=>available(p)&&(!filter||UX120.matches(p,filter))&&!Locale52.name102(p)&&metric6(start,p).m<=radius).map(p=>p.type+p.id)).size}
  }
 }
 const routeButton=()=>el('route67',ic('route67',18)+'<span>'+title()+'</span>','route67',title());
 // Use the same Mercator tile grid as the main atlas. Pixel offsets only
 // separate touch targets. Leader lines end at the original coordinates.
 function nearbyMap97(box,start,rows,select){
  const base=xy5(start.lat,start.lng),tiles=[],coords=[start,...rows.map(r=>r.p)].map(p=>{
   const [x,y]=xy5(p.lat,p.lng);
   return [base[0]+((x-base[0]+24576)%16384)-8192,y]
  });
  let current=0;
  function clear(){
   for(const img of tiles.splice(0)){img.onload=img.onerror=null;map14.detach(img)}
   box.replaceChildren()
  }
  function paint(){
   const w=box.clientWidth,h=box.clientHeight;
   if(!w||!h||!box.isConnected)return;
   clear();
   const xs=coords.map(c=>c[0]),ys=coords.map(c=>c[1]);
   const left=Math.min(...xs),right=Math.max(...xs),top=Math.min(...ys),bottom=Math.max(...ys);
   const s=Math.min(740,(w-52)/Math.max(.001,right-left),(h-62)/Math.max(.001,bottom-top));
   const ox=(left+right-w/s)/2,oy=(top+bottom-(h-12)/s)/2;
   const local=s>100&&ox>=0&&oy>=-2&&ox+w/s<=10&&oy+h/s<=8;
   const z=local?14:level42(false,s,w,h),n=2**(z-14);
   const dx=local?0:9506,dy=local?0:6138;
   let count=0;
   const fallback=document.createElement('small');
   fallback.textContent=T('Altlık yükleniyor…','Loading map…');
   box.append(fallback);
   for(let a=Math.floor((ox+dx)*n);a<(ox+dx+w/s)*n;a++){
    for(let b=Math.floor((oy+dy)*n);b<(oy+dy+h/s)*n;b++){
     const img=new Image();tiles.push(img);img.alt='';img.draggable=false;
     img.style.cssText='position:absolute;left:'+((a/n-dx-ox)*s)+'px;top:'+((b/n-dy-oy)*s)+'px;width:'+(s/n+.6)+'px;height:'+(s/n+.6)+'px';
     img.onload=()=>{map14.release(img);fallback.hidden=true};
     img.onerror=()=>{img.hidden=true;map14.release(img);if(++count===tiles.length)fallback.textContent=T('Yalnız konumlar','Positions only')};
     box.append(img);
     if(local)img.src=(dark?'night/':'atlas/')+a+b+'.webp';
     else map14.load(img,z,(a+2**z)%2**z,b)
    }
   }
   const placed=[];
   coords.forEach(([x,y],i)=>{
    const u=(x-ox)*s,v=(y-oy)*s;
    let X=u,Y=v;
    if(i){
     let best=Infinity;
     for(let radius=0;radius<Math.max(w,h)*1.5;radius+=5){
      for(let j=0;j<32;j++){
       const a=u+radius*Math.cos(j*Math.PI/16),b=v+radius*Math.sin(j*Math.PI/16);
       if(a<19||a>w-19||b<19||b>h-32)continue;
       const gap=Math.min(...placed.map(([p,q],k)=>Math.hypot(a-p,b-q)-(k?38:26)));
       const score=radius+Math.max(0,-gap)*100;
       if(score<best){best=score;X=a;Y=b}
      }
      if(best<=radius)break
     }
     const len=Math.hypot(X-u,Y-v);
     if(len>3){
      const line=document.createElement('i');
      line.style.cssText='left:'+u+'px;top:'+v+'px;width:'+len+'px;transform:rotate('+Math.atan2(Y-v,X-u)+'rad)';
      box.append(line)
     }
    }
    placed.push([X,Y]);
    const pin=document.createElement(i?'button':'span');
    pin.style.left=X+'px';pin.style.top=Y+'px';
    if(i){
     pin.type='button';pin.dataset.pin97=i-1;pin.textContent=i;
     pin.setAttribute('aria-label',i+' · '+nearLabel96(rows[i-1].p));
     pin.onclick=()=>select(i-1,true)
    }else{pin.className='origin97';pin.title=T('Başlangıç','Start')}
    box.append(pin)
   });
   highlight(current)
  }
  function highlight(i){
   current=i;box.querySelectorAll('[data-pin97]').forEach(p=>p.setAttribute('aria-pressed',+p.dataset.pin97===i))
  }
  const observer=new ResizeObserver(paint);observer.observe(box);
  return {highlight,close(){observer.disconnect();clear()}}
 }
 function open(find=false){
  const p=selectedPlace(),active=cardOpen&&available(p)&&!find;
  const middle={lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180};
  const host=Center33.panel(find?nearest():title(),'<div class="trip67"><div class="dest67"></div><div class="origin67"></div><div class="choices67" aria-live="polite"></div></div>');
  const dest=host.querySelector('.dest67'),choices=host.querySelector('.choices67'),origin=host.querySelector('.origin67');
  let ctrl,mini;
  if(find)host.classList.add('near97');
  function cleanup(){
   if(dlg.open&&host.isConnected)return;
   dlg.removeEventListener('close',cleanup);
   ctrl?.abort();mini?.close()
  }
  dlg.addEventListener('close',cleanup);
  const L=Location76;L.stop();
  const links=(to,from)=>{
   const hint=from?'<small>'+esc(from===middle?center():from.manual?L.manualName():here())+' · '+range6(metric6(from,to).m)+' '+t('kuş uçuşu','straight line','Luftlinie','à vol d’oiseau','直线','直線')+'</small>':'';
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
  let includeMissing=false,lastGPS=false,filter="";
  const toggle=document.createElement('button');
  toggle.className='names102';
  toggle.textContent=T('Tüm kayıtları göster','Include all places');
  toggle.setAttribute('aria-pressed','false');
  origin.append(toggle);
  if(find)UX120.filters(origin,value=>{filter=value;locate(lastGPS)});
  toggle.onclick=()=>{
   includeMissing=!includeMissing;
   toggle.setAttribute('aria-pressed',String(includeMissing));
   toggle.textContent=includeMissing?T('Yalnızca adı olanlar','Named places only'):T('Tüm kayıtları göster','Include all places');
   locate(lastGPS)
  };
  const locate=async (gps,refresh=false)=>{
   lastGPS=gps;
   mini?.close();mini=null;ctrl?.abort();ctrl=new AbortController();const signal=ctrl.signal;
   const current=()=>!signal.aborted&&host.isConnected&&dlg.open;
   dest.hidden=!active;buttons.forEach((b,i)=>b.setAttribute('aria-pressed',i===Number(!gps)));
   choices.textContent=t('Aranıyor…','Searching…','Suche…','Recherche…','搜索中…','搜尋中…');
   let start;
   try{
    const recent=gps&&!refresh&&L.get();
    start=gps?(recent||await L.request()):middle;
    if(!current())return;
    buttons[0].lastChild.textContent=start.manual?L.manualName():here();
    if(gps){if(!recent)L.save(start);target(start)}
    const local=filter?[]:rank(start,visible103(area6(start,2000).map(r=>r.p),includeMissing),2000);
    if(local.length){
     choices.innerHTML='<small>'+t('Yakındaki kayıtlar kontrol ediliyor…','Checking nearby places…','Suche in der Nähe…','Recherche à proximité…','正在核对附近地点…','正在核對附近地點…')+'</small>'+
      local.map(({p,m})=>'<div class="pending77"><span>'+esc(nearLabel96(p))+'</span><b>'+range6(m)+'</b></div>').join('')
    }
    if(filter&&await UX120.load(filter)===false)throw Error('catalog');
    const {rows,partial,radius,missing}=await search(start,signal,includeMissing,filter);
    if(!current())return;
    toggle.hidden=!includeMissing&&!missing;
    if(!includeMissing)toggle.textContent=missing?T('İsimsizleri göster','Show unnamed')+' ('+missing+')':T('Tüm kayıtlar','All records');
    if(find)metric80('nearby_results',{result:rows.length?'found':'empty',filter:filter||'none'});
    if(filter&&!rows.length){choices.textContent=T('25 km içinde bu özellik için kayıt bulunamadı. Bilgiler eksik olabilir.','No documented match within 25 km. Data may be incomplete.');return}
    if(!current())return;
    if(find&&rows.length){
     choices.innerHTML='<small>'+rows.length+' '+T('sonuç','results')+(filter?' · '+T('Kayıtlı bilgi','Recorded only'):'')+' · '+radius/1000+' km · '+T('Kuş uçuşu','Straight line')+(start.accuracy?' · ±'+Math.round(start.accuracy)+' m':'')+(partial?' · '+T('Kısmi veri','Partial data'):'')+'</small>'+
      '<div class="map97" role="group" aria-label="'+nearest()+'"></div><div class="credit97">OpenFreeMap · OpenMapTiles · © OpenStreetMap</div>'+
      '<div class="list97" role="group" aria-label="'+nearest()+'">'+rows.map(({p,m},j)=>'<button data-stop="'+j+'"><i>'+(j+1)+'</i><span>'+esc(nearLabel96(p))+'</span><b>'+range6(m)+'</b></button>').join('')+'</div>'+
      '<div class="foot97"><div class="target96"></div><div class="go97"><button class="show77">'+ic('map',16)+L.show()+'</button><button class="travel97">'+ic('route67',16)+title()+'</button></div></div>';
     const list=choices.querySelector('.list97'),foot=choices.querySelector('.foot97'),go=foot.querySelector('.travel97');
     let index=0;
     function choose(j,fromPin){
      index=j;mini.highlight(j);
      for(const b of list.children)b.setAttribute('aria-pressed',+b.dataset.stop===j);
      if(fromPin){
       const b=list.children[j];
       list.scrollTop+=b.getBoundingClientRect().top-list.getBoundingClientRect().top-(list.clientHeight-b.offsetHeight)/2
      }
      const currentPlace=rows[j].p;
      foot.querySelector('.target96').textContent=(j+1)+' · '+nearLabel96(currentPlace);
      const info=foot.querySelector('.target96');
      if(innerWidth>=720){
       const detail=document.createElement('details'),title=document.createElement('summary');
       title.textContent=info.textContent;detail.append(title);
       const more=document.createElement('div');more.textContent=[loc5(currentPlace),UX120.address(currentPlace),T('Kıble','Qibla')+' '+format(Number.isFinite(currentPlace.q)?currentPlace.q:(()=>{const copy={...currentPlace};calc(copy);return copy.q})())].filter(Boolean).join(' · ');
       detail.append(more);info.replaceChildren(detail)
      }
      go.setAttribute('aria-expanded','false');
      foot.querySelector('.travelOptions97')?.remove()
     }
     mini=nearbyMap97(choices.querySelector('.map97'),start,rows,choose);
     for(const b of list.children)b.onclick=()=>choose(+b.dataset.stop,false);
     foot.querySelector('.show77').onclick=()=>{
      if(!current())return;
      const place=rows[index].p,j=Turkey20.number(place),idx=j==null?add5(place):-1-j;
      if(j==null&&idx<0)return toast(L.error());
      if(orbitUI.active)orbitUI.flip(false);
      moveTo(idx)
     };
     go.onclick=()=>{
      const old=foot.querySelector('.travelOptions97');
      if(old){old.remove();go.setAttribute('aria-expanded','false');return}
      const node=document.createElement('div'),to=rows[index].p;
      node.className='travelOptions97';node.innerHTML=links(to,start);
      foot.append(node);bind(node,to,start);go.setAttribute('aria-expanded','true');
      node.scrollIntoView({block:'nearest'})
     };
     choose(0,false);
     return
    }
    let expanded=false;
    const draw=i=>{
     const heading=t('Kuş uçuşu','Straight line','Luftlinie','À vol d’oiseau','直线距离','直線距離');
     const coords=start.manual?L.manualName():gps?here():center();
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
    choices.textContent=start?t('Arama tamamlanamadı. Tekrar dene.','Search failed. Try again.','Suche fehlgeschlagen.','Recherche interrompue.','搜索失败。','搜尋失敗。'):L.error(e)+' '+(e?.code===1?L.guidance101()+' ':'')+T('Harita merkezini de kullanabilirsin.','You can also use the map center.')
    if(!start&&gps){
     const pick=document.createElement('button');pick.className='secondary';pick.textContent=T('Haritadan konum seç','Pick location on map');
     pick.onclick=L.pick;choices.append(pick)
    }
   }
  };
  buttons[0].onclick=()=>locate(true,!L.get()?.manual);buttons[1].onclick=()=>locate(false);
  if(find)locate(true)
 }
 return {same97,open,available,rank,url,title,nearest,routeButton}
})();
if(typeof module==='object')module.exports=Routes67;

;
/* holds67.js */
const Holds67={"held":["6fafb849ed2d39dfc09b288ac4347e475ec7f824","84f61a6f5d3f5701f8e8b5d4339162ea2d57eab2","d529ce5cc1964c6b600b54876c7a1441809e96cb","90a4b6c51f363c1ce2aa23526e74e9cd1b288c3d","55b06689e8dbf8b4e4997e7c1c899cbfd2946723","8547c8664e90983420b22aa6ece636cceb73596b","8f0b04c6ebcbecd47d1cdc013f7ae7e8c5fada43","6f65eb5873be7b6ed9c8e88ba6a83519ffd88d68","e71fe98178c41768db443b72e5a48d56ea655314","430600ab9ac40c5e4f818f2bac87e9a37c73f7fe","f3e177dc4cba2b8570b313bf471f92073a95cf49","49037476379a6734f80912bbbeff93372a482569","8915305b9760752e737e74c8e52592e17e5f0583","9e31ce92bac5e987bedbb11df660eaf67542f03b","fdecc4cf5b0e5d6d51c429c13b55c27e48971ad3","979a545ee959e71cb7ab785172b35b349d127859","1276ac0e81433bed3dea95fc6d856b2f6dc09866","8b37ca26a9538d418a4a417ad2625876077a5447","07d8abefa13681f49b6b1c71e064fc59e3b78330","0f2981669cc9760467d92791e4a9f52dc59ac4b6","90693f4e08c5f1017d8e57a640a2a1aa540dfd58","aaf5c67eada0d95f08fbab9c76aaf918a07caa83","d135f2eaae58bddf9c531c26ff9c774e210d1fb2","9ed35d4be4c1405f1d9fb3af32059ee73ed91dd4","bf3450e5651d14d1067a1d575aa332ba4d416b12","360387122d1ffced4d0683646ed91a2f6e069429","736dadd5f7737cf7e203e3b7ce2455f392613678","f7ea9999379993d1db49e903fe9d050827305a4a","5ebf9e4796f6372279220a4050ca7d66d556662d","9a686c93d734783a6e6013e0fb6086a43a36fba1","7ab31b1e9e7c7bff0126c94135eaaced70aebf3c","a9eca2c01ccf4c7aabf3ca45479f8eec0aa90f8a","2e4a653ec68c06fa29872316a7055e6312962ac1","cce8a26c6ae1b0ff6b2d6ebb1080ec18f1893453","495cad9cadcf9c951636166d5a961262afcb6ac0","fcf9b65eb8be8068916acc6ba6136e3dca1f8505","dd1138fc3a0f4e73791912d7aefde8e9abb7d90f","8f48b79997e02424b359bd610d9af09ed6d72a11","19fffd1d626e003a89641e3e689c55b457db9f57","9da974f420c86fa271581382b7ca173680810b3e","114eba64e1d8d5a4f1c251a588b73b3ae8b6122e","3af6be80c967a55ec1aab04171990ec35fba32d1","9d330ffb98d3f25320c97d333a106166e4458297","df2697a84ede0bc4077d7dbeeb191c21d8739c0a","1f5bd5d4a58b43b1ab362aef5f7f8daa17db6bd4","15c4d6c999911703de3b139aff075b8884b73a19","74c0f9b882020f171bd8bece3af6bf9ee7b2da5e","a031dfa21517462d7fe29c2f38a20e9909efb25f","dfd83890b2585c93990d8bb272084bac5735ffc8","fb73b2f2ff08a08b6e0af398558cc26f28298ad3","588fc98b6f2212d923adf0960a75d4611c4e5434","59c8c2bf01aa0617e393adb6f45b9a9153263fa9","d5e8e721b1eb5d0dd7d30178c97384d16e904c8c","7c38665d228617fab0ac224502ca97f12a0f56a1","d2a92452c31456c9bff42cdfb41d1848bd998567","5a3ad06c2016f9c24e3f34a671b01543ccc2b454","6d30b9020a1b4eb4e46e0d47e374c3402b872748","4d1b3110fc7ce257e158153276c459a9e08258fb","a9d1650b1534610efe75d2ff6139c3157cb7a3b7","0c7479d6bee3e61fd34f4b7787ee08aafcfe82ab","e91f8baeb6c5c8c36dea47e4f264d8595571d23b","5879e7018c047a56acf8fc9221f961f2af04059c","71f89dc91b09ed8fcc5ee9427e393b4d96438c7b","1751983ccf73f8ea39c3d00d1329d105f53d8769","fe9f832f921211d499cce8cd1fa5707967b85cd1","fddf00224ff84f69e1f9ed5aefca4fb773b0b4d1","e8a7304ab918d4d82369af23145cbab3940b3655","80aee05dc0a5d6d560bae5cb3cb2053fda1d5a38","e2ea94f5b93cb95e540fbd5bbd06859c64de3810","0ac7503aaae4fc1c293ae6f020130c16383fee1c","9ce6d0a726abb7a208725181802ed119e3bce0a1","ec2e128231d1f97671530afff354e424b52c64f3","0f11246aae21b8df106dcab56b6ac4524b9e42d4","a8bbe643410c598ba95ccb178a446de61a91c172","1b7a06f17cd9f4b449d43d15e3f895343c39386b","14cd9fad01f9e1f895188461f5a2f8c6f2ab5916","5f29006b5be10a7b2dcb0a4775a0139ee2e57734","0b9458ecc9c8315f0bc68c26ffe845878822c502","ce29ded90f41f4b005c14dbd5cf9e7fa80b7c700","046e92366ee519fcdcaf911791cf34e519fda49c","eba7c44af6bdfeb8030ec641bc3e98861f6bf0f0","ec843dec4d71b52585c1c26386b7dcad035ad908","645380ec5c38e9edd0a41f5a02fe904ef76f5fa4","be3b49fcc6c9c6bfda1911a78b50d289dc920a4e","3ed1ef3e92ac93cbc8baab006f25b30e10a0d6f8","1deaf00082e15f6ae6e8563920f595b4b8322835","80ceb86e01d313543c91f25624af0f797c01f2be","c07d81346394bb93af459bc9d424047e85ad9216","c93b1ac6e1822746cff8ebaf34f6d134f4eea81e","3193391cefff7d036866ae68f5a8024bbf12dea5","5cbbe37b4ea0102f5a110fd91d074c3fb0c31776","13d02b8f6bdb0c44932152d20808ef9893f2ab3f","a05d6a337152b0e288ad2f86232180c746fa36c3","c85ba8de4cbce934e2d254792dcab07935600f46","2d1d57b13cd9984b311c5f5121a792d9fc583006","189239b17b68022a41336f781ed7adb73935abc7","d5c3adb732e36c8c31151b2509b52a84246bf65c","7e2364e7d3e85c62777908d98160691ae71d689e","e23d33d0365d6caaa6ea4446fc9134a28c34ef86","f8fffb93371cd175fa28e3e18df25bea7a9d7b36","bba13f207d14721d5330a565ed5503df427e3467","f78401e9570ef8bfe4229bce5a9b08d6a27b9bf2","4495356d201651d57367abc1cdf6e185a6eb225b","f8e8c2231f2010433a239052c70e005585d90151","27d742145a4beecf056b9e4089c6fee4b228e09e","ef0326a726dd3a6606c4274c96ddd5a0c7aeaf81","55f9e224d236f0e71c6853e6ca4648b8607242c1","0b3d4f084cb0f1bf53b54604eb314226b93abe76","69e825a9b41f5829696074b43ee9f2be00448571","bb129f4fdda6b070eee2a2e4dceffbdc6411d11a","91002f1cdb49e290f92ed48ec44e28ea0eed7123","b6c00a4715989f6e264d2112f2a68c313e44cb7a","e732243290cd00b3c56f89c2a2300a40e1ddbfc2","818cfbc1a9c1739396dd464dff8001a6c50ac87e","0c988249e7b4d2f688efbd9d7aceb9e03c4018e2","05842c782143d113be90083f5b689308e3936155","6cc6f221ddc313e3f107c7189e5fe30ffa7de0d9","24329038e64bf63ab93a02a583b728a41481b6c0","e1ed5b39ee604119da96a4dd142fb4fea365dfcd","41624a14e982bef693d5fbf4c0a500b0cd604d94","03837ccc724645fb330861b3da66671fb350da74","e05d7ee3685212df894dedb74b33879ba956a048","5ed29b5d96eacfd932d88d3f52f019deca38c4c9","867ba9c2ce7b2be5f31f541855bb1454765a2059","2d3bb08e00a46bff260d61ce812a35d70e267449","6c48c76d6bfef28e5b34073edf5db9fe9b027631","ee77987b1c94e299166b71e6352c3305aada82e8","2c139a83883433eb3e18def1172a20723d6b6870","a9c82809577ee702ba1f7d565ac682f11fb958d4","de2e49641cb795d7f18b8b07444024ff085ac4d5","a68c577e23e71412458536c56396b329a96afd53","0f3cec8ee97c8c2ae06d59fd6418efeda05ff2f5","19449099c77ceac5fd3362a03f37efa32444d8b2","3fe988e77f99923b1b664fe836c9a9bed52ac136","2a55f8cca65973f7f6e8e57a41f9eba50af1d93a","0020b07a64339e4c9bf674b96340d03542c0c394","11a445c3ada18ec97f4243ae1ddb20f86ead1a21","ec9d98996ce4d045ee881a1d2de44b79d9271a08","c6affaa7d22d04f080bf9eda1b4d5394a7d86a36","c4108ae030b23e57a044bbb138196d52560bae5b","8eb44adc5e78448ebba0b918f6b5319039750201","f3c9e4c082829d18273b8e5cb354bc15001e05fc","fdc1c33333cbfb6830b5d030580f6bd065ab0d01","b248c7f789e452c8a8e0318efc5003ceb107b448","4dc8884763575248e97e1e71f34b8a9819839a7a","32e0859c8e88eeada0f473691d5591909f4e950b","38d14c294a61920129491d6a7ef7ee85391e1e8c","44f8fad3a8dae66db4746c4a5088d655f6640521","6ea9dc3cbc2a1614fe33905e76e6e55b72b52ead","586883eb897535ed45f581781f050193b263b6dc","e1cbbc3584cf0a18d49b97f82fce8460a90a6cfe","6c684edbd06b8caad85eca4743792522141d2f77","422ee36f7adf17845a349d7760d7ca21462a792d","4032403dadd6791e392b4c9589fbc2cac1e481b9","d35369ddf6401a4138867898899cc2a31336a8a2","8fd8956b8e5b5879bbaedd9b72636778abe921b9","4477f9f4e66005890d2451d8419e4f39acbecbdd","a8a6a2141bfe304b3eb3f8d61485d633858281c6","0756fc40e5562ab54ee344a8a820c01ae5310bc2","ae612731584d5b22b623155d22e54583021698d9","929fc60aff8ac7b030468f9c3bcd33d0a312fa59","66c009925da90a8a38f862a5dd0b2927c40e540d","49f986867116fd709e6ffd4aaafc1b3b367dd3a9","bf8bdce953d868784b509cd6071a8ee166b69e31","d60f1934c8f9391d21051f3ba38d73d1a0bdfbb5","369dd9e4944494be61e0e6ef3c8e8e209d973df6","88930b91a9faf7789f4a9dd8186caacf6d90db14","ff2e84932538977c89ac5abed7dff5cbff35ef57","c2bc995b06e02759d8b7040451f3208337a71497","fe6622f3d2e8f5c0cf73bebb99d1f1ffb3779820","92f94a17555f73554e5f13ff374be2311bc536df","9bd0e83c3e4a089246d1b3330c4b4076ce50a0f4","b8cfc26b08ae5cc5309e10c1c0fdd94455fd158d","557d21d5496489dfa25bbc3cdcbe9dd3da8266e1","cb0350440733586e62781af1139cc5847edeebe1","8ab7730c6430c3af93087e8273713af615f99e56","575010dc3722cd6801c460622c291e112c74034b","85afce8738f5cc0cbbd0c639ae1ade8f18058141","4f76048a57d9c3585a287b2b06b94fcd5cbe5a51","f1a6b8695e7a5a33a5eb0a4a5fe319946ffafd8c","435e2cd34bddce7cfb472be8bdce201edd5fe35e","f6b945400473a9b54fa6be67c0399ef2c69ea749","abd54d9d66037eaaee8ec8007142979279cc0017","0ca3e5614777d887bdca7acc5b56ee365b24b4ed","b861e817eeca127063c91fff9e2c2da996fba022","ffd15ba6091f0a59864bdc6402c25b61692b300f","5dce98bad5d064f48e0afc3fac7ec518abdb977d","9290ba0ad68c2e956e428e48e8fb06662bc1dcf3","9ae7947d9b5ddeec9a1d88fca55511fb33374301","a1e3f7decdadb762362a35d5df04e2d811a82292","ce4d79928eff3fdb592ec39e48e86c096f79ab5c","3f756934c1aaf926db3e9eca91ac56adf9209e2b","e84781220c3c839f1f553ad995e660acfde7fb17","3700a63488c8d69dabc2b13dfa215e74ced365ff","6504ac3ea113318f199173369703dcc3dbc6f11d","05cb74cf2c7d8d9924513652375e11522336b81f","21a06ae10e2918b6e42dd640d12dafda0ffddb61","ac37814b0536b84d3e45f52319db40b93be9b992","bc22ca7b355754f2b740e33dff878b54692393f9","0e13fca51f936e44369607e5db338fa5e5590cea","c150e15d4bd37b2c7690b4031727e7f6c8d7ef85","dc9dccb78391c4f7bb6a2a1df5fa1971ce4e98ac","abc5ae1e495df1b19b838b1ee845b72c47c0fd57","4effd087c4c7c41d90791d4bf4853197f6b52886","1871a0d31c58a746bdf93083b657f05af460413c","89166b71003db1d9081743e10594b1c087892ba2","3277e595575c48a6061de83c312153b3cbeb9248","cdb0590b1161afed477c9ebd32f6d9c54853370f","eb2b110ccd9233cc0d6e666fa050d8eb3d525763","612383b2a1e90896f2a359ef7d67cb106e4baba4","e585c11a7dca9a91b9104c1b69ef2e58b3d29a54","24294fb64d0a7b099eb6c0536b17bba5bff1838d","5bebfcf2de80f058c093a23ca37d1792305260ed","80e7cec468e754e8e9eea2748a6edbf7adbf6b1c","f23076afb72d2ec9b98058686b9b6909a330d7ac","53780053b811cd856260ffb5a95a1c61f23534e8","e4f24836c58d62d8307c79137e59236b4c424230","a2bde7a945d465b63c5391057834fc9f218ca019","31933ccc7d73417b4ef3f3041c630c172425eca8","8bd7b759908ba79021678f27ef9e9fc2f7a8a3c1","2d44c5fa27ccd3ccc95e77b11cd3216293d99efe","b9f5a91eb0705efd3ada9a57ae32715d962a1e80","370c729fd36bb5dcdffe798779f613974165904f","6641ac87691635f34655323ee0eead31214aff29","d183c378ee008b8c3d47afabd5b9fa834837c87f","73915ff98c43dc565940bc96905e7f99cd4c454b","f49fa649a08efc8b05dbf7d705b520aae082d2e7","09cf218d91ede91fe7bf6248eea5cd96bf3fba4e","c4bf38f70e6305e78815423ff5c2f3724d4c26fe","9e3d44a6e2e3ea1054b3d134d99a685ca19241d4","ad53be13a54d5529180be88f8405cf4dd5fdbbc9","504dfef200f94175539f3337e3b77ed86050d126","68ae9b57178b065b82d3cc6b196b13424bfbac22","b5ca7177b2badb962ea6958a260f2392ad2a12e3","2f9ca37232567260a44be44392e7d35bf7b31fac","d6c7e2d89d6663bb25e16e81474e2dd73d3c5746","0a0ec72d4562cf9f575d0ea0007f955d7733b26d","21a6258b7223dd2e844e723db0747c0a0b02b4de","7d9e5c4831d0bfa5a688650c8df1569c417ab51c","3bdabcce672e2f5e8d5495f9c89ae0fb2a660bc3","f6e09460e751c9b1014bb9a9a3296398d874d242","b7225d2f6cb5af8bddc4230fe5807698e72c0313","d6523e7dd31d7b9f9ff82a72923ddeca6bc66504","de56dd0a8aa6ddea3803305a7eed67345ff9b29a","fe3ca119e3a4d3c5929424049c5fa2ff633651c1","54671b26ebd49884d185498c8eb55edc797a2651","c8c0edeabdbd8ad32ffac5e74aa65e01c87e7081","42b80a2365fe961814a049bdc102ca3fa1d3bf5e","b889b0395d753ef006e4c348a4e6ac4396f93dce","927408d046f5ad731ec16bba978ab5c32a772505","7f332a9292e92eaf294a10288d8eb43eaf9cdd07","cfb14fed0c57806a98e5d14942d0727f3a81e43c","e6f30ff9faa7d08d1211ed8bc37b218103e83068","a8088a60b70a7f07a270896a7e2f4d9a1f3f6d11","e3ab14486e8ee397f5442a2d14cc3717ed66318e","95a7a95220c9be2ba0a4ee29488f7959b23f63e9","eb78dc92d11a07a62eb060bdb853096a1a278eae","c6f38064c04a57c5fea5f3e74e0392e9e23d0fb0","29d05f63d83afaa775f7f2470e1db61ec5c7c34a","bb416f782329726adec210eea44583acb10d4f14","b6fbcb88b836fe1071f71be4cf522e963835f73b","dd777259b5e3f6e7e21cc0a201f29eea2a8fe198","df7e20cecbe25587d91c4811a28b7cb49df85c58","f5eac84442c77b00b8a3862839e636da740ea26b","20f9c974c2daaa73d7ae53821d72af9d7b47aea4","78fb47d2ac55ae1018448f570a12c0e7d4a89fa8","006993cbd3a00af32e6572e9cc066045c9bd1ad8","16b27061d80628e1771a9a8bd9aa16ff6c3b8f03","d1cd664557fa84d04736f751cacd19e9474632b5","c5fedc341ec37b77659e5548ff0d79b4990c5193","8760df8e6a7b4689ea2d644ed87fb611e3fa2c19","92896fd8f4b7448631ba9f70f357d439d03b68bb","2539fae0616d3bcefcf009fefac89fb626ab0e84","4dffc9ca93b66543eccefe734f34debb67a7de96","815737e9c913959da18c32b2c9da0c1d3e3d51b3","40434f2b8b09d5afe6047130cf28a2b5762a66b0","7a37a8cc0a29615773214c83a5cd44e753f670c5","0f37d09aa5c00c7774cf35cf4a94e3b44c69382f","54c4d1ef2cc60c17861ec84c354ab5433bc09bd2","54b2bcff05a86511967f455d998e29fbf46dc59b","342275ddd6d0e87df6f294bf54b9ecdfdcd5fdfc","31bb988409113e379666c95653285c1848f4e5bb","4894bf0f99e8d18c8da9944da517ce8ea8f0a923","f862c1285d9dbb681f22d68a206bbb0351619a11","504d24ebab0e76d7861a2d3a2814b03b1d4e7429","6ff15cca117f802ac95954dc30b5baa5380d57e4","a4f9c6d3ff09c3b348f780ee5cb2d5ff791bfab5","bbfc2acd876ccb32cf2f4d2449d9ea67f4053869","ecf0509148e926ce886c9f35efc7ba465e98a4db","228ed139605b0ac2eeafa8bd8a2d1c62f9bf5cde","7f06f16893cac0ccae8551b6825a65a46556cc00","f7cea8226c55b14e0440384ea7b7fb84d5ba7ce4","a24da2f969074a08058492e0cd8d6e00111b6d2e","976656decb2616bec29a8966556c8efe534f2b96","3a7bf51459fa8151d951001475dcf0cc56fbab21","6648c855885c787d45d72146dd120928bfcd71b9","982650d21009b1e7a22d63f25aeb0e8e4f7f2da0","f7dfc4b2189d1ba4c01b9c96c3270863f0bfb453","606899251436643322d7e07521f75d0b7053bfb5","9a6e30f766105d67330586e5d078cc31893615b5","d4530404179aa733bcae8ebee2dff0d93ccf9210","0c279a801c04169bc6525cd8fa150312dc367c52","f18096d3d4e5bdca137ed1110a023bff57842955","cab203fa216fbdbd2c0bfb346128eb309aa23e81","0feaf9af97ab613d7808e5bac21d1d90cea95c57","ced11e4e66832332eb929b3394d023fa887f351f","38afde85bf847e40e72ff64607000ee67eaa7bf5","987d3438d3962b8aba82dd04b756cc979d6d0000","daf1519e2c7abf271024e6ae7a8162027a8a9ae4","1d5fc787957a23ec7a029b2c35f93b597df8ce75","bf97c14c083fa4083f9c538df5bcb13743a5c6cc","9ef6009b26af72137ec0034e289ac8f2ffcb8e06","c3f4c142ca05f79e39775f2e4c1668f3329188f6","bf117394a6669ded342c282b17248e476a264ead","0d2d2c6fcb1e4864defdb94050816d3252b990dd","722e1c525b7e44e3d71ef0e56299a108d33d3850","c3663d8ce5560df26880a40dfe3162d597f7dabf","81ed2cbaf38b5a32cbd45bcb4c1e7cf70bc69eee","896de0463f3c0c8af0c26ffa981e495c8b1e175c"],"sites":["way:173084601","way:490743943","way:167912773","way:292118370","way:292118455","way:387221846","node:3217569206","way:152815646","relation:8161896","node:1789652385","way:426596865","relation:17670812","node:5670901132","way:1125838773","way:422672141","way:488845415","way:875558497","way:330787764","node:519029537","way:110239766"],"allow":[]};
if(typeof module==="object")module.exports=Holds67;

;
/* profile69.js */
// Public profiles use source links and freely licensed images.
const Profile69=(()=>{
 const places=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const inventory='https://kulturenvanteri.com/asset/cubuklu-merkez-halil-aga-cami';
 const pins={
  'way:689588138':{
   lat:41.1067756,lng:29.0821493,qid:'Q127418205',district:'Beykoz',neighborhood:'Çubuklu',
   address:'Mektep Sokak No. 8',alias:'Çubuklu Merkez Halil Ağa Camii',culture:'Osmanlı',
   links:[[inventory,'Kültür Envanteri']],

  },
  'way:397794442':{
   lat:41.121786,lng:29.069190,district:'Sarıyer',neighborhood:'Yeniköy',address:'Dirhem Sokak No. 1',
   alias:'Yeniköy Çarşı Merkez Cami',
   gallery:'https://yandex.com.tr/maps/org/yenikoy_carsi_merkez_cami/44109883562/gallery/',
   links:[['https://yandex.com.tr/maps/org/yenikoy_carsi_merkez_cami/44109883562/','Yandex Maps'],['https://www.menu-tr.com/istanbul/sariyer/cami/yenikoy-carsi-merkez-camii','Menu-TR']],

  }
 };
 function known(p){
  const o=pins[p.type+':'+p.id];
  if(!o||p.city||['private','no'].includes(p.tags?.access)||o.qid&&p.tags?.wikidata&&p.tags.wikidata!==o.qid)return;
  if(Math.hypot((p.lat-o.lat)*111200,(p.lng-o.lng)*84000)<=32)return o
 }
 function preview(){return undefined}
 function position(o){
  const m=o.meta||crops19[o.img];
  if(!m)return '50% 50%';
  const {x,y}=Framing19.fit(m,2.05);return (100*x).toFixed(1)+'% '+(100*y).toFixed(1)+'%'
 }
 const credit=o=>o?.provider69?'<span class="by69">'+esc(o.by)+' · '+esc(o.provider69)+'</span>':'';
 function sources(p,r,shownKE=false){
  const a=known(p),links=[...(a?.links||[])];
  if(r?.ke69&&!links.some(([u])=>u===r.ke69.url))links.push([r.ke69.url,'Kültür Envanteri']);
  else if(!shownKE&&r?.keId69&&!a?.culture&&!r.ke69)links.push(['https://kulturenvanteri.com/yer/?p='+r.keId69,'Kültür Envanteri']);
  if(r?.flickr69&&p.photos?.[0]?.img===r.flickr69.img)links.push([r.flickr69.url,'Openverse · Flickr']);
  if(a?.gallery)links.push([a.gallery,T('İç mekan fotoğrafları · Yandex','Interior photos · Yandex')]);
  const find74=Lookup74.search(p,r);
  if(find74&&!p.photos?.length){
   if(!a?.gallery)links.push([find74.yandex,'Yandex Maps']);
   links.push([find74.google,'Google Maps'])
  }
  const anchors=links.map(([url,name])=>link(url,esc(name)+' ↗')).join('');
  const rights=(r?.ke69||a?.culture)?link('https://creativecommons.org/licenses/by-sa/4.0/','KE · CC BY-SA 4.0'):'';
  const title=find74?.query||'';
  const q=encodeURIComponent(title);
  const external=find74&&!p.photos?.length?
   '<div class="refs69"><b>'+T('Görsel ara','Find photos')+'</b>'+
   link('https://www.google.com/search?tbm=isch&q='+q,'Google ↗')+
   link('https://yandex.com.tr/gorsel/search?text='+q,'Yandex ↗')+
   link('https://www.google.com/search?tbm=isch&q=site%3Ainstagram.com%20'+q,'Instagram ↗')+'</div>':'';
  return (anchors?'<div class="refs69">'+anchors+rights+'</div>':'')+external
 }
 // Local punctuation and generic religious suffixes cannot distinguish sites.
 function normalized(name){
  return places.fold(name||'').split(' ').filter(w=>!['camii','cami','camisi','mosque','mosquee','mescit','mescidi','masjid','moschee'].includes(w)).join(' ')
 }
 function nearby(m,entities,wdValues){
  const names=new Set(m.aliases.map(normalized).filter(x=>x.length>=4&&!/^(merkez|yeni|central|grand|isimsiz|unknown|unnamed)$/.test(x)));
  const hits=Object.values(entities||{}).filter(e=>{
   const pt=wdValues(e,'P625')[0];
   if(!pt||!Number.isFinite(pt.latitude)||!Number.isFinite(pt.longitude))return false;
   if(Math.hypot(pt.latitude-m.lat,(pt.longitude-m.lng)*Math.cos(m.lat*Math.PI/180))*111200>50)return false;
   if(!wdValues(e,'P31').some(t=>['Q32815'].includes(t.id)))return false;
   const ids=wdValues(e,'P10689');
   if(m.key.startsWith('way:')&&ids.length)return ids.some(v=>'way:'+v===m.key);
   return [...Object.values(e.labels||{}),...Object.values(e.aliases||{}).flat()].some(a=>names.has(normalized(a.value)))
  });
  return hits.length===1?hits[0]:null
 }
 // Require the same uncommon name and a matching city tag before showing a
 // Flickr candidate. Plain name matches stay as profile links only.
 function flickr(v,m){
  const title=places.fold(v.title||''),city=places.fold(m.city||'');
  if(!m.city||city.length<4||!v.tags?.some(x=>places.fold(x.name||'')===city)||normalized(title).length<6||!m.aliases.some(n=>places.fold(n)===title))return;
  if(!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee/.test(title)||/interior|inside|salon|mihrap|mihrab|carpet|detail|avlu|ic mekan/.test(title))return;
  if(!/^https:\/\/live\.staticflickr\.com\/\d+\/\d+_[\w-]+\.jpe?g$/i.test(v.url)||!/^https:\/\/creativecommons\.org\/(licenses\/by(-sa)?|publicdomain\/zero)\/[1-4]\.0\/?$/.test(v.license_url))return;
  if(!Number.isInteger(v.width)||!Number.isInteger(v.height)||v.width<640||v.height<380||v.width/v.height<1||v.width/v.height>2.6)return;
  return {provider69:'Openverse · Flickr',by:String(v.creator).slice(0,80),license:v.license.toUpperCase()+' '+v.license_version,link:v.license_url,
   title:String(v.title).slice(0,120),img:v.url,url:v.foreign_landing_url,meta:{x:.5,y:.48,w:v.width,h:v.height,quality:.65},facade65:true,candidate69:true}
 }
 return {known,preview,position,credit,sources,normalized,nearby,flickr}
})();
if(typeof module==='object')module.exports=Profile69;

;
/* photo73.js */
// Shared by the bounded survey and interactive lookup. No direction inference.
const Photo73=(()=>{
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const fold=s=>P.fold(s||'');
 const mosque=/\b(?:cami[i]?|camisi|mosques?|moschee|mosquee|mesci[td]i?|masjid|musalla)\b|مسجد|清真寺/;
 const detail=/\b(?:interior|inside|inneres|interno|innenansicht|innenraum|interieur|ic|ici|icinden|cemetery|mezar\w*|hazire\w*|sadirvan\w*|cesme\w*|gate|door|kapi\w*|ablution|abdest|carpet|sign|plaque|map|vitray|kitabe\w*|minaret\w*|minare\w*|turbesi|dome|kubbe\w*|tile|window|view from|fountain|courtyard|mihrap|mihrab|tomb|plan|aerial|sketch|entrance|panorama|museum|detay|detail|clock|ceiling|wall|inscription|prayer|tavan|kalemisi|avlu\w*|sokak|vakfiye|street|grave|banyosu|muvakkithane\w*|restoration|construction|cizim|tramvay|mezarligi)\b/;
 const weak=new Set('the der die das la de of al el central grand merkez buyuk yeni old yeni sehit sultan fatih ulu eski bey ana carsı carsi isimsiz unknown unnamed mosque turkiye istanbul turkey hazreti hz mahalle mahallesi pasa hoca haci aga mevkii koy koyu'.split(' '));
 function terms(s){
  return fold(s).replace(/\b(pasha|pascha)\b/g,'pasa').replace(/\bmehmed\b/g,'mehmet').replace(/\bahmed\b/g,'ahmet')
   .replace(/\b(?:mosques?|camii?|camisi|moschee|mesci[td]i?|masjid|mosquee|musalla|mahallesi|serifi|merkez|m[.]?h|the|of)\b/g,' ')
   .split(/ +/).filter(Boolean)
 }
 const core=s=>terms(s).join('');
 function distinctive(n){return n.some(t=>!weak.has(t)&&t.length>=4&&!/^\d+$/.test(t))}
 function identity(name,title){
  const a=terms(name),b=terms(title);
  if(!distinctive(a)||!a.length)return 0;
  if(a.join('')===b.join(''))return 4;
  // Permit joined or separated words, never a partial match inside another name.
  for(let i=0;i<b.length;i++){
   let word='';
   for(let j=i;j<Math.min(i+a.length+3,b.length);j++){
    word+=b[j];if(word===a.join(''))return 3
   }
  }
  const tokens=a.filter(t=>!weak.has(t)&&t.length>=4);
  return tokens.length>=2&&tokens.every(t=>b.includes(t))?1:0
 }
 function distance(p,g){
  if(!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||!Number.isFinite(g?.lat)||!Number.isFinite(g.lon))return Infinity;
  return 111200*Math.hypot(p.lat-g.lat,(p.lng-g.lon)*Math.cos(p.lat*Math.PI/180))
 }
 function score(m,page,review=false){
  if(page.ns!==6||!/^File:.{1,215}\.(?:jpeg|jpg|png|webp)$/i.test(page.title))return 0;
  const title=fold(page.title.replace(/^File:|\.[^.]+$/g,''));
  if(!mosque.test(title)||detail.test(title))return 0;
  const d=distance(m,page.coordinates?.[0]);
  if(d>(review?145:85))return 0;
  // Preserve qualifiers that separate two nearby places sharing a district name.
  if(!review){
   const qualifiers=/\b(?:eski|yeni|kucuk|buyuk|merkez|carsi)\b/g;
   const a=fold(m.name).match(qualifiers)||[],b=title.match(qualifiers)||[];
   if(b.some(t=>!a.includes(t))||a.some(t=>t!=='merkez'&&!b.includes(t)))return 0
  }
  const level=Math.max(0,...[m.name,...(m.aliases||[])].filter(n=>typeof n==='string'&&n.length<=110).map(n=>identity(n,title)));
  if(!level||level<3&&(!review||d>50))return 0;
  return level*20+Math.max(0,24-d*.28)+(/\b(?:exterior|facade|dis cephe|disaridan)\b/.test(title)?7:0)
 }
 function rank(m,page,convert,review=false){
  const s=score(m,page,review);if(!s)return;
  const o=convert(m,page,'exterior');
  if(o?.kind!=='exterior')return;
  const ratio=o.meta.w/o.meta.h;
  return {value:{...o,candidate69:true},score:s-10*Math.abs(Math.log(ratio/1.8))+Math.min(o.meta.w,1600)/400}
 }
 return {score,identity,core,distance,rank}
})();
if(typeof module==='object')module.exports=Photo73;

;
/* lookup74.js */
// Public photo links never become pixels or evidence. Search uses the selected
// building and its locality, never the visitor's position.
const Lookup74=(()=>{
 const M=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 const key=p=>p.type[0]+p.id;
 function record(p,s){
  const h=Fast70.valid(p,s),g=h?.gallery74;
  if(!g||g.key!==key(p)||!g.name||g.name!==M.core(p.n)||
     s.r?.tags?.name&&g.name!==M.core(s.r.tags.name)||
     M.distance(p,{lat:g.lat,lon:g.lng})>28||
     !/^https:\/\/yandex\.com\.tr\/maps\/org\/[a-z0-9_-]+\/\d{5,16}\/gallery\/$/.test(g.url))return;
  return g
 }
 function preview(){return undefined}
 function page(p,s){
  if(s?.auto&&!s.r?.mismatch&&Live67.eligible(p)&&!['private','no'].includes(s.r?.tags?.access)){
   const pin=Profile69.known(p);
   if(pin?.gallery)return pin.gallery;
   const ref=typeof Local71==='undefined'?null:Local71.match(p);
   if(ref&&!s.r?.tags?.wikidata)return ref.url+'gallery/'
  }
  const direct=record(p,s);
  if(direct)return direct.url;
  const h=Fast70.valid(p,s),k=h?.heritage74;
  if(k&&k.key===key(p)&&k.name===M.core(p.n)&&h.q&&h.k&&(!s.r?.keId69||s.r.keId69===h.k)&&/^[a-z0-9-]{1,160}$/.test(k.slug))
   return 'https://kulturenvanteri.com/asset/'+k.slug;
  return Fast70.source72(p,s)
 }
 function search(p,r){
  if(!Live67.eligible(p)||!p.n||!M.core(p.n)||r?.mismatch||['private','no'].includes(r?.tags?.access)||/^(unnamed|isimsiz|unknown)\b/i.test(p.n))return;
  const place=typeof Turkey20==='undefined'?null:Turkey20.region70(p);
  const area=place?.area||[p.tags?.['addr:city']||p.d,p.tags?.['addr:district']];
  const fields=[p.n,area[1],area[0],p.cc].filter(v=>typeof v==='string'&&v.trim());
  const query=[...new Set(fields)].join(' ').slice(0,180);
  return {query,google:'https://www.google.com/maps/search/?api=1&query='+encodeURIComponent(query),
   yandex:'https://yandex.com.tr/maps/?ll='+p.lng.toFixed(6)+'%2C'+p.lat.toFixed(6)+'&z=17&text='+encodeURIComponent(query)}
 }
 return {record,preview,page,search}
})();
if(typeof module==='object')module.exports=Lookup74;

;
/* local71.js */
// Site-specific links are separately reviewed. A photo or registry match never supplies a bearing.
const Local71=(()=>{
 const host='https://kulturenvanteri.com/asset/mihrisah-camii';
 const guide='https://uskudar.bel.tr/userfiles/files/%C4%B0STANBUL%20CAM%C4%B0LER%C4%B0%20C%C4%B0LT%201__compressed.pdf';
 const municipality='https://sariyer.bel.tr/ckuploads/ckfiles/CUMA%20NAMAZI%20KILINMAYACAK%20CAM%C4%B0LER%20L%C4%B0STES%C4%B0_55c6bb96-451b-4138-9785-9002fd00aa08%20%281%29.pdf?time=1590671719816#page=2';
 const m={"keys":["e2185357","w304049514"],"title":"Reşitpaşa Mihrişah Sultan Cami","lat":41.10336,"lng":29.046241,"url":"https://yandex.com.tr/maps/org/resitpasa_mihrisah_sultan_cami/73865000495/"};
 const byId={w304049514:m,e2185357:m};
 const alt={e39607:['way',397794442],e1854682:['way',689588138]};
 const key=p=>p.type[0]+p.id;
 const alias=k=>byId[k]?'Reşitpaşa Mihrişah Sultan Camii Reşit Paşa Camii':'';
 function match(p){
  const ref=byId[key(p)];
  if(!ref||!Live67.eligible(p)||p.tags?.wikidata||!['way','eren'].includes(p.type))return;
  const name=Profile69.normalized(p.n||p.tags?.name);
  if(name&&!['mihrisah','mihrisah sultan','resitpasa mihrisah sultan','resit pasa'].includes(name))return;
  if(Math.hypot((p.lat-ref.lat)*111200,(p.lng-ref.lng)*84000)<27)return ref
 }
 function preview(){return undefined}
 function extra(p,s){
  const h=Fast70.valid(p,s),m=match(p);
  if(!s||s.r?.mismatch||['private','no'].includes(s.r?.tags?.access))return {};
  return {area:h?.area,book:h?.book||Fast70.directory81(p,s)?.archive,site:m&&!s.r?.tags?.wikidata?m:null}
 }
 function notes(o){
  const a=[];
  if(o.site){
   a.push(link(o.site.url+'gallery/','Yandex Maps ↗'),link(host,'Kültür Envanteri · CC BY-SA 4.0 ↗'),link(municipality,T('Sarıyer Belediyesi · 39. kayıt','Sarıyer Municipality · #39')+' ↗'));
   a.push(link(guide+'#page=564',T('İstanbul Camileri I · s. 564','İstanbul Camileri I · p. 564')+' ↗'))
  }
  if(o.book)a.push(link(guide+'#page='+o.book.page,T('İ. H. Tanışık · İstanbul Camileri I · s. ','İ. H. Tanışık · İstanbul Camileri I · p. ')+o.book.page+' ↗'));
  if(o.area)a.push(link('https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k',T('Mahalle · erenfazlioglu','Neighborhood · erenfazlioglu')+' · Apache 2.0 ↗'));
  return a.length?'<div class="refs69 references71">'+a.join('')+'</div>':''
 }
 return {alias,match,preview,extra,notes}
})();
if(typeof module==='object')module.exports=Local71;

;
/* fast70.js */
const Cards75=["istanbul75-5480c86568218e15.json","istanbul75-d17ab293162337b7.json","istanbul75-027f07d36990f016.json","istanbul75-c6d67b0a5309a9e2.json","istanbul75-bf6c56f49c17a37a.json","istanbul75-191910d0b765be01.json","istanbul75-05ee36df122c6c15.json","istanbul75-dca55c7e8a90e667.json","istanbul75-8e185d0f6c548a97.json","istanbul75-5f5f575505dcfa1a.json","istanbul75-6de2b8a09cdec706.json","istanbul75-6f47b1b6acf7100f.json","istanbul75-80fb81cd6da798a2.json","istanbul75-d5db8595f3972c0a.json","istanbul75-a78a16c8463bdd3e.json","istanbul75-51e7ece5659d4860.json"];
// Only fetch on selection. Cache compact metadata, never photo bytes or directions.
const Fast70=(()=>{
 const photoTools=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 const pending=new Map();
 const key=p=>p.type[0]+p.id;
 function valid(p,s){
  const h=s?.hint,r=s?.r;
  if(!s||!h||r?.mismatch||!Live67.eligible(p)||['no','private'].includes(r?.tags?.access))return;
  if(h.q&&[p.tags?.wikidata,r?.tags?.wikidata].some(q=>q&&h.q!==q))return;
  if(h.match&&Profile69.normalized(p.n)!==h.match)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=45)return h
 }
 function fetchIndex(file){
  if(!pending.has(file))pending.set(file,fetch(file+'?v=128',{signal:AbortSignal.timeout(5500)}).then(r=>{
   if(!r.ok)throw Error('unavailable');
   return r.json()
  }).then(data=>{
   if(!data||typeof data!=='object'||Array.isArray(data)||!Object.keys(data).length)throw Error('invalid index');
   return data
  }).catch(()=>{pending.delete(file);return {}}));
  return pending.get(file)
 }
 // The national file is keyed by exact OSM object, never by a mosque name.
 async function local91(p){
  if(!Live67.eligible(p)||p.lat<35||p.lat>43||p.lng<25||p.lng>45||!Number.isSafeInteger(+p.id))return;
  const pack=await fetchIndex('local91-'+(+p.id%16)+'.json');
  const row=pack.items?.[key(p)];
  if(!row||!(Math.hypot((p.lat-row.y/1e6)*111200,(p.lng-row.x/1e6)*84000)<=45))return;
  return {...row,files:pack.files,dates:pack.dates}
 }
 async function national(p){
  if(!Live67.allowed(p)||p.lat<35||p.lat>43||p.lng<25||p.lng>45)return;
  const h=(await fetchIndex('profiles91.json'))[key(p)];
  if(!h||!/^Q[1-9]\d+$/.test(h.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=45)return h
 }
 async function load(p,partial){
  if(!Live67.eligible(p)||p.lat<40.75||p.lat>41.65||p.lng<27.8||p.lng>30.1)return;
  const id=key(p);
  // A missing or corrupt shard falls back to the original two indexes.
  if(typeof Cards75!=='undefined'&&Number.isSafeInteger(+p.id)){
   const name=Cards75[Number(p.id)%Cards75.length];
   const group=await fetchIndex(name);
   if(pending.has(name))return group[id]
  }
  const [base,local]=await Promise.all([fetchIndex('istanbul70.json').then(data=>{
   if(data[id])partial?.(data[id]);
   return data[id]
  }),fetchIndex('istanbul71.json').then(data=>data[id])]);
  if(!local)return base;
  if(base&&(local.x!==base.x||local.y!==base.y))return base;
  return {...base,...local}
 }
 // An alias can reuse a reviewed exterior only. Never inherit other facts.
 function cover72(p,s){
  const h=valid(p,s),m=h?.cover72;
  if(!m||!m.name||Profile69.normalized(p.n)!==m.name)return;
  if(m.q&&[p.tags?.wikidata,s.r?.tags?.wikidata].some(q=>q&&q!==m.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)>35)return;
  return m
 }
 function cover73(p,s){
  // A rejected Wikidata entity has no authority over an independently
  // reviewed local image. Keep all entity-derived details quarantined.
  let h=valid(p,s);
  const r=s?.r;
  if(!h&&r?.entityMismatch73&&r.mismatch&&s.hint?.cover73?.record===key(p)&&
     (!r.tags?.name||photoTools.core(r.tags.name)===photoTools.core(p.n))&&
     (!p.tags?.wikidata||!r.tags?.wikidata||p.tags.wikidata===r.tags.wikidata))
   h=valid(p,{...s,r:{...r,mismatch:false}});
  const m=h?.cover73;
  if(!m||m.record!==key(p)||!m.name||photoTools.core(p.n)!==m.name)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)>32)return;
  return m
 }
 function source72(p,s){
  const h=valid(p,s);
  const live=s?.r?.ke69;
  if(live?.gallery72&&s.auto&&!s.r.mismatch&&Live67.eligible(p)&&
    !['private','no'].includes(s.r.tags?.access)&&live.qid===s.r.tags?.wikidata&&live.ref===s.r.keId69&&
    (!p.tags?.wikidata||p.tags.wikidata===live.qid)&&
    Math.hypot((p.lat-live.lat)*111200,(p.lng-live.lng)*84000)<=55&&
    /^https:\/\/kulturenvanteri\.com\/asset\/[a-z0-9-]+\/?$/.test(live.url))return live.url.replace(/\/$/,'');
  if(!h?.source72||!/^[a-z0-9-]{1,160}$/.test(h.source72)||!h.q||!h.k)return;
  if(s.r?.keId69&&s.r.keId69!==h.k)return;
  return 'https://kulturenvanteri.com/asset/'+h.source72
 }
 function directory81(p,s){
  const h=valid(p,s),m=h?.directory81;
  if(!m||m.record!==key(p)||!m.name||!h.guideName73||h.guideName73!==photoTools.core(p.n))return;
  if(s.r?.tags?.name&&h.guideName73!==photoTools.core(s.r.tags.name))return;
  if(m.q&&[h.q,p.tags?.wikidata,s.r?.tags?.wikidata].some(q=>q&&q!==m.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=25)return m
 }
 function profile81(p,s){
  const h=valid(p,s),m=h?.profile81;
  if(!m||!m.q||m.q!==h.q||!m.name||m.name!==photoTools.core(p.n)||!Number.isSafeInteger(m.id)||m.id<1)return;
  if(s.r?.tags?.name&&photoTools.core(s.r.tags.name)!==m.name)return;
  return m
 }
 function credit(surface='about'){
  const [title,copy,action]=({
   tr:['Geliştiren','Kur’an’daki kelimelerin köklerini ve anlamlarını Güzin Göksu’nun yazılarıyla keşfedin.','Yazıları oku'],
   de:['Entwicklung','Güzin Göksu über Wortwurzeln und Bedeutungen im Koran.','Beiträge lesen'],
   fr:['Développement','Güzin Göksu explore les racines et le sens des mots du Coran.','Lire les articles'],
   ko:['개발자','Güzin Göksu의 글로 꾸란 속 단어의 어원과 의미를 살펴보세요.','글 읽기'],
   'zh-Hans':['开发者','阅读 Güzin Göksu 的文章，探索《古兰经》中的词根与词义。','阅读文章'],
   'zh-Hant':['開發者','閱讀 Güzin Göksu 的文章，探索《古蘭經》中的詞根與詞義。','閱讀文章']
  })[Locale52.current]||['Developed by','Explore the roots and meanings of Quranic words with Güzin Göksu.','Read articles'];
  return `<div class="creator70"><img src="qible.svg?v=71" width="34" height="34" alt=""><div><small>${title}</small><strong>Güzin Göksu</strong></div></div>
    <a class="roots134" href="https://guzingoksu.com/?utm_source=qible&amp;utm_medium=referral&amp;utm_campaign=koklere_donus&amp;utm_content=${surface}" data-editorial79="${surface}" rel="noopener noreferrer" target="_blank">
      <strong lang="tr">Köklere Dönüş</strong><span>${copy}</span><b>${action} <i aria-hidden="true">↗</i></b>
    </a>`
 }
 async function photo101(p,record){
  const o=(await fetchIndex('photos101.json'))[key(p)];
  return o&&o.q===record.q&&Live67.permitted(dbKey(p),o,'exterior')&&Evidence9.photo(o.img)?o:null
 }
 async function photos102(){
  const {hashes}=await fetchIndex('facades102.json');
  return Array.isArray(hashes)?new Set(hashes):null
 }
 return {photos102,photo101,local91,national,load,valid,directory81,profile81,credit,cover72,cover73,source72}
})();
if(typeof module==='object')module.exports=Fast70;

;
/* live67.js */
// Resolve one public building at a time. Source coordinates are never device coordinates.
const Live67=(()=>{
 const E=typeof Evidence9==='undefined'?require('./evidence9.js'):Evidence9;
 const D=typeof Discovery12==='undefined'?require('./discovery12.js'):Discovery12;
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const profile=typeof Profile69==='undefined'?require('./profile69.js'):Profile69;
 const photos=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 // Back off only the host that signaled a limit. Other sources remain usable.
 const cooldown=new Map();
 const rules=typeof Holds67==='undefined'?require('./holds67.js'):Holds67;
 // Rejected V66 covers: indoor view, hidden facade, unclear building and name conflict.
 const rejectedCovers=new Set([
  // V73 rejected as covers only. Interior evidence is independent.
  'c9c47fe4dc61f4e8cc5a2917aaf7c196618debee',
  'b5af505ec807b704805f7a34d0af1e06389442bc',
  '380e5e3ef137fca150789822644a9914897ed97d',
  'e3fead5ff7bc85e1638d5ea4a4f123b087cbc45f',
  'c0911f60c9bfac4dabe792ba4c878a9f0e6a19fd',
  'be7510de9df96fc7c9e88cc82d3f152f43ff42bc',
  'ced1626bd2ca56828780af8c9848283849c6cd57',
  'e1da793f70da99157f8eeb14769f896622859535',
  'c7bdf0bd7abb3f6a63ae914a0289dabc9f28ceaf',
  '025682105dbde038614276cd041ff50fc699b423',
  'c919a59a8de55417d416fb773a39be218ac0d380',
  '9f6d0dac564e38dc54a00b3737828c53c9825b4e',
  '6641b11fb8796cdb2ed70d6865a114942e4fcb41',
  '3ba8979347cdb9c8206ee8a6182f53e48d327064',
  '394a2ae2db8d42a663e2728829599852bc9699cf',
  'f349cd94641b9ed5557a768e94421f3fd45aa58b',
  'c190e57416e254eb3efaeb171095104a6644b4e0',
  'f3c5c1fbf1a496685d47d08da5e3b817971b0edd',
  '376c1bcc6a82e1a2bea8a6fb4e76d0d6b2f48cdc',
  '0564dee63b7522fec9f0016e37f50d84cff5a9fc',
  'c9fd5a50688c23af21843b142d4de1df99512004',
  'af27012cf96f637f4218827f6a193244f90dfcf8',
  'c911329eb96a97a0448c7b2c23f2100b2208d281',
  '2551949a9a58bd8d10582c259990827ba11e75df',
  '67641f6702c7c01c298f954eb2c8c92a00e60e00',
  '1f7243e5b4e24cd9d8e46f54354fb53d34131325',
  '33a1c8ca7a5ba5e9ecc120a85523d93a463e2074',
  '6fb9d28d144cdfa4d30b500ef53f8c9d08f0852d',
  '63b2ec3e07361dacf23637457174a8b84cc0f050',
  'e00dff7e5b16ced6122b2ef1fdf42dc899cbe7d7',
  '10e5aaede00e207133ddaea07b6a88f7d3bbb51b',
  '0c48fa712f6862dd0d2f236f4d0d340cae557e28',
  '082f2ba93182eba9c4ccaf4b3f8392c76127a51e',
  '84ba15a3861c9fbfff1736bee104a59c26a257fc',
  'c1da54b37a765732f7ebf9700c47a6470a7d4b08',
  '65164be8c8efb1d46b2683ed2649422acc9c6579',
  '4697678523d4211686d013345138e0db94440a2d',
  '2f0943d1fac4d0362772c1d6e0f514ae660d2490',
  '8c5a44b78d6c8ae42ac57db2616155a71293016f',
  '9c0ee67b1dc6741311e867d82a7f0f60284637c0',
  '0b326b5a2a76d6bfc464f5e0e6cfba4463989f24',
  '59d47c61175c7b2ab4d99a246789fd84475e50e6',
  'f8c96cdc2db754b98714ad8a8c7555e09a17b5dc',
  '640ca66c40d83624e06cd0bc32b41c042950a4c1',
  '08117ce2370a277c12c3fc1e22f2f9ebb9be8562',
  '72ce123fd25f80ca3a70940614b7a06545ab581d',
  'f6132cb7f0c0a0159252a97254eeec59285b2d41',
  'e3990e9523c40921a771053a65db808fdb2b411b',
  'f62682a0ddced7f1e515febc815a1a8c9d633baa',
  'c319340160c0a00ee8fc72d66fa768f163266222',
  '08aef4bd4d65675ae3503b1c85b0a94fd8a3a3f4',
  '170fc918b5fa8232652ff58484431a14d4641180',
  '8f89ef2154deffdc696b8e688244c93e8b71ab77',
  '0c7285bfd0b81c22c0bddc52d1d4c25051478c7e',
  '1fdfa2b44d2b600ec65a7728bf7ab09f638cdb03',
  '51ce8f6462893a3fac9e22e4d1aacdc33f64354f',
  '167f55e4c42041aa481c859c5952208ed62cd12f',
  '8c829dc74b0980553819619eb0664fc2c4b03721',
  '00c880b1c79eda1040f9ab1a6ece7b8356ba1b6b',
  '683104e4367799801e78bc7466d062b6a98ac447',
  '11eab3aaadf02546d91d48bf7638ddae8b316e3b',
  'f36027ba5820d518b1fc8d1064c0a3c1553c3487',
  '078c61196ac37b515a14f2e3266a17cb5bf84d16',
  '85cf09aeb07cbb0e88283dbd03a46730ed5c86c2',
  'defdc8fd3643364c3aeeec688519aef867dc464b',
  '3bdbb2732116c1d689a1aa0970e32fac9a02853c',
  '6534df7141fd95d631dbc1e6e14db29b12b9b353',
  '629977595d60b4a045b5feae9f10fc72ea1058e3',
  'aa9ef9bf6f0082485d66d01f60d06f6c0900dde5',
  'c459bac7fdd403cd985e7560a95bf7b40a1ae8f5',
  '05ae3f05f2547aba2c9fde271d38b49c02cc5e90',
  '3e9139f4a12774932c4d61da42f46b48de9a8155',
  '9089047d7fc3591713f7717f08e225c94a66d90a',
  'c9a5ec301654e116f23d258bec06791fb4b85208',
  'a2dd46aa4e5b33682ece4573f361f41699a05473',
  '1c2f014dc1934ba7357f5e67c233a99be43ebadd',
  '38de4c08a5ff50b5c54565310ae756543e83b8a9',
  '29d390b9e202a45ef8d61760439961f730b5f74c',
  '065e664778ca10fa29852aacd042753e3e72c9f6',
  'bb6234c76cfe4e5b6d3c670a021b0ea1606ab16a',
  '727c84a3e771ec2572a39abb1eeba3798ffaf48e',
  'a42d7793d4199a1698a5b67c6dc20bdc82f88139',
  '53137e016a9cd56e975438ee1aad297208fc944d',
  '1279f859a0041d72b5de19e23001811755b0c247',
  '6aefd2806ecab1a911f8489d8c997569160c2114',
  '3f39f4dd32f6297e391b5322c7b1170c3b7b8f9e',
  '32611eb3c39ad7aecdd0f6bf53eb54e8d4f13bba',
  '96f1e86f710e97c563aa09783105ddc1309f5032',
  '141c8a26c7e2160e7e255b9d7c8ce46d6d3f0006',
  '89f5ccba54c93b09176f4825a77ae325059f5db8',
  'bc23aa4dd92f9285c4c355823b7ec8328bf50dcd',
  '1ecc0f44414628246ed8be2fa7b081f04cd47931',
  '185ed271c9cd49cc8c6a3f88531268ebf5380dcb',
  '0486d7e86cbca743223332dfd9eb107bac407269',
  '38a798c603891374887ae75d2e8a488fac1d0227',
  'a0fb3feb7663c6a106eb082d73bfc71209bc5559',
  'e18668234a71dc8084c1042919a398161f25cdc4',
  '9e91472a22d6af56cbbeb053a439d5b00433ce78',
  '2bdc2d446f21582fb1138b1100b9d82fae072485',
  '3d53f71000d42413113cc34638e04067bcead054',
  // V72 reviewed detail and interior photos. Only block use as covers.
  '531d15c7bd98105aaa8af993a6e1af32f61b65cd',
  '822e96a20df93dfc24fb8c7259e448f15caaf158',
  'c1289e415304bb2255bcfbf0c59480300eacb21a',
  '588fb525c9900a0ea96f4d1eb84e7855ad24c296',
  'd2690f3667a648527dfe7eb59f35c5d8b3ed31fe',
  '2c749bcbca2b6038f18149c60ccde353c25e956f',
  '9affd829f1d9dea3c73d2b58fe10d365328da877',
  '5f1190e41a3d42dfb1ef39c7f26f18023063dc00',
  '06a85e5d929d3270335befd1b69385876493809f',
  '4fadbd2564b1714b9674c06bc2b72dc8b7244af6',
  '3f4cd1c2ee2d086c4f20e38cfaa991325fe46504',
  '01b9d90c0aaa82f68962e675998e66c2e4ed152f',
  'ce613ca28aaf05d21d0e347cc1a8c2c2ac9144f3',
  '5e69610310af04caf74748d6169b39c6961db17f',
  'afaf922799dd399b5cb289933e9cd66b686b2225',
  '7b1f2000853ab60effdd076b0abc3dd5838839f1',
  'c8cc41cb0ca67e71a215e26f890410f30d84fbe1',
  'f9082007316915ec302c4ce4466d93da4876babd',
  '6daf829ca6bd41323bb25030596a6fad44b90069',
  '7bfcfd71619efda19ca7d49f9eaaf66bf9c95443',
  '423fb1d6dbd89fd517fc67cbbd3096b87773a3fb',
  'd75877769d999767f49829ad38be11236e07ba88',
  'd628b238381b481cc2fd6bb5acb0e96153aaea3a',
  'fa972131d7b827b872f686110b312b3640cb302f',
  '6cab8318ea57ca5f60c20b4597d36e6de4b7821f',
  '90cb4041978048f48a1334be6822e4e0caeedc61',
  '10c933834462a5d6c026fb1f0f5f8211aad60ad6',
  'b4f5e0404269f74cea014fb250e37999bf1d42ab',
  '028f4e44b679e5486d98b1e3e5d0fd923a4de8cc',
  '06d8d88fb41546ccbb6249947a6602d060c15845',
  '1d3b8e2eefac52fb945810cc49bd0afc4d64356d',
  '97da282865bca0c4a5fc8b402dfaf0a676a8ce40',
  '36a80d8b3ee90fbb9226d005a2ffccdf65f90ef5',
  'a660ad236f299142327219695cbf8fb342967474',
  '15c71e9806a043081fce123507bcf6fe58231663',
  '27f9704f70a5ecaf3ef056bd2fc5543b5933c75e',
  'f98ddfb125ad42589e59636edbb19561ed529529',
  '8c85a3ca2ae06286b7d10f7716acc24a1b5d0bf9',
  '5069809e83d8f6f3ecaac00136cf2eac9131db60',
  'd7915ed2ee79ba8a6744e3bed494ea377fbcf541',
  '835b6807f45f2dc16c4e82c0170434814818deca',
  '83719db2f721600feacc50df3e8052de1c329697',
  'f4eea504758f05d5dbbe8fdac45a6ba748a60c40',
  'e29a296978a7d6dd20bb24999402a4974bbacf16',
  'e2c083c8ec731985ffcb1fba60e93a38302428f0',
  'ab4774224c06d4551cc1f0fc70fffe067a7ab92d',
  '1e96202541759554c92edb21f39c41fd616d41d1',
  'a44db5b723752dfa27c9029e3a080f19e136f7ca',
  '3f3632a47fdd34db4cfb44877c36ee27b1011d31',
  '1e6b658200c47b000a2a948cdc7b549d8e0fd75e',
  'acb4be3e9108f1f6e671f8b2c9f610095b791210',
  '01c7a0d5dcf69949196a5993eee5dc815c236488',
  'e105646b3510b3f9d74754172f1572b4a0e013e9',
  'c953c0bd6d607ffda44cfc11501727bc8b34aafe',
  '85b7f10f744e44b3c268e269f79c4543b239581d',
  '4d44fc15e984c314d910488eb0fb189bb75c4454',
  'b34c6d6f92f56d3801fa4c33f36a21688ca06bf3',
  'e1e0eadf77945757e77b1fda6fae95f33807044a',
  'd8d881bbb8fe4a8c18dc999d747da6b14e560471',
  '3037e7f8ccd4ce2ecb61f78ce2b066b3d0524994',
  'e0027d7e9bf883d5f6c3bb58560cebb6f7955c91',
  '371f99fb9d281da2b7aef5878afa6d1ac5d07983',
  // V72 inspected images: carpet hall and entrances, not facade photographs.
  '9e752399f3b841460ce9253867e294b530ed2207','0a9cac3e21b9d2378c5551c1ff186cc439a2c0d5','096b19e802a1a5e35a60030bf4b39e811e0c9c98',
  // Sample review: obscured, interior, distant, night detail or gateway.
  '7e710b262ababda0a41cdc33bd728567be059fd1','d91409be85402204d45a9dc82b17312e8b50b02f',
  '9db8bce225d8070ad879c72f41044fac85a4f2d5','d95b5eee5fbe3594eba27c865a41a53e07e9e439',
  'dd4d87b57a8ec362158a09cef63b4036cd649702','fda22be7c83dd72fae8a5c55dbecec51948d98ce',
  '961d6d0c071179860dc52e898abd02fd505f85e1','5c29a87dbb76ef8c1f7fc0459362a57ec8218886','51c1925209c1b088c869a0c88cf66d8a76888713','5c47eda2a4e8dd37fa3634b9727aa9dd6be41167']);
 const held=new Set(rules.held),sites=new Set(rules.sites),decisions=new Map(rules.allow.map(([hash,key,kind])=>[hash,{key,kind}]));
 function permitted(key,o,kind){
  const d=decisions.get(o.hash);
  return !(kind==='exterior'&&rejectedCovers.has(o.hash))&&!held.has(o.hash)&&(!d||d.key===key&&d.kind===kind)&&!(kind==='interior'&&sites.has(key))
 }
 const rear=o=>/entrance side|towards (the )?(entrance|back)|rear wall|back wall|exit side|giris tarafi|giris yonu|arka duvar|entree principale/.test(P.fold(o.title||''));
 // Manual rejection masks for this batch only. They add no positive evidence.
 const falseRows77=new Set([
  '67bb8f5211e91cc4362ddaee44e23bfde9db6947',
  '5234361f6626316f4dc768d4e6cb4013705f52e7',
  '6501dc85fdf06a651182b0fa8329487a5551e55f',
  '77a349e4d1f6f83619c921ce456fec85f69f55d5',
  '2433cfbeb8d99e8a2d51869305bfb0299613a309'
 ]);
 const falseNiche77=new Set([
  '67bb8f5211e91cc4362ddaee44e23bfde9db6947',
  '340601848ec45cc72e0ee378f8b599dbd25d9763',
  '6501dc85fdf06a651182b0fa8329487a5551e55f',
  '4fcda10c8abc67b7fbaffcd2ee8d1d8af0aa2195',
  '9b050bd07e1609cebc36e26304e44e6c2beb8ddb',
  '3648261c1592a5e5722a0b9d0cecc421fa4d9862',
  '02a82ae69aafd31b871e0c60f37ac3cebaaa4f60',
  '16cc7d58eb9071a75d8277d136c9ce8961917460'
 ]);
 function screen(o,pred){
  if(falseRows77.has(o.hash)||falseNiche77.has(o.hash)){
   pred={...pred,refs:[],features11:[],features25:[]};
   if(falseRows77.has(o.hash))Object.assign(pred,{rows:[],angle:null});
   if(falseNiche77.has(o.hash))pred.x=null
  }
  // A pulpit and a niche can coexist. Suppress only a pulpit detail or
  // a point inside a detected pulpit, never infer a direction from either.
  const title=P.fold(o.title||o.file||'');
  const detail=/\b(?:minber\w*|minbar\w*|mimber\w*|pulpit|kanzel|chaire)\b|منبر/.test(title)&&
   !/mihr[ae][bp]|prayer hall|general view|genel gorunum|محراب/.test(title);
  const overlap=Number.isFinite(pred.x)&&[...(pred.features25||[]),...(pred.features11||[])].some(f=>{
   const [x,,w]=f.box||[];
   return f.type==='b'&&w>0&&Math.abs(pred.x-x)<w*.44
  });
  const drop=rear(o)||detail||overlap,steps=detail||o.hash==='1e454dad10a5f87c7c96838ecc0a99a2c43127fa';
  if(!drop&&!steps)return pred;
  const out={...pred,refs:[]};
  if(drop){
   out.x=null;out.x13=null;
   for(const k of ['features11','features25'])if(pred[k])out[k]=pred[k].filter(f=>f.type!=='m')
  }
  if(steps){out.rows=[];out.angle=null}
  return out
 }
 const Q=/^Q[1-9]\d{0,12}$/;
 const wiki=(params,host='www.wikidata.org')=>'https://'+host+'/w/api.php?'+new URLSearchParams({format:'json',origin:'*',maxlag:5,...params});
 const wd=params=>wiki({action:'wbgetentities',...params});
 const val=(entity,k)=>{
  const a=(entity?.claims?.[k]||[]).filter(o=>o.rank!=='deprecated'&&o.mainsnak?.datavalue);
  return (a.some(o=>o.rank==='preferred')?a.filter(o=>o.rank==='preferred'):a).map(o=>o.mainsnak.datavalue.value)
 };
 const gap=(p,lat,lng)=>Math.hypot(lat-p.lat,(lng-p.lng)*Math.cos(p.lat*Math.PI/180))*111200;
 function years(e,k){
  return [...new Set(val(e,k).filter(o=>o.precision>=9&&/^\+\d{4,}-/.test(o.time)).map(o=>+o.time.slice(1).split('-')[0]).filter(y=>y>=1&&y<=new Date().getFullYear()))].join(' / ')
 }
 function label(e,lang){
  for(const l of [lang,lang.split('-')[0],'en','tr'])if(e?.labels?.[l]?.value)return E.text(e.labels[l].value);
  return ''
 }
 const file=s=>typeof s==='string'&&s.length<230&&!/[|#<>]/.test(s)&&/\.(jpe?g|png|webp)$/i.test(s)?s.replace(/^File:/i,'').replaceAll('_',' ').normalize('NFC'):'';
 const reject=/detail|aerial|drawing|engraving|inscription|panorama|window|ceiling|clock|tomb|grave|minaret|chandelier|plaque|plan |map |postcard|fountain|courtyard|avlu|garden|calligraphy|vitray|sarcophag|ruins|graveyard|turbesi|kubbe|cenaze/;
 const detail72=/\b(?:inneres|innenraum|interior|interieur|abdest|ku(yusu|yu)|haziresi|hazire|muvakkithanesi|kitapligi|kitabe|tabela|levha|pandantif|mihrap|minber|detay|sadirvan|cesme|sokak|tavan|foutain|fountain|door|sign|entrance|cemetery|kulesi|tramvay|name and date|ic gorunum|ic mekan|kapi|kapisi)\b/;
 const inside=/interior|interieur|innen|salle de priere|inside|prayer hall|mihrab|mihrap|minbar|carpet|ic mekan|camii? ici|unutrasnjost|محراب|内部|礼拝/;
 function classify(m,page,direct='',category=false,reviewTall=false){
  const f=page.imageinfo?.[0],title=file(page.title),g=page.coordinates?.[0];
  if(page.ns!==6||!f||!title||!f.thumburl||!f.extmetadata||!(f.width>=460&&f.height>=320))return;
  const meta=k=>E.text(f.extmetadata[k]?.value),text=P.fold(title+' '+meta('ImageDescription'));
  if(g&&(!Number.isFinite(g.lat)||!Number.isFinite(g.lon)||gap(m,g.lat,g.lon)>300))return;
  if(!direct&&!D.match(m,title+' '+meta('ImageDescription')))return;
  if(!category&&!direct&&(!g||gap(m,g.lat,g.lon)>100))return;
  if(direct==='interior'||inside.test(text)){
   const o=D.fromPage(m,page,'room',typeof dateOf==='function'?dateOf:undefined);
   if(o&&!D.hold27(m,o))return {...o,kind:'interior',live67:true};
   return
  }
  if(detail72.test(P.fold(title))||reject.test(P.fold(title))||f.width/f.height<(reviewTall ? .40 : .55)||f.width/f.height>2.65)return;
  if(!direct&&!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee|清真寺|مسجد/.test(text))return;
  const o={key:m.key,title,by:meta('Artist'),license:meta('LicenseShortName'),link:meta('LicenseUrl'),url:f.descriptionurl,hash:f.sha1,img:f.thumburl.split('?')[0],kind:'exterior',method:'category',date:'',floor:false,front:false,review:'candidate',live67:true,meta:{w:f.width,h:f.height,x:.5,y:.49,quality:1},contain66:f.width/f.height<1.48};
  if(!E.credit(o.link))o.link=({'CC0':'https://creativecommons.org/publicdomain/zero/1.0/','Public domain':'https://creativecommons.org/publicdomain/mark/1.0/'})[o.license]||'';
  if(!o.link||!D.safe(o))return;
  return o
 }
 const api=options=>wiki({action:'query',prop:'imageinfo|coordinates',colimit:'max',iiprop:'url|sha1|size|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|DateTimeOriginal|ImageDescription',...options},'commons.wikimedia.org');
 const clean=s=>typeof s==='string'?E.text(s):'';
 const allowed=p=>p&&!p.city&&p.tags?.['tower:type']!=='minaret'&&!['private','no'].includes(p.tags?.access)&&/^(node|way|relation):[1-9]\d{0,14}$/.test(p.type+':'+p.id)&&Number.isFinite(p.lat)&&Number.isFinite(p.lng)&&Math.abs(p.lat)<86&&Math.abs(p.lng)<=180;
 // Only named inventory records with their original coordinates can use secondary lookup.
 function secondary(p){
  if(!p||p.city||!['eren','geonames','konya'].includes(p.type)||p.cc!=='TR'||!Number.isSafeInteger(+p.id)||!(+p.id>0)||
     !(p.lat>35&&p.lat<43&&p.lng>25&&p.lng<45)||p.tags?.['tower:type']==='minaret'||['private','no'].includes(p.tags?.access))return false;
  const row=typeof Turkey20!=='undefined'&&Turkey20.region70(p);
  return !!row&&row.key===p.type[0]+p.id&&!!row.name&&row.name===p.n&&P.fold(p.n).length>=4
 }
 const eligible=p=>!!(allowed(p)||secondary(p));
 const specific72=name=>{
  const n=profile.normalized(name);
  return n.length>=4&&!/^(merkez|carsi|central|yeni|buyuk|fatih|ulu|isimsiz|unnamed|unknown|mosque|grand)$/.test(n)&&!/^isimsiz /.test(n)?n:''
 };
 function nearPhoto72(m,page){
  const n=specific72(m.name),g=page.coordinates?.[0];
  if(!n||!g||!Number.isFinite(g.lat)||!Number.isFinite(g.lon)||gap(m,g.lat,g.lon)>85)return;
  const t=' '+P.fold(file(page.title))+' ';
  if(!t.includes(' '+n+' ')||!/(?:^| )(?:camii?|camisi|mesci[dt]i?|mosque) /.test(t))return;
  const o=classify(m,page);
  if(o?.kind==='exterior'&&permitted(m.key,o,'exterior'))return {...o,candidate69:true}
 }
 async function get(url,signal){
  const res=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',redirect:'error',signal:AbortSignal.any([signal,AbortSignal.timeout(7500)])});
  if([429,503].includes(res.status))throw Error('rate');
  if(!res.ok||Number(res.headers.get('content-length'))>5500000)throw Error('offline');
  const raw=await res.text();if(raw.length>5500000)throw Error('size');
  const data=JSON.parse(raw);if(data.error)throw Error(['maxlag','ratelimited','cirrussearch-too-busy-error'].includes(data.error.code)?'rate':'response');
  return data
 }
 async function resolve(p,language,signal,request=get,emit=()=>{},deep=()=>false,hasCover=()=>!!p.photos?.length){
  const other=secondary(p);if(!other&&!allowed(p))throw Error('site');
  const lang=language.toLowerCase(),langs=[...new Set([lang,lang.split('-')[0],'en','tr'])].join('|');
  const r={wiki:{},tags:{},interior:[],exterior:[],errors:0,sources:[]};
  const paused=new Set();let limited=false;
  async function ask(url){
   signal.throwIfAborted();const host=new URL(url).hostname;
   if(paused.has(host))return;
   if(request===get&&cooldown.get(host)>Date.now()){
    paused.add(host);r.errors++;(r.missing69??=[]).push(host);if(host==='commons.wikimedia.org')limited=true;
    return
   }
   try{const j=await request(url,signal);signal.throwIfAborted();return j}
   catch(e){signal.throwIfAborted();r.errors++;(r.missing69??=[]).push(host===globalThis.location?.hostname?'Kültür Envanteri':host);if(e.message==='rate'){if(request===get)cooldown.set(host,Date.now()+90000);paused.add(host);if(host==='commons.wikimedia.org')r.rate=limited=true}}
  }
  const key=p.type+':'+p.id;
  let tags=other?{name:p.n,wikidata:p.tags?.wikidata}:{...p.tags};
  async function osm(){
   const o=(await ask('https://api.openstreetmap.org/api/0.6/'+p.type+'/'+p.id+'.json'))?.elements?.find(o=>o.type===p.type&&String(o.id)===String(p.id));
   if(o?.tags&&['private','no'].includes(o.tags.access)){
    r.tags.access=o.tags.access;tags={...tags,access:o.tags.access};return
   }
   if(o?.tags&&P.kind(o.tags)&&!(p.type==='node'&&!(gap(p,o.lat,o.lon)<70))){
    if(Q.test(tags.wikidata)&&Q.test(o.tags.wikidata)&&tags.wikidata!==o.tags.wikidata){r.mismatch=true;return}
    for(const k of ['wikidata','wikipedia','wikimedia_commons','start_date','building:start_date','architect','building:architect','architectural_style','building:style','operator','patron','renovated','access','name','name:en','name:tr','image','alt_name','official_name','name:ar','name:fr','name:de','old_name',
     'addr:city','addr:district','addr:suburb','addr:neighbourhood','addr:street','addr:housenumber','addr:postcode','addr:full',
     'building:material','building:levels','capacity','heritage','historic:period','denomination','religion','wheelchair','restoration_date','founder','owner','building','opening_date','construction_date','sponsor','architect:tr','architect:en'])if(clean(o.tags[k]))r.tags[k]=clean(o.tags[k]);
    tags={...tags,...r.tags};r.sources.push('OSM');
    if(!eligible({...p,tags}))return r
   }
  }
  const osmJob=other?Promise.resolve():osm().catch(()=>{r.errors++});
  if(!Q.test(tags.wikidata))await osmJob;
  if(!eligible({...p,tags})||r.mismatch)return r;
  if(r.sources.includes('OSM'))emit(r);
  const row=typeof Turkey20!=='undefined'&&Turkey20.region70(p);
  if(!tags.name&&p.n)tags.name=p.n;
  const m=other?{key,lat:p.lat,lng:p.lng,aliases:[p.n],name:p.n,city:row.area[0],cat:'',wd:''}:D.site({...p,aux:false,tags}),wp=tags.wikipedia?.match(/^([a-z]{2,3}):([^|]{1,190})$/);
  const preset=profile.known({...p,tags});
  let id=m.wd||(other&&Q.test(tags.wikidata)?tags.wikidata:'')||preset?.qid,entity,matched69;
  const props69={props:'claims|sitelinks|labels|aliases',languages:langs,sitefilter:'trwiki|enwiki|commonswiki|frwiki|dewiki|zhwiki|arwiki'};
  if(row)m.aliases.push(...row.aliases.filter(x=>typeof x==='string'&&x.length<110));
  m.aliases.push(...[tags.alt_name,tags.official_name,tags.old_name,tags['name:fr'],tags['name:de'],preset?.alias].filter(Boolean));
  // Overlap geotag lookup with entity discovery. Do not emit until all identity
  // and access checks have passed. One request supplies both media paths.
  const geo={generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:other?85:100,ggsnamespace:6,ggslimit:other?12:18};
  if(other)geo.iiprop='url|sha1|size|extmetadata';
  const startGeo=()=>ask(api(geo));
  const earlyGeo=!id&&!wp&&!m.cat&&!preset&&!hasCover()&&specific72(m.name)?startGeo():null;
  // When a selection is cancelled while resolving its entity, this request may
  // reject before the consumer below has started awaiting it.
  earlyGeo?.catch(()=>{});
  if(!id&&!wp&&!limited){
   const langFor={TR:'tr',FR:'fr',DE:'de',CN:'zh',HK:'zh',AT:'de',EG:'ar',SA:'ar',ID:'id',MY:'ms'};
   const language=(!p.foreign?'tr':langFor[p.cc])||'en';
   const names=new Set(m.aliases.map(P.fold).filter(n=>n.length>=6&&D.match(m,n)&&!(/isimsiz|unnamed|unknown/.test(n))));
   if(names.size){
    const title=tags.name||tags.official_name;
    const term=title&&profile.normalized(title).length>=4&&title.length<110?title:'';
    const [nearby,search]=await Promise.all([
     ask(wiki({action:'query',generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:100,ggslimit:8,ggsnamespace:0,prop:'pageprops',ppprop:'wikibase_item'},language+'.wikipedia.org')),
     term?ask(wiki({action:'wbsearchentities',search:term,language,limit:4,type:'item'})):null
    ]);
    const hits=Object.values(nearby?.query?.pages||{}).filter(a=>names.has(P.fold(a.title))&&Q.test(a.pageprops?.wikibase_item));
    const options=new Set([...hits.map(v=>v.pageprops.wikibase_item),...(search?.search||[]).map(v=>v.id).filter(x=>Q.test(x))]);
    if(options.size){
     const wdHits=await ask(wd({ids:[...options].slice(0,6).join('|'),...props69}));
     matched69=profile.nearby(m,wdHits?.entities,val);
     if(matched69){id=matched69.id;r.nearby=true}
    }
   }
  }
  if(Q.test(id)||wp){
   const match=Q.test(id)?{ids:id}:{sites:wp[1]+'wiki',titles:wp[2].replaceAll('_',' ')};
   const j=matched69?null:await ask(wd({...match,...props69}));
   await osmJob;
   if(!eligible({...p,tags})||r.mismatch)return r;
   const e=matched69||(id?j?.entities?.[id]:Object.values(j?.entities||{})[0]);
   if(e&&Q.test(e.id)&&(!id||id===e.id)){
    const pt=val(e,'P625')[0];
    if(pt&&Number.isFinite(pt.latitude)&&Number.isFinite(pt.longitude)&&gap(m,pt.latitude,pt.longitude)<=(r.nearby?45:100)){
     if(p.type==='way'&&val(e,'P10689').length&&!val(e,'P10689').some(n=>String(n)===String(p.id))){r.entityMismatch73=true;r.mismatch=true;return r}
     entity=e;id=e.id;r.tags.wikidata=id;r.sources.push('Wikidata');
     r.wiki.year=years(e,'P571');r.wiki.open=years(e,'P1619');
     for(const l of ['tr','en','de','fr','zh','ar'])r.wiki[l]=clean(e.sitelinks?.[l+'wiki']?.title);
     m.cat=clean(val(e,'P373')[0]||e.sitelinks?.commonswiki?.title||m.cat).replace(/^Category:/i,'');
     r.wiki.commons=m.cat;m.aliases.push(...[m.cat,r.wiki.tr,r.wiki.en,label(e,lang)].filter(Boolean));
    }else {r.entityMismatch73=true;r.mismatch=true}
   }
  }
  if(r.mismatch||!eligible({...p,tags}))return r;
  // Secondary records have no OSM endpoint. A failed entity search must not end
  // the photo lookup. Keep geotagged candidates separate from indoor evidence.
  async function nearbyCover(){
   if(limited||hasCover()||r.exterior.length||!specific72(m.name))return;
   const result=await (earlyGeo||startGeo());
   const options=Object.values(result?.query?.pages||{}).map(page=>photos.rank(m,page,classify))
    .filter(o=>o&&permitted(m.key,o.value,'exterior')).sort((a,b)=>b.score-a.score);
   r.exterior=options.slice(0,2).map(o=>o.value)
  }
  if(other&&!entity){await nearbyCover();r.mediaDone69=true;emit(r);return r}
  emit(r);
  const inventory=async()=>{
   const ref=val(entity,'P11729')[0];
   if(typeof ref!=='string'||!/^\d{1,8}$/.test(ref))return;
   r.keId69=ref;

  };
  const refs={architect:'P84',style:'P149',patron:'P88',operator:'P137',material:'P186',heritage:'P1435'};
  const ids=[...new Set(Object.values(refs).flatMap(k=>val(entity,k).map(o=>o.id).filter(v=>Q.test(v))))].slice(0,24);
  const labels=async()=>{
   if(!ids.length)return;
   const j=await ask(wd({ids:ids.join('|'),props:'labels',languages:langs}));
   for(const [field,k] of Object.entries(refs))r.wiki[field]=[...new Set(val(entity,k).map(o=>label(j?.entities?.[o.id],lang)).filter(Boolean))].join(' · ');
   emit(r)
  };
  const extra=async()=>{
   if(r.mismatch||hasCover()||r.exterior.length||!eligible({...p,tags}))return;
   const name=[r.wiki.en,tags['name:en'],tags.name,r.wiki.tr].find(n=>n&&n.length>=8&&n.length<=100&&D.match(m,n)&&!/unnamed|isimsiz|unknown/.test(P.fold(n)));
   if(!name)return;
   const q=P.fold(name);
   const result=await ask('https://api.openverse.org/v1/images/?q='+encodeURIComponent(name)+'&license=by,by-sa,cc0&category=photograph&page_size=6');
   const matches=result?.results?.filter(v=>v.source==='flickr'&&['by','by-sa','cc0'].includes(v.license)&&v.creator&&!v.mature&&P.fold(clean(v.title))===q&&/^https:\/\/www\.flickr\.com\/photos\/[A-Za-z0-9@_.-]+\/\d+\/?$/.test(v.foreign_landing_url));
   // A title-only hit is a link. Prefer an image with a matching locality and usable dimensions.
   const ready=matches?.map(v=>profile.flickr(v,m)).find(Boolean);
   if(ready||matches?.length){r.open68={url:ready?.url||matches[0].foreign_landing_url};r.flickr69=ready;emit(r)}
  };
  const media=async()=>{
   const titles=new Map(),seen=new Set();
   for(const [k,kind] of [['P18','exterior'],['P5775','interior']])for(const a of val(entity,k).slice(0,2))if(file(a))titles.set(file(a),kind);
   if(!r.mismatch)for(const a of [p.wiki?.file,/^File:/i.test(tags.image)?tags.image:''])if(file(a)&&!titles.has(file(a)))titles.set(file(a),'exterior');
   async function load(options,category=false){
    const result=await (options===geo&&earlyGeo?earlyGeo:ask(api(options))),pages=Object.values(result?.query?.pages||{}),sub=[],batch=[];
    for(const page of pages){
     if(page.ns===14&&/interior|inside|prayer hall|innen|interieur|ic mekan/.test(P.fold(page.title)))sub.push(page.title);
     let o=classify(m,page,titles.get(file(page.title)),category);
     if(options===geo&&o?.kind!=='interior'){
      const hit=photos.rank(m,page,classify);
      if(hit)o=hit.value;
      else if(p.cc==='TR'&&o?.kind==='exterior')continue
     }
     if(!o||!permitted(m.key,o,o.kind))continue;
     const label=P.fold(o.title);
     if(o.kind==='exterior'&&category&&/\b(?:mezar\w*|hazire\w*|cesme\w*|minare\w*|praying|mimber|pulpit|library|kitabe\w*|cini\w*|gravestones?|museum)\b/.test(label))continue;
     const priority=titles.get(o.title)===o.kind?1000:o.kind==='interior'?(o.floor?4:0)+(o.front?2:0)-(rear(o)?5:0):
      (/\b(exterior|facade|dis cephe|disaridan)\b/.test(label)?10:0)+
      (photos.score(m,page)>0?5:0)-Math.abs(Math.log(o.meta.w/o.meta.h/1.8));
     batch.push({o,priority})
    }
    for(const {o} of batch.sort((a,b)=>b.priority-a.priority)){
     if(seen.has(o.hash)||r[o.kind].length>=(o.kind==='interior'&&deep()?4:3))continue;
     seen.add(o.hash);if(titles.get(o.title)===o.kind)r[o.kind].unshift(o);else r[o.kind].push(o)
    }
    if(seen.size)emit(r);return sub[0]
   }
   const category=name=>load({generator:'categorymembers',gcmtitle:name,gcmtype:'file|subcat',gcmlimit:24},true);
   async function wikiImage(){
    if(!entity||r.mismatch||limited||hasCover()||r.exterior.length)return;
    const editions=[...new Set([lang.split('-')[0],'en','tr','fr','de','zh','ar'])].filter(l=>r.wiki[l]&&['en','tr','fr','de','zh','ar'].includes(l));
    const limit=globalThis.navigator?.connection?.saveData?1:2;
    for(const l of editions.slice(0,limit)){
     if(limited||hasCover()||r.exterior.length)return;
     const j=await ask(wiki({action:'query',titles:r.wiki[l],prop:'pageimages|pageprops',piprop:'name',pilicense:'free',ppprop:'wikibase_item'},l+'.wikipedia.org'));
     const page=Object.values(j?.query?.pages||{}).find(v=>v.pageprops?.wikibase_item===id);
     const title=file(page?.pageimage);
     if(!title||titles.has(title))continue;
     if(limited||hasCover()||r.exterior.length)return;
     titles.set(title,'exterior');await load({titles:'File:'+title})
    }
   }
   const direct=titles.size?load({titles:[...titles.keys()].map(s=>'File:'+s).join('|')}):null;
   if(r.mismatch||limited){await direct;return}
   const cat=m.cat&&!m.cat.includes('|')&&(![...titles.values()].includes('interior')||!titles.size)?category('Category:'+m.cat):null;
   // A P18 image may fail the licence, quality or exterior checks.
   // Keep the free article illustration as a second independent choice.
   const hasP18=val(entity,'P18').length;
   const [,insideName]=await Promise.all([direct,cat,hasP18?null:wikiImage()]);
   if(hasP18&&!r.exterior.length)await wikiImage();
   if(insideName&&!r.interior.length)await category(insideName);
   if(!cat&&m.cat&&!m.cat.includes('|')&&(!r.exterior.length||!r.interior.length)){
    const alt=await category('Category:'+m.cat);
    if(alt&&!r.interior.length)await category(alt)
   }
   if(!limited&&!hasCover()&&entity&&!r.exterior.length&&!preset){
    await load({generator:'search',gsrsearch:'haswbstatement:P180='+id,gsrnamespace:6,gsrlimit:10},true)
   }
   if(deep()&&!limited&&r.interior.length<4&&entity&&m.cat&&m.cat.length<150&&!/[|"\\]/.test(m.cat)){
    await load({generator:'search',gsrsearch:'incategory:"'+m.cat+'" (interior OR mihrab OR carpet OR intérieur OR mihrap)',gsrnamespace:6,gsrlimit:12},true)
   }
   if((!r.exterior.length&&!hasCover()||!r.interior.length&&!p.interior?.length)&&!limited){
    await load(geo)
   }
  };
  async function primaryPhoto(){
   const title=file(val(entity,'P18')[0]);
   if(!title)return;
   const result=await ask(api({titles:'File:'+title}));
   for(const page of Object.values(result?.query?.pages||{})){
    if(file(page.title)!==title)continue;
    const photo=classify(m,page,'exterior');
    if(photo?.kind==='exterior'&&permitted(key,photo,'exterior')){
     r.exterior.push({...photo,candidate69:true});break
    }
   }
  }
  const mediaTask=(other?primaryPhoto().then(nearbyCover):media()).finally(()=>{if(!signal.aborted){r.mediaDone69=true;emit(r)}});
  await Promise.all([labels(),mediaTask,other?null:extra(),inventory()]);signal.throwIfAborted();return r
 }
 return {allowed,secondary,eligible,resolve,classify,nearPhoto72,years,val,permitted,rear,screen}
})();
if(typeof module==='object')module.exports=Live67;

;
/* selected67.js */
// Only a settled selection starts a lookup. Keep the local base immutable.
const Selected67=(()=>{
 const cache=new Map(),bad=new Map(),gallery=new Map();
 for(const m of [...(typeof Refine63==='undefined'?[]:Refine63),...(typeof Refine64==='undefined'?[]:Refine64),...(typeof Inside66==='undefined'?[]:Inside66)])gallery.set(m.key,m);
 let active;
 // A transient CDN error should not hide a photo for the entire session.
 function failed(url){
  if(!bad.has(url))return false;
  if(bad.get(url)>Date.now())return true;
  bad.delete(url);return false
 }
 const say=(...a)=>Locale52.current==='ko'?Locale52.t(a[0],a[1]):a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
 const current=s=>s===active&&cardOpen&&selectedPlace()===s.p&&!s.ctrl.signal.aborted;
 const state=p=>active?.p===p?active:null;
 const key=p=>[dbKey(p),p.lat,p.lng,p.tags?.wikidata,Locale52.current,read('live67',true)].join('/');
 const profileLabel=()=>say('Künye','Profile','Profil','Fiche','详情','詳情');
 const missing=()=>say('Fotoğraf bulunamadı','No photo found','Kein Foto','Photo indisponible','暂无照片','暫無相片');
 const waiting=()=>say('Kaynaklar taranıyor…','Checking sources…','Quellen werden geprüft…','Recherche en cours…','正在查询…','正在查詢…');
 function national(s){
  if(!s?.national||s.r?.mismatch||!Live67.allowed({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  const h=s.national;
  if([s.p.tags?.wikidata,s.r?.tags?.wikidata,s.hint?.q].some(q=>q&&q!==h.q))return;
  return h
 }
 function local91(s){
  const h=s?.local91;
  if(!h||s.r?.mismatch||!Live67.eligible({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  if(h.q&&[s.p.tags?.wikidata,s.r?.tags?.wikidata,s.hint?.q,s.national?.q].some(q=>q&&q!==h.q))return;
  return h
 }
 function profileId(s){
  return s.p.tags?.wikidata||Fast70.valid(s.p,s)?.q||national(s)?.q
 }
 function view(p){
  const s=state(p),r=s?.r;
  const wiki={...p.wiki},tags={...p.tags};
  const h=Fast70.valid(p,s);
  if(h){
   for(const [k,v] of Object.entries(h.f||{}))wiki[k]||=v;
   for(const [k,v] of Object.entries(h.t||{}))tags[k]||=v;
   if(h.q)tags.wikidata||=h.q;
   if(h.n)tags.alt_name||=h.n
  }
  for(const [k,v] of Object.entries(local91(s)?.tags||{}))tags[k]||=v;
  const record=national(s);
  if(record){
   tags.wikidata||=record.q;
   for(const [k,v] of Object.entries(record.f))wiki[k]||=v
  }
  if(r){
   for(const k in r.wiki)if(r.wiki[k])wiki[k]=r.wiki[k];
   for(const k in r.tags)if(r.tags[k])tags[k]=r.tags[k]
  }
  return {...p,tags,wiki,photos:display(p)}
 }
 let bundled102;
 function display(p){
  return candidates102(p).map(o=>{
   if(!bundled102?.has(o.hash)||!/^https:\/\/(?:upload|thumb)\.wikimedia\.org\//.test(o.img))return o;
   const img='facades102/'+o.hash+'.webp';
   if(failed(img))return o;
   crops19[img]=o.meta||crops19[o.img];
   return {...o,img,bundled102:true}
  }).filter(o=>state(p)?.auto!==false||!/^https?:/i.test(o.img))
 }
 function candidates102(p){
  const s=state(p),local=(p.photos||[]).filter(o=>o.img&&!failed(o.img));
  if(local.some(o=>crops19[o.img]))return local;
  const pin=s?.auto&&!s.r?.mismatch&&Live67.allowed({...p,tags:{...p.tags,...s.r?.tags}})&&Profile69.preview(p);
  if(pin&&!failed(pin.img)){crops19[pin.img]=pin.meta;return [pin]}
  const featured=Local71.preview(p,s);
  if(featured&&!failed(featured.img)){crops19[featured.img]=featured.meta;return [featured]}
  if(!s)return local;
  const reviewed=Fast70.valid(p,s)?.cover||Fast70.cover72(p,s)||Fast70.cover73(p,s);
  if(reviewed&&!failed(reviewed.img)&&Evidence9.photo(reviewed.img)&&Live67.permitted(dbKey(p),reviewed,'exterior')){
   crops19[reviewed.img]=reviewed.meta;
   return [{...reviewed,file:'File:'+reviewed.title,facade65:true,candidate69:true}]
  }
  const town=s.town125;
  if(town&&(!town.q||![p.tags?.wikidata,s.r?.tags?.wikidata,s.national?.q,s.hint?.q].some(v=>v&&v!==town.q))&&!s.r?.mismatch&&!failed(town.img)&&!['private','no'].includes(s.r?.tags?.access)){
   crops19[town.img]=town.meta;return [town]
  }
  const indexed=s.image101;
  if(indexed&&national(s)?.q===indexed.q&&!failed(indexed.img)){
   crops19[indexed.img]=indexed.meta;
   return [{...indexed,facade65:true,candidate69:true}]
  }
  const fallback=(s.auto&&s.r?.exterior||[]).filter(o=>!failed(o.img)).map(o=>{
   crops19[o.img]=o.meta;return {...o,file:'File:'+o.title,facade65:true}
  });
  if(fallback.length)return [fallback[0]];
  const photo=Fast70.valid(p,s)?.photo;
  if(photo&&!failed(photo.img)&&Evidence9.photo(photo.img)&&Live67.permitted(dbKey(p),photo,'exterior')){
   crops19[photo.img]=photo.meta;
   return [{...photo,file:'File:'+photo.title,facade65:true,candidate69:true}]
  }
  if(!local.length&&s.inside121&&national(s)?.q===s.inside121.q&&!failed(s.inside121.img)){
   crops19[s.inside121.img]=s.inside121.meta;return [s.inside121]
  }
  if(!s.auto)return local;
  const candidate74=Lookup74.preview(p,s);
  if(candidate74&&!failed(candidate74.img)&&!local.length){
   crops19[candidate74.img]=candidate74.meta;return [candidate74]
  }
  const ke=s?.r?.ke69;
  if(ke?.preview&&!local.length){
   const img=ke.url.replace(/\/$/,'')+'/og-image';
   if(!failed(img)){
    crops19[img]={x:.5,y:.49,w:1200,h:630,quality:.75};
    return [{...ke.preview,img,url:ke.url,title:ke.name,facade65:true,provider69:'Kültür Envanteri',preview69:true,link:ke.preview.license==='CC BY 4.0'?'https://creativecommons.org/licenses/by/4.0/':'https://creativecommons.org/licenses/by-sa/4.0/'}]
   }
  }
  if(s?.r?.flickr69&&!local.length&&!failed(s.r.flickr69.img)){
   const o=s.r.flickr69;crops19[o.img]=o.meta;return [o]
  }
  if(s?.street&&!failed(s.street.img)&&!local.length)return [s.street];
  return local
 }
 function inline81(p){
  const data=Fast70.directory81(p,state(p));
  if(!data?.address)return '';
  return '<button type="button" class="address81" data-a="tab:1" aria-label="'+esc(profileLabel()+' · '+data.address)+'">'+ic('location',18)+'<span>'+esc(data.address)+'</span></button>'
 }
 function photoSource(p){
  const url=Lookup74.page(p,state(p));
  if(!url)return inline81(p);
  if(url.startsWith('https://yandex.com.tr/')){
   const title=say('Fotoğraflara bak','View photos','Fotos ansehen','Voir les photos','查看照片','查看相片');
   return link(url,ic('photo',19)+'<span>'+title+' ↗</span><small>Yandex Maps</small>','photoSource72')
  }
  const title=say('Fotoğrafları kaynağında gör','View photos at source','Fotos bei der Quelle','Photos sur le site source','前往来源查看照片','前往來源查看相片');
  return link(url,ic('photo',19)+'<span>'+title+' ↗</span><small>Kültür Envanteri</small>','photoSource72')
 }
 function placeholder(p){
  const s=state(p);
  if(s?.pending)return waiting();
  if(s?.r?.errors)return say('Bazı kaynaklara ulaşılamadı','Some sources unavailable','Einige Quellen fehlen','Certaines sources indisponibles','部分来源不可用','部分來源無法使用');
  return missing()
 }
 function failure(p,src){
  if(!src||failed(src)||p!==selectedPlace())return;
  bad.set(src,Date.now()+60000);if(bad.size>80)bad.delete(bad.keys().next().value);
  if(cardOpen){
   const s=state(p);
   if(s?.auto&&!s.pending&&!s.recovered77&&!s.r?.rate&&!display(p).length&&p.photos?.some(o=>o.img===src)){
    activate(p,true,false,true);if(active)active.recovered77=true
   }
   cardUI();if(state(p))redraw(state(p));street(state(p))
  }
 }
 function merge(p,list){
  const s=state(p);
  const local=gallery.get(dbKey(p))?.interior||[];
  for(const o of [...local.filter(o=>!o.check56).map(o=>({...o,img:o.local60,file:'File:'+o.title,model67:true})),...(s?.r?.interior||[])]){
   if(o.key!==dbKey(p)||o.review!=='candidate')continue;
   const ix=list.findIndex(x=>x.hash===o.hash||x.url===o.url);
   if(ix<0)list.push(o);else if(o.model67)list[ix]=o;
   else if(o.hash&&list[ix].hash===o.hash){
    const prior=list[ix];
    list[ix]={...prior,date:prior.date||o.date,f:prior.f??o.f,focusHint94:prior.focusHint94??o.focusHint94}
   }
  }
 }
 function candidates(p){
  const localIndex=typeof sourcesByIndex==='undefined'?-1:places.indexOf(p);
  const photos=[...(localIndex>=0?sourcesByIndex[localIndex]||[]:[]),...(p.interior||[])];
  Media55.merge(p,photos);if(typeof Auto56!=='undefined')Auto56.merge(p,photos);merge(p,photos);
  for(const o of feed9.rows(p))if(!photos.some(a=>a.hash===o.hash||a.url===o.url))photos.push(o);
  return Multi77.unique(photos.filter(o=>o?.img&&!o.check56&&!failed(o.img)&&(!o.key||o.key===dbKey(p))&&Live67.permitted(dbKey(p),o,'interior')).sort((a,b)=>score(b)-score(a)))
 }
 function score(o){return (Live67.rear(o)?-10:0)+(o.probe16?.lines?.length?8:0)+(o.probe16?.x!=null?4:0)+(o.img.startsWith('https:')?0:2)+(o.front||o.floor?1:0)}
 async function street(s){
  if(!s||!current(s)||!s.auto||s.pending||s.checkedStreet||s.r?.mismatch||display(s.p).length||!Live67.allowed({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  if(!read('live67',true))return;
  s.checkedStreet=true;
  const o=await Street68.find(s.p,s.ctrl).catch(()=>null);
  if(!o||!current(s)||display(s.p).length)return;
  s.street=o;crops19[o.img]=o.meta;redraw(s)
 }
 function activate(p,force=false,manual=false,keepFailures=false){
  if(!Live67.eligible(p))p=null;
  const id=p?key(p):'';
  if(active&&p===active.p&&id===active.id&&!force)return;
  if(active){if(active.street)delete crops19[active.street.img];active.ctrl.abort();clearTimeout(active.timer);active.task?.terminate();active=null}
  if(!p)return;
  if(force&&!keepFailures)bad.clear();
  const cached=cache.get(id),auto=manual||read('live67',true);
  const fresh=!force&&cached&&cached.until>Date.now();
  const samples=fresh?[...(cached.samples||[])]:[];
  const s=active={p,id,manual,localPending:true,ctrl:new AbortController(),r:cached?.r,auto,pending:auto&&!fresh,samples,processed:samples.length,attempts:new Set(samples.map(a=>a.o.img)),analysis:Multi77.best(samples)};
  s.timer=setTimeout(()=>run(s),manual?0:180)
 }
 function redraw(s){
  if(!current(s))return;
  Process68.refresh(s);
  const ready=!!s.analysis?.rows?.length;
  if(ready&&!s.marked&&!s.p.aux&&!s.p.unknown){s.marked=true;cardUI()}
  const prev=card.querySelector('img.facade19,.pending65 img')?.getAttribute('src');
  const next=display(s.p)[0]?.img;
  const src72=next?null:Lookup74.page(s.p,s);
  const expected81=!next&&!src72&&Fast70.directory81(s.p,s)?.address||'';
  const changed72=(card.querySelector('.address81 span')?.textContent||'')!==expected81||(card.querySelector('.photoSource72')?.getAttribute('href')||'')!==(src72||'');
  if(changed72||(prev!==next&&((!next&&prev)||crops19[next])&&!card.querySelector('[data-origin67]'))||(!s.pending&&s.p.unknown&&!s.updated)){s.updated=true;cardUI()}
  const tip=card.querySelector('.missing66 span');if(tip)tip.textContent=placeholder(s.p);
  const cue=card.querySelector('[data-cue67]');if(cue)cue.innerHTML=cueBadge(s.p);
  if(dlg.open&&modal==='detail'&&section===0){
   refresh101(s.p);
   const node=dlg.querySelector('#auto92'),html=auto92(s);
   if(node&&node.innerHTML!==html)node.innerHTML=html
  }
  if(dlg.open&&modal==='detail'&&section===1){
   const main=dlg.querySelector('.rev-main');
   if(main){const scroll=main.scrollTop;const info=main.querySelector('.factsBody121');if(info)info.innerHTML=facts(s.p);refresh101(s.p);Enrich121.hydrate(s.p);main.scrollTop=scroll;if(!s.pending&&s.auto)wikiRead(view(s.p))}
  }
  if(work?.p===s.p&&labNode.open){
   const n=work.photos.length;merge(s.p,work.photos);
   if(work.index<0&&work.photos.length&&!work.dirty&&!work.changed&&work.mode===0)pickPhoto(0);
   else if(n!==work.photos.length&&work.mode===0&&$('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 async function run(s){
  if(!current(s))return;
  // Same-origin inventory remains useful with third-party lookups disabled.
  const showHint=h=>{
    if(h&&current(s)&&h!==s.hint){s.hint=h;redraw(s)}
   };
  const previews=bundled102?Promise.resolve():Fast70.photos102().then(hashes=>{if(hashes)bundled102=hashes});
  const local=Promise.allSettled([
   Enrich121.town125(s.p).then(o=>{if(o&&current(s)){s.town125=o;redraw(s)}}),
   Promise.all([Fast70.load(s.p),previews]).then(([h])=>showHint(h)),
   Fast70.local91(s.p).then(h=>{if(h&&current(s)){s.local91=h;redraw(s)}}),
   Fast70.national(s.p).then(async h=>{
    if(!h||!current(s))return;
    s.national=h;redraw(s);
    if(!national(s))return;
    const [image,inside]=await Promise.all([Fast70.photo101(s.p,h),Enrich121.interior(s.p,h),previews]);
    if(current(s)){s.image101=image;s.inside121=inside;redraw(s)}
   })
  ]).then(()=>{if(current(s)){s.localPending=false;redraw(s)}});
  if(s.auto){
   if(s.p.unknown&&typeof Footprint66!=='undefined'&&typeof Vector14!=='undefined'){
    Footprint66.lookup(s.p,s.ctrl.signal,Vector14.buildings).then(shape=>{
     if(shape&&current(s)){cardUI();paint()}
    }).catch(()=>{})
   }
   if(Live67.allowed(s.p)){
   s.radar=true;analyze(s);
   radar12.load().catch(()=>{}).finally(()=>{s.radar=false;if(current(s)){analyze(s);redraw(s)}});
   }
   if(!s.pending){redraw(s);street(s);return}
   if(!s.p.tags?.wikidata)await Promise.race([local,new Promise(done=>setTimeout(done,350))]);
   if(!current(s))return;
   const q=profileId(s);
   const site=q?{...s.p,tags:{...s.p.tags,wikidata:q}}:s.p;
   const signal=AbortSignal.any([s.ctrl.signal,AbortSignal.timeout(26000)]);
   try{
    const r=await Live67.resolve(site,Locale52.current,signal,undefined,partial=>{
     if(!current(s))return;
     s.r=partial;s.mediaDone69=partial.mediaDone69;analyze(s);redraw(s)
    },()=>s.manual,()=>current(s)&&!!display(s.p).length);
    if(!current(s))return;
    s.r=r
   }catch{if(!current(s))return;s.r={...s.r,errors:1}}
   s.pending=false;if(read('live67',true))cache.set(s.id,{r:s.r,samples:[...s.samples],until:Date.now()+(s.r.errors?60000:900000)});
   if(cache.size>36){
    const id=cache.keys().next().value;
    const previous=cache.get(id).r;
    if(previous.flickr69)delete crops19[previous.flickr69.img];
    if(previous.ke69?.preview)delete crops19[previous.ke69.url.replace(/\/$/,'')+'/og-image'];
    for(const o of previous.exterior||[])if(crops19[o.img]===o.meta)delete crops19[o.img];
    cache.delete(id)
   }
   analyze(s);redraw(s);street(s)
  }else redraw(s)
 }
 function calculate(p,o,pred,w,h){
  return {o,...Multi77.inspect(pred,w,h,o.f)}
 }
 async function analyze(s){
  if(!Live67.allowed(s.p)||!current(s)||s.computing||s.attempts.size>=(s.manual?4:globalThis.navigator?.connection?.saveData?1:3))return;
  const o=candidates(s.p).find(o=>!s.attempts.has(o.img)&&!s.samples.some(a=>o.hash&&o.hash===a.o.hash||o.url&&o.url===a.o.url));if(!o)return;
  s.computing=true;s.attempts.add(o.img);
  const signal=AbortSignal.any([s.ctrl.signal,AbortSignal.timeout(10000)]);
  try{
   const im=new Image();im.referrerPolicy='no-referrer';
   if(/^https?:/.test(o.img)){if(!Evidence9.photo(o.img))throw Error('url');im.crossOrigin='anonymous'}
   const stop=new Promise((_,reject)=>signal.addEventListener('abort',()=>{im.removeAttribute('src');reject(Error('stop'))},{once:true}));
   const decode=url=>{im.src=url;return Promise.race([im.decode(),stop])};
   try{await decode(o.img)}catch(e){
    const retry=Evidence9.alternate75(o.img);
    if(!retry||signal.aborted||!current(s))throw e;
    await decode(retry)
   }
   if(!current(s)||signal.aborted)return;
   const w=im.naturalWidth,h=im.naturalHeight;
   if(!w||!h)throw Error('size');
   const size=Math.min(1,480/Math.max(w,h)),cv=document.createElement('canvas');
   const width=cv.width=Math.round(w*size),height=cv.height=Math.round(h*size),ctx=cv.getContext('2d');
   ctx.drawImage(im,0,0,width,height);
   const pixels=ctx.getImageData(0,0,width,height).data;
   const signature=Multi77.signature(pixels,width,height);
   if(signature&&s.samples.some(frame=>Multi77.samePhoto(signature,frame.signature))){
    s.processed=(s.processed||0)+1;return
   }
   const task=s.task=new Worker('worker14.js?v=84');
   let pred=await new Promise((resolve,reject)=>{
    signal.addEventListener('abort',()=>reject(Error('stop')),{once:true});
    task.onmessage=e=>resolve(e.data);task.onerror=reject;task.postMessage({width,height,pixels},[pixels.buffer])
   });
   if(!current(s))return;
   if(o.probe16?.lines?.length)pred={...pred,x:o.probe16.x,rows:o.probe16.lines};
   else if(o.probe16?.x!=null)pred={...pred,x:o.probe16.x};
   s.processed=(s.processed||0)+1;
   // Use the same archived annotations as the lab only on an exact hash.
   let archived=false;
   if(o.hash&&o.img.startsWith('photos/')&&typeof inspection10!=='undefined'){
    await Promise.race([inspection10.read().catch(()=>{}),stop]);
    if(!current(s)||signal.aborted)return;
    const saved=inspection10.photoData(o);
    if(saved?.hash===o.hash){pred=saved;archived=true}
   }
   const a=calculate(s.p,o,Live67.screen(o,pred),w,h);
   a.preview93=Live67.screen(o,pred);a.archived=archived||!!o.probe16?.lines?.length;
   a.signature=signature;s.samples.push(a);s.analysis=Multi77.best(s.samples);
   if(cache.has(s.id)&&!s.pending)cache.get(s.id).samples=[...s.samples]
  }catch{if(current(s))s.analysisError=true}
  finally{s.task?.terminate();s.task=null;s.computing=false;if(current(s)){analyze(s);redraw(s)}}
 }
 function cueBadge(p){
  const a=state(p)?.analysis;
  return a?.rows.length?'<b class="cue67">'+a.rows.length+'</b>':''
 }
 function status(p){
  const s=state(p);if(!s)return '';
  const r=s.r||{},a=s.analysis;
  const msg=!s.auto?say('Otomatik tarama kapalı','Auto scan is off','Automatik aus','Recherche désactivée','自动扫描已关闭','自動掃描已關閉'):s.pending?waiting():r.mismatch?T('Konum eşleşmedi','Location mismatch'):!r.errors&&Live67.secondary(p)&&!r.tags?.wikidata&&!Fast70.valid(p,s)?.q&&!Local71.match(p)?T('Güvenilir eşleşme bulunamadı','No reliable match'):r.errors?T('Bazı kaynaklara ulaşılamadı','Some sources unavailable'):T('Kaynaklar kontrol edildi','Sources checked');
  const h=Fast70.valid(p,s),q=r.sources?.includes('Wikidata')?r.tags.wikidata:h?.q||national(s)?.q;
  const sources=[Live67.allowed(p)&&!local91(s)?.tags?link('https://www.openstreetmap.org/'+p.type+'/'+p.id,'OpenStreetMap'):'',
   q&&!national(s)?link('https://www.wikidata.org/wiki/'+q,'Wikidata ↗'):'',
   h?.k&&!r.keId69&&!national(s)?.ke?link('https://kulturenvanteri.com/yer/?p='+h.k,'Kültür Envanteri ↗'):''].filter(Boolean).join(' ');
  return '<label class="switch67"><input type="checkbox" id="live67" '+(read('live67',true)?'checked':'')+'>'+say('Seçilen caminin verilerini canlı getir','Fetch live data on selection','Daten beim Auswählen abrufen','Actualiser à la sélection','选中后获取实时数据','選取後取得即時資料')+'</label><div class="live67"><div>'+msg+(sources?' · '+sources:'')+'</div>'+
  (!s.pending&&s.auto?el('retry67',ic('retry67',16),'',T('Yenile','Refresh')):'')+'</div>'+
  (r.missing69?.length?'<small class="caption69">'+T('Eksik yanıt','No response')+' · '+esc([...new Set(r.missing69)].join(', '))+'</small>':'')+
  (r.open68?'<p>'+link(r.open68.url,'Openverse · Flickr · '+T('Fotoğraf adayı','Photo candidate')+' ↗')+'</p>':'')+
  (Live67.allowed(p)&&!a?.rows?.length?Process68.trigger():'')+
  (a?'<div class="model67"><b>'+T('Otomatik ön analiz','Automatic preview')+'</b><p>'+Multi77.summary(s.samples,Locale52.current)+'</p><p>'+
   (a.rows.length?(a.rows.length>=2?T('Tekrarlanan saf izleri','Repeated row cues'):T('İncelenecek çizgi','Line for review'))+' · '+a.rows.length+' · '+T('Fotoğraftaki eğim','Image slope')+' '+signed(a.slope):T('Saf izi bulunamadı','No row cue'))+
   (a.x!=null?' · '+T('Mihrap adayı','Mihrab candidate'):'')+'</p>'+
   '<p>'+Multi77.describe(a)+'</p>'+
   '<small>'+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.')+'</small>'+link(a.o.url,esc(a.o.by||'Commons')+' · '+esc(a.o.license)+' ↗')+(!p.aux&&!p.unknown?(s.samples.length>1?'<div class="frames77">'+s.samples.map((frame,i)=>el('preview67:'+i,
    '<span>'+ic('scan',16)+' '+(i+1)+'</span><span>'+esc([frame.rows.length?T('Saf izi','Row cues')+' · '+frame.rows.length:'',frame.x!=null?T('Mihrap adayı','Possible mihrab'):''].filter(Boolean).join(' / ')||T('İz bulunamadı','No cues'))+'</span>'+ic('next',16),'frame77')).join('')+'</div>':el('preview67',labName()+' ↗','subaction')):'')+'</div>':
   '<p class="muted">'+(s.computing?waiting():s.analysisError?T('Görüntü analizi açılamadı','Image analysis unavailable'):T('İç mekan kanıtı bekleniyor','Interior evidence pending'))+'</p>')
 }
 document.addEventListener('change',e=>{
  if(e.target.id!=='live67')return;
  write('live67',e.target.checked);activate(selectedPlace(),true);cardUI();
  if(active)redraw(active)
 });
 function stop(){activate(null)}
 function preview(index){if(!active)return;const a=index==null||index===''?active.analysis:active.samples[Number(index)];
  if(active.p.aux||active.p.unknown)return;
  dlg.close();startLab(active.p,0,a?.o.hash,a)}
 return {local91:p=>local91(state(p)),national:p=>national(state(p)),infobox:p=>national(state(p))?.box,activate,stop,view,merge,display,photoSource,placeholder,redraw,calculate,status,failure,cueBadge,profileLabel,preview,waiting,missing,state}
})();

;
/* street68.js */
// Only open, licensed panoramas with camera pose. Never used for prayer-row analysis.
const Street68=(()=>{
 let pause=0;
 const sd=/^https:\/\/(?:panoramax\.openstreetmap\.fr|panoramax-storage-public-fast\.s3\.gra\.perf\.cloud\.ovh\.net)\/derivates\/[0-9a-f/-]+\/sd\.jpg$/i;
 async function fetchLimited(url,signal,cap){
  const res=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',redirect:'error',signal});
  if([429,503].includes(res.status))pause=Date.now()+120000;
  if(!res.ok||Number(res.headers.get('content-length'))>cap)throw Error('unavailable');
  const data=await res.blob();if(data.size>cap)throw Error('size');
  return data
 }
 async function project(r,f,signal){
  const url=f.assets?.sd?.href;
  if(!sd.test(url)||!url.replaceAll('/','').replaceAll('-','').includes(r.id.replaceAll('-',''))||typeof r.by!=='string'||r.by.length>110)return;
  const blob=await fetchLimited(url,signal,4500000);
  if(blob.type!=='image/jpeg')return;
  const im=await createImageBitmap(blob);
  if(im.width>4800||im.width<800||Math.abs(im.width/im.height-2)>.04){im.close();return}
  const cv=document.createElement('canvas'),ctx=cv.getContext('2d');
  cv.width=im.width;cv.height=im.height;ctx.drawImage(im,0,0);im.close();
  const src=ctx.getImageData(0,0,cv.width,cv.height);
  const a={...r,az:f.properties['view:azimuth']};
  signal.throwIfAborted();
  const worker=new Worker('cropWorker68.js?v=68');
  let result;
  try{
   result=await new Promise((resolve,reject)=>{
    signal.addEventListener('abort',()=>reject(Error('stop')),{once:true});
    worker.onmessage=e=>resolve(e.data);worker.onerror=reject;worker.postMessage({src,a},[src.data.buffer])
   })
  }finally{worker.terminate()}
  if(!result)return;
  cv.width=720;cv.height=360;ctx.putImageData(new ImageData(result.pixels,720,360),0,0);
  const link=r.license==='etalab-2.0'?'https://alliance.numerique.gouv.fr/licence-ouverte-open-licence/':'https://creativecommons.org/licenses/by-sa/4.0/';
  const viewer=url.includes('openstreetmap.fr/')?'https://panoramax.openstreetmap.fr':'https://panoramax.ign.fr';
  return {rank68:result.c.score,street68:true,facade65:true,by:r.by,license:r.license,link,title:T('Sokak görüntüsü · otomatik kadraj · aday','Street view · auto crop · candidate')+' · '+r.date,img:cv.toDataURL('image/jpeg',.89),url:Street65.href({...r,viewer}),meta:{w:720,h:360,x:.5,y:.5,quality:1}}
 }
 async function find(p,ctrl){
  if(!Live67.allowed(p)||Date.now()<pause||typeof createImageBitmap!=='function')return;
  const signal=AbortSignal.any([ctrl.signal,AbortSignal.timeout(12500)]);
  const entry=Panoramas65[p.type+':'+p.id];
  const seed=entry&&Street65.ray(p.lat,p.lng,entry).d<25?entry.picks:[];
  if(!p.poly?.length&&!p.ring?.length&&p.type==='way'){
   // Point-only search results can resolve a real footprint on demand.
   const body=await fetchLimited('https://api.openstreetmap.org/api/0.6/way/'+p.id+'/full.json',signal,500000).catch(()=>null);
   if(body){
    const data=JSON.parse(await body.text()),way=data.elements?.find(v=>v.type==='way'&&v.id===Number(p.id));
    if(!way||!Live67.allowed({...p,tags:way.tags})||!Places18.kind(way.tags))return;
    const nodes=new Map(data.elements.filter(v=>v.type==='node').map(v=>[v.id,v]));
    const ring=way.nodes.map(id=>nodes.get(id));
    if(ring.length>=4&&ring.length<=400&&ring[0]===ring.at(-1)&&ring.every(v=>v&&Street65.ray(v.lat,v.lon,p).d<120))p={...p,ring:ring.map(v=>[v.lon,v.lat])}
   }
  }
  if(!seed.length&&!p.poly?.length&&!p.ring?.length)return;
  const data=await fetchLimited('https://api.panoramax.xyz/api/search?bbox='+Street65.bounds(p)+'&limit=100',signal,3000000);
  const {features}=JSON.parse(await data.text());
  if(!Array.isArray(features))return;
  const picks=Street65.rank(p,features.slice(0,100));
  let best;
  for(const r of picks.slice(0,2)){
   if(signal.aborted||Date.now()<pause)break;
   if(!r.span)r.span=seed.find(v=>v.id===r.id)?.span;
   if(!r.span)continue;
   const shot=await project(r,features.find(f=>f.id===r.id),signal).catch(()=>null);
   if(shot&&(!best||best.rank68<shot.rank68))best=shot;
   if(best?.rank68>=1)break
  }
  return best
 }
 return {find}
})();

;
/* process68.js */
const Process68=(()=>{
 let timer,session;
 const tr=(...a)=>Locale52.current==='ko'?Locale52.t(a[0],a[1]):a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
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
   msg.innerHTML='<strong>'+phase+'</strong><p>'+(done?(a?Multi77.summary(s.samples,Locale52.current)+'<br>'+Multi77.describe(a)+'<br>':'')+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.'):T('İç mekandaki saf çizgilerini ve mihrap izlerini kontrol ediyoruz.','Checking the interior for prayer rows and mihrab cues.'))+'</p>'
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
 // Ignore a resized or recompressed copy of the same photograph in a single
 // mosque session. Retain the original source and never vote on a compass axis.
 function signature(pixels,w,h){
  if(w<32||h<32||pixels.length!==w*h*4)return;
  const cells=new Float32Array(144),n=new Uint16Array(144);
  for(let y=0;y<h;y+=2)for(let x=0;x<w;x+=2){
   const k=Math.floor(y*12/h)*12+Math.floor(x*12/w),i=(y*w+x)*4;
   cells[k]+=pixels[i]*.299+pixels[i+1]*.587+pixels[i+2]*.114;n[k]++
  }
  let mean=0;
  for(let k=0;k<144;k++){cells[k]/=n[k];mean+=cells[k]/144}
  const sigma=Math.sqrt(cells.reduce((s,x)=>s+(x-mean)**2,0)/144);
  if(sigma<12)return;
  return {aspect:w/h,mean,sigma,cells}
 }
 function samePhoto(a,b){
  if(!a||!b||Math.abs(a.aspect/b.aspect-1)>.012||Math.abs(a.mean-b.mean)>12||Math.abs(a.sigma-b.sigma)>9)return false;
  let d=0;
  for(let k=0;k<144;k++)d+=((a.cells[k]-a.mean)/a.sigma-(b.cells[k]-b.mean)/b.sigma)**2;
  return d/144<.012
 }
 // Pair tests use the common visible span; extrapolated intersections and
 // two edges of the same narrow band must not create a second row.
 function family(rows,w=1,h=1){
  if(!Array.isArray(rows)||![w,h].every(x=>Number.isFinite(x)&&x>0))return [];
  const bands=[];
  for(const line of rows.slice(0,40)){
   if(!Array.isArray(line)||line.length!==4||!line.every(v=>Number.isFinite(v)&&v>=0&&v<=1))continue;
   let [x,y,u,v]=line;
   if(u<x)[x,y,u,v]=[u,v,x,y];
   if(u-x<.18||(y+v)/2<.42)continue;
   const slope=(v-y)/(u-x),angle=Math.atan2((v-y)*h,(u-x)*w)*180/Math.PI;
   if(Math.abs(angle)>48)continue;
   bands.push({line:[x,y,u,v],x,u,span:u-x,angle,at:t=>y+slope*(t-x)})
  }
  bands.sort((a,b)=>b.span-a.span||a.x-b.x||a.at(.5)-b.at(.5)||a.angle-b.angle);
  function pair(a,b){
   const l=Math.max(a.x,b.x),r=Math.min(a.u,b.u);
   if(r-l<.15||Math.abs(a.angle-b.angle)>12)return false;
   const left=a.at(l)-b.at(l),right=a.at(r)-b.at(r);
   return left*right>0&&Math.min(Math.abs(left),Math.abs(right))>=.012&&Math.abs(left+right)/2>=.028
  }
  let best=[],score=0;
  for(const seed of bands){
   const set=[seed];
   for(const b of bands)if(set.every(a=>pair(a,b)))set.push(b);
   const weight=set.length+set.reduce((sum,b)=>sum+b.span,0)/50;
   if(weight>score){best=set;score=weight}
  }
  return best.map(b=>b.line)
 }
 function repeated(rows,w,h){return family(rows,w,h).length>=2}
 function inspect(pred,w,h,f){
  const rows=family(pred.rows,w,h),x=pred.x;
  const angles=rows.map(([a,b,c,d])=>Math.atan2((d-b)*h,(c-a)*w)*180/Math.PI);
  const result={rows,x,slope:angles.length?Optics.med(angles):null,reason:'few'};
  if(rows.length<2)return result;
  if(!Number.isFinite(f)||f<12||f>250)return {...result,reason:'lens'};
  // Very wide or tall frames may be cropped or stitched. A nominal EXIF
  // focal length alone cannot certify the field of view for these frames.
  if(Math.max(w/h,h/w)>2)return {...result,reason:'crop'};
  if(pred.refs?.length!==3)return {...result,reason:'wall'};
  try{
   const lines=[...pred.refs,...rows].map(l=>l.map((v,i)=>v*(i%2?h:w)));
   // Zero is only a coordinate origin. Neither the Kaaba nor the footprint
   // participates in the relative measurement, and no azimuth is returned.
   const options={w,h,f,lines,ref:0,err:.1};
   const plan=Optics.plan(options);
   if(!plan)return {...result,reason:'horizon'};
   const solution=Optics.solve(options);
   if(!solution.unstable&&solution.uncertainty<=12){
    result.fit={delta:solution.delta,uncertainty:solution.uncertainty};
    result.reason='relative';return result
   }
  }catch{}
  return {...result,reason:'unstable'}
 }
 function describe(a){
  if(!a)return '';
  if(a.fit)return T('Saf çizgisi − duvar çizgisi','Row line vs. wall')+' '+signed(a.fit.delta)+' ±'+format(a.fit.uncertainty);
  if(a.reason==='lens'&&Number.isFinite(a.o?.focusHint94))return T('Tahmini odak','Estimated focal length')+' · '+String(a.o.focusHint94).replace('.',T(',','.'))+' mm · '+T('Doğrulama gerekli','Verify before use');
  if(!a.rows.length)return T('Belirgin saf izi yok.','No clear row cue.');
  return ({
   few:T('Tek çizgi yeterli değil.','One line is insufficient.'),
   crop:T('Kadraj çok geniş veya uzun. Kırpma ve odak bilgisini kontrol et.','Extreme aspect ratio. Check crop and focal length.'),
   lens:T('35 mm eşdeğer odak uzaklığı eksik.','Missing 35 mm equivalent focal length.'),
   wall:T('İki düşey ve bir duvar çizgisi gerekli.','Two verticals and a wall line are required.'),
   horizon:T('Çizgiler zemin düzlemine aktarılamadı.','Lines could not be projected onto the floor.'),
   unstable:T('Perspektif çözümü kararsız.','Unstable perspective fit.')
  })[a.reason]||''
 }
 // A relative fit belongs to one wall in one frame. Count capture groups
 // for coverage only, since different walls need not have the same yaw.
 function coverage(frames){
  const fits=frames.filter(a=>a.fit),dated=fits.filter(({o})=>{
   const day=Date.parse(o.date+'T00:00:00Z');
   return (o.hash||o.url||o.video)&&Number.isFinite(day)&&new Date(day).toISOString().slice(0,10)===o.date&&day<=Date.now()
  });
  // Group before filtering so a repeated video or date can bridge two fits.
  const eligible=new Set(dated.map(a=>a.o));
  const groups=Optics.groups(frames.map(a=>a.o)).filter(g=>g.some(o=>eligible.has(o))).length;
  return {fits:fits.length,groups}
 }
 function best(frames){
  const score=a=>(a.rows.length?100:0)+(a.rows.length>=2?30:0)+(a.fit?20:0)+(a.x!=null?10:0)+Math.min(6,a.rows.length);
  return frames.reduce((a,b)=>!a||score(b)>score(a)?b:a,null)
 }
 function summary(frames,lang){
  const n=frames.length,r=frames.filter(a=>a.rows.length).length,m=frames.filter(a=>a.x!=null).length;
  const [photo,row,niche]=({tr:['Fotoğraf','Saf izi','Mihrap adayı'],de:['Fotos','Reihenspuren','Möglicher Mihrab'],fr:['Photos','Traces de rangs','Mihrab possible'],'zh-Hans':['照片','排线线索','疑似米哈拉布'],'zh-Hant':['照片','排線線索','疑似米哈拉布']})[lang]||['Photos','Row cues','Possible mihrab'];
  return n?photo+' '+n+' · '+row+' '+r+'/'+n+' · '+niche+' '+m+'/'+n:''
 }
 return {coverage,usable,unique,best,summary,signature,samePhoto,repeated,family,inspect,describe}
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

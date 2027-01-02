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

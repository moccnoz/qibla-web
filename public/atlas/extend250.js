// Optional views. No inventory, camera, or user data is fetched on initial load.
const Extend250=(()=>{
 const A='/atlas/',id=p=>p.type[0]+p.id;
 const el=(tag,text,cls)=>{const e=document.createElement(tag);if(text!=null)e.textContent=text;if(cls)e.className=cls;return e};
 function button(text,run){const e=el('button',text);e.type='button';e.onclick=run;return e}
 const memo=new Map();
 function load(name){
  if(!memo.has(name))memo.set(name,fetch(A+name+'.json?v=288').then(r=>{if(!r.ok)throw Error();return r.json()}).catch(e=>{memo.delete(name);throw e}));
  return memo.get(name)
 }
 function gallery(node,p){
  const cover=node.querySelector('figure');
  if(!cover)return;
  const open=button(T('Tam ekran','Full screen'),async()=>{
   const images=[...node.querySelectorAll('figure')].map(f=>({src:f.querySelector('img')?.src,credit:f.querySelector('figcaption')?.cloneNode(true)})).filter(f=>f.src);
   if(!images.length)return;
   const box=el('dialog',null,'viewer250'),pic=el('img'),title=el('strong',Locale52.label(p)),bar=el('div'),note=el('div'),pos=el('span'),message=el('p');
   box.setAttribute('aria-label',title.textContent);pos.setAttribute('aria-live','polite');
   const prev=button('←',()=>change(-1)),next=button('→',()=>change(1)),close=button(T('Kapat','Close'),()=>box.close());
   prev.setAttribute('aria-label',T('Önceki','Previous'));next.setAttribute('aria-label',T('Sonraki','Next'));
   let i=0,x,y;
   const zoom=button('2×',()=>magnify(!stage.classList.contains('large269')));
   function magnify(on){
    stage.classList.toggle('large269',on);zoom.setAttribute('aria-pressed',String(on));
    zoom.textContent=on?'1×':'2×';zoom.setAttribute('aria-label',on?T('Ekrana sığdır','Fit image'):T('İki kat büyüt','Zoom in'));
    stage.scrollLeft=on?stage.clientWidth/2:0;stage.scrollTop=on?stage.clientHeight/2:0
   }
   function change(d){
    if(d||!pic.src)magnify(false);
    i=(i+d+images.length)%images.length;
    pos.textContent=(i+1)+' / '+images.length;
    prev.disabled=next.disabled=images.length<2;
    pic.alt=title.textContent+' · '+pos.textContent;pic.referrerPolicy='no-referrer';
    pic.hidden=message.hidden=false;message.textContent=T('Yükleniyor…','Loading…');
    pic.onload=()=>message.hidden=true;
    pic.onerror=()=>{pic.hidden=true;message.textContent=T('Fotoğraf yüklenemedi. Kaynağı açabilirsin.','Image unavailable. Try the source link.')};
    pic.src=images[i].src;note.replaceChildren(images[i].credit||'')
   }
   box.onkeydown=e=>{if(e.key==='ArrowRight'||e.key==='ArrowLeft'){e.preventDefault();change(e.key==='ArrowRight'?1:-1)}};
   pic.ontouchstart=e=>{x=y=null;if(e.touches.length===1){x=e.touches[0].clientX;y=e.touches[0].clientY}};
   pic.ontouchend=e=>{if(stage.classList.contains('large269')||x==null||e.touches.length)return;const t=e.changedTouches[0],dx=t.clientX-x;if(Math.abs(dx)>Math.max(48,Math.abs(t.clientY-y)*1.5))change(dx<0?1:-1)};
   bar.append(prev,pos,next,zoom,close);const stage=el('div',null,'stage250');stage.append(pic,message);
   box.append(title,stage,note,bar);document.body.append(box);box.onclose=()=>{box.remove();open.focus()};box.showModal();change(0);
   try{
    const item=(await load('gallery250'))[id(p)];
    if(!item||!box.open||images.some(v=>v.src.includes(item.hash))||Math.hypot((p.lat-item.y/1e6)*111200,(p.lng-item.x/1e6)*84000)>40)return;
    const c=el('figcaption');c.innerHTML=credit121({...item,bundled102:true}).replace(/^<figcaption[^>]*>|<\/figcaption>$/g,'');
    images.push({src:A+'facades102/'+item.hash+'.webp',credit:c});change(0)
   }catch{}
  });
  open.className='zoom250';node.append(open)
 }
 const lang=()=>english?'en':'tr';
 const fmt=n=>n.toLocaleString(lang(),{maximumFractionDigits:2});
 function panel(title){
  Tools87.leave();const body=Center33.panel(title,'<div class="dash250"></div>').querySelector('.dash250');
  body.append(button(T('← Araçlar','← Tools'),()=>Tools87.open()));
  return body
 }
 function select(label,list){
  const s=el('select');s.setAttribute('aria-label',label);
  for(const [v,n] of list)s.add(new Option(n,v));
  return s
 }
 function download(name,content,type){
  const url=URL.createObjectURL(new Blob([content],{type})),a=el('a');a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),30000)
 }
 function loadError(root,fn){root.append(button(T('Yüklenemedi · Yeniden dene','Unavailable · Retry'),fn))}
 function openRecord(row){dlg.close();Turkey20.pick(row[0])}
 function collection(){
  try{return new Set(JSON.parse(localStorage.getItem('list223')||'[]').filter(v=>/^w\d+$/.test(v)))}catch{return new Set()}
 }
 async function discovery(){
  const root=panel(T('Mimari keşif','Architecture')),wait=el('p',T('Kayıtlar hazırlanıyor…','Loading…'));root.append(wait);
  try{
   const [{guide}]=await Promise.all([load('report230'),Turkey20.start(),UX120.load(),UX120.load('photo')]);
   if(!root.isConnected)return;wait.remove();
   const input=el('input');input.type='search';input.placeholder=T('Ad, şehir, mimar veya yıl','Name, city, architect or year');input.setAttribute('aria-label',input.placeholder);
   const features=el('div'),list=el('div'),state=el('small'),saved=collection();
   state.setAttribute('role','status');
   const mode=select(T('Görünüm','View'),[['all',T('Türkiye seçkisi','Türkiye selection')],['near',T('Yakındaki yapılar','Nearby buildings')],['sinan','Mimar Sinan'],['saved',T('Gezi listem','My itinerary')],['early',T('1300 öncesi','Before 1300')],['middle','1300–1922'],['late','1923–2026']]);
   let filter='',limit=25;
   UX120.filters(features,v=>{filter=v;reset()});
   const query=()=>norm(input.value).replace(/\b(camileri|camiler|mosques|tarihi|historic|mimar|yapilari|in|the|eserleri|ait)\b/g,' ').trim().split(/\s+/);
   function reset(){limit=25;draw()}
   input.oninput=mode.onchange=reset;
   const controls=el('div',null,'filters250');controls.append(mode,features);
   root.append(el('p',T('Tarih, mimar veya mimari özellik kaydı olan yapılar. Gezi listen yalnızca bu tarayıcıda tutulur.','Buildings with recorded dates, architects or architectural details. Your itinerary stays in this browser.')),input,controls,state,list);
   function draw(){
    list.replaceChildren();
    const q=query(),loc=Location76.get(),m=mode.value;
    if(m==='near'&&!loc){
     state.textContent=T('Yakınlık için bir konum seç.','Choose a point for distances.');
     list.append(button(T('Haritadan seç','Pick on map'),()=>Location76.pick()));return
    }
    const pool=[];
    for(const r of guide){
     const [j,n,c,d,y,x,yr,a,style]=r;
     if(m==='saved'&&!saved.has(r[10])||m==='sinan'&&!a.includes('Mimar Sinan')||m==='early'&&!(yr&&yr<1300)||m==='middle'&&!(yr>=1300&&yr<1923)||m==='late'&&!(yr>=1923))continue;
     if(!q.every(k=>norm([n,c,d,a,style,yr].join(' ')).includes(k)))continue;
     if(filter&&!UX120.matches(Turkey20.preview(j),filter))continue;
     const dist=m==='near'?metric6(loc,{lat:y,lng:x}).m:0;
     if(dist<=50000)pool.push({r,dist})
    }
    pool.sort((a,b)=>a.dist-b.dist||(a.r[6]||9999)-(b.r[6]||9999)||a.r[1].localeCompare(b.r[1],lang()));
    state.textContent=pool.length+' / '+guide.length+(m==='near'?' · 50 km':'')+(pool.length?'':T(' · Filtreleri değiştir.',' · Try other filters.'));
    for(const {r,dist} of pool.slice(0,limit)){
     const line=el('div',null,'place250'),open=button(r[1],()=>openRecord(r)),save=button(saved.has(r[10])?'★':'☆',()=>{
      saved.has(r[10])?saved.delete(r[10]):saved.add(r[10]);
      try{localStorage.setItem('list223',JSON.stringify([...saved]));draw()}catch{state.textContent=T('Liste kaydedilemedi','Unable to save')}
     });
     save.setAttribute('aria-label',T('Gezi listem','My itinerary')+' · '+r[1]);save.setAttribute('aria-pressed',String(saved.has(r[10])));
     open.append(el('small',[r[2],r[3],r[6],r[7],m==='near'&&range6(dist)].filter(Boolean).join(' · ')));
     line.append(open,save);list.append(line)
    }
    if(pool.length>limit)list.append(button(T('Daha fazla','More'),()=>{limit+=25;draw()}))
   }
   draw()
  }catch{wait.remove();loadError(root,discovery)}
 }
 async function heat(root,data,choose){
  const geo=await load('provinces87');if(!root.isConnected)return;
  const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('viewBox','0 0 1000 460');svg.setAttribute('xmlns','http://www.w3.org/2000/svg');svg.setAttribute('role','group');
  const title=T('İllere göre ortanca bina farkı','Median building gap by province');svg.setAttribute('aria-label',title);
  const caption=el('small',T('İle dokun · Açık renk düşük, koyu renk yüksek fark','Select a province · Darker means a larger gap'));
  caption.setAttribute('aria-live','polite');
  const text=(x,y,t,size)=>{const e=document.createElementNS(svg.namespaceURI,'text');e.setAttribute('x',x);e.setAttribute('y',y);e.setAttribute('font-size',size);e.setAttribute('fill','#18213a');e.textContent=t;svg.append(e);return e};
  text(20,30,title+' · °',22);
  const label=text(20,389,'',18);
  for(const [name,polys] of Object.entries(geo.outline)){
   const v=data[name];if(!v)continue;
   const p=document.createElementNS(svg.namespaceURI,'path'),info=name+' · '+fmt(v[2])+'° · n='+v[0];
   p.setAttribute('d',polys.flatMap(poly=>poly.map(r=>'M'+r.map(([x,y])=>[(48*(x/10000-25)).toFixed(1),(60*(42.8-y/10000)).toFixed(1)].join(',')).join('L')+'Z')).join(''));
   p.setAttribute('fill',['#cee7fc','#82b4ee','#437ace','#213f90'][v[2]<=4?0:v[2]<=6?1:v[2]<=8?2:3]);p.setAttribute('stroke','#fff');p.setAttribute('fill-rule','evenodd');
   const t=document.createElementNS(svg.namespaceURI,'title');t.textContent=info;p.append(t);p.setAttribute('aria-label',info);p.setAttribute('role','button');p.setAttribute('tabindex','0');
   p.onclick=()=>{caption.textContent=label.textContent=info;choose(name)};
   p.onkeydown=e=>{if(['Enter',' '].includes(e.key)){e.preventDefault();p.onclick()}};svg.append(p)
  }
  text(20,414,T('Açı aralıkları','Intervals')+' · ≤4° / 4–6° / 6–8° / >8° · Qible · OSM',15);
  text(20,440,geo.credit,12);svg.style.background='#fff';
  root.replaceChildren(svg,caption,button(T('Haritayı indir · SVG','Save map · SVG'),()=>download('qible.svg',new XMLSerializer().serializeToString(svg),'image/svg+xml')))
  root.append(button(T('Çevrimdışı rapor · HTML','Offline report · HTML'),()=>{
   const main=el('main'),table=el('table'),copy=svg.cloneNode(true);
   copy.querySelectorAll('path').forEach(p=>{p.removeAttribute('role');p.removeAttribute('tabindex')});
   const row=(tag,values)=>{const tr=el('tr');values.forEach(v=>tr.append(el(tag,String(v))));table.append(tr)};
   row('th',[T('İl','Province'),'n',T('Ortalama','Mean'),T('Ortanca','Median')]);
   for(const [name,v] of Object.entries(data).sort(([a],[b])=>a.localeCompare(b,'tr')))row('td',[name,v[0],fmt(v[1])+'°',fmt(v[2])+'°']);
   main.append(el('h1',title),el('p',T('Seçili OSM bina eksenlerinin kıbleye göre açı farkı. İçerideki saf yönü farklı olabilir.','Gap between selected OSM building axes and qibla. Indoor rows can differ.')),copy,el('p',geo.credit),table);
   download('qible-250.html','<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Qible · V250</title><style>main{max-width:960px;margin:auto;font:16px system-ui;overflow-wrap:anywhere}svg,table{width:100%}td,th{padding:5px;text-align:start;border-bottom:1px solid #ccc}h1{font-size:1.4em}</style>'+main.outerHTML,'text/html')
  }))
 }
 async function report(){
  const host=panel(T('Bina ekseni ve kıble','Building axes and qibla'));
  const wait=el('p',T('Hesaplar yükleniyor…','Loading…'));host.append(wait);
  try{
   const data=await load('report230');if(!host.isConnected)return;wait.remove();
   const dim=select(T('Grupla','Group'),[['province',T('İller','Provinces')],['country',T('Ülkeler','Countries')],['century',T('Yüzyıl','Century')],['period',T('Tarih aralığı','Date range')],['architect','Mimar Sinan']]);
   const names=new Intl.DisplayNames([lang()],{type:'region'}),labels=k=>dim.value==='country'?names.of(k):dim.value==='century'?k+T('. yüzyıl',' c.'):k;
   const map=el('div'),list=el('div'),actions=el('div',null,'filters250'),highlight=el('p');
   let all=[];
   actions.append(button('CSV ↓',()=>download('qible.csv','\ufeff'+[['Group','N','Mean','Median','0-5','5-10','10+'],...all.map(([k,v])=>[labels(k),...v])].map(r=>r.join(';')).join('\r\n'),'text/csv')),button(T('Yazdır / PDF','Print / PDF'),()=>window.print()));
   host.append(dim,el('p',T('OSM bina izlerinin kıbleye en yakın dik ekseni kullanılır. Bu örneklem saf yönünü veya ülkenin tüm camilerini temsil etmez. Tarih grupları bugünkü yapıyı kayıttaki yıla göre gösterir.','Uses the nearer of two perpendicular axes of OSM outlines. Samples do not represent prayer rows or all mosques. Dates group current footprints by recorded year.')),map,highlight,actions,el('small',T('Ortanca · Ortalama · Örnek sayısı · Çubuklar sırasıyla ≤5°, 5–10° ve >10°','Median · Mean · Sample · Bars show ≤5°, 5–10°, >10°')),list);
   const show=(k,v)=>labels(k)+' · '+fmt(v[2])+'° / '+fmt(v[1])+'° · n='+fmt(v[0]);
   function draw(){
    highlight.textContent='';list.replaceChildren();map.hidden=dim.value!=='province';
    all=Object.entries(data[dim.value]).sort((a,b)=>dim.value==='century'?Number(a[0])-Number(b[0]):b[1][0]-a[1][0]);
    for(const [k,v] of all){
     const row=el('details'),name=el('summary',show(k,v)),bar=el('span',null,'bar250');
     for(const m of v.slice(3)){const seg=el('i');seg.style.width=(100*m/v[0])+'%';bar.append(seg)}
     name.append(bar);row.append(name,el('small','≤5° · '+v[3]+' / 5–10° · '+v[4]+' / >10° · '+v[5]));list.append(row)
    }
   }
   dim.onchange=draw;draw();
   heat(map,data.province,k=>highlight.textContent=show(k,data.province[k])).catch(()=>map.textContent=T('Harita yüklenemedi. Listeyi kullan.','Map unavailable. Use the list.'))
  }catch{wait.remove();loadError(host,report)}
 }
 document.addEventListener('click',e=>{
  const action=e.target.closest('[data-dash250]')?.dataset.dash250;
  if(action==='report')report();if(action==='discover')discovery()
 });
 function controls(){
  return '<button class="line87" data-dash250="discover">'+ic('bookmark',21)+'<span>'+T('Mimari keşif','Architecture')+'<small>'+T('Mimar, dönem ve gezi listem','Architect, dates and itinerary')+'</small></span></button><button class="line87" data-dash250="report">'+ic('analysis',21)+'<span>'+T('Bina ekseni ve kıble','Building axes and qibla')+'<small>'+T('İl haritası ve karşılaştırmalar','Province map and comparisons')+'</small></span></button>'
 }
 return {gallery,controls,report,discovery}
})();

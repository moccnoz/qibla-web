const Center33=(()=>{

 const button=(k,text,icon='next',active=false)=>`<button type="button" data-a="v33:${k}" class="act33${active?' solid33':''}">${ic(icon,17)}${text}</button>`;
 function panel(title,html){
  hideMenus();modal='center33';dlg.classList.remove('review','compare6');
  dlg.innerHTML=`<div class="dialogbody hub33"><div class="row"><h2>${title}</h2>${ib('close','x',T('Kapat','Close'))}</div>${html}</div>`;
  if(!dlg.open)dlg.showModal();
  dlg.scrollTop=0;
  return dlg.querySelector('.hub33')
 }
 function guide(){
  const p=selectedPlace(),known=Trust33.grade(p).located,empty=known&&/^(İsimsiz|Unnamed|Unbenannte|Mosquée sans nom|未命名)/.test(p.n);
  const copy={
   ko:['','지도 둘러보기','장소를 검색한 뒤 모스크를 눌러 정보를 확인하세요.','키블라 찾기','위치와 센서를 켜고 휴대전화를 수평으로 든 채 화살표를 맞추세요.','결과 읽기','건물 방향과 실내 예배 대열은 다를 수 있습니다. ≈는 제안된 이름입니다.','이름 제안','지도 검색','근거 보기'],
   tr:['Qible, bulunduğun noktadan Kabe yönünü bulmana ve camilerin yönünü incelemene yardımcı olur.','Haritada keşfet','Bir yer ara veya haritayı kaydır. Bir camiye dokunarak kartını aç.','Kıbleyi bul','Konumunu kullan ve sensörü aç. Telefonunu düz tutup ok hizalanana kadar dön.','Sonucu yorumla','Sapma bina ekseniyle kıble arasındaki açıdır. İçerideki saf yönü farklı olabilir. ≈ önerilen adı gösterir.','Ad öner','Haritada ara','Kanıtları incele'],
   en:['Qible shows the direction of the Kaaba and helps you explore how mosques are oriented.','Explore the map','Search or pan, then tap a mosque to open its card.','Find the Qibla','Use your location and start the sensor. Hold your phone flat and turn until aligned.','Read the result','Deviation compares the building axis with the Qibla. Prayer rows may differ. ≈ marks a suggested name.','Suggest a name','Search map','View evidence'],
   de:['Qible zeigt die Richtung zur Kaaba und die Ausrichtung von Moscheen.','Karte erkunden','Suche einen Ort oder verschiebe die Karte. Tippe auf eine Moschee.','Qibla finden','Standort und Sensor aktivieren. Halte das Handy flach und drehe dich, bis der Pfeil ausgerichtet ist.','Ergebnis lesen','Die Abweichung vergleicht Gebäudeachse und Qibla. Gebetsreihen können anders verlaufen. ≈ steht für einen Namensvorschlag.','Name vorschlagen','Karte durchsuchen','Belege ansehen'],
   fr:['Qible indique la direction de la Kaaba et permet de comparer l’orientation des mosquées.','Explorer la carte','Cherchez un lieu ou déplacez la carte. Touchez une mosquée pour ouvrir sa fiche.','Trouver la qibla','Activez la position et le capteur. Gardez le téléphone à plat et tournez pour aligner la flèche.','Lire le résultat','L’écart compare l’axe du bâtiment à la qibla. Les rangs peuvent différer. ≈ indique un nom proposé.','Proposer un nom','Rechercher','Voir les indices'],
   'zh-Hans':['Qible 帮助你找到天房的方向，并查看清真寺的建筑朝向。','浏览地图','搜索地点或移动地图，轻触清真寺查看详情。','寻找朝向','启用定位和传感器，将手机水平放置，转身直到箭头对准。','理解结果','偏差表示建筑轴线与礼拜方向的夹角。室内礼拜行列的方向可能不同。≈ 表示建议名称。','建议名称','搜索地图','查看依据'],
   'zh-Hant':['Qible 助你找出天房方向，並查看清真寺的建築朝向。','瀏覽地圖','搜尋地點或移動地圖，輕觸清真寺查看詳情。','尋找朝向','啟用定位及感應器，平放手機並轉身，直至箭頭對準。','了解結果','偏差指建築軸線與禮拜方向之間的夾角。室內禮拜行列的方向可能不同。≈ 表示建議名稱。','建議名稱','搜尋地圖','查看依據']
  }[Locale52.current];
  const host=panel(Locale52.intro[0],'<p class="intro84">'+Locale52.intro[1]+'</p>'+
   ['map','compass','angle'].map((k,i)=>'<div class="step52"><i>'+ic(k,21)+'</i><div><b>'+copy[1+i*2]+'</b><p>'+copy[2+i*2]+'</p></div></div>').join('')+
   '<div class="context52"><small>'+esc(Locale52.label(p))+'</small>'+button(known?'trust':'find52',known?copy[9]:copy[8],known?'analysis':'search')+'</div>'+
   button('live52',T('Canlı kıble','Live Qibla'),'compass',true)+
   (typeof Asia53==='undefined'?'':button('asia53',Asia53.title(),'world'))+
   (false?button('name52',copy[7],'photo',empty):'')+button('about52',T('Hakkında','About'),'help')+Fast70.credit('how_it_works'));
  host.classList.add('guideBody52')
 }

 function trust(){
  const p=selectedPlace(),g=Trust33.grade(p),r=g.reading;
  const reason={
   empty:T('Saf ölçümü eklenmedi.','No row measurement yet.'),
   conflict:T('Ölçümler çelişiyor. Saf yönü için sonuç askıda.','Readings conflict. Row bearing withheld.'),
   single:T('Bağımsız bir kaynak daha gerekli.','One more independent source is needed.'),
   wide:T('Ölçüm aralığı çok geniş.','Measurement range too wide.'),
   invalid:T('Tarih, referans veya ölçüm kontrolü gerekiyor.','Check date, reference or measurement.'),
   unverified:T('Ölçüm doğrulama bekliyor.','Measurement needs review.')
  }[g.reason];
  const lines=[[T('Hesaplanan kıble','Calculated qibla'),format(p.q)],
   [T('Bina ekseni','Building axis'),g.building?format(p.baseAxis)+' ↔ '+format(Optics.wrap(p.baseAxis+180)):'—'],
   [T('Saf yönü','Row bearing'),r?format(r.axis)+' ± '+format(r.width):'—'],
   [T('Bağımsız kayıt grubu','Source groups'),g.groups]];
  if(r&&g.building)lines.push([T('Saf ve bina ekseni farkı','Rows vs building axis'),format(Math.abs(Optics.ax(p.baseAxis-r.axis)))]);
  panel(T('Kanıt düzeyi','Evidence level'),`<p>${esc(p.n)}</p>
   <div class="level33"><strong>${g.level}<small>/4</small></strong><div>${Trust33.bars(g)}<b>${Trust33.label(g)}</b></div></div>
   ${lines.map(([key,value])=>`<div class="item33"><span>${key}</span><b>${value}</b></div>`).join('')}
   <p role="status">${reason||(r?T('Saf ölçümü','Row reading')+' · '+stateLabel(r.kind)+' · '+T('Sapma','Deviation')+' '+format(r.gap):T('Ölçümü kontrol et','Check measurement'))}</p>
   <details><summary>${T('Bu düzey nasıl hesaplanıyor?','How is the level calculated?')}</summary>
   <ol>${[T('Konum kaydı','Mapped location'),T('Bina ekseni tahmini','Building axis estimate'),T('Kullanıcı onaylı saha ölçümü veya tutarlı bağımsız fotoğraf ölçümleri','User-confirmed field reading or consistent independent photo measurements'),T('Farklı kaynak gruplarından gelen uyumlu saha ve fotoğraf ölçümleri','Consistent field and photo readings from different groups')].map(x=>`<li>${x}</li>`).join('')}</ol>
   <p>${T('Kıbleye yakınlık, aday fotoğraflar ve 3B canlandırma puanı artırmaz. Aynı tarih veya kaynağa bağlı ölçümler bir gruptur. Saf kayıtları bu cihazda saklanır.','Alignment, candidate images and 3D views add no points. Readings sharing a date or source form one group. Row records are local to this device.')}</p></details>
   ${!p.aux&&!p.unknown?button('lab',labName(),'scan',true):''}
   <div class="duo33">${button('scans',T('Taramalar','Scans'),'layers')}</div>`)
 }
 const kinds=()=>({missing:T('Eksik cami veya mescit','Missing mosque or prayer room'),location:T('Yanlış konum','Wrong position'),floor:T('Kat ve erişim','Floor and access'),closed:T('Kapalı mekan','Closed site'),direction:T('Saf veya bina yönü','Row or building direction'),duplicate:T('Mükerrer kayıt','Duplicate'),name:T('İsim düzeltmesi','Name correction')});
 function mapPoint(x=cx,y=cy){
  return {lat:+(Math.atan(Math.sinh(Math.PI*(1-(y+6138)/8192)))/rad).toFixed(6),lng:+((x+9506)*360/16384-180).toFixed(6)}
 }
 let draft;
 async function resize52(file){
  if(!['image/jpeg','image/png','image/webp'].includes(file.type)||file.size>10000000)throw Error();
  const img=await createImageBitmap(file,{imageOrientation:'from-image'});
  try{
   if(Math.min(img.width,img.height)<100||img.width*img.height>36000000)throw Error();
   for(const limit of [720,560,420,320]){
    const scale=Math.min(1,limit/Math.max(img.width,img.height));
    const c=document.createElement('canvas');c.width=Math.round(img.width*scale);c.height=Math.round(img.height*scale);
    const ctx=c.getContext('2d',{alpha:false});ctx.fillStyle='#fff';ctx.fillRect(0,0,c.width,c.height);ctx.drawImage(img,0,0,c.width,c.height);
    const result=c.toDataURL('image/jpeg',.79);
    if(result.startsWith('data:image/jpeg;base64,')&&result.length<82000)return result
   }
   throw Error()
  }finally{img.close()}
 }
 function attach52(f,d){
  const box=f.querySelector('.attach52'),picker=box.querySelector('input'),image=box.querySelector('img'),remove=box.querySelector('button'),info=box.querySelector('small');
  let revision=0;
  const sync=()=>{
   box.hidden=d.kind!=='name';
   if(box.hidden){revision++;delete d.photo;picker.value='';info.textContent=''}
   image.hidden=remove.hidden=!d.photo;
   if(d.photo)image.src=d.photo;else image.removeAttribute('src');
   f.querySelector('[type=submit]').disabled=false
  };
  sync();
  f.elements.kind?.addEventListener('change',()=>{d.kind=f.elements.kind.value;sync()});
  remove.onclick=()=>{revision++;delete d.photo;picker.value='';info.textContent='';sync()};
  picker.onchange=async()=>{
   const file=picker.files[0];if(!file)return;
   const id=++revision;
   f.querySelector('[type=submit]').disabled=true;
   info.textContent=T('Görsel hazırlanıyor…','Preparing image…');
   try{
    const url=await resize52(file);
    if(id!==revision||!f.isConnected)return;
    d.photo=url;info.textContent=T('Önizlemeyi kontrol et.','Check the preview.')
   }catch{
    if(id!==revision)return;
    delete d.photo;info.textContent=T('Görsel açılamadı. En çok 10 MB, JPEG, PNG veya WebP seç.','Choose a valid JPEG, PNG or WebP up to 10 MB.')
   }finally{if(id===revision){picker.value='';sync()}}
  }
 }

 function form(mode){return panel(T('Öneriler','Suggestions'),T('Bu önizlemede kayıt kapalı.','Saving disabled in preview.'));
  const p=selectedPlace();
  if(mode!=='resume'){
   const missing=mode==='new'||!Trust33.grade(p).located;
   draft={id:crypto.randomUUID(),site:missing?'':dbKey(p),name:missing||mode==='name'?'':p.n.slice(0,160),kind:missing?'missing':mode==='name'?'name':'location',note:'',source:'',
    ...(missing?mapPoint(cx+(fx-screenX)/S,cy+(fy-screenY)/S):{lat:+p.lat.toFixed(6),lng:+p.lng.toFixed(6)})}
  }
  const d=draft;
  const host=panel(d.site?T('Düzeltme öner','Suggest edit'):T('Yeni ibadet yeri','New place of worship'),`<form>
   ${d.site?`<label>${T('Bildirim türü','Category')}<select name="kind">${Object.entries(kinds()).filter(([k])=>k!=='missing').map(([k,text])=>`<option value="${k}" ${k===d.kind?'selected':''}>${text}</option>`).join('')}</select></label>`:''}
   <label>${T('Cami veya mescit adı','Mosque or prayer room')}<input required name="name" maxlength="160" value="${esc(d.name)}" placeholder="${T('Örn. AVM Mescidi','e.g. Mall prayer room')}"></label>
   <div class="duo33">${['lat','lng'].map((k,i)=>`<label>${i?T('Boylam','Longitude'):T('Enlem','Latitude')}<input type="number" step="any" min="-${i?180:90}" max="${i?180:90}" name="${k}" required value="${esc(d[k])}"></label>`).join('')}</div>
   ${button('locate',T('Haritadan seç','Choose on map'),'center')}
   <div class="attach52" hidden><label>${T('Tabela fotoğrafı · isteğe bağlı','Sign photo · optional')}<input type="file" accept="image/jpeg,image/png,image/webp"></label>
    <p>${T('Sadece tabelayı çek. Kişiler ve plakalar görünmesin. Fotoğraf küçültülür ve çekim bilgileri temizlenir.','Show the sign only. Avoid faces and vehicle plates. The photo is resized and metadata removed.')}</p>
    <small role="status"></small><img alt="${T('Önizleme','Preview')}" hidden><button type="button" class="act33" hidden>${T('Fotoğrafı kaldır','Remove photo')}</button>
   </div>
   <label>${T('Açıklama','Details')}<textarea name="note" maxlength="600" minlength="3" required placeholder="${T('Kat, giriş veya düzeltilmesi gereken bilgi','Floor, entrance or correction')}">${esc(d.note)}</textarea></label>
   <label>${T('Kaynak bağlantısı · isteğe bağlı','Source URL · optional')}<input type="url" name="source" placeholder="https://" maxlength="500" value="${esc(d.source)}"></label>
   <p>${T('Öneri özel inceleme dosyana kaydedilir. Harita kayıtları değişmez. Kişisel bilgi ekleme.','Saved to your private review file. Map data stays unchanged. Omit personal details.')}</p>
   <div role="status"></div><button class="act33 solid33" type="submit">${T('İncelemeye kaydet','Save for review')}</button>
   </form>`);
  const f=host.querySelector('form');
  attach52(f,d);
  const capture=()=>{Object.assign(d,Object.fromEntries(new FormData(f)))};
  f.oninput=capture;f.onchange=capture;
  f.onsubmit=async e=>{
   e.preventDefault();capture();
   const status=f.querySelector('div[role=status]'),submit=f.querySelector('[type=submit]');
   const data={...d,name:d.name.trim(),source:d.source.trim(),lat:Number(d.lat),lng:Number(d.lng)};
   if(submit.disabled)return;
   submit.disabled=true;for(const input of f.elements)input.disabled=true;
   try{
    const doc=await request('POST',data);
    if(host.isConnected&&dlg.open)list(doc,true)
   }catch(error){status.textContent=error.message;for(const input of f.elements)input.disabled=false}
  }
 }

 function locate(){
  stopFly();dlg.close();
  if(orbitUI.active)orbitUI.flip(false);
  const prev={cx,cy,locked,manualZoom,cardOpen};
  locked=false;cardOpen=false;
  if(draft.lat!==''&&draft.lng!==''&&Math.abs(+draft.lat)<85.05&&Math.abs(+draft.lng)<=180){
   [cx,cy]=xy5(+draft.lat,+draft.lng)
  }
  cardUI();size();paint();
  const box=document.createElement('section');
  box.className='picker33';
  box.innerHTML=`<div>${ic('center',36)}</div><footer>${button('cancel',T('Vazgeç','Cancel'),'x')}${button('confirm',T('Merkezi seç','Use center'),'check',true)}</footer>`;
  map.parentElement.append(box);document.body.classList.add('picking33');
  const exit=accept=>{
   if(accept)Object.assign(draft,mapPoint());
   box.remove();document.body.classList.remove('picking33');document.removeEventListener('keydown',key,true);
   ({cx,cy,locked,manualZoom,cardOpen}=prev);cardUI();size();paint();form('resume')
  };
  const key=e=>{if(e.key==='Escape'){e.preventDefault();e.stopImmediatePropagation();exit(false)}};
  document.addEventListener('keydown',key,true);
  box.querySelector('[data-a="v33:confirm"]').onclick=()=>exit(true);
  box.querySelector('[data-a="v33:cancel"]').onclick=()=>exit(false);
  box.querySelector('button').focus()
 }
 async function request(){throw Error(T('Öneriler bu önizlemede kapalı.','Suggestions disabled in preview.'))}
 async function reports(){return panel(T('Öneriler','Suggestions'),T('Bu önizlemede kayıt kapalı.','Saving disabled in preview.'));
  const h=panel(T('Önerilerim','My suggestions'),`<p role="status">${T('Öneriler yükleniyor…','Loading…')}</p>${button('new',T('Eksik yer bildir','Add missing place'),'plus')}`);
  try{const doc=await request();if(h.isConnected&&dlg.open)list(doc)}
  catch(e){h.querySelector('p').textContent=e.message}
 }
 function list(doc,saved=false,archived=false){
  const shown=doc.features.filter(f=>(f.properties.state==='archived')===archived);
  const host=panel(T('Önerilerim','My suggestions'),`<p role="status">${saved?T('Öneri kaydedildi. ','Suggestion saved. '):''}${T('Yalnızca sen görebilirsin.','Only you can see this file.')}</p>
   <div class="duo33">${button('new',T('Eksik yer bildir','Add missing place'),'plus',true)}</div>
   <div class="item33"><b>${archived?T('Arşiv','Archive'):T('Bekleyen','Pending')} · ${shown.length}</b><button class="flip33">${archived?T('Bekleyenler','Pending'):T('Arşiv','Archive')} ↗</button></div>
   ${shown.map((f,i)=>{
    const p=f.properties,[lng,lat]=f.geometry.coordinates;
    return `<details><summary>${esc(p.name)} · ${kinds()[p.kind]}</summary><p>${esc(p.note)}</p><small>${esc(p.created.slice(0,10))} · ${lat}, ${lng} ${p.source?link(p.source,T('Kaynak ↗','Source ↗')):''}</small>
    ${p.photo?'<img class="reviewPhoto52" src="'+esc(p.photo)+'" alt="'+esc(p.name)+'"><button class="act33" data-remove52="'+i+'">'+T('Fotoğrafı sil','Delete photo')+'</button>':''}
    <button class="act33" data-state33="${i}">${archived?T('Yeniden aç','Reopen'):T('Arşivle','Archive')}</button></details>`
   }).join('')||`<p>${T('Bu listede kayıt yok.','No entries in this list.')}</p>`}
   ${doc.features.length?'<button class="act33 export33">'+T('Fotoğrafsız GeoJSON','GeoJSON without photos')+' ↓</button>':''}`);
  for(const b of host.querySelectorAll('[data-remove52]'))b.onclick=async()=>{
   if(!confirm(T('Fotoğraf özel dosyandan silinsin mi?','Delete the photo from your private file?')))return;
   b.disabled=true;
   try{const doc=await request('PATCH',{id:shown[+b.dataset.remove52].id,removePhoto:true});if(host.isConnected&&dlg.open)list(doc,false,archived)}
   catch(e){host.querySelector('p').textContent=e.message;b.disabled=false}
  };
  host.querySelector('.flip33').onclick=()=>list(doc,false,!archived);
  for(const b of host.querySelectorAll('[data-state33]'))b.onclick=async()=>{
   b.disabled=true;
   try{
    const updated=await request('PATCH',{id:shown[+b.dataset.state33].id,state:archived?'pending':'archived'});
    if(host.isConnected&&dlg.open)list(updated,false,archived)
   }catch(e){host.querySelector('p').textContent=e.message;b.disabled=false}
  };
  if(doc.features.length)host.querySelector('.export33').onclick=()=>{
   const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(doc,(k,v)=>k==='photo'?undefined:v)],{type:'application/geo+json'}));
   a.download='qible-review.geojson';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),30000)
  }
 }

 function summary(n,d){
  let sites,images,partial,date,withImages;
  if(n===29){
   if(d.version!==29||d.review!=='candidate')throw Error('version');
   sites=d.data;date=d.date;partial=sites.filter(s=>s.failed>0);
   images=sites.flatMap(s=>['interior','exterior'].flatMap(k=>s[k].filter(o=>o.key===s.key&&o.kind===k&&Discovery12.safe(o))))
  }else{
   if(d.schema!=='qible-commons/'+n)throw Error('version');
   date=d.updated;sites=n===9?d.status:d.sites;images=n===9?d.items:sites.flatMap(s=>s.rows).map(o=>n===12?Probe39.view(o.v38?Probe38.view(o):o):o);
   partial=sites.filter(s=>n===9?s.failed.length:s.failed>0)
  }
  const keys=new Set(sites.map(s=>s.key)),hashes=new Set();
  if(!Number.isFinite(Date.parse(date))||keys.size!==sites.length)throw Error('records');
  withImages=new Set();
  for(const o of images){
   if(!keys.has(o.key)||!/^[0-9a-f]{40}$/.test(o.hash))throw Error('image');
   hashes.add(o.hash);withImages.add(o.key)
  }
  return {date,keys,hashes,partial:partial.length,withImages:withImages.size,
   rows:images.filter(o=>o.pixels&1).length,niches:images.filter(o=>o.pixels&2).length,
   screened:images.filter(o=>Number.isInteger(o.pixels)).length,
   interiors:n===29?images.filter(o=>o.kind==='interior').length:images.length}
 }
 async function pilot41(host){
  const node=host.querySelector('[data-pilot41]');
  if(!node)return;
  try{
   const r=await fetch('pilot41.json',{signal:AbortSignal.timeout(6500),cache:'no-cache'});
   if(!r.ok)throw Error();
   const {summary:s,items,replays}=await r.json();
   const sites={'way:431611519':T('Tenim Camii · Mekke','Al-Taneem Mosque · Mecca'),'node:5933384088':T('Cuma Camii · Kuba','Juma Mosque · Quba'),'way:444841323':T('Hacı Muhammed Salih · Singapur','Haji Muhammad Salleh · Singapore')};
   if(s.targets!==27||s.done+s.waiting+s.held!==27||!Object.values(s).every(v=>Number.isSafeInteger(v)&&v>=0)||![...items,...replays].every(o=>Discovery12.safe(o)&&Object.hasOwn(sites,o.key)&&/^[01?]{2}$/.test(o.code)&&Number.isInteger(o.pixels)&&(!o.hint||[o.hint.x,o.hint.y].every(n=>Number.isFinite(n)&&n>=0&&n<=1))))throw Error();
   const labels=[T('İz bulunamadı','No cue'),T('Saf','Row'),T('Mihrap','Mihrab'),T('Saf ve mihrap','Row and mihrab')];
   function card(o){
    const box=o.hint?'<i style="left:'+o.hint.x*100+'%;top:'+o.hint.y*100+'%"></i>':'';
    const info=o.hint?T('Olası mihrap bölgesi','Possible mihrab area'):o.pixels?labels[o.pixels]+T(' · model',' · model'):o.code[1]==='1'?T('Mihrap · görsel inceleme','Mihrab · visual review'):labels[0];
    return '<figure><a href="'+esc(o.url)+'" target="_blank" rel="noopener noreferrer"><img decoding="async" loading="lazy" referrerpolicy="no-referrer" data-src="'+esc(o.img)+'" alt="'+esc(o.title)+'">'+box+'</a><figcaption><b>'+sites[o.key]+'</b><small>'+info+'</small><small>'+link(o.url,esc(o.by))+' · '+link(o.link,esc(o.license))+'</small></figcaption></figure>'
   }
   node.innerHTML='<div class="row"><b>'+T('İç mekan taraması','Interior scan')+'</b><span>V41</span></div>'+
    '<p>'+T('Önceki taramada yanıt alınamayan konumlar','Previously missing locations')+'</p>'+
    '<progress value="'+s.done+'" max="'+s.targets+'" aria-label="'+T('Alınan yanıtlar','Responses')+'"></progress>'+
    '<p><b>'+s.done+' / '+s.targets+'</b> '+T('yanıt','responses')+(s.waiting?' · '+s.waiting+T(' bekliyor',' pending'):'')+(s.held?' · '+s.held+T(' elle kontrol',' manual check'):'')+'</p>'+
    '<details><summary>'+T('Yeni iç mekanlar','New interiors')+' ('+items.length+')</summary><p>'+s.files+T(' dosyanın başlığı tarandı. ',' file titles screened. ')+s.screened+T(' görsel incelendi. Konumlar ve yönler teyit bekliyor. Bu kareler ana toplama eklenmedi.',' photos reviewed. Sites and bearings await confirmation. Excluded from totals.')+'</p>'+items.map(card).join('')+'</details>'+
    '<details><summary>'+T('Mihrap adaylarını gör','View mihrab candidates')+' ('+replays.length+')</summary><p>'+T('Mor çerçeve, önceki pilotta kaçan iki olası mihrabı gösterir. Ölçüme katılmaz.','Violet frames show two potential niches missed in the previous pilot. Excluded from measurement.')+'</p>'+replays.map(card).join('')+'</details>'+
    '<details><summary>'+T('Tarama notları','Scan notes')+'</summary><p>'+T('Son kayıtlı sonuçlar gösteriliyor. Yanıt alınan bir bölgede hiç fotoğraf bulunmamış olabilir. Sonuç sınırına ulaşan konum sayısı ','Snapshot. Responses can include locations without photos. Capped responses ')+s.limit+'.</p><p>'+T('Akabe’deki Şuveyh Camii için dört denemede de Wikimedia yoğunluk hatası verdi.','Four Wikimedia attempts for Al-Shuwaikh Mosque in Aqaba returned busy errors.')+'</p><p>'+s.archive+T(' arşiv karesinin ',' archive photos, ')+s.additional+T(' tanesi yakın planda tekrar incelendi. Dört adaydan ikisi eski pilotta, biri önceki etiketlere göre yanlış alarm, biri belirsiz.',' additional crops. Two of four candidates came from the previous pilot, one was a false alert by prior labels and one remains uncertain.')+'</p></details>';
   for(const details of node.querySelectorAll('details'))details.addEventListener('toggle',()=>{
    if(details.open)for(const img of details.querySelectorAll('img[data-src]')){
     img.addEventListener('error',()=>{img.parentNode.querySelector('i')?.remove()},{once:true});
     img.src=img.dataset.src;img.removeAttribute('data-src')
    }
   })
  }catch{node.textContent=T('Tarama özeti yüklenemedi.','Scan summary unavailable.')}
 }
 async function pilot40(host){
  const node=host.querySelector('[data-pilot40]');
  if(!node)return;
  try{
   const r=await fetch('pilot40.json',{signal:AbortSignal.timeout(6500),cache:'no-cache'});
   if(!r.ok)throw Error();
   const {summary:s,items}=await r.json();
   const sites={'way:431611519':T('Tenim Camii · Mekke','Al-Taneem Mosque · Mecca'),'node:5933384088':T('Cuma Camii · Kuba','Juma Mosque · Quba'),'relation:2915220':T('Ulu Cami · Tarudant','Great Mosque · Taroudant')};
   if(items.length!==11||!Object.values(s).every(v=>Number.isSafeInteger(v)&&v>=0)||!items.every(o=>Discovery12.safe(o)&&Object.hasOwn(sites,o.key)&&/^[01]{2}$/.test(o.code)&&Number.isInteger(o.pixels)&&(o.distance===null||Number.isFinite(o.distance))))throw Error();
   const count=(bit)=>items.filter(o=>o.pixels&bit).length;
   const labels=[T('İz bulunamadı','No cue'),T('Saf','Row'),T('Mihrap','Mihrab'),T('Saf ve mihrap','Row and mihrab')];
   const cards=items.slice().sort((a,b)=>b.code.localeCompare(a.code)).map(o=>{
    const manual=Number(o.code[0])+2*Number(o.code[1]),extra=manual&~o.pixels;
    const cues=[o.pixels?labels[o.pixels]+' · '+T('model','model'):'',extra?labels[extra]+' · '+T('görsel inceleme','visual review'):'',o.cue.state==='motif'?T('Desen tekrarı','Repeating pattern'):''].filter(Boolean);
    return '<article><a href="'+esc(o.url)+'" target="_blank" rel="noopener noreferrer"><img loading="lazy" decoding="async" referrerpolicy="no-referrer" width="82" height="82" alt="'+esc(o.title)+'" data-src="'+esc(o.img)+'"></a><div><b>'+sites[o.key]+'</b><small>'+cues.join(' / ').concat(cues.length?'':labels[0])+'</small><small>'+(o.distance==null?T('Kategori eşleşmesi','Category match'):o.distance+T(' m · fotoğraf konumu',' m · photo location'))+'</small><small>'+link(o.url,esc(o.by))+' · '+link(o.link,esc(o.license))+'</small></div></article>'
   });
   node.innerHTML='<div class="row"><b>'+T('İç mekan pilotu','Interior pilot')+'</b><span>V40</span></div><p>'+s.sites+T(' cami · ',' mosques · ')+items.length+T(' fotoğraf',' photos')+'</p>'+
    '<div class="signal40"><i></i>'+count(1)+T(' saf izi',' row cues')+'<i></i>'+count(2)+T(' mihrap izi',' mihrab cues')+'</div>'+
    '<details><summary>'+T('Fotoğrafları incele','Review photos')+'</summary><p>'+T('Renkler modelin bulduğu izleri gösterir. İki halı deseni ve iki ek mihrap görsel incelemede işaretlendi. Konum ve yön teyit bekliyor. Bu pilot ana toplamın dışında.','Colors show model cues. Two carpet patterns and two more mihrabs were marked visually. Locations and directions await review. Excluded from totals.')+'</p>'+cards.join('')+'</details>'+
    '<details><summary>'+T('Kapsam ve eksik yanıtlar','Coverage and missing responses')+'</summary><p>'+s.files+T(' ayrı Wikimedia dosyası ön elemeden geçti. Konum yanıtı ',' distinct Wikimedia files screened. Site responses ')+s.responses+'/'+s.targets+'. '+s.recovered+'/'+s.previous+T(' eski sorgu merkezinden dar alanda yanıt alındı. ',' previously missing search centers returned local results. ')+s.ceiling+T(' konum sonuç sınırında. ',' site reached the limit. ')+s.partial+T(' dosya grubunda ek sayfa var.',' file batches have further pages.')+'</p><p>'+T('Openverse 10 sorguya yanıt verdi. İstek sınırında duruldu. Uygun ek fotoğraf bulunamadı.','Openverse returned 10 responses before rate limiting. No eligible extra photos.')+'</p><p>'+T('Önceki 60 karede 16 saf isabeti korundu. 6 yanlış alarmın 3’ü elle kontrole ayrıldı. Bu test aynı fotoğraflarla tekrarlandı.','On the previous 60 images, 16 row hits were retained and 3 of 6 false alerts were flagged for review. These photos were reused.')+'</p></details>';
   node.querySelector('details').addEventListener('toggle',e=>{
    if(e.target.open)for(const img of node.querySelectorAll('img[data-src]')){img.src=img.dataset.src;img.removeAttribute('data-src')}
   })
  }catch{node.textContent=T('Pilot raporu yüklenemedi.','Pilot report unavailable.')}
 }
 function quality39(){
  return '<details class="quality38"><summary>'+T('V39 · Mihrap ve saf testi','V39 · Mihrab and row test')+'</summary>'+
   '<p>'+T('60 ayrı fotoğrafta 17 görünür mihrap vardı. İsabet 14’ten 16’ya çıktı. 38 negatif karede yanlış alarm oluşmadı. 5 belirsiz kare ölçüm dışında kaldı.','On 60 separate images, hits increased from 14 to 16 of 17 visible mihrabs. No false positives on 38 negatives. Five unclear cases were excluded.')+'</p>'+
   '<p>'+T('Saf tespitinde V38 kullanılıyor. Yeni filtre 19 örnekte 16 yerine 14 isabet sağladı ve yanlış alarm 6’dan 7’ye çıktı.','Rows use V38. The experimental filter found 14 of 19 instead of 16, with 7 false alerts instead of 6.')+'</p>'+
   '<p>'+T('11 camiden alınan küçük bir örneklem. Test, işaretin fotoğrafta bulunmasını ölçer. Kıble açısı için ek referans gerekir.','Small sample from 11 sites. Only presence in the photo was tested. Bearings need separate references.')+'</p></details>'
 }
 async function pilot39(host){
  const node=host.querySelector('[data-pilot39]');
  if(!node)return;
  try{
   const r=await fetch('pilot39.json',{signal:AbortSignal.timeout(5500),cache:'no-cache'});
   if(!r.ok)throw Error();
   const d=await r.json();
   if(d.locations!==1000||!['countries','withID','geo','failed','photos','sites','detailsFailed','capped'].every(k=>Number.isInteger(d[k])&&d[k]>=0))throw Error();
   node.innerHTML='<summary>'+T('V39 · 1.000 konumluk pilot','V39 · 1,000-site pilot')+'</summary><p>'+
    d.countries+T(' ülkede 1.000 konum sorgulandı. Wikidata kimliği bulunan kayıt sayısı ',' countries, 1,000 sites queried. Sites with Wikidata IDs ')+d.withID+'. '+T('Bu pilot ana toplamın dışında tutuldu.','This pilot is separate from the totals.')+'</p><p>'+
    T('Ek koordinat taramasına giren konum ','Sites in the additional coordinate search ')+d.geo+' / 1.000 · '+T('Eşleşen konum ','Sites matched ')+d.sites+' · '+T('Fotoğraf adayı ','Photo candidates ')+d.photos+'</p><p>'+
    T('Ek taramada eksik bölge yanıtı ','Missing area responses ')+d.failed+' · '+T('Eksik dosya grubu ','Missing file batches ')+d.detailsFailed+' · '+T('Sonuç sınırına ulaşan bölge ','Capped areas ')+d.capped+'</p><p>'+
    T('Eşleşme bulunamaması, o caminin fotoğrafı olmadığı anlamına gelmez.','An unmatched site may still have photos.')+'</p>'
  }catch{node.remove()}
 }
 function quality38(){
  return '<details class="quality38"><summary>'+T('V38 · Görüntü testi','V38 · Image test')+'</summary><p>'+
   T('377 fotoğraf işlendi. 26 konumdan 63 kare eklendi.','377 photos processed. 63 photos added across 26 sites.')+'</p><p>'+
   T('72 ayrı karede saf çizgisi görülen 18 fotoğrafın 10’u, mihrap görülen 17 fotoğrafın 9’u bulundu. Saf için 3, mihrap için 1 yanlış alarm oluştu. Belirsiz kareler ilgili ölçüme katılmadı.','On 72 separate photos, 10 of 18 positive row cases and 9 of 17 mihrabs were found. There were 3 false row alerts and 1 false mihrab alert. Ambiguous cases were excluded per cue.')+'</p><p>'+
   T('Test, fotoğraftaki izin varlığını ölçer. Yön tayini için saha referansı gerekir.','This checks the presence of cues. Bearings require a field reference.')+'</p></details>'
 }
 function open36(){
  const sources=[
   ['22539273@N00/9164938983','Tokyo Camii','*_*',T('Saf ve mihrap izi','Row and mihrab cues')],
   ['30557460@N05/54029618803','Inside the new Taksim Mosque','scotted400',T('Saf izi','Row cue')],
   ['22539273@N00/9164941159','Tokyo Camii','*_*',T('Kubbe · yön izi yok','Dome · no cue')]
  ];
  return '<details><summary>Openverse · Flickr (3)</summary><small>'+T('Ayrı inceleme listesi. Yön ve konum teyit bekliyor.','Separate review list. Location and orientation pending.')+'</small>'+
    sources.map(([ref,name,by,cue])=>'<p>'+link('https://www.flickr.com/photos/'+ref,esc(name))+' · '+cue+'<br><small>'+esc(by)+' · '+link('https://creativecommons.org/licenses/by/2.0/','CC BY 2.0')+'</small></p>').join('')+'</details>'
 }
 async function scans(){
  const host=panel(T('Tarama merkezi','Scan center'),`<p>${T('İç mekan ve dış cephe taramalarının son kayıtları','Latest interior and exterior scan records')}</p><section aria-live="polite">${T('Raporlar yükleniyor…','Loading reports…')}</section>
  ${typeof Auto56==='undefined'||typeof Refine64==='undefined'?'':button('pilot64',Auto56.pilotTitle(64),'scan',true)}
  ${typeof Auto56==='undefined'||typeof Refine63==='undefined'?'':button('pilot63',Auto56.pilotTitle(),'scan',true)}
  ${typeof Auto56==='undefined'?'':button('auto56',Auto56.title(),'scan',true)}
  ${typeof Photos54==='undefined'?'':button('photos54',Photos54.title(),'gallery')}
  ${typeof West54==='undefined'?'':button('west54',West54.title(),'world')}
  ${button('names50',T('Cami adları','Mosque names'),'search',true)}
  ${button('survey50',T('10.000 konumluk tarama','10,000-site scan'),'gallery')}
  ${button('survey49',T('5.000 konumluk tarama','5,000-site scan'),'gallery',true)}
  ${button('batch48',T('Önceki tarama · 1.000 konum','Previous scan · 1,000 sites'),'gallery')}
  ${button('media',T('İç mekan adaylarını incele','Review interior candidates'),'gallery')}
  ${button('pairs',T('Konum çiftlerini karşılaştır','Compare location pairs'),'compare')}
  <a class="bench39" href="./?mobil=64">${T('Dünya haritası hız testi','World map speed test')}</a>
  <a class="bench39" href="./?mobil=42">${T('Harita hız testi','Map speed test')}</a>
  <div class="duo33">${button('scans',T('Yenile','Refresh'),'sync9')}</div>`);
  const read=async(n,file)=>{
   const r=await fetch(file,{cache:'no-store',signal:AbortSignal.timeout(7000)});
   if(!r.ok)throw Error('read');
   const doc=await r.json();
   if(n===29&&typeof Photos54!=='undefined')try{
    doc.data=Photos54.combine(doc,await Photos54.snapshot());Photos54.remember(doc.data)
   }catch{}
   return summary(n,doc)
  };
  const defs=[[29,T('İç ve dış görseller','Interior & exterior'),'gallery'],[12,T('Küresel saf taraması','Global row scan'),'radar'],[9,T('İstanbul iç mekanları','Istanbul interiors'),'istanbul']];
  const results=await Promise.allSettled(defs.map(async([n])=>{
   if(n===29)return read(n,'photos29.json')
   return read(n,'evidence'+n+'.json')
  }));
  if(!host.isConnected||!dlg.open)return;
  const keys=new Set(),hashes=new Set();
  const body=defs.map(([n,title,k],i)=>{
   const o=results[i].value;
   if(!o)return `<section class="scan33"><b>${title}</b><p>${T('Rapora erişilemedi','Report unavailable')}</p></section>`;
   o.keys.forEach(x=>keys.add(x));o.hashes.forEach(x=>hashes.add(x));
   const when=new Date(o.date).toLocaleDateString(english?'en-GB':'tr-TR',{timeZone:'Europe/Istanbul',day:'numeric',month:'short',year:'numeric'});
   return `<section class="scan33"><div class="row"><b>${title}</b><small>${when}</small></div>
    <div class="track33"><i style="width:${100*o.withImages/(o.keys.size||1)}%"></i></div>
    <p>${o.withImages}/${o.keys.size} ${T('yerde görsel','sites with images')} · ${o.hashes.size} ${T('aday','candidates')}</p>
    ${n===12?`<p>${o.screened} ${T('görsel incelendi','images screened')} · ${o.rows} ${T('saf izi','row cues')} · ${o.niches} ${T('mihrap izi','mihrab cues')}</p><details class="quality38" data-pilot39><summary>${T('Pilot yükleniyor…','Loading pilot…')}</summary></details><details><summary>${T("Önceki testler ve kaynaklar","Previous tests and sources")}</summary>${quality39()}${quality38()}${open36()}</details>`:n===29?`<p>${o.interiors} ${T('iç mekan','interior')} · ${o.hashes.size-o.interiors} ${T('dış cephe','exterior')}</p>`:''}
    <small>${o.live?T('Özel günlük','Private log'):T('Kayıtlı kopya','Snapshot')} · ${o.partial} ${T('eksik tarama','partial scans')}</small>
    ${button(k,[T('Galeriyi aç','Open gallery'),T('Taramayı incele','Review scan'),T('8 camiyi incele','Review 8 sites')][i],['photo','scan','map'][i])}</section>`
  }).join('');
  host.querySelector('section').innerHTML=(results.some(o=>o.value)?`<div class="level33"><div><strong>${keys.size}</strong><small>${T('Farklı konum','Distinct sites')}</small></div><div><strong>${hashes.size}</strong><small>${T('Farklı görsel','Distinct images')}</small></div></div>`:'')+'<section class="pilot40 pilot41" data-pilot41></section><details><summary>'+T('V40 · Önceki pilot','V40 · Previous pilot')+'</summary><section class="pilot40" data-pilot40></section></details>'+body+
   `<p>${T('Görüntü izleri doğrulama bekliyor. Toplamlar erişilebilen raporlarda konum kimliği ve dosya özetiyle tekilleştirildi. Tarihler veri güncellemesini gösterir. Yenile, kayıtlı raporları tekrar okur.','Image cues await review. Totals deduplicate available records by site ID and file hash. Dates show data updates. Refresh rereads the reports.')}</p>`
  pilot41(host);pilot40(host);pilot39(host)
 }
 function istanbul(){
  const host=panel(T('İstanbul iç mekanları','Istanbul interiors'),`<p>${T('Saf analizini açmak için bir cami seç.','Choose a mosque to open row analysis.')}</p>${Evidence9.sites.map(([i,,tr,en])=>button('site:'+i,T(esc(tr),esc(en)),'mosque')).join('')}${button('scans',T('Tarama merkezi','Scan center'),'back')}`);
  return host
 }
 document.addEventListener('click',e=>{
  const [a,k,id]=e.target.closest('button[data-a]')?.dataset.a.split(':')||[];
  if(a==='name50')return Names50.focus(k);
  if(a!=='v33')return;
  if(k==='asia53')return Asia53.show(panel,id,$('#query').value);
  if(k==='guide')return guide();
  if(k==='about52')return openModal('about');
  if(k==='find52'){dlg.close();$('#query').focus();return}
  if(k==='live52')return compass7(true);
  if(k==='name52')return form('name');
  if(k==='names50')return Names50.show(panel,id);
  if(k==='survey50')return Survey49.show(panel,50);
  if(k==='survey49')return Survey49.show(panel);
  if(k==='batch48')return Batch48.show(panel,id);
  if(k==='pairs')return Pairs46.show(panel);
  if(k==='media')return Review46.show(panel,id);
  if(k==='scans')return scans();
  if(k==='trust')return trust();
  if(k==='new'||k==='edit')return form(k);
  if(k==='locate')return locate();
  if(k==='reports')return reports();
  if(k==='istanbul')return istanbul();
  if(k==='pilot64'&&typeof Auto56!=='undefined'&&typeof Refine64!=='undefined')return Auto56.show(panel,id,64);
  if(k==='pilot63'&&typeof Auto56!=='undefined'&&typeof Refine63!=='undefined')return Auto56.show(panel,id,true);
  if(k==='auto56'&&typeof Auto56!=='undefined')return Auto56.show(panel,id);
  if(k==='photos54')return Photos54.show(panel,id);
  if(k==='west54')return West54.show(panel);
  if(k==='gallery')return gallery28();
  if(k==='radar')return radar12.show();
  if(k==='lab'){dlg.close();startLab(selectedPlace())}
  if(k==='site'&&Evidence9.sites.some(([i])=>i===+id)){const key=Evidence9.sites.find(([i])=>i===+id)[1],index=places.findIndex(p=>dbKey(p)===key);if(index>=0){moveTo(index);startLab(selectedPlace())}}
 });
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?asya=53'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Asia53.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?rehber=52','?kible=52'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)(location.search==='?rehber=52'?guide():compass7())},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?inceleme=50','?adlar=50','?adlar=51','?adlar=52'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)(location.search.startsWith('?adlar=')?Names50.show(panel,location.search==='?adlar=52'?'local':location.search==='?adlar=51'?'cross':''):Survey49.show(panel,50))},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?inceleme=49'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Survey49.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?inceleme=48'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Batch48.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?inceleme=46','?inceleme=47'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Review46.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search==='?konum=46'&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)Pairs46.show(panel)},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?saf=56','?saf=57','?saf=58','?saf=59','?saf=60','?saf=61','?saf=62','?saf=63','?saf=64'].includes(location.search)&&!location.hash&&typeof Auto56!=='undefined')window.addEventListener('load',()=>{if(!dlg.open)Auto56.show(panel,'',location.search==='?saf=64'?64:location.search==='?saf=63')},{once:true});
 if(typeof window!=='undefined'&&typeof location!=='undefined'&&['?istanbul=54','?istanbul=55','?kapsam=54'].includes(location.search)&&!location.hash)window.addEventListener('load',()=>{if(!dlg.open)(location.search.startsWith('?istanbul=')?Photos54:West54).show(panel)},{once:true});
 return {panel,scans,trust,form,reports,summary}
})();

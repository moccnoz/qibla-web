// Discovery only. Never bind a Wikidata result to an OSM object by proximity.
const Survey49=(()=>{
 const caches=new Map();
 const num=n=>n.toLocaleString(english?'en-US':'tr-TR');
 const country=cc=>(english?en5:tr5).of(cc);
 const page=id=>'https://commons.wikimedia.org/wiki/Special:Redirect/page/'+id;
 const fmt=bits=>[T('Belirgin iz yok','No clear cue'),T('Olası saf','Possible prayer rows'),T('Olası mihrap','Possible mihrab'),T('Olası saf ve mihrap','Possible rows and mihrab')][bits];
 function match([q,cc,name,y,x,geo,media,reason,photo],mode){
  switch(mode){
   case 'photos':return !!photo;
   case 'both':return photo?.[1]===3;
   case 'row':return !!(photo?.[1]&1);
   case 'niche':return !!(photo?.[1]&2);
   case 'local':return !!photo?.[5];
   case 'held':return !photo&&reason!=='noInterior';
   case 'related':return !!media&&!photo;
   case 'empty':return !media&&reason==='noInterior';
   case 'geo':return !geo;
   default:return true
  }
 }
 function image49([pid,bits,spot,preview,gps,added],version){
  let html='<div class="cue46">'+fmt(bits)+'</div>';
  if(added)html+='<div class="diff47">'+T('Yeni modelin ek adayı','Additional model suggestion')+'</div>';
  if(preview){
   const [title,by,lic,url,hash]=preview;
   if(Number.isSafeInteger(pid)&&/^[a-f0-9]{12}$/.test(hash)&&url.startsWith('https://creativecommons.org/')){
    html+='<figure>'+link(page(pid),T('Commons kaynağını aç ↗','View on Commons ↗'))+
     '<figcaption>'+esc(by)+' · '+link(url,esc(lic))+' · '+T('Kaynak','Source')+'<br>'+esc(title)+'</figcaption></figure>'
   }
  }
  return html+'<small>'+(gps==null?T('Fotoğraf GPS bilgisi yok','No photo GPS'):T('GPS uzaklığı ','GPS distance ')+num(gps)+' m')+'</small>'
 }
 function card([q,cc,name,y,x,geo,media,reason,photo],version){
  const msg={noInterior:media?T('İlgili medya var. İç mekan etiketi yok.','Related media without an interior label.'):T('Medya bağlantısı bulunamadı','No media link found'),
   geo:T('Konum teyidi bekliyor','Location check pending'),gps:T('GPS uzaklığı 350 metreyi aşıyor','Photo GPS beyond 350 m'),content:T('İçerik incelemesinde ayrıldı','Held after visual screening'),prior:T('Önceki veya ortak dosya','Prior or shared file'),repeat:T('Tekrarlanan dosya','Repeated file'),shared:T('Birden fazla konuma bağlı','Shared between locations')};
  return '<article><small>'+esc(country(cc))+' · '+q+'</small><h3 dir="auto">'+esc(name)+'</h3>'+
   (photo?image49(photo,version):'<p class="note46">'+(msg[reason]||T('Yanıt bekleniyor','Pending'))+'</p>')+
   '<div class="actions46">'+(photo?link(page(photo[0]),T('Asıl fotoğraf ↗','Original ↗')):media?link(page(media),'Commons'):'')+
   link('https://www.wikidata.org/wiki/'+q,'Wikidata')+
   (geo?link('https://www.openstreetmap.org/?mlat='+y+'&mlon='+x+'#map=18/'+y+'/'+x,T('Konum ↗','Location ↗')):'')+'</div></article>'
 }
 async function show(panel,version=49){
  const size=version===50?10000:5000;let cache=caches.get(version);
  const host=panel(T('İç mekan taraması','Interior survey'),'<p role="status">'+T('Sonuçlar yükleniyor…','Loading results…')+'</p>');
  try{
   if(!cache){
    const res=await fetch('scan'+version+'.json',{signal:AbortSignal.timeout(15000)});
    if(!res.ok)throw Error();
    const data=await res.json();
    if(data?.items?.length!==size||data.stats?.size!==size)throw Error();
    cache=data;caches.set(version,data)
   }
   if(!host.isConnected)return;
   const {stats:s,items}=cache,box=document.createElement('div');
   box.className='review46 survey49';
   const codes=[...new Set(items.map(r=>r[1]))].sort((a,b)=>country(a).localeCompare(country(b),english?'en':'tr'));
   const labels={photos:T('Görsel adayları','Photo candidates'),all:T('Tüm kayıtlar','All records'),both:T('Saf ve mihrap','Rows and mihrab'),row:T('Saf izi','Row cue'),niche:T('Mihrap izi','Mihrab cue'),local:T('Yeni modelin ek adayları','Additional suggestions'),held:T('Ayrılan görseller','Held photos'),related:T('Diğer medya','Other media'),empty:T('Medya bulunamadı','No media'),geo:T('Konum kontrolü','Location review')};
   box.innerHTML='<div class="level33">'+[[s.countries,T('Ülke / bölge','Regions')],[s.size,T('Konum','Locations')],[s.accepted,T('Görsel adayı','Candidates')]].map(([n,t])=>'<div><strong>'+num(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<p>'+T('Fotoğraftaki halka olası mihrap bölgesini gösterir. İzler kıble hesabına katılmaz.','The ring marks a possible mihrab. Cues never affect bearings.')+'</p>'+
    '<details><summary>'+T('Tarama kapsamı','Coverage')+' · 26.12.2026</summary><p>'+(version===50?num(s.direct)+T(' iç mekan etiketli ve ',' interior and ')+num(s.general)+T(' genel fotoğraf tarandı. ',' general photos checked. '):num(s.processed)+T(' görsel incelendi. ',' photos analyzed. '))+num(s.held)+T(' kayıtta aday ayrıldı. ',' records held. ')+num(s.row)+T(' olası saf, ',' row cues, ')+num(s.niche)+T(' olası mihrap. Konum ve aktiflik teyit bekliyor.',' mihrab cues. Location and activity need confirmation.')+'</p></details>'+
    '<div class="set47 controls49"><select aria-label="'+T('Görsel türü','Photo filter')+'">'+Object.entries(labels).map(([k,t])=>'<option value="'+k+'">'+t+'</option>').join('')+'</select>'+
    '<select aria-label="'+T('Ülke seç','Country')+'"><option value="">'+T('Tüm ülkeler','All regions')+'</option>'+codes.map(c=>'<option value="'+c+'">'+esc(country(c))+'</option>').join('')+'</select></div>'+
    '<input type="search" aria-label="'+T('Kayıt ara','Search records')+'" placeholder="'+T('Cami adı veya Wikidata kodu','Name or Wikidata ID')+'">'+
    '<small role="status"></small><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(box);
   const [mode,place]=box.querySelectorAll('select'),input=box.querySelector('input'),list=box.querySelector('section'),more=box.querySelector('.more46'),status=box.querySelector('[role=status]');
   let rows=[],limit=0;
   const words=items.map(([q,cc,n])=>Places18.fold(n+' '+q));
   function next(){
    list.insertAdjacentHTML('beforeend',rows.slice(limit,limit+12).map(r=>card(r,version)).join(''));
    limit+=12;more.hidden=limit>=rows.length
   }
   function filter(){
    const terms=Places18.fold(input.value).split(' ').filter(Boolean);
    rows=items.filter((r,i)=>(!place.value||r[1]===place.value)&&match(r,mode.value)&&terms.every(t=>words[i].includes(t)));
    status.textContent=num(rows.length)+T(' sonuç',' results');
    list.textContent=rows.length?'':T('Eşleşme yok. Tüm kayıtları deneyin.','No matches. Try all records.');
    limit=0;next()
   }
   list.onclick=e=>{
    const b=e.target.closest('.spot49');if(!b)return;
    const hide=b.getAttribute('aria-pressed')==='true';
    b.setAttribute('aria-pressed',String(!hide));b.previousElementSibling.classList.toggle('hidden49',hide)
   };
   list.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.closest('figure').hidden=true},true);
   mode.onchange=place.onchange=input.oninput=filter;more.onclick=next;filter()
  }catch{
   if(!host.isConnected)return;
   const b=document.createElement('button');b.className='act33';b.textContent=T('Yüklenemedi · Tekrar dene','Load failed · Retry');
   b.onclick=()=>{caches.delete(version);show(panel,version)};host.querySelector('.survey49,p')?.replaceWith(b)
  }
 }
 return {match,show}
})();

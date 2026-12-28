// A separate review surface. No predictions are written to the map.
const Batch48=(()=>{
 let cache;
 const fmt=n=>n.toLocaleString(english?'en-US':'tr-TR');
 const country=cc=>(english?en5:tr5).of(cc);
 const fold=s=>Places18.fold(s);
 function select(items,mode,query){
  const terms=fold(query).split(' ').filter(Boolean);
  const exact=/^[nwr][1-9]\d+$/.test(query);
  return items.filter(([k,cc,city,name,q,y,x,linked,held,photos])=>{
   if(![true,photos.length,cc==='TR',photos.some(p=>p[2]&1),photos.some(p=>p[2]&2),photos.some(p=>p[3]),held,!linked,linked&&!photos.length&&!held][mode])return false;
   if(exact)return k===query;
   const text=fold([name,city,country(cc),cc,k,q].join(' '));
   return terms.every(word=>text.includes(word))
  })
 }
 function photo([pid,via,bit,zoom,preview,gps]){
  const src='https://commons.wikimedia.org/wiki/Special:Redirect/page/'+pid;
  let media='';
  if(preview){
   const [title,author,lic,url,h]=preview;
   if(Number.isSafeInteger(pid)&&/^[a-f0-9]{12}$/.test(h)&&url.startsWith('https://creativecommons.org/')){
    media='<figure>'+link(src,esc(title)) +
    '<figcaption>'+esc(author)+' · '+link(url,esc(lic))+' · '+T('Kaynak','Source')+'<br>'+esc(title)+'</figcaption></figure>'
   }
  }
  return '<div class="cue46">'+[T('Belirgin iz yok','No clear cue'),T('Olası saf','Possible rows'),T('Olası mihrap','Possible mihrab'),T('Olası saf ve mihrap','Possible rows and mihrab')][bit]+'</div>'+
   (zoom?'<div class="diff47">'+T('Mihrap izi yakınlaştırmada bulundu','Mihrab cue from zoom only')+'</div>':'')+
   '<small>'+(via==='wd'?T('Wikidata iç mekan etiketi','Wikidata interior tag'):T('Commons kategorisi','Commons category'))+' · '+
   (gps==null?T('Fotoğraf GPS verisi yok','No photo GPS'):T('GPS uzaklığı ','GPS distance ')+fmt(gps)+' m')+'</small>'+media+
   '<div class="actions46">'+link(src,T('Asıl görsel ↗','Original ↗'))+'</div>'
 }
 async function show(panel,key){
  const host=panel(T('Küresel tarama','Global scan'),'<p role="status">'+T('Konumlar yükleniyor…','Loading sites…')+'</p>');
  try{
   if(!cache){
    const res=await fetch('scan48.json',{signal:AbortSignal.timeout(12000)});
    if(!res.ok)throw Error();
    const data=await res.json();
    if(data?.items?.length!==1000||data.stats?.size!==1000)throw Error();
    cache=data
   }
   if(!host.isConnected)return;
   const {items,stats:s}=cache,box=document.createElement('div');
   box.className='review46 batch48';
   const labels=[T('Tüm konumlar','All sites'),T('Görsel adayları','Photo candidates'),T('Türkiye','Türkiye'),T('Saf izi','Row cue'),T('Mihrap izi','Mihrab cue'),T('Yakınlaştırmada bulunanlar','Zoom-only cues'),T('Görseli bekletilenler','With held images'),T('Medya bulunamadı','No media found'),T('İç mekan adayı seçilemedi','Media without interior selection')];
   box.innerHTML='<div class="level33">'+[[s.countries,T('Ülke','Countries')],[s.size,T('Konum','Sites')],[s.accepted,T('Görsel','Photos')]].map(([n,t])=>'<div><strong>'+fmt(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<p>'+T(s.sites+' konumda '+s.accepted+' görsel adayı. Saf ve mihrap izleri inceleme içindir. Yön hesabını etkilemez.',s.accepted+' photo candidates across '+s.sites+' sites. Row and mihrab cues are for review only and never affect bearings.')+'</p>'+
    '<details><summary>'+T('Tarama kapsamı','Scan coverage')+' · 26.12.2026</summary><p>'+T('Wikidata ve '+s.categories+' Commons kategorisinde '+s.linked+' konumla bağlantılı medya bulundu. '+s.analyzed+' görsel incelendi. İçerik, konum veya tekrar nedeniyle '+(s.analyzed-s.accepted)+' görsel ayrıldı. Görseli bulunamayan konumlar sonraki taramaya açık.','Wikidata and '+s.categories+' Commons categories yielded media links for '+s.linked+' sites. '+s.analyzed+' photos analyzed, '+(s.analyzed-s.accepted)+' held for content, location or duplication. Sites without media remain open for future scans.')+'</p></details>'+
    '<div class="set47"><select aria-label="'+T('Tarama filtresi','Scan filter')+'">'+labels.map((s,i)=>'<option value="'+i+'">'+s+'</option>').join('')+'</select></div>'+
    '<input type="search" placeholder="'+T('Cami, şehir veya ülke ara','Search mosque, city or country')+'" aria-label="'+T('Konumlarda ara','Search sites')+'">'+
    '<small role="status"></small><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(box);
   const [group,input,status,list,more]=['select','input','[role=status]','section','button'].map(s=>box.querySelector(s));
   if(key)input.value=key;
   let limit=12,rows;
   function draw(){
    rows=select(items,+group.value,input.value);
    status.textContent=fmt(rows.length)+T(' konum',' sites');
    list.innerHTML=rows.slice(0,limit).map(([k,cc,city,name,q,y,x,linked,held,photos],j)=>
     '<article><small>'+esc([city,country(cc)].filter(Boolean).join(' · '))+'</small><h3 dir="auto">'+esc(name)+'</h3>'+
     (photos.map(photo).join('')|| (held?'':'<small>'+(linked?labels[8]:labels[7])+'</small>'))+
     (held?'<p class="note46">'+held+T(' görsel beklemede',' photo(s) held')+'</p>':'')+
     '<div class="actions46">'+link('https://www.wikidata.org/wiki/'+q,'Wikidata')+'<button data-idx48="'+j+'">'+T('Haritada gör','Show on map')+'</button></div></article>').join('');
    if(!rows.length)list.textContent=T('Eşleşen konum yok.','No matching sites.');
    more.hidden=rows.length<=limit
   }
   list.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.hidden=true},true);
   group.onchange=input.oninput=()=>{limit=12;draw()};
   more.onclick=()=>{limit+=12;draw()};
   list.onclick=e=>{
    const b=e.target.closest('[data-idx48]');if(!b)return;
    const [k,cc,d,n,q,lat,lng]=rows[+b.dataset.idx48];
    const i=add5({type:({n:'node',w:'way',r:'relation'})[k[0]],id:+k.slice(1),n,lat,lng,d,cc,tags:{name:n,amenity:'place_of_worship',religion:'muslim',wikidata:q}});
    if(i<0)return;
    dlg.close();
    if(orbitUI.active)orbitUI.flip(false);
    if(location.search==='?inceleme=48')history.replaceState({},'',location.pathname);
    moveTo(i)
   };
   draw()
  }catch{
   if(!host.isConnected)return;
   const retry=document.createElement('button');retry.className='act33';retry.textContent=T('Yüklenemedi · Tekrar dene','Load failed · Retry');
   retry.onclick=()=>{cache=null;show(panel,key)};
   host.querySelector('.batch48,p')?.replaceWith(retry)
  }
 }
 return {show,select}
})();

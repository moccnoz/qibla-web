// On demand only. These signals never enter bearing calculations or photo galleries.
const Review46=(()=>{
 let cache;
 const country=cc=>(english?en5:tr5).of(cc);
 const fmt=n=>n.toLocaleString(english?'en':'tr');
 const cue=bit=>[T('Belirgin iz yok','No clear cue'),T('Saf izi','Row cue'),T('Mihrap izi','Mihrab cue'),T('Saf ve mihrap izi','Row and mihrab cues')][bit];
 function filtered(items,term,bit,key,notes={}){
  const q=Places18.fold(term).split(' ').filter(Boolean);
  return items.filter(r=>{
   if(bit===-2&&!notes[r[6]]||key&&key!==r[0]||bit===3&&r[8]!==3||bit===0&&r[8]!==0||bit>0&&!(r[8]&bit))return false;
   if(!q.length)return true;
   const text=Places18.fold([r[2],r[3],r[4],r[5],r[7],tr5.of(r[2]),en5.of(r[2])].join(' '));
   return q.every(x=>text.includes(x))
  })
 }
 function badge(p){
  const k=p.type[0]+p.id;
  if(typeof Inside48!=='undefined'&&Inside48[k]&&['way','node','relation'].includes(p.type))return el('v33:batch48:'+Inside48[k],ic('gallery',17)+T('İç mekan adayını incele','Review interior candidate'),'act33');
  return typeof Inside47!=='undefined'&&Inside47.has(k)&&['way','node','relation'].includes(p.type)?el('v33:media:'+k,ic('gallery',17)+T('İç mekan adayını incele','Review interior candidate'),'act33'):''
 }
 function preview(pid,title,lic,author,url,digest){
  if(!digest||!Number.isSafeInteger(pid)||!/^[a-f0-9]{12}$/.test(digest)||!url.startsWith('https://creativecommons.org/'))return '<small>'+esc(title)+' · '+esc(lic)+'</small>';
  const img=T('Commons kaynağını aç ↗','View on Commons ↗');
  return '<figure>'+link('https://commons.wikimedia.org/wiki/Special:Redirect/page/'+pid,img)+'<figcaption>'+esc(author)+' · '+link(url,esc(lic))+' · '+T('Kaynak','Source')+'<br>'+esc(title)+'</figcaption></figure>'
 }
 async function show(panel,key){
  const host=panel(T('İç mekan incelemesi','Interior review'),'<p role="status">'+T('Adaylar yükleniyor…','Loading candidates…')+'</p>');
  try{
   if(!cache){
    const res=await fetch('review47.json',{signal:AbortSignal.timeout(10000)});
    if(!res.ok)throw Error();
    const data=await res.json();if(data?.items?.length!==data?.stats?.review)throw Error();
    cache=data
   }
   if(!host.isConnected)return;
   const {stats:s,pairs,items,observations,detail}=cache;
   const info=(id,b)=>{
    const [other,recent,d]=detail[id];
    const note=recent?T('Commons kategorisi','Commons category'):T('Wikidata iç mekan etiketi','Wikidata interior tag');
    return '<small>'+note+(d!=null?' · '+T('Fotoğraf konumu','Photo position')+' '+fmt(d)+' m':'')+'</small>'+
      (other!==b?'<div class="diff47">'+T('İkinci model · ','Second model · ')+cue(other)+'</div>':'')
   };
   const remark=pid=>{
    const note=observations[pid];if(!note)return '';
    const [extra,check]=note;
    return '<p class="note46">'+(extra?T('Önizlemede ek aday · ','Additional preview cue · ')+cue(extra):'')+(extra&&check?'<br>':'')+(check?T('Yeniden kontrol · ','Recheck · ')+cue(check):'')+'</p>'
   };
   const div=document.createElement('div');div.className='review46';
   const strong=pairs.reason.sameEntity+pairs.reason.sameLabel;
   div.innerHTML='<p>'+T('İzler yön ölçümüne katılmaz. İlk modelin tüm arşivdeki bulguları','Cues do not affect orientation. First model across the full archive')+'</p>'+
    '<div class="level33">'+[[s.review,T('Görsel','Photos')],[s.row,T('Saf izi','Row cues')],[s.niche,T('Mihrap izi','Mihrab cues')]].map(([n,t])=>'<div><strong>'+fmt(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<details><summary>'+fmt(s.countries)+T(' ülke ve bölge · Tarama kapsamı',' countries and regions · Coverage')+'</summary>'+
    '<p>'+T('26 Aralık 2026 · Wikidata ve Wikimedia Commons','26 Dec 2026 · Wikidata and Wikimedia Commons')+'</p>'+
    '<p>'+fmt(s.sites)+T(' konum incelendi. Doğrudan dosyaya bağlanan konum ',' sites reviewed. Sites with a direct file ')+fmt(s.directSites)+'. '+T('Kategori veya dosya bulunan konum ','Sites with media or a category containing files ')+fmt(s.linkedSites)+'.</p>'+
    '<p>'+T('İlk tarama · ','Initial scan · ')+s.read+T(' kare. Yeni tarama · ',' photos. New scan · ')+s.analyzed+' / 643'+T(' kare. Yeni inceleme adayı · ',' photos. New review candidates · ')+s.fresh+'.</p>'+
    '<p>'+fmt(s.distinct)+T(' cami ve mescit. İki izin birlikte görüldüğü kare · ',' sites. Photos with both cues · ')+s.both+'. '+T('Konum kontrolüne ayrılan yeni kare · ','New location holds · ')+((s.batch.geo||0)+(s.batch.unknown||0)+(s.batch.distant||0))+'.</p>'+
    '<p>'+T('Yeni kareler kategori bağlantısından gelir. Konum mesafesi varsa fotoğrafın kayıtlı koordinatı kullanılır. İkinci model ek inceleme içindir.','New photos come from category links. Distances use embedded coordinates when available. The second model only assists review.')+'</p>'+
    '<p>'+T('Aynı dosya bir kez gösterilir. Çelişkili konumlar ve 350 metreden uzak eşleşmeler bekletilir.','Each file appears once. Ambiguous locations and matches beyond 350 m are held.')+'</p>'+
    '<p>'+T('Ayrı konum denetimi · 7.731 çiftte güçlü tekrar adayı ','Separate location audit · Strong duplicate candidates among 7,731 pairs ')+fmt(strong)+'. '+T('Otomatik birleştirme yapılmadı.','No automatic merges.')+'</p></details>'+
    '<div class="set47"><select aria-label="'+T('İnceleme grubu','Review group')+'">'+
    [[0,T('Tüm görseller','All photos'),s.review],[1,T('Yeni görseller','New photos'),s.fresh],[2,T('Model farkları','Model differences'),s.disputed],[3,T('İlk incelemedeki farklar','Previous differences'),s.differences]].map(([i,t,n])=>'<option value="'+i+'">'+t+' · '+fmt(n)+'</option>').join('')+'</select></div>'+
    '<p class="help46" hidden>'+T('Önizleme ile modelin farklı sonuç verdiği kareler. Üstteki sayılar modelin ilk taramasına aittir.','Cases where a thumbnail review and the model differ. The figures above reflect the original model pass.')+'</p>'+
    '<input type="search" placeholder="'+T('Cami, şehir veya ülke ara','Search mosque, city or country')+'" aria-label="'+T('İç mekanlarda ara','Search interiors')+'">'+
    '<div class="metric19"></div><div role="status"></div><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(div);
   const input=div.querySelector('input'),list=div.querySelector('section'),bar=div.querySelector('.metric19'),more=div.querySelector('.more46'),status=div.querySelector('[role=status]');
   let limit=12,bit=-1,rows=[];
   const group=div.querySelector('.set47 select');
   if(!key&&location.search==='?inceleme=47')group.value='1';
   group.onchange=()=>{limit=12;draw()};
   function draw(){
    const g=Number(group.value);
    rows=filtered(items,input.value,bit,key,observations).filter(r=>g===0||g===1&&detail[r[6]][1]||g===2&&detail[r[6]][0]!==r[8]||g===3&&observations[r[6]]);
    const help=div.querySelector('.help46');
    help.hidden=g<2;help.textContent=g===3?T('İlk model ile önizleme incelemesinin ayrıştığı kareler.','First model versus thumbnail review.'):T('Modeller farklı izler buldu. Saf ve mihrap filtreleri ilk modeli esas alır.','Models disagree. Cue filters use the first model.');
    status.textContent=fmt(rows.length)+T(' görsel',' photos');
    bar.innerHTML=[[-1,T('Tümü','All')],[1,T('Saf','Rows')],[2,T('Mihrap','Mihrab')],[3,T('İkisi','Both')],[0,T('İz yok','No cue')]].map(([n,t])=>'<button aria-pressed="'+(n===bit)+'" data-bit="'+n+'">'+t+'</button>').join('');
    list.innerHTML=rows.slice(0,limit).map(([k,cell,cc,name,city,q,pid,title,b,lic,meters,author,url,digest],j)=>
     '<article><small>'+esc([city,country(cc)].filter(Boolean).join(' · '))+'</small><h3 dir="auto">'+esc(name)+'</h3>'+
     '<div class="cue46">'+T('Model · ','Model · ')+cue(b)+'</div>'+info(pid,b)+remark(pid)+preview(pid,title,lic,author,url,digest)+
     '<div class="actions46">'+link('https://commons.wikimedia.org/wiki/Special:Redirect/page/'+pid,T('Fotoğraf','Photo'))+link('https://www.wikidata.org/wiki/'+q,'Wikidata')+'<button data-locate="'+j+'">'+T('Haritada gör','Show on map')+'</button></div></article>').join('');
    if(!rows.length)list.textContent=T('Bu filtreyle eşleşen görsel yok.','No matching photos.');
    more.hidden=rows.length<=limit
   }
   list.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.hidden=true},true);
   if(key){
    const all=document.createElement('button');all.className='act33';all.textContent=T('Tüm konumları göster','Show all sites');all.onclick=()=>{key=null;all.remove();input.value='';draw()};input.before(all)
   }
   bar.onclick=e=>{if(e.target.dataset.bit==null)return;bit=+e.target.dataset.bit;limit=12;draw();bar.querySelector('[aria-pressed=true]').focus({preventScroll:true})};

   more.onclick=()=>{limit+=12;draw()};
   input.oninput=()=>{limit=12;draw()};
   list.onclick=async e=>{
    const b=e.target.closest('[data-locate]');if(!b)return;
    const [k,cell]=rows[+b.dataset.locate];b.disabled=true;
    try{
     const part=await Atlas45.load(cell);
     if(!b.isConnected||!dlg.open)return;
     const rec=part.records.find(([o])=>dbKey(o)===Globe45.key(k));
     if(!rec)throw Error();
     const i=Geo30.add45(rec);if(i<0)throw Error();
     if(orbitUI.active)orbitUI.flip(false);
     if(location.search==='?inceleme=46')history.replaceState({},'',location.pathname);
     moveTo(i)
    }catch{status.textContent=T('Harita yüklenemedi. Tekrar deneyin.','Map unavailable. Please retry.')}finally{b.disabled=false}
   };
   draw()
  }catch{
   const p=host.querySelector('[role=status]');if(p)p.innerHTML=el('v33:media',T('Adayları yeniden yükle','Reload candidates'),'act33')
  }
 }
 return {show,filtered,badge}
})();

const Pairs46=(()=>{
 const group=why=>['sameLabel','sameEntity'].includes(why)?1:['nameConflict','idConflict'].includes(why)?2:why==='separateGeometry'?3:4;
 let records;
 async function show(panel){
  const host=panel(T('Konum denetimi','Location audit'),'<p role="status">'+T('Çiftler yükleniyor…','Loading pairs…')+'</p>');
  try{
   if(!records){
    const r=await fetch('pairs46.json',{signal:AbortSignal.timeout(15000)});
    if(!r.ok)throw Error();
    const data=await r.json();
    if(data.length!==7731||data.some(([a,b])=>![a,b].every(x=>/^[nwr][0-9]+$/.test(x))))throw Error();
    records=data
   }
   if(!host.isConnected)return;
   const lang=english?'en':'tr',format=n=>n.toLocaleString(lang),name=cc=>cc?(english?en5:tr5).of(cc):'';
   const words=[T('Tümü','All'),T('Güçlü aday','Strong match'),T('Çelişki','Conflict'),T('Ayrı geometri','Separate geometry'),T('Belirsiz','Unresolved')];
   const geometry={inside:T('Nokta sınır içinde','Point inside'),outside:T('Nokta dışarıda','Point outside'),edge:T('Sınırda','On boundary'),points:T('Nokta karşılaştırması','Point comparison'),apart:T('Ayrık alanlar','Disjoint areas'),identical:T('Aynı geometri','Identical geometry'),overlap:T('Yüksek örtüşme','High overlap'),partial:T('Kısmi örtüşme','Partial overlap'),missing:T('Geometri eksik','Missing geometry')};
   const describe={sameLabel:T('Ortak ad','Matching name'),sameEntity:T('Ortak Wikidata kimliği','Matching Wikidata ID'),nameConflict:T('Farklı adlar','Names differ'),idConflict:T('Farklı kimlikler','Different IDs')};
   const keys=records.map(r=>Places18.fold([r[0],r[1],r[5],name(r[5]),r[6],r[7]].join(' ')));
   const one=(id,title)=>link('https://www.openstreetmap.org/'+({n:'node',w:'way',r:'relation'})[id[0]]+'/'+id.slice(1),esc(title||T('İsimsiz','Unnamed'))+' · '+id);
   const box=document.createElement('div');box.className='review46';
   box.innerHTML='<p>'+T('İki konumun kaynağını açıp karşılaştırabilirsin. Adaylar otomatik birleştirilmedi.','Compare both sources. No automatic merges were made.')+'</p>'+
    '<div class="metric19"></div><input type="search" aria-label="'+T('Konum çiftlerinde ara','Search pairs')+'" placeholder="'+T('Ülke, ad veya OSM kimliği','Country, name or OSM ID')+'"><div role="status"></div><section></section><button class="act33 more46">'+T('Daha fazla göster','Show more')+'</button><p>'+link('https://www.openstreetmap.org/copyright','© OpenStreetMap contributors · ODbL')+'</p>';
   host.querySelector('p').replaceWith(box);
   const input=box.querySelector('input'),bar=box.querySelector('.metric19'),more=box.querySelector('.more46');
   let mode=1,limit=15;
   const counts=words.map((w,n)=>n?records.filter(r=>group(r[3])===n).length:records.length);
   function draw(){
    const q=Places18.fold(input.value);
    const list=records.filter((r,i)=>(!mode||mode===group(r[3]))&&keys[i].includes(q));
    bar.innerHTML=words.map((w,n)=>'<button aria-pressed="'+(mode===n)+'" data-mode="'+n+'">'+w+' · '+format(counts[n])+'</button>').join('');
    box.querySelector('[role=status]').textContent=format(list.length)+T(' çift',' pairs');
    box.querySelector('section').innerHTML=list.slice(0,limit).map(([a,b,d,why,g,cc,n1,n2])=>
     '<article><small>'+esc(name(cc))+' · '+format(d)+' m</small><div class="cue46">'+(describe[why]||words[group(why)])+' · '+geometry[g]+'</div><div class="source46">'+one(a,n1)+one(b,n2)+'</div></article>').join('');
    more.hidden=list.length<=limit
   }
   bar.onclick=e=>{if(e.target.dataset.mode==null)return;mode=+e.target.dataset.mode;limit=15;draw();bar.querySelector('[aria-pressed=true]').focus({preventScroll:true})};
   more.onclick=()=>{limit+=15;draw()};input.oninput=()=>{limit=15;draw()};draw()
  }catch{const p=host.querySelector('[role=status]');if(p)p.innerHTML=el('v33:pairs',T('Yeniden dene','Retry'),'act33')}
 }
 return {show,group}
})();

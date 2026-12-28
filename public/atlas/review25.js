const Review25=(()=>{
  let pending,pairs=[];
  const load=()=>pending??=fetch('results25.json').then(r=>{if(!r.ok)throw Error('V25');return r.json()}).then(async data=>{
   try{pairs=await fetch('pairs25.json').then(r=>r.json())}catch{}
   return data
  }).catch(e=>{pending=null;throw e});
  let fresh;
  const load26=()=>fresh??=Promise.all([fetch('results26.json').then(r=>r.json()),fetch('pairs26.json').then(r=>r.json()).catch(()=>[])])
   .then(([data,links])=>({...data,links})).catch(e=>{fresh=null;throw e});
  let current;
  const load27=()=>current??=fetch('results27.json').then(r=>{if(!r.ok)throw Error('V27');return r.json()}).catch(e=>{current=null;throw e});
  function compare(previous,now){
   if(!previous||!now)return null;
   const incoming=previous.incoming.map(o=>{
    const prior=o.probe16.x,probe16={...o.probe16,...now.items[o.hash]};
    return {...o,prior,probe16,oldMiss:status(o)==='miss'}
   });
   return {...now,compare:true,folder:26,sites:previous.sites,incoming,links:now.previousLinks}
  }
  function amend(data,sites){
   const version=data.version||25;
   for(const s of sites)for(const o of s.rows){
    const patch=data.items[o.hash];
    if(!patch||o.detector!==version-1)continue;
    const probe16={...o.probe16,...patch};
    const next={...o,probe16,detector:version,pixels:Number(probe16.lines.length>0)+2*Number(probe16.x!=null)};
    if(Discovery12.safe(next))Object.assign(o,next)
   }
   for(const site of data.sites){
    if(sites.some(s=>s.key===site.key))continue;
    const rows=data.incoming.filter(o=>!o.quarantine&&o.key===site.key&&Discovery12.safe(o));
    sites.push({...site,rows:rows.map(o=>({...o,folder:version})),attempted:data.date,checked:site.success?data.date:null,missed:0})
   }
  }
  const label=k=>({b:T('Minber','Pulpit'),w:T('Pencere','Window'),d:T('Kapı','Door'),c:T('Sütun','Column')})[k];
  const status=o=>o.skip?'skip':o.ref==null?o.probe16.x==null?'none':'false':o.probe16.x==null?'miss':Math.abs(o.ref-o.probe16.x)<=.12?'hit':'offset';
  const labels=()=>({hit:T('Eşleşti','Hit'),miss:T('Kaçırdı','Missed'),false:T('Yanlış alarm','False alarm'),offset:T('Konum hatası','Offset'),none:T('Mihrap yok','No niche'),skip:T('Puan dışı','Unscored')});
  const reason=q=>({
   ceiling:T('İç mekan doğrulaması','Interior check'),extent:T('Nişin düşey uzanımı','Vertical niche support'),
   pair:T('İkinci açı desteği','Second view support')
  })[q.action27]||'';
  function summary(data){
   if(data.compare)return `<section class="panel23 report25"><strong>${T('Kaçan sekiz mihrap','Eight previous misses')}</strong><p>${T('Altı merkez bulundu. Elazığ ve Karaman’da birer kare açık kaldı. Sonuçlar geliştirme grubuna ait.','Six centres recovered. One view each in Elazığ and Karaman remains unresolved. These are development results.')}</p></section>`;
   const row=(text,pair,fn=z=>z.hit+' / '+z.visible)=>`<span>${text}</span>${pair.map(z=>`<b>${fn(z)}</b>`).join('')}`;
   const v=data.version||25,{all,fresh}=data.scores,n=new Set(data.incoming.map(o=>o.key)).size;
   return `<section class="panel23 report25"><strong>${T('Yeni Türkiye testi','New Turkey trial')}</strong>
    <p>${T(`${data.sites.length} cami tarandı. ${n} camiden ${data.incoming.length} yeni fotoğraf alındı. ${fresh[1].total} kare puanlandı.`,`${data.sites.length} mosques scanned. ${data.incoming.length} new photos from ${n} sites, ${fresh[1].total} scored.`)}</p>
    <div class="grid23"><span>${T('Mihrap merkezi','Niche centre')}</span><small>V${v-1}</small><small>V${v}</small>
    ${row(T('Yeni fotoğraflar','New frames'),fresh)}
    ${row(T('Yanlış alarm','False alarms'),fresh,z=>z.alarm)}
    ${row(T('Konum hatası','Position errors'),fresh,z=>z.wrong)}
    ${v===27?row(T('Önceki Türkiye testi','Previous Turkey trial'),data.scores.v26):''}
    ${v===26?row(T('Önceki Türkiye testi','Previous Turkey trial'),data.scores.v25):''}
    ${row(T('Eski arşiv','Prior archive'),all)}</div>
    ${v===27?`<p>${T('Önceki test arşive dahil. Altı yeni eşleşmenin ikisi başka bir çekimden destek aldı. Yeni grupta iki sürüm aynı sonucu verdi.','The archive includes the previous trial. Two of six recoveries used a second view. Both versions tied on the new group.')}</p>`:''}
    ${v===26?`<p>${T('Önceki Türkiye testi arşive dahildir. Modeli bu gruptaki 19 örnekle geliştirdik. Yeni testte bir kare puan dışında, yedi kare yer ve iç mekan kontrolü için haritadan ayrı tutuldu.','The archive includes the previous Turkey trial. We trained on 19 of its frames. One new frame is unscored and seven are withheld from the map pending site and interior checks.')}</p>
    <details><summary>${T('Önceki altı kaçırma','Six previous misses')}</summary><p>${T('Kars’ta kenar taraması, Konya ve Trabzon’da yakın plan denetimi, Mardin’de minber ve saf ipuçları sonucu düzeltti. Kocaeli’de eğik çekim, Manisa’da avize ve minber inceleme gerektiriyor.','Side scan in Kars, close views in Konya and Trabzon, and pulpit and row cues in Mardin recovered four. The oblique view in Kocaeli and the chandelier and pulpit in Manisa still need review.')}</p></details>`:''}
    <details><summary>${T('Testi nasıl yaptık?','How we tested')}</summary>
    <p>${T('Yeni fotoğraflar eğitim ve eşik seçiminden ayrı tutuldu. Tek görsel incelemede işaretlenen merkeze yatayda fotoğraf genişliğinin %12’si kadar sapma kabul edilir. Aynı caminin benzer kareleri sonucu etkileyebilir.','New photos were kept out of training and threshold selection. Estimates within 12% of frame width of one visual reference count as hits. Related photos may affect results.')}</p>
    <p>${T('Mihrap, minber, sütun, pencere ve kapı için ayrı adaylar aranır. Kıble yönü bu fotoğraflardan otomatik güncellenmez.','The model distinguishes niche, pulpit, column, window and door candidates. No bearing is updated from these photos.')}</p></details></section>`
  }
  function paint(canvas,img,lines){
   const map=Probe25.strip(lines);if(!map||!img?.naturalWidth)return;
   const ctx=canvas.getContext('2d'),w=img.naturalWidth,h=img.naturalHeight;
   ctx.imageSmoothingQuality='high';
   for(let i=0;i<canvas.width;i++){
    const [x,t]=map.point(i/canvas.width,0),[u,b]=map.point((i+1)/canvas.width,1);
    ctx.drawImage(img,x*w,t*h,Math.max(.1,(u-x)*w),(b-t)*h,i,0,1,canvas.height)
   }
  }
  function strip(lines){
   if(!Probe25.strip(lines))return '';
   return `<details class="strip25"><summary>${T('Saf perspektifi','Row perspective')}</summary><canvas width="540" height="84"></canvas><small>${T('İki aday çizgi arasındaki şerit düzleştirildi. Yalnız görsel kontrol içindir.','The strip between two candidate lines is rectified for visual review only.')}</small></details>`
  }
  function connect(node,img,lines){
   const detail=node.querySelector('.strip25');if(!detail||!img)return;
   detail.addEventListener('toggle',()=>{
    if(!detail.open)return;
    const show=()=>paint(detail.querySelector('canvas'),img,lines);
    if(img.complete)show();else img.addEventListener('load',show,{once:true})
   })
  }
  function hint(o,pair){
   const q=o.probe16;
   if(reason(q))return reason(q);
   if(!q.action26||q.x!=null)return '';
   if(pair)return T('İkinci açıdan aday var. Fotoğrafı karşılaştır.','A second angle suggests a candidate. Compare views.');
   if(q.method17==='sky'&&q.score23>2)return T('Gökyüzü filtresi ve mimari analiz çelişiyor. Tavanı kontrol et.','Sky filter conflicts with architectural cues. Check the ceiling.');
   if(q.action24==='abstain')return T('Yakın planlar yeterli destek vermedi.','Insufficient support in the detail views.');
   return ''
  }
  function evidence(o,data){
   const v=data.version||25,folder=data.folder||v,index=data.incoming.indexOf(o),pair=(data.links||pairs).find(p=>p.target===index),source=pair&&data.incoming[pair.source];
   const p=o.probe16,k=status(o);
   const coord=x=>x==null?'—':T('%'+Math.round(x*100),Math.round(x*100)+'%');
   const ref=o.ref==null?'':`<i style="left:${o.ref*100}%"></i>`;
   const estimate=p.x==null?'':`<b style="left:${p.x*100}%"></b>`;
   const tags=[...new Set(p.features25.map(f=>label(f.type)))];
   const boxes=p.features25.map(({box:[x,t,w,b]})=>`<span style="left:${100*(x-w/2)}%;top:${100*t}%;width:${100*w}%;height:${100*(b-t)}%"></span>`).join('');
   return `<article class="evidence25" data-photo="${index}">
    <p class="source-link">${link(o.url,T('Commons kaynağını aç ↗','View on Commons ↗'))}</p>
    <div class="caption24"><span>${esc(o.city)} · ${labels()[k]}</span><b>${o.quarantine?esc(o.title):esc(o.name)}</b>
    ${o.quarantine?`<small>${T("Yer veya iç mekan kontrolü bekliyor · Haritaya eklenmedi","Site or interior check pending · Withheld from map")}</small>`:""}
    <p>V${v-1} ${coord(o.prior)} · V${v} ${coord(p.x)} · ${T('Etiket','Label')} ${coord(o.ref)}</p>
     ${hint(o,pair)?`<small>${hint(o,pair)}</small>`:''}
    ${tags.length?`<div class="tags25">${tags.join(' · ')}</div>`:''}
    ${source&&source.key===o.key?`<details class="match25"><summary>${T('Diğer açı','Second angle')} · ${pair.matches} ${T('ortak nokta','matches')}</summary>
     <p class="source-link">${link(source.url,T('Commons kaynağını aç ↗','View on Commons ↗'))}</p>
     <small>${link(source.url,esc(source.by))} · ${source.link?link(source.link,esc(source.license)):esc(source.license)}</small>
     <p>${T('Bu açıdan ilk kareye taşınan aday','Transferred to the first frame')} · ${coord(pair.x)}. ${T('Aynı yapıda görsel karşılaştırma.','Same building, visual comparison only.')}</p></details>`:''}
    ${strip(p.lines.length>=2?p.lines:p.rows24?p.suggestions23:[])}
    <small>${link(o.url,esc(o.by)+' ↗')} · ${o.link?link(o.link,esc(o.license)):esc(o.license)}</small></div></article>`
  }
  function table(data){
   const sel=document.getElementById('place25')?.value||'',filter=document.getElementById('status25')?.value||'';
   const pool=data.incoming.filter(o=>!data.compare||o.oldMiss);
   const shown=pool.filter(o=>(!sel||o.key===sel)&&(!filter||status(o)===filter));
   const rows=shown.map(o=>evidence(o,data)).join('');
   return `<div class="count25">${shown.length} / ${pool.length} ${T('fotoğraf','photos')}</div><div class="cases24">${rows}</div>`
  }
  function list(data){
   const groups=data.sites.filter(s=>data.incoming.some(o=>o.key===s.key&&(!data.compare||o.oldMiss)));
   return `${summary(data)}${data.version===27?`<button class="swap27" data-a="v10:bench:${data.compare?'v27':'miss27'}">${data.compare?T('Yeni teste dön','Return to new trial'):T('Önceki sekiz kaçırmayı incele','Explore eight previous misses')} ↗</button>`:''}<section class="panel23 gallery25">
    <div class="pair25"><select id="place25" aria-label="${T('Cami','Mosque')}"><option value="">${T('Tüm camiler','All mosques')}</option>${groups.map(o=>`<option value="${esc(o.key)}">${esc(o.city+' · '+o.name)}</option>`).join('')}</select>
    <select id="status25" aria-label="${T('Sonuç','Result')}"><option value="">${T('Tüm sonuçlar','All results')}</option>${Object.entries(labels()).map(([k,t])=>`<option value="${k}">${t}</option>`).join('')}</select></div>
    <label class="toggle24"><input type="checkbox" checked>${T('İşaretleri göster','Show marks')}</label>
    <div class="key24"><i></i>${T('Etiket','Label')}<b></b>V${data.version||25} <em></em>${T('Mimari aday','Structure')}</div>
    <button class="export24" data-a="v10:csv25">${T('Tüm sonuçlar','All results')} · CSV</button>
    <div id="list25">${table(data)}</div></section>`
  }
  function csv(data){
   const v=data.version||25;
   csv8('qible-v'+v+(data.compare?'-review':'-tr'),[['site','city','osm','title','source','author','license','sha256','reference_x','v'+(v-1)+'_x','v'+v+'_x','status','action','structure_candidates','site_check'],...data.incoming.filter(o=>!data.compare||o.oldMiss).map(o=>[o.name,o.city,o.key,o.title,o.url,o.by,o.license,o.sha256,o.ref,o.prior,o.probe16.x,status(o),o.probe16.action26||o.probe16.action25,o.probe16.features25.map(f=>label(f.type)).join(' / '),o.quarantine?'withheld':'candidate'])])
  }
  function setup(data){
   for(const node of document.querySelectorAll('.evidence25')){
    const q=data.incoming[+node.dataset.photo].probe16;
    connect(node,node.querySelector('img'),q.lines.length>=2?q.lines:q.suggestions23)
   }
  }
  return {load,load26,load27,compare,hint,reason,amend,list,table,csv,status,summary,strip,setup,connect}
 })();
 if(typeof module==='object')module.exports=Review25;

const Review24=(()=>{
  let pending;
  const load=()=>pending??=fetch('results24.json').then(r=>{if(!r.ok)throw Error('V24');return r.json()}).catch(e=>{pending=null;throw e});
  function apply(data,key,q){
   q={...q,rows24:q.rows23&&!data.suppressed.includes(key)};
   const result=data.changes[key],views24=data.views[key]||[];
   return result?{...q,x:result[0],reviewX:null,action24:result[1],views24}:{...q,action24:views24.length?'abstain':'stable',views24}
  }
  function amend(data,sites){
   const ids=new Set(data.trial.map(o=>o.hash));
   for(const site of sites)for(const o of site.rows){
    if(o.detector!==23||!ids.has(o.hash))continue;
    const q=apply(data,o.hash,o.probe16);
    const updated={...o,probe16:q,detector:24,pixels:Number(q.lines.length>0)+2*Number(q.x!=null)};
    if(Discovery12.safe(updated))Object.assign(o,updated)
   }
  }
  function render(data){
   const {all,tr,cde}=data.scores;
   const line=(label,pair,format=r=>r.match+' / '+r.visible)=>`<span>${label}</span>${pair.map(r=>`<b>${format(r)}</b>`).join('')}`;
   const examples=[
    [6,'Afyonkarahisar · Ulu Cami',T('Ahşap sütun yanındaki taş niş iki ölçekte de seçildi.','The stone niche beside the timber post is visible at both scales.')],
    [16,'Amasya · Bayezıt Paşa',T('Uzak duvardaki küçük niş iki yakın planda eşleşti.','Both detail views locate the small niche on the far wall.')],
    [26,'Antakya · Ulu Cami',T('Minberin solundaki açık renkli niş çevresindeki mimariyle birlikte seçildi.','The light niche left of the pulpit is supported by its surroundings.')],
    [10,'Afyonkarahisar · Ulu Cami',T('Eski işaret %58, model %42. Eğik çekimde nişin ortası yeniden işaretlenmeli.','Reference at 58%, estimate at 42%. The oblique view needs another annotation.')],
    [4,'Adana · Sabancı Merkez',T('Eski işaret kemerli açıklığın üzerinde. Ana mihrap net seçilemiyor.','The reference falls on an arched opening. The main niche is unclear.')],
    [5,'Adana · Sabancı Merkez',T('Pencere ile mihrap karışabilir. Model öneri vermedi.','A window could resemble the niche. No estimate issued.')]
   ];
   const card=([j,title,note])=>{
    const o=data.trial[j],n=String(j).padStart(2,'0');
    const match=o.x!=null&&Math.abs(o.x-o.ref)<=.12;
    return `<article><p class="source-link">${link(o.url,T('Commons kaynağını aç ↗','View on Commons ↗'))}</p>
     <div class="caption24"><span>${match?T('Eşleşti','Hit'):o.x==null?T('Belirsiz','Unclear'):T('Konum farkı','Position mismatch')}</span><b>${title}</b><p>${note}</p>
     <small>${link(o.url,esc(o.by)+' ↗')} · ${link(o.link,esc(o.license))}</small></div></article>`
   };
   return `<section class="panel23 niche24">
    <strong>${T('Mihrap analizi','Mihrab detection')}</strong>
    <p>${T(`${data.total} kayıt tarandı. ${data.distinct} farklı dosya bulundu. ${all[1].total} karede eski etiketlerle karşılaştırma yapıldı. Eşleşme için yatay tolerans fotoğraf genişliğinin %12’si.`,`${data.total} records scanned, ${data.distinct} distinct files, ${all[1].total} scored against frozen references. The horizontal tolerance is 12% of image width.`)}</p>
    <div class="grid23"><span>${T('Merkez eşleşmesi','Centre hits')}</span><small>V23</small><small>V24</small>
    ${line(T('Türkiye · ek set','Turkey · extra set'),tr)}
    ${line(T('C, D ve E','C, D and E'),cde)}
    ${line(T('Tüm puanlı kareler','All scored frames'),all)}
    ${line(T('Mihrap yokken öneri','Alerts on negatives'),all,r=>r.falseOnEmpty)}
    ${line(T('Konum hatası','Position error'),all,r=>r.wrong)}</div>
    <details><summary>${T('V23’ün kaçırdığı 6 kareyi incele','Inspect 6 misses from V23')}</summary>
    <p>${T('Türkiye ek setindeki 27 kareden 8’i mihraplı, 14’ü mihrapsız olarak etiketli. 5 belirsiz kare puan dışı. Üç eski işaret ikinci inceleme bekliyor.','The additional 27 photos comprise 8 positive, 14 negative and 5 unscored frames. Three original marks need review.')}</p>
    <label class="toggle24"><input type="checkbox" checked> ${T('İşaretleri göster','Show markers')}</label>
    <div class="key24"><i></i>${T('Eski etiket','Reference')}<b></b>${T('V24 adayı','V24 estimate')}</div>
    <div class="cases24">${examples.map(card).join('')}</div>
    <button class="export24" data-a="v10:trialcsv">${T('27 kareyi indir · CSV','Export 27 frames · CSV')}</button>
    </details>
    <details><summary>${T('Saf çizgilerindeki yanlış alarmlar','False alarms on row bands')}</summary>
     <p>${T('Görüntünün alt kenarında birbirine çok yakın çizgiler ve dar şeritler elendi. İnceleme adayları dahil doğru tespitler Türkiye’de 6/11, B grubunda 22/34 olarak kaldı.','Tightly spaced edges near the bottom and short bands were filtered. Including review cues, hits stayed at 6/11 in Turkey and 22/34 in group B.')}</p>
     <div class="grid23"><span></span><small>V23</small><small>V24</small>
     ${line(T('Türkiye','Turkey'),data.scores.trBands,r=>r.falseOnEmpty)}
     ${line(T('B grubu','Group B'),data.scores.BBands,r=>r.falseOnEmpty)}</div></details>
    <p>${T('Bu arşiv yöntem geliştirmede kullanıldı. İki yakın plan aynı fotoğraftan gelir. İşaretler kıble açısını değiştirmez.','This archive was used for development. Both crops come from one photo. Markers do not change the bearing.')}</p></section>`
  }
  return {load,apply,amend,render}
 })();
 if(typeof module==='object')module.exports=Review24;

const UX120=(()=>{
 let facts={},photos={},ready,pictures,streets=[];
 const key=p=>p.type?.[0]+String(p.id);
 const fetchData=async file=>{
  const r=await fetch('/atlas/'+file+'.json?v=258');if(!r.ok)throw Error('catalog');
  return r.json()
 };
 function load(kind){
  if(kind==='photo')return pictures??=Promise.all([fetchData('photos101'),fetchData('interior121'),fetchData('town125')]).then(([outer,inside,town])=>{photos={...inside,...outer,...town};return true}).catch(()=>{pictures=null;return false});
  return ready??=fetchData('facts120').then(data=>{
   facts=data;
   streets=Object.entries(data).map(([id,[y,x,t]])=>[id,y,x,norm([t['addr:neighbourhood'],t['addr:street']].filter(Boolean).join(' '))]).filter(a=>a[3]);
   return true
  }).catch(()=>{ready=null;return false})
 }
 function streetMatches(terms,resolve){
  if(!terms.some(w=>w.length>=3))return [];
  const hits=[];
  for(const [id,y,x,words] of streets){
   if(!terms.some(w=>w.length>=3&&words.includes(w)))continue;
   const j=resolve(id,y,x,words);
   if(j!=null)hits.push(j)
  }
  return hits
 }
 function tags(p){
  const row=facts[key(p)];
  return {...(row&&Math.hypot((p.lat-row[0])*111200,(p.lng-row[1])*84000)<45?row[2]:{}),...p.tags}
 }
 const options=()=>[['',T('Filtre','Filter')],['wheelchair',T('Tekerlekli sandalye','Wheelchair')],['female',T('Kadınlara açık','Women welcome')],['toilets',T('Tuvalet','Toilets')],['ablution',T('Abdest','Ablution')],['historic',T('Tarihî','Historic')],['photo',T('Fotoğraflı','With photo')]];
 function matches(p,k){
  const t=tags(p);
  if(k==='photo')return !!photos[key(p)];
  if(k==='historic')return !!(t.historic&&t.historic!=='no'||t.heritage&&t.heritage!=='no');
  return !k||['yes','designated'].includes(t[k])
 }
 function filters(origin,onchange){
  const select=document.createElement('select');select.className='filter120';
  select.setAttribute('aria-label',T('Kayıtlı özelliklere göre filtrele','Filter by recorded features'));
  for(const [v,s] of options())select.add(new Option(s,v));
  select.onchange=()=>onchange(select.value);
  origin.append(select)
 }
 function address(p){const t=tags(p);return [t['addr:neighbourhood'],t['addr:street']].filter(Boolean).join(' · ')}
 function facility(p){
  const t=tags(p);
  const list=options().slice(1,5).filter(([k])=>matches(p,k)).map(([,v])=>v);
  if(t.opening_hours)list.push(t.opening_hours);
  return list.length?'<p class="muted">'+esc(list.join(' · '))+' · © OpenStreetMap</p>':''
 }
 function link(){return '<a class="manual120" href="/yon/?lang='+(english?'en':'tr')+'">'+T('Pusulasız kıble','Qibla without a compass')+'</a>'}
 function measure(){
  let on=false;try{on=localStorage.getItem('qible-measure120')==='yes'}catch{}
  return '<label class="policy120"><input type="checkbox" id="opt120" '+(on?'checked':'')+'>'+T('Kullanım istatistiklerini Google Analytics ile paylaş','Share usage statistics with Google Analytics')+'</label>'
 }
 document.addEventListener('change',e=>{
  if(e.target.id!=='opt120')return;
  try{localStorage.setItem('qible-measure120',e.target.checked?'yes':'no');location.reload()}catch{e.target.checked=false}
 });
 let timer,pending=false,attempts=0;
 function outcome(){
  if(!pending)return;
  clearTimeout(timer);
  const list=results.querySelectorAll('.searchrow');
  const group=list.length?'matches':results.querySelector('[role=status]')?'loading':'empty';
  if(group==='loading'&&attempts++<4){timer=setTimeout(outcome,500);return}
  pending=false;metric80('search_submit',{result_group:group});
  if(group==='empty')metric80('search_no_results',{length_band:document.querySelector('#query').value.trim().length<5?'short':'long'})
 }
 document.addEventListener('input',e=>{
  if(e.target.id!=='query')return;
  clearTimeout(timer);attempts=0;pending=!!e.target.value.trim();if(pending)timer=setTimeout(outcome,750)
 });
 document.addEventListener('click',e=>{
  const b=e.target.closest('#results .searchrow');
  if(b){outcome();metric80('search_select',{kind:b.dataset.a?.startsWith('pick:')?'mosque':'place'})}
 },true);
 function contribute(p,scan=false){
  const panel=document.createElement('dialog');panel.className='edit120';panel.setAttribute('aria-labelledby','title127');
  panel.innerHTML=`<form>
   <header><h2 id="title127">${T('Katkı öner','Suggest an edit')}</h2><button type="button" aria-label="${T('Kapat','Close')}">×</button></header>
   <strong>${esc(Locale52.label(p))}</strong>
   <select aria-label="${T('Katkı türü','Edit type')}"></select>
   <section class="scan126">
    <label>${T('Kitabe fotoğrafını oku','Read an inscription')}<input data-file126 type="file" accept="image/jpeg,image/png,image/webp"></label>
    <small data-scan126 role="status">${T('Latin harfli Türkçe metin cihazında okunur. Fotoğraf yüklenmez.','Turkish Latin script is read on your device. No photo is uploaded.')}</small>
   </section>
   <label>${T('Önerin','Suggestion')}<textarea required maxlength="850" rows="3" placeholder="${T('Ad, yıl veya düzeltme yaz','Enter a name, year or correction')}"></textarea></label>
   <label>${T('Kaynak veya fotoğraf bağlantısı','Source or photo link')}<input name="ref" type="url" maxlength="420" placeholder="https://" pattern="https://.+" dir="ltr"></label>
   <small>${T('Kişisel bilgi ekleme. Yalnızca paylaşma hakkın olan görselleri e-postaya ekle. Önerin incelendikten sonra yayımlanabilir.','Avoid personal data. Attach only images you may share to the email. Suggestions are reviewed before publication.')}</small>
   <small data-count>0 / 850</small>
   <div class="draft250"><button type="button">${T('Cihaza kaydet','Save on device')}</button><button type="button">${T('Taslağı aç','Restore draft')}</button><button type="button">${T('Sil','Delete')}</button></div>
   <button class="primary">${T('Öneriyi kontrol et','Review suggestion')}</button>
   <output role="status"></output>
   <section hidden class="review127"><pre></pre><a class="primary">${T('E-posta taslağı oluştur','Draft email')}</a>
   <a download="qible-edit.json">${T('Öneriyi indir','Download suggestion')}</a>
   <small>${T('Henüz gönderilmedi. E-posta açılmazsa indirilen dosyayı iletisim@guzingoksu.com adresine gönder.','Not sent yet. If email does not open, send the download to iletisim@guzingoksu.com.')}</small></section>
  </form>`;
  document.body.append(panel);
  const form=panel.querySelector('form'),select=form.querySelector('select'),field=form.querySelector('textarea'),preview=form.querySelector('.review127'),status=form.querySelector('output');
  for(const [a,b] of [['Ad','Name'],['Fotoğraf','Photo'],['Künye','Profile'],['Mükerrer kayıt','Duplicate'],['Saf yönü','Prayer rows'],['İmkânlar','Facilities']])select.add(new Option(T(a,b),a));
  panel.querySelector('[type=button]').onclick=()=>panel.close();
  let url;
  function clear(){if(url)URL.revokeObjectURL(url);url=null;preview.hidden=true;status.textContent=''}
  const key='qible-draft-'+dbKey(p),[save,restore,erase]=form.querySelectorAll('.draft250 button');
  function update(){clear();form.querySelector('[data-count]').textContent=field.value.length+' / 850'}
  function draft(fn){try{fn();restore.disabled=erase.disabled=!localStorage.getItem(key)}catch{status.textContent=T('Taslağa erişilemedi.','Draft unavailable.')}}
  draft(()=>{});
  save.onclick=()=>draft(()=>{
   if(!field.reportValidity()||!field.value.trim()||!form.elements.ref.reportValidity())return;
   const ref=form.elements.ref.value;
   if(ref){const u=new URL(ref);if(u.username||u.password){status.textContent=T('Bağlantıdan giriş bilgilerini çıkar.','Remove credentials from URL.');return}}
   localStorage.setItem(key,JSON.stringify([select.value,field.value,ref]));
   status.textContent=T('Metin ve bağlantı bu cihazda saklandı.','Text and link saved on this device.')
  });
  restore.onclick=()=>draft(()=>{
   const [kind,text,ref]=JSON.parse(localStorage.getItem(key));
   if(field.value&&field.value!==text&&!confirm(T('Yazdığın metin değiştirilsin mi?','Replace current text?')))return;
   select.value=kind;field.value=text;form.elements.ref.value=ref;update()
  });
  erase.onclick=()=>draft(()=>{localStorage.removeItem(key);status.textContent=T('Kayıtlı taslak silindi.','Saved draft deleted.')});
  form.oninput=update;panel.onclose=()=>{clear();panel.remove()};
  Scan126.bind(panel);
  form.onsubmit=e=>{
   e.preventDefault();clear();
   const text=field.value.trim(),source=form.elements.ref.value.trim();
   if(!text){status.textContent=T('Öneri metni gerekli.','Enter a suggestion.');field.focus();return}
   if(form.querySelector('[data-file126]').disabled){status.textContent=T('Okumanın bitmesini bekle.','Please wait for reading to finish.');return}
   if(source){try{const u=new URL(source);if(u.protocol!=='https:'||u.username||u.password)throw Error()}catch{status.textContent=T('Geçerli bir HTTPS adresi gir.','Enter a valid HTTPS URL.');return}}
   const item={version:127,record:dbKey(p),name:Locale52.label(p),category:select.value,text,source};
   const body=[item.record,item.name,select.selectedOptions[0].text,text,source].filter(Boolean).join('\n');
   preview.querySelector('pre').textContent=body;
   preview.querySelector('a').href='mailto:iletisim@guzingoksu.com?subject='+encodeURIComponent('Qible · '+select.value)+'&body='+encodeURIComponent(body);
   url=URL.createObjectURL(new Blob([JSON.stringify(item,null,2)],{type:'application/json'}));
   preview.querySelector('[download]').href=url;
   preview.hidden=false;preview.scrollIntoView({block:'nearest'})
  };
  panel.showModal();
  if(scan){
   select.selectedIndex=2;
   panel.querySelector('[data-file126]').click()
  }
 }
 return {tags,load,streetMatches,filters,facility,matches,address,link,measure,contribute}
})();
document.addEventListener('focusin',e=>{
 if(e.target.id==='query')UX120.load()
});
setTimeout(()=>UX120.load(),1800);

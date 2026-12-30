const UX120=(()=>{
 let facts={},photos={},ready,pictures,streets=[];
 const key=p=>p.type?.[0]+String(p.id);
 const fetchData=async file=>{
  const r=await fetch('/atlas/'+file+'.json?v=121');if(!r.ok)throw Error('catalog');
  return r.json()
 };
 function load(kind){
  if(kind==='photo')return pictures??=Promise.all([fetchData('photos101'),fetchData('interior121')]).then(([outer,inside])=>{photos={...inside,...outer};return true}).catch(()=>{pictures=null;return false});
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
 let timer,pending=false;
 function outcome(){
  if(!pending)return;
  pending=false;clearTimeout(timer);
  const list=results.querySelectorAll('.searchrow');
  metric80('search_submit',{result_group:list.length?'matches':results.querySelector('[role=status]')?'loading':'empty'})
 }
 document.addEventListener('input',e=>{
  if(e.target.id!=='query')return;
  clearTimeout(timer);pending=!!e.target.value.trim();if(pending)timer=setTimeout(outcome,750)
 });
 document.addEventListener('click',e=>{
  const b=e.target.closest('#results .searchrow');
  if(b){outcome();metric80('search_select',{kind:b.dataset.a?.startsWith('pick:')?'mosque':'place'})}
 },true);
 function contribute(p){
  const panel=document.createElement('dialog');panel.className='edit120';
  panel.innerHTML='<form><h2>'+T('Düzeltme öner','Suggest an edit')+'</h2><p>'+esc(Locale52.label(p))+'</p><select aria-label="'+T('Katkı türü','Edit type')+'"></select>'+
  '<textarea required maxlength="850" rows="5" placeholder="'+T('Öneri ve kaynak bağlantısı','Suggestion and source URL')+'"></textarea><p>'+
  T('Kişisel bilgi ekleme. Yalnızca paylaşma hakkın olan görselleri e-postaya ekle. Öneriler incelemeden sonra yayımlanabilir.','Do not include personal details. Attach only images you can share. Edits require review.')+
  '</p><button class="primary">'+T('E-posta taslağı oluştur','Draft email')+'</button><button type="button">'+T('Kapat','Close')+'</button><output></output></form>';
  document.body.append(panel);
  const select=panel.querySelector('select');
  for(const [a,b] of [['Ad','Name'],['Fotoğraf','Photo'],['Künye','Profile'],['Mükerrer kayıt','Duplicate'],['Saf yönü','Prayer rows'],['İmkânlar','Facilities']])select.add(new Option(T(a,b)));
  panel.querySelector('[type=button]').onclick=()=>panel.close();
  panel.onclose=()=>panel.remove();
  panel.querySelector('form').onsubmit=e=>{
   e.preventDefault();const body=[dbKey(p),Locale52.label(p),select.value,panel.querySelector('textarea').value.trim()].join('\n');
   panel.querySelector('output').textContent=T('E-posta uygulaması açılmazsa önerini iletisim@guzingoksu.com adresine gönderebilirsin. Kayıt ','If needed, send to iletisim@guzingoksu.com. Record ')+dbKey(p);
   location.href='mailto:iletisim@guzingoksu.com?subject='+encodeURIComponent('Qible · '+select.value)+'&body='+encodeURIComponent(body)
  };
  panel.showModal()
 }
 return {load,streetMatches,filters,facility,matches,address,link,measure,contribute}
})();
document.addEventListener('focusin',e=>{
 if(e.target.id==='query')UX120.load()
});
setTimeout(()=>UX120.load(),1800);

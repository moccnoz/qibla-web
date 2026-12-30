// Local, source-specific additions. A nearby locality never establishes mosque identity.
const Enrich121=(()=>{
 const pending=new Map();
 const read=path=>{
  if(!pending.has(path))pending.set(path,fetch('/atlas/'+path+'.json?v=127',{signal:AbortSignal.timeout(7500)})
   .then(r=>{if(!r.ok)throw Error('unavailable');return r.json()})
   .catch(()=>{pending.delete(path);return null}));
  return pending.get(path)
 };
 let index={},tokens=[];
 async function start(){
  const data=await read('profiles121/labels');
  if(!data)return;
  index=data;tokens=Object.entries(index).map(([k,r])=>[k,norm(r[0]+' '+r[1])]);
  if(typeof cardOpen!=='undefined'&&cardOpen)cardUI();
  if(!results.hidden&&!querying5&&!near6&&$('#query').value)showResults()
 }
 const key=p=>({way:'w',node:'n',relation:'r',eren:'e',geonames:'g',konya:'k'})[p.type]+String(p.id);
 const near=(p,r)=>!!(r&&Math.hypot((p.lat-r[0]/1e6)*111200,(p.lng-r[1]/1e6)*84000)<30);
 function labels(p){
  const row=index[key(p)];
  return row&&near(p,row.slice(2))?row:[]
 }
 function matches(terms,resolve){
  const out=[];
  for(const [id,text] of tokens){
   if(!terms.some(t=>t.length>2&&text.includes(t)))continue;
   const i=resolve(id,text);if(i!=null)out.push(i)
  }
  return out
 }
 const candidate=p=>labels(p)[0]||'';
 const context=p=>labels(p)[1]||'';
 async function profile(p){
  if(!p||p.city||p.lat<35||p.lat>43||p.lng<25||p.lng>45||!Number.isSafeInteger(+p.id)||['private','no'].includes(p.tags?.access))return;
  const data=await read('profiles121/'+(+p.id%32)),row=data?.[key(p)];
  return near(p,row)?row[2]:null
 }
 async function interior(p,record){
  const o=(await read('interior121'))?.[key(p)];
  if(!o||o.q!==record.q||!Live67.permitted(dbKey(p),o,'interior')||!/^[a-f0-9]{40}$/.test(o.hash))return;
  return {...o,img:'facades102/'+o.hash+'.webp',bundled102:true,candidate69:true,inside121:true}
 }
 function contextCard(p,record){
  if(!record)return '';
  const {a,s,h,g,office,history,city123}=record;
  const distance=(name,m)=>((Locale52.label(p)==='≈ '+name)?'':name+' · ')+T('Kayıtlar arası ','Records apart · ')+m+' m';
  const label=T('Yakın yerleşim','Nearby locality');
  const item=(title,value,ref)=>'<div><small>'+title+'</small><strong>'+esc(value)+'</strong><span>'+ref+'</span></div>';
  const directory=id=>link('https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k','erenfazlioglu · '+id+' ↗');
  const cities={
   Bursa:['Bursa BŞB','https://acikyesil.bursa.bel.tr/dataset/dini-tesisler','https://acikyesil.bursa.bel.tr/license'],
   Tuzla:['Tuzla Belediyesi','https://veri.tuzla.bel.tr/dataset/ibadethaneler','https://opendefinition.org/licenses/cc-by/'],
   Konya:['Konya BŞB','https://acikveri.konya.bel.tr/dataset/camiler','https://creativecommons.org/licenses/by/4.0/']
  };
  const source=cities[city123?.[0]];
  return '<section class="local121">'+
   (source?item(city123[4]?T('Belediye · olası ad','Municipality · possible name'):T('Belediye kaydı','Municipal record'),
    [city123[1],city123[2],city123[3]+' m'].filter(Boolean).join(' · '),
    link(source[1],source[0]+' ↗')+' · '+link(source[2],T('Lisans','License'))):'')+
   (history?item(T('Yapı bilgisi','Building details'),T(history[0],history[1]),link(history[3],esc(history[2])+' ↗')):'')+
   (office?item(office[3]?T('Olası ad · doğrulanmadı','Possible name · unconfirmed'):T('İlçe listesinde benzer ad','District directory name match'),
    office[0],(office[3]?T('Yakın yerleşime göre önerildi. ','Based on a nearby locality. '):'')+
    link(office[1],esc(office[2])+T(' Müftülüğü ↗',' district religious office ↗'))):'')+
   (s?item(T('Belediye kaydı · aday','Municipal match · candidate'),distance(s[0],s[3]),link('https://veri.sakarya.bel.tr/dataset/86','Sakarya BŞB · '+s[2]+' ↗')+' · '+link('https://veri.sakarya.bel.tr/license',T('Lisans','License'))):'')+
   (h?item(T('Ad önerisi','Suggested name'),distance(h[0],h[2]),directory(h[1])):'')+
   (a?item(T('Dizin adresi','Directory address'),a[0],directory(a[1])):'')+
   (g?item(label,g[0]+' · '+g[2]+' m',link('https://www.geonames.org/'+g[1]+'/', 'GeoNames ↗')+' · '+T('Caminin adı doğrulanmadı.','Mosque name unconfirmed.')):'')+'</section>'
 }
 function hydrate(p){
  const slot=dlg.querySelector('[data-local121]');
  if(!slot)return;
  profile(p).then(record=>{
   if(slot.isConnected&&dlg.open&&selectedPlace()===p){
    if(record?.history&&!Selected67.state(p)?.r?.mismatch){const note=dlg.querySelector('.profile89');if(note)note.hidden=true}
    slot.innerHTML=Selected67.state(p)?.r?.mismatch?'':contextCard(p,record)
   }
  })
 }
 async function town125(p){
  if(p.city||p.lat<35||p.lat>43||p.lng<25||p.lng>45||['private','no'].includes(p.tags?.access))return;
  const o=(await read('town125'))?.[key(p)];
  if(!o||!near(p,[o.y,o.x])||!/^[a-f0-9]{40}$/.test(o.hash)||!Live67.permitted(dbKey(p),o,'exterior'))return;
  return {...o,img:'facades102/'+o.hash+'.webp',bundled102:true,candidate69:true}
 }
 return {town125,start,matches,candidate,context,profile,interior,hydrate}
})();

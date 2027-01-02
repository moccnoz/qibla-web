// Local, source-specific additions. A nearby locality never establishes mosque identity.
const Enrich121=(()=>{
 const pending=new Map();
 const read=path=>{
  if(!pending.has(path))pending.set(path,fetch('/atlas/'+path+'.json?v=288',{signal:AbortSignal.timeout(7500)})
   .then(r=>{if(!r.ok)throw Error('unavailable');return r.json()})
   .catch(()=>{pending.delete(path);return null}));
  return pending.get(path)
 };
 let index={},tokens=[];
 async function start(){
  const data=await read('profiles121/labels');
  if(!data)return;
  index=data;tokens=Object.entries(index).map(([k,r])=>[k,norm((r[4]?'':r[0])+' '+r[1])]);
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
 function candidate(p){
  const row=labels(p);
  return distinct(p,row[4])||row[5]&&p.tags?.wikidata&&row[5]!==p.tags.wikidata?'':row[0]||''
 }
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
 const peerPoint=id=>({type:({w:'way',n:'node',r:'relation',k:'konya',e:'eren',g:'geonames'})[id[0]],id:+id.slice(1)});
 const distinct=(p,id)=>id&&Turkey20.decision99?.(p,peerPoint(id))==='different';
 function linked(p,q){
  const state=Selected67.state(p);
  return !state?.r?.mismatch&&![p.tags?.wikidata,state?.r?.tags?.wikidata,state?.national?.q,state?.hint?.q].some(value=>value&&value!==q)
 }
 const details285={"Q135629383":{"named":{"tr":"Ali Kuşçu","en":"Ali Qushji"}},"Q18341384":{"opened":2019,"capacity":63000},"Q6032910":{"named":{"tr":"İshak Fakih","en":"İshak Fakih"}},"Q769575":{"named":{"tr":"Hacı Bayram-ı Veli","en":"Hacı Bayram-ı Veli"}},"Q6944533":{"capacity":5500},"Q15227537":{"named":{"tr":"I. Murad","en":"Murad I"}},"Q2719785":{"named":{"tr":"Pertevniyal Sultan","en":"Pertevniyal Sultan"}},"Q96278624":{"named":{"tr":"Cenabi Ahmet Paşa","en":"Cenabi Ahmed Paşa"}},"Q85971804":{"named":{"tr":"Hacı İbrahim Paşa","en":"Hacı Ibrahim Pasha"}},"Q6061170":{"named":{"tr":"Şişli","en":"Şişli"}},"Q136697624":{"opened":2022},"Q176380":{"named":{"tr":"Abdülmecid, Ortaköy","en":"Abdülmecid I, Ortaköy"}}};
 function dossier(p,o,history){
  if(!o||!linked(p,o.q))return '';
  const lang=Locale52.current==='tr'?'tr':'en';
  const facts=details285[o.q]||{};
  const fields=[
   [T('Adını aldığı kişi veya yer','Named after'),facts.named],
   [T('Açılış yılı','Opening year'),facts.opened],
   [T('Kapasite','Capacity'),facts.capacity?.toLocaleString(lang)],
   [T('Tarih','Date'),o.year],[T('Mimar','Architect'),o.architect],[T('Bani','Patron'),o.patron],
   [T('Üslup','Style'),o.style],[T('Malzeme','Material'),o.material],[T('Koruma','Heritage'),o.heritage]
  ].map(([title,v])=>[title,typeof v==='object'?v?.[lang]||v?.tr||v?.en:v]).filter(r=>r[1]);
  const refs=[link('https://www.wikidata.org/wiki/'+o.q,'Wikidata ↗')];
  if(o.ke)refs.push(link('https://kulturenvanteri.com/yer/?p='+o.ke,'Kültür Envanteri ↗'));
  if(o.tdv)refs.push(link('https://islamansiklopedisi.org.tr/'+o.tdv,'TDV ↗'));
  if(history)refs.push(link(history[3],esc(history[2])+' ↗'));
  const summary=o.candidate?T('Olası ad · doğrulanmadı','Possible name · unconfirmed'):T('Yapı kaydı','Building record');
  return '<div class="wd128"><small>'+summary+T(' · Kayıtlar arası ',' · Records apart ')+o.d+' m</small><strong>'+esc(o.n)+'</strong>'+
   (fields.length?dataRows(fields):'')+'<nav aria-label="'+T('Yapı kaynakları','Building sources')+'">'+refs.join('')+'</nav></div>'
 }
 function nearby128(place,item){
  if(!place)return '';
  const [name,id,d]=place;
  const osm='https://www.openstreetmap.org/'+(id[0]==='r'?'relation/':'node/')+id.slice(1);
  return item(T('Yakın yerleşim noktası','Nearby locality point'),name+' · '+d+' m',
   link(osm,'© OpenStreetMap ↗')+' · '+link('https://github.com/osadikoglu/turkey-admin-units-osm',T('Dizin','Dataset'))+' · '+link('/atlas/places128.json','ODbL'))
 }
 function possible128(p,peer,item){
  if(!peer||distinct(p,peer[1]))return '';
  const [name,id,d]=peer,point=peerPoint(id);
  const ref=id[0]==='e'?link('https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k','erenfazlioglu ↗'):
   id[0]==='k'?link('https://acikveri.konya.bel.tr/dataset/camiler','Konya BŞB ↗'):
   link('https://www.openstreetmap.org/'+point.type+'/'+point.id,'OpenStreetMap ↗');
  return item(T('Olası mükerrer kayıt','Possible duplicate'),name,T('Diğer kayıt ','Other record · ')+d+T(' m uzakta. Adı doğrulanmadı. ',' m away. Name unconfirmed. ')+ref)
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
  const sameHistory=history&&record.wd128?.year&&history[0].includes(String(record.wd128.year))&&linked(p,record.wd128.q);
  return '<section class="local121">'+
   dossier(p,record.wd128,sameHistory&&history)+possible128(p,record.peer128,item)+nearby128(record.place128,item)+
   (source?item(city123[4]?T('Belediye · olası ad','Municipality · possible name'):T('Belediye kaydı','Municipal record'),
    [city123[1],city123[2],city123[3]+' m'].filter(Boolean).join(' · '),
    link(source[1],source[0]+' ↗')+' · '+link(source[2],T('Lisans','License'))):'')+
   (history&&!sameHistory?item(T('Yapı bilgisi','Building details'),T(history[0],history[1]),link(history[3],esc(history[2])+' ↗')):'')+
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
    if((record?.history||record?.wd128?.year&&linked(p,record.wd128.q))&&!Selected67.state(p)?.r?.mismatch){const note=dlg.querySelector('.profile89');if(note)note.hidden=true}
    slot.innerHTML=Selected67.state(p)?.r?.mismatch?'':contextCard(p,record)
   }
  })
 }
 async function town125(p){
  if(p.city||p.lat<35||p.lat>43||p.lng<25||p.lng>45||['private','no'].includes(p.tags?.access))return;
  const o=(await read('town125'))?.[key(p)];
  if(!o||o.q&&!linked(p,o.q)||!near(p,[o.y,o.x])||!/^[a-f0-9]{40}$/.test(o.hash)||!Live67.permitted(dbKey(p),o,'exterior'))return;
  return {...o,img:'facades102/'+o.hash+'.webp',bundled102:true,candidate69:true}
 }
 return {town125,start,matches,candidate,context,profile,interior,hydrate}
})();

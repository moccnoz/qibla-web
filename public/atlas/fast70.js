// Only fetch on selection. Cache compact metadata, never photo bytes or directions.
const Fast70=(()=>{
 const photoTools=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 const pending=new Map();
 const key=p=>p.type[0]+p.id;
 function valid(p,s){
  const h=s?.hint,r=s?.r;
  if(!s||!h||r?.mismatch||!Live67.eligible(p)||['no','private'].includes(r?.tags?.access))return;
  if(h.q&&[p.tags?.wikidata,r?.tags?.wikidata].some(q=>q&&h.q!==q))return;
  if(h.match&&Profile69.normalized(p.n)!==h.match)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=45)return h
 }
 function fetchIndex(file){
  if(!pending.has(file))pending.set(file,fetch(file+'?v=128',{signal:AbortSignal.timeout(5500)}).then(r=>{
   if(!r.ok)throw Error('unavailable');
   return r.json()
  }).then(data=>{
   if(!data||typeof data!=='object'||Array.isArray(data)||!Object.keys(data).length)throw Error('invalid index');
   return data
  }).catch(()=>{pending.delete(file);return {}}));
  return pending.get(file)
 }
 // The national file is keyed by exact OSM object, never by a mosque name.
 async function local91(p){
  if(!Live67.eligible(p)||p.lat<35||p.lat>43||p.lng<25||p.lng>45||!Number.isSafeInteger(+p.id))return;
  const pack=await fetchIndex('local91-'+(+p.id%16)+'.json');
  const row=pack.items?.[key(p)];
  if(!row||!(Math.hypot((p.lat-row.y/1e6)*111200,(p.lng-row.x/1e6)*84000)<=45))return;
  return {...row,files:pack.files,dates:pack.dates}
 }
 async function national(p){
  if(!Live67.allowed(p)||p.lat<35||p.lat>43||p.lng<25||p.lng>45)return;
  const h=(await fetchIndex('profiles91.json'))[key(p)];
  if(!h||!/^Q[1-9]\d+$/.test(h.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=45)return h
 }
 async function load(p,partial){
  if(!Live67.eligible(p)||p.lat<40.75||p.lat>41.65||p.lng<27.8||p.lng>30.1)return;
  const id=key(p);
  // A missing or corrupt shard falls back to the original two indexes.
  if(typeof Cards75!=='undefined'&&Number.isSafeInteger(+p.id)){
   const name=Cards75[Number(p.id)%Cards75.length];
   const group=await fetchIndex(name);
   if(pending.has(name))return group[id]
  }
  const [base,local]=await Promise.all([fetchIndex('istanbul70.json').then(data=>{
   if(data[id])partial?.(data[id]);
   return data[id]
  }),fetchIndex('istanbul71.json').then(data=>data[id])]);
  if(!local)return base;
  if(base&&(local.x!==base.x||local.y!==base.y))return base;
  return {...base,...local}
 }
 // An alias can reuse a reviewed exterior only. Never inherit other facts.
 function cover72(p,s){
  const h=valid(p,s),m=h?.cover72;
  if(!m||!m.name||Profile69.normalized(p.n)!==m.name)return;
  if(m.q&&[p.tags?.wikidata,s.r?.tags?.wikidata].some(q=>q&&q!==m.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)>35)return;
  return m
 }
 function cover73(p,s){
  // A rejected Wikidata entity has no authority over an independently
  // reviewed local image. Keep all entity-derived details quarantined.
  let h=valid(p,s);
  const r=s?.r;
  if(!h&&r?.entityMismatch73&&r.mismatch&&s.hint?.cover73?.record===key(p)&&
     (!r.tags?.name||photoTools.core(r.tags.name)===photoTools.core(p.n))&&
     (!p.tags?.wikidata||!r.tags?.wikidata||p.tags.wikidata===r.tags.wikidata))
   h=valid(p,{...s,r:{...r,mismatch:false}});
  const m=h?.cover73;
  if(!m||m.record!==key(p)||!m.name||photoTools.core(p.n)!==m.name)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)>32)return;
  return m
 }
 function source72(p,s){
  const h=valid(p,s);
  const live=s?.r?.ke69;
  if(live?.gallery72&&s.auto&&!s.r.mismatch&&Live67.eligible(p)&&
    !['private','no'].includes(s.r.tags?.access)&&live.qid===s.r.tags?.wikidata&&live.ref===s.r.keId69&&
    (!p.tags?.wikidata||p.tags.wikidata===live.qid)&&
    Math.hypot((p.lat-live.lat)*111200,(p.lng-live.lng)*84000)<=55&&
    /^https:\/\/kulturenvanteri\.com\/asset\/[a-z0-9-]+\/?$/.test(live.url))return live.url.replace(/\/$/,'');
  if(!h?.source72||!/^[a-z0-9-]{1,160}$/.test(h.source72)||!h.q||!h.k)return;
  if(s.r?.keId69&&s.r.keId69!==h.k)return;
  return 'https://kulturenvanteri.com/asset/'+h.source72
 }
 function directory81(p,s){
  const h=valid(p,s),m=h?.directory81;
  if(!m||m.record!==key(p)||!m.name||!h.guideName73||h.guideName73!==photoTools.core(p.n))return;
  if(s.r?.tags?.name&&h.guideName73!==photoTools.core(s.r.tags.name))return;
  if(m.q&&[h.q,p.tags?.wikidata,s.r?.tags?.wikidata].some(q=>q&&q!==m.q))return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=25)return m
 }
 function profile81(p,s){
  const h=valid(p,s),m=h?.profile81;
  if(!m||!m.q||m.q!==h.q||!m.name||m.name!==photoTools.core(p.n)||!Number.isSafeInteger(m.id)||m.id<1)return;
  if(s.r?.tags?.name&&photoTools.core(s.r.tags.name)!==m.name)return;
  return m
 }
 function credit(surface='about'){
  const [title,copy,action]=({
   tr:['Geliştiren','Kur’an’daki kelimelerin köklerini ve anlamlarını Güzin Göksu’nun yazılarıyla keşfedin.','Yazıları oku'],
   de:['Entwicklung','Güzin Göksu über Wortwurzeln und Bedeutungen im Koran.','Beiträge lesen'],
   fr:['Développement','Güzin Göksu explore les racines et le sens des mots du Coran.','Lire les articles'],
   ko:['개발자','Güzin Göksu의 글로 꾸란 속 단어의 어원과 의미를 살펴보세요.','글 읽기'],
   'zh-Hans':['开发者','阅读 Güzin Göksu 的文章，探索《古兰经》中的词根与词义。','阅读文章'],
   'zh-Hant':['開發者','閱讀 Güzin Göksu 的文章，探索《古蘭經》中的詞根與詞義。','閱讀文章']
  })[Locale52.current]||['Developed by','Explore the roots and meanings of Quranic words with Güzin Göksu.','Read articles'];
  return `<div class="creator70"><img src="qible.svg?v=71" width="34" height="34" alt=""><div><small>${title}</small><strong>Güzin Göksu</strong></div></div>
    <a class="roots134" href="https://guzingoksu.com/?utm_source=qible&amp;utm_medium=referral&amp;utm_campaign=koklere_donus&amp;utm_content=${surface}" data-editorial79="${surface}" rel="noopener noreferrer" target="_blank">
      <strong lang="tr">Köklere Dönüş</strong><span>${copy}</span><b>${action} <i aria-hidden="true">↗</i></b>
    </a>`
 }
 async function photo101(p,record){
  const o=(await fetchIndex('photos101.json'))[key(p)];
  return o&&o.q===record.q&&Live67.permitted(dbKey(p),o,'exterior')&&Evidence9.photo(o.img)?o:null
 }
 async function photos102(){
  const {hashes}=await fetchIndex('facades102.json');
  return Array.isArray(hashes)?new Set(hashes):null
 }
 return {photos102,photo101,local91,national,load,valid,directory81,profile81,credit,cover72,cover73,source72}
})();
if(typeof module==='object')module.exports=Fast70;

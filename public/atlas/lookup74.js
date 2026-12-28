// Public photo links never become pixels or evidence. Search uses the selected
// building and its locality, never the visitor's position.
const Lookup74=(()=>{
 const M=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 const key=p=>p.type[0]+p.id;
 function record(p,s){
  const h=Fast70.valid(p,s),g=h?.gallery74;
  if(!g||g.key!==key(p)||!g.name||g.name!==M.core(p.n)||
     s.r?.tags?.name&&g.name!==M.core(s.r.tags.name)||
     M.distance(p,{lat:g.lat,lon:g.lng})>28||
     !/^https:\/\/yandex\.com\.tr\/maps\/org\/[a-z0-9_-]+\/\d{5,16}\/gallery\/$/.test(g.url))return;
  return g
 }
 function preview(){return undefined}
 function page(p,s){
  if(s?.auto&&!s.r?.mismatch&&Live67.eligible(p)&&!['private','no'].includes(s.r?.tags?.access)){
   const pin=Profile69.known(p);
   if(pin?.gallery)return pin.gallery;
   const ref=typeof Local71==='undefined'?null:Local71.match(p);
   if(ref&&!s.r?.tags?.wikidata)return ref.url+'gallery/'
  }
  const direct=record(p,s);
  if(direct)return direct.url;
  const h=Fast70.valid(p,s),k=h?.heritage74;
  if(k&&k.key===key(p)&&k.name===M.core(p.n)&&h.q&&h.k&&(!s.r?.keId69||s.r.keId69===h.k)&&/^[a-z0-9-]{1,160}$/.test(k.slug))
   return 'https://kulturenvanteri.com/asset/'+k.slug;
  return Fast70.source72(p,s)
 }
 function search(p,r){
  if(!Live67.eligible(p)||!p.n||!M.core(p.n)||r?.mismatch||['private','no'].includes(r?.tags?.access)||/^(unnamed|isimsiz|unknown)\b/i.test(p.n))return;
  const place=typeof Turkey20==='undefined'?null:Turkey20.region70(p);
  const area=place?.area||[p.tags?.['addr:city']||p.d,p.tags?.['addr:district']];
  const fields=[p.n,area[1],area[0],p.cc].filter(v=>typeof v==='string'&&v.trim());
  const query=[...new Set(fields)].join(' ').slice(0,180);
  return {query,google:'https://www.google.com/maps/search/?api=1&query='+encodeURIComponent(query),
   yandex:'https://yandex.com.tr/maps/?ll='+p.lng.toFixed(6)+'%2C'+p.lat.toFixed(6)+'&z=17&text='+encodeURIComponent(query)}
 }
 return {record,preview,page,search}
})();
if(typeof module==='object')module.exports=Lookup74;

// Only fetch on selection. Cache compact metadata, never photo bytes or directions.
const Fast70=(()=>{
 let request;
 const key=p=>p.type[0]+p.id;
 function valid(p,s){
  const h=s?.hint,r=s?.r;
  if(!s?.auto||!h||r?.mismatch||!Live67.eligible(p)||['no','private'].includes(r?.tags?.access))return;
  if(h.q&&[p.tags?.wikidata,r?.tags?.wikidata].some(q=>q&&h.q!==q))return;
  if(h.match&&Profile69.normalized(p.n)!==h.match)return;
  if(Math.hypot((p.lat-h.y/1e6)*111200,(p.lng-h.x/1e6)*84000)<=45)return h
 }
 async function load(p){
  if(!Live67.eligible(p)||p.lat<40.75||p.lat>41.65||p.lng<27.8||p.lng>30.1)return;
  request??=fetch('istanbul70.json',{signal:AbortSignal.timeout(5500)}).then(r=>{
   if(!r.ok)throw Error('unavailable');
   return r.json()
  }).catch(()=>{request=null;return {}});
  return (await request)[key(p)]
 }
 function credit(){
  const title=({tr:'Geliştiren',de:'Entwicklung',fr:'Développement','zh-Hans':'开发者','zh-Hant':'開發者'})[Locale52.current]||'Developed by';
  return '<a class="creator70" href="https://www.guzingoksu.com" rel="noopener noreferrer" target="_blank"><img src="qible.svg?v=70" width="34" height="34" alt=""><span><small>'+title+'</small><strong>Güzin Göksu</strong></span><span>guzingoksu.com ↗</span></a>'
 }
 return {load,valid,credit}
})();
if(typeof module==='object')module.exports=Fast70;

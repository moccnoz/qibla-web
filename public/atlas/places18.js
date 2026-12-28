// OSM evidence is a location candidate. A building tag alone does not prove current use.
const Places18=(()=>{
 const fold=s=>String(s||'').toLowerCase().normalize('NFD').replace(/[\u0300-\u036f\u064b-\u065f\u0670\u0640]/g,'').replace(/ı/g,'i').replace(/[أإآ]/g,'ا').replace(/ى/g,'ي').replace(/[^\p{L}\p{M}\p{N}]+/gu,' ').trim();
 const words=/^(?:cami|camii|camisi|camiler|mescit|mescid|mescidi|mescitler|masjid|mesjid|masjed|musalla|musollah|mussalla|musola|mushola|musola|musholla|musallah|mushalla|surau|mosques?|mosquees?|moschee|moschea|mezquita|moskee|mesquita|moske|meczet|dzamija|dzamisi|джамия|мечеть|جامع|الجامع|مسجد|المسجد|مصلي|المصلي|মসজিদ|मस्जिद|มัสยิด|清真寺)$/u;
 const named=s=>fold(s).split(' ').some(x=>words.test(x))||/清真寺|salle de priere|islamic (?:centre|center)|muslim prayer (?:room|hall)/.test(fold(s));
 const names=t=>Object.entries(t||{}).filter(([k])=>/^(?:(?:official_|alt_|local_|short_|loc_)?name)(?::|$)/.test(k)).map(([,s])=>s);
 const key=o=>o.type+':'+o.id;
 function kind(t={}){
  const faith=fold(t.religion),a=t.amenity||'',n=fold(names(t).join(' '));
  if(t['tower:type']==='minaret'||t.disused==='yes'||t.demolished==='yes'||t.highway||t.shop||t.leisure||t.landuse==='cemetery'||['tomb','memorial','ruins'].includes(t.historic)||['minaret','ruins','construction','tomb'].includes(t.building)||t.tourism==='museum')return '';
  if(faith&&!/^(muslim|islam|islamic|sunni|shia)$/.test(faith))return '';
  if(a&&!['mosque','musalla','prayer_room','place_of_worship','community_centre'].includes(a))return '';
  if(/\b(yapim asamasinda|insaat halinde|under construction)\b/.test(n))return '';
  const explicit=t.building==='mosque'||t['building:use']==='mosque'||a==='mosque'||a==='musalla'||['mosque','musalla'].includes(t.place_of_worship)||t.worship==='mosque';
  const worship=['place_of_worship','prayer_room'].includes(a);
  if(worship&&faith)return 'worship';
  if(explicit)return 'structure';
  if(!named(n)||/\b(sokagi|caddesi|sokak|otoparki|cesmesi|tur(besi|be)|kuran kursu|mezarligi|minaresi|parki|vakfi|dura[gğ]i|bus stop|parking|cemetery|street|road|school|toilets|ruines|graveyard|tomb|museum|hotel|park|station|school)\b/.test(n))return '';
  if(worship||faith)return 'name';
  return ''
 }
 function query(p,r){
  if(!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||Math.abs(p.lat)>85.05||Math.abs(p.lng)>180||!Number.isFinite(r)||r<1||r>25000)throw Error('area');
  const y=r/110000,x=y/Math.cos(p.lat*Math.PI/180);
  const a=Math.abs(p.lng)+x>180?'(around:'+Math.round(r)+','+p.lat+','+p.lng+')':'('+[p.lat-y,p.lng-x,p.lat+y,p.lng+x].map(n=>n.toFixed(6)).join(',')+')';
  const filters=['["building"="mosque"]','["building:use"="mosque"]','["amenity"~"^(place_of_worship|prayer_room|mosque|musalla)$"]','["place_of_worship"~"^(mosque|musalla)$"]','["worship"="mosque"]','["religion"~"^(muslim|islam|islamic|sunni|shia)$",i]'];
  return '('+filters.map(f=>'nwr'+f+a+';').join('')+');'
 }
 function valid(o){
  const c=o?.center||o;
  return !!o&&['node','way','relation'].includes(o.type)&&Number.isSafeInteger(o.id)&&o.id>0&&Number.isFinite(c.lat)&&Math.abs(c.lat)<=85.05&&Number.isFinite(c.lon)&&Math.abs(c.lon)<=180&&!!kind(o.tags)
 }
 function clean(rows){
  const m=new Map();
  for(const o of rows)if(valid(o))m.set(key(o),o);
  return [...m.values()]
 }
 const label=t=>t['name:tr']||t.name||t['name:en']||names(t)[0]||'';
 const compact=o=>{
  const tags={};
  for(const [k,v] of Object.entries(o.tags||{}))if(/^(name(:.+)?|alt_name|short_name|loc_name|official_name|building|building:use|amenity|place_of_worship|worship|religion|wikidata|access|addr:(city|district|suburb|neighbourhood|street))$/.test(k)&&typeof v==='string')tags[k]=v.slice(0,240);
  const c=o.center||o;
  return {type:o.type,id:o.id,lat:+c.lat.toFixed(7),lon:+c.lon.toFixed(7),tags}
 };
 function fast(p,r){
  query(p,r);
  const a='(around:'+Math.round(r)+','+p.lat+','+p.lng+')';
  return '[out:json][timeout:30];(nwr["building"="mosque"]'+a+';nwr["amenity"="place_of_worship"]["religion"="muslim"]'+a+';);out center;'
 }
 function within(p,o,r){
  const c=o.center||o,u=Math.PI/180,h=Math.sin((c.lat-p.lat)*u/2)**2+Math.cos(c.lat*u)*Math.cos(p.lat*u)*Math.sin((c.lon-p.lng)*u/2)**2;
  return 12742017.6*Math.asin(Math.sqrt(Math.min(1,h)))<=r
 }
 return {fast,within,fold,words,named,key,kind,names,query,valid,clean,label,compact}
})();
if(typeof module==='object')module.exports=Places18;

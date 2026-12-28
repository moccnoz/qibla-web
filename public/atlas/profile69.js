// Public profiles use source links and freely licensed images.
const Profile69=(()=>{
 const places=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const inventory='https://kulturenvanteri.com/asset/cubuklu-merkez-halil-aga-cami';
 const pins={
  'way:689588138':{
   lat:41.1067756,lng:29.0821493,qid:'Q127418205',district:'Beykoz',neighborhood:'Çubuklu',
   address:'Mektep Sokak No. 8',alias:'Çubuklu Merkez Halil Ağa Camii',culture:'Osmanlı',
   links:[[inventory,'Kültür Envanteri'],['https://camiler.org/istanbul/beykoz/cubuklu-halilaga-cami','Camiler.org']],

  },
  'way:397794442':{
   lat:41.121786,lng:29.069190,district:'Sarıyer',neighborhood:'Yeniköy',address:'Dirhem Sokak No. 1',
   alias:'Yeniköy Çarşı Merkez Cami',
   gallery:'https://yandex.com.tr/maps/org/yenikoy_carsi_merkez_cami/44109883562/gallery/',
   links:[['https://yandex.com.tr/maps/org/yenikoy_carsi_merkez_cami/44109883562/','Yandex Maps'],['https://www.menu-tr.com/istanbul/sariyer/cami/yenikoy-carsi-merkez-camii','Menu-TR']],

  }
 };
 function known(p){
  const o=pins[p.type+':'+p.id];
  if(!o||p.city||['private','no'].includes(p.tags?.access)||o.qid&&p.tags?.wikidata&&p.tags.wikidata!==o.qid)return;
  if(Math.hypot((p.lat-o.lat)*111200,(p.lng-o.lng)*84000)<=32)return o
 }
 function preview(){return undefined}
 function position(o){
  const m=o.meta||crops19[o.img];
  if(!m)return '50% 50%';
  const {x,y}=Framing19.fit(m,2.05);return (100*x).toFixed(1)+'% '+(100*y).toFixed(1)+'%'
 }
 const credit=o=>o?.provider69?'<span class="by69">'+esc(o.by)+' · '+esc(o.provider69)+'</span>':'';
 function sources(p,r){
  const a=known(p),links=[...(a?.links||[])];
  if(r?.ke69&&!links.some(([u])=>u===r.ke69.url))links.push([r.ke69.url,'Kültür Envanteri']);
  else if(r?.keId69&&!a?.culture&&!r.ke69)links.push(['https://kulturenvanteri.com/?p='+r.keId69,'Kültür Envanteri']);
  if(r?.flickr69&&p.photos?.[0]?.img===r.flickr69.img)links.push([r.flickr69.url,'Openverse · Flickr']);
  if(a?.gallery)links.push([a.gallery,T('İç mekan fotoğrafları · Yandex','Interior photos · Yandex')]);
  const find74=Lookup74.search(p,r);
  if(find74&&!p.photos?.length){
   if(!a?.gallery)links.push([find74.yandex,'Yandex Maps']);
   links.push([find74.google,'Google Maps'])
  }
  const anchors=links.map(([url,name])=>link(url,esc(name)+' ↗')).join('');
  const rights=(r?.ke69||a?.culture)?link('https://creativecommons.org/licenses/by-sa/4.0/','KE · CC BY-SA 4.0'):'';
  const title=find74?.query||'';
  const q=encodeURIComponent(title);
  const external=find74&&!p.photos?.length?
   '<div class="refs69"><b>'+T('Görsel ara','Find photos')+'</b>'+
   link('https://www.google.com/search?tbm=isch&q='+q,'Google ↗')+
   link('https://yandex.com.tr/gorsel/search?text='+q,'Yandex ↗')+
   link('https://www.google.com/search?tbm=isch&q=site%3Ainstagram.com%20'+q,'Instagram ↗')+'</div>':'';
  return (anchors?'<div class="refs69">'+anchors+rights+'</div>':'')+external
 }
 // Local punctuation and generic religious suffixes cannot distinguish sites.
 function normalized(name){
  return places.fold(name||'').split(' ').filter(w=>!['camii','cami','camisi','mosque','mosquee','mescit','mescidi','masjid','moschee'].includes(w)).join(' ')
 }
 function nearby(m,entities,wdValues){
  const names=new Set(m.aliases.map(normalized).filter(x=>x.length>=4&&!/^(merkez|yeni|central|grand|isimsiz|unknown|unnamed)$/.test(x)));
  const hits=Object.values(entities||{}).filter(e=>{
   const pt=wdValues(e,'P625')[0];
   if(!pt||!Number.isFinite(pt.latitude)||!Number.isFinite(pt.longitude))return false;
   if(Math.hypot(pt.latitude-m.lat,(pt.longitude-m.lng)*Math.cos(m.lat*Math.PI/180))*111200>50)return false;
   if(!wdValues(e,'P31').some(t=>['Q32815'].includes(t.id)))return false;
   const ids=wdValues(e,'P10689');
   if(m.key.startsWith('way:')&&ids.length)return ids.some(v=>'way:'+v===m.key);
   return [...Object.values(e.labels||{}),...Object.values(e.aliases||{}).flat()].some(a=>names.has(normalized(a.value)))
  });
  return hits.length===1?hits[0]:null
 }
 // Require the same uncommon name and a matching city tag before showing a
 // Flickr candidate. Plain name matches stay as profile links only.
 function flickr(v,m){
  const title=places.fold(v.title||''),city=places.fold(m.city||'');
  if(!m.city||city.length<4||!v.tags?.some(x=>places.fold(x.name||'')===city)||normalized(title).length<6||!m.aliases.some(n=>places.fold(n)===title))return;
  if(!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee/.test(title)||/interior|inside|salon|mihrap|mihrab|carpet|detail|avlu|ic mekan/.test(title))return;
  if(!/^https:\/\/live\.staticflickr\.com\/\d+\/\d+_[\w-]+\.jpe?g$/i.test(v.url)||!/^https:\/\/creativecommons\.org\/(licenses\/by(-sa)?|publicdomain\/zero)\/[1-4]\.0\/?$/.test(v.license_url))return;
  if(!Number.isInteger(v.width)||!Number.isInteger(v.height)||v.width<640||v.height<380||v.width/v.height<1||v.width/v.height>2.6)return;
  return {provider69:'Openverse · Flickr',by:String(v.creator).slice(0,80),license:v.license.toUpperCase()+' '+v.license_version,link:v.license_url,
   title:String(v.title).slice(0,120),img:v.url,url:v.foreign_landing_url,meta:{x:.5,y:.48,w:v.width,h:v.height,quality:.65},facade65:true,candidate69:true}
 }
 return {known,preview,position,credit,sources,normalized,nearby,flickr}
})();
if(typeof module==='object')module.exports=Profile69;

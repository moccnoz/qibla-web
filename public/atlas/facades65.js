// Individually inspected Commons originals. Display crops only.
const Facades65=(()=>{
 const items={
 "way:498861735": {
  "qid": "Q176380",
  "lat": 41.047289,
  "lng": 29.026769,
  "by": "A.Savin",
  "license": "FAL",
  "link": "https://artlibre.org/licence/lal/en",
  "url": "https://commons.wikimedia.org/wiki/File:Istanbul_asv2020-02_img61_Ortak%C3%B6y_Mosque.jpg",
  "img": "https://thumb.wikimedia.org/wikipedia/commons/thumb/2/23/Istanbul_asv2020-02_img61_Ortak%C3%B6y_Mosque.jpg/960px-Istanbul_asv2020-02_img61_Ortak%C3%B6y_Mosque.jpg",
  "title": "Istanbul asv2020-02 img61 Ortaköy Mosque.jpg",
  "meta": {
   "w": 960,
   "h": 1152,
   "x": 0.61,
   "y": 0.57,
   "quality": 1
  }
 },
 "way:498861770": {
  "qid": "Q2719794",
  "lat": 41.04536,
  "lng": 29.016911,
  "by": "R Prazeres",
  "license": "CC BY-SA 4.0",
  "link": "https://creativecommons.org/licenses/by-sa/4.0",
  "url": "https://commons.wikimedia.org/wiki/File:Kucuk_Mecidiye_Mosque_DSCF5414.jpg",
  "img": "https://thumb.wikimedia.org/wikipedia/commons/thumb/2/23/Kucuk_Mecidiye_Mosque_DSCF5414.jpg/960px-Kucuk_Mecidiye_Mosque_DSCF5414.jpg",
  "title": "Kucuk Mecidiye Mosque DSCF5414.jpg",
  "meta": {
   "w": 960,
   "h": 720,
   "x": 0.51,
   "y": 0.51,
   "quality": 1
  }
 },
 "relation:7328116": {
  "qid": "Q590900",
  "lat": 41.010087,
  "lng": 28.956667,
  "by": "A.Savin",
  "license": "FAL",
  "link": "https://artlibre.org/licence/lal/en",
  "url": "https://commons.wikimedia.org/wiki/File:Istanbul_asv2020-02_img06_Laleli_Mosque.jpg",
  "img": "https://thumb.wikimedia.org/wikipedia/commons/thumb/6/63/Istanbul_asv2020-02_img06_Laleli_Mosque.jpg/960px-Istanbul_asv2020-02_img06_Laleli_Mosque.jpg",
  "title": "Istanbul asv2020-02 img06 Laleli Mosque.jpg",
  "meta": {
   "w": 960,
   "h": 800,
   "x": 0.61,
   "y": 0.63,
   "quality": 1
  }
 },
 "relation:18161438": {
  "qid": "Q1430090",
  "lat": 41.010338,
  "lng": 28.970389,
  "by": "Dmitry A. Mottl",
  "license": "CC BY-SA 4.0",
  "link": "https://creativecommons.org/licenses/by-sa/4.0",
  "url": "https://commons.wikimedia.org/wiki/File:Nuruosmaniye_Camii.jpg",
  "img": "https://thumb.wikimedia.org/wikipedia/commons/thumb/7/74/Nuruosmaniye_Camii.jpg/960px-Nuruosmaniye_Camii.jpg",
  "title": "Nuruosmaniye Camii.jpg",
  "meta": {
   "w": 960,
   "h": 640,
   "x": 0.5,
   "y": 0.55,
   "quality": 1
  }
 },
 "way:237833983": {
  "qid": "Q1572431",
  "lat": 41.025896,
  "lng": 29.011357,
  "by": "A.Savin",
  "license": "FAL",
  "link": "https://artlibre.org/licence/lal/en",
  "url": "https://commons.wikimedia.org/wiki/File:Istanbul_asv2020-02_img54_%C5%9Eemsi_Pa%C5%9Fa_Mosque.jpg",
  "img": "https://thumb.wikimedia.org/wikipedia/commons/thumb/3/38/Istanbul_asv2020-02_img54_%C5%9Eemsi_Pa%C5%9Fa_Mosque.jpg/960px-Istanbul_asv2020-02_img54_%C5%9Eemsi_Pa%C5%9Fa_Mosque.jpg",
  "title": "Istanbul asv2020-02 img54 Şemsi Paşa Mosque.jpg",
  "meta": {
   "w": 960,
   "h": 1200,
   "x": 0.45,
   "y": 0.43,
   "quality": 1
  }
 }
};
 function lookup(p){
  const o=items[p.type+':'+p.id];
  if(!o||p.city||p.tags?.['tower:type']==='minaret'||p.tags?.wikidata&&p.tags.wikidata!==o.qid)return;
  if(!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||Math.hypot((p.lat-o.lat)*111195,(p.lng-o.lng)*83900)>45)return;
  return o
 }
 function attach(p){
  if(p.photos?.length)return;
  const o=lookup(p);
  if(!o)return;
  crops19[o.img]=o.meta;
  (p.photos??=[]).push({...o,file:'File:'+o.title,facade65:true})
 }
 function pending(p){
  const o=lookup(p);
  if(!o)return '';
  return '<a class="pending65" href="'+esc(o.url)+'" target="_blank" rel="noopener noreferrer"><img referrerpolicy="no-referrer" alt="'+esc(Locale52.label(p))+'" src="'+esc(o.img)+'" style="object-position:50% '+(100*o.meta.y)+'%"><span>'+esc(o.by)+' · '+esc(o.license)+' ↗</span></a>'
 }
 return {lookup,attach,pending}
})();
if(typeof module==='object')module.exports=Facades65;

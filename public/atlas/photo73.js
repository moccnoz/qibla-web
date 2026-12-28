// Shared by the bounded survey and interactive lookup. No direction inference.
const Photo73=(()=>{
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const fold=s=>P.fold(s||'');
 const mosque=/\b(?:cami[i]?|camisi|mosques?|moschee|mosquee|mesci[td]i?|masjid|musalla)\b|مسجد|清真寺/;
 const detail=/\b(?:interior|inside|inneres|interno|innenansicht|innenraum|interieur|ic|ici|icinden|cemetery|mezar\w*|hazire\w*|sadirvan\w*|cesme\w*|gate|door|kapi\w*|ablution|abdest|carpet|sign|plaque|map|vitray|kitabe\w*|minaret\w*|minare\w*|turbesi|dome|kubbe\w*|tile|window|view from|fountain|courtyard|mihrap|mihrab|tomb|plan|aerial|sketch|entrance|panorama|museum|detay|detail|clock|ceiling|wall|inscription|prayer|tavan|kalemisi|avlu\w*|sokak|vakfiye|street|grave|banyosu|muvakkithane\w*|restoration|construction|cizim|tramvay|mezarligi)\b/;
 const weak=new Set('the der die das la de of al el central grand merkez buyuk yeni old yeni sehit sultan fatih ulu eski bey ana carsı carsi isimsiz unknown unnamed mosque turkiye istanbul turkey hazreti hz mahalle mahallesi pasa hoca haci aga mevkii koy koyu'.split(' '));
 function terms(s){
  return fold(s).replace(/\b(pasha|pascha)\b/g,'pasa').replace(/\bmehmed\b/g,'mehmet').replace(/\bahmed\b/g,'ahmet')
   .replace(/\b(?:mosques?|camii?|camisi|moschee|mesci[td]i?|masjid|mosquee|musalla|mahallesi|serifi|merkez|m[.]?h|the|of)\b/g,' ')
   .split(/ +/).filter(Boolean)
 }
 const core=s=>terms(s).join('');
 function distinctive(n){return n.some(t=>!weak.has(t)&&t.length>=4&&!/^\d+$/.test(t))}
 function identity(name,title){
  const a=terms(name),b=terms(title);
  if(!distinctive(a)||!a.length)return 0;
  if(a.join('')===b.join(''))return 4;
  // Permit joined or separated words, never a partial match inside another name.
  for(let i=0;i<b.length;i++){
   let word='';
   for(let j=i;j<Math.min(i+a.length+3,b.length);j++){
    word+=b[j];if(word===a.join(''))return 3
   }
  }
  const tokens=a.filter(t=>!weak.has(t)&&t.length>=4);
  return tokens.length>=2&&tokens.every(t=>b.includes(t))?1:0
 }
 function distance(p,g){
  if(!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||!Number.isFinite(g?.lat)||!Number.isFinite(g.lon))return Infinity;
  return 111200*Math.hypot(p.lat-g.lat,(p.lng-g.lon)*Math.cos(p.lat*Math.PI/180))
 }
 function score(m,page,review=false){
  if(page.ns!==6||!/^File:.{1,215}\.(?:jpeg|jpg|png|webp)$/i.test(page.title))return 0;
  const title=fold(page.title.replace(/^File:|\.[^.]+$/g,''));
  if(!mosque.test(title)||detail.test(title))return 0;
  const d=distance(m,page.coordinates?.[0]);
  if(d>(review?145:85))return 0;
  // Preserve qualifiers that separate two nearby places sharing a district name.
  if(!review){
   const qualifiers=/\b(?:eski|yeni|kucuk|buyuk|merkez|carsi)\b/g;
   const a=fold(m.name).match(qualifiers)||[],b=title.match(qualifiers)||[];
   if(b.some(t=>!a.includes(t))||a.some(t=>t!=='merkez'&&!b.includes(t)))return 0
  }
  const level=Math.max(0,...[m.name,...(m.aliases||[])].filter(n=>typeof n==='string'&&n.length<=110).map(n=>identity(n,title)));
  if(!level||level<3&&(!review||d>50))return 0;
  return level*20+Math.max(0,24-d*.28)+(/\b(?:exterior|facade|dis cephe|disaridan)\b/.test(title)?7:0)
 }
 function rank(m,page,convert,review=false){
  const s=score(m,page,review);if(!s)return;
  const o=convert(m,page,'exterior');
  if(o?.kind!=='exterior')return;
  const ratio=o.meta.w/o.meta.h;
  return {value:{...o,candidate69:true},score:s-10*Math.abs(Math.log(ratio/1.8))+Math.min(o.meta.w,1600)/400}
 }
 return {score,identity,core,distance,rank}
})();
if(typeof module==='object')module.exports=Photo73;

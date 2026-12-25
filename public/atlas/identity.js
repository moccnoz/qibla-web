const domains=['youtube.com','instagram.com','tiktok.com','x.com','twitter.com','yelp.com','flickr.com'];
function canonical(src){
 try{
  const u=new URL(src);if(u.protocol!=='https:'||u.username||u.password)return '';
  const h=u.hostname.toLowerCase().replace(/^(m|www|mobile)\./,'').replace(/^twitter\.com$/,'x.com');
  if(h==='youtu.be'||h==='youtube.com'){
   const id=h==='youtu.be'?u.pathname.split('/')[1]:u.searchParams.get('v')||u.pathname.match(/^\/(?:shorts|live|embed)\/([\w-]+)/)?.[1];
   return /^[\w-]{11}$/.test(id)?'https://www.youtube.com/watch?v='+id:''
  }
  if(h==='x.com'){const id=u.pathname.match(/\/status\/(\d+)/)?.[1];return id?'https://x.com/i/status/'+id:''}
  if(h==='instagram.com'&&!/\/(p|reel|tv)\/[\w-]+/.test(u.pathname))return '';
  if(h==='tiktok.com'&&!/\/(?:video|photo)\/\d+/.test(u.pathname))return '';
  if(h==='yelp.com'&&!/^\/biz(?:_photos)?\//.test(u.pathname))return '';
  u.hash='';if(domains.includes(h)){u.search='';u.hostname='www.'+h}
  for(const k of [...u.searchParams.keys()])if(/^(utm_|fbclid|gclid|igsh|si$)/.test(k))u.searchParams.delete(k);
  return u.href.replace(/\/$/,'')
 }catch{return ''}
}
function dateOf(value){
 const s=String(value||'').trim();
 const iso=s.match(/\b(\d{4})[-:](\d{2})[-:](\d{2})/);
 const en=s.match(/\b(\d{1,2}) (January|February|March|April|May|June|July|August|September|October|November|December) (\d{4})\b/i);
 if(!iso&&!en)return '';
 const d=iso?iso.slice(1).join('-'):en[3]+'-'+String(1+'jan feb mar apr may jun jul aug sep oct nov dec'.split(' ').indexOf(en[2].slice(0,3).toLowerCase())).padStart(2,'0')+'-'+en[1].padStart(2,'0');
 return Number.isFinite(Date.parse(d))&&new Date(d).toISOString().slice(0,10)===d?d:''
}
function keep(m,a){
 const folded=s=>String(s).toLocaleLowerCase('tr').replaceAll('ı','i').normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[أإآ]/g,'ا').replace(/[^\p{L}\p{N}]/gu,'');
 const t=folded(a.title+' '+(typeof a.description==='string'?a.description:''));
 if(a.dateHint&&typeof a.dateHint!=='string'||a.published&&typeof a.published!=='string')return false;
 if(a.provider==='manual')return true;
 if(/turbe|tilework|ceiling|tavan|panorama|fisheye|minaret|avlu|courtyard|exterior|aerial|dome|kubbe|disgorunum|مئذنة|قبة|خارجية/.test(t))return false;
 if(['commons','nearby'].includes(a.provider)&&!/prayer|interior|mihrab|inside|mihrap|icmekan|hali|carpet|saf|musalla|camiiici|محراب|سجاد|مصلى|داخلي|منالداخل/.test(t))return false;
 const captured=dateOf(a.dateHint),published=dateOf(a.published);
 const today=new Date().toISOString().slice(0,10);
 if(captured>today||published>today||a.published&&!published||a.dateHint&&!captured&&/^\d{4}[-:]\d{2}[-:]\d{2}/.test(a.dateHint))return false;
 const year=String(a.dateHint||'').match(/\b(?:19|20)\d\d\b/)?.[0];
 const evidence=captured||year||published;
 if(captured&&published&&published<captured)return false;
 if(captured&&/\bin (19|20)\d\d\b/i.test(a.title)&&!a.title.includes(captured.slice(0,4)))return false;
 if(m[0]===2&&(/ayasofya|hagiasophia/.test(t)||evidence&&evidence<'2023-04-20'))return false;
 if(m[0]===3&&(/littlehagiasophia|kucukayasofya/.test(t)||evidence&&evidence<'2020-07-24'))return false;
 if([2,3].includes(m[0])&&['commons','nearby'].includes(a.provider)&&!captured)return false;
 const words=({1:['suleymaniye','suleiman'],2:['sultanahmet','sultanahmed','bluemosque'],3:['hagiasophia','ayasofya','ayasofia'],7:['sehzade','shehzade','shehzadi','shehzadeh']})[m[0]]||[m[2],m[3]].filter(Boolean).map(v=>v.split(/\s+/).map(folded).filter(x=>x&&!/^(mosque|masjid|camii?|mescidi|جامع|مسجد|the|of|al|grand|central|merkez|ismi|isimsiz|unnamed|ulu)$/.test(x)).join(''));
 return words.some(w=>w.length>=3&&t.includes(w))
}

const Evidence9=(()=>{
 const sites=[
 [1,'relation:1564032','Süleymaniye Camii','Suleymaniye Mosque',41.016227,28.963952,'the Süleymaniye Mosque'],
 [2,'relation:18055570','Sultanahmet Camii','Blue Mosque',41.005383,28.976853,'Sultan Ahmed I Mosque'],
 [3,'way:109862851','Ayasofya Camii','Hagia Sophia',41.008516,28.979992,'Hagia Sophia'],
 [7,'relation:7656706','Şehzade Camii','Sehzade Mosque',41.013835,28.957161,'the Şehzade Mosque'],
 [9,'way:137519649','Molla Zeyrek Camii','Zeyrek Mosque',41.019708,28.957198,'Zeyrek Mosque'],
 [10,'relation:7328116','Laleli Camii','Laleli Mosque',41.010087,28.956667,'Laleli Mosque (Istanbul)'],
 [11,'way:175518494','Rüstem Paşa Camii','Rüstem Pasha Mosque',41.017664,28.9687,'Rüstem Pasha Mosque'],
 [12,'relation:18161438','Nuruosmaniye Camii','Nuruosmaniye Mosque',41.010338,28.970389,'Nuruosmaniye Mosque']
 ];
 const methods=['name','near','category'];
 const photo=u=>/^https:\/\/(thumb|upload)\.wikimedia\.org\/wikipedia\/commons\/thumb\/[a-f0-9]\/[a-f0-9]{2}\/[^/?#"'<>\\]+\/[^/?#"'<>\\]+\.(jpe?g|png|webp)$/i.test(u);
 // Retry once on the other Commons image host, keeping the same file and size.
 const alternate75=u=>photo(u)?u.replace(/^https:\/\/(thumb|upload)\./i,(_,host)=>'https://'+(host.toLowerCase()==='thumb'?'upload':'thumb')+'.'):null;
 const credit=u=>/^https:\/\/creativecommons\.org\/(licenses|publicdomain)\/[a-z0-9./-]+$/i.test(u);
 const text=s=>String(s||'').replace(/<[^>]*>/g,' ').replace(/\s+/g,' ').trim().slice(0,200);
 const fold=s=>s.toLowerCase().replaceAll('ı','i').normalize('NFD').replace(/[\u0300-\u036f]/g,'');
 function accept(site,row,api){
  if(!site||!row||row.key!==site[1]||!methods.includes(row.method)||!photo(row.img)||!/^https:\/\/commons\.wikimedia\.org\/wiki\/File:[^?#"<>\\]+$/.test(row.url)||!/^[\da-f]{40}$/i.test(row.hash))return null;
  const title=text(row.title),description=text(row.description),license=text(row.license),date=api.dateOf(row.date);
  if(!/^(CC BY(-SA)? [1-4]\.0|CC0( 1.0)?|Public domain)$/i.test(license)||!title||!row.by||row.date&&!date)return null;
  if(!api.keep(site,{title,description,dateHint:date,provider:'commons'}))return null;
  const words=fold(title+' '+description);
  if(/window|vitray|chandelier|calligraph|lamp|detail of|stained glass|sarcophag|museum|tomb|mausoleum|avize/.test(words))return null;
  const floor=/\b(hal[iı]\w*|carpets?|rugs?|prayer rows?|saflar|seccade|floor)\b|سجاد/.test(words);
  const front=/mihra[bcıp]|mihrab|minbar|mimbar|qibla wall|محراب/.test(words);
  const f=Number(row.f)>0&&Number(row.f)<=500?Number(row.f):null;
  const score=(floor?5:0)+(front?4:0)+(date?2:0)+(f>=24?1:0);
  return {key:site[1],title,description,hash:row.hash,url:row.url,img:row.img,by:text(row.by),license,link:credit(row.link)?row.link:'',date,method:row.method,f,floor,front,score,review:'candidate'}
 }
 function select(site,items,api){
  const seen=new Set(),out=[];
  for(const o of items.map(x=>accept(site,x,api)).filter(Boolean).sort((a,b)=>b.score-a.score||b.date.localeCompare(a.date)||a.url.localeCompare(b.url))){
   if(seen.has(o.hash)||seen.has(o.url))continue;
   seen.add(o.hash);seen.add(o.url);out.push(o);if(out.length>=12)break
  }
  return out
 }
 return {sites,methods,photo,alternate75,credit,select,text,accept}
})();
if(typeof module!=='undefined')module.exports=Evidence9;

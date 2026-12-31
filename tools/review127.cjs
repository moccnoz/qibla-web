// Local editorial inbox. Never executes suggestions, fetches links, or writes public data.
const fs=require('node:fs'),crypto=require('node:crypto');
const tr=require('../public/atlas/tr20/index.json'),sites=new Map(tr.r.map(r=>[r[0],r]));
function review(entry){
 const {version,record,category,text,source}=entry;
 const m=typeof record==='string'&&record.match(/^(way|node|relation|eren|konya|geonames):([1-9]\d{0,15})$/);
 if(version!==127||!m||!['Ad','Fotoğraf','Künye','Mükerrer kayıt','Saf yönü','İmkânlar'].includes(category)||
  typeof text!=='string'||!text.trim()||text.length>850||typeof source!=='string'||source.length>420)throw Error('Geçersiz öneri');
 if(source){const u=new URL(source);if(u.protocol!=='https:'||u.username||u.password)throw Error('Geçersiz kaynak')}
 const r=sites.get(m[1][0]+m[2]);
 const id=crypto.createHash('sha256').update(JSON.stringify([record,category,text.trim().normalize(),source])).digest('hex');
 return {id,record,category,text,source,inventory:r?[r[1],...tr.d[r[4]]]:null,
  status:!r?'Kimliği araştır':r[5]&4?'Erişim kısıtlı':!source?'Kaynak iste':category==='Fotoğraf'?'Lisans ve bina kontrolü':'Kaynağı karşılaştır'}
}
function inbox(files){
 const items=new Map();
 for(const file of files){
  if(fs.statSync(file).size>16384)throw Error('Dosya çok büyük');
  const row=review(JSON.parse(fs.readFileSync(file,'utf8')));items.set(row.id,row)
 }
 return annotate([...items.values()])
}
function annotate(rows){
 const groups=new Map();
 for(const r of rows){
  const k=r.record+'|'+r.category;
  if(!groups.has(k))groups.set(k,new Set());
  groups.get(k).add(r.text.trim().normalize())
 }
 return rows.map(r=>({...r,variants:groups.get(r.record+'|'+r.category).size,licenseReview:r.category==='Fotoğraf'}))
}
module.exports={review,inbox,annotate};
if(require.main===module)console.log(JSON.stringify(inbox(process.argv.slice(2)),null,2))

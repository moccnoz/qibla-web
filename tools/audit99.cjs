// Run from the repository root. Produce a review queue, never rewrite source rows.
const fs=require('node:fs'),assert=require('node:assert/strict');
const data='public/atlas/tr20/',read=n=>JSON.parse(fs.readFileSync(data+n+'.json'));
const {r,d}=read('index'),old=read('review'),byID=new Map(r.map(a=>[a[0],a]));
assert.equal(byID.size,r.length);
const key=(a,b)=>[a,b].sort().join('_'),known=new Map(old.map(pair=>[key(...pair),pair]));
const fold=s=>s.toLocaleLowerCase('tr').replaceAll('ı','i').normalize('NFD').replace(/\p{M}/gu,'').replace(/[^\p{L}\d]+/gu,' ').replace(/\b(camii|cami|camisi|mosque)\b/g,' ').trim().replace(/ +/g,' ');
const groups=new Map(),pairs=[],csv=[['Kayıt A','Ad A','Kayıt B','Ad B','İl','İlçe','Metre','Önceki inceleme listesinde']];
for(const a of r){
 const n=fold(a[1]||'');
 if(n.length<3||/^(merkez|yeni|ulu|eski|isimsiz|mescit|mescid|koy|mahalle|cuma)$/.test(n))continue;
 const group=[a[4],a[5]&8,n].join('|'),others=groups.get(group)||[];
 for(const b of others){
  const m=Math.hypot(a[2]-b[2],(a[3]-b[3])*Math.cos((a[2]+b[2])*Math.PI/360e6))*.111195;
  if(m>75)continue;
  const prev=known.get(key(a[0],b[0]));
  pairs.push(prev||[a[0],b[0],+m.toFixed(1)]);
  csv.push([a[0],a[1],b[0],b[1],...d[a[4]],m.toFixed(1),prev?'Evet':'Hayır'])
 }
 others.push(a);groups.set(group,others)
}
assert.equal(new Set(pairs.map(pair=>key(...pair))).size,pairs.length);
console.log({points:r.length,provinces:new Set(d.map(o=>o[0])).size,pairs:pairs.length,newPairs:pairs.filter(p=>!known.has(key(...p))).length});
fs.writeFileSync(data+'pairs99.json',JSON.stringify(pairs)+'\n');
if(process.argv[2])fs.writeFileSync(process.argv[2],'\uFEFF'+csv.map(row=>row.map(v=>'"'+String(v).replace(/^[=+@-]/,"'$&").replaceAll('"','""')+'"').join(';')).join('\r\n'))

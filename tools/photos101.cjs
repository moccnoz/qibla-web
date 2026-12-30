// Input: map of Wikidata entity IDs to P18 filenames, directory of Commons API imageinfo responses.
const fs=require('node:fs'),L=require('../public/atlas/live67.js'),data=require('../public/atlas/profiles91.json');
const read=f=>JSON.parse(fs.readFileSync(f)),names=read(process.argv[2]),dir=process.argv[3],pages=new Map(),photos={};
for(const f of fs.readdirSync(dir)){
 const {pages:list}=read(dir+'/'+f).query;
 for(const p of list)pages.set(p.title.slice(5).normalize('NFC'),p)
}
for(const [id,s] of Object.entries(data)){
 const title=names[s.q]?.replaceAll('_',' ').normalize('NFC'),page=pages.get(title);
 if(!page||/gravestone|kabir|mezar|kalıntı|ruin|iç mekan|iç görün|minare\b|içinden|süsleme|içeriden|duvar|kitabe|şadırvan|türbe|harabe|yıkıntı|harim|avlu|çini|şerefe|mihrab|interior/i.test(title))continue;
 const key=({n:'node',w:'way',r:'relation'})[id[0]]+':'+id.slice(1);
 const o=L.classify({key,lat:s.y/1e6,lng:s.x/1e6},page,'exterior');
 if(o?.kind!=='exterior'||!L.permitted(key,o,'exterior'))continue;
 const {by,license,link,url,hash,img,meta}=o;
 photos[id]={q:s.q,title,by,license,link,url,hash,img,meta}
}
console.log(pages.size,Object.keys(photos).length);
if(Object.keys(photos).length)fs.writeFileSync('public/atlas/photos101.json',JSON.stringify(photos)+'\n')

const fs=require('fs'),A=process.cwd()+'/public/atlas/',L=require(A+'live67.js'),d=process.argv[2],out={},used=new Set(Object.keys(require(A+'facades102/credits.json').images));
for(const [id,n,y,x,,f] of require(A+'tr20/index.json').r){
 if(f&4||!fs.existsSync(d+'/'+id))continue;
 const key=({n:'node',w:'way',r:'relation'})[id[0]]+':'+id.slice(1);
 for(const page of JSON.parse(fs.readFileSync(d+'/'+id)).query?.pages||[]){
 const title=page.title.slice(5);
 if(!/cami|mosque|mesci|masjid/i.test(title)||/ruin|mezar|iç|detail|kitabe|minaret|türbe|door|gate|avlu|interior|ablutio|ceiling|grave|plan|mihr|şadırvan|window|garden|courtyard|minbar|dome|portal|fountain|çini|sadırvan|giriş/i.test(title))continue;
 const o=L.classify({key,lat:y/1e6,lng:x/1e6},page,'exterior');
 if(o?.kind!=='exterior'||!L.permitted(key,o,'exterior')||used.has(o.hash)||!o.by)continue;
 const {by,license,link,url,hash,img,meta}=o;
 const score=(/exterior|cephe|dış|facade|view/i.test(title)?50:0)+(page.coordinates?10:0)+(meta.w>=meta.h?3:0);
 if(!out[id]||out[id].score<score)out[id]={title,by,license,link,url,hash,img,meta,score,y,x,n}
 }
 if(out[id])used.add(out[id].hash)
}
console.log(Object.keys(out).length);fs.writeFileSync(process.argv[3],JSON.stringify(out))

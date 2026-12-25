
const assert=require('node:assert/strict');
const {dateOf,canonical,keep,landmarks,query}=require('../public/atlas/scan.cjs');
const {maquette,atelier}=require('../public/atlas/maquette.js');
const fs=require('node:fs');
const client=fs.readFileSync('public/atlas/identity.js','utf8');
for(const fun of [dateOf,canonical,keep])assert(client.includes(fun.toString()));
assert.equal(canonical('https://youtu.be/yZmHIUViQd4?si=abc'),canonical('https://m.youtube.com/shorts/yZmHIUViQd4'));
assert.equal(canonical('https://twitter.com/user/status/1122?s=03'),canonical('https://x.com/i/status/1122'));
assert.equal(canonical('javascript:alert(1)'),'');
assert.equal(canonical('https://www.instagram.com/profile/'),'');
assert.equal(canonical('https://www.instagram.com/reel/abcd/?igsh=3'),'https://www.instagram.com/reel/abcd');
assert.equal(dateOf('Taken on 1 May 2012'),'2012-05-01');
assert.equal(dateOf('2020-02-31'),'');
assert.equal(dateOf('29 May 2006 (according to Exif data)'),'2006-05-29');
assert(!keep(landmarks[1],{title:'Blue Mosque and Hagia Sophia tour'}));
assert(!keep(landmarks[1],{title:'Blue Mosque carpet',dateHint:'29 May 2006'}));
assert(!keep(landmarks[2],{title:'Little Hagia Sophia mihrab'}));
assert(!keep(landmarks[2],{title:'Inside Hagia Sophia',provider:'nearby',dateHint:'Taken on 1 May 2012'}));
assert(!keep(landmarks[3],{title:'Şehzade Mosque general view in 2009',dateHint:'2008-12-17'}));
assert(keep(landmarks[3],{title:'Sehzade Camii',description:'Mihrap',provider:'nearby'}));
assert(keep([12,'','مسجد النور','Al Noor Mosque'],{provider:'commons',title:'محراب مسجد النور'}));
assert(!keep([12,'','مسجد النور','Al Noor Mosque'],{provider:'commons',title:'محراب مسجد آخر'}));
assert(!keep(landmarks[3],{title:'Sehzade Mosque interior',published:'2100-01-02'}));
for(const id of [0,1,2,6]){
 const draw=atelier(maquette(id),180),first=draw(.35).slice(),second=draw(1);
 assert.equal(first.length,180*180*4);
 assert(first.some((v,i)=>v!==second[i]));assert(first.filter((v,i)=>i%4===3&&v===255).length>1000)
}
(async()=>{
 const m=landmarks[3];
 for(const [provider,res] of [
 ['youtube',{items:[{id:{videoId:'ViNDJo9_jUs'},snippet:{title:'Şehzade Mosque interior'}}]}],
 ['web:instagram.com',{web:{results:[{url:'https://www.instagram.com/p/abc',title:'Şehzade Mosque'},{url:'https://example.com',title:'Şehzade Mosque'}]}}],
 ['web:tiktok.com',{web:{results:[{url:'https://www.tiktok.com/@user/video/123',title:'Şehzade Mosque'}]}}],
 ['x',{data:[{id:33,text:'Şehzade Camii · mihrap'}]}],
 ['yelp',{businesses:[{url:'https://www.yelp.com/biz/sehzade',name:'Şehzade Camii',distance:70},{url:'https://www.yelp.com/biz/other',distance:320}]}],
 ['nearby',{query:{pages:{'1':{title:'File:Şehzade Mosque interior.jpg',imageinfo:[{descriptionurl:'https://commons.wikimedia.org/wiki/File:photo.jpg'}]}}}}]
 ]){
 const rows=await query(provider,m,5,{},async()=>res);
 assert.equal(rows.length,1);assert(rows[0].url&&keep(m,rows[0]));assert.equal(rows[0].review,'candidate');assert.equal(rows[0].key,m[1])
 }
 console.log('Pass: duplicate links, date and location screening, 6 simulated discovery responses, 4 rotating models')
})().catch(err=>{console.error(err);process.exitCode=1});

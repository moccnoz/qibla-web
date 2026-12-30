const assert=require('node:assert/strict'),fs=require('node:fs'),points=require('../public/yon/points.json'),D=require('../public/yon/math.js');
const root='public/tr/kible-yonu/',urls=new Set();
for(const file of fs.readdirSync(root).filter(f=>f!=='index.html')){
 const h=fs.readFileSync(root+file+'/index.html','utf8');
 for(const match of h.matchAll(/href="(\/yon\/[^"]+ilce=[^"]+)">[^<]+ · (\d+,\d)°/g)){
  const url=new URL(match[1].replaceAll('&amp;','&'),'https://qible.app');
  const place=points[url.searchParams.get('il')][url.searchParams.get('ilce')];
  assert(place);urls.add(url.href);
  assert(Math.abs(D.vector(place,[21.4225,39.8262]).bearing-Number(match[2].replace(',','.')))<.051)
 }
}
assert.equal(Object.keys(points).length,81);
assert.equal(urls.size,972);
console.log('81 provinces, 972 named districts OK')

const assert=require('node:assert/strict'),fs=require('node:fs');
const root='public/atlas/',files=require('../public/atlas/facades102.json').hashes,credits=require('../public/atlas/facades102/credits.json').images;
assert.deepEqual(files,Object.keys(credits).sort());
for(const h of files){
 assert.match(h,/^[a-f0-9]{40}$/);
 const bytes=fs.readFileSync(root+'facades102/'+h+'.webp');
 assert.equal(bytes.toString('ascii',8,12),'WEBP');
 assert.equal(bytes.readUInt32LE(4)+8,bytes.length);
 const source=credits[h];assert(source.title&&source.by&&source.license&&source.link&&source.url)
}
for(const item of Object.values(require('../public/atlas/photos101.json')))assert(credits[item.hash]);
console.log(files.length,'licensed previews OK')

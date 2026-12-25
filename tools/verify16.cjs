'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(fs.existsSync('dist/head15.json')?'dist':'public/atlas'),at=n=>require(path.join(root,n));
const samples=at('samples10.json'),r=at('results15.json'),P=at('probe16.js'),first=at('probe15.js'),a=require('./audit15.json'),g=require('./geometry16.json');
const [archive,fresh,folds]=process.argv.slice(2).map(s=>path.resolve(s));
const models=Array.from({length:9},(_,i)=>require(path.join(folds,i+'.json')));
const audit=a.map(({hash,live,held},i)=>{
 const dir=i<367?archive:fresh,id=i<367?i:i-367;
 assert.equal(hash,g[i].hash);assert.equal(hash,require(path.join(dir,'records.json'))[id][0]);
 const b=fs.readFileSync(path.join(dir,id+'.npy')),f=new Float32Array(577*384),n=576*384;
 assert(b.subarray(0,128).toString().includes('(24, 24, 384)'));
 f.set(new Float32Array(b.buffer,b.byteOffset+b.length-n*4,n),384);
 const peak=first.locate(f,{...at('head15.json'),threshold:-Infinity});
 assert(peak.every((v,k)=>Math.abs(v-live[k])<.0001));
 const o={hash,live:P.measure(f,models[8],live,g[i].rows)};
 if(held)o.held=P.measure(f,models.find(m=>m.held===samples[i].key),held,r.items[i].rows);
 return o
});
const data=JSON.stringify(audit)+'\n';
if(process.argv.includes('--write')){
 fs.writeFileSync(path.join(__dirname,'audit16.json'),data);
 fs.copyFileSync(path.join(folds,'8.json'),path.join(root,'head16.json'))
}else{
 assert.deepEqual(audit,require('./audit16.json'));assert.deepEqual(at('head16.json'),models[8])
}

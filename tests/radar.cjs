'use strict';
const assert=require('node:assert/strict');
const H=require('../public/atlas/harvest12.cjs'),D=require('../public/atlas/discovery12.js'),E=require('../public/atlas/evidence9.js'),S=require('../public/atlas/scan.cjs');
const report=require('../public/atlas/evidence12.json'),all=H.catalogue(),keys=new Set(all.map(m=>m.key)),rows=report.sites.flatMap(s=>s.rows);
assert.equal(all.length,734);assert.equal(keys.size,all.length);assert.equal(report.total,all.length);
assert.equal(new Set(all.slice(0,14).map(m=>m.city)).size,14);
assert(E.sites.every(s=>!keys.has(s[1])));
assert.equal(report.schema,H.schema);assert(report.sites.length>0);
assert.equal(new Set(report.sites.map(s=>s.key)).size,report.sites.length);
for(const s of report.sites){
 assert(keys.has(s.key)&&s.rows.length<=6&&s.rows.every(o=>o.key===s.key&&D.safe(o)));
 assert(Date.parse(s.attempted)<=Date.parse(report.updated));
 assert(s.success+s.failed>0)
}
assert(rows.length&&new Set(rows.map(o=>o.hash)).size===rows.length);
assert(rows.every(o=>!report.conflicts.includes(o.hash)));
for(const edit of [{by:''},{img:'https://example.org/fake'},{url:'javascript:'},{date:'2024-02-31'},{license:'copyright'},{review:'verified'},{pixels:4}])assert(!D.safe({...rows[0],...edit}));
const mosque={key:'way:1',aliases:['Toyama Mosque'],cat:'Toyama Mosque',lat:35,lng:138};
const none={batchcomplete:''},page={ns:6,title:'File:Toyama Mosque prayer hall.jpg',coordinates:[{lat:35,lon:138}],imageinfo:[{sha1:'a'.repeat(40),descriptionurl:'https://commons.wikimedia.org/wiki/File:Toyama_Mosque.jpg',thumburl:'https://upload.wikimedia.org/wikipedia/commons/thumb/a/aa/a.jpg/960px-a.jpg',extmetadata:{Artist:{value:'Photographer'},LicenseShortName:{value:'CC BY 4.0'}}}]};
const near=p=>D.fromPage(mosque,p,'near',S.dateOf);
assert(near(page));assert(!near({...page,coordinates:[]}));assert(!near({...page,coordinates:[{lat:35.01,lon:138}]}));
assert(!near({...page,title:'File:Other Mosque interior.jpg'}));
assert(!near({...page,title:'File:Toyama Mosque interior window.jpg'}));
assert(!D.site({type:'point',id:8,lat:35,lng:138}));
assert.throws(()=>H.classify(Buffer.from('No photo')));
(async()=>{
 const start={schema:H.schema,sites:[]},both=[mosque,{...mosque,key:'way:2'}],photo={query:{pages:{1:page}}};
 const batch=(old,n,get)=>H.batch(old,n,both,get,async()=>3,()=>{});
 const one=await batch(start,1,async()=>photo);
 assert.equal(one.sites[0].rows.length,1);assert.equal(one.sites[0].rows[0].pixels,3);
 const next=await batch(structuredClone(one),1,async()=>none);
 assert.equal(next.sites[1].key,'way:2');assert.deepEqual(next.sites[0],one.sites[0]);
 const duplicate=await batch(structuredClone(one),1,async()=>photo);
 assert.equal(duplicate.conflicts.length,1);assert(!duplicate.sites.some(s=>s.rows.length));
 const partial=await batch(next,2,async url=>url.includes('geosearch')?none:{error:{code:'busy'}});
 assert.equal(partial.sites[0].rows.length,1);assert(partial.sites[0].failed);
 await assert.rejects(batch(start,1,async()=>{throw Error('rate')}),/rate/);
 await assert.rejects(batch(start,1,async()=>{throw Error('offline')}),/unavailable/);
 await assert.rejects(D.search(mosque,async()=>{throw new DOMException('stop','AbortError')},S.dateOf),/stop/);
 console.log('pass · queue, identity, credits, conflicts, recovery, cancellation and real feed')
})().catch(e=>{console.error(e);process.exitCode=1})

const vm=require('node:vm'),assert=require('node:assert/strict'),fs=require('node:fs');
const events=[],navigator={userAgent:'Safari',platform:'MacIntel',maxTouchPoints:0};
let consent='no';
const app=vm.runInNewContext(fs.readFileSync('public/yon/geo139.js','utf8')+'\nGeo139',{navigator,isSecureContext:true,localStorage:{getItem:()=>consent},metric80:(name,e)=>events.push([name,e]),setTimeout,clearTimeout});
(async()=>{
 const fail=()=>assert.rejects(app.request(),e=>e.code===5);
 await fail();assert.equal(events.length,0);
 consent='yes';await fail();
 assert.deepEqual(JSON.parse(JSON.stringify(events)),[['location_error',{reason:'unsupported',geo_browser:'safari',geo_device:'desktop',geo_mode:'single'}]]);
 navigator.globalPrivacyControl=true;await fail();assert.equal(events.length,1);
 console.log('consent and location metric fields OK')
})().catch(e=>{console.error(e);process.exitCode=1})

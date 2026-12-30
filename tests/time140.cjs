const assert=require('node:assert/strict'),vm=require('node:vm');
const normalize=vm.runInNewContext(require('node:fs').readFileSync('public/yon/geo139.js','utf8')+'\nfixTime140');
const now=Date.now();
// Actual observed Safari age deltas. No coordinates or device identifiers.
for(const age of [978307200037,978307200038,978307200002]){
 assert.equal(normalize(now-age,now,true),now-(age-978307200000));
 assert(Number.isNaN(normalize(now-age,now,false)));
}
for(const offset of [0,978307200000]){
 assert.equal(normalize(now-offset-59000,now,true),now-59000);
 assert(Number.isNaN(normalize(now-offset-61000,now,true)));
 assert(Number.isNaN(normalize(now-offset+6000,now,true)))
}
console.log('Safari timestamp deltas and freshness limits OK')

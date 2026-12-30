const assert=require('node:assert/strict'),vm=require('node:vm'),fs=require('node:fs');
const timers=new Map(),runs=[],cleared=[],results=[];
let seq=0;
const provider=vm.runInNewContext(fs.readFileSync('public/yon/geo139.js','utf8')+'\nGeo139',{
 navigator:{userAgent:'AppleWebKit',geolocation:{
  watchPosition(success,error){runs.push({success,error});return runs.length},
  clearWatch(id){cleared.push(id)}
 }},
 setTimeout(fn,ms){timers.set(++seq,{fn,ms});return seq},clearTimeout(id){timers.delete(id)}
});
function fire(ms){
 const [id,timer]=[...timers.entries()].find(([,t])=>t.ms===ms);
 timers.delete(id);timer.fn()
}
const cancel=provider.observe('follow',point=>{results.push(point)},()=>assert.fail('early stop'));
runs[0].error({code:3});fire(1500);
const sample={coords:{latitude:41,longitude:29,accuracy:19},timestamp:Date.now()-Date.UTC(2001,0,1)};
runs[0].success(sample);assert.equal(results.length,0);
runs[1].success(sample);assert.equal(results.length,1);
fire(45000);fire(1500);
runs[2].error({code:2});runs[2].success(sample);
assert.equal(results.length,2);cancel();runs[2].success(sample);
assert.equal(results.length,2);assert.deepEqual(cleared,[1,2,3]);assert.equal(timers.size,0);
console.log('timeout, stale callback, recovery and cancellation OK')

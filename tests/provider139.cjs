const vm=require('node:vm'),assert=require('node:assert/strict');
const code=require('node:fs').readFileSync('public/yon/geo139.js','utf8');
function simulate(state,secure=true){
 const timers=new Map(),calls=[];
 let seq=0;
 const provider=vm.runInNewContext(code+'\nGeo139',{
  isSecureContext:secure,navigator:{permissions:{query:async()=>({state})},geolocation:{
   getCurrentPosition(yes,no,options){calls.push({yes,no,options})}
  }},setTimeout:(fn,ms)=>{timers.set(++seq,{fn,ms});return seq},clearTimeout:id=>timers.delete(id)
 });
 return {provider,timers,calls}
}
(async()=>{
 const {provider,timers,calls}=simulate('prompt');
 const result=provider.request();
 assert.equal(calls.length,1);
 assert([...timers.values()].every(t=>t.ms>22000));
 calls[0].yes({coords:{latitude:41,longitude:29,accuracy:20},timestamp:Date.now()});
 assert.equal((await result).lat,41);assert.equal(timers.size,0);
 const denied=simulate('denied'),pending=denied.provider.request();
 denied.calls[0].no({code:1});await assert.rejects(pending,e=>e.code===1);
 assert.equal(denied.calls.length,1);assert.equal(denied.timers.size,0);
 await assert.rejects(simulate('prompt',false).provider.request(),e=>e.code===4);
 const late=simulate('granted'),fix=late.provider.request();
 late.calls[0].no({code:3});
 late.calls[0].yes({coords:{latitude:31,longitude:29,accuracy:20}});
 late.calls[1].yes({coords:{latitude:42,longitude:29,accuracy:20}});
 assert.equal((await fix).lat,42);
 console.log('permission, denial, timeout and late response OK')
})().catch(e=>{console.error(e);process.exitCode=1})

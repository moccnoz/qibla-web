const vm=require('node:vm'),fs=require('node:fs'),assert=require('node:assert/strict');
const src=fs.readFileSync('public/metrics120.js','utf8');
for(const lang of ['tr','en'])for(const [consent,block] of [[false,false],[true,true],[true,false]]){
 const listeners=[],base=lang==='tr'?'/tr/camiler/':'/en/mosques/';
 const context={location:new URL('https://qible.app'+base+'sample-place/?private=1#exact-location'),
  localStorage:{getItem:()=>consent?'yes':'no'},navigator:{globalPrivacyControl:block},
  document:{querySelector:s=>s==='main figure'?{}:null,documentElement:{lang},head:{append(){}},createElement:()=>({}),addEventListener:(k,fn)=>{if(k==='click')listeners.push(fn)}},
  addEventListener(){}};
 context.window=context;
 vm.runInNewContext(src,context);
 if(!consent||block){assert.equal(context.dataLayer,undefined);continue}
 for(const listener of listeners)listener({target:{closest:s=>s==='a.row'?{}:null}});
 const events=context.dataLayer.filter(e=>e[0]==='event');
 assert.equal(events.length,1);assert.equal(events[0][1],'guide_related_open');
 assert.deepEqual(JSON.parse(JSON.stringify(events[0][2])),{page_location:'https://qible.app'+base,language:lang})
}

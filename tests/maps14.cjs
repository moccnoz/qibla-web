const fs=require('node:fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const read=f=>fs.readFileSync('public/atlas/'+f,'utf8'),V=require('../public/atlas/vector14.js'),index=read('index.html');
assert(!read('map9.js').includes('tile.openstreetmap.org'));
assert(index.includes('id="ferries14" aria-hidden="true" hidden'));
assert(read('app.js').includes("ferry:read('ferry14',false)"));
assert(read('app.js').includes("write('ferry14',layers.ferry)"));
const ferries=JSON.parse(read('ferries14.json'));
assert(Object.keys(ferries).length>20);
const sample=Object.values(ferries)[0];
let strokes=0,fetches=0;
const noop=()=>{},ctx=new Proxy({stroke(){strokes++}},{get:(t,k)=>t[k]??noop});
const ferry={type:'ferry',kind:2,lines:sample};
for(const z of [5,11,14])for(const dark of [true,false]){
 assert.deepEqual(V.draw(ctx,{transportation:[ferry]},z,512,dark).routes,sample);
 assert.equal(strokes,0);
 assert.equal(ctx.fillStyle,dark?'#24363c':'#eef0ee')
}
assert.throws(()=>V.decode(Uint8Array.of(26,5,1)));
const [a,b]=Object.keys(ferries)[0].split('-').map(Number);
const canvas={getContext:()=>ctx},layers={ferry:false},cache=new Map([[0,{geo9:[a-9506,b-6138,1]}]]);
const s=vm.createContext({cache,layers,window:{},W:700,H:400,S:250,featureState:{satellite:false},dark:false,position:()=>[0,0],$:()=>canvas,queuePaint:noop,fetch:async()=>{fetches++;return {json:async()=>ferries}}});
const map=vm.runInContext(read('map14.js')+';map14',s);
map.routes();assert.equal(canvas.hidden,true);assert.equal(fetches,0);
layers.ferry=true;map.routes();assert.equal(fetches,1);
setImmediate(()=>{
 map.routes();assert.equal(canvas.hidden,false);assert.equal(strokes,1);
 layers.ferry=false;map.routes();assert.equal(canvas.hidden,true);assert.equal(canvas.width,0);
 layers.ferry=true;map.routes();assert.equal(strokes,2);assert.equal(fetches,1);
 console.log('PASS · day/night ferry exclusion, opt-in local geometry, toggle and reuse')
})

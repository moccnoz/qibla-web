const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict'),fs=require('node:fs');
const A='public/atlas/',packs=new Map(),rows=new Map();
for(const name of fs.readdirSync(A+'regions45').filter(n=>/^g\d+-/.test(n))){
 for(const r of JSON.parse(fs.readFileSync(A+'regions45/'+name)).records)if(['BD','PK','IN','DZ'].includes(r[3]))rows.set(r[0],r)
}
for(const file of fs.readdirSync(A).filter(x=>/^axes132-(BD|PK|IN|DZ)\.json$/.test(x))){
 const data=JSON.parse(fs.readFileSync(A+file)),items=[];
 for(const key of Object.keys(data.items)){
  const r=rows.get(key);
  assert(r&&r[3]===data.cc);
  if(r[3]==='ID')assert.equal(file,'axes132-ID-'+Math.floor(r[2]/1e6)+'.json');
  items.push(r)
 }
 if(items.length)packs.set(file,items)
}
assert.equal(packs.size,4);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
  const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
  if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  let total=0;
  for(const [file,items] of packs){
   if(process.env.LIVE&&!/BD|PK|IN|DZ/.test(file))continue;
   await p.evaluate(r=>Geo30.add45(Globe45.unpack(r)),items[0]);
   await p.waitForFunction(k=>Number.isFinite(places[idx5.get(Globe45.key(k))]?.delta),items[0][0],{timeout:20000});
   if(/BD|PK|IN|DZ/.test(file)){
    await p.evaluate(k=>moveTo(idx5.get(Globe45.key(k))),items[0][0]);await p.waitForTimeout(450);
    assert.deepEqual(await p.evaluate(inspect),[])
   }
   if(process.env.LIVE){total++;continue}
   const bad=await p.evaluate(rows=>{
    const bad=[];
    for(const r of rows){
     const [node,,cc]=Globe45.unpack(r),o={...node,cc,lng:node.lon};Geometry131.attach(o);
     if(!o.poly||o.source131!==o.id){bad.push(r[0]);continue}
     const lat=o.lat*rad,lon=(39.8262-o.lng)*rad,q=(360+Math.atan2(Math.sin(lon),Math.cos(lat)*Math.tan(21.4225*rad)-Math.sin(lat)*Math.cos(lon))/rad)%360;
     const a=shape5(o.poly,q);
     if(!Number.isFinite(q)||!Number.isFinite(a?.axis)||Math.abs(Optics.ax(a.axis-q))>45.01)bad.push(r[0])
    }
    return bad
   },items);
   if(bad.length)throw Error([file,bad.length,bad.slice(0,5)].join(' '));
   total+=items.length
  }
  console.log(driver.name(),total,'OK');assert.deepEqual(errors,[])
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})

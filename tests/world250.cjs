const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict'),fs=require('node:fs');
const samples=Object.fromEntries('GB DE FR CA NL AU EG SA AE BG MK UZ KZ OM KW'.split(' ').map(cc=>[cc,Object.keys(JSON.parse(fs.readFileSync('public/atlas/axes132-'+cc+'.json')).items)[0]]));
const rows=[],cells={};
for(const name of fs.readdirSync('public/atlas/regions45').filter(n=>/^g\d+-/.test(n))){
 for(const r of JSON.parse(fs.readFileSync('public/atlas/regions45/'+name)).records){
  if(samples[r[3]])rows.push(r);
  if(samples[r[3]]===r[0])cells[r[3]]=name
 }
}
const live=process.env.LIVE==='1';
(async()=>{
 for(const driver of [chromium,webkit]){
  const b=await driver.launch();
  try{
   const p=live?await b.newPage({viewport:{width:390,height:844},locale:'tr-TR',isMobile:true,hasTouch:true}):await setup(b);
   if(live)await p.route('**/*',r=>new URL(r.request().url()).host==='qible.app'?r.continue():r.abort());
   const errors=[];p.on('pageerror',e=>errors.push(e.message));
   await p.goto('https://qible.app/tr/');
   await p.waitForFunction(()=>typeof Geo30!=='undefined'&&typeof globalReady8!=='undefined'&&globalReady8);
   await p.evaluate(async({cells,samples})=>{
    await Promise.all(Object.entries(cells).map(async([cc,f])=>{
     const data=await (await fetch('regions45/'+f)).json();
     Geo30.add45(Globe45.unpack(data.records.find(r=>r[0]===samples[cc])))
    }))
   },{cells,samples});
   for(const [cc,k] of Object.entries(samples)){
    const width=390;
    await p.setViewportSize({width,height:width===320?620:width===820?1180:844});
    await p.evaluate(k=>moveTo(idx5.get(Globe45.key(k))),k);
    await p.waitForFunction(()=>Number.isFinite(selectedPlace().delta));
    await p.waitForTimeout(400);
    const state=await p.evaluate(()=>{const o=selectedPlace();return [o.cc,o.q,o.delta,document.querySelector('#card .source131 a')?.href]});
    console.log(driver.name(),cc,state);
    assert.equal(state[0],cc);
    assert(await p.locator('#card .smallstats strong').isVisible());
    assert(Number.isFinite(state[2]));
    assert.deepEqual(await p.evaluate(inspect),[])
   }
   if(!live){
    const report=await p.evaluate(rows=>{
     const counts={},bad=[];
     for(const row of rows){
      const o=places[Geo30.add45(Globe45.unpack(row))],r=counts[o.cc]??=[0,0];
      r[0]++;
      const rad=Math.PI/180,lat=o.lat*rad,lon=(39.8262-o.lng)*rad;
      const q=(360+Math.atan2(Math.sin(lon),Math.cos(lat)*Math.tan(21.4225*rad)-Math.sin(lat)*Math.cos(lon))/rad)%360;
      if(!Number.isFinite(o.q)||Math.abs(q-o.q)>1e-7)bad.push(row[0]);
      if(o.source131){
       r[1]++;
       if(!Footprint66.model(o)||!Number.isFinite(o.delta)||o.delta>45.001||Math.abs(o.delta-Math.abs(((q-o.baseAxis+270)%180)-90))>.001)bad.push(row[0])
      }else if(o.delta!=null)bad.push(row[0])
     }
     return {counts,bad:bad.slice(0,10)}
    },rows);
    console.log(report);
    assert.deepEqual(report.bad,[]);
    for(const cc in samples)assert.equal(report.counts[cc][1],Object.keys(JSON.parse(fs.readFileSync('public/atlas/axes132-'+cc+'.json')).items).length)
   }
   assert.deepEqual(errors,[])
  }finally{await b.close()}
 }
})().catch(e=>{console.error(e);process.exitCode=1});

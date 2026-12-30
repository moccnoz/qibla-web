const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const data=JSON.parse(require('fs').readFileSync('public/atlas/directory133.json'));
const live=process.env.LIVE==='1';
(async()=>{
 const unique=new Set(data.rows.map(o=>o.id));
 assert.equal(unique.size,data.rows.length);
 for(const r of data.rows){
  assert(Number.isSafeInteger(r.id)&&r.n&&r.ref&&r.lat&&r.lng);
  assert(!data.rows.some(t=>t.id!==r.id&&Math.hypot(r.lat-t.lat,(r.lng-t.lng)*Math.cos(r.lat*Math.PI/180))*111320<239))
 }
 for(const driver of [chromium,webkit]){
  const b=await driver.launch();
  try{
   const p=live?await b.newPage({viewport:{width:390,height:844},locale:'tr-TR',isMobile:true,hasTouch:true}):await setup(b);
   if(live)await p.route('**/*',r=>new URL(r.request().url()).host==='qible.app'?r.continue():r.abort());
   const errors=[];p.on('pageerror',e=>errors.push(e.message));
   await p.goto('https://qible.app/tr/');
   await p.waitForFunction(()=>typeof globalReady8!=='undefined'&&globalReady8);
   const report=await p.evaluate(()=>{
    const rows=places.filter(p=>p.type==='directory');
    return [rows.length,rows.filter(o=>!Number.isFinite(o.q)||o.delta!==null||!o.unknown||o.city||!Routes67.available(o)).length,rows.filter(o=>Directory133.estimate(o)).length]
   });
   console.log(driver.name(),report);
   assert.deepEqual(report,[data.rows.length,0,Object.keys(data.possible).filter(k=>k[0]==='d').length]);
   const totals=await p.evaluate(()=>Totals19.entries('points').filter(o=>['US','JP','KR'].includes(o.id)).map(o=>[o.id,o.total]));
   console.log('Map totals',totals);
   for(const [cc,base] of [['US',1188],['JP',42],['KR',11]])assert.equal(new Map(totals).get(cc),base+data.rows.filter(r=>r.cc===cc).length);
   for(const [q,cc,width] of [['Masjid Poseung','KR',320],['Toda Madina Mosque','JP',390],['Masjid Sidiki','US',820],['평택 포승 마스지드','KR',1180]]){
    await p.setViewportSize({width,height:width===320?620:width===820?1180:844});
    await p.fill('#query',q);
    const item=p.locator('#results [data-a^="pick:"]').first();
    await item.click();
    await p.waitForTimeout(500);
    if(process.env.SCREEN)await p.screenshot({path:'../v133/'+driver.name()+width+'.png'});
    assert.equal(await p.evaluate(()=>selectedPlace().cc),cc);
    assert.equal(await p.evaluate(()=>selectedPlace().type),'directory');
    assert(await p.locator('.dir133 a').first().isVisible());
    assert(await p.locator('#card .geoNumbers').isVisible());
    assert(await p.locator('#card .guess133 summary').isVisible());
    await p.locator('#card .guess133 summary').click();
    assert.deepEqual(await p.evaluate(inspect),[]);
    assert(await p.evaluate(()=>area6(selectedPlace(),1000).some(r=>r.i===selected)));
   }
   await p.reload();await p.waitForFunction(()=>globalReady8);
   assert.equal(await p.evaluate(()=>selectedPlace().id),120143406520432);
   assert.deepEqual(errors,[])
  }finally{await b.close()}
 }
})().catch(e=>{console.error(e);process.exitCode=1});

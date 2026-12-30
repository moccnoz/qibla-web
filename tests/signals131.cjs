const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{
 for(const driver of [chromium,webkit]){
  const b=await driver.launch();
  try{
   const p=await setup(b),errors=[];
   p.on('pageerror',e=>errors.push(e.message));
   await p.goto('https://qible.app/tr/');
   await p.waitForFunction(()=>typeof Interest131!=='undefined'&&Interest131.score('w109862851')>1&&typeof Geo30!=='undefined'&&places.length>10);
   await p.evaluate(async()=>{
    const rows=(await (await fetch('regions45/g2139-65b7e71ee832.json')).json()).records;
    for(const id of ['w451478551','n4269654531','w452110794']){
     const i=Geo30.add45(Globe45.unpack(rows.find(r=>r[0]===id)));
     if(id==='w451478551')moveTo(i)
    }
   });
   await p.waitForFunction(()=>selectedPlace().source131&&Number.isFinite(selectedPlace().delta));
   const measured=await p.evaluate(()=>['way:451478551','node:4269654531','way:452110794'].map(k=>{const o=places[idx5.get(k)];return [o.q,o.baseAxis,o.delta,o.source131]}));
   console.log(driver.name(),measured);
   for(const [q,a,d,w] of measured.slice(0,2)){
    assert(q>100&&q<130&&d>=0&&d<=45&&w>0);
    assert(Math.abs(Math.abs(((q-a+270)%180)-90)-d)<.001)
   }
   assert.equal(measured[2][2],null);
   const shot=async id=>{
    await p.waitForTimeout(250);
    if(process.env.SCREEN)await p.screenshot({path:'../v131/'+driver.name()+id+'.png'});
    assert.deepEqual(await p.evaluate(inspect),[])
   };
   for(const width of [390,320,820,1180]){
    await p.setViewportSize({width,height:width===320?568:width<400?844:width===820?1180:820});
    await shot(width);
    assert(await p.locator(width<400?'#card .smallstats strong':'#card .delta').isVisible())
   }
   await p.evaluate(()=>moveTo(idx5.get('way:452110794')));
   await p.setViewportSize({width:320,height:630});
   await shot('unknown');
   assert(await p.locator('#card .geometry131').isVisible());
   const query=p.locator('#query');
   await query.fill('Süleymaniye');
   await p.waitForFunction(()=>!Turkey20.pending());
   await shot('search');
   assert.match(await p.locator('#results [data-a^="pick:"]').first().innerText(),/Süleymaniye Camii.*\n.*İstanbul.*Popüler/s);
   await query.fill('sarıyer');
   assert.match(await p.locator('#results .searchrow').first().innerText(),/İlçe · İstanbul/);
   const next=p.locator('#results [data-a^="pick:"]').first();
   const k=await next.evaluate(el=>{const i=+el.dataset.a.split(':')[1],o=i<0?Turkey20.preview(-1-i):places[i];return o.type[0]+o.id});
   const before=await p.evaluate(k=>Interest131.score(k),k);
   await next.click();
   assert(await p.evaluate(k=>Interest131.score(k),k)>before);
   assert.deepEqual(errors,[]);
   console.log(driver.name(),'OK')
  }finally{await b.close()}
 }
})().catch(e=>{console.error(e);process.exitCode=1});

const assert=require('node:assert/strict'),{chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs');
(async()=>{
 const b=await (process.env.KIT?webkit:chromium).launch();
 try{
  const p=await setup(b),ev=s=>p.evaluate(s),errors=[];
  p.on('pageerror',e=>{console.error(e.message);errors.push(e.message)});
  p.setDefaultTimeout(7000);
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  const external=[];p.on('request',r=>{if(r.resourceType()==='image'&&r.url().includes('wikimedia.org'))external.push(r.url())});
  await p.goto('https://qible.app/tr/');await p.waitForTimeout(1200);
  await ev('Turkey20.start()');
  assert.equal(await ev("Locale52.label({n:'İsimsiz cami',tags:{name:'Umut Camii'}})"),'Umut Camii');
  const counts=await ev(`(()=>{
   const n=Turkey20.number({type:'way',id:380034658});
   const recovered=Turkey20.preview(n).n;
   let missing=0,total=0;
   const all=Turkey20.search('cami',[]);
   for(const i of all){const p=i<0?Turkey20.preview(-1-i):places[i];if(!Locale52.name102(p))missing++;total++}
   const sample=all.filter(i=>i<0&&!Locale52.name102(Turkey20.preview(-1-i))).slice(0,5);
   const hidden=results97(sample,'cami');unknown102=true;
   const shown=results97(sample,'cami');unknown102=false;
   return {total,missing,recovered,hidden:hidden.length,shown:shown.length}
  })()`);
  console.log(counts);
  assert.equal(counts.recovered,'Önder Merkez Camii');assert.equal(counts.hidden,0);assert(counts.shown>0);
  await ev("Turkey20.pick(Turkey20.number({type:'way',id:1372798302}))");
  await p.waitForFunction(()=>card.querySelector('img.facade19')?.naturalWidth>0);
  assert((await p.locator('#card img.facade19').first().getAttribute('src')).startsWith('facades102/'));
  await p.locator('#card .name101').tap();
  await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0);
  await p.locator('.rev-head [data-a="tab:1"]').tap();
  await p.waitForFunction(()=>document.querySelector('.facts')?.innerText.includes('Alemdar'));
  await p.waitForTimeout(550);
  console.log((await p.locator('.facts').innerText()).slice(0,290));
  if(process.env.SHOTS102)await p.screenshot({path:'../profile102.png'});
  assert(await ev('dlg.scrollWidth<=dlg.clientWidth+1'));
  await p.locator('#dialog [data-a=close]').first().tap();
  await p.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
  await p.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
  await p.locator('.nearBtn97').tap();
  await p.waitForSelector('[data-stop]');
  const names=await p.locator('[data-stop] span').allTextContents();
  assert(names.every(n=>n&&!/isimsiz|unnamed|#\d+$/iu.test(n)));
  if(process.env.SHOTS102){await p.waitForTimeout(550);await p.screenshot({path:'../near102.png'})}
  await p.locator('.names102').tap();await p.waitForSelector('[data-stop]');
  assert.equal(await p.locator('.names102').getAttribute('aria-pressed'),'true');
  await p.waitForSelector('[data-pin97]');
  assert.equal(await p.locator('[data-pin97]').count(),await p.locator('[data-stop]').count());
  console.log('named',names.length,'including unresolved',await p.locator('[data-stop] span').allTextContents());
  assert.deepEqual(errors,[]);assert.deepEqual(external,[]);
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

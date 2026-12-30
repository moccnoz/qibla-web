const {chromium}=require('playwright'),{setup}=require(process.cwd()+'/tests/mobile96.cjs'),assert=require('assert/strict');
(async()=>{
 const browser=await chromium.launch();
 try{
  const p=await setup(browser);let requests=0;
  const mock={id:90000000001,type:'way',lat:34,lng:-6,cc:'MA',tags:{name:'Test 131',building:'mosque',religion:'muslim',amenity:'place_of_worship'},n:'Test 131'};
  await p.route('https://overpass-api.de/api/interpreter*',r=>{
   if(!decodeURIComponent(r.request().url()).includes('way('+mock.id+')'))return r.abort();
   requests++;
   return r.fulfill({json:{elements:[{...mock,geometry:[[33.9999,-6.0001],[34.0001,-6.0001],[34.0001,-5.9999],[33.9999,-5.9999],[33.9999,-6.0001]].map(([lat,lon])=>({lat,lon}))}]}})
  });
  await p.goto('https://qible.app/tr/');await p.waitForTimeout(1500);
  await p.evaluate(o=>moveTo(add5(o)),mock);
  await p.waitForFunction(()=>selectedPlace().source131&&Number.isFinite(selectedPlace().delta),null,{timeout:7500});
  assert.equal(requests,1);
  console.log('Selected way fallback OK');
  await p.fill('#query','Sultanahmet Camii');
  await p.waitForFunction(()=>!Turkey20.pending());
  await p.fill('#query','Sarıyer Yeni Merkez Camii');
  const score=()=>p.evaluate(()=>Interest131.score(places[1670].type[0]+places[1670].id));
  const before=await score();await p.waitForTimeout(1800);
  console.log('Settled query',before,await score(),await p.locator('#results .searchrow').first().innerText());
  assert((await score())>before)
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

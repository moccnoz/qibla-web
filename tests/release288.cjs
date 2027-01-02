const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const a='../public/atlas/',t=require(a+'tr20/index.json'),ids=new Map(t.r.map((r,i)=>[r[0],i]));
const pairs=[["e1826396", "w308873889"], ["w490730515", "e3723527"], ["w304775257", "e2657578"], ["w534895721", "e336756"], ["w717589857", "e626204"], ["w1563812919", "k1983"], ["w1559858186", "k1951"], ["w1558772442", "k1949"], ["w740903583", "k1942"], ["w1266719632", "k1339"], ["w791083186", "k1856"], ["k812", "w311104813"], ["w288276899", "k181"], ["e3098381", "w166575626"], ["w357188219", "e1699188"], ["e3359929", "w674355319"], ["w247415301", "e1744400"], ["e3384536", "w1175592576"], ["w308029529", "e1274642"]].map(pair=>pair.map(k=>ids.get(k)));
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
 const bad=await p.evaluate(pairs=>pairs.filter(pair=>{
   const [a,b]=pair.map(j=>Turkey20.preview(j)),distance=metric6(a,b).m;
   const list=nearby286([{p:a},{p:b}]);
   return list.length!==1||list[0].p!==a||Routes67.same97({...a,tags:{wikidata:'Q1'}},{...b,tags:{wikidata:'Q2'}},distance)
 }),pairs);
 assert.deepEqual(bad,[]);
 for(const [key,value] of [['e2238757','63.000'],['w566744652','I. Murad'],['e3704635','2022']]){
  await p.evaluate(j=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(1)},ids.get(key));
  const card=p.locator('.local121 .wd128');
  await card.waitFor({state:'visible',timeout:8000});
  assert((await card.innerText()).includes(value),key);
  for(const width of [320,390,768,820,1024]){
   await p.setViewportSize({width,height:850});
   assert.deepEqual(await p.evaluate(inspect),[]);
   assert(await card.evaluate(el=>el.scrollWidth<=el.clientWidth+1));
  }
 }
 assert.deepEqual(errors,[]);console.log(driver.name(),'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})

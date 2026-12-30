const {chromium}=require('playwright'),{setup,inspect}=require('./mobile96.cjs');
(async()=>{
 const browser=await chromium.launch();
 try{
 const langs=['tr','en','de','fr','ko','zh-Hans','zh-Hant'];
 await Promise.all([0,1].map(async()=>{
  const page=await setup(browser);
  const ev=s=>page.evaluate(s);
  while(langs.length){
   const lang=langs.shift();
   await page.goto('https://qible.app/atlas/?hl='+lang);
   await page.waitForTimeout(600);
   for(const [name,command] of Object.entries({card:'moveTo(6)',detail:'showDetail(0)',profile:'showDetail(1)',tools:'Tools87.open()',stats:"Tools87.open('countries','TR')",rank:"dlg.querySelector('[data-a=\"hub87:rank\"]').click()",pair:"Tools87.open('cities','745044')",compare:"dlg.querySelector('[data-a=\"hub87:fromstats\"]').click()"})){
    await ev(command);await page.waitForTimeout(name==='pair'?650:180);
    for(const width of [320,390]){
     await page.setViewportSize({width,height:width===320?568:844});await page.waitForTimeout(80);
     const issues=await page.evaluate(inspect);
     if(name==='card'){
      const overlaps=await ev("['#legend','.locate87'].filter(s=>document.querySelector(s).getBoundingClientRect().bottom>card.getBoundingClientRect().top)");
      if(overlaps.length)issues.push('collision '+overlaps.join(' '));
     }
     console.log(JSON.stringify([lang+'-'+name,width,issues]))
    }
   }
  }
 }))
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});

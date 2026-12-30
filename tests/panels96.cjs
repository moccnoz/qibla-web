const {chromium}=require('playwright'),{setup,scan}=require('./mobile96.cjs');
(async()=>{
const browser=await chromium.launch();
try{
 const p=await setup(browser),ev=s=>p.evaluate(s),errors=[];
 await p.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
 await p.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
 p.on('pageerror',e=>errors.push(e.message));
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(800);
 const show=async(id,run,delay=160)=>{
  await ev(run);await p.waitForTimeout(delay);await scan(p,id,45);
  if(process.env.SHOTS96){
   await p.setViewportSize({width:320,height:640});await p.waitForTimeout(130);
   await p.screenshot({path:process.env.SHOTS96+id+'.png'})
  }
 };
 const go=a=>"document.querySelector('[data-a=\"hub87:"+a+"\"]').click()";
 const close="document.querySelectorAll('dialog[open]').forEach(d=>d.close());";
 await show('main','moveTo(6)');
 await show('saved',"openModal('bookmarks')");
 await show('about',"openModal('about');dlg.querySelector('details').open=true");
 await show('language',close+"showMenu('lang')");
 await show('tolerance',"showMenu('tol')");
 await show('maplayers',"showMenu('layers')");
 await show('search',"hideMenus();document.querySelector('#query').focus();document.querySelector('#query').value='sultan';showResults()",450);
 await show('darkcard',"hideMenus();dark=true;topUI();moveTo(0)",550);
 await ev('dark=false;topUI();moveTo(6)');
 for(let i=0;i<4;i++)await show('detail'+i,'showDetail('+i+')');
 await show('tools',close+'Tools87.open()');
 for(const a of ['location','layers','pro','stats','vs','rank']){
  await show(a,go(a));await ev(go('back'))
 }
 await show('countries',go('stats')+';'+go('countries'));
 await show('map',go('pick:-2'));
 await show('city',go('back')+';'+go('cities'),450);
 await show('pair',go('fromstats'));
 await show('picker',go('pick:0'));
 await show('near',close+'Routes67.open(true)',1200);
 console.error(await ev("dlg.innerText.slice(0,390)"));
 await show('route',close+'moveTo(6);Routes67.open()');
 for(const [i,run] of Object.entries({compare:'compare6()',compass:'compass7(false)',evidence:'Center33.trust()',add:'Center33.form("new")',reports:'Center33.reports()',board:'showBoard8()',scan:'Center33.scans()',history:'openInfo7("history")',labinfo:'openInfo7("lab")',photos:'gallery28()',vision:'inspection10.show("ist")',malls:'Malls30.show()',report:'showReport8()',radar:'radar12.show()',turkey:'Turkey20.open(null,"")'})){
  try{await show(i,close+run,320)}catch(e){console.error(i,e.message.slice(0,220))}
 }
 await show('lab',close+'moveTo(6);startLab(places[6])',600);
 for(let i=1;i<=3;i++)await show('lab'+i,"document.querySelector('[data-a=\"lab-mode:"+i+"\"]').click()");
 console.error(errors.slice(0,10))
}finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})

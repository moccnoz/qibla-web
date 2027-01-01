// No analytics script before opt-in. Never include a selected place, free text or a hash.
(()=>{
 const property='G-RNZ2NQY555';
 let enabled=false;
 try{enabled=localStorage.getItem('qible-measure120')==='yes'}catch{}
 if(!enabled||navigator.webdriver||navigator.globalPrivacyControl||navigator.doNotTrack==='1'||!['qible.app','www.qible.app'].includes(location.hostname))return;
 const page_location=location.origin+location.pathname.replace(/^(\/(?:tr\/camiler|en\/mosques)\/).+$/,'$1');
 window.dataLayer=window.dataLayer||[];
 window.gtag=function(){window.dataLayer.push(arguments)};
 gtag('js',new Date());
 gtag('config',property,{page_location,page_referrer:'',page_title:'Qible',allow_google_signals:false,allow_ad_personalization_signals:false,release_version:document.querySelector('meta[name="qible-release"]')?.content||'134' });
 // No raw URL, query, filename, stack or selected mosque on these events.
 let errors=0,paint=0,shift=0,interaction=0;
 const note=(event,fields={})=>gtag('event',event,{page_location,...fields});
 window.addEventListener('error',e=>{if(errors++<2)note('app_fault',{kind:e.target===window?'script':'asset'})},true);
 window.addEventListener('unhandledrejection',()=>{if(errors++<2)note('app_fault',{kind:'async'})});
 function observe(type,callback){
  if(!window.PerformanceObserver?.supportedEntryTypes?.includes(type))return;
  try{new PerformanceObserver(l=>l.getEntries().forEach(callback)).observe({type,buffered:true})}catch{}
 }
 observe('largest-contentful-paint',e=>{paint=e.startTime});
 observe('layout-shift',e=>{if(!e.hadRecentInput)shift+=e.value});
 observe('event',e=>{if(e.interactionId)interaction=Math.max(interaction,e.duration)});
 let logged=false;
 document.addEventListener('visibilitychange',()=>{
  if(!logged&&document.hidden&&paint){
   logged=true;note('render_summary',{paint_ms:Math.round(paint),shift_total:Math.round(shift*1000),slowest_interaction_ms:Math.round(interaction)})
  }
 });
 document.addEventListener('click',e=>{
  const a=e.target.closest('[data-dash250],.zoom250,.review127 [download],.review127 a.primary');
  if(!a)return;
  const kind=a.matches('.zoom250')?'gallery':a.matches('[download]')?'edit_download':a.matches('a.primary')?'edit_draft':a.dataset.dash250==='report'?'report':'discover';
  note('feature_open',{kind})
 });
 const script=document.createElement('script');
 script.async=true;script.src='https://www.googletagmanager.com/gtag/js?id='+property;document.head.append(script);
 document.addEventListener('click',e=>{
  if(e.target.closest('a.row')&&/^\/(tr\/camiler|en\/mosques)\/[^/]+\/$/.test(location.pathname)&&document.querySelector('main figure')){
   note('guide_related_open',{language:document.documentElement.lang==='tr'?'tr':'en'})
  }
  const a=e.target.closest('[data-answer120]');
  if(a){gtag('event','city_feedback',{answer:a.dataset.answer120==='yes'?'yes':'no',page_location});return}
  if(e.target.closest('a[href^="/yon/"],a[href^="/tr/#"],a[href^="/en/#"]'))gtag('event','guide_map_open',{page_location})
 })
})();

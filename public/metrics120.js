// No analytics script before opt-in. Never include a selected place, free text or a hash.
(()=>{
 const property='G-RNZ2NQY555';
 let enabled=false;
 try{enabled=localStorage.getItem('qible-measure120')==='yes'}catch{}
 if(!enabled||navigator.webdriver||navigator.globalPrivacyControl||navigator.doNotTrack==='1'||!['qible.app','www.qible.app'].includes(location.hostname))return;
 const page_location=location.origin+location.pathname;
 window.dataLayer=window.dataLayer||[];
 window.gtag=function(){window.dataLayer.push(arguments)};
 gtag('js',new Date());
 gtag('config',property,{page_location,page_referrer:'',page_title:'Qible',allow_google_signals:false,allow_ad_personalization_signals:false,release_version:document.querySelector('meta[name="qible-release"]')?.content||'134' });
 const script=document.createElement('script');
 script.async=true;script.src='https://www.googletagmanager.com/gtag/js?id='+property;document.head.append(script);
 document.addEventListener('click',e=>{
  const a=e.target.closest('[data-answer120]');
  if(a){gtag('event','city_feedback',{answer:a.dataset.answer120==='yes'?'yes':'no',page_location});return}
  if(e.target.closest('a[href^="/yon/"],a[href^="/tr/#"],a[href^="/en/#"]'))gtag('event','guide_map_open',{page_location})
 })
})();

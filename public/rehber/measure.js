// Keep demo traffic and map hashes out of the public Analytics property.
(()=>{
 if(!['qible.app','www.qible.app'].includes(location.hostname))return;
 const property='G-RNZ2NQY555';
 try{if(navigator.webdriver||navigator.globalPrivacyControl||navigator.doNotTrack==='1'||localStorage.getItem('qible-measure120')!=='yes')return}catch{return}
 if(typeof window.gtag!=='function'){
  const script=document.createElement('script');
  script.src='https://www.googletagmanager.com/gtag/js?id='+property;script.async=true;
  window.dataLayer=window.dataLayer||[];window.gtag=function(){window.dataLayer.push(arguments)};
  gtag('js',new Date());
  gtag('config',property,{page_location:location.origin+location.pathname,page_referrer:document.referrer.split(/[?#]/)[0]});
  document.head.append(script)
 }
 document.addEventListener('click',e=>{
  const map=e.target.closest('a[data-map80]');
  if(map&&['mosque','guide'].includes(map.dataset.map80)){
   gtag('event','guide_map_open',{surface:map.dataset.map80,page_location:location.origin+location.pathname});return
  }
  const a=e.target.closest('a[data-editorial79]');
  if(!a||a.hostname!=='guzingoksu.com')return;
  gtag('event','editorial_outbound_click',{surface:a.dataset.editorial79,link_domain:'guzingoksu.com',page_location:location.origin+location.pathname})
 },{passive:true})
})();

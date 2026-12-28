const Process68=(()=>{
 let timer,session;
 const tr=(...a)=>a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
 const label=()=>tr('Saf analizini başlat','Start row analysis','Reihenanalyse starten','Analyser les rangs','开始排线分析','開始排線分析');
 const trigger=(compact=false)=>el('start68',ic('scan',20)+(compact?'':label()),compact?'secondary rowIcon69':'start68 secondary',label());
 function action(p){
  if(p.aux||p.unknown)return Live67.allowed(p)?trigger(true):'';
  if(!Live67.allowed(p)||Selected67.state(p)?.analysis?.rows?.length)return el('lab',ic('scan',20)+'<i data-cue67>'+Selected67.cueBadge(p)+'</i>','secondary openLab rowIcon69',labName());
  return trigger(true)
 }
 function start(p){
  if(!Live67.allowed(p))return;
  const time=performance.now();
  let s=Selected67.state(p);
  if(!s||!s.auto||(!s.pending&&!s.computing&&!s.analysis?.rows.length)){
   Selected67.activate(p,true,true);s=Selected67.state(p)
  }else s.joined=true;
  s.manual=true;
  clearInterval(timer);
  const panel=Center33.panel(tr('Saf analizi','Row analysis','Reihenanalyse','Analyse des rangs','排线分析','排線分析'),
   '<div class="process68"><b>'+esc(Locale52.label(p))+'</b><div class="track68"></div><div role="status" aria-live="polite"></div><div class="time68" aria-live="off"></div><footer></footer></div>');
  session={s,panel,time};
  timer=setInterval(()=>refresh(s),100);refresh(s)
 }
 function refresh(s){
  if(session?.s!==s)return;
  const {panel,time}=session;
  if(!panel.isConnected||!dlg.open||s!==Selected67.state(s.p)){
   clearInterval(timer);session=null;
   if(panel.isConnected&&dlg.open)dlg.close();
   return
  }
  const a=s.analysis,n=a?.rows?.length||0,done=n||!(s.pending&&!s.mediaDone69||s.computing||s.radar);
  const phase=n?n+' '+T('olası saf çizgisi bulundu','possible row lines found'):
   s.computing?T('Halı çizgileri ve mihrap aranıyor…','Looking for carpet lines and a mihrab…'):
   !done?T('İç mekan fotoğrafları aranıyor…','Looking for interior photos…'):
   a?T('Belirgin saf çizgisi bulunamadı','No clear row lines found'):
   s.analysisError?T('Fotoğraf işlenemedi','Photo processing failed'):
   s.r?.errors?T('Bazı kaynaklara erişilemedi. Uygun fotoğraf bulunamadı.','Some sources unavailable. No suitable photo found.'):
   T('Uygun iç mekan fotoğrafı bulunamadı','No suitable interior photo found');
  const msg=panel.querySelector('[role=status]');
  if(session.phase!==phase){
   session.phase=phase;
   msg.innerHTML='<strong>'+phase+'</strong><p>'+(done?(a?.x!=null?T('Mihrap adayı var. ','Possible mihrab. '):'')+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.'):T('İç mekandaki saf çizgilerini ve mihrap izlerini kontrol ediyoruz.','Checking the interior for prayer rows and mihrab cues.'))+'</p>'
  }
  const elapsed=((performance.now()-time)/1000).toLocaleString(english?'en':'tr',{minimumFractionDigits:2,maximumFractionDigits:2});
  panel.querySelector('.time68').textContent=elapsed+T(' sn',' s')+' · '+(s.processed||0)+T(' fotoğraf işlendi',' photos processed')+(s.manual&&s.joined?T(' · Devam eden tarama',' · Joined active scan'):'');
  if(done){
   clearInterval(timer);session=null;
   panel.querySelector('.track68').classList.add('done68');
   const gallery=!n&&!s.r?.mismatch&&Profile69.known(s.p)?.gallery;
   panel.querySelector('footer').innerHTML=(gallery?link(gallery,T('Yandex’te iç mekanı incele ↗','View interior on Yandex ↗')):'')+(a?link(a.o.url,esc(a.o.by||'Commons')+' ↗'):'')+(!s.p.aux&&!s.p.unknown?el('preview67',n?T('Çizgileri incele','Inspect lines'):T('Manuel incele','Review manually'),'primary'):'')+(!n?el('start68',T('Tekrar dene','Retry'),'secondary'):'')
  }
 }
 return {action,label,start,trigger,refresh}
})();

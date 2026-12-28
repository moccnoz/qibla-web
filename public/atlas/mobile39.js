// Opt-in diagnostic. No GPS, analytics, shared state or remote results.
(()=>{
 const v65=location.search==='?mobil=65',v64=v65||location.search==='?mobil=64',v63=v64||location.search==='?mobil=63',v62=v63||location.search==='?mobil=62',v61=v62||location.search==='?mobil=61',v49=v61||location.search==='?mobil=49',v48=v49||location.search==='?mobil=48',diag47=v48||location.search==='?mobil=47',global45=diag47||location.search==='?mobil=45';
 const routes=global45?[['Jakarta',-6.17015,106.83108,'ID'],['Lahore',31.582,74.329,'PK'],['Dakka',23.729,90.410,'BD'],['Tahran',35.687,51.420,'IR'],['Lagos',6.455,3.389,'NG'],['Washington',38.9171,-77.055,'US']]:[['Ankara',39.918,32.852],['İzmir',38.42,27.14],['Bursa',40.18,29.06],['Diyarbakır',37.91,40.235],['Amman',31.95,35.93,'JO'],['Kuala Lumpur',3.14,101.69,'MY']];
 if(v61)routes.unshift(['Ankara',39.918,32.852],['İzmir',38.42,27.14],['Bursa',40.18,29.06],['Diyarbakır',37.91,40.235]);
 const total=routes.length*2;
 const host=document.createElement('dialog'),clock=()=>performance.now();
 host.id='mobile39';host.setAttribute('aria-labelledby','title39');document.body.append(host);
 const close=()=>location.replace('./#1-15-merkez');
 const back=T('Tarama merkezine dön','Back to scan center');
 const title=global45?T('Dünya haritası hız testi','World map speed test'):T('Harita hız testi','Map speed test');
 let busy=false;
 function panel(html){
  host.innerHTML='<section><div class="row"><h2 id="title39">'+title+'</h2><button aria-label="'+back+'">'+ic('x',18)+'</button></div>'+html+'</section>';
  host.querySelector('button').onclick=close;
  if(!host.open)host.showModal()
 }
 const info=v61?T('10 şehirde ilk cami işareti ve harita zemini ayrı ölçülür. Aynı rota iki kez gezilir.','Measures markers and map tiles separately in 10 cities over two passes.'):T('Altı şehirde ilk cami işaretini ve harita zeminini ölçer. İlk geçişten sonra aynı rota tekrarlanır.','Measures first marker and map tiles in six cities, then repeats the route.');
 const note=T('Sekmeyi açık tut. Normal harita trafiği mobil veri kullanabilir. GPS kullanılmaz. Sonuçlar bu ekranda kalır.','Keep this tab visible. Map requests can use mobile data. GPS is not used. Results stay on this screen.');
 function start(){
  panel('<p>'+info+'</p><p>'+note+'</p><button class="act33 solid33">'+T('Testi başlat','Start test')+'</button>');
  host.querySelector('.act33').onclick=()=>run().catch(()=>{busy=false;panel('<p>'+T('Test durdu. Haritayı açık tutup yeniden dene.','Test stopped. Keep the map visible and try again.')+'</p>')})
 }
 host.oncancel=e=>{e.preventDefault();close()};
 document.addEventListener('visibilitychange',()=>{if(busy&&document.hidden)busy=false});
 const loaded=el=>el.naturalWidth>0&&el.style.opacity==='1'&&!el.dataset.fail;
 const ready=()=>cache.size>0&&[...cache.values()].every(loaded);
 const centerReady=()=>[...cache.values()].some(el=>{
  const [x,y,n]=el.geo9||[];
  return cx>=x&&cy>=y&&cx<x+1/n&&cy<y+1/n&&loaded(el)
 });
 const marker=cc=>[...points.querySelectorAll('button')].some(b=>{
  const id=Number(b.dataset.a?.slice(5));
  return cc?id>=0&&places[id]?.date18&&(!global45||places[id].flags45!=null)&&places[id].cc===cc:id<0
 });
 const wait=()=>new Promise(resolve=>setTimeout(resolve,32));
 const fmt=n=>n==null?'—':(n/1000).toFixed(2).replace('.',english?'.':',')+' s';
 const med=arr=>{const a=arr.filter(v=>v!=null).sort((x,y)=>x-y),m=a.length>>1;return a.length?(a[m]+a[(a.length-1)>>1])/2:null};
 async function run(){
  if(busy)return;busy=true;
  const width=innerWidth,now=clock();
  const progress=T('Bölgeler hazırlanıyor…','Preparing regions…');
  panel('<p role="status">'+progress+'</p><progress max="'+total+'" value="0"></progress><a href="./#1-15-merkez">'+T('Durdur','Stop')+'</a>');
  const check=()=>{if(!busy||width!==innerWidth||document.hidden)throw Error('interrupted')};
  while(!globalReady8||!cities5.length){check();if(clock()-now>14000)throw Error('timeout');await wait()}
  layers.auto28=false;layers.pins=true;layers.all=true;cardOpen=false;locked=false;manualZoom=1;cardUI();size();
  const results=[];
  // Measure the idle frame cadence separately from map activity.
  let idleFrameMs=null;
  if(v64){
   const base=[];
   await new Promise(resolve=>{
    let id,prev=clock();
    const tick=()=>{
     const t=clock();base.push(t-prev);prev=t;
     if(base.length===5){clearTimeout(timer);resolve()}else id=requestAnimationFrame(tick)
    };
    const timer=setTimeout(()=>{cancelAnimationFrame(id);resolve()},3400);
    id=requestAnimationFrame(tick)
   });
   check();if(base.length>=2)idleFrameMs=Math.round(med(base.slice(1)))
  }
  const tasks=[];
  let observer;
  if(v64&&globalThis.PerformanceObserver?.supportedEntryTypes?.includes('longtask')){
   observer=new PerformanceObserver(list=>tasks.push(...list.getEntries()));
   observer.observe({type:'longtask'})
  }
  let last=clock(),largest=0,stalls=0,raf,samples=0;
  const sample=()=>{
   if(!busy||!diag47)return;
   const now=clock(),gap=now-last;last=now;
   samples++;if(gap>100)stalls++;
   largest=Math.max(largest,gap);raf=requestAnimationFrame(sample)
  };
  if(diag47)raf=requestAnimationFrame(sample);
  try{
  for(let round=0;round<2;round++)for(const [city,lat,lng,cc] of routes){
   check();
   host.querySelector('p').textContent=(results.length+1)+' / '+total+' · '+city;
   if(v49)profile49={paints:0,maxPaint:0,tiles:0,pins:0,labels:0};
   const start=clock();if(!v64||!results.length)last=start;largest=0;stalls=0;samples=0;[cx,cy]=xy5(lat,lng);paint();
   let frame=null;
   requestAnimationFrame(()=>{frame=Math.round(clock()-start)});
   let pin=null,tiles=null,center=null;
   do{
    await wait();check();
    if(pin==null&&marker(cc))pin=Math.round(clock()-start);
    if(center==null&&centerReady())center=Math.round(clock()-start);
    if(tiles==null&&ready())tiles=Math.round(clock()-start)
   }while((pin==null||tiles==null)&&clock()-start<10000);
   // Include the first animation callback after a ready tile, even on a cache hit.
   if(v64){
    await new Promise(resolve=>{
     const id=requestAnimationFrame(()=>{clearTimeout(timer);resolve()});
     const timer=setTimeout(()=>{cancelAnimationFrame(id);resolve()},1250)
    });
    check()
   }
   results.push({city,round,...(v64?{start,samples}:{}),pin,tiles,frame,center,...(v49?{render:profile49}:{}),...(diag47?{stalls,longestFrameMs:Math.round(largest)}:{}),tileCount:cache.size,retries:[...cache.values()].filter(el=>el.retried31).length});host.querySelector('progress').value=results.length
  }
   }finally{
   if(observer){
    tasks.push(...observer.takeRecords());observer.disconnect();
    for(const [i,r] of results.entries()){
     const t=tasks.filter(o=>o.startTime>=r.start&&o.startTime<(results[i+1]?.start??Infinity));
     r.longTasks=t.length;r.maxTaskMs=Math.round(Math.max(0,...t.map(o=>o.duration)))
    }
   }
   if(v49)profile49=null;if(diag47)cancelAnimationFrame(raf)}
  busy=false;
  const valid=results.filter(r=>r.pin!=null&&r.tiles!=null);
  const report=round=>{
   const rows=results.filter(r=>r.round===round);
   return '<details '+(round?'':'open')+'><summary>'+[T('İlk geçiş','First pass'),T('Tekrar','Repeat')][round]+' · '+fmt(med(rows.map(r=>r.pin)))+(v64?' · '+fmt(med(rows.map(r=>r.tiles))):'')+'</summary><table><thead><tr><th>'+T('Şehir','City')+'</th><th>'+T('İşaret','Marker')+'</th><th>'+T('Zemin','Tiles')+'</th>'+(v64?'<th>'+T('Kare','Frame')+'</th><th>'+T('İşlem','Task')+'</th>':'')+'</tr></thead><tbody>'+
    rows.map(r=>'<tr><td>'+r.city+'</td><td>'+fmt(r.pin)+'</td><td>'+fmt(r.tiles)+'</td>'+(v64?'<td>'+(r.samples?r.longestFrameMs:'—')+'</td><td>'+(r.maxTaskMs??'—')+'</td>':'')+'</tr>').join('')+'</tbody></table></details>'
  };
  const first=results.filter(r=>!r.round&&r.pin!=null);
  const slowest=first.sort((a,b)=>b.pin-a.pin)[0];
  const extra=slowest?'<p>'+T('İlk turda en geç görünen işaret','Slowest marker in first pass')+' · '+slowest.city+' '+fmt(slowest.pin)+'</p>':'';
  panel('<p role="status">'+valid.length+'/'+total+' '+T('tamamlandı','completed')+' · '+width+' × '+innerHeight+' px</p>'+extra+report(0)+report(1)+'<p>'+T('Başlıklar ilk işaretin haritaya eklenme süresinin ortancasını gösterir. İndirilen dosyada ilk çizim çağrısı ayrıca yer alır. Mevcut önbellek korunur. Çizgi, 10 saniyede yanıt gelmediğini gösterir.','Headings show median marker insertion time. The download lists the first animation callback separately. Existing cache is retained. A dash means timeout after 10 seconds.')+'</p><button class="act33 solid33" data-save41>'+T('Sonuçları indir','Download results')+'</button><button class="act33" data-again41>'+T('Tekrar ölç','Run again')+'</button><a href="./#1-15-merkez">'+back+'</a>');
  if(v64){
   const guide=document.createElement('p');
   guide.textContent=T('Boşta kare aralığı','Idle frame interval')+' · '+(idleFrameMs??'—')+' ms. '+(idleFrameMs>100?T('Tarayıcı boşta da yavaş kare üretiyor. ','Slow frames also occur at idle. '):'')+T('Başlıkta ortanca işaret ve zemin süreleri var. Son iki sütun en uzun kare aralığını ve 50 ms üzerindeki en uzun ana iş parçacığı görevini gösterir (ms). Çizgi, ölçümün alınamadığını belirtir.','Headings show median marker and tile times. Last columns show peak frame gap and longest main thread task above 50 ms. A dash indicates unavailable data.');
   host.querySelector('details').before(guide)
  }
  if(v61){
   const separate=document.createElement('p');
   separate.textContent=T('İşaret','Markers')+' '+results.filter(r=>r.pin!=null).length+'/'+total+' · '+T('Zemin','Tiles')+' '+results.filter(r=>r.tiles!=null).length+'/'+total;
   host.querySelector('details').before(separate)
  }
  const baseDelay=results.filter(r=>r.round===0&&r.tiles!=null).sort((a,b)=>b.tiles-a.tiles)[0];
  if(baseDelay){
   const detail=document.createElement('p');
   detail.textContent=T('En geç tamamlanan zemin · ','Slowest first-pass tiles · ')+baseDelay.city+T(' · merkez ',' · center ')+fmt(baseDelay.center)+T(' · tümü ',' · all ')+fmt(baseDelay.tiles)+' · '+baseDelay.tileCount+T(' parça',' tiles');
   host.querySelector('details').before(detail)
  }
  if(diag47){
   const info=document.createElement('p');
   info.className='latency47';
   info.textContent=T('100 ms üzeri kare aralığı · ','Frame gaps over 100 ms · ')+results.reduce((n,r)=>n+r.stalls,0)+T(' · En uzun aralık ',' · Longest gap ')+Math.max(...results.map(r=>r.longestFrameMs))+' ms';
   host.querySelector('details').before(info)
  }
  if(v49){
   const times=document.createElement('p');
   const peak=k=>Math.ceil(Math.max(...results.map(r=>r.render[k])));
   times.textContent=T('Çizim süresi · en yüksek değerler','Peak render times')+' (ms) · '+T('tümü ','total ')+peak('maxPaint')+T(' · zemin ',' · base ')+peak('tiles')+T(' · işaretler ',' · pins ')+peak('pins')+T(' · etiketler ',' · labels ')+peak('labels');
   host.querySelector('details').before(times)
  }
  const snapshot=JSON.stringify({version:v65?65:v64?64:v63?63:v62?62:v61?61:v49?49:v48?48:diag47?47:global45?45:42,width,height:innerHeight,unit:'ms',timeout:10000,...(v64?{idleFrameMs}:{}),results},null,2);
  host.querySelector('[data-save41]').onclick=()=>{
   const a=document.createElement('a'),href=URL.createObjectURL(new Blob([snapshot],{type:'application/json'}));
   a.download=v65?'qible-mobil-v65.json':v64?'qible-mobil-v64.json':v63?'qible-mobil-v63.json':v62?'qible-mobil-v62.json':v61?'qible-mobil-v61.json':v49?'qible-mobil-v49.json':v48?'qible-mobil-v48.json':diag47?'qible-mobil-v47.json':global45?'qible-mobil-v45.json':'qible-mobil-v42.json';a.href=href;a.click();setTimeout(()=>URL.revokeObjectURL(href),30000)
  };
  host.querySelector('[data-again41]').onclick=()=>{host.scrollTop=0;start()}
 }
 start()
})();

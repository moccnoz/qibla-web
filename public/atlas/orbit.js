
const orbitUI=(()=>{
 const ids=[0,1,2,6],holder=$('#orbit'),switcher=$('#modelSwitch');
 const initial=.69,cache=new WeakMap();
 let sample=false,currentId=-1;
 function planFor(i){
  const p=places[i];
  if(!p||!p.poly||p.aux||!Number.isFinite(p.baseAxis))return null;
  const parts=Architecture23.parts(p),profile=Architecture23.profile(p);
  if(!cache.has(p)||parts.length&&!cache.get(p)?.decorated||profile&&!cache.get(p)?.profiled){
   const plan=Building22.plan(p.poly,baseBearing(p),parts,profile);
   if(plan)plan.decorated=!!parts.length;
   cache.set(p,plan)
  }
  return cache.get(p)
 }
 const supported=i=>ids.includes(i)||!!planFor(i);
 const dynamic=()=>!ids.includes(selected);
 const modelLink=()=>hash5(selectedPlace())+(open?(cut?'-ic':'-3d'):'');
 let detail=true,idle9=0;
 paths.detail9='M17 17l4 4M10 17a7 7 0 1 0 0-14 7 7 0 0 0 0 14M7 10h6M10 7v6';
 let cut=false,t=0,tween=0,angles=null,hidden=new Set();
 function data(){
  const p=selectedPlace(),base=baseBearing(p),rec=resultFor(p);
  let axis=null,note=T('Saf ölçümü yok','No row reading'),measured=false;
  if(rec.kind==='unknown')note=T('Doğrulama gerekli · saf yönü gizlendi','Verification required · rows hidden');
  else if(rec.kind==='conflict')note=T('Ölçümler çelişkili · saf yönü gizlendi','Conflicting records · rows hidden');
  else if(rec.axis!=null&&rec.kind!=='unknown'){
   axis=rec.axis;measured=true;note=T('Kayıtlı saf · sapma ','Saved rows · gap ')+format(rec.low)+' – '+format(rec.high)
  }else if(selected===6){
   const estimate=historic6(p);
   if(estimate){axis=estimate.axis;note=T('2008 arşiv tahmini','2008 archive estimate')+' ±'+format(estimate.uncertainty)}
  }
  const canSimulate=rec.kind==='empty'&&!measured&&selected!==6;
  if(canSimulate&&sample){axis=Optics.wrap(base+7);note=T('Örnek saf · +7°','Example only · +7°')}
  return {base,q:p.q,axis,note,canSimulate,measured,offset:axis==null?null:Optics.diff(axis,base)}
 }
 function legend(){
  const {base,q,axis,note}=angles;
  return `<div class="triad surface" hidden><div>${[[q,T('Kıble','Qibla')],[Optics.wrap(base),T('Bina','Building')],[axis,sample&&angles.canSimulate?T('Örnek saf','Example'):T('Saf yönü','Facing')]].map(([v,name],i)=>`<button data-a="orbit:ray:${i}" aria-pressed="${v!=null&&!hidden.has(i)}" ${v==null?'disabled':''}><i></i><span>${name}<b>${v==null?'—':format(v)}</b></span></button>`).join('')}</div><footer><button data-a="orbit:photos" aria-label="${T('İç mekan fotoğrafları','Interior photos')}">${ic('photo',15)} ${T('İç mekan','Photos')}</button><button data-a="lab">${note}</button>${angles.canSimulate?`<button data-a="orbit:sample" aria-pressed="${sample}">${sample?T("Örneği gizle","Hide example"):T("Örnek safı göster","Simulate rows")}</button>`:""}</footer></div>`
 }
 function trace(v,a,close){
  const g=$('#lines5');if(!g)return;
  const {base,q,axis}=angles;
  const cam=camera9(v,close,dynamic()),k=10*cam.zoom;
  const c=Math.cos(a),s=Math.sin(a),sin=Math.sin(cam.tilt),cos=Math.cos(cam.tilt),mid=(selected===2||dynamic()?0:4)*(1-cam.shift);
  const project=(x,y)=>[220+k*(x*c+y*s),440*cam.cy+k*((x*s-y*c)*sin-.77*cos)];
  const [x,y]=project(0,mid);
  g.style.opacity=Math.max(0,(v-.68)/.32);
  if(v<.68)return;
  g.innerHTML=[q,base,axis].map((bearing,i)=>{
   if(bearing==null||hidden.has(i))return '';
   const d=(bearing-base)*rad,r=[17.9,14.5,11.25][i]/cam.zoom,p=project(r*Math.sin(d),mid+r*Math.cos(d));
   const deg=Math.atan2(p[1]-y,p[0]-x)/rad,L=Math.hypot(p[1]-y,p[0]-x);
   return `<g transform="translate(${x} ${y}) rotate(${deg})" class="ray${i}"><path d="M0 0H${L}" stroke="#ffffffb0" stroke-width="5.5"/><path d="M0 0H${L}" stroke="currentColor" stroke-width="3.3" stroke-dasharray="${['none','7 4','2 4'][i]}" stroke-linecap="round"/><path d="M${L+6} 0l-14 6 2-6-2-6Z" fill="currentColor" stroke="white" stroke-width="1.3"/></g>`
  }).join('')+`<circle cx="${x}" cy="${y}" r="5.3" fill="#191b21" stroke="white" stroke-width="2.1"/>`;
 }
 function roofAction(){
  const toggle=$('[data-a="orbit:cut"]');
  // Compass and 3D are modes. The roof is an action on the model.
  toggle.setAttribute('aria-expanded',String(cut));
  toggle.setAttribute('aria-controls','orbit');
  const action=cut?T('Çatıyı kapat','Close roof'):T('Çatıyı aç','Open roof');
  toggle.innerHTML='<svg aria-hidden="true" width="17" height="17" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.65" stroke-linecap="round" stroke-linejoin="round"><path d="M2 11.5 10 6l8 5.5M4 14v3h12v-3"/><path class="lift71" d="m7 5 3-3 3 3"/></svg>'+esc(action);
 }
 function reveal(want,steady=false){
  if(!open)return;
  cut=want;run(false);cancelAnimationFrame(tween);
  holder.classList.toggle('cut',cut);
  const lens=$('[data-a="orbit:detail"]');lens.hidden=!cut;lens.setAttribute('aria-pressed',String(detail));$('.triad').hidden=!cut;
  roofAction();
  if(steady){draw();return}
  const from=t,old=yaw,goal=cut?old-Optics.diff(old/rad,0)*rad:old+.56;
  const start=performance.now(),step=now=>{
   const f=reduced.matches?1:Math.min(1,(now-start)/Math.max(380,1430*Math.abs((cut?1:0)-from))),k=f*f*f*(10+f*(6*f-15));
   t=from+((cut?1:0)-from)*k;yaw=old+(goal-old)*k;draw();
   if(f<1)tween=requestAnimationFrame(step)
  };
  step(start);history.replaceState({},'',location.pathname+location.search+modelLink())
 }


 let layout9='',open=false,key='',yaw=initial,playing=true,job=0,last=0,dragging=null,turn=0,worker=null,painting=false,dirty=false,offline=null,N=0;
 const reduced=matchMedia('(prefers-reduced-motion: reduce)');
 const boxIcon='<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round"><path d="M3 7 12 2 21 7V17L12 22 3 17ZM3 7 12 12 21 7M12 12V22"/></svg>';
 const btn=(cmd,label,html=label)=>el('orbit:'+cmd,html,'',label);
 const renderButton=()=>{let b=$('#orbit [data-a="orbit:play"]');if(b){b.title=b.ariaLabel=playing?T('Duraklat','Pause'):T('Döndür','Play');b.innerHTML=playing?'<svg viewBox="0 0 18 18" width="16" height="16" fill="currentColor"><rect x="4" y="2" width="3.6" height="14" rx="1.4"/><rect x="10.5" y="2" width="3.6" height="14" rx="1.4"/></svg>':'<svg viewBox="0 0 18 18" width="16" height="16" fill="currentColor"><path d="M3 2L16 9 3 16Z"/></svg>'}};
 function dispose(){if(sheet37?.open)sheet37.close();clearTimeout(idle9);cancelAnimationFrame(tween);cancelAnimationFrame(job);worker?.terminate();worker=null;offline=null;dirty=false;playing=false;painting=false;dragging=null;holder.replaceChildren()}
 function flip(b,interior=false){
  cut=interior;
  open=b&&cardOpen&&supported(selected);key='';locked=true;stopFly();size();paint();history.replaceState({},'',location.pathname+location.search+modelLink())
 }
 function run(v){
  playing=v;last=0;turn=0;cancelAnimationFrame(job);renderButton();if(!v)settle9();
  if(v&&!document.hidden&&!dlg.open&&!labNode.open)job=requestAnimationFrame(loop)
 }
 function loop(t){
  if(!open||!playing||document.hidden||dlg.open||labNode.open)return;
  const dt=last?t-last:0;
  if(!last||dt>=30){
   const step=Math.min(90,dt)*.00032;
   yaw+=step;turn+=step;last=t;
   if(!painting)draw();
   if(turn>=2*Math.PI){run(false);return}
  }
  job=requestAnimationFrame(loop)
 }
 function settle9(){
  clearTimeout(idle9);
  if(!playing&&worker&&!dragging)idle9=setTimeout(()=>{
   if(playing||dragging||!worker)return;
   if(painting){settle9();return}
   painting=true;worker.postMessage({yaw,t,detail,high:small()?940:1250})
  },170)
 }
 function draw(){
  settle9();
  if(painting){dirty=true;return}
  if(worker){painting=true;worker.postMessage({yaw,t,detail})}
  else if(offline)put({pixels:offline(yaw,t,detail),t,yaw,detail})
 }
 function put(frame){
  const {pixels}=frame;
  const canvas=$('#maquette');if(!canvas)return;
  const res=Math.sqrt(pixels.length/4);
  if(canvas.width!==res){canvas.width=res;canvas.height=res}
  canvas.getContext('2d').putImageData(new ImageData(pixels,res,res),0,0);
  canvas.style.clipPath='circle('+(72-25.4*camera9(frame.t,frame.detail,dynamic()).shift)+'% at 50% 50%)';
  trace(frame.t,frame.yaw,frame.detail);
  if(frame.t===1)copy37();
  canvas.classList.add('loaded');painting=false;
  if(dirty){dirty=false;draw()}
 }
 function begin(steady){
  const canvas=$('#maquette'),id=selected,plan=dynamic()?planFor(id):null;
  if(steady)t=1;else{t=0;yaw=initial}angles=data();N=small()?440:548;canvas.width=N;canvas.height=N;
  let boot=()=>{if(!canvas.isConnected)return;worker?.terminate();worker=null;painting=false;
   const start=()=>{if(canvas.isConnected){offline=atelier(plan?Building22.mesh(plan,angles.offset):maquette(id,angles.offset),N);draw()}};
   if(typeof maquette==='function')start();else{const js=document.createElement('script');js.src='maquette.js';js.onload=start;document.head.append(js)}};
  try{worker=new Worker('maquette.js');worker.onmessage=e=>{if(canvas.isConnected)put(e.data)};worker.onerror=boot;painting=true;worker.postMessage({id,plan,n:N,yaw,t,detail,offset:angles.offset})}catch{boot()}
  canvas.onpointerdown=e=>{e.stopPropagation();cancelAnimationFrame(tween);t=cut?1:0;draw();run(false);dragging=[e.pointerId,e.clientX,yaw];canvas.setPointerCapture(e.pointerId)};
  canvas.onpointermove=e=>{if(dragging&&dragging[0]===e.pointerId){yaw=dragging[2]+(e.clientX-dragging[1])*5/canvas.clientWidth;draw()}};
  canvas.onpointerup=canvas.onpointercancel=canvas.onlostpointercapture=()=>{dragging=null;settle9()};
  canvas.onkeydown=e=>{if(['ArrowRight','ArrowLeft',' '].includes(e.key)){e.stopPropagation();e.preventDefault();if(e.key===' ')run(!playing);else{run(false);yaw+=(e.key==='ArrowRight'?1:-1)*.2;draw()}}};
  if(cut)reveal(true,steady);else run(!reduced.matches)
 }
 function sync(steady=false){
  let allowed=cardOpen&&supported(selected);
  if(currentId!==selected||!open){sample=false;currentId=selected}
  if(!allowed){open=false;cut=false}
  if(open&&dynamic())Architecture23.load();
  const plan27=open&&dynamic()?planFor(selected):null,details=plan27?.parts||[];
  const roof27=plan27?.pitch?.shape;
  const caption27=[plan27?.h?'OSM '+plan27.h+' m':'',roof27==='hipped'?T('Kırma çatı','Hip roof'):roof27==='gabled'?T('Beşik çatı','Gable roof'):'',details.length?Architecture23.name(details.map(d=>[d.id,d.type])):''].filter(Boolean).join(' · ');
  const changed=[selected,allowed,open,english,sample,tol,details.length,caption27,archiveFor(selectedPlace()).map(a=>a.ts)].join('/');
  document.body.classList.toggle('model-view',open);
  const port=small()&&!landscape(),compact=landscape();
  const layout=[W,H,open,cardOpen,selected,english,card.offsetWidth,port?card.offsetTop:0].join('/');
  if(layout===layout9&&changed===key)return;
  layout9=layout;
  const right=compact?58:port?0:75,left=compact?240:port?0:card.offsetWidth+38;
  const center=(left+W-right)/2,top=compact?7:port?70:21;
  switcher.style.cssText=`left:${center}px;top:${top}px`;
  holder.style.setProperty('--mid',center+'px');
  const bot=compact?30:port?Math.max(186,H-card.offsetTop+8):92;
  const y0=top+(compact?34:46),end=H-bot;
  const span=Math.max(100,Math.min(end-y0-(compact?18:44),W-right-left-14,587));
  holder.style.setProperty('--span',span+'px');holder.style.setProperty('--cy',((end+y0-(compact?18:41))/2)+'px');
  if(changed===key)return;
  key=changed;dispose();holder.hidden=!open;switcher.hidden=!allowed;
  switcher.innerHTML=allowed?btn('flat',T('Pusula','Compass'),ic('compass',16)+T('Pusula','Compass'))+btn('show',T('3B yapı','3D model'),boxIcon+T('3B yapı','3D model')):'';
  if(!allowed)return;
  [...switcher.children].forEach((b,i)=>b.setAttribute('aria-pressed',String(!!i===open)));
  if(!open)return;
  angles=data();hidden.clear();switcher.insertAdjacentHTML('beforeend',btn('cut',T('Çatıyı aç','Open roof')));switcher.lastChild.removeAttribute('aria-label');switcher.lastChild.removeAttribute('title');roofAction();
  holder.innerHTML=`<div class="plinth"><canvas id="maquette" tabindex="0" aria-label="${esc(selectedPlace().n)} · ${T('Temsili model. Döndürmek için sürükle veya ok tuşlarını kullan.','Illustration. Drag or use arrow keys to rotate.')}"></canvas><svg id="lines5" viewBox="0 0 440 440" aria-hidden="true"></svg></div>${legend()}
  <div class="orbit-bar surface">${dynamic()?'':btn('prev',T('Önceki model','Previous model'),ic('back',16))}${btn('play',T('Döndür','Play'))}${btn('home',T('Açıyı sıfırla','Reset angle'),ic('center',17))}<button data-a="orbit:detail" aria-label="${T('Halıya yakınlaş','Carpet close-up')}" aria-pressed="${detail}" hidden>${ic('detail9',17)}</button><span>${caption27?caption27+' · '+T('temsili','schematic'):dynamic()?T('OSM tabanı · temsili cephe','OSM outline · illustrative facade'):T('Temsili 3B','Illustrative 3D')}</span>${dynamic()?'':btn('next',T('Sonraki model','Next model'),ic('next',16))}</div>`;
  begin(steady===true&&cut)
 }
 document.addEventListener('click',e=>{
  const [a,b,i]=e.target.closest('button[data-a]')?.dataset.a.split(':')||[];if(a!=='orbit')return;
  if(b==='photos'&&cut){compare37();return}
  if(b==='sample'&&angles?.canSimulate){sample=!sample;key='';sync(true);return}
  if(b==='cut'){reveal(!cut);return}if(b==='ray'){if(hidden.has(+i))hidden.delete(+i);else hidden.add(+i);e.target.closest('button').setAttribute('aria-pressed',String(!hidden.has(+i)));draw();return}if(b==='show'&&open&&cut){reveal(false);return}
  if(b==='flat'||b==='show'){flip(b==='show');return}
  if(b==='detail'){detail=!detail;e.target.closest('button').setAttribute('aria-pressed',String(detail));draw();return}
  if(b==='play')run(!playing);
  if(b==='home'){run(false);yaw=cut?0:initial;draw()}
  if(b==='next'||b==='prev'){moveTo(ids[(ids.indexOf(selected)+(b==='next'?1:ids.length-1))%ids.length]);history.replaceState({},'',location.pathname+location.search+modelLink())}
 });
 const localHash37='24691397e6a3919b777139cea8f8565a984974ac';
 let sheet37;
 function copy37(){
  if(!sheet37?.open)return;
  const target=sheet37.querySelector('canvas'),current=$('#maquette');
  if(target&&current){
   target.width=target.height=current.width;
   target.getContext('2d').drawImage(current,0,0);
   target.style.clipPath=current.style.clipPath;
   target.nextElementSibling.innerHTML=$('#lines5').innerHTML
  }
 }
 async function compare37(photoOnly=false){
  if((!photoOnly&&(!cut||!open))||sheet37?.open)return;
  const p=selectedPlace(),sheet=document.createElement('dialog');
  sheet37=sheet;sheet.id='inside37';sheet.setAttribute('aria-labelledby','compare37');
  sheet.innerHTML='<header><div><small>'+T('3B yapı ve iç mekan','3D model and interior')+'</small><h2 id="compare37">'+esc(p.n)+'</h2></div><button type="button" aria-label="'+T('Kapat','Close')+'">'+ic('x',19)+'</button></header>'+
   '<main><section><canvas></canvas><svg viewBox="0 0 440 440" aria-hidden="true"></svg><small>'+T('Temsili model','Illustrative model')+'</small></section><figure><span role="status">'+T('Görseller yükleniyor…','Loading images…')+'</span></figure></main>'+
   '<footer aria-live="polite"></footer><p>'+T('Saf ve mihrap işaretleri fotoğraf üzerindeki tahminlerdir. Modelin açısını değiştirmez.','Photo cues are estimates. Model angles stay unchanged.')+'</p>';
  if(photoOnly){
   sheet.className='photoOnly37';sheet.querySelector('section').remove();
   sheet.querySelector('header small').textContent=T('İç mekan adayı','Interior candidate');
   sheet.querySelector('p').textContent=T('Bina sınırı henüz yok. İşaretler inceleme içindir.','Building outline unavailable. Cues are for review only.')
  }
  document.body.append(sheet);
  sheet.querySelector('header button').onclick=()=>sheet.close();
  sheet.onclose=()=>{sheet.remove();if(sheet37===sheet)sheet37=null};
  sheet.showModal();copy37();
  const fig=sheet.querySelector('figure'),controls=sheet.querySelector('footer');
  const legacy=Evidence9.sites.some(m=>m[1]===dbKey(p));
  await Promise.allSettled(legacy?[feed9.start(),inspection10.read()]:[radar12.load()]);
  if(!sheet.open||p!==selectedPlace())return;
  const rows=feed9.rows(p).filter(o=>o.key===dbKey(p)&&Evidence9.photo(o.img)&&o.review==='candidate').map(o=>{
   const q=o.probe16||inspection10.photoData(o);
   const lines=(q?.lines||[]).filter(l=>l.length===4&&l.every(n=>Number.isFinite(n)&&n>=0&&n<=1));
   const x=q?.x,y=q?.peakY,niche=[x,y].every(n=>Number.isFinite(n)&&n>=0&&n<=1);
   return {o,x,y,lines,niche,score:Number(lines.length>0)+Number(niche)}
  }).sort((a,b)=>b.score-a.score||Number(b.o.hash===localHash37)-Number(a.o.hash===localHash37));
  const lab=()=>{sheet.close();startLab(p,3)};
  if(!rows.length){
   fig.textContent=T('İncelenebilir fotoğraf bulunamadı.','No photo available for review.');
   if(photoOnly)return;
   controls.innerHTML='<button>'+T('Saf analizini aç','Open row analysis')+'</button>';controls.firstChild.onclick=lab;return
  }
  let cues=true;
  function display(i){
   const {o,x,y,lines,niche}=rows[i];
   const has=lines.length||niche;
   fig.innerHTML='<span role="status">'+T('Fotoğraf yükleniyor…','Loading photo…')+'</span><div hidden><img referrerpolicy="no-referrer" alt="'+esc(o.title)+'"><svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">'+
    lines.map(l=>'<line x1="'+100*l[0]+'" y1="'+100*l[1]+'" x2="'+100*l[2]+'" y2="'+100*l[3]+'"/>').join('')+
    (niche?'<path d="M'+(100*x-4)+' '+100*y+'h8M'+100*x+' '+(100*y-5)+'v10"/>':'')+'</svg></div>';
   const img=fig.querySelector('img'),box=img.parentElement,mark=box.lastChild;
   img.onload=()=>{if(fig.contains(box)){box.hidden=false;fig.firstChild.hidden=true}};
   img.onerror=()=>{if(!fig.contains(box))return;fig.firstChild.textContent=T('Fotoğraf yüklenemedi. Kaynaktan açabilirsin.','Photo unavailable. Try the source link.')};
   img.src=o.hash===localHash37?'photos/v10-17.jpg':o.img;
   const labels=[lines.length?'<span class="row38">'+T('Saf','Rows')+'</span>':'',niche?'<span class="niche38">'+T('Mihrap','Mihrab')+'</span>':''].filter(Boolean).join(' ');
   controls.innerHTML='<nav><button aria-label="'+T('Önceki fotoğraf','Previous photo')+'">'+ic('back',17)+'</button><b>'+(i+1)+' / '+rows.length+'</b><button aria-label="'+T('Sonraki fotoğraf','Next photo')+'">'+ic('next',17)+'</button><button aria-pressed="true">'+(labels||T('İz yok','No cues'))+'</button><button>'+T('İncele','Inspect')+'</button></nav><small>'+link(o.url,T('Kaynak','Source'))+' · '+esc(o.by)+' · '+(o.link?link(o.link,esc(o.license)):esc(o.license))+'</small>';
   const [prev,next,toggle,inspect]=controls.querySelectorAll('button');
   prev.disabled=next.disabled=rows.length===1;
   if(photoOnly){inspect.textContent=T('Haritaya dön','Back to map');inspect.onclick=()=>sheet.close()}
   prev.onclick=()=>{display((i+rows.length-1)%rows.length);controls.querySelectorAll('button')[0].focus()};
   next.onclick=()=>{display((i+1)%rows.length);controls.querySelectorAll('button')[1].focus()};
   toggle.disabled=!has;
   const show=()=>{mark.style.display=cues?'':'none';toggle.setAttribute('aria-pressed',String(!!has&&cues))};
   toggle.onclick=()=>{cues=!cues;show()};show();
   sheet.onkeydown=e=>{
    if(e.altKey||e.metaKey||e.ctrlKey||!['ArrowLeft','ArrowRight'].includes(e.key))return;
    e.preventDefault();e.stopPropagation();
    if(rows.length>1)(e.key==='ArrowLeft'?prev:next).click()
   };
   if(!photoOnly)inspect.onclick=()=>{lab();const j=work.photos.findIndex(a=>a.hash===o.hash||a.url===o.url);if(j>=0)pickPhoto(j)}
  }
  display(0)
 }
 function wake(){if(open&&playing)run(true)}
 document.addEventListener('visibilitychange',wake);dlg.addEventListener('close',wake);labNode.addEventListener('close',wake);
 reduced.addEventListener?.('change',()=>{if(open&&reduced.matches)run(false)});
 function resume22(){
  const m=location.hash.match(/^#(?:geo\/.*|\d+-\d+)-(ic|3d)$/);
  if(m&&cardOpen&&!open&&supported(selected))flip(true,m[1]==='ic')
 }
 return {sync,flip,resume22,preview37:()=>compare37(true),get interior(){return open&&cut},get active(){return open},supported};
})();

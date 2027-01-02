/* lab.js */

paths.scan='M3 8V4a1 1 0 0 1 1-1h4m8 0h4a1 1 0 0 1 1 1v4M3 16v4a1 1 0 0 0 1 1h4m8 0h4a1 1 0 0 0 1-1v-4M6 10l12-2M6 14l12-2M6 18l12-2';
paths.back='M10 5l-7 7 7 7M3 12h18';
paths.next='M5 12h14M13 6l6 6-6 6';
paths.photo='M4 4h16v16H4zM4 16l5-5 4 4 2-2 5 5M15 8h.1';
const safDB=read('saf-3',{}),archiveFor=p=>safDB[dbKey(p)]||[];
const baseBearing=p=>Number.isFinite(p.baseAxis)?p.q+Optics.ax(p.baseAxis-p.q):null;
const stateLabel=k=>({
 empty:T('Kanıt bekleniyor','Awaiting evidence'),unknown:T('Doğrulama gerekli','Check required'),inside:inTol(),outside:outTol(),boundary:T('Sınırda','Near threshold'),conflict:T('Çelişkili ölçümler','Conflicting readings')
})[k];
const labName=()=>T('Saf analizi','Prayer rows');
const labAction=()=>action('lab','scan',labName());
const resultFor=(p,t=tol)=>Optics.combine(archiveFor(p).map(Optics.check22),p.q,t);
const signed=x=>(x<-.05?'−':x>.05?'+':'')+format(Math.abs(x));
const labNode=$('#lab');
const trial=[[141,60,77,484],[791,5,858,437],[49,547,368,510],[5,594,554,509],[32,634,610,526],[360,636,694,550]];
let work=null;
const lb=(id,body,cls='',title='')=>el('lab-'+id,body,cls,title);
const lbl=(s,t)=>`<label>${s}${t}</label>`;
const num=(id,v,min,max,ph='')=>`<input type="number" inputmode="decimal" id="${id}" step="any" min="${min}" max="${max}" value="${v??''}" placeholder="${ph}">`;
const field=(s,id,v,min,max,ph)=>lbl(s,num(id,v,min,max,ph));
const photoTitle=o=>o.title||o.file?.replace('File:','')||T('Cihazdaki görsel','Local image');
const summaryLine=p=>{const a=archiveFor(p),e=resultFor(p);return !a.length?'':`<div class="saf-note ${e.kind}">${e.kind==="conflict"?"":"▪ "}${labName()} · ${stateLabel(e.kind)}${e.axis!=null?' · '+format(e.gap):''}</div>`};
function startLab(p,initialMode=0,hash55='',scan93=null){
 const frame93=scan93?.o;
 if(p.aux)return;
 const photos=[...(sourcesByIndex[selected]||[]),...(selected===2?[]:p.interior)];
 if(selected===0)photos.reverse();
 if(typeof Media55!=='undefined')Media55.merge(p,photos);
 if(typeof Auto56!=='undefined')Auto56.merge(p,photos);
 if(typeof Selected67!=='undefined')Selected67.merge(p,photos);
 work={p,photos,index:-1,mode:0,lines:[],which:0,local:[],tmp:null,dirty:false,ref:'',err:3};
 const prior=read('commons5',{})[dbKey(p)];
 if(prior&&Date.now()-prior.at<86400000)for(const x of prior.rows||[]){
 if(!photos.some(o=>o.url===x.url)&&Evidence9.photo(String(x.img).split('?')[0]))photos.push(x)
 }
 if(dbKey(p)==='way:437812893'&&!inspection10.paris(p).length){
  const w=work;inspection10.read().then(()=>{if(work!==w)return;feed9.merge(w);if(w.index<0&&w.photos.length&&w.mode===0)pickPhoto(0);else if(w.mode===3&&$('#candidates'))$('#candidates').innerHTML=cards4()}).catch(()=>{})
 }
 feed9.merge(work);
 let target=frame93?photos.findIndex(o=>o.img===frame93.img): -1;
 if(target<0&&hash55)target=photos.findIndex(o=>o.hash===hash55);
 if(target<0&&frame93)target=photos.push(frame93)-1;
 if(photos.length)pickPhoto(Math.max(0,target),false);
 if(scan93?.preview93)Object.assign(work,{lines:[],which:0,show10:true,pred10:structuredClone(scan93.preview93)});
 work.mode=initialMode;
 renderLab();if(!labNode.open)labNode.showModal();feed9.start();radar12.attach(work);if(typeof Auto56!=='undefined')Auto56.attach(work)
}
function pickPhoto(index,redraw=true){
 const o=work.photos[index],sample=o.img==='photos/floor6-0.webp';
 Object.assign(work,{index,sample,niche16:false,pred10:null,assisted11:false,autoWall10:null,show10:false,lines:sample?trial.map(l=>l.slice()):[],which:sample?3:0,tmp:null,undo:null,w:0,h:0,mode:0,zoom:false,f:o.f||'',side:false,flip:false,confirmed:false,ref:'',err:3,source:o.url||'',date:/^\d{4}-\d{2}-\d{2}$/.test(o.date)?o.date:'',direct:'',error:'',note:''});
 work.changed=false;if(redraw)renderLab()
}
function renderLab(){
 inspection10.cancel();
 const {p,mode}=work;
 if(typeof location!=='undefined'&&/-(saf|kaynak)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+'#'+(selected+1)+'-'+tol+(mode===3?'-kaynak':'-saf'));
 labNode.innerHTML=`<header class="lab-header"><div class="labbrand"><i>${ic('scan',23)}</i><div><small>${esc(p.n)}</small><h2 tabindex="-1" autofocus>${labName()}</h2></div></div>
 <nav>${[T('Fotoğraf','Photo'),T('Ölçüm','Manual'),T('Kayıtlar','Records')+(archiveFor(p).length?' · '+archiveFor(p).length:''),innerWidth<550?T('Kaynak','Find'):labels4()].map((s,i)=>lb('mode:'+i,s,mode===i?'sel':'')).join('')}</nav>
 ${lb('close',ic('x'),'',T('Kapat','Close'))}</header>
 <section class="lab-scroll"><div class="lab-layout"><div class="lab-left">${mode===0?photoView():mode===1?directView():recordsView(p)}</div>
 <aside class="lab-aside"><div id="outcome" aria-live="polite"></div>
 ${mode===2?`${lb('export',ic('share',16)+T('Raporu indir · JSON','Export JSON'),'subaction')}`:`
 <div class="lab-inputs">${mode===0&&work.index>=0?photoInputs():''}
 ${mode===1||work.index>=0?commonInputs():''}</div>`}
 ${methodInfo()}</aside></div></section>`;
 if(mode===3){$('.lab-scroll').innerHTML=sourceView(p);bindSources();return}
 const photo=$('#sourcephoto');
 if(photo){work.w=0;work.h=0;work.zoom=false;}
 if(photo){
  photo.onload=()=>{if(photo.isConnected&&work){work.w=photo.naturalWidth;work.h=photo.naturalHeight;
   if(Math.max(work.w/work.h,work.h/work.w)>2&&!work.changed&&work.f){
    work.f='';const field=$('#focal');if(field)field.value=''
   }
   drawMarks();recalc();inspection10.start(photo)}};
  photo.onerror=()=>{if(!photo.isConnected||!work)return;
   if(photo.src.startsWith('https://thumb.wikimedia.org/')){photo.src=photo.src.replace('thumb.wikimedia.org','upload.wikimedia.org');return}
   $('#vision10').hidden=true;$('#drawing').innerHTML=`<p>${T('Görsel açılamadı. Başka bir kaynak seç.','Image unavailable. Try another source.')}</p>`};
  if(photo.complete&&photo.naturalWidth)photo.onload();
  $('#marks').onclick=markPoint
 }
 const upload=$('#fromdevice');if(upload)upload.onchange=async()=>{
  const session=work,files=[...upload.files];
  if(files.length>6){$('#lab-status').textContent=T('En fazla 6 fotoğraf seç.','Select up to 6 photos.');return}
  const before=session.photos.length;
  for(const file of files){
   if(work!==session||!labNode.open||work.mode!==0)break;
   await loadLocal(file)
  }
  if(files.length>1&&work===session&&session.photos.length>before)await Plus200.batch(session.photos.slice(before),()=>work===session&&labNode.open&&work.mode===0);
 };
 labNode.querySelectorAll('[data-key]').forEach(i=>i.oninput=()=>{
  work[i.dataset.key]=i.type==='checkbox'?i.checked:i.type==='number'&&i.value!==''?Number(i.value):i.value;
  if(!['confirmed','niche16','date','source','note'].includes(i.dataset.key)){wChange(i.dataset.key);if(i.dataset.key==='side'){renderLab();return}if(i.dataset.key==='f')inspection10.render()}
  recalc()
 });
 recalc();
}
function wChange(key){clearConfirm();if(work.mode===0)work.changed=true}
function sourceList(){
 return work.photos.length?`<div class="photoStrip">${work.photos.map((o,i)=>lb('pick:'+i,`<img loading="lazy" alt="${esc(photoTitle(o))}" src="${esc(o.img)}">`,work.index===i?'selected':'' )).join('')}</div>`:''
}
const lineName=i=>i<2?T('Düşey','Vertical')+' '+(i+1):i===2?T('Duvar','Wall'):T('Saf','Row')+' '+(i-2);
const lineColor=i=>i<2?'#ffffff':i===2?'#83cbff':'#ff614b';
function lineTools(){
 const w=work,i=w.which;
 return `<div class="lineTabs">${Array.from({length:Math.max(4,w.lines.length,w.which+1)},(_,j)=>lb('line:'+j,`<i style="background:${lineColor(j)}"></i>${lineName(j)}`,j===i?'active':'')).join('')}${w.lines.length>=4&&w.lines.length<8&&w.which<w.lines.length?lb('add',ic('plus',15), '',T('Saf ekle','Add row')):''}</div>
 <div class="lab-guide"><span>${w.tmp?T('İkinci ucu seç.','Select the other end.'):i<2?T('Birbirinden uzak iki dik kenarı işaretle. Her çizgi için iki uca dokun.','Mark two spaced vertical edges. Tap each end of a line.'):i===2?T('Mihrap duvarına paralel, düz ve yatay bir kenarın iki ucunu seç.','Choose two ends of a level edge parallel to the front wall.'):T('Aynı saf şeridinin iki ucuna dokun. Çizgileri değiştirebilirsin.','Tap both ends of one prayer row. You can redraw any line.')}</span>
 <button type="button" aria-label="${T('Görseli büyüt veya küçült','Zoom photo')}" id="zoomPhoto" data-a="lab-zoom">${ic(w.zoom?'minus':'plus',17)}</button>${lb('undo',ic('back',16), '',T('Geri al','Undo'))}${lb('reset',ic('x',16),'',T('Çizgileri temizle','Clear lines'))}</div>
 <div class="fitbuttons">${w.lines.length>=4&&w.photos[w.index]&&!w.photos[w.index].img.startsWith('http')?lb('snap',ic('scan',16)+T('Safları hizala','Fit stripes'),'subaction'):''}${w.sample?lb('restore',T('Örneği sıfırla','Reset example'),'subaction'):''}</div>
 <div id="snapMsg" class="tip" role="status"></div>`
}
function photoView(){
 const {photos,index,p}=work,o=photos[index];
 return `${o?`<div id="drawing"><div class="frame"><img id="sourcephoto" src="${esc(o.img)}" alt="${esc(photoTitle(o))}" draggable="false"><svg id="marks" role="img" aria-label="${T('Ölçüm çizgileri','Measurement lines')}"></svg></div></div>
 <div class="source-caption">${o.url?link(o.url,esc(o.by||(o.local?via(o.url):'Commons'))):esc(photoTitle(o))} ${o.license?' · '+(o.link?link(o.link,esc(o.license)):esc(o.license)):''} ${o.date?' · '+esc(o.date):''}${work.sample?' · '+T('Arşiv örneği','Archive sample'):''}</div>
 <div id="vision10" role="status"></div><div id="quickRead"></div><div id="lineTools">${lineTools()}</div>`:`<div class="no-photo">${ic('scan',46)}<h3>${T('Safları gösteren bir kare seç','Select a photo of prayer rows')}</h3><p>${T('Mihrap duvarı, iki dik kenar ve halı şeritleri aynı karede görünmeli.','Look for a front wall, two vertical edges and the carpet rows.')}</p></div>`}
 <div id="strip">${sourceList()}</div><div class="lab-tools">${lb('discover',ic('search',17)+T('Commons’ta tara','Find on Commons'),'subaction')}${lb('upload',ic('photo',17)+T('Fotoğraf seç','Open photo'),'subaction')}</div>
 <input type="file" id="fromdevice" multiple hidden accept="image/png,image/webp,image/jpeg"><div id="lab-status" role="status"></div>
 <div class="tip">${T('Aday görselleri cami adı, çekim tarihi ve mihrap konumuyla karşılaştır. Yerel fotoğraflar cihazında işlenir.','Verify the mosque, date and mihrab. Local photos stay on your device.')} ${link('https://commons.wikimedia.org/wiki/Special:MediaSearch?type=image&search='+encodeURIComponent((p.wiki.en||p.n)+' interior '+loc5(p)),T('Kaynakları aç ↗','Open sources ↗'))}</div>
 ${!work.sample?lb('example',T('Şehzade Camii örneğini incele','Explore Şehzade Mosque example')+ic('next',16),'example'):''}`
}
function bindInput(html,key){return html.replace('<input',`<input data-key="${key}"`)}
function check(key,s){return `<label class="lab-check"><input type="checkbox" data-key="${key}" ${work[key]?'checked':''}>${s}</label>`}
function photoInputs(){
 const w=work,o=w.photos[w.index],hint=o?.focusHint94;
 const help=Number.isFinite(hint)?T('Sensör verisinden tahmin','Sensor-based estimate')+' · '+format(hint).slice(0,-1)+' mm. '+T('Kırpma veya ölçekleme sonucu değiştirebilir. Yalnız doğruladıysan gir.','Cropping or resizing can change this value. Enter only if verified.'):
 Number.isFinite(o?.f)?T('Kaynakta kayıtlı 35 mm eşdeğeri','Source 35 mm equivalent')+' · '+o.f+' mm':'';

 return `<div class="lab-fields">${bindInput(field(T('Odak · 35 mm eşd.','35 mm equiv.'),'focal',w.f,12,250,'mm'),'f')}${bindInput(field(T('Bağımsız yön °','True bearing °'),'bearing',w.ref,0,359.99),'ref')}${bindInput(field(T('Yön hatası ±°','Error ±°'),'bound',w.err,.1,90),'err')}</div>
 ${help?'<div class="tip">'+help+'</div>':''}
 <div class="tip">${T('Yön boşken yalnızca saf ile duvar arasındaki açı hesaplanır. Coğrafi yön için mihrap duvarına dik yönü gerçek kuzeyden ölçüp hata payını gir.','Leave bearing blank for a relative angle. For a geographic result, independently measure the front wall normal from true north and enter its uncertainty.')}</div>
 ${check('side',T('Referans kenarı yan duvarda','Reference is on the side wall'))}${check('flip',T('Mihrap karşı yönde · 180°','Reverse facing · 180°'))}`
}
function commonInputs(){
 const w=work;return `<div class="lab-fields pair">${lbl(T('Çekim / ölçüm','Observed'),`<input data-key="date" type="date" value="${esc(w.date||'')}">`)}${lbl(T('Kaynak','Source'),`<input data-key="source" type="url" value="${esc(w.source||'')}" placeholder="https://…">`)}</div>
 ${w.mode===0?check('niche16',w.side?T('Yan duvara paralel ibadet yönünü bağımsız olarak ölçtüm.','I independently measured the facing parallel to the side wall.'):T('Mihrap duvarına dik yönü bina tahmininden bağımsız ölçtüm.','I measured the wall normal independently of the footprint.')):''}
 ${check('confirmed',T('Yapıyı, kuzey referansını ve mihrabın hangi tarafta olduğunu kontrol ettim.','I checked the site, true north and direction of the mihrab.'))}
 <button class="primary" id="saveLab" data-a="lab-save">${ic('bookmark',17)}${T('Ölçümü kaydet','Save reading')}</button><div id="save-message" role="status"></div>`
}
function directView(){
 return `<div class="reader"><i>${ic('compass',30)}</i><h3>${T('Sahadan ölçüm','Field reading')}</h3><p>${T('Gerçek kuzeyden saat yönünde ölç. Saf çizgisi için soldan sağa, mihraba bakarken ölçülen açıyı kullan. İbadet yönü bu açıdan 90° çıkarılarak bulunur.','Use true north, clockwise. For a row, measure left to right while facing the mihrab. The facing direction is 90° less.')}</p>
 ${check('row',T('Saf çizgisini ölçtüm','I measured along the row'))}
 <div class="lab-fields pair">${bindInput(field(T('Ölçülen açı °','Reading °'),'direct',work.direct,0,359.99,'0–359,9'),'direct')}${bindInput(field(T('Ölçüm hatası ±°','Error ±°'),'bound',work.directErr,.1,90,'±°'),'directErr')}</div>
 ${lbl(T('Ölçüm notu','Note'),`<input data-key="note" value="${esc(work.note||'')}" maxlength="220" placeholder="${T('Cihaz, yöntem, konum…','Device, method, position…')}">`)}
 ${check('flip',T('Yönü 180° çevir','Reverse direction by 180°'))}</div>`
}
function recordsView(p){
 let list=archiveFor(p);
 return `<div class="reader"><h3>${T('İç mekan kayıtları','Interior readings')}</h3><p>${T('Kayıtlar bu tarayıcıda tutulur. Farklı tarihlerdeki halı düzenleri değişmiş olabilir.','Records are local. Carpet layouts can change over time.')}</p>
 ${confidence11(p)}${seriesView22(p)}${compareView16(p)}${list.length?list.map((r,i)=>`<div class="obsrow"><div><strong>${Optics.check22(r).relative92?T('Bağımsız yön eksik','No independent bearing'):format(r.axis)+' ± '+format(r.uncertainty)}</strong><small>${esc(r.date)} · ${r.frame!=null?T('Video','Video')+' · '+Number(r.frame).toFixed(2)+' s':r.lines?T('Fotoğraf','Photo'):T('Saha','Field')} ${link(r.source||'',T('Kaynak ↗','Source ↗'))}</small><small>${esc(r.note||r.title||'')}</small></div>${lb('delete:'+i,ic('x',17),'',T('Ölçümü kaldır','Remove reading'))}</div>`).join(''):`<p>${T('Henüz bir ölçüm kaydetmedin.','No readings saved yet.')}</p>`}
 ${lb('mode:0',ic('plus',17)+T('Fotoğrafı incele','Measure photo'),'subaction')}${lb('mode:1',ic('compass',17)+T('Ölçüm gir','Field reading'),'subaction')}</div>`
}


function methodInfo(){
 return `<details class="explain"><summary>${T('Nasıl hesaplanıyor?','How it works')}</summary>
 <p>${T('İki düşeyin kaçış noktası ile 35 mm eşdeğerinden zemin normali tahmin edilir. Her çizginin kamera düzlemi bu normale dik zeminle kesiştirilir. Saf ile duvar arasındaki düzeltilmiş fark, bağımsız ölçülen referans yönüne eklenir. Saf çizgisi iki yönlüdür. Hangi yöne bakıldığını mihrap belirler.','Two verticals and a 35 mm equivalent focal length define the floor normal. Intersecting each viewing plane with the floor gives its direction. The row-to-wall rotation adjusts the independently measured reference bearing. Use the mihrab to resolve the 180° ambiguity.')}</p>
 <p>${T('Düz lens, merkezde optik eksen, yatay zemin ve bina ekseniyle uyumlu bir duvar varsayılır. Kırpılmış, panoramik, balık gözü veya perspektifi düzeltilmiş fotoğraflar uygun olmayabilir. Çizgiler kullanıcı tarafından işaretlenir.','Assumes a rectilinear lens, centered principal point, level floor and an aligned reference wall. Avoid cropped, panoramic, fisheye or perspective-corrected images. Mark lines by hand.')}</p>
 <p>${T('Safların ortancası kullanılır. 480 denemede uç noktalar ±%0,3 (en az 1,5 px), görüntü merkezi ±%1 ve odak ±%5 oynatılır. En büyük deneysel değişim, saflar arası en büyük fark ve referans hatası toplanır. Bu bir duyarlılık deneyi, istatistiksel güven düzeyi vermez.','Uses the median row rotation. 480 tests perturb endpoints by ±0.3% (at least 1.5 px), center by ±1% and focus by ±5%. The largest observed change, row spread and reference error are added. This sensitivity range has no statistical confidence level.')}</p>
 <p>${T('Kayıtlarda her kaynağın aralığı korunur. Aralıklar ayrışırsa karar durdurulur. ±','Across saved sources we keep the full range. Disjoint ranges suspend classification. ±')}${tol}° ${T('eşiği uygulama tercihidir. Tarihli bir ölçüm bugünkü düzeni kanıtlamaz.','is a display setting. A dated photo cannot establish today’s layout.')}</p>
 ${link('https://visionbook.mit.edu/3d_scene_understanding_single_view.html','MIT · Single View Metrology ↗')}</details>`
}
function drawMarks(){
 const {lines,w,h,which,tmp}=work,svg=$('#marks');if(!svg||!w)return;
 svg.setAttribute('viewBox',`0 0 ${w} ${h}`);
 const r=Math.max(w,h)*.006;
 const spot=(x,y,i)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${lineColor(i)}" stroke="#17181e" stroke-width="${r*.26}"/>`;
 svg.innerHTML=inspection10.marks()+lines.map(([x,y,a,b],i)=>`<g opacity="${i===which?1:.85}"><path d="M${x} ${y}L${a} ${b}" stroke="#0005" stroke-width="${r*.94}"/><path d="M${x} ${y}L${a} ${b}" stroke="${lineColor(i)}" stroke-width="${r*(i===which?.61:.44)}" ${i<2?`stroke-dasharray="${r*2} ${r}"`:''}/>${spot(x,y,i)}${spot(a,b,i)}</g>`).join('')+(tmp?spot(...tmp,which):'');
}
function updateMarks(){
 $('#lineTools').innerHTML=lineTools();drawMarks();recalc();inspection10.render()
}
function markPoint(e){
 const w=work,rect=$('#marks').getBoundingClientRect(),pt=[(e.clientX-rect.left)*w.w/rect.width,(e.clientY-rect.top)*w.h/rect.height].map(x=>Math.round(x*10)/10);
 if(!w.w)return;
 if(w.tmp){
  if(Math.hypot(pt[0]-w.tmp[0],pt[1]-w.tmp[1])<3)return;
  wChange();w.undo={lines:w.lines.slice(),which:w.which};
  w.lines[w.which]=[...w.tmp,...pt];w.tmp=null;
  if(w.lines.length<4)w.which=w.lines.length;
 }else w.tmp=pt;
 updateMarks()
}
function dialView(p,axis){
 const b=baseBearing(p),q=p.q,m=(ang,r)=>svgPoint(linePoint(ang-q,r));
 const ray=(a,l,c,style='')=>`<path d="M0 0 L${m(a,l)}" stroke="${c}" stroke-width="2" stroke-linecap="round" ${style}/>`;
 const ticks=Array.from({length:37},(_,i)=>`<path d="M${m(q+i*5-90,81)} L${m(q+i*5-90,i%3?85:90)}" stroke="currentColor" opacity=".42"/>`).join('');
 return `<svg class="meter" viewBox="${axis!=null&&Math.abs(Optics.diff(axis,q))>108?'-151 -115 302 201':'-151 -115 302 146'}" aria-hidden="true">${ticks}<path d="M${m(q-tol,77)} A77 77 0 0 1 ${m(q+tol,77)} L0 0Z" fill="currentColor" opacity=".055"/><path d="M-94 0H94" stroke="currentColor" opacity=".14"/>
 ${ray(q,97,'currentColor')}<path d="M0 -104L5 -94H-5Z" fill="currentColor"/>${b==null?'':ray(b,78,'var(--blue)','stroke-dasharray="4 4"')}
 ${axis==null?'':ray(axis,70,'#fc5b43','opacity=".98"')+`<circle transform="translate(${m(axis,70)})" r="4" fill="#fc5b43"/>`}
 <circle r="4" fill="currentColor" stroke="var(--light)" stroke-width="2"/></svg>`
}
function recalc(){
 const w=work,p=w.p;
 let a=null,issue='';
 if(w.mode===0&&w.index>=0){
  if(w.tmp||w.lines.length<4||w.which>=w.lines.length)issue=T('İki düşey, bir duvar ve en az bir saf çiz.','Mark two verticals, a wall and a row.');
  else if(w.lines[2]===w.autoWall10)issue=T('Mavi çizgiyi kontrol et. Duvarı seç ve mihrap duvarına paralel iki noktayı işaretle.','Check the blue line. Select Wall and mark two points parallel to the mihrab wall.');
  else if(!w.f)issue=T('35 mm eşdeğer odak uzaklığı gerekli.','35 mm equivalent focal length required.');
  else if(w.w)try{const input={...w,ref:w.ref===''?0:w.ref};a=Optics.solve(input);if(!Optics.plan(input))a={...a,unstable:true}}catch(e){issue=({input:T('Odak 12–250 mm, yön 0–360° ve hata 0,1–90° olmalı.','Check lens, bearing and error.'),length:T('Daha uzun çizgiler seç.','Use longer lines.'),vertical:T('İki ayrı düşey kenar seç.','Choose distinct vertical edges.')})[e.message]||T('Perspektif çözülemedi. Çizgileri kontrol et.','Unstable geometry. Check lines.')}
 }else if(w.mode===1){
  if(Number.isFinite(w.direct)&&w.direct>=0&&w.direct<360&&w.directErr>=.1&&w.directErr<=90)a={axis:Optics.wrap(w.direct-(w.row?90:0)+(w.flip?180:0)),uncertainty:w.directErr};
  else issue=T('Açı ve ölçüm hata payını gir.','Enter a reading and its uncertainty.')
 }
 w.result=a;
 const relative=w.mode===0&&a&&(!w.niche16||!Number.isFinite(w.ref));
 const e=w.mode===2?resultFor(p):relative?{kind:'unknown'}:Optics.evaluate(a?[{...a,confirmed:w.confirmed}]:[],p.q,tol);
 const axis=e.kind==='conflict'||e.kind==='unknown'?null:e.axis;
 const cells=[[T('Kıble','Qibla'),p.q],[T('Dış eksen','Exterior'),baseBearing(p)],[T('İç yön','Interior'),axis]];
 $('#outcome').innerHTML=`<div class="lab-meter">${dialView(p,axis)}
 <div class="lab-headings">${cells.map(([s,v])=>`<div><small>${s}</small><strong>${v==null?'—':format(v)}</strong></div>`).join('')}</div></div>
 <div class="verdict ${e.kind}"><b>${stateLabel(e.kind)}</b><span>±${tol}°</span></div>
 ${axis!=null?`<div class="reading"><span>${T('İç yönün kıbleden sapması','Interior deviation')}</span><strong>${format(e.gap)}</strong></div>
 <div class="reading"><span>${T('Sapma aralığı','Deviation range')}</span><b>${format(e.low)} – ${format(e.high)}</b></div>
 <div class="reading"><span>${T('İç yön − dış eksen','Inside − outside')}</span><b>${Number.isFinite(p.baseAxis)?signed(Optics.ax(axis-p.baseAxis)):'—'}</b></div>`:''}
 ${a?.values?`<div class="tip">${T('Duvara göre saf farkları','Rows vs. wall')} · ${a.values.map(signed).join(' / ')}<br>${T('Duyarlılık','Sensitivity')} ±${format(a.uncertainty)} · 480 ${T('deneme','trials')}</div>`:''}
 ${a?.values? `<div class="tip"><b>${T('Zemin · üstten görünüm','Floor · overhead view')}</b>
 <canvas id="plane14" width="540" height="238" style="width:100%;border-radius:12px;margin:8px 0" aria-label="${T('Mavi referans, mercan saf çizgileri','Blue reference, coral rows')}"></canvas>
 ${T('Mavi çizgi referansı, mercan çizgiler safları gösterir. Tüm noktaların aynı düzlemde olduğu varsayılır. Ufka yakın çizgilerde görünüm gizlenir.','Blue reference and coral rows assume coplanar points. The view is hidden near the horizon.')}</div>`:''}
 ${w.mode===0&&w.sample?`<div class="tip sample">${T('2008 arşiv fotoğrafı. Mihrap önündeki basamağın duvara paralel olduğu varsayıldı. Güncel saha doğrulaması gerekir.','2008 archive photo with preset lines and a map reference. Current field verification is needed.')}</div>`:''}
 ${issue?`<div class="tip">${issue}</div>`:''}`;
 if(a?.values)floorPlan14(w);
 const quick=$('#quickRead');if(quick)quick.innerHTML=relative&&!a.unstable?'<div class="tip">'+(w.sample&&!w.changed?T('Örnek çizimler','Preset lines'):T('Seçili çizimler','Current marks'))+' · '+T('Saf − duvar','Row vs. wall')+' '+signed(a.delta)+' · '+T('Kuzey referansı yok','No north reference')+'</div>':axis==null?'':`<div class="verdict ${e.kind}"><b>${stateLabel(e.kind)}</b><span>${T('İç yön','Interior')} ${format(axis)} · ${diffLabel()} ${format(e.gap)}</span></div>`;
 const save=$('#saveLab');if(save)save.disabled=!a||!w.confirmed||!!a.unstable||!!relative;
 const msg=$('#save-message');if(msg)msg.textContent=relative?T('Yalnızca göreli açı. Kayıt için bağımsız yön gerekli.','Relative only. An independent bearing is required to save.'):a?.unstable?T('Çizgi uyumu yetersiz. Referansları kontrol et.','Unstable fit. Recheck lines.'):'';
}
function persistLab(list){
 const p=work.p,candidate={...safDB,[dbKey(p)]:list};
 try{localStorage.setItem('qible-saf-3',JSON.stringify(candidate))}catch{return false}
 safDB[dbKey(p)]=list;cardUI();paint();if(dlg.open&&modal==='detail')showDetail(section);return true
}
function saveReading(){
 const w=work,o=w.photos[w.index],a=w.result;
 if(!w.confirmed||!a||a.unstable||w.mode===0&&(!w.niche16||!Number.isFinite(w.ref)||w.lines[2]===w.autoWall10))return;
 const msg=t=>$('#save-message').textContent=t;
 if(!w.date||w.date>new Date().toLocaleDateString('sv-SE',{timeZone:'Europe/Istanbul'}))return msg(T('Geçerli bir çekim veya ölçüm tarihi gir.','Enter a valid observation date.'));
 if(w.source&&!validUrl(w.source))return msg(T('Kaynak adresini kontrol et.','Check source URL.'));
 const source=validUrl(w.source),item={...a,confirmed:true,date:w.date,source,note:w.note||'',flip:w.flip,ts:Date.now(),reference:baseBearing(w.p)};
 if(w.mode===0)Object.assign(item,{north92:true,niche16:!!w.niche16&&!w.side,lines:w.lines.map(l=>l.slice()),w:w.w,h:w.h,f:w.f,ref:w.ref,err:w.err,side:w.side,title:photoTitle(o),frame:o.frame,video:o.video,hash:o.hash,credit:o.by,license:o.license,original:o.url,assisted:!!w.assisted11});
 else Object.assign(item,{direct:w.direct,row:!!w.row});
 const list=archiveFor(w.p);
 if(list.some(s=>item.hash&&item.hash===s.hash||item.video&&item.video===s.video||item.original&&item.original===s.original||item.lines&&s.lines&&source&&(canonical(source)||source)===(canonical(s.source)||s.source)||item.date===s.date&&item.axis===s.axis&&source===s.source))return msg(T('Bu kaynak zaten kayıtlı. Yenilemek için önce eski kaydı kaldır.','Already recorded. Remove the previous entry to replace it.'));
 if(!persistLab([item,...list]))return msg(T('Tarayıcı kaydı engelledi.','Storage unavailable.'));
 w.mode=2;renderLab()
}
function methodExport(p){
 const r={version:7,series22:Optics.series22(archiveFor(p),p.q,tol),comparison16:Optics.compare16(archiveFor(p).map(Optics.check22),p.baseAxis),mosque:p.n,id:dbKey(p),location:[p.lat,p.lng],qibla:p.q,outer:baseBearing(p),tolerance:tol,records:archiveFor(p),result:resultFor(p),legacy:getInteriorEvidenceList(p),method:'True north clockwise degrees. Vertical vanishing point, plane intersection, median of row rotations. Sensitivity, not a statistical interval.'};
 const a=document.createElement('a');a.download='qible-saf-'+p.id+'.json';a.href=URL.createObjectURL(new Blob([JSON.stringify(r,null,2)],{type:'application/json'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000)
}


// Read only the equivalent focal length. All offsets stay inside their EXIF chunk.
function localFocus94(buf){
 try{
  const v=new DataView(buf),end=v.byteLength,u=i=>v.getUint32(i);
  function exif(t,limit){
   if(t+6<=limit&&u(t)===0x45786966&&v.getUint16(t+4)===0)t+=6;
   if(t+8>limit)return null;
   const order=v.getUint16(t),le=order===0x4949;
   if(!le&&order!==0x4d4d)return null;
   const word=i=>v.getUint16(t+i,le),long=i=>v.getUint32(t+i,le);
   if(word(2)!==42)return null;
   function tag(pos,id,type){
    if(pos<8||t+pos+2>limit)return null;
    const n=word(pos);
    if(n>1024||t+pos+2+12*n>limit)return null;
    for(let j=0;j<n;j++){
     const k=pos+2+12*j;
     if(word(k)===id&&word(k+2)===type&&long(k+4)===1)return type===3?word(k+8):long(k+8)
    }
   }
   const dir=tag(long(4),0x8769,4),f=dir&&tag(dir,0xa405,3);
   return f>=12&&f<=250?f:null
  }
  if(v.getUint16(0)===0xffd8){
   for(let a=2;a+4<=end&&v.getUint8(a)===255;){
    if(v.getUint8(a+1)===255){a++;continue}
    const id=v.getUint8(a+1),next=a+2+v.getUint16(a+2);
    if(id===218||id===217||next<a+4||next>end)break;
    if(id===225&&a+10<=next&&u(a+4)===0x45786966&&v.getUint16(a+8)===0)return exif(a+10,next);
    a=next
   }
  }else if(u(0)===0x89504e47&&u(4)===0x0d0a1a0a){
   for(let a=8;a+12<=end;){
    const next=a+12+u(a);if(next>end||u(a+4)===0x49454e44)break;
    if(u(a+4)===0x65584966)return exif(a+8,next-4);
    a=next
   }
  }else if(u(0)===0x52494646&&u(8)===0x57454250){
   const limit=8+v.getUint32(4,true);if(limit>end)return null;
   for(let a=12;a+8<=limit;){
    const n=v.getUint32(a+4,true),next=a+8+n;if(next>limit)break;
    if(u(a)===0x45584946)return exif(a+8,next);
    a=next+(n%2)
   }
  }
 }catch{}
 return null
}
async function loadLocal(file,metadata={}){
 if(!file)return;
 const w=work,msg=$('#lab-status');
 if(file.size>32*1024*1024||!/^image\/(jpeg|png|webp)$/.test(file.type)){msg.textContent=T('32 MB altında JPEG, PNG veya WebP seç.','Use JPEG, PNG or WebP under 32 MB.');return}
 try{
 const bytes=await file.arrayBuffer(),hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))).map(n=>n.toString(16).padStart(2,'0')).join('');
 if(work!==w||!labNode.open)return;
 if(w.photos.some(o=>o.hash===hash)){$('#lab-status').textContent=T('Bu görsel zaten eklendi.','Photo already added.');return}
 const img=URL.createObjectURL(file);if(work!==w){URL.revokeObjectURL(img);return}
 w.local.push(img);
 const photo=new Image();photo.src=img;await photo.decode();
 if(work!==w)return;
 w.photos.push({...metadata,img,hash,f:localFocus94(bytes),local:true});pickPhoto(w.photos.length-1)
 }catch{msg.textContent=T('Görsel okunamadı.','Cannot read image.')}
}
const cleanMeta=s=>String(s||'').replace(/<[^>]*>/g,'').replace(/\s+/g,' ').trim().slice(0,100);
async function discover(btn){
 const w=work,p=w.p,target=$('#lab-status');
 if(btn.disabled)return;
 btn.disabled=true;target.textContent=T('Commons · Ad, kategori ve konum taranıyor…','Searching Commons by name, category and location…');
 const {add,failed,total}=await photos7(p,selected,w.photos);
 if(w!==work||!labNode.open)return;
 for(const o of add)if(!w.photos.some(x=>x.url===o.url||o.hash&&x.hash===o.hash))w.photos.push(o);
 if(!target.isConnected)return;
 btn.disabled=false;if($('#strip'))$('#strip').innerHTML=sourceList();
 target.textContent=failed===total?T('Commons yanıt vermedi.','Commons unavailable.'):(failed?T('Kısmi sonuç · ','Partial · '):'')+add.length+T(' yeni aday. Yapı ve çekim tarihini doğrula.',' new candidates. Verify location and date.')
}
async function photos7(p,index,photos,signal){
 const topic=p.wiki.commons||p.wiki.en||p.n;
 const known=new Set(photos.flatMap(x=>[x.url,x.hash,x.title||x.file?.slice(5)])),found=[];
 const info={action:'query',format:'json',origin:'*',prop:'imageinfo',iiprop:'url|sha1|size|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|DateTimeOriginal|ImageDescription'};
 const category=Evidence9.sites.find(x=>x[1]===dbKey(p))?.[6]||p.wiki.commons;
 const requests=[{generator:'search',gsrsearch:topic+' '+loc5(p)+' interior mihrab',gsrlimit:14,gsrnamespace:6},{generator:'geosearch',ggscoord:p.lat+'|'+p.lng,ggsradius:140,ggsnamespace:6,ggslimit:20}];
 if(category)requests.push({generator:'categorymembers',gcmtitle:'Category:Interior of '+category,gcmtype:'file',gcmlimit:18});
 const results=await Promise.allSettled(requests.map(async request=>{
 const r=await fetch('https://commons.wikimedia.org/w/api.php?'+new URLSearchParams({...info,...request}),{signal:signal?AbortSignal.any([signal,AbortSignal.timeout(12500)]):AbortSignal.timeout(12500)});
 const j=await r.json();if(!r.ok||j.error)throw Error('commons');return Object.values(j.query?.pages||{})
 }));
 if(signal?.aborted)throw Error('cancel');
 for(const r of results)for(const page of r.value||[]){
 const f=page.imageinfo?.[0];if(!f?.thumburl||!/\.(jpg|jpeg|png|webp)$/i.test(page.title))continue;
 const val=k=>cleanMeta(f.extmetadata?.[k]?.value),title=page.title.slice(5),text=norm(title+' '+val('ImageDescription'));
 const license=val('LicenseShortName');
 if(!/^(CC BY|CC0|Public domain)/.test(license)||[f.sha1,f.descriptionurl,title].some(k=>k&&known.has(k))||!/(interior|mihrab|prayer|carpet|minbar|namaz|ic mekan|ici|hali |inside|mihrap|محراب|سجاد|مصلى|داخلي|من الداخل)/.test(text)||/(ceiling|dome|courtyard|exterior|kubbe|avlu|panorama|fisheye)/.test(text))continue;

 const camera=Discovery12.camera94(f,dateOf);
 const url=validUrl(f.thumburl).split('?')[0];if(!Evidence9.photo(url))continue;
 known.add(f.sha1);known.add(title);
 const date=camera.date;
 if(!keep([index+1,dbKey(p),p.n,p.wiki.en||p.n],{title:title+' '+val('ImageDescription'),dateHint:date,provider:'commons'}))continue;
 found.push({url:f.descriptionurl,title,hash:f.sha1,img:url,license,by:val('Artist')||'Wikimedia Commons',link:val('LicenseUrl'),...camera,score:(camera.f?3:0)+(/carpet|prayer|mihrap|mihrab/.test(text)?3:0)+(+camera.date.slice(0,4)||0)*.001})
 }
 const add=found.sort((a,b)=>b.score-a.score).slice(0,10);
 const failed=results.filter(r=>r.status==='rejected').length,total=results.length;
 if(failed<total){
  const memo=read('commons5',{}),key=dbKey(p),prev=memo[key]?.rows||[];
  const rows=Array.from(new Map([...add,...prev].map(o=>[o.url,o])).values()).slice(0,16);
  memo[key]={at:Date.now(),rows,failed,total};
  write('commons5',Object.fromEntries(Object.entries(memo).sort((a,b)=>b[1].at-a[1].at).slice(0,24)))
 }
 return {failed,total,add}
}
function closeLab(){
 labNode.close();if(/-(saf|kaynak)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+'#'+(selected+1)+'-'+tol+(orbitUI.active?'-3d':''))
}
labNode.addEventListener('cancel',e=>{e.preventDefault();closeLab()});
labNode.addEventListener('close',()=>{if(!labNode.open){work?.local.forEach(u=>URL.revokeObjectURL(u));work=null}});
document.addEventListener('click',e=>{
 const btn=e.target.closest('[data-a]'),a=btn?.dataset.a||'';
 if(a==='lab'){startLab(selectedPlace());return}
 if(e.target===labNode){closeLab();return}
 if(!work||!a.startsWith('lab-'))return;
 const [act,id]=a.slice(4).split(':'),w=work;
 if(act==='close')closeLab();
 if(act==='example'){w.local.forEach(u=>URL.revokeObjectURL(u));if(dlg.open)dlg.close();moveTo(6);startLab(selectedPlace())}
 if(act==='mode'){
 if(+id===w.mode)return;
 w.mode=+id;w.niche16=false;w.confirmed=false;w.flip=false;w.note='';
 if(w.mode===1){w.source='';w.date='';w.row=false;w.direct='';w.directErr=''}
 if(w.mode===0){const o=w.photos[w.index];w.source=o?.url||'';w.date=o?.date?.match(/^\d{4}-\d\d-\d\d$/)?.[0]||''}
 renderLab()
 }
 if(act==='pick'){if(+id!==w.index)pickPhoto(+id)}
 if(act==='line'){w.which=Math.min(w.lines.length,+id);w.tmp=null;updateMarks()}
 if(act==='add'){w.which=w.lines.length;w.tmp=null;updateMarks()}
 if(act==='snap')fitRows();
 if(act==='zoom')zoomPhoto();
 if(act==='restore')pickPhoto(w.index);
 if(act==='reset'){wChange();w.undo={lines:w.lines.slice(),which:Math.min(w.which,w.lines.length)};w.lines=[];w.which=0;w.tmp=null;updateMarks()}
 if(act==='undo'){wChange();if(w.tmp)w.tmp=null;else if(w.which===w.lines.length&&w.lines.length>=4)w.which--;else if(w.undo){Object.assign(w,w.undo);w.undo=null}else if(w.lines.length){w.lines.pop();w.which=w.lines.length}updateMarks()}
 if(act==='discover')discover(btn);
 if(act==='upload')$('#fromdevice').click();
 if(act==='save')saveReading();
 if(act==='delete'){if(persistLab(archiveFor(w.p).filter((_,i)=>i!==+id)))renderLab()}
 if(act==='export')methodExport(w.p);
});
function tryLabLink(){if(/^#\d+-\d+-saf$/.test(location.hash)&&!labNode.open&&!selectedPlace().aux)startLab(selectedPlace())}



// Search close to a marked row for a sustained stripe with contrasting sides.
// Both edges must have support. A local maximum is a suggestion, never a new source.
function fitRows(){
 const w=work,img=$('#sourcephoto'),msg=$('#snapMsg');
 const scale=Math.min(1,1280/Math.max(w.w,w.h)),can=document.createElement('canvas');
 const W=can.width=Math.round(w.w*scale),H=can.height=Math.round(w.h*scale);
 const ctx=can.getContext('2d',{willReadFrequently:true});let pixels;
 try{ctx.drawImage(img,0,0,W,H);pixels=ctx.getImageData(0,0,W,H).data}catch{msg.textContent=T('Piksel erişimi kapalı. Çizgileri elle düzelt.','Pixel access unavailable. Adjust by hand.');return}
 const pos=(x,y)=>4*(Math.round(y)*W+Math.round(x)),radius=Math.max(3,Math.round(Math.max(W,H)*.008));
 w.undo={lines:w.lines.slice(),which:w.which};let count=0;
 for(let j=3;j<w.lines.length;j++){
  let [x,y,X,Y]=w.lines[j].map(z=>z*scale);
  const len=Math.hypot(X-x,Y-y),nx=(y-Y)/len,ny=(X-x)/len;
  let best=0,revised;
  for(let a=-radius;a<=radius;a++)for(let b=-radius;b<=radius;b++)for(let d of [3,5,8,12,16]){
   let sum=0,cnt=0;
   for(let i=0;i<64;i++){
    let t=(i+.5)/64,off=a*(1-t)+b*t,u=x*(1-t)+X*t+nx*off,v=y*(1-t)+Y*t+ny*off;
    if(u<d+1||v<d+1||u>=W-d-1||v>=H-d-1)continue;
    const c=pos(u,v),l=pos(u-d*nx,v-d*ny),r=pos(u+d*nx,v+d*ny);
    let dot=0;for(let k=0;k<3;k++)dot+=(pixels[c+k]-pixels[l+k])*(pixels[c+k]-pixels[r+k]);
    const score=Math.sqrt(Math.max(0,dot/3));if(score>14)cnt++;
    sum+=Math.min(score,74)
   }
   const quality=sum/64-(Math.abs(a)+Math.abs(b))*.44;
   if(cnt>=37&&quality>best){best=quality;revised=[x+a*nx,y+a*ny,X+b*nx,Y+b*ny].map((v,i)=>Math.max(0,Math.min(i%2?w.h:w.w,+(v/scale).toFixed(1))))}
  }
  if(best>16){w.lines[j]=revised;count++}
 }
 if(count){w.tmp=null;w.changed=true;clearConfirm();updateMarks()}
 $('#snapMsg').textContent=count?count+T(' şerit eşleşti. Uçları kontrol et veya geri al.',' stripes matched. Review or undo.'):T('Belirgin çift kenar bulunamadı. Çizgiler korundu.','No clear stripe detected. Lines unchanged.')
}
function interiorMark(p,r){
 if(!archiveFor(p).length)return '';
 const e=resultFor(p);
 if(e.kind==='conflict'||e.axis==null)return '';
 const c=e.kind==='outside'?'var(--bad)':e.kind==='inside'?'var(--good)':'#b07819';
 return `<g transform="rotate(${e.axis})"><path d="M0 0V${-r*.83}" stroke="var(--paper)" stroke-width="5"/><path d="M0 0V${-r*.83}" stroke="${c}" stroke-width="2.8"/><rect x="-5" y="${-r*.83-5}" width="10" height="10" rx="2" fill="${c}" stroke="var(--paper)" stroke-width="1.6"/></g>`
}
function clearConfirm(){
 work.niche16=false;const n=labNode.querySelector('[data-key=niche16]');if(n){n.checked=false;n.disabled=false}
 work.confirmed=false;const c=labNode.querySelector('[data-key=confirmed]');if(c)c.checked=false
}
function zoomPhoto(){
 const box=$('#drawing'),img=$('#sourcephoto'),w=work;
 if(!img.naturalWidth)return;
 w.zoom=!w.zoom;
 const ww=img.clientWidth,hh=img.clientHeight;
 if(w.zoom){
  box.style.height=hh+'px';img.style.width=ww*2.5+'px';box.classList.add('enlarge');
  box.scrollLeft=ww*.75;box.scrollTop=hh*(w.which>=2?1.5:.75)
 }else{box.style.height='';img.style.width='';box.classList.remove('enlarge')}
 $('#zoomPhoto').innerHTML=ic(w.zoom?'minus':'plus',17);
}
function confidence11(p){
 const r=resultFor(p);
 const reasons={
  empty:T('İki ayrı çekim gününden ölçüm ekle veya sahadaki yönü kaydet.','Add measurements from two days or a field reading.'),
  reference:T('Eski fotoğrafta bağımsız yön doğrulanmamış.','Legacy photo lacks an independent bearing.'),
  single:T('İkinci bir çekim gününden ölçüm bekleniyor.','Waiting for a reading from a second day.'),
  invalid:T('Ölçü değerlerini kontrol et.','Check the readings.'),
  unverified:T('Çekim tarihi, yön veya kararlılık kontrolü gerekli.','Verify date, direction and stability.'),
  wide:T('Açı aralığı geniş. Yeni bir referans gerekli.','Wide angular range. Add another reference.'),
  conflict:T('Ölçüm aralıkları çakışmıyor. Kaynakları incele.','Disjoint ranges. Review the sources.'),
  field:T('Saha ölçümü hesaba katıldı.','Includes a field measurement.'),
  agreement:T('Farklı günlerin ölçümleri örtüşüyor.','Readings from different days overlap.')
 };
 return `<section class="score11"><div><strong>${T('Kanıt puanı','Evidence score')}</strong><b>${r.score}<small> / 100</small></b></div>
 <progress max="100" value="${r.score}" aria-label="${T('Kanıt puanı','Evidence score')}"></progress>
 <div>${archiveFor(p).length} ${T('kayıt','records')} · ${r.groups} ${T('ölçüm grubu','groups')}${r.axis==null?'':' · ±'+format(r.width)}</div>
 ${r.drift==null?'':`<p>${T('Gruplar arası fark','Group spread')} · ${format(r.spread)}<br>${T('Bir grubu çıkarınca en büyük yön değişimi','Maximum shift if one group is removed')} · ${format(r.drift)}</p>`}
 <p>${reasons[r.reason]}</p>
 <details><summary>${T('Puan nasıl hesaplanıyor?','Scoring')}</summary><p>${T('Aynı gün, dosya, bağlantı veya videoya ait kayıtlar bir oy sayılır. Kaynak çeşitliliği 40, açı belirsizliği 35 ve gruplar arası uyum 25 puan getirir. Tek fotoğraf grubu en çok 49 puan alır. Saha ölçümü tek başına kullanılabilir. En az 60 puan, en çok 15° belirsizlik ve 8° grup farkı gerekir. Çelişki yönü gizler. Puan olasılık ifade etmez.','Same date, file, URL or video counts once. Support contributes 40, precision 35 and agreement 25 points. A single photo group is capped at 49. A field reading may stand alone. Requires at least 60 points, uncertainty up to 15° and group spread up to 8°. Conflicts hide results. This is a heuristic score, not a probability.')}</p></details></section>`
}
function floorPlan14(w){
 const node=$('#plane14'),img=$('#sourcephoto');
 if(!node)return;
 const plan=Optics.plan(w);
 if(!plan){node.hidden=true;return}
 const {segments,back}=plan,points=segments.flat();
 const xs=points.map(p=>p[0]),ys=points.map(p=>p[1]),mid=a=>(Math.min(...a)+Math.max(...a))/2;
 const width=540,height=238,k=Math.min((width-46)/(Math.max(...xs)-Math.min(...xs)),(height-42)/(Math.max(...ys)-Math.min(...ys)));
 const x0=mid(xs)-width/2/k,y0=mid(ys)-height/2/k;
 const ctx=node.getContext('2d');
 ctx.fillStyle='#20222b';ctx.fillRect(0,0,width,height);
 // Texture is optional. Cross-origin canvases can still show measured geometry.
 if(img?.naturalWidth)try{
  const src=document.createElement('canvas'),g=src.getContext('2d');
  const ratio=Math.min(1,1400/Math.max(w.w,w.h));
  src.width=Math.round(w.w*ratio);src.height=Math.round(w.h*ratio);
  g.drawImage(img,0,0,src.width,src.height);
  const rgba=g.getImageData(0,0,src.width,src.height).data,output=ctx.getImageData(0,0,width,height);
  for(let y=0;y<height;y++)for(let x=0;x<width;x++){
   const p=back(x0+x/k,y0+y/k);if(!p)continue;
   const u=p[0]*src.width/w.w-.5,v=p[1]*src.height/w.h-.5;
   if(u<0||u>=src.width-1||v<0||v>=src.height-1)continue;
   const a=Math.floor(u),b=Math.floor(v),dx=u-a,dy=v-b;
   for(let i=0;i<3;i++){
    const j=(b*src.width+a)*4+i,k=j+4*src.width;
    const upper=rgba[j]*(1-dx)+rgba[j+4]*dx,lower=rgba[k]*(1-dx)+rgba[k+4]*dx;
    output.data[(y*width+x)*4+i]=.78*(upper*(1-dy)+lower*dy)
   }
  }
  ctx.putImageData(output,0,0)
 }catch{}
 ctx.lineCap='round';
 segments.forEach(([[x,y],[a,b]],i)=>{
  ctx.beginPath();ctx.moveTo((x-x0)*k,(y-y0)*k);ctx.lineTo((a-x0)*k,(b-y0)*k);
  ctx.strokeStyle='#0007';ctx.lineWidth=7;ctx.stroke();
  ctx.strokeStyle=lineColor(i+2);ctx.lineWidth=3.6;ctx.stroke()
 })
}
function compareView16(p){
 const c=Optics.compare16(archiveFor(p).map(Optics.check22),p.baseAxis);
 const hint=c.reason==='single'?T('Farklı günlerde çekilmiş en az iki fotoğrafta safı işaretle ve mihrap duvarının yönünü doğrula.','Mark rows and confirm the front wall bearing on at least two different days.'):
 c.reason==='conflict'?T('Kayıtlar çelişiyor. Duvar yönünü ve safları kontrol et.','Conflicting readings. Check wall and rows.'):
 T('Ölçüleri ve referansları kontrol et.','Check measurements and references.');
 const metric=(name,n)=>`<dt>${name}</dt><dd>${n}</dd>`;
 const range=Optics.range28(c.rows,c.rowWidth,p.q,tol);
 const verdict=range?.status==='inside'?inTol():range?.status==='outside'?outTol():T('Sınırda · ek ölçüm gerekli','Borderline · measure again');
 return `<section class="panel15 compare16"><strong>${T('Mihrap, saf ve bina','Mihrab, rows and building')}</strong> · ${c.groups} ${T('grup','groups')}
 ${c.reason!=='compared'?`<p>${hint}</p>`:`<dl>
 ${metric(T('Mihrap duvarına dik','Wall normal'),format(c.wall)+' ±'+format(c.wallWidth))}
 ${metric(T('Saf yönü','Prayer direction'),format(c.rows)+' ±'+format(c.rowWidth))}
 ${range?metric(T('Olası kıble sapması','Possible deviation'),format(range.min)+' – '+format(range.max))+metric('±'+format(tol),verdict):''}
 ${metric(T('Saf − mihrap','Rows − wall'),signed(c.rowWall))}
 ${metric(T('Saf − bina','Rows − building'),signed(c.rowOuter))}
 ${metric(T('Mihrap − bina','Wall − building'),signed(c.wallOuter))}
 </dl><p>${T('Bina ekseni 180° aralıkla değerlendirilir. Artı değer saat yönündedir.','Building axis modulo 180°. Positive values are clockwise.')}</p>`}</section>`
}
function seriesView22(p){
  const r=Optics.series22(archiveFor(p),p.q,tol);
  if(!r.count)return '';
  const message=r.rejected?T(`${r.rejected} fotoğrafın kaynak, tarih veya perspektif kontrolü tamamlanamadı.`,`${r.rejected} photos could not pass source, date or perspective checks.`):
   r.groups<2?T('Başka bir tarihte çekilmiş bağımsız bir görüntü ekleyin.','Add an independent image from another day.'):
   r.axis==null?T('Ölçümler ortak bir açı için yeterince tutarlı görünmüyor.','Readings do not support a shared direction.'):
   T(`Gruplar arası fark ${format(r.spread)} · Bir grup çıkarıldığında en büyük değişim ${format(r.drift)}`,`Group spread ${format(r.spread)} · Maximum shift when one group is removed ${format(r.drift)}`);
  return `<section class="panel15 series22"><strong>${T('Fotoğraflardan ortak saf','Cross-photo direction')}</strong>
  <div>${r.count} ${T('görüntü','images')} · ${r.groups} ${T('kaynak grubu','source groups')}</div>
  ${r.axis==null?'':`<b>${format(r.axis)} <small>± ${format(r.width)}</small></b>`}
  <p>${message}</p></section>`
 }

;
/* building22.js */
// A measured ground ring and an explicitly schematic elevation. Local +Y follows the base bearing.
const Building22=(()=>{
 const turn=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
 const same=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1])<.01;
 const area2=p=>p.reduce((s,a,i)=>s+turn([0,0],a,p[(i+1)%p.length]),0);
 function ears(p){
  const ix=p.map((_,i)=>i),tris=[];
  while(ix.length>3){
   const n=ix.length;
   let ok=false;
   for(let j=0;j<n;j++){
    const a=p[ix[(j+n-1)%n]],b=p[ix[j]],c=p[ix[(j+1)%n]];
    if(turn(a,b,c)<1e-8)continue;
    if(ix.some(i=>{const t=p[i];return t!==a&&t!==b&&t!==c&&turn(a,b,t)>=-1e-8&&turn(b,c,t)>=-1e-8&&turn(c,a,t)>=-1e-8}))continue;
    tris.push([a,b,c]);ix.splice(j,1);ok=true;break
   }
   if(!ok)return null
  }
  tris.push(ix.map(i=>p[i]));
  return tris
 }
 function plan(poly,bearing,details=[],profile=null){
  if(!Array.isArray(poly)||poly.length<4||poly.length>401||!Number.isFinite(bearing)||poly.some(a=>!Array.isArray(a)||a.length!==2||!a.every(Number.isFinite)))return null;
  const [lat,lng]=poly[0],R=Math.PI/180,c=Math.cos(R*bearing),s=Math.sin(R*bearing);
  if(poly.at(-1)[0]!==lat||poly.at(-1)[1]!==lng)return null;
  let p=[];
  for(const [y,x] of poly.slice(0,-1)){
   const e=111320*Math.cos(lat*R)*(x-lng),n=111320*(y-lat),v=[e*c-n*s,e*s+n*c];
   if(!p.length||!same(p.at(-1),v))p.push(v)
  }
  if(p.length&&same(p[0],p.at(-1)))p.pop();
  if(p.length<3)return null;
  p=p.filter((v,i,a)=>Math.abs(turn(a[(i+a.length-1)%a.length],v,a[(i+1)%a.length]))>1e-7);
  const area=Math.abs(area2(p))/2;
  if(p.length<3||area<8||area>200000)return null;
  if(area2(p)<0)p.reverse();
  const n=p.length;
  for(let i=0;i<n;i++)for(let j=i+2;j<n;j++){
   if(!i&&j===n-1)continue;
   const a=p[i],b=p[i+1],u=p[j],v=p[(j+1)%n];
   if(turn(a,b,u)*turn(a,b,v)<0&&turn(u,v,a)*turn(u,v,b)<0)return null
  }
  const mid=a=>(Math.min(...a)+Math.max(...a))/2,x=mid(p.map(v=>v[0])),y=mid(p.map(v=>v[1]));
  const scale=15/Math.max(...p.map(([a,b])=>Math.hypot(a-x,b-y)));
  p=p.map(([a,b])=>[(a-x)*scale,(b-y)*scale]);
  const triangles=ears(p);
  if(!triangles||triangles.some(t=>area2(t)<=0))return null;
  const parts=[];
  for(const [id,type,a,b,width] of details){
   if(!['m','d'].includes(type)||![a,b,width].every(Number.isFinite)||width<=0)continue;
   const e=111320*Math.cos(lat*R)*(b/1e7-lng),n=111320*(a/1e7-lat);
   const X=(e*c-n*s-x)*scale,Y=(e*s+n*c-y)*scale;
   if(Math.hypot(X,Y)>18)continue;
   if(type==='d'&&!triangles.some(([u,v,w])=>turn(u,v,[X,Y])>=0&&turn(v,w,[X,Y])>=0&&turn(w,u,[X,Y])>=0))continue;
   parts.push({id,type,x:X,y:Y,r:type==='m'?Math.min(.86,Math.max(.44,width*scale/10)):Math.min(8,width*scale/10)})
  }
  const total=profile?.h,rise=profile?.rise;
  const h=Number.isFinite(total)&&total>=3&&total<=75?total:null;
  const shape=profile?.shape;
  const roofHeight=Number.isFinite(rise)&&rise>=.4&&rise<=15&&(!h||h-rise>=3)?rise*scale:null;
  let pitch=null;
  // Use a ridge only on four-sided plans with near-orthogonal corners.
  const lengths=p.map(([x,y],i)=>Math.hypot(x-p[(i+1)%n][0],y-p[(i+1)%n][1]));
  if(['hipped','gabled'].includes(shape)&&n===4&&!parts.some(o=>o.type==='d')&&
   p.every((a,i)=>turn(a,p[(i+1)%4],p[(i+2)%4])>.96*lengths[i]*lengths[(i+1)%4])){
   const start=lengths.indexOf(Math.min(...lengths)),q=p.slice(start).concat(p.slice(0,start));
   const center=(a,b)=>a.map((x,i)=>(x+b[i])/2);
   const a=center(q[0],q[1]),b=center(q[2],q[3]),short=lengths[start];
   const ratio=shape==='gabled'?0:Math.min(.48,.5*short/Math.hypot(a[0]-b[0],a[1]-b[1]));
   const at=t=>a.map((x,i)=>x+t*(b[i]-x));
   pitch={shape,q,a:at(ratio),b:at(1-ratio),rise:Math.min(5,roofHeight||short*.22)}
  }
  return {p,triangles,area,scale,parts,pitch,h,profiled:!!profile,shape}
 }
 function mesh(plan,offset){
  const verts=[],faces=[],{p,triangles}=plan;
  const P=(v,z)=>{verts.push(v[0],v[1],z);return verts.length/3-1};
  const tri=(a,b,c,col)=>faces.push(a,b,c,col);
  const quad=(a,b,c,d,col)=>{tri(a,b,c,col);tri(a,c,d,col)};
  const surface=(z,col)=>triangles.forEach(([a,b,c])=>tri(P(a,z),P(b,z),P(c,z),col));
  const stone=0xeee8db,rim=0xfff9ec,bronze=0xc19b62,slate=0x434e60;
  const cap=Math.max(plan.pitch?.rise||0,...(plan.parts||[]).filter(o=>o.type==='d').map(o=>.9+.74*o.r));
  // Preserve the recorded overall height where it fits the illustrative camera.
  const height=plan.h?Math.max(3.8,Math.min(11,plan.h*plan.scale-.84-cap)):Math.max(4.4,Math.min(8.4,Math.sqrt(plan.area)*plan.scale*.36));
  function sides(z,top,col,windows=false){
   p.forEach((a,i)=>{
    const b=p[(i+1)%p.length],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy);
    const pt=(u,h,d=0)=>P([a[0]+(u*dx+d*dy)/l,a[1]+(u*dy-d*dx)/l],h);
    const panel=(u,v,h,H,d,t)=>quad(pt(u,h,d),pt(v,h,d),pt(v,H,d),pt(u,H,d),t);
    panel(0,l,z,top,0,col);
    if(!windows)return;
    const count=Math.min(12,Math.floor(l/1.75));
    for(let j=0;j<count;j++){
     const x=(j+.5)*l/count,w=.52,y=z+.62,h=top-.98;
     panel(x-w-.10,x+w+.10,y-.17,h,.026,0xb4ac9e);
     panel(x-w,x+w,y,h,.044,slate);
     for(let k=0;k<10;k++){
      const edge=(i,r)=>pt(x+r*Math.cos(Math.PI*i/10),h+r*1.28*Math.sin(Math.PI*i/10),.044);
      tri(pt(x,h,.044),edge(k,w),edge(k+1,w),slate);
      quad(edge(k,w),edge(k,w+.10),edge(k+1,w+.10),edge(k+1,w),0xb4ac9e)
     }
     panel(x-w+.085,x+w-.085,y+.06,h-.15,.055,(i+j)%4===0?0x958774:0x586678);
     panel(x-.035,x+.035,y,h+.23,.068,bronze);
     panel(x-w,x+w,h-.23,h-.16,.07,bronze);
     panel(x-w-.18,x+w+.18,y-.18,y-.07,.076,rim)
    }
   })
  }
  sides(.04,.42,slate);sides(.42,.67,stone);surface(.68,0x924039);
  // Clip parallel inlays to each triangle. With no reference, render a plain floor.
  function stripe(angle,step,width,z,col){
   const sn=Math.sin(angle),cs=Math.cos(angle),at=a=>a[0]*sn+a[1]*cs;
   for(const t of triangles){
    const values=t.map(at);
    for(let u=Math.ceil((Math.min(...values)-width)/step)*step;u<=Math.max(...values)+width;u+=step){
     let poly=t;
     for(const sign of [-1,1]){
      const next=[];
      poly.forEach((a,i)=>{
       const b=poly[(i+1)%poly.length],v=sign*(at(a)-u)-width,w=sign*(at(b)-u)-width;
       if(v<=0)next.push(a);
       if((v<=0)!==(w<=0))next.push(a.map((x,k)=>x+(b[k]-x)*v/(v-w)))
      });poly=next
     }
     if(poly.length>=3){
      const ids=poly.map(a=>P(a,z));
      for(let i=2;i<ids.length;i++)tri(ids[0],ids[i-1],ids[i],col)
     }
    }
   }
  }
  if(Number.isFinite(offset)){
   const a=offset*Math.PI/180;
   stripe(a,1.75,.135,.69,0x592736);stripe(a,1.75,.053,.709,0xecc890);
   stripe(a+Math.PI/2,1.06,.014,.70,0xbb6953)
  }
  sides(.67,1.03,0xc8bca7);
  const edge=(z,col,w)=>{
   for(const [i,a] of p.entries()){
    const b=p[(i+1)%p.length],dx=b[0]-a[0],dy=b[1]-a[1],q=w/Math.hypot(dx,dy);
    const inset=([x,y])=>[x-dy*q,y+dx*q];
    quad(P(a,z),P(b,z),P(inset(b),z),P(inset(a),z),col)
   }
  };
  edge(1.045,rim,.21);
  const cut=verts.length/3;
  sides(1.03,height,stone,true);sides(height,height+.16,bronze);sides(height+.16,height+.47,rim);
  // Only draw parts with OSM provenance. Ground positions are transformed with the same scale.
  const elements=plan.parts||[];
  function turned(x,y,profile,n=24){
   let prev;
   for(const [h,r,col] of profile){
    const next=[];
    for(let i=0;i<n;i++)next.push(P([x+r*Math.cos(i*2*Math.PI/n),y+r*Math.sin(i*2*Math.PI/n)],h));
    if(prev)for(let i=0;i<n;i++){
     const j=(i+1)%n;
     quad(prev[i],prev[j],next[j],next[i],col)
    }
    prev=next
   }
  }
  for(const {x,y,r,type} of elements)if(type==='m'){
   const h=height+7.4,w=r;
   turned(x,y,[[0,w*1.45,stone],[.9,w*1.45,stone],[1.7,w,bronze],[h-4.2,w,stone],[h-4.12,w*1.12,bronze],
    [h-3.98,w*1.18,stone],[h-3.88,w*1.42,rim],[h-3.75,w*1.42,stone],[h-3.6,w*1.7,rim],
    [h-3.48,w*1.8,bronze],[h-3.4,w*1.8,rim],[h-2.93,w*1.8,slate],[h-2.84,w*1.83,bronze],[h-2.82,w*.85,slate],[h-1,w*.85,rim],[h-.96,w*1.15,bronze],[h+2.6,.08,slate],[h+3.12,.02,bronze]],16);
   // Architectural relief, kept on the stationary side of the roof split.
   for(let j=0;j<16;j++){
    const angle=j*Math.PI/8,post=(a,z)=>P([x+w*1.82*Math.cos(angle+a),y+w*1.82*Math.sin(angle+a)],z);
    quad(post(-.052,h-3.4),post(.052,h-3.4),post(.052,h-2.92),post(-.052,h-2.92),rim)
   }
   turned(x,y,[[h+2.7,.02,bronze],[h+2.85,.14,bronze],[h+3.01,0,bronze]],12)
  }
  const lid=verts.length/3;
  sides(height+.47,height+.75,slate);surface(height+.76,0x637287);
  stripe(Math.PI/2,.94,.022,height+.79,0x8695a5);
  edge(height+.82,0xb7c2cb,.25);edge(height+.84,slate,.09);
  const crown=verts.length/3;
  if(plan.pitch){
   const {q,a,b,rise,shape}=plan.pitch,z=height+.86,apex=z+rise;
   const l=P(a,apex),r=P(b,apex),[s,t,u,v]=q.map(p=>P(p,z));
   const end=shape==='gabled'?stone:0x627388;
   tri(s,t,l,end);quad(t,u,r,l,0x536779);tri(u,v,r,end);quad(v,s,l,r,0x657c90);
   const lerp=(x,y,t)=>x.map((w,i)=>w+(y[i]-w)*t);
   for(const [i,j] of [[1,2],[0,3]])for(let k=1;k<16;k++){
    const strip=(x,y,d,h)=>P(lerp(x,y,(k+d)/16),h+.02);
    quad(strip(q[i],q[j],-.035,z),strip(q[i],q[j],.035,z),strip(a,b,.035,apex),strip(a,b,-.035,apex),0x95a4ac)
   }
  }
  for(const {x,y,r,type} of elements)if(type==='d'){
   const h=height+.8;
   const profile=[[h,r,stone],[h+.7,r,rim],[h+.75,r*1.06,bronze],[h+.88,r*1.06,slate]];
   for(let j=0;j<=12;j++){
    const a=Math.PI*j/24;
    profile.push([h+.9+r*.74*Math.sin(a),r*Math.cos(a),j===0?bronze:0x617789])
   }
   const z=h+.9+r*.74;
   turned(x,y,profile,40);
   // A schematic clerestory around the drum, with a recessed arch and sill.
   if(r>=1.6)for(let k=0;k<40;k+=r>4?2:4){
    const a=k*Math.PI/20,w=Math.min(.05,.20/r);
    const at=(d,z)=>P([x+(r+.012)*Math.cos(a+w*d),y+(r+.012)*Math.sin(a+w*d)],h+z);
    quad(at(-1,.14),at(1,.14),at(1,.47),at(-1,.47),0x384557);
    tri(at(-1,.47),at(1,.47),at(0,.60),0x384557);
    quad(at(-1.2,.1),at(1.2,.1),at(1.2,.14),at(-1.2,.14),bronze)
   }
   // Lead seams share the roof lift. Small secondary caps keep the lighter mesh.
   if(r>1.1)for(let k=0;k<40;k+=r>3?2:4){
    let last;
    for(let j=0;j<12;j++){
     const a=Math.PI*j/24,R=r*Math.cos(a)+.015,t=k*Math.PI/20;
     const pair=[-.015,.015].map(d=>P([x+R*Math.cos(t+d),y+R*Math.sin(t+d)],h+.915+r*.74*Math.sin(a)));
     if(last)quad(last[0],last[1],pair[1],pair[0],0x93a5b3);
     last=pair
    }
   }
   turned(x,y,[[z,.27,bronze],[z+.14,.28,bronze],[z+.32,.08,bronze],[z+.6,.16,bronze],[z+.96,.01,bronze]],12)
  }
  const lifted=new Uint8Array(verts.length/3);lifted.fill(1,cut);lifted.fill(2,lid);lifted.fill(3,crown);
  return {v:new Float32Array(verts),f:new Uint32Array(faces),lifted,Y:0,auto:true}
 }
 return {mesh,plan}
})();
if(typeof module!=='undefined')module.exports=Building22;

;
/* camera9.js */
// Shared camera for the rasterizer and geographic overlay. World units, clockwise yaw.
function camera9(t,detail=true,auto=false){
 const v=Math.max(0,Math.min(1,(t-.32)/.68)),f=v*v*(3-2*v);
 if(auto)return {zoom:.88+(detail?.4:.12)*f,tilt:.61+.78*t,cy:.642-.134*t,shift:f};
 return {zoom:1+(detail?.57:0)*f,tilt:.579+.786*t,cy:.678-.152*t,shift:f}
}
if(typeof module!=='undefined')module.exports=camera9;

;
/* architecture23.js */
const Architecture23=(()=>{
  let data,pending,profiles={},loading;
  const key=p=>p.type[0]+p.id;
  function load(){
   if(!loading)loading=fetch('tr21/profiles27.json',{signal:AbortSignal.timeout(10000)}).then(r=>r.json()).then(d=>{
    profiles=d;if(orbitUI.active&&profile(selectedPlace()))orbitUI.sync(true)
   }).catch(()=>{setTimeout(()=>{loading=null},30000)});
   if(!pending)pending=fetch('tr21/parts23.json',{signal:AbortSignal.timeout(10000)}).then(r=>{if(!r.ok)throw Error('parts');return r.json()}).then(d=>{
    if(!d?.mapped||!d?.candidate)throw Error('parts');
    data=d;
    if(orbitUI.active&&parts(selectedPlace()).length)orbitUI.sync()
   }).catch(()=>{setTimeout(()=>{pending=null},30000)});
   return pending
  }
  const parts=p=>data?.mapped?.[key(p)]||[];
  function name(list){
   const m=list.filter(a=>a[1]==='m').length,d=list.length-m;
   return [m&&m+' '+T('minare','minaret'+(m===1?'':'s')),d&&d+' '+T('kubbe','dome'+(d===1?'':'s'))].filter(Boolean).join(' · ')
  }
  function record(k){
   const list=data?.mapped[k]||data?.candidate[k];
   if(!list?.length)return '';
   return `<article class="parts23"><strong>${name(list)}</strong><p>${data.candidate[k]?T('Uydu izi yakınındaki harita öğeleri. Eşleşme inceleme bekliyor.','Map details near a satellite candidate. Review pending.'):T('Bina çizimine yakın OpenStreetMap kayıtları. Yükseklikler ve biçimler temsilidir.','Nearby OpenStreetMap records. Heights and profiles are illustrative.')}</p><div>${list.map(([id,t])=>link('https://www.openstreetmap.org/'+(id[0]==='w'?'way':'node')+'/'+id.slice(1),(t==='m'?T('Minare','Minaret'):T('Kubbe','Dome'))+' ↗')).join(' ')}</div></article>`
  }
  const profile=p=>profiles[key(p)]||null;
  return {parts,name,load,record,profile}
 })();

;
/* orbit.js */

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
  }
  const canSimulate=rec.kind==='empty'&&!measured;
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

;
/* identity.js */
const domains=['youtube.com','instagram.com','tiktok.com','x.com','twitter.com','yelp.com','flickr.com'];
function canonical(src){
 try{
  const u=new URL(src);if(u.protocol!=='https:'||u.username||u.password)return '';
  const h=u.hostname.toLowerCase().replace(/^(m|www|mobile)\./,'').replace(/^twitter\.com$/,'x.com');
  if(h==='youtu.be'||h==='youtube.com'){
   const id=h==='youtu.be'?u.pathname.split('/')[1]:u.searchParams.get('v')||u.pathname.match(/^\/(?:shorts|live|embed)\/([\w-]+)/)?.[1];
   return /^[\w-]{11}$/.test(id)?'https://www.youtube.com/watch?v='+id:''
  }
  if(h==='x.com'){const id=u.pathname.match(/\/status\/(\d+)/)?.[1];return id?'https://x.com/i/status/'+id:''}
  if(h==='instagram.com'&&!/\/(p|reel|tv)\/[\w-]+/.test(u.pathname))return '';
  if(h==='tiktok.com'&&!/\/(?:video|photo)\/\d+/.test(u.pathname))return '';
  if(h==='yelp.com'&&!/^\/biz(?:_photos)?\//.test(u.pathname))return '';
  u.hash='';if(domains.includes(h)){u.search='';u.hostname='www.'+h}
  for(const k of [...u.searchParams.keys()])if(/^(utm_|fbclid|gclid|igsh|si$)/.test(k))u.searchParams.delete(k);
  return u.href.replace(/\/$/,'')
 }catch{return ''}
}
function dateOf(value){
 const s=String(value||'').trim();
 const iso=s.match(/\b(\d{4})[-:](\d{2})[-:](\d{2})/);
 const en=s.match(/\b(\d{1,2}) (January|February|March|April|May|June|July|August|September|October|November|December) (\d{4})\b/i);
 if(!iso&&!en)return '';
 const d=iso?iso.slice(1).join('-'):en[3]+'-'+String(1+'jan feb mar apr may jun jul aug sep oct nov dec'.split(' ').indexOf(en[2].slice(0,3).toLowerCase())).padStart(2,'0')+'-'+en[1].padStart(2,'0');
 return Number.isFinite(Date.parse(d))&&new Date(d).toISOString().slice(0,10)===d?d:''
}
function keep(m,a){
 const folded=s=>String(s).toLocaleLowerCase('tr').replaceAll('ı','i').normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[أإآ]/g,'ا').replace(/[^\p{L}\p{N}]/gu,'');
 const t=folded(a.title+' '+(typeof a.description==='string'?a.description:''));
 if(a.dateHint&&typeof a.dateHint!=='string'||a.published&&typeof a.published!=='string')return false;
 if(a.provider==='manual')return true;
 if(/turbe|tilework|ceiling|tavan|panorama|fisheye|minaret|avlu|courtyard|exterior|aerial|dome|kubbe|disgorunum|مئذنة|قبة|خارجية/.test(t))return false;
 if(['commons','nearby'].includes(a.provider)&&!/prayer|interior|mihrab|inside|mihrap|icmekan|hali|carpet|saf|musalla|camiiici|محراب|سجاد|مصلى|داخلي|منالداخل/.test(t))return false;
 const captured=dateOf(a.dateHint),published=dateOf(a.published);
 const today=new Date().toISOString().slice(0,10);
 if(captured>today||published>today||a.published&&!published||a.dateHint&&!captured&&/^\d{4}[-:]\d{2}[-:]\d{2}/.test(a.dateHint))return false;
 const year=String(a.dateHint||'').match(/\b(?:19|20)\d\d\b/)?.[0];
 const evidence=captured||year||published;
 if(captured&&published&&published<captured)return false;
 if(captured&&/\bin (19|20)\d\d\b/i.test(a.title)&&!a.title.includes(captured.slice(0,4)))return false;
 if(m[0]===2&&(/ayasofya|hagiasophia/.test(t)||evidence&&evidence<'2023-04-20'))return false;
 if(m[0]===3&&(/littlehagiasophia|kucukayasofya/.test(t)||evidence&&evidence<'2020-07-24'))return false;
 if([2,3].includes(m[0])&&['commons','nearby'].includes(a.provider)&&!captured)return false;
 const words=({1:['suleymaniye','suleiman'],2:['sultanahmet','sultanahmed','bluemosque'],3:['hagiasophia','ayasofya','ayasofia'],7:['sehzade','shehzade','shehzadi','shehzadeh']})[m[0]]||[m[2],m[3]].filter(Boolean).map(v=>v.split(/\s+/).map(folded).filter(x=>x&&!/^(mosque|masjid|camii?|mescidi|جامع|مسجد|the|of|al|grand|central|merkez|ismi|isimsiz|unnamed|ulu)$/.test(x)).join(''));
 return words.some(w=>w.length>=3&&t.includes(w))
}

;
/* places18.js */
// OSM evidence is a location candidate. A building tag alone does not prove current use.
const Places18=(()=>{
 const fold=s=>String(s||'').toLowerCase().normalize('NFD').replace(/[\u0300-\u036f\u064b-\u065f\u0670\u0640]/g,'').replace(/ı/g,'i').replace(/[أإآ]/g,'ا').replace(/ى/g,'ي').replace(/[^\p{L}\p{M}\p{N}]+/gu,' ').trim();
 const words=/^(?:cami|camii|camisi|camiler|mescit|mescid|mescidi|mescitler|masjid|mesjid|masjed|musalla|musollah|mussalla|musola|mushola|musola|musholla|musallah|mushalla|surau|mosques?|mosquees?|moschee|moschea|mezquita|moskee|mesquita|moske|meczet|dzamija|dzamisi|джамия|мечеть|جامع|الجامع|مسجد|المسجد|مصلي|المصلي|মসজিদ|मस्जिद|มัสยิด|清真寺)$/u;
 const named=s=>fold(s).split(' ').some(x=>words.test(x))||/清真寺|salle de priere|islamic (?:centre|center)|muslim prayer (?:room|hall)/.test(fold(s));
 const names=t=>Object.entries(t||{}).filter(([k])=>/^(?:(?:official_|alt_|local_|short_|loc_)?name)(?::|$)/.test(k)).map(([,s])=>s);
 const key=o=>o.type+':'+o.id;
 function kind(t={}){
  const faith=fold(t.religion),a=t.amenity||'',n=fold(names(t).join(' '));
  if(t['tower:type']==='minaret'||t.disused==='yes'||t.demolished==='yes'||t.highway||t.shop||t.leisure||t.landuse==='cemetery'||['tomb','memorial','ruins'].includes(t.historic)||['minaret','ruins','construction','tomb'].includes(t.building)||t.tourism==='museum')return '';
  if(faith&&!/^(muslim|islam|islamic|sunni|shia)$/.test(faith))return '';
  if(a&&!['mosque','musalla','prayer_room','place_of_worship','community_centre'].includes(a))return '';
  if(/\b(yapim asamasinda|insaat halinde|under construction)\b/.test(n))return '';
  const explicit=t.building==='mosque'||t['building:use']==='mosque'||a==='mosque'||a==='musalla'||['mosque','musalla'].includes(t.place_of_worship)||t.worship==='mosque';
  const worship=['place_of_worship','prayer_room'].includes(a);
  if(worship&&faith)return 'worship';
  if(explicit)return 'structure';
  if(!named(n)||/\b(sokagi|caddesi|sokak|otoparki|cesmesi|tur(besi|be)|kuran kursu|mezarligi|minaresi|parki|vakfi|dura[gğ]i|bus stop|parking|cemetery|street|road|school|toilets|ruines|graveyard|tomb|museum|hotel|park|station|school)\b/.test(n))return '';
  if(worship||faith)return 'name';
  return ''
 }
 function query(p,r){
  if(!Number.isFinite(p.lat)||!Number.isFinite(p.lng)||Math.abs(p.lat)>85.05||Math.abs(p.lng)>180||!Number.isFinite(r)||r<1||r>25000)throw Error('area');
  const y=r/110000,x=y/Math.cos(p.lat*Math.PI/180);
  const a=Math.abs(p.lng)+x>180?'(around:'+Math.round(r)+','+p.lat+','+p.lng+')':'('+[p.lat-y,p.lng-x,p.lat+y,p.lng+x].map(n=>n.toFixed(6)).join(',')+')';
  const filters=['["building"="mosque"]','["building:use"="mosque"]','["amenity"~"^(place_of_worship|prayer_room|mosque|musalla)$"]','["place_of_worship"~"^(mosque|musalla)$"]','["worship"="mosque"]','["religion"~"^(muslim|islam|islamic|sunni|shia)$",i]'];
  return '('+filters.map(f=>'nwr'+f+a+';').join('')+');'
 }
 function valid(o){
  const c=o?.center||o;
  return !!o&&['node','way','relation'].includes(o.type)&&Number.isSafeInteger(o.id)&&o.id>0&&Number.isFinite(c.lat)&&Math.abs(c.lat)<=85.05&&Number.isFinite(c.lon)&&Math.abs(c.lon)<=180&&!!kind(o.tags)
 }
 function clean(rows){
  const m=new Map();
  for(const o of rows)if(valid(o))m.set(key(o),o);
  return [...m.values()]
 }
 const label=t=>t['name:tr']||t.name||t['name:en']||names(t)[0]||'';
 const compact=o=>{
  const tags={};
  for(const [k,v] of Object.entries(o.tags||{}))if(/^(name(:.+)?|alt_name|short_name|loc_name|official_name|building|building:use|amenity|place_of_worship|worship|religion|wikidata|access|addr:(city|district|suburb|neighbourhood|street))$/.test(k)&&typeof v==='string')tags[k]=v.slice(0,240);
  const c=o.center||o;
  return {type:o.type,id:o.id,lat:+c.lat.toFixed(7),lon:+c.lon.toFixed(7),tags}
 };
 function fast(p,r){
  query(p,r);
  const a='(around:'+Math.round(r)+','+p.lat+','+p.lng+')';
  return '[out:json][timeout:30];(nwr["building"="mosque"]'+a+';nwr["amenity"="place_of_worship"]["religion"="muslim"]'+a+';);out center;'
 }
 function within(p,o,r){
  const c=o.center||o,u=Math.PI/180,h=Math.sin((c.lat-p.lat)*u/2)**2+Math.cos(c.lat*u)*Math.cos(p.lat*u)*Math.sin((c.lon-p.lng)*u/2)**2;
  return 12742017.6*Math.asin(Math.sqrt(Math.min(1,h)))<=r
 }
 return {fast,within,fold,words,named,key,kind,names,query,valid,clean,label,compact}
})();
if(typeof module==='object')module.exports=Places18;

;
/* labels50.js */
const Labels50={"w1002505656":["Alibey Köyü Camii","reg"],"w1138468225":["Büklüm Köyü Camii","reg"],"w1180159572":["Bebek Köyü Camii","reg"],"w301458887":["Yenigüven Köyü Camii","reg"],"w301458888":["Toptepe Köyü Camii","reg"],"w393404224":["Şerefli Köyü Camii","reg"],"w1138466300":["Uzunkuyu Köyü Camii","reg"],"w1364198985":["Kızılin Köyü Camii","reg"],"w357070111":["Yeşilyurt Köyü Camii","reg"],"w1138451801":["Savran Köyü Camii","reg"],"w1267016586":["Sarısu Köyü Camii","reg"],"w1267016591":["Arılı Köyü Camii","reg"],"w1366653616":["Belören Köyü Camii","reg"],"w1549073649":["Bağbaşı Köyü Camii","reg"],"w323018907":["Bozpınar Köyü Camii","reg"],"w731249003":["Çıralık Köyü Camii","reg"],"w930970045":["Çataltepe Köyü Camii","reg"],"w313522176":["Örentaş Camii","reg"],"w313522177":["Uzuntepe Köyü Camii","reg"],"w136739589":["Boyundere Köyü Camii","reg"],"w1240697247":["Saadet Köyü Camii","reg"],"w1240974099":["Belkaracaören Köyü Camii","reg"],"w1238251578":["Akpınar Köyü Camii","reg"],"w1015600853":["Orta Karabağ Köyü Camii","reg"],"w1231029831":["Derekarabağ Köyü Camii","reg"],"w1236508095":["Akpınarlı Köyü Camii","reg"],"w713386904":["Körpeli Köyü Camii","reg"],"w717244646":["Sütlaç Köyü Camii","reg"],"w718288210":["Kabaklı Köyü Camii","reg"],"w765893897":["Akgün Köyü Camii","reg"],"w785362435":["Çayüstü Köyü Camii","reg"],"w1230829454":["Ablak Köyü Camii","reg"],"w1231015619":["Avdan Köyü Camii","reg"],"w1231045250":["Gedikevi Köyü Camii","reg"],"w1231045253":["Alibeyce Köyü Camii","reg"],"w1231048255":["Camili Köyü Camii","reg"],"w1231048256":["Eski Akören Köyü Camii","reg"],"w435525348":["Sığracık Köyü Camii","reg"],"w435526867":["Tabaklar Köyü Camii","reg"],"w478261785":["Aydınyaka Köyü Camii","reg"],"w540773972":["Aşağı Aliçomak Köyü Camii","reg"],"w713678738":["Körkuyu Köyü Camii","reg"],"w1242501466":["İhsaniye Köyü Camii","reg"],"w1242730175":["Avgancık Köyü Camii","reg"],"w1242730177":["Kocagöl Köyü Camii","reg"],"w1242733214":["Devlethan Köyü Camii","reg"],"w1240953911":["Başkuyucak Köyü Camii","reg"],"w1242733228":["Susuz Köyü Camii","reg"],"w1315252378":["Ürküt Köyü Camii","reg"],"w1240166878":["Saraycık Köyü Camii","reg"],"w1308966257":["Akdeğirmen Köyü Camii","reg"],"w1308966258":["Başkimse Köyü Camii","reg"],"w981523732":["Garipçe Köyü Camii","reg"],"w312220115":["Karakışla Köyü Camii","reg"],"w118022989":["Çayıryazı Köyü Camii","reg"],"w1237684484":["Aydoğmuş Köyü Camii","reg"],"w1240162583":["Yeşilyurt Köyü Camii","reg"],"w1240725877":["Göcen Köyü Camii","reg"],"w1236528142":["Orhanlı Köyü Camii","reg"],"w1237249503":["Ablak Köyü Camii","reg"],"w1242800638":["Cumalı Köyü Camii","reg"],"w991095258":["Basırlar Köyü Camii","reg"],"w1238009598":["Bahçecik Köyü Camii","reg"],"w1245447125":["Yalnızceviz Köyü Camii","reg"],"w1246228174":["Çeltek Köyü Camii","reg"],"w682783604":["Akin Köyü Camii","reg"],"w1214457841":["Yağmurhüyüğü Köyü Camii","reg"],"w1214457846":["Avşar Köyü Camii","reg"],"w1214457853":["Sarıhasanlı Köyü Camii","reg"],"w1239029245":["Göynük Köyü Camii","reg"],"w1244547647":["Yenişabanlı Köyü Camii","reg"],"w1244571251":["Göllü Köyü Camii","reg"],"w1245183559":["Satansarı Köyü Camii","reg"],"w1247996148":["Ceceli Köyü Camii","reg"],"w1247996149":["Durhasanlı Köyü Camii","reg"],"w1247996151":["Kümbet Köyü Camii","reg"],"w1248036802":["Pınarbaşı Köyü Camii","reg"],"w152507580":["Namlıkışla Köyü Camii","reg"],"w305670983":["Reşadiye Köyü Camii","reg"],"w1214457854":["Sipahiler Köyü Camii","reg"],"w858920159":["Yeni Torunobası Köyü Camii","reg"],"w1175830116":["Tatar Köyü Camii","reg"],"w1266035770":["Saraycık Köyü Camii","reg"],"w1267036312":["Keşlik Köyü Camii","reg"],"w1267036317":["Yolyanı Köyü Camii","reg"],"w1267036322":["Sarıalan Köyü Camii","reg"],"w169691009":["Bulduklu Köyü Camii","reg"],"w177044918":["Beldağı Köyü Camii","reg"],"w411702723":["Aydınca Köyü Camii","reg"],"w676854127":["Eskikızılca Köyü Camii","reg"],"w1316327021":["Kervansaray Köyü Camii","reg"],"w1316327023":["Beşiktepe Köyü Camii","reg"],"w127361931":["Kızılca Köyü Camii","reg"],"w127361934":["Kutluca Köyü Camii","reg"],"w1297649656":["Sekü Köyü Camii","reg"],"w1299180499":["Dumanlı Köyü Camii","reg"],"w1299251985":["Doluca Köyü Camii","reg"],"w1299252470":["Ovabaşı Köyü Camii","reg"],"w1302846248":["Kırca Köyü Camii","reg"],"w1303019466":["Alören Köyü Camii","reg"],"w466642830":["Kağnıcı Köyü Camii","reg"],"w1268112104":["Göçeri Köyü Camii","reg"],"w1268140785":["Sarayözü Köyü Camii","reg"],"w1268140786":["Kızılcaören Köyü Camii","reg"],"w1266448191":["Alişar Köyü Camii","reg"],"w1296279968":["Uzunyazı Köyü Camii","reg"],"w1297640973":["Osmanoğlu Köyü Camii","reg"],"w1299239214":["Demirpınar Köyü Camii","reg"],"w402685762":["Yolüstü Köyü Camii","reg"],"w742821230":["Çayırözü Köyü Camii","reg"],"w1140711693":["Karaağaç Köyü Camii","reg"],"w1140719784":["Soku Köyü Camii","reg"],"w1297640223":["Ortayazı Köyü Camii","reg"],"w176951945":["Kurnaz Köyü Camii","reg"],"w177035380":["Bayırlı Köyü Camii","reg"],"w177035383":["Uzunoba Köyü Camii","reg"],"w412628010":["Kolay Köyü Camii","reg"],"w742765153":["Arucak Köyü Camii","reg"],"w742765156":["Ayrancı Köyü Camii","reg"],"w1031067791":["Mülkbükü Köyü Camii","reg"],"w1097822741":["Güngörmüş Köyü Camii","reg"],"w1253166793":["Çakırsu Köyü Camii","reg"],"w1253166797":["Şahinler Köyü Camii","reg"],"w1303064241":["Yayladibi Köyü Camii","reg"],"w1303064326":["Sepetli Köyü Camii","reg"],"w1303075241":["Gürsu Köyü Camii","reg"],"w1394146156":["Yenidere Köyü Camii","reg"],"w177513498":["Yukarı Baraklı Köyü Camii","reg"],"w514510978":["Geydoğan Köyü Camii","reg"],"w630117963":["Çalkaya Köyü Camii","reg"],"w1089038141":["Bayat Mahallesi Camii","reg"],"w1264100443":["Sofular Mahallesi Camii","reg"],"w1264116450":["Bektaşlı Mahallesi Camii","reg"],"w1264413884":["Küçük Bıyık Mahallesi Camii","reg"],"w1265044469":["Tatarhüyük Mahallesi Camii","reg"],"w1265044470":["Sarıhüyük Mahallesi Camii","reg"],"w1265044474":["Aşağı Hacıbekir Mahallesi Camii","reg"],"w702555655":["Suyugüzel Mahallesi Camii","reg"],"w844635135":["Belçarşak Mahallesi Camii","reg"],"w1064021789":["Kapullu Mahallesi Camii","reg"],"w1249405754":["Kuyucak Mahallesi Camii","reg"],"w1249405999":["Köseler Mahallesi Camii","reg"],"w1249799070":["Kargı Mahallesi Camii","reg"],"w1249799073":["Kırşeyhler Mahallesi Camii","reg"],"w1249799078":["Mahmutlar Mahallesi Camii","reg"],"w128804768":["Üreğil Mahallesi Camii","reg"],"w128804769":["İncepelit Mahallesi Camii","reg"],"w128853673":["Kabaca Mahallesi Camii","reg"],"w128853681":["Akçakavak Mahallesi Camii","reg"],"w1311975855":["Oymaağaç Mahallesi Camii","reg"],"w1311975858":["Tacettin Mahallesi Camii","reg"],"w1418596861":["Yiğerler Mahallesi Camii","reg"],"w1418596862":["Kerbanlar Mahallesi Camii","reg"],"w1418596863":["Haydarlar Mahallesi Camii","reg"],"w1264740484":["Altınbaşak Mahallesi Camii","reg"],"w833878903":["İbrahimbeyli Mahallesi Camii","reg"],"w128893352":["Adalıkuzu Mahallesi Camii","reg"],"w1311976406":["Kavaközü Mahallesi Camii","reg"],"w1311976407":["Taşören Mahallesi Camii","reg"],"w1312414105":["Kadıobası Mahallesi Camii","reg"],"w1312415101":["Garipçe Mahallesi Camii","reg"],"w1312417601":["Afşar Mahallesi Camii","reg"],"w1312422723":["Sorgun Mahallesi Camii","reg"],"w1187633113":["Katrancı Mahallesi Camii","reg"],"w1248139964":["Saatli Mahallesi Camii","reg"],"w1264738830":["Güzelcekale Mahallesi Camii","reg"],"w1266717092":["Yeşilköy Mahallesi Camii","reg"],"w1266718966":["Ataköy Mahallesi Camii","reg"],"w1266718969":["Serinyayla Mahallesi Camii","reg"],"w1266718973":["Çeltikli Mahallesi Camii","reg"],"w1267013577":["Kutluhan Mahallesi Camii","reg"],"w322242057":["Karapınar Mahallesi Camii","reg"],"w322242059":["Büyük Yağcı Mahallesi Camii","reg"],"w419214933":["Kızılkoyunlu Mahallesi Camii","reg"],"w545527513":["Sazağası Mahallesi Camii","reg"],"w323421676":["Dutözü Mahallesi Camii","reg"],"w1088744329":["Yurtyenice Mahallesi Camii","reg"],"w1279197274":["Eşmedere Mahallesi Camii","reg"],"w1313151004":["Akkuzulu Mahallesi Camii","reg"],"w1313151006":["Uyurca Mahallesi Camii","reg"],"w1313421917":["Kınık Mahallesi Camii","reg"],"w1313421918":["Demirtaş Mahallesi Camii","reg"],"w1282421163":["Yukarı Çanlı Mahallesi Camii","reg"],"w1311495068":["Yeşilköy Mahallesi Camii","reg"],"w1311496500":["Kırköy Mahallesi Camii","reg"],"w1311496502":["Yıldırımören Mahallesi Camii","reg"],"w1311501802":["Bulak Mahallesi Camii","reg"],"w1311688351":["Çukurca Mahallesi Camii","reg"],"w1311769920":["Belpınar Mahallesi Camii","reg"],"w1312010907":["Kışlak Mahallesi Camii","reg"],"w1312010908":["Alpagut Mahallesi Camii","reg"],"w1312010916":["Başağaç Mahallesi Camii","reg"],"w1312012898":["Kavaközü Mahallesi Camii","reg"],"w1312406548":["Süleler Mahallesi Camii","reg"],"w1312737812":["Kalemler Mahallesi Camii","reg"],"w1312737816":["Yukarı Hüyük Mahallesi Camii","reg"],"w1483278194":["Yıldırım Demirciler Mahallesi Camii","reg"],"w1483278195":["Olucak Mahallesi Camii","reg"],"w1483278196":["Aşağı Çanlı Mahallesi Camii","reg"],"w831113837":["Çukurören Mahallesi Camii","reg"],"w1234581235":["Yukarı Bağlıca Mahallesi Camii","reg"],"w1250183742":["Öşürler Mahallesi Camii","reg"],"w1250183743":["Kuruca Mahallesi Camii","reg"],"w1250183744":["Soğukkuyu Mahallesi Camii","reg"],"w1250183746":["Kuzucular Mahallesi Camii","reg"],"w1250183747":["Tekirler Mahallesi Camii","reg"],"w1250304119":["Belenören Mahallesi Camii","reg"],"w1250304120":["Danişment Mahallesi Camii","reg"],"w134725944":["Kabaca Mahallesi Camii","reg"],"w1418292823":["Davutoğlan Mahallesi Camii","reg"],"w367307481":["Bozyaka Mahallesi Camii","reg"],"w487940959":["Çiller Mahallesi Camii","reg"],"w625060324":["Doğandere Mahallesi Camii","reg"],"w782632633":["Yenice Mahallesi Camii","reg"],"w1016883373":["Gümüşyaka Mahallesi Camii","reg"],"w1244043787":["Yeşilöz Mahallesi Camii","reg"],"w1244068183":["Türktaciri Mahallesi Camii","reg"],"w1244068186":["Kocahacılı Mahallesi Camii","reg"],"w1244068187":["Beşköprü Mahallesi Camii","reg"],"w1246227450":["Hacımuslu Mahallesi Camii","reg"],"w1246227452":["Avdanlı Mahallesi Camii","reg"],"w1249888145":["Karaahmet Mahallesi Camii","reg"],"w134003534":["Çanakçı Mahallesi Camii","reg"],"w1481549927":["Yeniköseler Mahallesi Camii","reg"],"w308873880":["Şabanözü Mahallesi Camii","reg"],"w394306819":["Kıranharmanı Mahallesi Camii","reg"],"w394306820":["Karacaahmet Mahallesi Camii","reg"],"w1312742038":["Ahatlar Mahallesi Camii","reg"],"w1312742039":["Atça Mahallesi Camii","reg"],"w1312742040":["Kuyubaşı Mahallesi Camii","reg"],"w1312742044":["Çamköy Mahallesi Camii","reg"],"w1117457573":["Karaçam Mahallesi Camii","reg"],"w1118163585":["Yıldırım Aydoğan Mahallesi Camii","reg"],"w219750810":["Yıldırım Elören Mahallesi Camii","reg"],"w1244523126":["Hamzalı Mahallesi Camii","reg"],"w1244523128":["Karamollauşağı Mahallesi Camii","reg"],"w1244527303":["Baltalı Mahallesi Camii","reg"],"w1244829961":["Yazısöğüt Mahallesi Camii","reg"],"w1244829965":["Kadıncık Mahallesi Camii","reg"],"w1264413885":["Büyükdamlacık Mahallesi Camii","reg"],"w1264413886":["Acıöz Mahallesi Camii","reg"],"w1264483423":["Karabük Mahallesi Camii","reg"],"w1264485552":["Akin Mahallesi Camii","reg"],"w1264750370":["Acıkuyu Mahallesi Camii","reg"],"w1265043675":["Geçitli Mahallesi Camii","reg"],"w1265044468":["Küçükdamlacık Mahallesi Camii","reg"],"w1216215777":["Alaçeşme Mahallesi Camii","reg"],"w1216216017":["Minareli Mahallesi Camii","reg"],"w314546740":["Sadıklar Mahallesi Camii","reg"],"w425813490":["Akşahap Mahallesi Camii","reg"],"w894676009":["Dikmen Mahallesi Camii","reg"],"w1057511695":["Karaçallı Mahallesi Camii","reg"],"w1097201584":["Akçatı Mahallesi Camii","reg"],"w1215955100":["Bıçakçı Mahallesi Camii","reg"],"w1216168438":["Taşbaşı Mahallesi Camii","reg"],"w495618856":["Hacıkerimler Mahallesi Camii","reg"],"w1216799244":["Ekşili Mahallesi Camii","reg"],"w1217025405":["Kevşirler Mahallesi Camii","reg"],"w1217051207":["Dereli Mahallesi Camii","reg"],"w1217943223":["Kocapınar Mahallesi Camii","reg"],"w1218509505":["Yalnızdam Mahallesi Camii","reg"],"w1218509508":["Salur Mahallesi Camii","reg"],"w1219444880":["Mursal Mahallesi Camii","reg"],"w1219452102":["Hacıyusuflar Mahallesi Camii","reg"],"w1219452645":["Karaköy Mahallesi Camii","reg"],"w499732541":["Armutlu Mahallesi Camii","reg"],"w1217963732":["Ortabağ Mahallesi Camii","reg"],"w1218516753":["Sinneli Mahallesi Camii","reg"],"w1219451854":["Çıvgalar Mahallesi Camii","reg"],"w1219463173":["Karakuyu Mahallesi Camii","reg"],"w174856155":["Esenyurt Mahallesi Camii","reg"],"w403020429":["Köseler Mahallesi Camii","reg"],"w1217754756":["Çayiçi Mahallesi Camii","reg"],"w1216390612":["Kısalar Mahallesi Camii","reg"],"w1216704566":["Karaöz Mahallesi Camii","reg"],"w368111459":["Kalemler Mahallesi Camii","reg"],"w442555731":["Gençler Mahallesi Camii","reg"],"w1057521793":["Berendi Mahallesi Camii","reg"],"w1210912596":["Kırbaş Mahallesi Camii","reg"],"w1210922931":["Deniztepesi Mahallesi Camii","reg"],"w1216760816":["Kuşlar Mahallesi Camii","reg"],"w1531905628":["Pınarcık Mahallesi Camii","reg"],"w1186877538":["Üzümdere Mahallesi Camii","reg"],"w1175548256":["Meşedibi Köyü Camii","reg"],"w120436169":["Samanbeyli Köyü Camii","reg"],"w120436225":["Çağlayık Köyü Camii","reg"],"w120456751":["Açıkyazı Köyü Camii","reg"],"w120840711":["Ömerağa Köyü Camii","reg"],"w120857143":["Lehimli Köyü Camii","reg"],"w120857144":["Otbiçen Köyü Camii","reg"],"w305817010":["Ortageçit Köyü Camii","reg"],"w566129629":["Binbaşar Köyü Camii","reg"],"w1161991944":["Çayırbaşı Köyü Camii","reg"],"w1161991945":["Tahtakıran Köyü Camii","reg"],"w1180646750":["Uğurtaşı Köyü Camii","reg"],"w1182419981":["Dereyolu Köyü Camii","reg"],"w1182425875":["Filizli Köyü Camii","reg"],"w1182476766":["Günorta Köyü Camii","reg"],"w1182476770":["Yeleçli Köyü Camii","reg"],"w1182477277":["Serinçayır Köyü Camii","reg"],"w1182478559":["Yiğitkonağı Köyü Camii","reg"],"w1182478560":["Çakıldere Köyü Camii","reg"],"w1183323527":["Sürügüden Köyü Camii","reg"],"w1183323945":["Bellitepe Köyü Camii","reg"],"w1183325001":["Budaklı Köyü Camii","reg"],"w120581965":["Çobanköy Köyü Camii","reg"],"w120824405":["Yavuzlar Köyü Camii","reg"],"w121279231":["Gedik Köyü Camii","reg"],"w121469403":["Çullu Köyü Camii","reg"],"w120341655":["Sulakçayır Köyü Camii","reg"],"w120341658":["Yamçılı Köyü Camii","reg"],"w121207976":["Baştoklu Köyü Camii","reg"],"w120936214":["Kalkankaya Köyü Camii","reg"],"w120936223":["Çayırçimen Köyü Camii","reg"],"w120973716":["Aşıkzülali Köyü Camii","reg"],"w1530885553":["Gönülaçan Köyü Camii","reg"],"w1161677820":["Kenarbel Köyü Camii","reg"],"w1161677822":["Kaşlıkaya Köyü Camii","reg"],"w1161677823":["Kotanlı Köyü Camii","reg"],"w1161988828":["Taşdeğirmen Köyü Camii","reg"],"w120197389":["Yıldırımtepe Mahallesi Camii","reg"],"w1565404877":["Akçakale Köyü Camii","reg"],"w1183664329":["Hisarlı Köyü Camii","reg"],"w1183865387":["Gümüşhane Köyü Camii","reg"],"w1338566465":["Anaçlı Köyü Camii","reg"],"w1183844307":["Başköy Köyü Camii","reg"],"w1183844672":["Derecik Köyü Camii","reg"],"w1184203483":["Şenköy Köyü Camii","reg"],"w313364782":["Dülgerli Köyü Camii","reg"],"w682854916":["Zeytinlik Köyü Camii","reg"],"w1183400943":["Kayadibi Köyü Camii","reg"],"w313385255":["Aralık Köyü Camii","reg"],"w740710776":["Zorlu Köyü Camii","reg"],"w1161661952":["Çimenli Köyü Camii","reg"],"w1183409156":["Başoba Köyü Camii","reg"],"w1183688563":["Güneşli Köyü Camii","reg"],"w1183870059":["Subaşı Köyü Camii","reg"],"w711990651":["Pınarlı Köyü Camii","reg"],"w954790273":["Hendek Köyü Camii","reg"],"w313378744":["Liman Köyü Camii","reg"],"w1158175232":["Demirkent Köyü Camii","reg"],"w1180643257":["Erenköy Köyü Camii","reg"],"w1182399829":["Ormandibi Köyü Camii","reg"],"w1182400104":["Avcılar Köyü Camii","reg"],"w1423031250":["Arpacık Köyü Camii","reg"],"w1182426499":["Dalkırmaz Köyü Camii","reg"],"w1008024729":["Dereköy Mahallesi Camii","reg"],"w1014005665":["Kırıklar Mahallesi Camii","reg"],"w1014005666":["Gödrenli Mahallesi Camii","reg"],"w1240131407":["Çarıklar Mahallesi Camii","reg"],"w516821148":["Abdurrahmanlar Mahallesi Camii","reg"],"w1230318096":["Tepecik Mahallesi Camii","reg"],"w304954077":["Dikmen Mahallesi Camii","reg"],"w304954078":["Palamutçuk Mahallesi Camii","reg"],"w1226459772":["Cumalar Mahallesi Camii","reg"],"w1230513663":["Umcular Mahallesi Camii","reg"],"w1230514057":["Işıklar Mahallesi Camii","reg"],"w1230514064":["Ömerler Mahallesi Camii","reg"],"w540166839":["Mutluca Mahallesi Camii","reg"],"w116908238":["Dereköy Mahallesi Camii","reg"],"w1313480992":["Kullar Mahallesi Camii","reg"],"w714353282":["Kasaplar Mahallesi Camii","reg"],"w980517740":["Çakmar Mahallesi Camii","reg"],"w980534804":["Halilbeyli Mahallesi Camii","reg"],"w980552096":["Yağhanlı Mahallesi Camii","reg"],"w1175100073":["Ovacık Mahallesi Camii","reg"],"w523615509":["Karapınar Mahallesi Camii","reg"],"w1025160792":["Yellice Mahallesi Camii","reg"],"w1239820795":["Dereağzı Mahallesi Camii","reg"],"w1239820802":["Aksu Mahallesi Camii","reg"],"w1239821383":["Esentepe Mahallesi Camii","reg"],"w1240377990":["Ketendere Mahallesi Camii","reg"],"w1240377993":["Çatak Mahallesi Camii","reg"],"w1240377994":["Apaklar Mahallesi Camii","reg"],"w1240414368":["Demirciler Mahallesi Camii","reg"],"w1240414370":["Kozdere Mahallesi Camii","reg"],"w1240681778":["Kaşıkçılar Mahallesi Camii","reg"],"w1240681779":["Hisarcık Mahallesi Camii","reg"],"w1584880150":["Samailli Mahallesi Camii","reg"],"w557552131":["Rahmanlar Mahallesi Camii","reg"],"w1584506714":["Güvendik Mahallesi Camii","reg"],"w1584780920":["Kılavuzlar Mahallesi Camii","reg"],"w1584780921":["İncealan Mahallesi Camii","reg"],"w1584780922":["Demirhan Mahallesi Camii","reg"],"w1428931831":["Argavlı Mahallesi Camii","reg"],"w117399355":["Bölüntü Mahallesi Camii","reg"],"w1226466417":["Kavşıt Mahallesi Camii","reg"],"w1226466422":["Elderesi Mahallesi Camii","reg"],"w1230567809":["Cumalı Mahallesi Camii","reg"],"w1230567810":["Tepeköy Mahallesi Camii","reg"],"w1230782602":["Dereli Mahallesi Camii","reg"],"w1230783252":["Kargı Mahallesi Camii","reg"],"w1230788347":["Bereket Mahallesi Camii","reg"],"w1230788348":["Kızılgüney Mahallesi Camii","reg"],"w1230788351":["Hallaçlar Mahallesi Camii","reg"],"w1234592790":["Çaltı Mahallesi Camii","reg"],"w379802662":["Hasanlar Mahallesi Camii","reg"],"w1230555806":["Osmanbükü Mahallesi Camii","reg"],"w1240131410":["Arzular Mahallesi Camii","reg"],"w1240368492":["İsafakılar Mahallesi Camii","reg"],"w1171056716":["Yolluyazı Köyü Camii","reg"],"w1171093041":["Özveren Köyü Camii","reg"],"w1171093042":["Mollaali Köyü Camii","reg"],"w1171941052":["Çakıroba Köyü Camii","reg"],"w1177458166":["Akçay Köyü Camii","reg"],"w309073891":["Aşkale Köyü Camii","reg"],"w309177276":["Arakonak Köyü Camii","reg"],"w390505364":["Yolugüzel Köyü Camii","reg"],"w390505368":["Aslangazi Köyü Camii","reg"],"w1171995570":["Mollakara Köyü Camii","reg"],"w1171995574":["Dibekli Köyü Camii","reg"],"w1171058397":["Üçmurat Köyü Camii","reg"],"w1171065461":["Tutak Köyü Camii","reg"],"w1171947750":["Ayrancı Köyü Camii","reg"],"w1171957433":["Sağdıç Köyü Camii","reg"],"w1171957435":["Karaca Köyü Camii","reg"],"w1171957436":["Gültepe Köyü Camii","reg"],"w1173273918":["Sazoba Köyü Camii","reg"],"w496601107":["Ortadirek Köyü Camii","reg"],"w618242166":["Somkaya Köyü Camii","reg"],"w702383030":["Karakent Köyü Camii","reg"],"w1176217665":["Yanıkdere Köyü Camii","reg"],"w1176217667":["Yelkesen Köyü Camii","reg"],"w1176259513":["Çatalpınar Köyü Camii","reg"],"w241893835":["Gözaydın Köyü Camii","reg"],"w1171056714":["Tükenmez Köyü Camii","reg"],"w1175875993":["Seslidoğan Köyü Camii","reg"],"w1176172867":["Sarıbuğday Köyü Camii","reg"],"w1176172870":["Ceylanlı Köyü Camii","reg"],"w787248108":["Gökoğlu Köyü Camii","reg"],"w984616537":["Suluca Köyü Camii","reg"],"w1171057285":["Yardımcılar Köyü Camii","reg"],"w1171057287":["Taşteker Köyü Camii","reg"],"w1171056183":["Daldalık Köyü Camii","reg"],"w1171056185":["Bayındır Köyü Camii","reg"],"w1396838209":["Çelebaşı Köyü Camii","reg"],"w1396838213":["Gültepe Köyü Camii","reg"],"w984616532":["Oğlaksuyu Köyü Camii","reg"],"w1240994120":["Yeşiller Mahallesi Camii","reg"],"w347928595":["Köseler Mahallesi Camii","reg"],"w556295407":["Küpeler Mahallesi Camii","reg"],"w1236594452":["Üç Kabaağaç Mahallesi Camii","reg"],"w1490980861":["Akçapınar Mahallesi Camii","reg"],"w1493081969":["Hacıveliler Mahallesi Camii","reg"],"w883898796":["Çakmak Mahallesi Camii","reg"],"w1258538667":["Kadıköy Mahallesi Camii","reg"],"w1258605213":["Mancılık Mahallesi Camii","reg"],"w1340369922":["Yaylacık Mahallesi Camii","reg"],"w932900533":["Müstecap Mahallesi Camii","reg"],"w1071926464":["Bereketli Mahallesi Camii","reg"],"w1126953037":["Eskiziraatli Mahallesi Camii","reg"],"w1126953038":["Yeniziraatli Mahallesi Camii","reg"],"w1452570296":["Gölyaka Mahallesi Camii","reg"],"w998310722":["Külefli Mahallesi Camii","reg"],"w1236246618":["Davutlar Mahallesi Camii","reg"],"w1237268504":["Emirler Mahallesi Camii","reg"],"w1237270817":["Kadıköy Mahallesi Camii","reg"],"w1240994118":["Çayüstü Mahallesi Camii","reg"],"w1242214132":["Okçularyeri Mahallesi Camii","reg"],"w1242214133":["Kızılçukur Mahallesi Camii","reg"],"w1242214134":["Okçular Mahallesi Camii","reg"],"w1242214135":["İlyaslar Mahallesi Camii","reg"],"w132020858":["Dedeçınar Mahallesi Camii","reg"],"w150785965":["Yeniköy Mahallesi Camii","reg"],"w303618356":["Çamköy Mahallesi Camii","reg"],"w314365721":["Bozbük Mahallesi Camii","reg"],"w347934741":["Turfullar Mahallesi Camii","reg"],"w567545848":["Dündarcık Mahallesi Camii","reg"],"w567552559":["Altınlar Mahallesi Camii","reg"],"w700264714":["Babaköy Mahallesi Camii","reg"],"w700266530":["Kayırlar Mahallesi Camii","reg"],"w785184266":["Kalafat Mahallesi Camii","reg"],"w852630117":["Bademli Mahallesi Camii","reg"],"w852630125":["Başçeşme Mahallesi Camii","reg"],"w853366409":["Kayalıdere Mahallesi Camii","reg"],"w1237982768":["Dutluca Mahallesi Camii","reg"],"w1239025425":["Sübeylidere Mahallesi Camii","reg"],"w317511737":["Börezli Mahallesi Camii","reg"],"w541004292":["Taylıeli Mahallesi Camii","reg"],"w1104968788":["Işıklar Mahallesi Camii","reg"],"w1105524693":["Kurtlar Mahallesi Camii","reg"],"w1236246065":["Akçagüney Mahallesi Camii","reg"],"w1239867128":["Şenköy Mahallesi Camii","reg"],"w1239867129":["Arıklar Mahallesi Camii","reg"],"w1242476276":["Reşadiye Mahallesi Camii","reg"],"w1242476277":["Çanakçı Mahallesi Camii","reg"],"w1242476278":["Osmaniye Mahallesi Camii","reg"],"w1242476279":["Alaçam Mahallesi Camii","reg"],"w1242476280":["Çelikler Mahallesi Camii","reg"],"w1242476281":["Gügü Mahallesi Camii","reg"],"w1242484215":["Hacıömerler Mahallesi Camii","reg"],"w1363881230":["Çatalçam Mahallesi Camii","reg"],"w314838859":["Bayıryüzü Güney Mahallesi Camii","reg"],"w321125731":["Durabeyler Mahallesi Camii","reg"],"w356944653":["Aziziye Mahallesi Camii","reg"],"w570753126":["Sarısipahiler Mahallesi Camii","reg"],"w640581986":["Tepeköy Mahallesi Camii","reg"],"w676006277":["Karapınar Mahallesi Camii","reg"],"w737866644":["Kumlu Mahallesi Camii","reg"],"w737866645":["Kireç Mahallesi Camii","reg"],"w1214466590":["Çeltikçi Mahallesi Camii","reg"],"w1124728257":["Taştepe Mahallesi Camii","reg"],"w1215048498":["Havutça Mahallesi Camii","reg"],"w1215618711":["Köteyli Mahallesi Camii","reg"],"w1215621181":["Küçük Soğuklar Mahallesi Camii","reg"],"w1334333911":["İncirli Mahallesi Camii","reg"],"w1355200764":["Yeni Akçapınar Mahallesi Camii","reg"],"w1093232170":["Kocadağ Mahallesi Camii","reg"],"w1430839134":["İnönü Mahallesi Camii","reg"],"w538989849":["Tepeoba Mahallesi Camii","reg"],"w538989850":["Kalabak Mahallesi Camii","reg"],"w320677847":["Halkapınar Mahallesi Camii","reg"],"w733049455":["Hisaralan Mahallesi Camii","reg"],"w900014854":["Kavaklı Mahallesi Camii","reg"],"w902712811":["Kırmızılar Mahallesi Camii","reg"],"w1233233120":["Yoğunoluk Mahallesi Camii","reg"],"w1234023980":["Eşeler Mahallesi Camii","reg"],"w1237268507":["Kalburcu Mahallesi Camii","reg"],"w308730000":["Tekke Işıklar Mahallesi Camii","reg"],"w314821241":["Bükdere Mahallesi Camii","reg"],"w314821242":["Dalköy Mahallesi Camii","reg"],"w456591125":["Beyköy Mahallesi Camii","reg"],"w564768601":["Bağtepe Mahallesi Camii","reg"],"w741820250":["Yaylabaşı Mahallesi Camii","reg"],"w742397510":["Kepekler Mahallesi Camii","reg"],"w785110960":["Mahmudiye Mahallesi Camii","reg"],"w785110962":["Osmaniye Mahallesi Camii","reg"],"w1233231469":["Hacıibrahim Pınarı Mahallesi Camii","reg"],"w1360691323":["Hacıyakup Mahallesi Camii","reg"],"w1240376880":["Ardıçlı Mahallesi Camii","reg"],"w1240951974":["Çaltılı Mahallesi Camii","reg"],"w1240996571":["İsadere Mahallesi Camii","reg"],"w303618346":["Karaçam Mahallesi Camii","reg"],"w518555342":["Madenmezarı Mahallesi Camii","reg"],"w555232496":["Aşağı Danişment Mahallesi Camii","reg"],"w556254305":["Mecidiye Mahallesi Camii","reg"],"w850774563":["Yazören Mahallesi Camii","reg"],"w1416801646":["İclaliye Mahallesi Camii","reg"],"w241262741":["Kayıkçı Mahallesi Camii","reg"],"w436877738":["Bozen Mahallesi Camii","reg"],"w510070908":["Babaköy Mahallesi Camii","reg"],"w510070909":["Kocapınar Mahallesi Camii","reg"],"w627533307":["Gökçedere Mahallesi Camii","reg"],"w627533309":["Alibey Mahallesi Camii","reg"],"w1010211196":["Karagür Mahallesi Camii","reg"],"w1105871298":["Çılbırcı Mahallesi Camii","reg"],"w1114917255":["Armutlu Mahallesi Camii","reg"],"w1221476779":["Aslandede Mahallesi Camii","reg"],"w1238292934":["Süller Mahallesi Camii","reg"],"w1238292938":["Çelebiler Mahallesi Camii","reg"],"w1238789397":["Kocabey Mahallesi Camii","reg"],"w1238789400":["Yusufçamı Mahallesi Camii","reg"],"w1238789401":["Yolcupınar Mahallesi Camii","reg"],"w1240398976":["Sinandede Mahallesi Camii","reg"],"w1242214128":["Gözören Mahallesi Camii","reg"],"w1242459445":["Karacalar Mahallesi Camii","reg"],"w1242459446":["Pelitören Mahallesi Camii","reg"],"w1242459447":["Düğüncüler Mahallesi Camii","reg"],"w719899712":["Kocasinan Mahallesi Camii","reg"],"w1095234497":["Gümeli Mahallesi Camii","reg"],"w1095700218":["Yürekli Mahallesi Camii","reg"],"w1097499810":["Kocaeli Mahallesi Camii","reg"],"w1221480166":["Kınık Mahallesi Camii","reg"],"w1237980717":["Hacıahmetler Mahallesi Camii","reg"],"w1237980719":["Çelimler Mahallesi Camii","reg"],"w1237980720":["Kışladere Mahallesi Camii","reg"],"w1237980722":["İkizce Mahallesi Camii","reg"],"w1237980723":["Küçük Ilıca Mahallesi Camii","reg"],"w1238254716":["Gökçeler Mahallesi Camii","reg"],"w1238254717":["Kocaoba Mahallesi Camii","reg"],"w1238254718":["Hüseyinbey Obası Mahallesi Camii","reg"],"w1240752185":["Yağlılar Mahallesi Camii","reg"],"w1240996568":["Büyük Fındık Mahallesi Camii","reg"],"w1425791189":["Okçular Mahallesi Camii","reg"],"w1425803433":["Soğanbükü Mahallesi Camii","reg"],"w516126093":["Yeşilköy Mahallesi Camii","reg"],"w556090221":["Küçük Yenice Mahallesi Camii","reg"],"w1309351260":["İnpiri Köyü Camii","reg"],"w1309544948":["Topderesi Köyü Camii","reg"],"w1310471032":["Saraydüzü Köyü Camii","reg"],"w1310471035":["Ahatlar Köyü Camii","reg"],"w1285600954":["Alibaş Köyü Camii","reg"],"w1285600955":["Fırınlı Köyü Camii","reg"],"w1408810472":["Cöcü Köyü Camii","reg"],"w1310007530":["Kavaklı Köyü Camii","reg"],"w305682786":["Akoba Köyü Camii","reg"],"w895202718":["Kocalar Köyü Camii","reg"],"w1419936609":["Deveboynu Köyü Camii","reg"],"w379894352":["Yontukyazı Köyü Camii","reg"],"w965162502":["Samanlı Köyü Camii","reg"],"w1067130070":["Gökçe Köyü Camii","reg"],"w1509448701":["Özler Köyü Camii","reg"],"w323206925":["Doruk Köyü Camii","reg"],"w327070467":["Koçak Köyü Camii","reg"],"w327070468":["Gökçepınar Köyü Camii","reg"],"w327070469":["Seki Köyü Camii","reg"],"w374718588":["Yüceköy Köyü Camii","reg"],"w421952542":["Akyar Köyü Camii","reg"],"w722403231":["Kozlu Köyü Camii","reg"],"w777510425":["Tepecik Köyü Camii","reg"],"w836752987":["Bağlıca Köyü Camii","reg"],"w942439906":["Çalışkan Köyü Camii","reg"],"w942496200":["Dereli Köyü Camii","reg"],"w942508634":["Akburç Köyü Camii","reg"],"w474335286":["Karaköy Köyü Camii","reg"],"w1391124445":["Beybağı Köyü Camii","reg"],"w751575708":["Çaygeçit Köyü Camii","reg"],"w722956006":["Yolüstü Köyü Camii","reg"],"w1158157391":["Gümüşdamla Köyü Camii","reg"],"w1189387486":["Akbulut Köyü Camii","reg"],"w1189387488":["Çiğdemlik Köyü Camii","reg"],"w1189578810":["Yazlık Köyü Camii","reg"],"w1417563126":["İncili Köyü Camii","reg"],"w686421604":["Günbuldu Köyü Camii","reg"],"w1182453023":["Söğütlü Köyü Camii","reg"],"w1187822149":["Petekkaya Köyü Camii","reg"],"w1189390379":["Göloba Köyü Camii","reg"],"w1190521272":["Kemertaş Köyü Camii","reg"],"w131234075":["Çiğdemtepe Köyü Camii","reg"],"w131285397":["Uğrak Köyü Camii","reg"],"w496183130":["Danişment Köyü Camii","reg"],"w1231377400":["İlyasça Köyü Camii","reg"],"w1231377660":["Kınık Köyü Camii","reg"],"w1231377894":["Kavaklı Köyü Camii","reg"],"w1254784537":["Ayvacık Köyü Camii","reg"],"w1254805911":["Şükraniye Köyü Camii","reg"],"w1256476038":["Selbükü Köyü Camii","reg"],"w1432203997":["Karaağaç Köyü Camii","reg"],"w1432203999":["Gökpınar Köyü Camii","reg"],"w1432204000":["Çukurören Köyü Camii","reg"],"w543566366":["Kapaklı Köyü Camii","reg"],"w544178219":["Sütlük Köyü Camii","reg"],"w546311435":["Çavuşköy Köyü Camii","reg"],"w546311436":["Okluca Köyü Camii","reg"],"w1022048497":["Ketenlik Köyü Camii","reg"],"w1232610270":["Yeşil Çukurca Köyü Camii","reg"],"w1253166406":["Akçakavak Köyü Camii","reg"],"w1255477471":["Büyükbelen Köyü Camii","reg"],"w1255477474":["Bayat Köyü Camii","reg"],"w1255477475":["Karacalar Köyü Camii","reg"],"w1257330135":["Gözaçanlar Köyü Camii","reg"],"w546751112":["Bolatlı Köyü Camii","reg"],"w766147907":["Kurşunlu Köyü Camii","reg"],"w766195927":["Keskin Köyü Camii","reg"],"w1256478419":["Kızılöz Köyü Camii","reg"],"w395880504":["Günüören Köyü Camii","reg"],"w1254829184":["Sırhoca Köyü Camii","reg"],"w1255477468":["Borcak Köyü Camii","reg"],"w432335179":["Kızılsaray Köyü Camii","reg"],"w1253851765":["Yumaklı Köyü Camii","reg"],"w766152548":["Danişment Köyü Camii","reg"],"w1244291101":["Çayköy Köyü Camii","reg"],"w1244291102":["Karaağaç Mahallesi Camii","reg"],"w1255186514":["Hisarcık Köyü Camii","reg"],"w1050214675":["Yeniköy Köyü Camii","reg"],"w1160447532":["Gürpınar Köyü Camii","reg"],"w1394213327":["Kuşkondu Köyü Camii","reg"],"w1394213329":["Arıcılar Köyü Camii","reg"],"w1394487474":["Yamaç Kasabası Camii","reg"],"w323253516":["Yenibaşlar Köyü Camii","reg"],"w512938217":["Direkli Köyü Camii","reg"],"w1159669117":["Sürekli Köyü Camii","reg"],"w1162436008":["Kargapazarı Köyü Camii","reg"],"w423799883":["Sudurağı Köyü Camii","reg"],"w1162474064":["Nazik Köyü Camii","reg"],"w1173650607":["Akçaören Köyü Camii","reg"],"w1186186898":["Taşharman Köyü Camii","reg"],"w1565833176":["Kırıkkaya Köyü Camii","reg"],"w491619770":["Kuşhane Köyü Camii","reg"],"w519103337":["Serinbayır Köyü Camii","reg"],"w719627951":["Çukurtarla Köyü Camii","reg"],"w1160147630":["Budaklı Köyü Camii","reg"],"w1160148510":["Gedikpınar Köyü Camii","reg"],"w1092087097":["Sekiliyazı Köyü Camii","reg"],"w1171247012":["Kayabaşı Köyü Camii","reg"],"w219495639":["Boğazönü Köyü Camii","reg"],"w522083362":["Salman Köyü Camii","reg"],"w727964291":["Çatalsöğüt Köyü Camii","reg"],"w1163559691":["Kuruyaka Köyü Camii","reg"],"w469698610":["Çekmece Köyü Camii","reg"],"w675149297":["Harmanlı Köyü Camii","reg"],"w675169380":["Yoncabaşı Köyü Camii","reg"],"w1080287567":["Avdan Köyü Camii","reg"],"w1252250162":["Yazıören Köyü Camii","reg"],"w1430201204":["Kandamış Köyü Camii","reg"],"w538987509":["Ahmetler Köyü Camii","reg"],"w1548280428":["Cemaller Köyü Camii","reg"],"w443360626":["Çetikören Köyü Camii","reg"],"w443360635":["Ortaköy Köyü Camii","reg"],"w97061050":["Kılıçlar Köyü Camii","reg"],"w1282425966":["Afşartarakçı Köyü Camii","reg"],"w1282810838":["Çalışlar Köyü Camii","reg"],"w1282810839":["Akçaşehir Köyü Camii","reg"],"w1283608358":["Elören Köyü Camii","reg"],"w1309548556":["Kavacık Köyü Camii","reg"],"w1309548558":["Dikmen Köyü Camii","reg"],"w1309548562":["Kazanlar Köyü Camii","reg"],"w1309548563":["Danişmentler Köyü Camii","reg"],"w1309548564":["İnköy Köyü Camii","reg"],"w1309548565":["Yenecik Köyü Camii","reg"],"w1311940427":["Ağız Örengüney Köyü Camii","reg"],"w1311940431":["Demirler Köyü Camii","reg"],"w1312746224":["Kayıkiraz Köyü Camii","reg"],"w1312746933":["Samat Köyü Camii","reg"],"w1312754420":["Hasanlar Köyü Camii","reg"],"w1312754421":["Kalaç Köyü Camii","reg"],"w1312754422":["Çukurca Köyü Camii","reg"],"w1312764427":["Kösreli Köyü Camii","reg"],"w1312957428":["Hacılar Köyü Camii","reg"],"w1312957429":["Mürdükler Köyü Camii","reg"],"w1312957712":["Birinci Afşar Köyü Camii","reg"],"w1220280413":["Ahmetbeyler Köyü Camii","reg"],"w1250183748":["Soğukçam Köyü Camii","reg"],"w1253195293":["Umurlar Köyü Camii","reg"],"w1253195294":["Susuz Köyü Camii","reg"],"w1254877810":["Kilciler Köyü Camii","reg"],"w1255159787":["Hilaller Köyü Camii","reg"],"w1255159790":["Sarıcalar Köyü Camii","reg"],"w1257327525":["Kayabaşı Köyü Camii","reg"],"w545394639":["Karacalar Köyü Camii","reg"],"w1249794719":["Deveci Köyü Camii","reg"],"w1249795164":["Borucak Köyü Camii","reg"],"w559060827":["Köseler Köyü Camii","reg"],"w766078501":["Çökeler Köyü Camii","reg"],"w839699237":["Güneyce Köyü Camii","reg"],"w1254823479":["Dereköy Köyü Camii","reg"],"w1216804803":["Keçili Köyü Camii","reg"],"w1216807411":["Kartalpınar Köyü Camii","reg"],"w1219525636":["Asmalı Köyü Camii","reg"],"w535136740":["Mürseller Köyü Camii","reg"],"w713476649":["Bayındır Köyü Camii","reg"],"w1108110192":["Danaçalı Mahallesi Camii","reg"],"w1108114810":["Özlüce Mahallesi Camii","reg"],"w1242460275":["Kuşlar Mahallesi Camii","reg"],"w1242463353":["Akçasaz Mahallesi Camii","reg"],"w1242463355":["Osmanlar Mahallesi Camii","reg"],"w1242492612":["Karaçukur Mahallesi Camii","reg"],"w321438700":["Düğüncüler Mahallesi Camii","reg"],"w741813241":["Karaağız Mahallesi Camii","reg"],"w741813243":["Danacılar Mahallesi Camii","reg"],"w952143280":["Burunca Mahallesi Camii","reg"],"w1231376705":["Katırlı Mahallesi Camii","reg"],"w141178136":["Şahinyurdu Mahallesi Camii","reg"],"w400487548":["Fındıcak Mahallesi Camii","reg"],"w1242494722":["Yeşilyurt Mahallesi Camii","reg"],"w1242494726":["Kılavuzlar Mahallesi Camii","reg"],"w1242495182":["Çakmak Mahallesi Camii","reg"],"w730874743":["İshaklar Mahallesi Camii","reg"],"w730874744":["Karaca Mahallesi Camii","reg"],"w864141941":["Okçular Mahallesi Camii","reg"],"w1071943926":["Okçular Mahallesi Camii","reg"],"w1126953039":["Yeşildere Mahallesi Camii","reg"],"w1158107822":["Danişment Mahallesi Camii","reg"],"w1173614870":["Beylik Mahallesi Camii","reg"],"w1173649538":["Gönü Mahallesi Camii","reg"],"w1233234386":["Şahmelek Mahallesi Camii","reg"],"w1233281184":["Subaşı Mahallesi Camii","reg"],"w379527937":["Küçük Karaağaç Mahallesi Camii","reg"],"w1232598680":["Alpağut Mahallesi Camii","reg"],"w1232959159":["Pınarcık Mahallesi Camii","reg"],"w1232959160":["Dağdibi Mahallesi Camii","reg"],"w1232959161":["Epçeler Mahallesi Camii","reg"],"w1234576260":["Delice Mahallesi Camii","reg"],"w371355457":["Issızören Mahallesi Camii","reg"],"w1210720980":["Serme Mahallesi Camii","reg"],"w1232091984":["Saitabat Mahallesi Camii","reg"],"w1232091985":["Derekızık Mahallesi Camii","reg"],"w324650439":["Aksu Mahallesi Camii","reg"],"w340130272":["Kozluören Mahallesi Camii","reg"],"w375341390":["Gözede Mahallesi Camii","reg"],"w744887610":["Yağmurlu Mahallesi Camii","reg"],"w992454697":["Çataltepe Mahallesi Camii","reg"],"w1233281193":["Çınarlı Mahallesi Camii","reg"],"w1234572660":["Yamanlı Mahallesi Camii","reg"],"w1232956600":["Kadriye Mahallesi Camii","reg"],"w1234028234":["Çaylı Mahallesi Camii","reg"],"w1234568835":["Çatalağıl Mahallesi Camii","reg"],"w1587734484":["İnegazi Mahallesi Camii","reg"],"w321442091":["Unçukuru Mahallesi Camii","reg"],"w1008081185":["Akçabük Mahallesi Camii","reg"],"w1009356431":["Demirci Mahallesi Camii","reg"],"w1211745279":["Göktepe Mahallesi Camii","reg"],"w1232957811":["Topuk Mahallesi Camii","reg"],"w1236509417":["Kusumlar Mahallesi Camii","reg"],"w1242216971":["Tepecik Mahallesi Camii","reg"],"w1242216972":["Karaoğlanlar Mahallesi Camii","reg"],"w1242459633":["Yeni Danişment Mahallesi Camii","reg"],"w1242460703":["Akalan Mahallesi Camii","reg"],"w1242460704":["Eski Danişment Mahallesi Camii","reg"],"w1242460705":["Söğüt Mahallesi Camii","reg"],"w834177102":["Girencik Mahallesi Camii","reg"],"w864061814":["Emir Mahallesi Camii","reg"],"w864061815":["Yakuplar Mahallesi Camii","reg"],"w1005836877":["Dutluca Mahallesi Camii","reg"],"w1005841813":["Gemiç Mahallesi Camii","reg"],"w1231377048":["Yeni Gürle Mahallesi Camii","reg"],"w1253578700":["Heceler Mahallesi Camii","reg"],"w1253578701":["Paşapınar Mahallesi Camii","reg"],"w408315329":["Hamzalı Mahallesi Camii","reg"],"w765415444":["Mahmudiye Mahallesi Camii","reg"],"w865714161":["Fındıklı Mahallesi Camii","reg"],"w150871595":["Dağakça Mahallesi Camii","reg"],"w393326521":["Karabalçık Mahallesi Camii","reg"],"w525760423":["Selçukgazi Mahallesi Camii","reg"],"w612740412":["Soğukpınar Mahallesi Camii","reg"],"w612793109":["Çaybaşı Mahallesi Camii","reg"],"w984475334":["Mürseller Mahallesi Camii","reg"],"w1232849511":["Karacaahmet Mahallesi Camii","reg"],"w1253578705":["Toprakocak Mahallesi Camii","reg"],"w1254780979":["Çelebi Mahallesi Camii","reg"],"w1384664719":["Afşar Mahallesi Camii","reg"],"w150652608":["Menteşe Mahallesi Camii","reg"],"w324668857":["Köprühisar Mahallesi Camii","reg"],"w360116105":["Çardak Mahallesi Camii","reg"],"w360116106":["Çeltikçi Mahallesi Camii","reg"],"w360116109":["Karasıl Mahallesi Camii","reg"],"w360118389":["Ayaz Mahallesi Camii","reg"],"w382854344":["Çamönü Mahallesi Camii","reg"],"w575041435":["Karacaali Mahallesi Camii","reg"],"w713146827":["Cihadiye Mahallesi Camii","reg"],"w744919619":["Akçapınar Mahallesi Camii","reg"],"w744919620":["Osmaniye Mahallesi Camii","reg"],"w756175280":["Yazılı Mahallesi Camii","reg"],"w962361656":["Karabahadır Mahallesi Camii","reg"],"w106403597":["Hacıkara Mahallesi Camii","reg"],"w122421185":["Sulhiye Mahallesi Camii","reg"],"w122435719":["Sultaniye Mahallesi Camii","reg"],"w122526545":["Kocakonak Mahallesi Camii","reg"],"w122529716":["Muratbey Mahallesi Camii","reg"],"w122529718":["Hayriye Mahallesi Camii","reg"],"w122531965":["Konurlar Mahallesi Camii","reg"],"w122531966":["Bahariye Mahallesi Camii","reg"],"w122623482":["Güzelyurt Mahallesi Camii","reg"],"w1232098846":["Elmaçayır Mahallesi Camii","reg"],"w1232098849":["Süle Mahallesi Camii","reg"],"w1232322912":["Güneykestane Mahallesi Camii","reg"],"w1232324499":["Dipsizgöl Mahallesi Camii","reg"],"w1232610997":["Hamamlı Mahallesi Camii","reg"],"w1232838920":["Dömez Mahallesi Camii","reg"],"w1232843232":["Eymir Mahallesi Camii","reg"],"w1254784544":["Yiğit Mahallesi Camii","reg"],"w1262082406":["Sarıpınar Mahallesi Camii","reg"],"w1262143453":["Halhalca Mahallesi Camii","reg"],"w1516288626":["Gülbahçe Mahallesi Camii","reg"],"w399623244":["Hasanpaşa Mahallesi Camii","reg"],"w399623246":["Alibey Mahallesi Camii","reg"],"w544513590":["Hamitabat Mahallesi Camii","reg"],"w747430854":["Akıncılar Mahallesi Camii","reg"],"w756175278":["Tokuş Mahallesi Camii","reg"],"w1026128378":["Candarlı Mahallesi Camii","reg"],"w1256490776":["Şerefiye Mahallesi Camii","reg"],"w1256493235":["Gürmüzlü Mahallesi Camii","reg"],"w379053395":["Derbent Mahallesi Camii","reg"],"w396023911":["Çiçekli Mahallesi Camii","reg"],"w846892988":["Kırıntı Mahallesi Camii","reg"],"w115594503":["Mevlütler Mahallesi Camii","reg"],"w1238049044":["Corum Mahallesi Camii","reg"],"w1238502846":["Demirli Mahallesi Camii","reg"],"w1255958226":["Bekirler Mahallesi Camii","reg"],"w1205710458":["Köselli Mahallesi Camii","reg"],"w1239047075":["Sırıklı Mahallesi Camii","reg"],"w1242740104":["Çamköy Mahallesi Camii","reg"],"w1242740105":["Deşdemir Mahallesi Camii","reg"],"w1371155487":["Alikurt Mahallesi Camii","reg"],"w713384968":["Başçeşme Mahallesi Camii","reg"],"w115774213":["Türlübey Mahallesi Camii","reg"],"w1237683192":["Çamköy Mahallesi Camii","reg"],"w1237683193":["Derbent Mahallesi Camii","reg"],"w1240403728":["Yayla Mahallesi Camii","reg"],"w1240403729":["Gülalan Mahallesi Camii","reg"],"w813877890":["Bozalan Mahallesi Camii","reg"],"w1230574357":["Kerimler Mahallesi Camii","reg"],"w1230574358":["Çamrak Mahallesi Camii","reg"],"w1237244051":["Çorbacılar Mahallesi Camii","reg"],"w1237683261":["Koparan Mahallesi Camii","reg"],"w1237683262":["Karagözler Mahallesi Camii","reg"],"w1127489535":["Karateke Mahallesi Camii","reg"],"w1237985101":["Menteşe Mahallesi Camii","reg"],"w1237987873":["Akbaş Mahallesi Camii","reg"],"w713784334":["Sapaca Mahallesi Camii","reg"],"w1205896591":["Narlı Mahallesi Camii","reg"],"w1221963685":["Alanyurt Mahallesi Camii","reg"],"w304954071":["Muslugüme Mahallesi Camii","reg"],"w1237683880":["Yeşilyayla Mahallesi Camii","reg"],"w1230579182":["Haytabey Mahallesi Camii","reg"],"w366281037":["Küçükdere Mahallesi Camii","reg"],"w1238502848":["Duacılı Mahallesi Camii","reg"],"w1239043831":["Tepeköy Mahallesi Camii","reg"],"w395882190":["Ahmetli Mahallesi Camii","reg"],"w1221989132":["Akyar Mahallesi Camii","reg"],"w305096768":["Sofular Mahallesi Camii","reg"],"w512203638":["Pınarlık Mahallesi Camii","reg"],"w557557395":["Derinkuyu Mahallesi Camii","reg"],"w1238508179":["Karakaya Mahallesi Camii","reg"],"w1088616082":["Taşçılar Mahallesi Camii","reg"],"w1197965525":["Ayvacık Mahallesi Camii","reg"],"w1221706321":["Sofular Mahallesi Camii","reg"],"w714064710":["Çaltı Mahallesi Camii","reg"],"w714490298":["Gölcük Mahallesi Camii","reg"],"w1242485208":["Belence Mahallesi Camii","reg"],"w314845245":["Koçak Mahallesi Camii","reg"],"w356570944":["İnceköy Mahallesi Camii","reg"],"w402959519":["Kavakköy Mahallesi Camii","reg"],"w713538728":["Reşadiye Mahallesi Camii","reg"],"w714420770":["Somak Mahallesi Camii","reg"],"w717531263":["Yalınlı Mahallesi Camii","reg"],"w717549934":["Yakacık Mahallesi Camii","reg"],"w717952106":["İshaklı Mahallesi Camii","reg"],"w1159613925":["Topyolu Mahallesi Camii","reg"],"w314524172":["Tellikaya Mahallesi Camii","reg"],"w1389298442":["Hasanpınar Mahallesi Camii","reg"],"w1391761634":["Kurudere Mahallesi Camii","reg"],"w1531334076":["Tilkilik Mahallesi Camii","reg"],"w304478435":["Meydanlık Mahallesi Camii","reg"],"w310927369":["Çölağan Mahallesi Camii","reg"],"w403579298":["Güngeçti Mahallesi Camii","reg"],"w495691297":["Başhan Mahallesi Camii","reg"],"w495691298":["Topraklı Mahallesi Camii","reg"],"w562259725":["Çakallı Mahallesi Camii","reg"],"w574122546":["Korukçu Mahallesi Camii","reg"],"w574816365":["Göksu Mahallesi Camii","reg"],"w591149614":["İsapınar Mahallesi Camii","reg"],"w715656785":["Ofköy Mahallesi Camii","reg"],"w715656786":["Belli Mahallesi Camii","reg"],"w1350904518":["Yeşilsırt Mahallesi Camii","reg"],"w1163595520":["Gözekaya Mahallesi Camii","reg"],"w1450022527":["Akçoban Mahallesi Camii","reg"],"w1450177737":["Salihli Mahallesi Camii","reg"],"w1573947285":["Bademli Mahallesi Camii","reg"],"w770730173":["Dibektaş Mahallesi Camii","reg"],"w817437300":["Çukurdere Mahallesi Camii","reg"],"w1410344910":["Koçbaba Mahallesi Camii","reg"],"w1449599953":["Mutluca Mahallesi Camii","reg"],"w1470097266":["Varınca Mahallesi Camii","reg"],"w1593752921":["Çökeksu Mahallesi Camii","reg"],"w783637813":["Ormankaya Mahallesi Camii","reg"],"w1094091015":["Arkbaşı Mahallesi Camii","reg"],"w1156518129":["Düzce Mahallesi Camii","reg"],"w1163594176":["Gürbeyli Mahallesi Camii","reg"],"w1351758586":["Yünlüce Mahallesi Camii","reg"],"w1383203543":["Gökçe Mahallesi Camii","reg"],"r5724773":["Bağdere Mahallesi Camii","reg"],"w1382920499":["Başdeğirmen Mahallesi Camii","reg"],"w1396510192":["Karacalar Mahallesi Camii","reg"],"w1446370369":["Doluçanak Mahallesi Camii","reg"],"w1446370427":["Sarıbuğday Mahallesi Camii","reg"],"w327199661":["Gökçetevek Mahallesi Camii","reg"],"w562298503":["Alibey Mahallesi Camii","reg"],"w303008753":["Dervişhasan Mahallesi Camii","reg"],"w495411056":["Hızır İlyas Mahallesi Camii","reg"],"w563326945":["Kozan Mahallesi Camii","reg"],"w715656801":["Alabal Mahallesi Camii","reg"],"w787193632":["Gencan Mahallesi Camii","reg"],"w944139683":["Süngüler Mahallesi Camii","reg"],"w1434564721":["Hantepe Mahallesi Camii","reg"],"w1054258721":["Konuksever Mahallesi Camii","reg"],"w1329854532":["Yabanardı Mahallesi Camii","reg"],"w1329854536":["Gürüz Mahallesi Camii","reg"],"w1534217626":["Bayrak Mahallesi Camii","reg"],"w1534228173":["Toplu Mahallesi Camii","reg"],"w1589915516":["Pınarlı Mahallesi Camii","reg"],"w769754355":["Günaşan Mahallesi Camii","reg"],"w770730172":["Kayagediği Mahallesi Camii","reg"],"w1470233967":["Ayveri Mahallesi Camii","reg"],"w1530036044":["Düzova Mahallesi Camii","reg"],"w1587345283":["Sevindik Mahallesi Camii","reg"],"w575095489":["Aktepe Mahallesi Camii","reg"],"w582036700":["Tekkaynak Mahallesi Camii","reg"],"w715731033":["Karalar Mahallesi Camii","reg"],"w1126643590":["Kalkın Köyü Camii","reg"],"w96830851":["Dereköy Köyü Camii","reg"],"w1262155767":["Yeşiltepe Köyü Camii","reg"],"w1262146503":["Kadıoğlu Mahallesi Camii","reg"],"w1262447187":["Akbıyıklar Köyü Camii","reg"],"w1324608360":["Çamlısu Köyü Camii","reg"],"w357476513":["Güldere Köyü Camii","reg"],"w515659252":["Aktarla Köyü Camii","reg"],"w1252382430":["Muhapdede Köyü Camii","reg"],"w1113342810":["Yakabaşı Köyü Camii","reg"],"w1258972361":["Pazarcık Köyü Camii","reg"],"w356260860":["Sultaniye Köyü Camii","reg"],"w1115232067":["Yeniyer Köyü Camii","reg"],"w1251161507":["Yoğunpelit Köyü Camii","reg"],"w1251161508":["Mengen Köyü Camii","reg"],"w1251161512":["Aydınyayla Köyü Camii","reg"],"w1251536505":["Sarıkaya Köyü Camii","reg"],"w1113346270":["Esenli Köyü Camii","reg"],"w1253256440":["Kırkharman Köyü Camii","reg"],"w492562261":["Yeniköy Köyü Camii","reg"],"w252285891":["Karabulut Köyü Camii","reg"],"w518601801":["Yolüstü Köyü Camii","reg"],"w524021202":["Musabeyli Köyü Camii","reg"],"w918721638":["Hasanağa Köyü Camii","reg"],"w1210726343":["Yazır Köyü Camii","reg"],"w1236246997":["Işıklı Köyü Camii","reg"],"w1236246998":["Sütçüler Köyü Camii","reg"],"w315264643":["Küçük Evren Köyü Camii","reg"],"w315264646":["Yenice Köyü Camii","reg"],"w315264647":["Şehitler Köyü Camii","reg"],"w1218276988":["Abalar Köyü Camii","reg"],"w1033469891":["Mercan Köyü Camii","reg"],"w1236844155":["Karacaali Köyü Camii","reg"],"w1237210167":["Çeltik Köyü Camii","reg"],"w926300863":["Maltepe Köyü Camii","reg"],"w255673490":["Kavaklı Köyü Camii","reg"],"w303003551":["Hacıdanişment Köyü Camii","reg"],"w518601812":["Taşlımüsellim Köyü Camii","reg"],"w518601817":["Sinanköy Köyü Camii","reg"],"w1218278522":["Karahamza Köyü Camii","reg"],"w1247512904":["Kavaklı Köyü Camii","reg"],"w760395251":["Saatağacı Köyü Camii","reg"],"w992388885":["Umurca Köyü Camii","reg"],"w1218274761":["Yağcılı Köyü Camii","reg"],"w303003553":["Tatarlar Köyü Camii","reg"],"w303003571":["Keramettin Köyü Camii","reg"],"w1218276991":["Saçlımüsellim Köyü Camii","reg"],"w1218278524":["Karayayla Köyü Camii","reg"],"w1247513171":["Muhacirkadı Köyü Camii","reg"],"w760395260":["Kavakayazma Köyü Camii","reg"],"w930659229":["Balabankoru Köyü Camii","reg"],"w992432715":["Çavuşlu Köyü Camii","reg"],"w1180418572":["Bahadırlar Köyü Camii","reg"],"w705048534":["Doğankuş Köyü Camii","reg"],"w1159631542":["Deveci Köyü Camii","reg"],"w1159639421":["Yeşilbelen Köyü Camii","reg"],"w1162432566":["Hamzalı Köyü Camii","reg"],"w1162432567":["Kızılca Köyü Camii","reg"],"w1162433124":["Akarbaşı Köyü Camii","reg"],"w1390649800":["Kocadayı Köyü Camii","reg"],"w1160449278":["Yazıbaşı Köyü Camii","reg"],"w1162432222":["Köprüdere Köyü Camii","reg"],"w1170527119":["Gedikyurt Köyü Camii","reg"],"w1591173907":["Muratbağı Köyü Camii","reg"],"w1591173913":["Adalı Köyü Camii","reg"],"w1591173924":["Gülçatı Köyü Camii","reg"],"w1382980882":["Altıntarla Köyü Camii","reg"],"w754863399":["Kızıltepe Köyü Camii","reg"],"w776504964":["Yenibahçe Köyü Camii","reg"],"w1163857878":["Gemtepe Köyü Camii","reg"],"w1177463832":["Bürüncek Köyü Camii","reg"],"w1180413914":["Güngören Köyü Camii","reg"],"w579916441":["Çöpler Köyü Camii","reg"],"w1173591921":["Başbağlar Köyü Camii","reg"],"w1180413971":["Yıldızlı Köyü Camii","reg"],"w1180420189":["Çanakçı Köyü Camii","reg"],"w1395944875":["Dutluca Köyü Camii","reg"],"w1113006407":["Hacıköy Köyü Camii","reg"],"w1177465700":["Alaçayır Köyü Camii","reg"],"w1187774312":["Bostandere Köyü Camii","reg"],"w1189828910":["Akçiğdem Köyü Camii","reg"],"w1190540621":["Damlaca Köyü Camii","reg"],"w1190751010":["Çatak Köyü Camii","reg"],"w1190751011":["Dolaylı Köyü Camii","reg"],"w1173587757":["Demirgeçit Mahallesi Camii","reg"],"w1173587927":["Beypınarı Mahallesi Camii","reg"],"w1173591369":["Kuzuluk Mahallesi Camii","reg"],"w1173591370":["Başovacık Mahallesi Camii","reg"],"w1173591371":["Başkent Mahallesi Camii","reg"],"w1173591372":["Ahırcık Mahallesi Camii","reg"],"w1181598222":["Bingöze Mahallesi Camii","reg"],"w1181757580":["Özbek Mahallesi Camii","reg"],"w1181757582":["Sakalıkesik Mahallesi Camii","reg"],"w1181765270":["Alaybeyi Mahallesi Camii","reg"],"w1181766455":["Düztoprak Mahallesi Camii","reg"],"w313811600":["Çiğdemli Mahallesi Camii","reg"],"w313811604":["Kumluyazı Mahallesi Camii","reg"],"w787260059":["Ağören Mahallesi Camii","reg"],"w1000438285":["Turaç Mahallesi Camii","reg"],"w1181930190":["Dönertaş Mahallesi Camii","reg"],"w1182013032":["İncesu Mahallesi Camii","reg"],"w1182170749":["Karaçuha Mahallesi Camii","reg"],"w1182398872":["Kemerli Mahallesi Camii","reg"],"w1448472858":["Alagöz Mahallesi Camii","reg"],"w1483308646":["Yüzören Mahallesi Camii","reg"],"w583755178":["Kalender Mahallesi Camii","reg"],"w875847254":["Ağıllı Mahallesi Camii","reg"],"w953323662":["Ardı Mahallesi Camii","reg"],"w953323688":["Sekman Mahallesi Camii","reg"],"w986123124":["Çamurlu Mahallesi Camii","reg"],"w986123127":["Kırkgözeler Mahallesi Camii","reg"],"w1162461845":["Mollacelil Mahallesi Camii","reg"],"w1162461848":["Kızılahmet Mahallesi Camii","reg"],"w1162462269":["Akgelin Mahallesi Camii","reg"],"w1163890402":["İsmail Mahallesi Camii","reg"],"w1170535320":["Yelpiz Mahallesi Camii","reg"],"w1162473060":["Çepi Mahallesi Camii","reg"],"w984615578":["Karaağıl Mahallesi Camii","reg"],"w984615581":["Karasu Mahallesi Camii","reg"],"w984615585":["Köyceğiz Mahallesi Camii","reg"],"w984615587":["Çakmaközü Mahallesi Camii","reg"],"w1396807496":["Duman Mahallesi Camii","reg"],"w1396807500":["Karaköprü Mahallesi Camii","reg"],"w1182165570":["Dumankaya Mahallesi Camii","reg"],"w1182165597":["Gölçayır Mahallesi Camii","reg"],"w313391562":["Eğirmez Mahallesi Camii","reg"],"w873269855":["Soğuksu Mahallesi Camii","reg"],"w921480481":["Eyüpler Mahallesi Camii","reg"],"w986123129":["Buğdaylı Mahallesi Camii","reg"],"w986123131":["Emre Mahallesi Camii","reg"],"w986127793":["Akçam Mahallesi Camii","reg"],"w1181930624":["Güvenlik Mahallesi Camii","reg"],"w1179767382":["Tekeli Mahallesi Camii","reg"],"w1181312811":["Şendurak Mahallesi Camii","reg"],"w1181930625":["Damarlıtaş Mahallesi Camii","reg"],"w991483351":["Ayyıldız Mahallesi Camii","reg"],"w1179902919":["Köprübaşı Mahallesi Camii","reg"],"w1179905858":["Olgun Mahallesi Camii","reg"],"w1180646747":["Filizli Mahallesi Camii","reg"],"w1180660839":["Yıldızkaya Mahallesi Camii","reg"],"w1221700241":["Taşlıgüney Mahallesi Camii","reg"],"w1002887652":["Yiğittaşı Mahallesi Camii","reg"],"w1002887653":["Ovaköy Mahallesi Camii","reg"],"w1181767708":["Sunak Mahallesi Camii","reg"],"w1181767709":["Tepecik Mahallesi Camii","reg"],"w1181767710":["Çakırtaş Mahallesi Camii","reg"],"w1182166341":["Otlukkapı Mahallesi Camii","reg"],"w1182166345":["Bulkasım Mahallesi Camii","reg"],"w1182169401":["Övenler Mahallesi Camii","reg"],"w1182169404":["Porsuk Mahallesi Camii","reg"],"w757788089":["Epsemce Mahallesi Camii","reg"],"w1094057923":["Yaylaözü Mahallesi Camii","reg"],"w1181982659":["Kumaşkaya Mahallesi Camii","reg"],"w1181982876":["Ambaralan Mahallesi Camii","reg"],"w962217887":["Göztepe Mahallesi Camii","reg"],"w1000420789":["Kalaycı Mahallesi Camii","reg"],"w1000433469":["Gökoğlan Mahallesi Camii","reg"],"w1163890403":["Akdağ Mahallesi Camii","reg"],"w1163890411":["Karatepe Mahallesi Camii","reg"],"w1173374705":["Dengiz Mahallesi Camii","reg"],"w1173374706":["İncesu Mahallesi Camii","reg"],"w1175613339":["Yoncalı Mahallesi Camii","reg"],"w1462795278":["Mescitli Mahallesi Camii","reg"],"w857825243":["Erence Mahallesi Camii","reg"],"w1181951073":["Söğütlü Mahallesi Camii","reg"],"w1181978629":["Karlı Mahallesi Camii","reg"],"w735395038":["Erikli Mahallesi Camii","reg"],"w978237504":["Balıklı Mahallesi Camii","reg"],"w1092174916":["Söğütyanı Mahallesi Camii","reg"],"w380728069":["Güzelova Mahallesi Camii","reg"],"w956520494":["Yolgeçti Mahallesi Camii","reg"],"w1000433475":["Budaklar Mahallesi Camii","reg"],"w1000433477":["Kızılca Mahallesi Camii","reg"],"w1159643048":["Gökçeşeyh Mahallesi Camii","reg"],"w1159643718":["Karaşeyh Mahallesi Camii","reg"],"w1159644426":["Taşağıl Mahallesi Camii","reg"],"w1410581211":["Çirişli Mahallesi Camii","reg"],"w1000509438":["Ardıçlı Mahallesi Camii","reg"],"w1181289167":["Soğuksu Mahallesi Camii","reg"],"w1181601392":["Armutlu Mahallesi Camii","reg"],"w1189582128":["Çayırbaşı Mahallesi Camii","reg"],"w1282351704":["Güllübağ Mahallesi Camii","reg"],"w1396591704":["Özlüce Mahallesi Camii","reg"],"w978233809":["Çakmaklı Mahallesi Camii","reg"],"w1161998008":["İçmesu Mahallesi Camii","reg"],"w1182409967":["Dolunay Mahallesi Camii","reg"],"w410853535":["Özyurt Mahallesi Camii","reg"],"w1230834994":["Esence Mahallesi Camii","reg"],"w1243168982":["Yeniyurt Mahallesi Camii","reg"],"w1243168983":["Süleymaniye Mahallesi Camii","reg"],"w1243168984":["Yalınlı Mahallesi Camii","reg"],"w1249800086":["Okçu Mahallesi Camii","reg"],"w1231015467":["Atlas Mahallesi Camii","reg"],"w1249890382":["Üçbaşlı Mahallesi Camii","reg"],"w1249890384":["Hamidiye Mahallesi Camii","reg"],"w1249897952":["Çukurören Mahallesi Camii","reg"],"w1249902441":["Korucu Mahallesi Camii","reg"],"w1249903095":["Adahisar Mahallesi Camii","reg"],"w1249903098":["Karaçam Mahallesi Camii","reg"],"w496119253":["Koyunağılı Mahallesi Camii","reg"],"w742402743":["Sekiören Mahallesi Camii","reg"],"w1453504083":["Akkaya Mahallesi Camii","reg"],"w834177115":["Karaçay Mahallesi Camii","reg"],"w1232598167":["Fethiye Mahallesi Camii","reg"],"w1363875972":["Doğançayır Mahallesi Camii","reg"],"w385247773":["Karacalık Mahallesi Camii","reg"],"w1016886907":["Karaburhan Mahallesi Camii","reg"],"w1219770775":["Göktepe Mahallesi Camii","reg"],"w1231082415":["Buzluca Mahallesi Camii","reg"],"w1249800084":["Karacakaya Mahallesi Camii","reg"],"w1189569831":["Gökçekısık Mahallesi Camii","reg"],"w1231341862":["Keskin Mahallesi Camii","reg"],"w305535563":["Bozdağ Mahallesi Camii","reg"],"w456446600":["Eğriöz Mahallesi Camii","reg"],"w755100057":["Nemli Mahallesi Camii","reg"],"w875517818":["Satılmışoğlu Mahallesi Camii","reg"],"w309167924":["Erenköy Mahallesi Camii","reg"],"w309167925":["Kümbet Akpınar Mahallesi Camii","reg"],"w309172319":["Kümbet Yeniköy Mahallesi Camii","reg"],"w1098209754":["Yolağzı Mahallesi Camii","reg"],"w1098451953":["Yazır Mahallesi Camii","reg"],"w1144655279":["Korucak Mahallesi Camii","reg"],"w1146009512":["Kayalar Mahallesi Camii","reg"],"w1170008843":["Gürbaşak Mahallesi Camii","reg"],"w521344302":["Kamışlı Mahallesi Camii","reg"],"w1138638565":["Hamidiye Mahallesi Camii","reg"],"w1138680680":["Kırışkal Mahallesi Camii","reg"],"w1138945059":["Mesthüyük Mahallesi Camii","reg"],"w343694821":["Kartal Mahallesi Camii","reg"],"w343698392":["Kırkpınar Mahallesi Camii","reg"],"w1143767019":["Kavunluk Mahallesi Camii","reg"],"w1303223215":["Çavuşbaşı Mahallesi Camii","reg"],"w1460250630":["Taşyazı Mahallesi Camii","reg"],"w1138711266":["Güngören Mahallesi Camii","reg"],"w1139016154":["Çerçili Mahallesi Camii","reg"],"w1139025157":["Köklü Mahallesi Camii","reg"],"w1161679091":["Yesemek Mahallesi Camii","reg"],"w1068539502":["Cevizli Mahallesi Camii","reg"],"w1138566584":["Yoğuntaş Mahallesi Camii","reg"],"w1143868420":["Ekinli Mahallesi Camii","reg"],"w1144188287":["Cebeler Mahallesi Camii","reg"],"w1148222094":["Hacıköprü Mahallesi Camii","reg"],"w1213588221":["Gerciğin Mahallesi Camii","reg"],"w1303045504":["Çubukdiken Mahallesi Camii","reg"],"w1303048711":["Akpınar Mahallesi Camii","reg"],"w1303420236":["Deredüzü Mahallesi Camii","reg"],"w1377262711":["Yaycı Mahallesi Camii","reg"],"w353191505":["Tiyekli Mahallesi Camii","reg"],"w354572664":["Kaleboynu Mahallesi Camii","reg"],"w358504807":["Kürüm Mahallesi Camii","reg"],"w852363817":["Geneyik Mahallesi Camii","reg"],"w884334553":["Burç Karakuyu Mahallesi Camii","reg"],"w884334555":["Serince Mahallesi Camii","reg"],"w904134602":["Narlıca Mahallesi Camii","reg"],"w904134603":["Yaylacık Mahallesi Camii","reg"],"w982086773":["Çevreli Mahallesi Camii","reg"],"w1140265152":["Acaroba Mahallesi Camii","reg"],"w346880699":["Karadede Mahallesi Camii","reg"],"w353168942":["Zülfikar Mahallesi Camii","reg"],"w355109240":["Erikli Mahallesi Camii","reg"],"w355109251":["Karpuzkaya Mahallesi Camii","reg"],"w355668385":["İbrahimşehir Mahallesi Camii","reg"],"w383753192":["Atabek Mahallesi Camii","reg"],"w396191462":["Kozluyazı Mahallesi Camii","reg"],"w1189820970":["Subaşı Köyü Camii","reg"],"w1189820972":["Konaklı Köyü Camii","reg"],"w1190610954":["Gökçebel Köyü Camii","reg"],"w1124912775":["İcilli Köyü Camii","reg"],"w1124912778":["Kışla Köyü Camii","reg"],"w481014699":["Demircili Köyü Camii","reg"],"w1465080282":["Yaylacık Köyü Camii","reg"],"w390438716":["Aksu Köyü Camii","reg"],"w734852591":["Yeşiltepe Köyü Camii","reg"],"w580572335":["Bahçecik Köyü Camii","reg"],"w622293239":["Aralıcak Köyü Camii","reg"],"w1181285426":["Maksutlu Köyü Camii","reg"],"w480615193":["Ardıç Köyü Camii","reg"],"w482052334":["Fırınlı Köyü Camii","reg"],"w1180664263":["Yolbaşı Köyü Camii","reg"],"w617771015":["Unaca Köyü Camii","reg"],"w1189826503":["Çakılkaya Köyü Camii","reg"],"w1189830937":["Kaledere Köyü Camii","reg"],"w226703925":["Taşçılar Köyü Camii","reg"],"w479993275":["Yuvacık Mahallesi Camii","reg"],"w1189647180":["Taşcılı Köyü Camii","reg"],"w1190527722":["Gürpınar Köyü Camii","reg"],"w226676143":["Sultankonağı Köyü Camii","reg"],"w554448681":["Kavaklar Mahallesi Camii","reg"],"w1114900282":["Kızılca Köyü Camii","reg"],"w1189331558":["Nazlıçayır Köyü Camii","reg"],"w1189356127":["Yenice Köyü Camii","reg"],"w1189356749":["Söğütağıl Köyü Camii","reg"],"w1189363982":["Süngübayır Köyü Camii","reg"],"w1189376591":["Demirören Köyü Camii","reg"],"w437574978":["Sargınkaya Köyü Camii","reg"],"w482863092":["Tamzı Köyü Camii","reg"],"w482863093":["Akçahisar Köyü Camii","reg"],"w484541764":["Erdemler Köyü Camii","reg"],"w484541769":["Akpınar Köyü Camii","reg"],"w484552381":["Örenler Köyü Camii","reg"],"w1113555008":["Gültepe Köyü Camii","reg"],"w1113622349":["Dereyüzü Köyü Camii","reg"],"w1189608237":["Balkaya Köyü Camii","reg"],"w1189608238":["Örenbel Köyü Camii","reg"],"w1189621551":["Balıklı Köyü Camii","reg"],"w1189621554":["Çimenli Köyü Camii","reg"],"w1189621857":["Sarışeyh Köyü Camii","reg"],"w1190306465":["Kınalıtaş Köyü Camii","reg"],"w1190306468":["Aşut Köyü Camii","reg"],"w1190306470":["Eskikadı Köyü Camii","reg"],"w1190749294":["Güneyçevirme Köyü Camii","reg"],"w1190749650":["Deliler Köyü Camii","reg"],"w1190749652":["Dölek Köyü Camii","reg"],"w1190749653":["Yeniköy Köyü Camii","reg"],"w436237282":["Aksöğüt Köyü Camii","reg"],"w482708878":["Alaçat Köyü Camii","reg"],"w1190521274":["Özbeyli Köyü Camii","reg"],"w1190521276":["Övünce Köyü Camii","reg"],"w305509092":["Oylumdere Köyü Camii","reg"],"w1186667315":["Kuşluk Köyü Camii","reg"],"w1186776102":["Yaylalı Köyü Camii","reg"],"w1186197646":["Alınyayla Köyü Camii","reg"],"w1190307596":["Boğazyayla Köyü Camii","reg"],"w1190749799":["Kavakpınarı Köyü Camii","reg"],"w1190800857":["Günyüzü Köyü Camii","reg"],"w1190801710":["Koyunbaba Köyü Camii","reg"],"w1163325032":["Keçili Köyü Camii","reg"],"w1230594279":["Bayat Köyü Camii","reg"],"w1230758955":["Harmanören Köyü Camii","reg"],"w695032474":["Kırıntı Köyü Camii","reg"],"w1210911436":["Akdağ Köyü Camii","reg"],"w1218266224":["Keçili Köyü Camii","reg"],"w310341970":["Balcı Köyü Camii","reg"],"w401352010":["İğdecik Köyü Camii","reg"],"w1007584894":["Kaplanlı Köyü Camii","reg"],"w1236505346":["Çukurören Köyü Camii","reg"],"w1236538436":["Yenitepe Köyü Camii","reg"],"w1236538437":["Yeşilyurt Köyü Camii","reg"],"w1217707964":["Ortayazı Köyü Camii","reg"],"w1217010473":["Müezzinler Köyü Camii","reg"],"w1590613234":["Çukurca Köyü Camii","reg"],"w1226194113":["Küçük Kabaca Köyü Camii","reg"],"w1240159146":["Akçaşar Köyü Camii","reg"],"w1240159148":["Eyüpler Köyü Camii","reg"],"w1240159152":["Gökçeali Köyü Camii","reg"],"w1240357116":["Kırkbaş Köyü Camii","reg"],"w1240357122":["Mısırlı Köyü Camii","reg"],"w1216794547":["Kıyakdede Köyü Camii","reg"],"w1218268776":["Karayaka Köyü Camii","reg"],"w310341953":["Yeniköy Köyü Camii","reg"],"w310341965":["Muratbağı Köyü Camii","reg"],"w1163555100":["Ortaköy Camii","reg"],"w1171058487":["Adetli Köyü Camii","reg"],"w1171058682":["Babacan Köyü Camii","reg"],"w1171061025":["Kuzugüden Köyü Camii","reg"],"w1141073907":["Yazıdere Mahallesi Camii","reg"],"w1213004439":["Türksevin Mahallesi Camii","reg"],"w1213004440":["Çukurpınar Mahallesi Camii","reg"],"w323404170":["Alemdar Mahallesi Camii","reg"],"w641517204":["Karagöz Mahallesi Camii","reg"],"w1331908500":["Kargaçayırı Mahallesi Camii","reg"],"w339541471":["Kumarlı Mahallesi Camii","reg"],"w398302016":["Kabaklar Mahallesi Camii","reg"],"w886157167":["Altınyayla Mahallesi Camii","reg"],"w1147855141":["Sarıkaya Mahallesi Camii","reg"],"w1143686900":["Gündere Mahallesi Camii","reg"],"w355983445":["Ağlıca Mahallesi Camii","reg"],"w1213244674":["Tahirbey Mahallesi Camii","reg"],"w1147808230":["Öşlü Mahallesi Camii","reg"],"w1214274291":["Suluyayla Mahallesi Camii","reg"],"w541294768":["Kızıldamlar Mahallesi Camii","reg"],"w1031792680":["Yiğitler Mahallesi Camii","reg"],"w1214302287":["Salmanlı Mahallesi Camii","reg"],"w1479871919":["Sultanlar Mahallesi Camii","reg"],"w1479875927":["Eğrice Mahallesi Camii","reg"],"w1149153886":["Doluca Mahallesi Camii","reg"],"w338921278":["Çobantepe Mahallesi Camii","reg"],"w1503829425":["Bayındır Köyü Camii","reg"],"w1503829434":["Kuzören Köyü Camii","reg"],"w1285073510":["Karaağaç Köyü Camii","reg"],"w1285512363":["Başboyunduruk Köyü Camii","reg"],"w535486013":["Ganibeyler Köyü Camii","reg"],"w1229053184":["Pınarönü Köyü Camii","reg"],"w1411121944":["Balkusan Köyü Camii","reg"],"w1214759105":["Çatak Köyü Camii","reg"],"w1214759107":["Göçer Köyü Camii","reg"],"w309899661":["Burhan Köyü Camii","reg"],"w593241789":["Yılangömü Köyü Camii","reg"],"w1423867375":["Sinci Köyü Camii","reg"],"w1423867379":["Mecidiye Köyü Camii","reg"],"w1175045596":["Çetindurak Köyü Camii","reg"],"w1175045597":["Kalkankale Köyü Camii","reg"],"w1175255146":["Duraklı Köyü Camii","reg"],"w1175255734":["Küçük Çatma Köyü Camii","reg"],"w1175255735":["Meydancık Köyü Camii","reg"],"w106530074":["Bacalı Köyü Camii","reg"],"w106531546":["Alem Köyü Camii","reg"],"w1171997693":["Çatak Köyü Camii","reg"],"w1179663385":["Karakale Köyü Camii","reg"],"w1180612935":["Şatıroğlu Köyü Camii","reg"],"w1310008589":["Oyuklu Köyü Camii","reg"],"w731745434":["Derinöz Köyü Camii","reg"],"w1176281672":["Akbaba Köyü Camii","reg"],"w1176283817":["Başkaya Köyü Camii","reg"],"w1179663711":["Verimli Köyü Camii","reg"],"w1179663712":["Kocabahçe Köyü Camii","reg"],"w1179699695":["Küçük Yusuf Köyü Camii","reg"],"w1179700333":["Akdere Köyü Camii","reg"],"w1179710944":["Ağadeve Köyü Camii","reg"],"w740626233":["Bozkale Köyü Camii","reg"],"w740626240":["Çağlayan Köyü Camii","reg"],"w740626248":["Aydınalan Köyü Camii","reg"],"w1171218970":["Akören Köyü Camii","reg"],"w1176260409":["Esenkır Köyü Camii","reg"],"w1176269810":["Tunçkaya Köyü Camii","reg"],"w1176271152":["Ortaköy Köyü Camii","reg"],"w1176271153":["Paslı Köyü Camii","reg"],"w1177459786":["Kömürlü Köyü Camii","reg"],"w1177459787":["Çilehane Köyü Camii","reg"],"w1177459788":["Çukurayva Köyü Camii","reg"],"w1177459789":["Çaybük Köyü Camii","reg"],"w1171245805":["Şehitemin Köyü Camii","reg"],"w1177461215":["Armutlu Köyü Camii","reg"],"w1177461225":["Başköy Köyü Camii","reg"],"w1179712074":["Altınbulak Köyü Camii","reg"],"w1181930195":["Parmakdere Köyü Camii","reg"],"w1467058783":["Köroğlu Köyü Camii","reg"],"w1467058789":["Süngütaşı Köyü Camii","reg"],"w1161992090":["Bayburt Köyü Camii","reg"],"w1161994983":["Eskigeçit Köyü Camii","reg"],"w1161994984":["Kekeç Köyü Camii","reg"],"w1161996120":["Başköy Köyü Camii","reg"],"w1179701187":["Kaynarlı Köyü Camii","reg"],"w1179701188":["Baykara Köyü Camii","reg"],"w1179701189":["Hasbey Köyü Camii","reg"],"w1179701190":["Darboğaz Köyü Camii","reg"],"w1179710946":["Gelinalan Köyü Camii","reg"],"w1179710947":["Koyunyurdu Köyü Camii","reg"],"w1179710948":["İğdir Köyü Camii","reg"],"w1181292429":["Cavlak Köyü Camii","reg"],"w1181292430":["Kırkpınar Köyü Camii","reg"],"w1181744409":["Akpınar Köyü Camii","reg"],"w1181744410":["Karaçayır Köyü Camii","reg"],"w1181744411":["Alisofu Köyü Camii","reg"],"w120292191":["Eskigazi Köyü Camii","reg"],"w857830785":["Yalnızçam Köyü Camii","reg"],"w507473443":["Yeşilyuva Köyü Camii","reg"],"w1268988004":["Başköy Köyü Camii","reg"],"w1285512926":["Kayabaşı Köyü Camii","reg"],"w1285513355":["Aksu Köyü Camii","reg"],"w1293055019":["Akıncılar Köyü Camii","reg"],"w1293056430":["İğdirkışla Mahallesi Camii","reg"],"w532874934":["Kayaboğazı Köyü Camii","reg"],"w546278043":["Üçpınar Köyü Camii","reg"],"w1274886083":["Kurtçular Köyü Camii","reg"],"w1305726344":["Adalar Köyü Camii","reg"],"w1310006538":["Hacıahmet Köyü Camii","reg"],"w1410036023":["Uğurlu Köyü Camii","reg"],"w1410036024":["Çayyaka Köyü Camii","reg"],"w1410037276":["Çataloluk Köyü Camii","reg"],"w1411093174":["Alayazı Köyü Camii","reg"],"w1268653649":["Köşeler Köyü Camii","reg"],"w1285553006":["Kapaklı Köyü Camii","reg"],"w1304819234":["Şeyhbali Köyü Camii","reg"],"w1304968951":["Göynükören Köyü Camii","reg"],"w1305198590":["Erenler Köyü Camii","reg"],"w538916011":["Ahlatçık Köyü Camii","reg"],"w540159450":["Bozkoca Köyü Camii","reg"],"w540160723":["Akçapınar Köyü Camii","reg"],"w1410046663":["Boğazcık Köyü Camii","reg"],"w506361765":["Başköy Köyü Camii","reg"],"w99834047":["Akçasu Köyü Camii","reg"],"w1268566976":["Karakuz Köyü Camii","reg"],"w1282390912":["Akçakese Köyü Camii","reg"],"w1303438682":["Kurusaray Köyü Camii","reg"],"w1303438683":["İnceboğaz Köyü Camii","reg"],"w1304780537":["Çiğil Köyü Camii","reg"],"w1304780538":["Dokuzkat Köyü Camii","reg"],"w1304805716":["Başköy Köyü Camii","reg"],"w895465167":["Ahmetbey Köyü Camii","reg"],"w1282376697":["Ersizler Köyü Camii","reg"],"w1305735459":["Kesepınar Köyü Camii","reg"],"w1305905474":["Koyunkırtık Köyü Camii","reg"],"w679644153":["Taşpınar Köyü Camii","reg"],"w1285931131":["Akseki Köyü Camii","reg"],"w1287304696":["Alisaray Köyü Camii","reg"],"w1295689823":["Abdalhasan Köyü Camii","reg"],"w1296593273":["Alasökü Köyü Camii","reg"],"w1304436966":["Bademci Köyü Camii","reg"],"w1304638829":["Alamaşişli Köyü Camii","reg"],"w176879138":["Yeşilyurt Köyü Camii","reg"],"w749986707":["Kese Köyü Camii","reg"],"w1268145541":["Kınık Köyü Camii","reg"],"w532903854":["Sevinçören Köyü Camii","reg"],"w547917989":["Dedem Köyü Camii","reg"],"w1178044742":["Beyler Köyü Camii","reg"],"w1305193341":["Taşoluk Köyü Camii","reg"],"w316440755":["Terziler Mahallesi Camii","reg"],"w1112283420":["Kabaağaç Mahallesi Camii","reg"],"w438969120":["Antaplı Mahallesi Camii","reg"],"w629980865":["Dalca Mahallesi Camii","reg"],"w846892987":["Fulacık Mahallesi Camii","reg"],"w886458354":["Sevindikli Mahallesi Camii","reg"],"w316209083":["Süverler Mahallesi Camii","reg"],"w316864550":["Fethiye Mahallesi Camii","reg"],"w1020454741":["Üçhüyük Köyü Camii","reg"],"w1171491190":["Gecek Köyü Camii","reg"],"w1171491192":["Yalnızsaray Köyü Camii","reg"],"w1232839438":["Sevdiğin Köyü Camii","reg"],"w1232839439":["Pusan Köyü Camii","reg"],"w1241857871":["Alıncık Köyü Camii","reg"],"w1241857873":["Pınarcık Köyü Camii","reg"],"w1242790177":["Yapılcan Köyü Camii","reg"],"w1242800635":["Osmaniye Köyü Camii","reg"],"w1418832609":["Eymir Köyü Camii","reg"],"w1021679714":["Çömlekçi Köyü Camii","reg"],"w1237720312":["Çukurca Köyü Camii","reg"],"w1238310153":["Şenişler Köyü Camii","reg"],"w1238851085":["Abaş Köyü Camii","reg"],"w1241857867":["Tokul Köyü Camii","reg"],"w1241857868":["Çamdibi Köyü Camii","reg"],"w517930706":["Yağcılar Köyü Camii","reg"],"w871071590":["Çamırdık Köyü Camii","reg"],"w1020253527":["Fındıcak Köyü Camii","reg"],"w1191771827":["Tıraz Köyü Camii","reg"],"w122143809":["Berçin Köyü Camii","reg"],"w122217610":["Bükerler Köyü Camii","reg"],"w122267901":["Fıranlar Köyü Camii","reg"],"w1326483432":["Domur Köyü Camii","reg"],"w755108436":["Durabey Köyü Camii","reg"],"w1012029693":["Allıören Köyü Camii","reg"],"w1308966266":["Selkisaray Köyü Camii","reg"],"w1453504377":["Hamur Köyü Camii","reg"],"w737525558":["Yüylük Köyü Camii","reg"],"w1198580553":["Küreci Köyü Camii","reg"],"w1240151979":["Yarış Köyü Camii","reg"],"w1242137093":["Uzunçam Köyü Camii","reg"],"w1242137095":["Bahatlar Köyü Camii","reg"],"w1242142538":["Samrık Köyü Camii","reg"],"w1242497157":["Yeniköy Camii","reg"],"w1242502829":["Kabaklar Köyü Camii","reg"],"w245240056":["Köprücek Köyü Camii","reg"],"w552910801":["Esatlar Köyü Camii","reg"],"w552912204":["Konuş Köyü Camii","reg"],"w1184526735":["Soğuksu Köyü Camii","reg"],"w122121017":["Yelki Köyü Camii","reg"],"w1241861267":["Yeğinler Köyü Camii","reg"],"w1241861268":["Samralar Köyü Camii","reg"],"w1241915711":["Işıklar Köyü Camii","reg"],"w1241919332":["Yumrutaş Köyü Camii","reg"],"w1242145455":["Köpenez Köyü Camii","reg"],"w623062383":["Gümüşlü Köyü Camii","reg"],"w786214399":["Tepepınar Köyü Camii","reg"],"w789949664":["Hacıbaba Mahallesi Camii","reg"],"w821852077":["Dörtdeğirmen Mahallesi Camii","reg"],"w1198586874":["Alınören Köyü Camii","reg"],"w1242142548":["Kutluhallar Köyü Camii","reg"],"w1242475125":["Çatak Köyü Camii","reg"],"w1242488093":["Tokat Köyü Camii","reg"],"w1242488095":["Karaağıl Köyü Camii","reg"],"w1242488096":["Güldüren Köyü Camii","reg"],"w1022264140":["Kozluca Köyü Camii","reg"],"w1232099399":["Sırören Köyü Camii","reg"],"w1232099400":["Sünnet Yenice Köyü Camii","reg"],"w1232644688":["Körpe Köyü Camii","reg"],"w1232646596":["Mahmudiye Köyü Camii","reg"],"w1232653186":["Ağızören Köyü Camii","reg"],"w1232837827":["Kepez Köyü Camii","reg"],"w1232837828":["İshakçılar Köyü Camii","reg"],"w1232846874":["Sökmen Köyü Camii","reg"],"w1232851995":["Güllüdere Köyü Camii","reg"],"w1232852643":["Çubukiçi Köyü Camii","reg"],"w1232878833":["Çobanlar Köyü Camii","reg"],"w1233228358":["Söğütyaylası Köyü Camii","reg"],"w1233228360":["Ürünlü Çiftliği Köyü Camii","reg"],"w1233228361":["Muhatboğazı Köyü Camii","reg"],"w1233229029":["Geven Mahallesi Camii","reg"],"w1233229030":["Karaöz Köyü Camii","reg"],"w1233283030":["Çayca Köyü Camii","reg"],"w1237720310":["Anasultan Köyü Camii","reg"],"w1238310155":["Pullar Köyü Camii","reg"],"w1418856810":["Haymana Köyü Camii","reg"],"w1418856811":["İhsaniye Köyü Camii","reg"],"w1418856813":["Ahiler Köyü Camii","reg"],"w245307606":["Doğa Köyü Camii","reg"],"w245307622":["Dedik Köyü Camii","reg"],"w737036669":["Yazlıca Köyü Camii","reg"],"w754233029":["Sakaçiftliği Köyü Camii","reg"],"w754233033":["Göçeri Köyü Camii","reg"],"w755098087":["Eynegazi Köyü Camii","reg"],"w755098088":["Karsak Köyü Camii","reg"],"w755100059":["Darıca Köyü Camii","reg"],"w997714716":["Akoluk Köyü Camii","reg"],"w1020849745":["Karacaören Köyü Camii","reg"],"w1020849758":["Söğüt Köyü Camii","reg"],"w1020854977":["Sünnetçiler Köyü Camii","reg"],"w1020860849":["Köseler Köyü Camii","reg"],"w1020870384":["Örencik Köyü Camii","reg"],"w1020912701":["Sudöşeği Köyü Camii","reg"],"w114185393":["Yaykın Köyü Camii","reg"],"w114234860":["Pulluca Köyü Camii","reg"],"w1197279433":["Yassıeynihan Köyü Camii","reg"],"w1241020084":["Örenli Köyü Camii","reg"],"w1241872324":["Kayaışık Köyü Camii","reg"],"w1242193997":["İmranlar Köyü Camii","reg"],"w1242211037":["Kurduman Köyü Camii","reg"],"w1242211038":["İnkaya Köyü Camii","reg"],"w1242465925":["Çulhalar Köyü Camii","reg"],"w1242490167":["Karakoca Köyü Camii","reg"],"w314280481":["Çamlık Köyü Camii","reg"],"w122357141":["Karakaya Köyü Camii","reg"],"w122357143":["Bozbelen Köyü Camii","reg"],"w122362531":["Derbent Köyü Camii","reg"],"w1232960523":["Elmaağacı Köyü Camii","reg"],"w1233229096":["Çobanköy Camii","reg"],"w1242193998":["Aydınlar Köyü Camii","reg"],"w1242193999":["Gevrekler Köyü Camii","reg"],"w1242196023":["Uluçam Köyü Camii","reg"],"w1242466312":["Çınarcık Köyü Camii","reg"],"w244695662":["Nusretler Köyü Camii","reg"],"w244733597":["Gazelyakup Köyü Camii","reg"],"w245132677":["Ovacık Köyü Camii","reg"],"w245132680":["Karacakaş Köyü Camii","reg"],"w245297427":["Kargılı Köyü Camii","reg"],"w245297452":["Doğanlar Köyü Camii","reg"],"w245307598":["Gümüşgölcük Köyü Camii","reg"],"w245307625":["Şenlik Köyü Camii","reg"],"w517550912":["Eşen Köyü Camii","reg"],"w573405114":["Sekban Demirli Köyü Camii","reg"],"w573405116":["Dağdemirli Köyü Camii","reg"],"w736871492":["Karlı Köyü Camii","reg"],"w741811236":["Arifler Köyü Camii","reg"],"w244535198":["Yeşildere Köyü Camii","reg"],"w525404957":["Doğancılar Köyü Camii","reg"],"w736826401":["Zobu Köyü Camii","reg"],"w737027500":["Gökler Köyü Camii","reg"],"w821852091":["Gökağaç Köyü Camii","reg"],"w821852092":["Afşar Köyü Camii","reg"],"w1242145456":["Değirmendere Köyü Camii","reg"],"w1420671491":["Karakür Köyü Camii","reg"],"w1420671495":["Gürkuyu Köyü Camii","reg"],"w1008099438":["Nadırlı Köyü Camii","reg"],"w1315494957":["Minnetler Köyü Camii","reg"],"w639128488":["Kadıköy Camii","reg"],"w1190577351":["Sivriler Köyü Camii","reg"],"w757681116":["Kayalı Köyü Camii","reg"],"w1285483362":["Çamlıca Köyü Camii","reg"],"w1005765644":["Eldelek Köyü Camii","reg"],"w1285122842":["Akçakavak Köyü Camii","reg"],"w1285123772":["Kırlangıç Köyü Camii","reg"],"w1285123774":["Kılevli Köyü Camii","reg"],"w1311712205":["Bıyıkaydın Köyü Camii","reg"],"w1311712206":["Selamlı Köyü Camii","reg"],"w1311712208":["Kösedurak Köyü Camii","reg"],"w796926808":["Mehmetbey Obası Köyü Camii","reg"],"w96918238":["Işıklar Köyü Camii","reg"],"w1285153937":["Sarıyaka Köyü Camii","reg"],"w1285846571":["Akboğaz Köyü Camii","reg"],"w1312964877":["Şahçalı Köyü Camii","reg"],"w1390424267":["Dağobası Köyü Camii","reg"],"w954242630":["Alçılı Köyü Camii","reg"],"w1285477208":["Haydardede Köyü Camii","reg"],"w1285481878":["Cabatobası Köyü Camii","reg"],"w1285503543":["Dağ Solaklısı Köyü Camii","reg"],"w1285503545":["Kavlak Köyü Camii","reg"],"w1285503546":["Ceritmüminli Kasabası Camii","reg"],"w1285507378":["Polatyurdu Köyü Camii","reg"],"w1285507379":["Beşler Köyü Camii","reg"],"w1311435108":["Güzelyurt Köyü Camii","reg"],"w1311931437":["Ağaylı Köyü Camii","reg"],"w170004644":["Sarımbey Köyü Camii","reg"],"w1156265308":["Karaağıl Köyü Camii","reg"],"w1285170464":["Himmetuşağı Köyü Camii","reg"],"w1285170465":["Çebişler Köyü Camii","reg"],"w1285170467":["Hacıselimli Köyü Camii","reg"],"w1285170468":["Sofrazlı Köyü Camii","reg"],"w1285473934":["Deveci Köyü Camii","reg"],"w1285473935":["Demirci Köyü Camii","reg"],"w170316526":["Çiftlik Mehmetağa Köyü Camii","reg"],"w1285166369":["Ömeruşağı Köyü Camii","reg"],"w1285166370":["Ayvalı Köyü Camii","reg"],"w1285466817":["Avanoğlu Köyü Camii","reg"],"w1285840911":["Hasanali Köyü Camii","reg"],"w1285841900":["Yetikli Köyü Camii","reg"],"w171607381":["Derefakılı Köyü Camii","reg"],"w1244517741":["Külhüyük Köyü Camii","reg"],"w1285843384":["Üçkuyu Köyü Camii","reg"],"w1285843386":["Hüseyinli Köyü Camii","reg"],"w1315855615":["Çamalak Köyü Camii","reg"],"w1265043676":["Kekilliali Köyü Camii","reg"],"w1265045263":["Ağapınar Köyü Camii","reg"],"w1266778759":["Çadırlı Körmehmet Köyü Camii","reg"],"w1266778767":["Gökeşme Köyü Camii","reg"],"w1282385173":["Bayındır Köyü Camii","reg"],"w1282385175":["Değirmenözü Köyü Camii","reg"],"w562077429":["Karakaya Köyü Camii","reg"],"w853618136":["Ömerkahya Köyü Camii","reg"],"w981903102":["Yelek Köyü Camii","reg"],"w1244517744":["Taburoğlu Köyü Camii","reg"],"w1244517746":["Tatarilyas Yayla Köyü Camii","reg"],"w1244552157":["Sıdıklı İkizağıl Köyü Camii","reg"],"w1244848348":["Ecikağıl Köyü Camii","reg"],"w1244848349":["Karaboğaz Köyü Camii","reg"],"w1244848350":["Kesikköprü Köyü Camii","reg"],"w1244851574":["Güzler Köyü Camii","reg"],"w1249390897":["Sıdıklı Büyükoba Köyü Camii","reg"],"w1249390901":["Sıdıklı Küçükboğaz Köyü Camii","reg"],"w1268610337":["Yağmurlu Büyükoba Köyü Camii","reg"],"w1001044191":["Alahacılı Köyü Camii","reg"],"w1066374291":["Konurkale Köyü Camii","reg"],"w1246006674":["Çiçekli Köyü Camii","reg"],"w1285166368":["Kaleevci Köyü Camii","reg"],"w1285841353":["Gölcük Köyü Camii","reg"],"w1315306020":["Şahinoğlu Köyü Camii","reg"],"w1315306022":["Mahmutlu Köyü Camii","reg"],"w1315306023":["Yalnızağaç Köyü Camii","reg"],"w1315306024":["Çopraşık Köyü Camii","reg"],"w1315306263":["Tatbekirli Köyü Camii","reg"],"w1315306264":["Küçük Teflek Köyü Camii","reg"],"w738035520":["Harmanpınar Köyü Camii","reg"],"w1481550897":["Yaylacık Mahallesi Camii","reg"],"w1213229988":["Karababa Mahallesi Camii","reg"],"w1140669333":["Tokluca Mahallesi Camii","reg"],"w1213228788":["Şişman Mahallesi Camii","reg"],"w893765335":["Kuluşağı Mahallesi Camii","reg"],"w1212472475":["Akbaba Mahallesi Camii","reg"],"w1213233339":["Karaoğuz Mahallesi Camii","reg"],"w1213238494":["Yeniköy Mahallesi Camii","reg"],"w1369109194":["Yeşiltaş Mahallesi Camii","reg"],"w766434134":["Gümüşsu Mahallesi Camii","reg"],"w320521638":["Yolkoru Mahallesi Camii","reg"],"w1212472477":["Söğüt Mahallesi Camii","reg"],"w766478983":["Yenidamlar Mahallesi Camii","reg"],"w773060238":["Gülenköy Mahallesi Camii","reg"],"w921658872":["Kıyıcak Mahallesi Camii","reg"],"w767878403":["Teluşağı Mahallesi Camii","reg"],"w768314450":["Örmeli Mahallesi Camii","reg"],"w768642562":["Örnekköy Mahallesi Camii","reg"],"w768659442":["Bölünmez Mahallesi Camii","reg"],"w769505427":["Gündüz Mahallesi Camii","reg"],"w1263687774":["Hamidiye Mahallesi Camii","reg"],"w301886885":["Kırkpınar Mahallesi Camii","reg"],"w728024579":["Duruldu Mahallesi Camii","reg"],"w1046518721":["Kargın Mahallesi Camii","reg"],"w1082482651":["Kayganlı Mahallesi Camii","reg"],"w1216179527":["Başlamış Mahallesi Camii","reg"],"w1216179528":["Çanakçı Mahallesi Camii","reg"],"w1238303104":["Kulaksızlar Mahallesi Camii","reg"],"w1240084700":["Göcek Mahallesi Camii","reg"],"w1240084701":["Çoruk Mahallesi Camii","reg"],"w1240084706":["Topluca Mahallesi Camii","reg"],"w1240084709":["Kavakalan Mahallesi Camii","reg"],"w1240359893":["Taşçılar Mahallesi Camii","reg"],"w1240680015":["Karabörklü Mahallesi Camii","reg"],"w1240680019":["Musalar Mahallesi Camii","reg"],"w1240680020":["Kadıdağı Mahallesi Camii","reg"],"w130636343":["Sindelli Mahallesi Camii","reg"],"w472996460":["Pınarcık Mahallesi Camii","reg"],"w472996461":["Harmandalı Mahallesi Camii","reg"],"w554545153":["Kömürcü Mahallesi Camii","reg"],"w722855301":["Çobanhasan Mahallesi Camii","reg"],"w722855302":["Selvili Mahallesi Camii","reg"],"w785333674":["Eroğlu Mahallesi Camii","reg"],"w850613171":["Moralılar Mahallesi Camii","reg"],"w1237983730":["Selce Mahallesi Camii","reg"],"w1238771693":["Şahyar Mahallesi Camii","reg"],"w1240142699":["Badınca Mahallesi Camii","reg"],"w1240430593":["Karadağ Mahallesi Camii","reg"],"w1240683165":["Çarık Karalar Mahallesi Camii","reg"],"w391404215":["Yeniköy Mahallesi Camii","reg"],"w398339786":["Yuvacalı Mahallesi Camii","reg"],"w452384203":["Ilgın Mahallesi Camii","reg"],"w862461350":["Çağlayan Mahallesi Camii","reg"],"w1116332939":["İmrenler Mahallesi Camii","reg"],"w114234866":["Danişmentler Mahallesi Camii","reg"],"w114251620":["Teperik Mahallesi Camii","reg"],"w114251623":["Büyük Kıran Mahallesi Camii","reg"],"w114251637":["Küçük Kıran Mahallesi Camii","reg"],"w1241009938":["Gümele Mahallesi Camii","reg"],"w1241009939":["Hüdük Mahallesi Camii","reg"],"w1241013539":["Kargın Işıklar Mahallesi Camii","reg"],"w1241013541":["Yarbasan Mahallesi Camii","reg"],"w1241919780":["Talas Mahallesi Camii","reg"],"w1241920218":["Taşokçular Mahallesi Camii","reg"],"w1241920221":["Çardaklı Mahallesi Camii","reg"],"w1241920222":["Tekeler Mahallesi Camii","reg"],"w1242130000":["Ahmetler Mahallesi Camii","reg"],"w1242130001":["Durhasan Mahallesi Camii","reg"],"w1242130002":["Karaisalar Mahallesi Camii","reg"],"w1242130008":["Sağnıç Mahallesi Camii","reg"],"w1242131227":["Azizbey Mahallesi Camii","reg"],"w1242428486":["Yavaşlar Mahallesi Camii","reg"],"w1242428487":["Elek Mahallesi Camii","reg"],"w1242428488":["Esenyurt Mahallesi Camii","reg"],"w1242429576":["Hoşçalar Mahallesi Camii","reg"],"w1242431146":["Mahmutlar Mahallesi Camii","reg"],"w1242431148":["Çanakçı Mahallesi Camii","reg"],"w1242431149":["Rahmanlar Mahallesi Camii","reg"],"w150952514":["Kulalar Mahallesi Camii","reg"],"w824844152":["Bardakçı Mahallesi Camii","reg"],"w1238812031":["Taşkuyucak Mahallesi Camii","reg"],"w1239023636":["Yeniköy Mahallesi Camii","reg"],"w1239023637":["Ayanlar Mahallesi Camii","reg"],"w1375030169":["Kayaaltı Mahallesi Camii","reg"],"w560970395":["Beyler Mahallesi Camii","reg"],"w619099077":["Hacıbaştanlar Mahallesi Camii","reg"],"w848609023":["Değnekler Mahallesi Camii","reg"],"w1046431151":["Oğulduruk Mahallesi Camii","reg"],"w1046472536":["Bayat Mahallesi Camii","reg"],"w1046476858":["Çiğiller Mahallesi Camii","reg"],"w1046476859":["Korubaşı Mahallesi Camii","reg"],"w1115960565":["Dutluca Mahallesi Camii","reg"],"w1115999280":["Börez Mahallesi Camii","reg"],"w1173864746":["Malaz Mahallesi Camii","reg"],"w1240364400":["Kalemoğlu Mahallesi Camii","reg"],"w1240364401":["Beğel Mahallesi Camii","reg"],"w1240718740":["Kabakoz Mahallesi Camii","reg"],"w1240976782":["Sarıaliler Mahallesi Camii","reg"],"w1241920421":["Beğenler Mahallesi Camii","reg"],"w403436795":["Kızıldam Mahallesi Camii","reg"],"w403437975":["Çatalarmut Mahallesi Camii","reg"],"w558589500":["Balıklı Mahallesi Camii","reg"],"w633473514":["Yeniköy Mahallesi Camii","reg"],"w981979806":["Gülpınar Mahallesi Camii","reg"],"w1239039214":["Saraçlar Mahallesi Camii","reg"],"w1240447404":["Şeritli Mahallesi Camii","reg"],"w1116536398":["Kıdırcık Mahallesi Camii","reg"],"w1240675178":["Tokmaklı Mahallesi Camii","reg"],"w1240675296":["Yabacı Mahallesi Camii","reg"],"w1240675297":["Gökveliler Mahallesi Camii","reg"],"w1240675298":["Çayköy Mahallesi Camii","reg"],"w1241009943":["Armağan Mahallesi Camii","reg"],"w560176538":["Gündoğdu Mahallesi Camii","reg"],"w1114918727":["Kınık Mahallesi Camii","reg"],"w1240715158":["Alifakı Mahallesi Camii","reg"],"w1240990794":["Fırdanlar Mahallesi Camii","reg"],"w1240990796":["Sakarlı Mahallesi Camii","reg"],"w1240990797":["Kuyucak Mahallesi Camii","reg"],"w1240990799":["Bademli Mahallesi Camii","reg"],"w130658461":["Hamitli Mahallesi Camii","reg"],"w583572574":["Güvendik Mahallesi Camii","reg"],"w700264708":["Çobanlar Mahallesi Camii","reg"],"w785102027":["Gökçukur Mahallesi Camii","reg"],"w850774562":["Hamidiye Mahallesi Camii","reg"],"w1010190763":["Tekelioğlu Mahallesi Camii","reg"],"w1116536356":["Hacıhıdır Mahallesi Camii","reg"],"w1238772015":["Yeşilkavak Mahallesi Camii","reg"],"w1240679363":["İğdecik Mahallesi Camii","reg"],"w1240679364":["Delibaşlı Mahallesi Camii","reg"],"w137723299":["Kapancı Mahallesi Camii","reg"],"w155389137":["Yeniköy Mahallesi Camii","reg"],"w390771260":["Hasalan Mahallesi Camii","reg"],"w390952988":["Karapınar Mahallesi Camii","reg"],"w390955704":["Çamurhamamı Mahallesi Camii","reg"],"w390978921":["Yeşilova Mahallesi Camii","reg"],"w390978922":["Beylikli Mahallesi Camii","reg"],"w390978924":["Bağcılar Mahallesi Camii","reg"],"w391356771":["Karaoğlanlı Mahallesi Camii","reg"],"w391384640":["Mersindere Mahallesi Camii","reg"],"w394107352":["Karayahşi Mahallesi Camii","reg"],"w443582664":["Kordon Mahallesi Camii","reg"],"w483511146":["Kale Mahallesi Camii","reg"],"w554076188":["Yenipazar Mahallesi Camii","reg"],"w565059166":["Çayköy Mahallesi Camii","reg"],"w684153052":["Çökelek Mahallesi Camii","reg"],"w684153055":["Emirhacılı Mahallesi Camii","reg"],"w722743230":["Yağmurlar Mahallesi Camii","reg"],"w769554367":["Kurttutan Mahallesi Camii","reg"],"w996218120":["Mevlutlu Mahallesi Camii","reg"],"w1075845649":["Seyitoba Mahallesi Camii","reg"],"w1126691545":["Çaltepe Mahallesi Camii","reg"],"w1126691550":["Koyuncu Mahallesi Camii","reg"],"w1239883927":["Gözlet Mahallesi Camii","reg"],"w1239883928":["Taşdibi Mahallesi Camii","reg"],"w1239883929":["Pınarbaşı Mahallesi Camii","reg"],"w1239883930":["Çakmaklı Mahallesi Camii","reg"],"w515840299":["İshakçelebi Mahallesi Camii","reg"],"w780915141":["Sarıçam Mahallesi Camii","reg"],"w1237684025":["Alemşahlı Mahallesi Camii","reg"],"w1240683752":["Ahmetağa Mahallesi Camii","reg"],"w563709530":["Yeşiltepe Mahallesi Camii","reg"],"w1241872325":["Hacılar Mahallesi Camii","reg"],"w1242131223":["Yağcı Mahallesi Camii","reg"],"w245386211":["Kabaklar Mahallesi Camii","reg"],"w1238306295":["Beyce Mahallesi Camii","reg"],"w1238512538":["Dualar Mahallesi Camii","reg"],"w1240718140":["Naldöken Mahallesi Camii","reg"],"w1240718142":["Küçük Güney Mahallesi Camii","reg"],"w1240718144":["Evciler Mahallesi Camii","reg"],"w1240990804":["Çevircek Mahallesi Camii","reg"],"w1240990805":["Kayrakaltı Mahallesi Camii","reg"],"w303618343":["Sevişler Mahallesi Camii","reg"],"w555256135":["Tabanlar Mahallesi Camii","reg"],"w850994241":["Bozarmut Mahallesi Camii","reg"],"w1006106609":["Akçapınar Mahallesi Camii","reg"],"w1006106610":["Yeniköy Mahallesi Camii","reg"],"w1238814956":["Kuşlar Mahallesi Camii","reg"],"w1238814957":["Karaköy Mahallesi Camii","reg"],"w1594534045":["Çepni Bektaş Mahallesi Camii","reg"],"w554523192":["Kabaçınar Mahallesi Camii","reg"],"w771863310":["İzzettin Mahallesi Camii","reg"],"w1089696911":["Davutlar Mahallesi Camii","reg"],"w1089733501":["Ortaköy Mahallesi Camii","reg"],"w1089876910":["Karayağcı Hacılar Mahallesi Camii","reg"],"w1240113675":["Sümbültepe Mahallesi Camii","reg"],"w1240113676":["Kocakoru Mahallesi Camii","reg"],"w768570820":["Büyük Sümbüller Mahallesi Camii","reg"],"w769228139":["Şamar Mahallesi Camii","reg"],"w769267536":["Bağyolu Mahallesi Camii","reg"],"w1239883936":["Halitli Mahallesi Camii","reg"],"w1219524122":["Yakacık Mahallesi Camii","reg"],"w1221683702":["Çamoluk Mahallesi Camii","reg"],"w1223703655":["Çakmak Mahallesi Camii","reg"],"w1230082266":["Taşlı Mahallesi Camii","reg"],"w322426165":["Kozağaç Mahallesi Camii","reg"],"w1019311854":["Kayabükü Mahallesi Camii","reg"],"w1167356303":["Kandak Mahallesi Camii","reg"],"w1226405282":["Çınarlı Mahallesi Camii","reg"],"w138963163":["Konak Mahallesi Camii","reg"],"w1472347296":["Minare Mahallesi Camii","reg"],"w1000512437":["Yaylasöğüt Mahallesi Camii","reg"],"w1165009688":["Kavakçalı Mahallesi Camii","reg"],"w1223703654":["Turgut Mahallesi Camii","reg"],"w1050470139":["Söğütlü Köyü Camii","reg"],"w1050578738":["Bostancılar Köyü Camii","reg"],"w1162463447":["Köprüyolu Köyü Camii","reg"],"w1162775668":["Göztepe Köyü Camii","reg"],"w1162775669":["Çaygeldi Köyü Camii","reg"],"w1173658810":["Sultanlı Köyü Camii","reg"],"w1175020095":["Şatırlar Köyü Camii","reg"],"w1565185922":["Gölyanı Köyü Camii","reg"],"w1565382798":["Örenkent Köyü Camii","reg"],"w1565386589":["Gümüşpınar Köyü Camii","reg"],"w1097200297":["Güven Köyü Camii","reg"],"w1098283949":["Yürekli Köyü Camii","reg"],"w1098288663":["Oğulbalı Köyü Camii","reg"],"w1162775673":["Yaramış Köyü Camii","reg"],"w1162775674":["Sarıdavut Köyü Camii","reg"],"w1162775677":["Karahasan Köyü Camii","reg"],"w1162775681":["Kızılyusuf Köyü Camii","reg"],"w1173658809":["Mollabaki Köyü Camii","reg"],"w1173668123":["Dolabaş Köyü Camii","reg"],"w1173678786":["Tatlıca Köyü Camii","reg"],"w1175018971":["Aradere Köyü Camii","reg"],"w1175874875":["Nurettin Köyü Camii","reg"],"w1396829389":["Sırtdüzü Köyü Camii","reg"],"w1396838207":["Koçali Köyü Camii","reg"],"w1546491177":["Erence Köyü Camii","reg"],"w1175038677":["Alagün Köyü Camii","reg"],"w1411086328":["Özdilek Köyü Camii","reg"],"w319692229":["Yarpuzlu Köyü Camii","reg"],"w855299287":["Üçdere Köyü Camii","reg"],"w1047639605":["Ölçekli Köyü Camii","reg"],"w1162459928":["Taşdibek Köyü Camii","reg"],"w1162459929":["Yedikavak Köyü Camii","reg"],"w1162462944":["Esenler Köyü Camii","reg"],"w1163870199":["Kayalık Köyü Camii","reg"],"w1190964245":["Değerli Köyü Camii","reg"],"w1243986331":["Paşalı Köyü Camii","reg"],"w807799405":["Karacauşağı Köyü Camii","reg"],"w310490221":["Yeniyaylacık Köyü Camii","reg"],"w1243987778":["Büyük Burunağıl Köyü Camii","reg"],"w1243990343":["İmran Köyü Camii","reg"],"w1315066368":["Doyduk Köyü Camii","reg"],"w1315066369":["Aylı Köyü Camii","reg"],"w1315066370":["Küllüce Köyü Camii","reg"],"w168253503":["Yassıca Köyü Camii","reg"],"w168253504":["Gerce Köyü Camii","reg"],"w168253514":["Kapaklı Köyü Camii","reg"],"w357799003":["Dörtyol Köyü Camii","reg"],"w978179863":["Akçaören Köyü Camii","reg"],"w499087020":["Ağcaşar Köyü Camii","reg"],"w1577428239":["Yeniyıldız Kasabası Camii","reg"],"w1239028998":["Orhaniye Köyü Camii","reg"],"w1126417475":["Yıldızlı Mahallesi Camii","reg"],"w1390920662":["Yaraşlı Mahallesi Camii","reg"],"w734174687":["Erenli Mahallesi Camii","reg"],"w1130603914":["Düğünlük Mahallesi Camii","reg"],"w1133779975":["Bozdağı Mahallesi Camii","reg"],"w1451595001":["Başköy Mahallesi Camii","reg"],"w620127756":["Yusuflu Mahallesi Camii","reg"],"w691227280":["Buhari Mahallesi Camii","reg"],"w733492485":["Tepecik Mahallesi Camii","reg"],"w740174337":["Çömlekli Mahallesi Camii","reg"],"w740974038":["Kılıçlı Mahallesi Camii","reg"],"w1152907514":["Haruniye Mahallesi Camii","reg"],"w1118275442":["Işıktepe Mahallesi Merkez Camii","reg"],"w1133467324":["Gelinkaya Mahallesi Camii","reg"],"w1133679831":["Özlükent Mahallesi Merkez Camii","reg"],"w740909856":["Soğukpınar Mahallesi Merkez Camii","reg"],"w744321841":["Gökçeli Mahallesi Camii","reg"],"w1074176585":["Sarıca Mahallesi Camii","reg"],"w1124070181":["Çerçi Mahallesi Camii","reg"],"w1131466892":["Aşağı Gökçe Mahallesi Camii","reg"],"w1131474921":["Kavaklıdere Mahallesi Camii","reg"],"w1133427233":["Karabayır Mahallesi Camii","reg"],"w1134454578":["Göçbeyi Mahallesi Camii","reg"],"w1134455608":["Konacık Mahallesi Camii","reg"],"w401205641":["Arıcılar Mahallesi Camii","reg"],"w483043791":["Musalı Mahallesi Camii","reg"],"w502357239":["Sarıyayla Mahallesi Camii","reg"],"w718311075":["Aşıklı Mahallesi Camii","reg"],"w741609164":["Esatlı Mahallesi Camii","reg"],"w178879331":["Kurtuluş Mahallesi Camii","reg"],"w178879338":["İstanbulboğazı Mahallesi Camii","reg"],"w517236058":["Yumrutaş Mahallesi Camii","reg"],"w620860783":["Bekirli Mahallesi Camii","reg"],"w620860787":["Güzelyurt Mahallesi Camii","reg"],"w1015831102":["Yolbaşı Mahallesi Camii","reg"],"w1131525172":["Kirazlık Mahallesi Camii","reg"],"w1134470601":["Oyumgürgen Mahallesi Camii","reg"],"w189140818":["Güvenköy Mahallesi Camii","reg"],"w620837676":["Cevizlik Mahallesi Camii","reg"],"w620837683":["Kumrulu Mahallesi Camii","reg"],"w972827403":["Aydınlar Mahallesi Camii","reg"],"w134382474":["Akbaba Mahallesi Merkez Camii","reg"],"w1146998518":["Düzsaylan Mahallesi Merkez Camii","reg"],"w1148406268":["Yeni Kızılcakese Mahallesi Merkez Camii","reg"],"w551926868":["Yeşilada Mahallesi Merkez Camii","reg"],"w628208934":["Taşça Mahallesi Merkez Camii","reg"],"w1127666951":["Anberinarkı Köyü Camii","reg"],"w1119539436":["Serindere Köyü Camii","reg"],"w1183360848":["Güney Köyü Camii","reg"],"w1183370740":["Manganez Köyü Camii","reg"],"w1184216737":["Şehitlik Köyü Camii","reg"],"w1002939632":["Yanıktaş Köyü Camii","reg"],"w1157388543":["Bahattinpaşa Köyü Camii","reg"],"w313226410":["Maltepe Köyü Camii","reg"],"w1138273645":["Seyrantepe Köyü Camii","reg"],"w1180144042":["Esendere Köyü Camii","reg"],"w401804375":["Yumurtatepe Köyü Camii","reg"],"w1184450286":["Abdullahhoca Köyü Camii","reg"],"w1179908966":["Rüzgarlı Köyü Camii","reg"],"w1115225154":["Turnadere Mahallesi Camii","reg"],"w395718214":["Kömürlük Mahallesi Camii","reg"],"w518298675":["Hacılar Mahallesi Camii","reg"],"w901644507":["Demirbey Mahallesi Camii","reg"],"w561426841":["Madenler Mahallesi Camii","reg"],"w858528578":["Gebeş Mahallesi Camii","reg"],"w1472671362":["Sarıahmetler Mahallesi Camii","reg"],"w356243263":["Seyifler Mahallesi Camii","reg"],"w357200274":["Ağacık Mahallesi Camii","reg"],"w546763694":["Tokat Mahallesi Camii","reg"],"w125011076":["Doğantepe Mahallesi Camii","reg"],"w125320974":["Akdoğan Mahallesi Camii","reg"],"w1254879796":["Bozören Mahallesi Camii","reg"],"w1254879800":["Çengel Mahallesi Camii","reg"],"w1461990340":["İlimbey Mahallesi Camii","reg"],"w1536487376":["Sarıgazi Mahallesi Camii","reg"],"w760607122":["Ceceler Mahallesi Camii","reg"],"w766071078":["Halidiye Mahallesi Camii","reg"],"w963856993":["Demirler Mahallesi Camii","reg"],"w985815600":["Dereköy Mahallesi Camii","reg"],"w1115206557":["Bıçkıatik Mahallesi Camii","reg"],"w886459834":["Türbe Mahallesi Camii","reg"],"w886459839":["Bakacak Mahallesi Camii","reg"],"w997722143":["Balıklı İhsaniye Mahallesi Camii","reg"],"w1253208312":["Gölköprü Mahallesi Camii","reg"],"w1253208319":["Paralı Mahallesi Camii","reg"],"w1472887278":["Yassıgeçit Mahallesi Camii","reg"],"w743254855":["Üçoluk Mahallesi Camii","reg"],"w998124764":["Camitepe Mahallesi Camii","reg"],"w1258481024":["Yeniçam Mahallesi Camii","reg"],"w1472633152":["Okçular Mahallesi Camii","reg"],"w317525060":["İşaret Mahallesi Camii","reg"],"w546763706":["Cebek Mahallesi Camii","reg"],"w546763707":["Uzunalan Mahallesi Camii","reg"],"w546763709":["İmamlar Mahallesi Camii","reg"],"w693395476":["Akbaşlı Mahallesi Camii","reg"],"w997653550":["Küçük Kaynarca Mahallesi Camii","reg"],"w997653554":["Uzakkışla Mahallesi Camii","reg"],"w1207753233":["Bezirgan Mahallesi Camii","reg"],"w1253209413":["Açmabaşı Mahallesi Camii","reg"],"w1262154899":["Karapelit Mahallesi Camii","reg"],"w301661429":["Gümüşoluk Mahallesi Camii","reg"],"w1154219857":["Karapınar Mahallesi Camii","reg"],"w125299325":["Çardak Mahallesi Camii","reg"],"w1253565702":["Eskiyayla Mahallesi Camii","reg"],"w309028769":["Fevziye Mahallesi Camii","reg"],"w782632639":["Eğriçay Mahallesi Camii","reg"],"w782676368":["Hayrettin Mahallesi Camii","reg"],"w1441888182":["Dağyoncalı Mahallesi Camii","reg"],"w1253560838":["Mağara Mahallesi Camii","reg"],"w518282144":["Beşdeğirmen Mahallesi Camii","reg"],"w1253609516":["Yeniköy Mahallesi Camii","reg"],"w1254880434":["Akçapınar Mahallesi Camii","reg"],"w1256494768":["Avdan Mahallesi Camii","reg"],"w1256494769":["Mahdumlar Mahallesi Camii","reg"],"w1429165968":["İçdedeler Mahallesi Camii","reg"],"w1046246236":["Aşağı Isırganlı Mahallesi Camii","reg"],"w1308417569":["Örencik Mahallesi Merkez Camii","reg"],"w745286633":["Yeniköy Mahallesi Camii","reg"],"w1153433598":["Yörgüç Mahallesi Camii","reg"],"w1296049920":["Eldavut Mahallesi Camii","reg"],"w1297652573":["Yenialan Mahallesi Camii","reg"],"w1303239714":["Burunca Mahallesi Camii","reg"],"w400495484":["Çatak Mahallesi Camii","reg"],"w481567814":["Ozan Mahallesi Camii","reg"],"w692855094":["Karakütük Mahallesi Camii","reg"],"w818390535":["Karaburç Mahallesi Camii","reg"],"w973016039":["Kapıkaya Mahallesi Camii","reg"],"w1297645651":["Mısmılağaç Mahallesi Camii","reg"],"w1041719967":["Seyitali Mahallesi Camii","reg"],"w415506325":["Dereköy Mahallesi Camii","reg"],"w415506336":["Küçük Çukur Mahallesi Camii","reg"],"w415692467":["İdrisli Mahallesi Camii","reg"],"w415692468":["Muhsinli Mahallesi Camii","reg"],"w487335379":["Kurşunlu Mahallesi Camii","reg"],"w500992358":["Mert Mahallesi Camii","reg"],"w863741360":["Susuz Mahallesi Camii","reg"],"w412024806":["Küpecik Mahallesi Camii","reg"],"w412621482":["Salur Mahallesi Camii","reg"],"w1343669160":["Meşeyazı Mahallesi Camii","reg"],"w1005164936":["Köprübaşı Mahallesi Camii","reg"],"w1013635120":["Yukarı Narlı Mahallesi Camii","reg"],"w127171451":["Karaköy Mahallesi Camii","reg"],"w1297651494":["Karacaören Mahallesi Camii","reg"],"w1343707166":["Tekkekıran Mahallesi Camii","reg"],"w489549950":["Adatepe Mahallesi Camii","reg"],"w630958787":["Yeniçelik Mahallesi Camii","reg"],"w654308150":["Karanar Mahallesi Camii","reg"],"w357415841":["Uzunlu Mahallesi Camii","reg"],"w360489720":["Paşayazı Mahallesi Camii","reg"],"w745269962":["Kemer Mahallesi Camii","reg"],"w755116513":["Güldere Mahallesi Camii","reg"],"w1308757880":["Çandır Mahallesi Camii","reg"],"w551655607":["Akgöl Mahallesi Camii","reg"],"w1194707505":["Demirışık Köyü Camii","reg"],"w1431175034":["Çaykaya Köyü Camii","reg"],"w1446451934":["Ulaştı Köyü Camii","reg"],"w905030411":["Kasımlı Köyü Camii","reg"],"w905317441":["Yarımca Köyü Camii","reg"],"w999028601":["Ormanpınar Köyü Camii","reg"],"w1356632520":["Dikboğaz Köyü Camii","reg"],"w1425575807":["Dalkorur Köyü Camii","reg"],"w1466989489":["Bayramlı Köyü Camii","reg"],"w1028849853":["Ağaçlıpınar Köyü Camii","reg"],"w1377752552":["Karabağ Köyü Camii","reg"],"w722178778":["Bozhüyük Köyü Camii","reg"],"w840259577":["Konakpınar Köyü Camii","reg"],"w871095951":["Beykent Köyü Camii","reg"],"w519748601":["Taşdibek Köyü Camii","reg"],"w1159628159":["Ekmekçiler Köyü Camii","reg"],"w359275655":["Akdoğmuş Köyü Camii","reg"],"w1377987382":["Özpınar Köyü Camii","reg"],"w905022260":["Dişlinar Köyü Camii","reg"],"w1288334358":["Bayamca Köyü Camii","reg"],"w1295693652":["Tekke Köyü Camii","reg"],"w1295693653":["Osmanköy Köyü Camii","reg"],"w1295714208":["Okçumehmetli Köyü Camii","reg"],"w1295714553":["Kadınlı Köyü Camii","reg"],"w1295993761":["Benişli Köyü Camii","reg"],"w1297631095":["Bengübelen Köyü Camii","reg"],"w745706198":["Ömerköy Köyü Camii","reg"],"w745706217":["Eğlence Köyü Camii","reg"],"w886719902":["Maruf Köyü Camii","reg"],"w1288038934":["Yumaklı Köyü Camii","reg"],"w1288038935":["Çevikli Köyü Camii","reg"],"w100131224":["Hacıoğlan Köyü Camii","reg"],"w1295992815":["Asarcık Camili Köyü Camii","reg"],"w1159663537":["Yapraklı Köyü Camii","reg"],"w1188860755":["Kılıç Köyü Camii","reg"],"w1339172781":["Elibüyük Köyü Camii","reg"],"w1446449488":["Kale Mahallesi Camii","reg"],"w1180374293":["Kozağaç Köyü Camii","reg"],"w1180374294":["Darıkol Köyü Camii","reg"],"w1101498691":["Örenyurt Köyü Camii","reg"],"w1205199527":["Dendil Köyü Camii","reg"],"w1313468782":["Bulhasan Köyü Camii","reg"],"w1190542251":["Günalan Köyü Camii","reg"],"w1190542252":["Karayakup Köyü Camii","reg"],"w1190751015":["Aydoğdu Köyü Camii","reg"],"w674046174":["Boğazköy Köyü Camii","reg"],"w900736906":["Çataklı Köyü Camii","reg"],"w901163470":["Subaşı Köyü Camii","reg"],"w901163471":["Gözüküçük Köyü Camii","reg"],"w1162042564":["Gökçeyazı Köyü Camii","reg"],"w1173613591":["Koyunlu Köyü Camii","reg"],"w1173614401":["Dürmepınar Köyü Camii","reg"],"w1173614403":["Kılıçdoğan Köyü Camii","reg"],"w1193289896":["Dayakpınar Köyü Camii","reg"],"w1210749448":["Değirmenseki Köyü Camii","reg"],"w1210750084":["Mansurlu Köyü Camii","reg"],"w401817057":["Yarhisar Köyü Camii","reg"],"w779051810":["Dışkapı Köyü Camii","reg"],"w985450176":["Pusat Köyü Camii","reg"],"w1162058301":["Örencik Köyü Camii","reg"],"w1173884855":["Deligazili Köyü Camii","reg"],"w1173889340":["Tilkihüyük Köyü Camii","reg"],"w1174949151":["Kalkım Köyü Camii","reg"],"w1303276004":["Bozarmut Köyü Camii","reg"],"w1388251676":["Çamurlu Köyü Camii","reg"],"w1180156354":["Karaçam Köyü Camii","reg"],"w1180666177":["Küplüce Köyü Camii","reg"],"w945125944":["Kavacık Köyü Camii","reg"],"w100875772":["İnceyol Köyü Camii","reg"],"w1015201672":["Güllük Köyü Camii","reg"],"w1015201675":["Acıpınar Köyü Camii","reg"],"w1173890426":["Kızkapan Köyü Camii","reg"],"w1173952728":["Olukman Köyü Camii","reg"],"w1191364876":["Tatlıcak Köyü Camii","reg"],"w1191364877":["Herekli Köyü Camii","reg"],"w1191366260":["Yeni Kızılcakışla Köyü Camii","reg"],"w1191366261":["Kızılova Köyü Camii","reg"],"w1192044129":["Çaypınar Köyü Camii","reg"],"w1201310522":["Ağılkaya Köyü Camii","reg"],"w1210738628":["İlkindi Köyü Camii","reg"],"w1213283906":["Hasbey Köyü Camii","reg"],"w1243154219":["Karagömlek Köyü Camii","reg"],"w1243163911":["Hıdırnalı Köyü Camii","reg"],"w1243167232":["Gümüşdere Köyü Camii","reg"],"w1244347682":["Himmetfakı Köyü Camii","reg"],"w1313464105":["Kızılöz Köyü Camii","reg"],"w1313464108":["Damılı Köyü Camii","reg"],"w1362558592":["Yakupoğlan Köyü Camii","reg"],"w364913183":["Çaygören Köyü Camii","reg"],"w468365595":["Başsöğüt Köyü Camii","reg"],"w475124510":["Ozmuş Köyü Camii","reg"],"w560450871":["Koyuncu Köyü Camii","reg"],"w561597047":["Kavlak Köyü Camii","reg"],"w987389424":["Kulyusuf Köyü Camii","reg"],"w987389428":["Armutlu Köyü Camii","reg"],"w987389430":["Tepeönü Köyü Camii","reg"],"w1173613219":["Yürekli Köyü Camii","reg"],"w1189632843":["Güneyli Köyü Camii","reg"],"w1190523120":["Bostancık Köyü Camii","reg"],"w305693284":["Eskimeşe Köyü Camii","reg"],"w691363309":["Yaygınsöğüt Köyü Camii","reg"],"w1183586315":["Kazanpınar Köyü Camii","reg"],"w1173952431":["Hamzaşeyh Köyü Camii","reg"],"w1313453062":["Selamet Mahallesi Camii","reg"],"w1313467733":["Nevruz Köyü Camii","reg"],"w1313666298":["Kayalıpınar Köyü Camii","reg"],"w1313666300":["Çubuk Köyü Camii","reg"],"w1313669030":["Demircilik Köyü Camii","reg"],"w1316863108":["Karalar Köyü Camii","reg"],"w1417485894":["Emirler Köyü Camii","reg"],"w940391247":["Killik Köyü Camii","reg"],"w986932284":["Çağlayan Köyü Camii","reg"],"w1204635458":["Döllük Köyü Camii","reg"],"w1243958782":["Samankaya Köyü Camii","reg"],"w1236591050":["Umurbey Mahallesi Camii","reg"],"w1236591051":["Soylu Mahallesi Camii","reg"],"w1237193644":["İsmailli Mahallesi Camii","reg"],"w1315494951":["Karakavak Mahallesi Camii","reg"],"w315280277":["Şalgamlı Mahallesi Camii","reg"],"w514353081":["Aydınlar Mahallesi Camii","reg"],"w514353085":["Tatarlı Mahallesi Camii","reg"],"w518380344":["Karabürçek Mahallesi Camii","reg"],"w1050741506":["Çimendere Mahallesi Camii","reg"],"w1219740110":["Deliller Mahallesi Camii","reg"],"w1237213100":["Dolu Mahallesi Camii","reg"],"w444204766":["Aksakal Mahallesi Camii","reg"],"w518470184":["Emirali Mahallesi Camii","reg"],"w992400024":["Davuteli Mahallesi Camii","reg"],"w317622084":["Edirköy Mahallesi Camii","reg"],"w1219682136":["Akçahalil Mahallesi Camii","reg"],"w1219687475":["Ahmetçe Mahallesi Camii","reg"],"w1219687476":["Semetli Mahallesi Camii","reg"],"w1236591052":["Generli Mahallesi Camii","reg"],"w1236591053":["Dedecik Mahallesi Camii","reg"],"w1237193641":["Kazandere Mahallesi Camii","reg"],"w307718591":["Kayı Mahallesi Camii","reg"],"w307731618":["Otmanlı Mahallesi Camii","reg"],"w444204764":["Karansıllı Mahallesi Camii","reg"],"w496394582":["Aşağı Kılıçlı Mahallesi Camii","reg"],"w1190817668":["Gümeleönü Köyü Camii","reg"],"w1210749449":["Kolköy Köyü Camii","reg"],"w1210751372":["Bağtaşı Kasabası Camii","reg"],"w524714576":["Gebeli Köyü Camii","reg"],"w1316379053":["Ağmusa Köyü Camii","reg"],"w1316662863":["Gürardıç Köyü Camii","reg"],"w1316662864":["Sağlıca Köyü Camii","reg"],"w1316666353":["Salur Köyü Camii","reg"],"w1316666354":["Kunduzağılı Köyü Camii","reg"],"w1030610528":["Çamdibi Köyü Camii","reg"],"w514691718":["Aydınsofu Köyü Camii","reg"],"w1136376192":["Kiracı Köyü Camii","reg"],"w1191227738":["Örenler Köyü Camii","reg"],"w1191232588":["Yeşilhisar Köyü Camii","reg"],"w1191234838":["Güdüklü Köyü Camii","reg"],"w1265100006":["Tepeyatak Köyü Camii","reg"],"w1265100011":["Kümbetli Köyü Camii","reg"],"w1282826540":["Şahinli Köyü Camii","reg"],"w1282826541":["Mahmudiye Köyü Camii","reg"],"w1282828094":["Beyçayırı Köyü Camii","reg"],"w1282828095":["Budaklı Köyü Camii","reg"],"w1282845678":["Çalca Köyü Camii","reg"],"w1283544816":["Karakaş Köyü Camii","reg"],"w1554742309":["Mercimekdüzü Köyü Camii","reg"],"w498568945":["Günlüce Köyü Camii","reg"],"w583412771":["Sulugöl Köyü Camii","reg"],"w627970824":["Ustahasan Köyü Camii","reg"],"w862697801":["Çimenözü Köyü Camii","reg"],"w399186219":["Ballıca Köyü Camii","reg"],"w1079685228":["Doğantepe Köyü Camii","reg"],"w1079685235":["Kapaklı Köyü Camii","reg"],"w1133427235":["Yağsiyan Köyü Camii","reg"],"w1190770865":["Karataş Köyü Camii","reg"],"w676135480":["Güzeldere Köyü Camii","reg"],"w1079447162":["Binecek Köyü Camii","reg"],"w1210758643":["Kervansaray Köyü Camii","reg"],"w1210758644":["Yatmış Köyü Camii","reg"],"w1265058313":["Derekışla Köyü Camii","reg"],"w1265164766":["Güzeldere Köyü Camii","reg"],"w1313694684":["Ortaören Köyü Camii","reg"],"w401909136":["Dedeli Köyü Camii","reg"],"w1267315480":["Sarıkaya Köyü Camii","reg"],"w1316608389":["Yeniköy Köyü Camii","reg"],"w1316676468":["Damlalı Köyü Camii","reg"],"w1316676469":["Karacaören Köyü Camii","reg"],"w1316857780":["Büğet Köyü Camii","reg"],"w1267316477":["Özyurt Köyü Camii","reg"],"w1267316479":["Korucuk Köyü Camii","reg"],"w1267316480":["Kırlar Köyü Camii","reg"],"w1283603258":["Büyük Kozluca Köyü Camii","reg"],"w1316327024":["Ayvalı Köyü Camii","reg"],"w1316327025":["Uzunöz Köyü Camii","reg"],"w1316327026":["Eski Derbent Köyü Camii","reg"],"w1316891819":["Belkaya Köyü Camii","reg"],"w1316891820":["Osmanpınarı Köyü Camii","reg"],"w1316894511":["Hacılar Köyü Camii","reg"],"w1317366839":["Süleymaniye Köyü Camii","reg"],"w1317366840":["Yeşilce Köyü Camii","reg"],"w1396505452":["Kepez Köyü Camii","reg"],"w1396505453":["Akdoğan Köyü Camii","reg"],"w169425139":["Karakuzu Köyü Camii","reg"],"w169447700":["Çeltek Köyü Camii","reg"],"w312764536":["Kireçli Köyü Camii","reg"],"w782211169":["Karaşeyh Köyü Camii","reg"],"w985066766":["Şeyhnusrettin Köyü Camii","reg"],"w985066767":["Hasanağa Köyü Camii","reg"],"w985066771":["Hatippınarı Köyü Camii","reg"],"w339537928":["Çukurca Mahallesi Camii","reg"],"w339537984":["Karpınar Mahallesi Camii","reg"],"w339537986":["Eskiköy Mahallesi Camii","reg"],"w485153613":["Meydankaya Mahallesi Camii","reg"],"w327659788":["Yassıkaya Mahallesi Camii","reg"],"w1188576556":["Korkuthan Mahallesi Camii","reg"],"w1396638675":["Kılavuz Mahallesi Camii","reg"],"w483872702":["Çeşmeler Mahallesi Camii","reg"],"w483970993":["Hızarlı Mahallesi Camii","reg"],"w485475635":["Alataş Mahallesi Camii","reg"],"w458558085":["Düzyurt Mahallesi Camii","reg"],"w354866300":["Çamlıyurt Mahallesi Camii","reg"],"w313217072":["Yaylaönü Mahallesi Camii","reg"],"w755436120":["Tepeağzı Mahallesi Camii","reg"],"w1241003708":["Akkeçili Köyü Camii","reg"],"w1242499940":["Büyük Kayalı Köyü Camii","reg"],"w1171224148":["Sağıroğlu Köyü Camii","reg"],"w128995406":["Arslanlı Köyü Camii","reg"],"w1314305229":["Gümüşdibek Köyü Camii","reg"],"w1314325943":["Davulbaz Köyü Camii","reg"],"w1314325945":["Akbaş Köyü Camii","reg"],"w1314353017":["Kartal Köyü Camii","reg"],"w1314609788":["Eynelli Köyü Camii","reg"],"w1314775032":["Akçakışla Köyü Camii","reg"],"w1316367762":["Gündüzler Köyü Camii","reg"],"w1316863111":["Üçkaraağaç Köyü Camii","reg"],"w1316863113":["İbrahimağaçiftliği Köyü Camii","reg"],"w1316863116":["Kayakışla Köyü Camii","reg"],"w1316873515":["Yünalanı Köyü Camii","reg"],"w1316873516":["Akçakoyunlu Köyü Camii","reg"],"w1316873517":["Çaypınar Köyü Camii","reg"],"w1316873518":["Karadikmen Köyü Camii","reg"],"w1316873519":["Kirsinkavağı Köyü Camii","reg"],"w1316873520":["Kuşlukaçağı Köyü Camii","reg"],"w1316873522":["Uzakçay Köyü Camii","reg"],"w1316875720":["Karacaören Köyü Camii","reg"],"w1316875721":["Yeniyapan Köyü Camii","reg"],"w1316889341":["Kayabaşı Köyü Camii","reg"],"w1316889342":["Sekikaşı Köyü Camii","reg"],"w1317366830":["Çardak Köyü Camii","reg"],"w987634722":["Özer Köyü Camii","reg"],"w1163929789":["Kocabekir Köyü Camii","reg"],"w753276693":["Yenice Mahallesi Camii","reg"],"w922741108":["Mercimekören Köyü Camii","reg"],"w1135612788":["Dereçepni Köyü Camii","reg"],"w1243984671":["Yeşilhisar Köyü Camii","reg"],"w1314793942":["Güveçli Köyü Camii","reg"],"w1314793946":["Karakuyu Köyü Camii","reg"],"w560912109":["Abdilli Köyü Camii","reg"],"w560912110":["Yapalak Köyü Camii","reg"],"w560915465":["Yenikışla Köyü Camii","reg"],"w560933972":["Yoğunhisar Köyü Camii","reg"],"w1242745496":["Seyhan Köyü Camii","reg"],"w1242745499":["Yelten Köyü Camii","reg"],"w1316360774":["Kıyılı Köyü Camii","reg"],"w1316367758":["Kemalli Köyü Camii","reg"],"w1316367760":["Yanık Köyü Camii","reg"],"w1316367761":["Derbent Köyü Camii","reg"],"w1316889339":["Yakacık Mahallesi Camii","reg"],"w1317366835":["Ovacık Köyü Camii","reg"],"w1191199199":["İzibüyük Köyü Camii","reg"],"w1191199200":["Kesikköprü Köyü Camii","reg"],"w1191212026":["Güldibi Köyü Camii","reg"],"w1313745908":["Başpınar Köyü Camii","reg"],"w1314353020":["Sarayözü Köyü Camii","reg"],"w1316873514":["Söğütlü Köyü Camii","reg"],"w1163302985":["Kerpiççik Köyü Camii","reg"],"w1314319294":["Konurlu Köyü Camii","reg"],"w1314319295":["Köprücek Mahallesi Camii","reg"],"w1314321414":["Ürkütlü Köyü Camii","reg"],"w1314321416":["Koçak Köyü Camii","reg"],"w1314793947":["Çatak Köyü Camii","reg"],"w1314793948":["Yahyalı Köyü Camii","reg"],"w171668734":["Yazıkaplancı Köyü Camii","reg"],"w357675876":["Karacalar Köyü Camii","reg"],"w357675877":["Söylemez Köyü Camii","reg"],"w1148142704":["Tuzlacık Köyü Camii","reg"],"w1148143536":["İkikara Köyü Camii","reg"],"w1191199198":["Güngören Köyü Camii","reg"],"w1314572017":["Kapaklı Köyü Camii","reg"],"w1314606982":["Küçük Eynelli Köyü Camii","reg"],"w1314607482":["Boğaz Cumafakılı Köyü Camii","reg"],"w1314607485":["Gevrek Köyü Camii","reg"],"w1314608887":["Halilfakılı Köyü Camii","reg"],"w1314608890":["Ocaklı Köyü Camii","reg"],"w1314783349":["Büyük Ören Köyü Camii","reg"],"w1314797772":["Osmaniye Köyü Camii","reg"],"w1314797773":["Caferli Köyü Camii","reg"],"w1314797776":["Mehmetbeyli Köyü Camii","reg"],"w1314797777":["Küçükköhne Köyü Camii","reg"],"w1314799918":["Taşpınar Köyü Camii","reg"],"w1314841319":["Sarıhacılı Köyü Camii","reg"],"w1314841320":["Emirhan Köyü Camii","reg"],"w1314841997":["Alişar Köyü Camii","reg"],"w1315019052":["Akoluk Köyü Camii","reg"],"w1315019054":["Peyniryemez Köyü Camii","reg"],"w1315019058":["Kodallı Köyü Camii","reg"],"w171647783":["Cihanşarlı Köyü Camii","reg"],"w317792813":["Dişli Köyü Camii","reg"],"w357664413":["İncesu Köyü Camii","reg"],"w361411909":["Büyüktaşlık Köyü Camii","reg"],"w560912009":["Kepirce Köyü Camii","reg"],"w1207073657":["Eskiören Köyü Camii","reg"],"w1313744760":["Çöplüçiftliği Köyü Camii","reg"],"w1315496634":["Başpınar Köyü Camii","reg"],"w1285153934":["Karlı Köyü Camii","reg"],"w1285157498":["Göçerli Köyü Camii","reg"],"w1285841355":["Çayköy Köyü Camii","reg"],"w1285844746":["Derecik Köyü Camii","reg"],"w1285844747":["Gündoğdu Köyü Camii","reg"],"w1285844750":["Hatip Köyü Camii","reg"],"w1315053774":["Belkavak Köyü Camii","reg"],"w1315053775":["Hacıçeşmesi Köyü Camii","reg"],"w1315053776":["Çakırlar Köyü Camii","reg"],"w1315053777":["Hacıuşağı Köyü Camii","reg"],"w1315053778":["Bicikler Köyü Camii","reg"],"w1316105288":["Cakcak Köyü Camii","reg"],"w1316109501":["Köycü Köyü Camii","reg"],"w737812425":["İğdecik Köyü Camii","reg"],"w1205687814":["Bayatören Köyü Camii","reg"],"w1285844748":["Bahçecik Köyü Camii","reg"],"w1285893566":["Dambasan Köyü Camii","reg"],"w1285893570":["Alemdar Köyü Camii","reg"],"w1285893571":["Evci Köyü Camii","reg"],"w1314621674":["Yassıhüyük Köyü Camii","reg"],"w1314623848":["Kuyumcu Köyü Camii","reg"],"w1314631182":["Yeşilova Köyü Camii","reg"],"w1314783352":["Özlüce Köyü Camii","reg"],"w1314802095":["Kavurgalı Köyü Camii","reg"],"w1314841304":["Büyük İncirli Köyü Camii","reg"],"w1314841305":["Çalılı Köyü Camii","reg"],"w1314841318":["Koyunculu Köyü Camii","reg"],"w1315001509":["Battal Köyü Camii","reg"],"w1315037934":["Kızıltepe Köyü Camii","reg"],"w1315037937":["Türkmen Sarılar Köyü Camii","reg"],"w1315041160":["Sağlık Köyü Camii","reg"],"w1315254540":["Çağlayan Köyü Camii","reg"],"w1315269042":["Salmanfakılı Köyü Camii","reg"],"w1315893445":["Erkekli Köyü Camii","reg"],"w1316312441":["Başıbüyüklü Köyü Camii","reg"],"w1339809339":["Bozlar Köyü Camii","reg"],"w755296934":["Recepli Köyü Camii","reg"],"w944950288":["Akyamaç Köyü Camii","reg"],"w983878980":["Musabeyliboğazı Köyü Camii","reg"],"w1314358714":["Çayırözü Köyü Camii","reg"],"w1316357134":["Tipideresi Köyü Camii","reg"],"w1316357137":["Gökdere Köyü Camii","reg"],"w1316357138":["Körpınar Köyü Camii","reg"],"w1316357141":["Hamzalı Köyü Camii","reg"],"w1316357142":["Arpaç Köyü Camii","reg"],"w1316872325":["Kuruçay Köyü Camii","reg"],"w1316872326":["Kurtağılı Köyü Camii","reg"],"w1316872329":["Fakıdağı Köyü Camii","reg"],"w1313744757":["İbrahimhacılı Köyü Camii","reg"],"w1313744758":["Kumkuyu Köyü Camii","reg"],"w1314783356":["Kızılyar Köyü Camii","reg"],"w1315496639":["Başköy Köyü Camii","reg"],"w1315496640":["Kabakini Köyü Camii","reg"],"w1315855618":["Gülistan Köyü Camii","reg"],"w1315855620":["Kazlıuşağı Köyü Camii","reg"],"w1315856310":["Tahiroğlu Köyü Camii","reg"],"w1315856313":["Karalar Köyü Camii","reg"],"w1315867772":["Ekinciuşağı Köyü Camii","reg"],"w1315892782":["Türüdüler Köyü Camii","reg"],"w1315892784":["Küçük İncirli Köyü Camii","reg"],"w1316091270":["Çaydoğan Köyü Camii","reg"],"w1316109502":["Cıcıklar Köyü Camii","reg"],"w1316109509":["Alifakılı Köyü Camii","reg"],"w1316109510":["Dedeli Köyü Camii","reg"],"w1316312435":["Hamzalı Köyü Camii","reg"],"w1316312437":["Hüyükkışla Köyü Camii","reg"],"w1316312438":["Şerefoğlu Köyü Camii","reg"],"w1262440508":["Gökhasan Köyü Camii","reg"],"w1262796360":["Küçük Kaymaz Köyü Camii","reg"],"w1262933931":["Hatipler Köyü Camii","reg"],"w1262191112":["Rüşanlar Köyü Camii","reg"],"w1311178716":["İskenderli Köyü Camii","reg"],"w735066482":["Saraçlar Köyü Camii","reg"],"w1263639191":["Aşağı Çayır Köyü Camii","reg"],"w1310834476":["Olukyanı Köyü Camii","reg"],"w1309701480":["Yeniköy Köyü Camii","reg"],"w1310840302":["Esentepe Köyü Camii","reg"],"w1311221090":["Çorak Köyü Camii","reg"],"w375350775":["Gökçeler Köyü Camii","reg"],"w1104132241":["Çaltı Köyü Camii","reg"],"w1232955535":["Korubaşı Köyü Camii","reg"],"w1236563449":["Çakmaklar Köyü Camii","reg"],"w1426573033":["Sapanca Köyü Camii","reg"],"w302389311":["Bilaller Köyü Camii","reg"],"w570158040":["Kısacık Köyü Camii","reg"],"w657883712":["Küçük Husun Köyü Camii","reg"],"w942141422":["Hüseyinfakı Köyü Camii","reg"],"w1102608152":["Külcüler Köyü Camii","reg"],"w1102608155":["Köseler Köyü Camii","reg"],"w1236541022":["Gökçeiçi Köyü Camii","reg"],"w1236559707":["Zerdalilik Köyü Camii","reg"],"w1236559709":["Çatalçam Köyü Camii","reg"],"w1237263672":["Gedik Köyü Camii","reg"],"w1237720880":["Saçaklı Köyü Camii","reg"],"w1237721207":["Çavuşlu Köyü Camii","reg"],"w1237721210":["Köylü Köyü Camii","reg"],"w1426399693":["Yanıklar Köyü Camii","reg"],"w1426399694":["Bezirganlar Köyü Camii","reg"],"w711594238":["Ahmetçeli Köyü Camii","reg"],"w750088283":["Kutluoba Köyü Camii","reg"],"w114125765":["Abdiağa Köyü Camii","reg"],"w1213686839":["Kanibey Köyü Camii","reg"],"w1232944234":["Hacıpehlivan Köyü Camii","reg"],"w1232944239":["Sazoba Köyü Camii","reg"],"w1232949985":["Ramazanlar Köyü Camii","reg"],"w1233284000":["Karapürçek Köyü Camii","reg"],"w1233284557":["Karacaali Köyü Camii","reg"],"w1233284561":["Kaldırımbaşı Köyü Camii","reg"],"w1233289171":["Ovacık Köyü Camii","reg"],"w1233289173":["Sarısıvat Köyü Camii","reg"],"w1233289174":["Dikmen Köyü Camii","reg"],"w1234012105":["Camialan Köyü Camii","reg"],"w1236573477":["Kahvetepe Köyü Camii","reg"],"w1236573480":["Akyaprak Köyü Camii","reg"],"w1237236412":["Sarıca Köyü Camii","reg"],"w320682766":["Sığırcık Köyü Camii","reg"],"w1236561245":["Balıklı Köyü Camii","reg"],"w1236561246":["Kızılköy Köyü Camii","reg"],"w1236561248":["Yenioba Köyü Camii","reg"],"w1236561249":["Bahçeli Köyü Camii","reg"],"w1236561250":["Kayacık Köyü Camii","reg"],"w1236561252":["Akçakeçili Köyü Camii","reg"],"w1236563450":["Yaylacık Köyü Camii","reg"],"w1237260236":["Kızıltepe Köyü Camii","reg"],"w1237720694":["Hisaralan Köyü Camii","reg"],"w1346047807":["Üsküfçü Köyü Camii","reg"],"w711598088":["Çamköy Köyü Camii","reg"],"w1232949983":["Dumanlı Köyü Camii","reg"],"w1232949984":["Karamusalar Köyü Camii","reg"],"w1232949986":["Ecialan Köyü Camii","reg"],"w1232949987":["Balcılar Köyü Camii","reg"],"w1232951263":["Dereköy Köyü Camii","reg"],"w1232951264":["Alpagut Köyü Camii","reg"],"w309197737":["Adatepe Köyü Camii","reg"],"w404865963":["Beybaş Köyü Camii","reg"],"w582597675":["Şevketiye Köyü Camii","reg"],"w624179706":["Kırcalar Köyü Camii","reg"],"w974949315":["Suluca Köyü Camii","reg"],"w996210235":["Kemiklialan Köyü Camii","reg"],"w1233288536":["Soğucak Köyü Camii","reg"],"w1238254710":["Kırıklar Köyü Camii","reg"],"w1238254711":["Çukuroba Köyü Camii","reg"],"w1191780508":["Mallı Köyü Camii","reg"],"w1233289175":["Okçular Köyü Camii","reg"],"w1233289176":["Altıkulaç Köyü Camii","reg"],"w1236569713":["Durali Köyü Camii","reg"],"w1237238809":["Bostandere Köyü Camii","reg"],"w1237238811":["Yuvalar Köyü Camii","reg"],"w1237242348":["Karlı Köyü Camii","reg"],"w1237242349":["Karadağ Köyü Camii","reg"],"w1237242352":["Doğaca Köyü Camii","reg"],"w370688508":["Bahadırlı Köyü Camii","reg"],"w370688509":["Bozguç Köyü Camii","reg"],"w625812953":["Danapınar Köyü Camii","reg"],"w750023566":["Kalburcu Köyü Camii","reg"],"w750037557":["Yaykın Köyü Camii","reg"],"w750037609":["Çekiçler Köyü Camii","reg"],"w750052463":["Küçüklü Köyü Camii","reg"],"w750052505":["Keçiağılı Köyü Camii","reg"],"w750370884":["Kadılar Köyü Camii","reg"],"w949828497":["Ozancık Köyü Camii","reg"],"w992392247":["Yaya Köyü Camii","reg"],"w992392248":["Yeniçeri Köyü Camii","reg"],"w992392250":["Hacılar Köyü Camii","reg"],"w992392251":["Maltepe Köyü Camii","reg"],"w1232955659":["Kalafat Köyü Camii","reg"],"w380801737":["Saraycık Köyü Camii","reg"],"w712119325":["Karacalar Köyü Camii","reg"],"w750095566":["Terziler Köyü Camii","reg"],"w935444714":["Yapıldak Köyü Camii","reg"],"w1283611189":["Demirli Köyü Camii","reg"],"w1285089689":["Koçlu Köyü Camii","reg"],"w1313159646":["Hisarcık Köyü Camii","reg"],"w1313159653":["Gölezkayı Köyü Camii","reg"],"w1265053380":["Sarmaşık Köyü Camii","reg"],"w1283612431":["Ericek Köyü Camii","reg"],"w1283612432":["Kıyısın Köyü Camii","reg"],"w1284815651":["Çaltıpınar Köyü Camii","reg"],"w1284815657":["Yeşil Dumlupınar Köyü Camii","reg"],"w1284816481":["Akçaören Köyü Camii","reg"],"w1311771624":["Mesutören Köyü Camii","reg"],"w533107355":["Seki Köyü Camii","reg"],"w1312791055":["Karatekin Köyü Camii","reg"],"w1313450501":["Ildızım Köyü Camii","reg"],"w1313450502":["Buğay Köyü Camii","reg"],"w1283610436":["Madenli Köyü Camii","reg"],"w1308438136":["Bayanpınar Köyü Camii","reg"],"w1308438137":["Boyacıoğlu Köyü Camii","reg"],"w1308438139":["Karadibek Köyü Camii","reg"],"w1308438142":["Karaömer Köyü Camii","reg"],"w1311435106":["Saraycık Köyü Camii","reg"],"w1313241496":["Güneykışla Köyü Camii","reg"],"w1313413180":["Kemallı Köyü Camii","reg"],"w1313413185":["Cacıklar Köyü Camii","reg"],"w1313481432":["Yenice Köyü Camii","reg"],"w1283869498":["Topuzsaray Köyü Camii","reg"],"w1283869499":["Büyük Akseki Köyü Camii","reg"],"w1285072936":["Aşağıöz Köyü Camii","reg"],"w1313022574":["İkizören Köyü Camii","reg"],"w1313022577":["Çevrecik Köyü Camii","reg"],"w1313223256":["Yamaçbaşı Köyü Camii","reg"],"w1308436513":["Satıyüzü Köyü Camii","reg"],"w1312984533":["İçyenice Köyü Camii","reg"],"w170004642":["Çatalelma Köyü Camii","reg"],"w546810059":["Tuzlu Köyü Camii","reg"],"w1282418180":["Karga Köyü Camii","reg"],"w1282418184":["Akhasan Köyü Camii","reg"],"w1311769922":["Yoncalı Köyü Camii","reg"],"w1422982495":["Karamustafa Köyü Camii","reg"],"w1482772537":["Bedil Köyü Camii","reg"],"w1311931714":["Büyük Yakalı Köyü Camii","reg"],"w1164072269":["Sancı Köyü Camii","reg"],"w1285846222":["Küçük Hırka Köyü Camii","reg"],"w1285859570":["Örükaya Köyü Camii","reg"],"w1285859573":["Fakılar Köyü Camii","reg"],"w1285859576":["Çatak Köyü Camii","reg"],"w1285859583":["Küçük Dona Köyü Camii","reg"],"w1291758780":["Mahmudiye Köyü Camii","reg"],"w1314606244":["Bolatçık Köyü Camii","reg"],"w1314606983":["Belpınar Köyü Camii","reg"],"w1315031228":["Çatalkaya Köyü Camii","reg"],"w132813746":["Suludere Köyü Camii","reg"],"w737865204":["Killik Köyü Camii","reg"],"w737865233":["Gazipaşa Köyü Camii","reg"],"w930235689":["Çöplü Köyü Camii","reg"],"w930269237":["Çopraşık Köyü Camii","reg"],"w98208066":["Tutaş Köyü Camii","reg"],"w1013435544":["Aşağı Emirhalil Köyü Camii","reg"],"w120559314":["Hacıbayram Köyü Camii","reg"],"w1308436517":["Çamlıgüney Köyü Camii","reg"],"w1308436518":["Kuruçay Köyü Camii","reg"],"w1308436519":["İshaklı Köyü Camii","reg"],"w1308436522":["Derekutuğun Köyü Camii","reg"],"w1308436523":["Tepekutuğun Köyü Camii","reg"],"w1313026187":["Emirşah Köyü Camii","reg"],"w1313413187":["Sağpazar Köyü Camii","reg"],"w1313413188":["Emirhalil Köyü Camii","reg"],"w1285897380":["Çarşıcuma Köyü Camii","reg"],"w1253194380":["Akkaya Köyü Camii","reg"],"w1286219824":["Akkaya Köyü Camii","reg"],"w229067138":["Avşar Köyü Camii","reg"],"w1202717668":["Söğütyolu Köyü Camii","reg"],"w1266448201":["Pınarbaşı Köyü Camii","reg"],"w1266448202":["Gökçebel Köyü Camii","reg"],"w1266448203":["Tanrıvermiş Köyü Camii","reg"],"w1267074394":["Kuyucak Köyü Camii","reg"],"w1267074396":["Beyözü Köyü Camii","reg"],"w1267074397":["Sarıhasan Köyü Camii","reg"],"w1267076196":["Vakıflar Köyü Camii","reg"],"w1013549323":["İncesu Köyü Camii","reg"],"w1297655237":["Kargı Köyü Camii","reg"],"w397461963":["Kumbaba Köyü Camii","reg"],"w1251547800":["Gülderesi Köyü Camii","reg"],"w1285894333":["Yarımsöğüt Köyü Camii","reg"],"w1286195345":["Tatlı Köyü Camii","reg"],"w1286195346":["Kemalli Köyü Camii","reg"],"w1311714551":["Kuzucak Köyü Camii","reg"],"w1311722928":["Bahşılı Köyü Camii","reg"],"w1311722929":["Güvendik Köyü Camii","reg"],"w1313028619":["Çavuşçu Köyü Camii","reg"],"w1313028620":["Hacıosman Köyü Camii","reg"],"w1313028622":["Çayan Köyü Camii","reg"],"w1313028623":["Yirce Köyü Camii","reg"],"w1313236428":["Çulhalı Köyü Camii","reg"],"w1313413177":["Bozyayla Köyü Camii","reg"],"w1313413179":["Çayyaka Köyü Camii","reg"],"w1313413186":["Kula Köyü Camii","reg"],"w385162980":["Boztepe Köyü Camii","reg"],"w930224037":["Kertme Köyü Camii","reg"],"w1013323962":["Belkavak Köyü Camii","reg"],"w1268306311":["Eskiçeltek Köyü Camii","reg"],"w1268306312":["Kırköy Köyü Camii","reg"],"w1268306320":["Üçdam Köyü Camii","reg"],"w1268306321":["Yarımca Köyü Camii","reg"],"w1313234729":["Karakısık Köyü Camii","reg"],"w1313420883":["Aşılıarmut Köyü Camii","reg"],"w630128288":["Sazköy Köyü Camii","reg"],"w100521777":["Akçakaya Köyü Camii","reg"],"w100604172":["Pembecik Köyü Camii","reg"],"w100604485":["Sarışeyh Köyü Camii","reg"],"w1202717671":["Hacımusa Köyü Camii","reg"],"w1267074402":["Boğacık Köyü Camii","reg"],"w1267110891":["Akyazı Köyü Camii","reg"],"w1267110903":["Beydili Köyü Camii","reg"],"w1267110905":["Ayaz Köyü Camii","reg"],"w1267110906":["Soğuksu Köyü Camii","reg"],"w1267110907":["Çatak Köyü Camii","reg"],"w1267115882":["Feruz Köyü Camii","reg"],"w1282390530":["Örencik Köyü Camii","reg"],"w1285183611":["Yeşilyayla Köyü Camii","reg"],"w1285195208":["Dağkarapınar Köyü Camii","reg"],"w1285195211":["Büğdüz Köyü Camii","reg"],"w1285195217":["Babaoğlu Köyü Camii","reg"],"w1285922335":["Çalıca Köyü Camii","reg"],"w1285923446":["Çeşmeören Köyü Camii","reg"],"w1285923449":["Üyük Köyü Camii","reg"],"w1286193989":["Türkayşe Köyü Camii","reg"],"w1291758782":["Küçük Gülücek Köyü Camii","reg"],"w1291760334":["Kireçocağı Köyü Camii","reg"],"w1308434847":["Sapa Köyü Camii","reg"],"w1308434848":["Gökdere Köyü Camii","reg"],"w1308434849":["Kiranlık Köyü Camii","reg"],"w1311224156":["Mislerovacığı Köyü Camii","reg"],"w1424099350":["Taşpınar Köyü Camii","reg"],"w1424099351":["Şeyhhamza Köyü Camii","reg"],"w352564083":["Elicek Köyü Camii","reg"],"w620265697":["Yaydiğin Köyü Camii","reg"],"w731595339":["Kuşsaray Köyü Camii","reg"],"w1191365370":["Sarıyurt Mahallesi Camii","reg"],"w1238814954":["Kızılkeçili Mahallesi Camii","reg"],"w1240137075":["Alanköy Mahallesi Camii","reg"],"w1240137077":["Hisarlık Mahallesi Camii","reg"],"w1085395976":["Ayvatlar Mahallesi Camii","reg"],"w1085398979":["Okçular Mahallesi Camii","reg"],"w1092409130":["Yortanlı Mahallesi Camii","reg"],"w1238290862":["Karaveliler Mahallesi Camii","reg"],"w1238509806":["Ferizler Mahallesi Camii","reg"],"w1238509807":["Doğancı Mahallesi Camii","reg"],"w1238793053":["Topallar Mahallesi Camii","reg"],"w1238793054":["Kırcalar Mahallesi Camii","reg"],"w1238793055":["Karalar Mahallesi Camii","reg"],"w1238851340":["Yukarı Kırıklar Mahallesi Camii","reg"],"w1239025807":["Aşağıcuma Mahallesi Camii","reg"],"w1240717134":["Sarıcalar Mahallesi Camii","reg"],"w1427254782":["Yeniler Mahallesi Camii","reg"],"w374457638":["Tırmanlar Mahallesi Camii","reg"],"w764129989":["Eğrigöl Mahallesi Camii","reg"],"w765389162":["Aşağıkırıklar Mahallesi Camii","reg"],"w1240380153":["Sarıkaya Mahallesi Camii","reg"],"w1240423085":["Yukarı Tosunlar Mahallesi Camii","reg"],"w1192913516":["Kamberler Mahallesi Camii","reg"],"w1594534040":["Halilbeyli Mahallesi Camii","reg"],"w1051857324":["Sarısu Mahallesi Camii","reg"],"w1194731423":["Yeşildere Mahallesi Camii","reg"],"w1239821385":["Avunduruk Mahallesi Camii","reg"],"w1239821387":["Umurcalı Mahallesi Camii","reg"],"w1240373445":["Gedik Mahallesi Camii","reg"],"w1240382988":["Yağlar Mahallesi Camii","reg"],"w1240382989":["Karaman Mahallesi Camii","reg"],"w1240382990":["Yenişehir Mahallesi Camii","reg"],"w1240382993":["Sırımlı Mahallesi Camii","reg"],"w1240416762":["Cevizli Mahallesi Camii","reg"],"w1240430591":["Pınarbaşı Mahallesi Camii","reg"],"w1240430592":["Ovacık Mahallesi Camii","reg"],"w1240438667":["Altınoluk Mahallesi Camii","reg"],"w1086983960":["Dündarlı Mahallesi Camii","reg"],"w1427043767":["Cumalı Mahallesi Camii","reg"],"w785336290":["Köseler Mahallesi Camii","reg"],"w1240119684":["Şaşal Mahallesi Camii","reg"],"w1126662586":["Hasanlar Mahallesi Camii","reg"],"w768137148":["Hatundere Mahallesi Camii","reg"],"w769206796":["Bozalan Mahallesi Camii","reg"],"w1230565224":["Barutçu Mahallesi Camii","reg"],"w1007626640":["Akkoyunlu Mahallesi Camii","reg"],"w1238817589":["Dallık Mahallesi Camii","reg"],"w1238827017":["Yenişehir Mahallesi Camii","reg"],"w1238827018":["Osmancık Mahallesi Camii","reg"],"w554328856":["Eğridere Mahallesi Camii","reg"],"w824780463":["Kurşak Mahallesi Camii","reg"],"w852696992":["Sarılar Mahallesi Camii","reg"],"w942646900":["Mahmutlar Mahallesi Camii","reg"],"w942646901":["Turgutlu Mahallesi Camii","reg"],"w993385776":["Cambazlı Mahallesi Camii","reg"],"w1196298008":["Karakızlar Mahallesi Camii","reg"],"w1239852704":["Düverlik Mahallesi Camii","reg"],"w1239852705":["Helvacı Mahallesi Camii","reg"],"w1239878460":["Saipler Mahallesi Camii","reg"],"w1240141756":["Karaot Mahallesi Camii","reg"],"w1191365371":["Kızılca Mahallesi Camii","reg"],"w1191774535":["Ertuğrul Mahallesi Camii","reg"],"w1191774537":["Yolüstü Mahallesi Camii","reg"],"w1238814959":["Köseler Mahallesi Camii","reg"],"w1238827016":["Çamlıca Mahallesi Camii","reg"],"w1239030604":["Üzümlü Mahallesi Camii","reg"],"w1240078196":["Bülbüller Mahallesi Camii","reg"],"w1240382987":["Köfündere Mahallesi Camii","reg"],"w1240424647":["Bucak Mahallesi Camii","reg"],"w769217923":["Veliler Mahallesi Camii","reg"],"w1159624385":["Gölbaşı Mahallesi Camii","reg"],"w1098469152":["Uğurcuk Mahallesi Camii","reg"],"w1151211662":["Abdallı Mahallesi Camii","reg"],"w1161076476":["Damlıca Mahallesi Camii","reg"],"w1330604239":["Bentbahçesi Mahallesi Camii","reg"],"w347169403":["Surtepe Mahallesi Camii","reg"],"w782634819":["Keskince Mahallesi Camii","reg"],"w812766226":["Yaylacık Mahallesi Camii","reg"],"w845074864":["Sekili Mahallesi Camii","reg"],"w847977899":["Şekerköy Mahallesi Camii","reg"],"w847977903":["Kural Mahallesi Camii","reg"],"w1565775545":["Denizbacı Mahallesi Camii","reg"],"w847490048":["Bağlıca Mahallesi Camii","reg"],"w850512890":["Uzunburç Mahallesi Camii","reg"],"w856791117":["Gökören Mahallesi Camii","reg"],"w1298357726":["Tekinler Mahallesi Camii","reg"],"w1141062175":["Şahinler Mahallesi Camii","reg"],"w1465015537":["Kırkmağara Mahallesi Camii","reg"],"w323005687":["Başgöze Mahallesi Camii","reg"],"w551665181":["Umuroba Mahallesi Camii","reg"],"w945005119":["Bildim Mahallesi Camii","reg"],"w1175854170":["Durak Mahallesi Camii","reg"],"w520975234":["Argaç Mahallesi Camii","reg"],"w727412863":["Dutluca Mahallesi Camii","reg"],"w843428764":["Bozyazı Mahallesi Camii","reg"],"w1435385100":["Gümüştaş Mahallesi Camii","reg"],"w1463509303":["Parmakkapı Mahallesi Camii","reg"],"w1486249109":["Derman Mahallesi Camii","reg"],"w323005684":["Boydere Mahallesi Camii","reg"],"w862576448":["Yeroluk Mahallesi Camii","reg"],"w963124992":["Kanatlı Mahallesi Camii","reg"],"w1147089007":["Yolgider Mahallesi Camii","reg"],"w1395320793":["Tekneli Mahallesi Camii","reg"],"w364467109":["Binekli Mahallesi Camii","reg"],"w541289441":["Bozceylan Mahallesi Camii","reg"],"w1143726541":["Karapınar Mahallesi Camii","reg"],"w1144993603":["Aşağı Ekece Mahallesi Camii","reg"],"w1145850046":["Korgun Mahallesi Camii","reg"],"w307698511":["Kepirhisar Mahallesi Camii","reg"],"w758295488":["Saluca Mahallesi Camii","reg"],"w124331316":["Millisaray Mahallesi Camii","reg"],"w1386923391":["Köksüren Mahallesi Camii","reg"],"w1463639557":["Bölücek Mahallesi Camii","reg"],"w307862775":["Sakça Mahallesi Camii","reg"],"w563568521":["Bozköy Mahallesi Camii","reg"],"w563568532":["Ayanlar Mahallesi Camii","reg"],"w713887157":["Kızlar Mahallesi Camii","reg"],"w837540875":["Kırkpınar Mahallesi Camii","reg"],"w852609037":["Çiftekemer Mahallesi Camii","reg"],"w853225085":["Esemkulu Mahallesi Camii","reg"],"w1450015806":["Taşhan Mahallesi Camii","reg"],"w313790885":["Gülpınar Mahallesi Camii","reg"],"w313790895":["Ülkülü Mahallesi Camii","reg"],"w392562276":["Çaylarbaşı Mahallesi Camii","reg"],"w515290717":["Uzunpınar Mahallesi Camii","reg"],"w515290720":["Yoğunca Mahallesi Camii","reg"],"w717050799":["Altınahır Mahallesi Camii","reg"],"w773604711":["Küçükgöl Mahallesi Camii","reg"],"w1458244406":["Kesmecik Mahallesi Camii","reg"],"w1565164216":["Aybastı Mahallesi Camii","reg"],"w497378225":["Çengelli Mahallesi Camii","reg"],"w591752006":["Yağışlı Mahallesi Camii","reg"],"w725850292":["Taşlıkuyu Mahallesi Camii","reg"],"w1381932671":["Büyük Mutlu Mahallesi Camii","reg"],"w1384014314":["Yeşildurak Mahallesi Camii","reg"],"w1395472681":["Yıldız Mahallesi Camii","reg"],"w1433254053":["Güleryüz Mahallesi Camii","reg"],"w1445763136":["Toklu Mahallesi Camii","reg"],"w1472634989":["Beğrük Mahallesi Camii","reg"],"w312068442":["Övüncük Mahallesi Camii","reg"],"w514201551":["Kucak Mahallesi Camii","reg"],"w738134323":["Sayoba Mahallesi Camii","reg"],"w827325184":["Dikili Mahallesi Camii","reg"],"w1159667756":["Varlık Köyü Camii","reg"],"w793043516":["Tepeönü Köyü Camii","reg"],"w794890946":["Sulak Köyü Camii","reg"],"w756046500":["Yatağankaya Köyü Camii","reg"],"w829689904":["Damlabaşı Köyü Camii","reg"],"w837084424":["Ormaniçi Köyü Camii","reg"],"w827027116":["Buğdaylı Köyü Camii","reg"],"w836081440":["Özgen Köyü Camii","reg"],"w1051008929":["Gedik Köyü Camii","reg"],"w1051013660":["Kırca Köyü Camii","reg"],"w1329833871":["Varımlı Köyü Camii","reg"],"w1329848155":["Açma Köyü Camii","reg"],"w322455477":["Ortaköy Köyü Camii","reg"],"w376857689":["Uçarlı Köyü Camii","reg"],"w493626663":["Yarbaşı Köyü Camii","reg"],"w792692342":["Bereketli Köyü Camii","reg"],"w792692358":["Peçenek Köyü Camii","reg"],"w793161484":["Ulak Köyü Camii","reg"],"w1369158816":["Güneyce Köyü Camii","reg"],"n10629381476":["مسجد الشيخ القريشي مدني","tag","DZ",36.089117,5.489977],"n10713195627":["مسجد السيدة عائشة رضي الله عنها","tag","QA",24.995659,51.543318],"n10943269631":["সাদুয়া দামার হাট বাইতুন আমান জামে মসজিদ","tag","BD",25.605303,89.581973],"n10971359877":["مسجد الامام مالك بن انس","tag","DZ",36.075001,7.829019],"n10983715403":["مسجد الفرقان","tag","DZ",36.12021,7.880148],"n1179610962":["Мечеть им. Имама Гусейна","tag","GE",41.694889,44.157873],"n11968507369":["Мечеть Махтум баба","tag","KZ",44.456837,50.592302],"n11968509469":["Подземная мечеть Масат ата","tag","KZ",43.693389,52.882249],"n12187065853":["ஹஜ்ரத் எக்ரார்ஷா ஜூம்மா பள்ளிவாசல்","tag","IN",10.957685,79.36802],"n12880596237":["مسجد الكوثر","tag","EG",28.485121,34.495152],"n13190622517":["مسجد عصام الدين","tag","EG",29.972246,30.965904],"n13605491401":["مسجد قرية الخليفات","tag","DZ",36.05783,3.753922],"n13605500502":["مسجد خالد بن الوليد","tag","DZ",35.666956,3.889085],"n13605518701":["مسجد الهدى","tag","DZ",35.454642,4.144062],"n13783686305":["جامع الدريج الفوقاني","tag","SY",33.623089,36.258198],"n13890055670":["مسجد الهدى","tag","OM",22.869422,57.551247],"n14111865816":["مسجد الجهاد","tag","SA",26.397424,50.065911],"n14327644901":["East teachers mosque","wd","SA",25.36783,49.56779],"n14327644902":["مسجد الصيهد الشمالي","wd","SA",25.36642,49.56042],"n14327683601":["Almo'allemeen westren Mosque","wd","SA",25.36691,49.56282],"n14327761201":["Sheikh Jassim bin Jabr Al Thani Mosque","wd","SA",25.36395,49.55849],"n14328698301":["Abdullatif bin Mohammed Al-Abdullah Al-Melhem Mosque","wd","SA",25.3763,49.55779],"n14328988201":["مسجد العاض","wd","SA",17.0583,47.07622],"n14329154301":["مسجد المجمع السكني","wd","SA",17.10324,47.09239],"n14329211503":["مسجد الربيع بن زياد الحارثي","wd","SA",17.48114,47.0805],"n14334512801":["مسجد الإمامين العسكريين عليهما السلام","wd","SA",26.64219,49.94636],"n14334513201":["Imam Al Redha Mosque","wd","SA",26.64466,49.94641],"n14334520801":["Almustafa Mosque","wd","SA",26.64871,49.97809],"n14334727401":["Al-Tanaim Mosque","wd","SA",24.69871,46.83899],"n1445518336":["Мечеть Капланбек","tag","KZ",41.467968,69.212662],"n2460187529":["Mosquée Abou Bakr As-Siddiq","tag","DZ",36.715692,2.944383],"n2642614184":["Mosquée Saâd Ibn Mouâadh","tag","DZ",34.685347,3.272973],"n2677017343":["مسجد الاخلاص","tag","DZ",36.687935,3.073544],"n3213826274":["مسجد صلاح الدين الأيوبي","tag","DZ",34.855011,0.14966],"n3221627291":["مسجد عبد الله بن الزبير","tag","DZ",36.092163,5.486336],"n3364601085":["مسجد الاصلاح","tag","DZ",36.672789,3.141328],"n3999442351":["Mosquée Ahemmame","tag","DZ",36.628896,4.868805],"n4092196188":["مسجد التوبة","tag","DZ",36.712049,4.9944],"n4102552690":["مسجد السيدة خديجة (ع)","tag","BH",26.116218,50.492891],"n4185354909":["المسجد الجديد عزابة","tag","DZ",36.738129,7.106822],"n4211875402":["Mosquée El-Fath","tag","DZ",36.278828,2.725072],"n4226022712":["Masdjid Ighil Ouazzoug","tag","DZ",36.731735,5.051391],"n4283577391":["مسجد الامام سحنون","tag","DZ",36.259915,7.074398],"n4373377795":["مسجد الإيمان","tag","DZ",35.649865,-0.619726],"n4373611589":["Mosquée Abdelkader Mhadji","tag","DZ",35.63814,-0.624821],"n4375081993":["мечеть Эргашхожи","tag","KG",40.938809,73.007349],"n4483402491":["Mosquée Emir Abd Elkader","tag","DZ",33.693176,1.008029],"n4485260590":["Mosquėe el hoda","tag","DZ",35.954223,5.301952],"n4485918190":["مسجد العباس بن عبد المطلب","tag","DZ",36.062876,5.342296],"n4506685533":["مسجد عمر بن عبدالعزيز","tag","LY",32.764634,21.791817],"n4573831895":["مسجد خالد بن الوليد","tag","DZ",36.71942,3.133613],"n4599543292":["Mosquée Bachir el Ibrahimi","tag","DZ",35.597503,1.819196],"n4626522611":["Mosquée Lokmane","tag","DZ",36.341053,6.592908],"n4632524124":["مسجد العويد","tag","SA",26.592419,42.47233],"n4764681624":["Mosquée ouald hlal","tag","DZ",36.371772,4.738886],"n4774721386":["مسجد بلال بن رباح","tag","DZ",35.870577,2.761946],"n4809682754":["গইদারটেক কেন্দ্রীয় জামে মসজিদ","tag","BD",23.778588,90.346828],"n4840550621":["Mosquée Abu Bakr","tag","DZ",36.471224,4.865724],"n4849594521":["Mosquée Balouta","tag","DZ",36.721425,2.894412],"n4978247722":["المسجد القيوم","tag","DZ",36.859016,7.516549],"n4987716434":["مسجد حذيفة بن اليمان","tag","DZ",36.865977,7.515544],"n5025187324":["مسجد معاذ بن جبل","tag","DZ",36.46381,2.805582],"n5061865586":["Mosquée Mokhneche Med Salah","tag","DZ",35.79007,7.407229],"n5080881768":["мечеть Лауса","tag","UZ",43.138647,59.011251],"n5088207923":["مسجد الشيخ البشير الإبراهيمي","tag","DZ",35.871669,5.078745],"n5125987621":["Mosquée Aboubakr Essedik","tag","DZ",36.25072,1.951618],"n5137210922":["مسجد انس ابن مالك","tag","DZ",35.08752,3.036992],"n5213289021":["Mosquée Omar Ibn Al-Khatab-Guellal-","tag","DZ",36.045815,5.327753],"n5237548926":["Mosquée Aboubakr Seddik","tag","DZ",36.349153,6.298916],"n5534425765":["مسجد دره عربها","tag","AF",34.56814,68.911138],"n5590252624":["Mosquée nouasser","tag","DZ",36.24335,1.601822],"n559921997":["Zawiya El Hadji Malick Sy Mosque","wd","SN",14.668169,-17.437025],"n5644028493":["Mosquée Timelyiouine","tag","DZ",36.554488,4.541576],"n5760270627":["mosquée tiroual","tag","DZ",36.49803,4.21392],"n5875805487":["مسجد رَآه كربلاء","tag","IR",33.595404,46.389645],"n6261787633":["مسجد الشيخ مصباح الحويذق","tag","DZ",36.790031,3.235993],"n6394843287":["مسجد الصديقة الطاهرة","tag","IQ",30.541442,47.758792],"n6478659403":["مسجد حضرت ابوالفضل علیه السلام","tag","IR",26.96098,56.264861],"n6551014585":["مسجد أبو أمامة الباهلي","tag","DZ",35.956938,5.296645],"n6728785585":["مسجد التوبة","tag","DZ",37.001924,6.559776],"n7117615091":["جامع الحشية","tag","OM",23.327456,58.613588],"n8869260523":["Мечеть Шакен Ишана","tag","KZ",50.211666,56.459834],"n9529713026":["আটগাঁও মন্ডলপাড়া জামে মসজিদ","tag","BD",25.777066,88.491672],"n9529812893":["সৈয়দপুর পশ্চিমপাড়া জামে মসজিদ","tag","BD",25.577864,88.622805],"n9530872744":["তারাগোনা পূর্বপাড়া জামে মসজিদ","tag","BD",25.10012,89.45162],"n9530872745":["আমদির পাড়া কেন্দ্রীয় জামে মসজিদ","tag","BD",25.070506,89.557447],"n9530872746":["উত্তরপাড়া জামে মসজিদ","tag","BD",25.05169,89.510908],"n9530872747":["হিয়াতপুর দক্ষিণপাড়া পুরাতন বাইতুল জামে মসজিদ","tag","BD",25.052546,89.495637],"n9530872749":["দাউদপুর মধ্যপাড়া জামে মসজিদ","tag","BD",25.040452,89.455374],"n9530872750":["চরপাড়া মসজিদ","tag","BD",24.960546,89.525426],"n9530872751":["আটাপাড়া জামে মসজিদ","tag","BD",24.981907,89.490394],"n9530872752":["দঃ বয়ড়া জামে মসজিদ","tag","BD",24.954924,89.524856],"n9530872753":["বাইতুস্ সালাম জামে মস‌জিদ","tag","BD",24.947812,89.452517],"n9530872755":["গাঙ্গইল জামে মসজিদ","tag","BD",24.434119,89.062997],"n9530872756":["বাসুপাড়া, দক্ষিণ পাড়া, জামে মসজিদ","tag","BD",24.343928,89.007501],"n9530872757":["দেবিপুর নামোপাড়া মসজিদ","tag","BD",24.469879,88.774867],"n9530872759":["নন্দনপুর বাজার জামে মসজিদ","tag","BD",24.402234,88.792443],"n9530872762":["কুমিরা পন্ডিতপুকুর জামে মসজিদ","tag","BD",24.688283,89.182846],"n9530872763":["মঙ্গলবাড়ি বাজার কেন্দ্রীয় জামে মসজিদ","tag","BD",25.116948,88.938059],"n9530872764":["যদুবাটি জামে মসজিদ","tag","BD",25.10053,88.788305],"n9530872765":["কাজীপুর হাফিজিয়া কওমিয়া মাদ্রাসা মসজিদ","tag","BD",25.080389,88.819565],"n9530872766":["শাহাপুর জামে মসজিদ","tag","BD",25.090926,88.875846],"n9530872767":["কাষ্টডোব পূর্বপাড়া জামে মসজিদ","tag","BD",24.938804,88.927146],"n9530872768":["পার আধাইপুর জামে মসজিদ","tag","BD",24.977051,88.961152],"n9530872770":["কালনা মসজিদ","tag","BD",24.997745,88.859946],"n9530872772":["হরিপুর বাইতুন নূর জামে মসজিদ","tag","BD",25.070377,88.944539],"n9530872773":["ইসব পুর পশ্চিম পাড়া জামে মসজিদ","tag","BD",25.055051,88.915012],"n9530872774":["পঞ্চবর্গা জামে মসজিদ","tag","BD",25.069034,88.920762],"n9530872775":["ফরিদপুর জামে মসজিদ","tag","BD",25.059053,88.970224],"n9530872777":["আওয়াল গাড়ি জামে মসজিদ","tag","BD",24.990503,89.045184],"n9530872781":["বাইতুল আকসা জামে মসজিদ, প্যারাহাটি","tag","BD",24.944715,89.045876],"n9530872782":["মহিতুড় জামে মসজিদ","tag","BD",24.938209,89.054239],"n9530872783":["বেড়াগ্রাম বাজার জামে মসজিদ","tag","BD",24.921319,89.131578],"n9530872784":["ভাটাহার কেন্দ্রীয় জামে মসজিদ","tag","BD",24.873406,89.093309],"n9530872787":["মন্ডলপাড়া জামে মসজিদ","tag","BD",24.63113,88.932414],"n9530872788":["কচুয়া পশ্চিম পাড়া জামে মসজিদ","tag","BD",24.64353,89.035306],"n9530872798":["ধর্মপুর দক্ষিণপাড়া বাইতুন নূর জামে মসজিদ","tag","BD",24.935301,89.297362],"n9530872800":["বিহার উত্তর পাড়া জামে মসজিদ","tag","BD",24.971629,89.301079],"n9530872801":["মন্ডলপাড়া জামে মসজিদ","tag","BD",24.978061,89.349217],"n9530872803":["কুকরুল কেন্দ্রীয় জামে মসজিদ","tag","BD",24.909076,89.320148],"n9530872804":["দূর্গাপুর কচুয়া জামে মসজিদ","tag","BD",24.559271,89.317603],"n9530872805":["বোডের হাট, চাকাতলা জামে মসজিদ","tag","BD",24.674309,89.359805],"n9530872806":["শিংড়া পাড়া জামে মসজিদ","tag","BD",24.597236,89.34628],"n9530872809":["ছাতিয়ানী জামে মসজিদ","tag","BD",24.655184,89.448761],"n9530872810":["ঐতিহ্যবাহী খামারকান্দি ছায় আনা জামে মসজিদ","tag","BD",24.699178,89.437921],"n9530872811":["আগড়া মধ্য পাড়া জামে মসজিদ","tag","BD",24.725928,89.305816],"n9530872812":["বীরগ্রাম উত্তর পাড়া জামে মসজিদ","tag","BD",24.776893,89.347492],"n9530872813":["মন্ডল ধরন বায়তুল মামুর জামে মসজীদ","tag","BD",24.889062,89.411352],"n9530872816":["বাইতুল আকছা জামে মসজিদ","tag","BD",24.832562,89.366016],"n9530873217":["তায়িয়্যেবা জামে মসজিদ","tag","BD",24.837022,89.363799],"n9530873218":["বায়তুল আতিক জামে মসজিদ","tag","BD",24.837616,89.3611],"n9530873222":["সিংহডাঙ্গা ডাবরঘড়া জামে মসজিদ","tag","BD",24.850527,89.365359],"n9530873223":["বড়মহর মধ্যপাড়া জামে মসজিদ","tag","BD",24.851078,89.365919],"n9536057250":["مسجد پتلو والی","tag","IN",28.815996,79.0226],"n9688820968":["مسجد الفتح والنصر والتوفيق","tag","DZ",36.230404,2.322997],"r8161948":["Mosquée Sharabliyyin","tag","MA",34.064886,-4.977693],"w1047201947":["مسجد كدكول العتيق","tag","SD",18.372291,30.715052],"w1047603405":["Desovo Mosque","wd","MK",41.462789,21.490672],"w1054395721":["Hadži Jakup Mosque","wd","MK",41.398522,21.308187],"w1079729237":["Camili Köyü Camii","wd","TR",41.478956,41.898636],"w1092557834":["Мечеть Кара Кум ийшан","tag","UZ",43.422572,59.648994],"w1109763749":["Koca Ahmed Efendi Cami, Manastır","wd","MK",41.028934,21.330217],"w1116889522":["مسجد علي بن أبي طالب","tag","DZ",36.356947,6.295766],"w1132275188":["Budakovo Mosque","wd","MK",41.140084,21.474082],"w1184721019":["جامع مسجد پیماوتی پیٹھ","tag","IN",17.327294,78.418202],"w1186941527":["مسجد البشير الابراهيمي","tag","DZ",35.863546,4.404292],"w1214643413":["مسجد أبو ذر الغفاري","tag","PS",31.525925,34.465309],"w1239043288":["Carullah bin Süleyman Camii","wd","TR",38.623955,28.523741],"w1246283801":["جامع السجادة النبوية","tag","IQ",35.471258,44.402969],"w1286979685":["جامع مسجد فیضانِ غوثِ اعظم","tag","PK",24.880158,66.892962],"w1311871410":["Џамија (Баланци)","wd","MK",41.484042,20.552304],"w1312079041":["Џамија (Брештани)","wd","MK",41.456238,20.584708],"w1312079885":["Џамија (Голем Папрадник)","wd","MK",41.477072,20.5452],"w1312570031":["Џамија (Житинени)","wd","MK",41.470407,20.572792],"w1312580035":["Џамија (Праленик)","wd","MK",41.458771,20.547861],"w1312596346":["Џамија (Мал Папрадник)","wd","MK",41.472653,20.548798],"w1319183613":["Бајрам џамија (Бороец)","wd","MK",41.289776,20.597796],"w1322584437":["مسجد التقوى","tag","DZ",34.685888,4.093908],"w1337870053":["جامعہ مسجد ہاڑی گہل","tag","PK",33.943291,73.699409],"w1347780970":["جامع الامام مسلم","tag","IQ",35.403194,44.404223],"w1385752751":["مسجد الشيخ أحمد بوعروق","tag","DZ",34.879123,-1.240503],"w1390403804":["مسجد سعد بن أبي وقاص","tag","DZ",34.363631,2.700792],"w1390407681":["مسجد مسعودي عطية","tag","DZ",34.356596,2.901057],"w1391785922":["مسجد عائشة ام المؤمنين","tag","DZ",34.180794,3.501975],"w1391821133":["مسجد الامام ورش","tag","DZ",34.169557,3.496258],"w1393770937":["مسجد عبد الله بن عباس","tag","DZ",34.832147,4.167669],"w1409416697":["مسجد العتيق ببلدية مرسط","tag","DZ",35.668201,8.008124],"w1409416714":["مسجد الفرقان","tag","DZ",35.670433,8.009563],"w1409420420":["مسجد الزاوية","tag","DZ",35.672637,8.012918],"w1447355261":["مسجد علي بن أبي طالب","tag","DZ",36.43932,7.467037],"w1492231278":["مسجد فاطمة الزهراء عين الروينة","tag","DZ",34.237359,2.190159],"w1515262045":["مسجد فهد بن فالح ال قرين الشهواني","tag","QA",25.627354,51.09163],"w1555105184":["مسجد تالبيغة العتيق","tag","LY",32.876326,13.292292],"w1556449240":["مسجد عباد الرحمن","tag","EG",30.010187,31.42811],"w1592186111":["Doğtaş Camii","tag","TR",40.247147,27.285714],"w198102075":["مسجد الأنصار","tag","DZ",36.386958,6.640401],"w220994298":["Bijela džamija (Tuzla)","wd","BA",44.525737,18.722891],"w227323269":["مسجد الطيارية","tag","SA",24.015942,38.228348],"w256204369":["Jamaâ Malek Ben Anes","tag","DZ",35.448467,2.90637],"w268037953":["Mosquée El Rahman","tag","DZ",34.659229,3.269005],"w287789972":["مسجد بربورا","tag","DZ",32.831988,3.764788],"w292322335":["مسجد النور","tag","DZ",36.243291,1.924239],"w294008116":["مسجد عداسي الطيب","tag","DZ",36.334449,5.181015],"w303408575":["مسجد أبوبكر الصديق","tag","OM",22.375117,57.510871],"w303421976":["مسجد أنس بن مالك رضي الله عنه","tag","AE",25.511823,55.543853],"w317068061":["مسجد أبي ايوب الانصاري","tag","DZ",36.102539,5.333002],"w319018258":["مسجد أبي ذر الغفاري","tag","DZ",36.73541,3.238653],"w323845774":["مسجد الفرقان","tag","DZ",36.703736,6.860368],"w323846370":["Mosquée de Larbi Tbessi","tag","DZ",36.699883,6.857696],"w324113075":["مسجد الاحسان","tag","DZ",36.73118,6.864375],"w330276180":["مسجد الألباني","tag","DE",51.50206,6.761323],"w346327207":["Mosquée 1er novembre","tag","DZ",36.463315,2.501371],"w359841081":["Great Mosque of Ramla","wd","IL",31.925068,34.874975],"w365039722":["جامع شيخ چولى","tag","IQ",36.186598,44.00546],"w365072133":["Caferpaşa Camii","wd","TR",39.059308,38.475708],"w371241752":["مسجد حي 300 مسكن","tag","DZ",35.378945,5.384472],"w436733281":["مسجد دانشگاه","tag","IR",32.065711,48.841694],"w443172889":["Mssihiri wa Cheik Ahmed Mosque","wd","KM",-11.698993,43.254662],"w457994223":["Хазрат Шайх Мавлоно Шариф мечеть","tag","UZ",39.775613,64.418324],"w481286148":["Mosqué El Remila","tag","DZ",35.38298,2.4308],"w497520201":["Mosquée Aboubaker Essedik","tag","DZ",35.435248,2.512906],"w501377784":["Мечеть Аль Куддус","tag","KZ",49.534598,86.507641],"w50547272":["Brno Camii","wd","CZ",49.181946,16.59414],"w506432347":["Zuhuri Camii","wd","CY",34.911946,33.636018],"w509227397":["Mosquée Ben Badiss","tag","DZ",35.457903,2.896428],"w509232716":["مسجد النور","tag","DZ",35.452139,2.895427],"w531338634":["جامع مسجد مدنی اھل سنت و جماعت سنی بریلوی","tag","PK",30.040876,71.817144],"w567947415":["مسجد عليوي","tag","LY",32.702662,13.31687],"w574471404":["সাদুয়া দামার হাট নদীর পাড় জামে মসজিদ","tag","BD",25.608748,89.577047],"w584739849":["مسجد الإيمان","tag","DZ",36.454512,7.439554],"w600892815":["جامع الصحوة","tag","YE",15.372039,44.214156],"w627067447":["Мечеть Кози Калон","tag","UZ",39.777517,64.415441],"w628189309":["Соборная мечеть Тути Калон","tag","TJ",40.272653,69.632436],"w690991657":["আলহাজ্ব জমির খাঁ জামে মসজিদ","tag","BD",23.434072,91.035683],"w730202032":["Muharrem Paşa Camii","wd","GR",39.894122,22.18581],"w770983914":["Мечеть имени Халидибир аль-Ангиди","tag","RU",42.431674,46.193954],"w791558703":["Mosquée imam Malek in Bordj El Houasse","wd","DZ",24.878812,8.442862],"w793069030":["جامع التوحيد علقمه","tag","YE",13.111982,43.894559],"w863358257":["Mosquée sidi Ala","tag","MA",34.063137,-4.982053],"w875500179":["Terzi Mahallesi Camii","wd","XK",42.206163,20.73422],"w899606159":["مسجد خليل باشا","tag","LY",32.891633,13.190768],"w1573716195":["Hasan Hüseyin ve Kezziban Çamlıdere Cami","pair","TR",41.203597,28.734451],"w809323482":["Haraççı Karlıgöl Cami","pair","TR",41.187914,28.698652],"w769356296":["Şeker Camii","pair","TR",38.236136,27.992902]};

;
/* labels51.js */
const Labels51={"w1007202107":["Opanözü Köyü Camii","cross","TR",39.480129,29.355393],"w1179908963":["Yağcılar Köyü Camii","cross","TR",40.731674,40.596316],"w1238814960":["Karadoğan Camii","cross","TR",38.247801,27.910945],"w1250183738":["Osmanköy Eski Camii","cross","TR",40.069085,30.975595],"w1284851548":["Kabak Camii","cross","TR",40.91284,32.953632],"w286898445":["Kolam Ayer Mosque","cross","MY",1.468663,103.736337],"w485475636":["Oğulağaç Köyü Camii","cross","TR",40.827955,39.687901],"w589014074":["Çepni Camii","cross","TR",39.310337,36.049293],"w599218326":["Çomlu Mahallesi Camii","cross","TR",40.223869,28.096695],"w629540151":["İplik Pazarı Camii","cross","CY",35.177062,33.361897],"w646339429":["Bilal Saygılı Camii","cross","TR",38.460586,27.229765],"w700264710":["Gölcük Köyü Camii","cross","TR",39.314274,27.983332],"w787961997":["Demirkapı Köyü Camii (Torul)","cross","TR",40.591093,39.12764]};

;
/* labels52.js */
const Labels52={"w1264116451":["Kuyular Mahallesi Camii","local"],"w335013684":["Küçükboyalık Mahallesi Camii","local"],"w1264116449":["Küçükcamili Mahallesi Camii","local"],"w1249406000":["Saray Mahallesi Camii","local"],"w834095140":["Cebirli Mahallesi Camii","local"],"w1264740483":["Solakuşağı Mahallesi Camii","local"],"w590820105":["İnebeyli Mahallesi Camii","local"],"w1313421914":["Altıntaş Mahallesi Camii","local"],"w1311496501":["Bayır Mahallesi Camii","local"],"w1312742120":["Gökbel Mahallesi Camii","local"],"w312542584":["Semeler Mahallesi Camii","local"],"w1311496503":["Yıldırımhacılar Mahallesi Camii","local"],"w1312737817":["Bayındır Mahallesi Camii","local"],"w1312741716":["Elvanlar Mahallesi Camii","local"],"w1312737818":["Gümele Mahallesi Camii","local"],"w1265043508":["Hacıbektaşlı Mahallesi Camii","local"],"w297315679":["Sahil Yenice Mahallesi Camii","local"],"w1218067385":["Paşaçiftlik Mahallesi Camii","local"],"w741905968":["Şaroluk Mahallesi Camii","local"],"w1312788763":["Alva Köyü Camii","local"],"w1218276319":["Sarayakpınar Köyü Camii","local"],"w1361736557":["Alıçlı Mahallesi Camii","local"],"w123603779":["Avlamış Mahallesi Camii","local"],"w309027717":["Emirceoğlu Mahallesi Camii","local"],"w350107780":["Dağdancık Mahallesi Camii","local"],"w1143822406":["Erenbağ Mahallesi Camii","local"],"w1591856054":["Soylu Mahallesi Camii","local"],"w358351078":["Tosunlu Mahallesi Camii","local"],"w1138793028":["Torunlar Mahallesi Camii","local"],"w1139018804":["Koçcağız Mahallesi Camii","local"],"w1138742044":["Yeniköy Mahallesi Camii","local"],"w982086772":["Bekişli Mahallesi Camii","local"],"w1138647881":["Ortaklar Mahallesi Camii","local"],"w353169905":["Dımışkılı Mahallesi Camii","local"],"w756918414":["Adaköy Köyü Camii","local"],"w1240137074":["Gaziler Mahallesi Camii","local"],"w1427254780":["Gültepe Mahallesi Camii","local"],"w1238289090":["Güneşli Mahallesi Camii","local"],"w1238290861":["Yukarıcuma Mahallesi Camii","local"],"w1238793056":["Ürkütler Mahallesi Camii","local"],"w1240380152":["Menderes Mahallesi Camii","local"],"w1584879070":["Tabaklar Mahallesi Camii","local"],"w842660352":["Bayramlı Mahallesi Camii","local"],"w1594534046":["Sinancılar Mahallesi Camii","local"],"w1240435678":["Ören Mahallesi Camii","local"],"w1087873895":["Bademalan Mahallesi Camii","local"],"w1095411955":["Yaylaköy Mahallesi Camii","local"],"w753942844":["Yayla Mahallesi Camii","local"],"w465144066":["Kahrat Mahallesi Camii","local"],"w1239852706":["Ormanköy Mahallesi Camii","local"],"w1238772672":["Alaşarlı Mahallesi Camii","local"],"w1240373444":["Cevizalan Mahallesi Camii","local"],"w1240380155":["Kızılcaavlu Mahallesi Camii","local"],"w1240078198":["Şirinköy Mahallesi Camii","local"],"w638256148":["Mutlu Köyü Camii","local"],"w309193692":["Tepemanayır Mahallesi Camii","local"],"w507634572":["Pınarlı Mahallesi Camii","local"],"w993887195":["Pazarçayırı Mahallesi Camii","local"],"w1257787335":["Gülbahçe Kadriye Mahallesi Camii","local"],"w1184526737":["Kıran Köyü Camii","local"],"w244562324":["Yağmurlar Köyü Camii","local"],"w1211791175":["Kotangölü Camii","local"],"w301880054":["Yenice Mahallesi Camii","local"],"w1213238493":["Gaziköy Mahallesi Camii","local"],"w773057325":["Bağlıca Camii","local"],"w769742117":["Kumluyazı Mahallesi Camii","local"],"w1213220228":["Başmezra Mahallesi Camii","local"],"w1238814142":["Bahçecik Mahallesi Camii","local"],"w1046755415":["Seydiköy Mahallesi Camii","local"],"w1246295259":["Büyükayhan Köyü Camii","local"],"w310490226":["Avuç Köyü Camii","local"],"w1243990342":["Kuruağıl Köyü Camii","local"],"w1243990340":["Çağşak Köyü Camii","local"],"w1282849252":["Kemikgeriş Mahallesi Merkez Camii","local"],"w1451590755":["Ahmetler Mahallesi Camii","local"],"w745229387":["Hacıköy Mahallesi Camii","local"],"w1163385063":["Hıdırbeyli Mahallesi Camii","local"],"w1148146157":["Karataş Mahallesi Camii","local"],"w1133678158":["Konak Mahallesi Camii","local"],"w1138198561":["Muratçık Mahallesi Merkez Camii","local"],"w1118274578":["Çatalağaç Mahallesi Camii","local"],"w480978804":["Akpınar Mahallesi Camii","local"],"w858393612":["Gölbaşı Mahallesi Camii","local"],"w1131477904":["Kayadibi Mahallesi Camii","local"],"w1177810452":["Alınca Mahallesi Camii","local"],"w512899940":["Tepecik Mahallesi Camii","local"],"w301637108":["Yazlık Mahallesi Camii","local"],"w189140813":["Elmaçukur Mahallesi Camii","local"],"w189140815":["Kardeşler Mahallesi Camii","local"],"w1134767226":["Tepeli Mahallesi Camii","local"],"w1134740281":["Eğribel Mahallesi Camii","local"],"w1152829051":["Hacıali Mahallesi Camii","local"],"w1152853273":["Çağlayan Mahallesi Camii","local"],"w1130828920":["Nadırlı Mahallesi Merkez Camii","local"],"w1152892071":["Ağcaalan Mahallesi Camii","local"],"w1134741232":["Tombaşlı Mahallesi Camii","local"],"w486304976":["Duygulu Köyü Camii","local"],"w1184121855":["Şendere Köyü Camii","local"],"w1002939634":["Esentepe Köyü Camii","local"],"w1183346406":["Tepecik Köyü Camii","local"],"w1180150581":["Dağdibi Mahallesi Camii","local"],"w596311689":["Kuruköy Mahallesi Camii","local"],"w596311684":["Taşçılar Mahallesi Camii","local"],"w1184125384":["Gazi Mahallesi Camii","local"],"w510156097":["Düzgeçit Köyü Camii","local"],"w314422839":["Hassadıklar Mahallesi Camii","local"],"w693395470":["Salmanlı Mahallesi Camii","local"],"w1204358029":["Değirmencik Mahallesi Camii","local"],"w736414555":["Ardıçbeli Mahallesi Camii","local"],"w301650106":["Süngüt Mahallesi Camii","local"],"w1031067790":["Karşıyaka Mahallesi Camii","local"],"w1059397098":["Yenituraç Köyü Camii","local"],"w847954097":["Ürünlü Mahallesi Camii","local"],"w840507342":["Gözeli Mahallesi Camii","local"],"w521054706":["Kantarma Mahallesi Camii","local"],"w1456923411":["Tavşanören Mahallesi Camii","local"],"w1593995434":["Kara Mahallesi Camii","local"],"w1464576647":["Küçüksergen Mahallesi Camii","local"],"w878550444":["Saygın Mahallesi Camii","local"],"w1309314036":["Cumayanı Köyü Camii","local"],"w1269274895":["Kaşbaşı Köyü Camii","local"],"w1309327515":["Danişment Köyü Camii","local"],"w379707327":["Hacımehmet Köyü Camii","local"],"w339541472":["Kesim Köyü Camii","local"]};

;
/* names50.js */
// Display labels only. Keep identity, source tags, geometry and photo matches independent.
const Names50=(()=>{
 const kinds={n:'node',w:'way',r:'relation',e:'eren'};
 const key=p=>p?.type&&kinds[p.type[0]]===p.type?p.type[0]+p.id:'';
 const extra=typeof Labels51==='undefined'?{}:Labels51;
 const local=typeof Labels52==='undefined'?{}:Labels52;
 // Direct tags validated against the original way and its full geometry.
 const verified79=[['w1564754180','Molla Gürani Cami','tag','TR',41.027777,29.118307,[73872,'İstanbul','Ümraniye'],['OSM v3 · 2026-12-29',2.8],null]];
 const suggested80=[["r7399608","Florya Camii","directory","TR",40.970138,28.803171,[69883,"İstanbul","Bakırköy"],["e2154595","/istanbul/bakirkoy/florya-cami",8,8],null],["w315612673","Hazreti Halit Cami","directory","TR",40.997683,28.677168,[70521,"İstanbul","Beylikdüzü"],["e3004616","/istanbul/beylikduzu/hz-halit-cami",7,26],null],["w317476214","Karaağaç Mahallesi Camii","directory","TR",41.108219,28.590169,[70802,"İstanbul","Büyükçekmece"],["e1454127","/istanbul/buyukcekmece/karaagac-mahallesi-cami",16,16],null],["w561174208","Nuray Artam Camii","directory","TR",41.16826,28.989369,[73000,"İstanbul","Sarıyer"],["w1524030492","/istanbul/sariyer/bahcekoy-nuray-artam-cami",14,13],null],["w316801508","Bahşayiş Camii","directory","TR",41.111404,28.542335,[73688,"İstanbul","Çatalca"],["e2349644","/istanbul/catalca/bahsayis-cami",17,17],null],["w527756709","Kalfaköy Cami","directory","TR",41.288989,28.439593,[73691,"İstanbul","Çatalca"],["e4027303","/istanbul/catalca/kalfakoy-mahallesi-cami",18,18],null]];
 const suggested82=[["w697661084","Hacı Salih Sultan Cami","directory","TR",41.224577,28.682035,[69466,"İstanbul","Arnavutköy"],["e2041455","/istanbul/arnavutkoy/haci-salih-sultan-cami",16,16],null],["e1992047","Ali Rıza Efendi Cami","directory","TR",41.026645,28.59177,[70825,"İstanbul","Büyükçekmece"],["w391661573","/istanbul/buyukcekmece/ali-riza-efendi-cami",4,14],null],["w498837579","Ulubatlı Hasan Cami","directory","TR",41.086612,28.936932,[71170,"İstanbul","Eyüpsultan"],["e2645921","/istanbul/eyupsultan/ulubatli-hasan-cami",10,27],null],["w1184927712","Yerebatan Üskübi İbrahim Ağa Camii","directory","TR",41.00922,28.977412,[71331,"İstanbul","Fatih"],["w307332872","/istanbul/fatih/yerebatan-cami-uskubi-ibrahim-aga-cami",21,15],null],["e556741","Uzun Yusuf Camii","directory","TR",41.010637,28.928164,[71411,"İstanbul","Fatih"],["w1320388064","/istanbul/fatih/uzun-yusuf-cami",18,16],null],["w1252025643","Siteler Fatih Camii","directory","TR",41.084134,28.875203,[73414,"İstanbul","Sultangazi"],["w1252023750","/istanbul/sultangazi/siteler-fatih-cami",12,12],null],["e799930","Huzur Cami","directory","TR",41.028771,29.184148,[73793,"İstanbul","Çekmeköy"],["w499614467","/istanbul/cekmekoy/huzur-cami",9,14],null],["w305839895","Medine Cami","directory","TR",41.024642,29.093637,[73873,"İstanbul","Ümraniye"],["w1486245272","/istanbul/umraniye/medine-cami",4,4],null],["w307003274","Halilurrahman Camii","directory","TR",41.017832,29.109623,[73874,"İstanbul","Ümraniye"],["w761324240","/istanbul/umraniye/halilurrahman-cami",10,3],null],["w854977028","Hafız Mustafa Efendi Camii Şerifi","directory","TR",40.997615,29.141769,[73875,"İstanbul","Ümraniye"],["e4169413","/istanbul/umraniye/hafiz-mustafa-efendi-cami",19,19],null],["w1433582797","İmrenli Köyü Cami","directory","TR",41.145889,29.739085,[74362,"İstanbul","Şile"],["w1433582796","/istanbul/sile/imrenli-koyu-cami",15,12],null]];
 const fresh79=Object.fromEntries([...verified79,...suggested80,...suggested82].map(([k,n,m,c,y,x])=>[k,[n,m,c,y,x]]));
 const lookup=k=>Object.hasOwn(fresh79,k)?fresh79[k]:Object.hasOwn(local,k)?local[k]:Object.hasOwn(extra,k)?extra[k]:typeof Labels50!=='undefined'&&Object.hasOwn(Labels50,k)?Labels50[k]:null;
 function upgrade(base,audit,added={rows:[]},batch=[]){
  const rows=base.rows.map(r=>{
   if(r[2]!=='near')return r;
   const a=audit.items[r[0]],label=Object.hasOwn(extra,r[0]);
   if(!a||!!a[4]!==label)throw Error('Evidence mismatch');
   const copy=r.slice();copy[9]=a;if(label)copy[2]='cross';return copy
  });
  rows.push(...added.rows,...batch);
  const proposals=batch.filter(r=>r[2]==="directory").length;
  const n=Object.keys(extra).length,s=base.stats;
  return {rows,stats:{...s,total:s.total+n+added.rows.length+batch.length,methods:{...s.methods,directory:proposals,tag:s.methods.tag+batch.length-proposals,local:added.rows.length,cross:n,near:s.methods.near-n}},report:audit.stats}
 }
 const hits=r=>r[9]?.[5]?.some(f=>Object.keys(f[4]).length);
 const matches=(r,m)=>m==='shown'?r[2]!=='near':m==='ocr'?hits(r):m==='media'?!!r[9]?.[5]:m==='outside'?r[9]?.[0]==='outside':r[2]===m;
 function photo([pid,meters,within,shared,tokens,preview]){
  const href='https://commons.wikimedia.org/?curid='+pid;
  let content=link(href,'Commons · '+pid)+' · '+(meters==null?T('GPS yok','No GPS'):'GPS '+meters+' m');
  if(meters>80||shared)content+=' · '+T('İnceleme gerekli','Check required');
  const keys=Object.keys(tokens);
  if(keys.length){
   content+='<br>'+T('Tabelada okunan','Sign text')+' · <b>'+keys.map(k=>esc(k)+' ×'+tokens[k]).join(' · ')+'</b>';
   if(preview){
    const [name,by,lic,url,h]=preview;
    content+='<small> · '+esc(name)+' · '+esc(by)+' · '+link(url,esc(lic))+'</small>'
   }
  }
  return '<div class="photo51">'+content+'</div>'
 }
 function detail(a){
  if(!a)return '';
  const [geo,area,reg,flag,method,media]=a;
  const where=geo==='inside'?T('Wikidata noktası alan içinde','Wikidata point inside outline'):geo==='outside'?T('Wikidata noktası alan dışında','Wikidata point outside outline'):T('Alan sınırı yok','No outline');
  const note=({assigned:T('Liste kaydı başka bir eşleşmede','Registry row already linked'),crowded:T('Birden fazla olası konum','Competing locations'),conflict:T('Kaynak çelişkisi','Conflicting data'),inactive:T('Etkinlik belirsiz','Possibly inactive')})[flag];
  const reason=({registry:T('İlçede tekil ad ve cami binası uyumlu','Unique district name and mosque footprint'),sign:T('Tabela ve cami binası uyumlu','Sign and mosque footprint agree'),gps:T('Fotoğrafın GPS noktası bina içinde. Wikidata konumu kontrol edilmeli.','Photo GPS inside building. Review Wikidata position.')})[method];
  return '<br>'+where+(area?' · '+format(area)+' m²':'')+
   (reg?'<br>'+link(registry,T('Liste satırı ','Registry row ')+reg[0])+' · '+esc(reg[1]):'')+
   (note||reason?'<br><b>'+(note||reason)+'</b>':'')+(media||[]).map(photo).join('')
 }
 const format=n=>n.toLocaleString(english?'en':'tr');
 const title=k=>({directory:T('Rehber ve yakın kayıt','Directory and nearby record'),local:T('Yerleşim sınırı','Local boundaries'),cross:T('V51 önerileri','V51 suggestions'),ocr:T('Tabela eşleşmeleri','Sign matches'),media:T('Fotoğraf taraması','Photo screening'),outside:T('Alan dışı noktalar','Outside outline'),pair:T('İki bina izi · olası tekrar','Two outlines · possible duplicate'),tag:T('Harita etiketi','Map tag'),wd:T('Wikidata kimliği','Wikidata ID'),near:T('Yakın konum · incele','Nearby · review'),reg:T('Liste ve yerleşim uyumu','Registry and locality')})[k];
 const label=k=>lookup(k)?(lookup(k)[1]==='tag'?'':'≈ ')+lookup(k)[0]:'';
 const empty=n=>!n||/^(İsimsiz cami|İsimsiz mescit|Unnamed mosque|Unnamed prayer room|Cami|Camii|Mosque)$/i.test(n);
 function apply(p,k=key(p)){
  const n=label(k);
  if(n&&empty(p.n)){
   p.n=n;p.search6=null;
   if(p.words)p.words+=' '+Places18.fold(n)
  }
  return p
 }
 function badge(p){
  const k=key(p),v=lookup(k);
  if(!v||p.n!==label(k))return '';
  return '<button class="badge20 badge50" data-a="v33:names50:'+k+'">'+(v[1]==='tag'?T('Ad kaynağı','Name source'):T('Önerilen ad','Suggested name'))+' · '+T('Kanıtları gör','View evidence')+'</button>'
 }
 const osm=id=>'https://www.openstreetmap.org/'+kinds[id[0]]+'/'+id.slice(1);
 const wiki=q=>'https://www.wikidata.org/wiki/'+q;
 const registry='https://burakkocer.com/veri-setleri/kultur-ve-spor/diyanet-isleri-baskanligi-cami-listesi-2026';
 const country=cc=>(english?en5:tr5).of(cc);
 const locationOf=r=>r[6]?r[6].slice(1).reverse().join(', '):country(r[3]);
 function evidence(r){
  const [k,n,mode,cc,y,x,tr,v,wd]=r;
  const display=typeof Locale52==='undefined'?n:Locale52.label({n,type:k[0],id:k.slice(1)});
  const info=mode==='directory'?
   'Camiler.org'+' · '+v[2]+' m<br>'+T('Yakın kayıt','Nearby record')+' · '+esc(v[0])+' · '+v[3]+' m<br>'+T('Olası çift kayıt. İsim önerisi inceleme bekliyor.','Possible duplicate. Name pending review.'):
   mode==='local'?
   link(registry,T('Liste satırı ','Registry row ')+v[0])+' · '+esc(v[1])+'<br>'+
   link('https://www.openstreetmap.org/'+v[3],T('Yerleşim sınırı','Boundary'))+' · '+T('TÜİK kodu ','Locality ID ')+v[4]+'<br>'+
   T('Sınır içinde tek konum · En yakın diğer kayıt ','One mapped site inside · Nearest other record ')+format(v[5])+' m':
   mode==='pair'?
   link(registry,T('Liste satırı ','Registry row ')+v[0])+' · '+esc(v[5])+'<br>'+
   T('Eş kayıt ','Peer ')+esc(v[1])+' · '+T('Bina sınırına uzaklık','Distance to outline')+'<br>OSM '+v[2]+' m · Microsoft '+v[3]+' m · '+T('Örtüşme','Overlap')+' '+Math.round(v[4]*100)+'%':
   mode==='reg'?
   link(registry,T('Liste satırı ','Registry row ')+v[0])+' · '+esc(v[5])+'<br>'+
   link('https://www.openstreetmap.org/node/'+v[1],T('OSM yerleşimi','OSM locality'))+' '+v[2]+' m · '+link('https://www.geonames.org/'+v[3],'GeoNames')+' '+v[4]+' m'+(wd?' · '+link(wiki(wd),'Wikidata'):''):
   mode==='tag'?T('Aynı OSM kaydı','Same OSM ID')+' · '+esc(v[0])+' · '+v[1]+' m':
   link(wiki(v[0]),'Wikidata · '+v[0])+' · '+v[1]+' m';
  return '<article><small>'+esc(locationOf(r))+' · '+title(mode)+'</small><h3 dir="auto">'+esc(display)+'</h3><div>'+(display===n?'':esc(n)+'<br>')+info+detail(r[9])+'</div><footer>'+(k.startsWith('e')?'erenfazlioglu · '+esc(k):link(osm(k),'OSM · '+k))+(mode==='near'?'':'<button class="act33" data-focus="'+k+'">'+T('Haritada aç','View on map')+'</button>')+'</footer></article>'
 }
 async function focus(k){
  const v=lookup(k);if(!v)return;
  if(v[1]==='reg'||v[2]==='TR'){
   if(!await Turkey20.start())return toast(T('Konum yüklenemedi','Location unavailable'));
   const j=Turkey20.number({type:kinds[k[0]],id:+k.slice(1)});
   if(j==null)return;
   if(dlg.open)dlg.close();Turkey20.pick(j);return
  }
  const i=add5({type:kinds[k[0]],id:+k.slice(1),lat:v[3],lng:v[4],cc:v[2],tags:{amenity:'place_of_worship',religion:'muslim'},n:label(k)});
  if(i>=0){if(dlg.open)dlg.close();moveTo(i)}
 }
 let cache,index;
 function search(q){
  const parts=Places18.fold(q).split(' ').filter(t=>t.length>1&&!Places18.words.test(t));
  if(!parts.length||typeof Labels50==='undefined')return '';
  index??=Object.entries({...Labels50,...extra}).filter(([k,v])=>v[2]&&v[2]!=='TR').map(([k,v])=>[k,Places18.fold(v[0]+' '+tr5.of(v[2])+' '+en5.of(v[2]))]);
  return index.filter(([k,s])=>!idx5.has(kinds[k[0]]+':'+k.slice(1))&&parts.every(t=>s.includes(t))).slice(0,6).map(([k])=>el('name50:'+k,'<i>'+ic('mosque',20)+'</i><span>'+esc(label(k))+'<small>'+esc(country(lookup(k)[2]))+' · '+title(lookup(k)[1])+'</small></span>','searchrow')).join('')
 }
 async function show(panel,initial=''){
  const host=panel(T('Cami adları','Mosque names'),'<p role="status">'+T('Kaynaklar yükleniyor…','Loading sources…')+'</p>');
  try{
   cache??=Promise.all(['names50.json','audit51.json','evidence52.json'].map(path=>fetch(path,{signal:AbortSignal.timeout(18000)}).then(r=>{if(!r.ok)throw Error();return r.json()}))).then(([base,audit,added])=>upgrade(base,audit,added,[...verified79,...suggested80,...suggested82]));
   const {rows,stats:s,report}=await cache;
   if(!host.isConnected)return;
   const box=document.createElement('div');box.className='review46 survey49 list50';
   const codes=[...new Set(rows.map(r=>r[3]))].sort((a,b)=>country(a).localeCompare(country(b),english?'en':'tr'));
   box.innerHTML='<div class="level33">'+[[s.blankWorld+s.blankTR,T('Taranan','Screened')],[s.total,T('Ad gösteriliyor','Labeled')],[s.methods.near,T('Bekleyen aday','Pending candidates')]].map(([n,t])=>'<div><strong>'+format(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<p>'+T('≈ işareti önerilen adı gösterir. Yalnızca mesafeye dayanan adaylar haritada kullanılmaz.','≈ marks a suggested name. Proximity candidates stay off the map.')+'</p>'+
    '<div class="chips51">'+[['local',s.methods.local,T('Yeni öneri','New')],['ocr',report.hits,T('Tabela','Signs')],['media',report.sites,T('Fotoğraflı','With photos')]].map(([id,n,t])=>'<button data-mode="'+id+'" aria-pressed="false">'+t+' · '+n+'</button>').join('')+'</div>'+
    '<details><summary>'+T('Adları nasıl eşleştirdik?','How did we match names?')+'</summary><p>'+T('V52 için aynı yerleşim sınırında tek bina, tek liste adresi ve ad kökü arandı. Sınırlar OSM kaynaklıdır.','V52 requires one mapped site, a unique registry address and a matching name stem. Boundaries are from OSM.')+' '+link('https://github.com/topografya/veri','Topografya')+' · '+link('https://opendatacommons.org/licenses/odbl/1-0/','© OpenStreetMap · ODbL')+'</p><p>'+T('Yeni önerilerde Wikidata, harita sınırı ve ilçe listesi veya tabela karşılaştırıldı. 167 konumun 191 fotoğrafı tarandı. × aynı görüntüdeki tekrar sayısıdır. Ayrı kaynak sayılmaz. GPS uzaklığı fotoğraf ile harita kaydı arasındadır.','New suggestions compare Wikidata, outlines and registry or signage. We scanned 191 photos of 167 sites. × counts repeated readings of one image. GPS measures camera to map point.')+'</p><p>'+T('Türkiye’de bina izi, diğer camilere uzaklık, ilçe, tekil liste adı ve adresi, OSM ve GeoNames yerleşimleri karşılaştırıldı. İki yerleşim kaynağı aynı veriden türemiş olabilir. Diğer yöntemler aynı OSM kimliğindeki adları veya açıkça bağlı Wikidata kaydını kullanır. Saha doğrulaması bekleniyor.','Türkiye checks footprints, isolation, district, registry names and addresses against OSM and GeoNames settlements. Sources can overlap. Other matches use the same OSM ID or a linked Wikidata ID. Field checks are pending.')+'</p><small>© OpenStreetMap · ODbL / GeoNames · CC BY 4.0 / Wikidata · CC0 / Microsoft Building Footprints · CDLA</small></details>'+
    '<div class="set47 controls49"><select aria-label="'+T('Ad eşleşmesi','Name matching')+'">'+['shown','directory','local','cross','ocr','media','outside','reg','pair','tag','wd','near'].map(k=>'<option value="'+k+'">'+(k==='shown'?T('Haritadaki adlar','Map labels'):title(k))+'</option>').join('')+'</select>'+
    '<select aria-label="'+T('Ülke seç','Country')+'"><option value="">'+T('Tüm ülkeler','All regions')+'</option>'+codes.map(k=>'<option value="'+k+'">'+esc(country(k))+'</option>').join('')+'</select></div>'+
    '<input type="search" maxlength="90" aria-label="'+T('Ad veya konum ara','Search names')+'" placeholder="'+T('Ad, il, ilçe veya kayıt kodu','Name, region or ID')+'"><small role="status"></small><section></section><button class="act33">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(box);
   const [mode,place]=box.querySelectorAll('select'),input=box.querySelector('input'),list=box.querySelector('section'),more=box.lastElementChild,status=box.querySelector('[role=status]');
   const words=rows.map(r=>Places18.fold([r[0],r[1],locationOf(r),r[7][0],r[8],r[9]?.[2]?.join(" "),r[9]?.[5]?.map(f=>f[0]).join(" ")].join(' ')));
   let selected=[],offset=0;
   function next(){
    list.insertAdjacentHTML('beforeend',selected.slice(offset,offset+12).map(evidence).join(''));
    offset+=12;more.hidden=offset>=selected.length
   }
   function filter(){
    const t=Places18.fold(input.value).split(' ').filter(Boolean);
    selected=rows.filter((r,i)=>matches(r,mode.value)&&(!place.value||r[3]===place.value)&&(lookup(input.value)?r[0]===input.value:t.every(k=>words[i].includes(k))));
    if(mode.value==='cross'||mode.value==='media')selected.sort((a,b)=>Number(!!hits(b))-Number(!!hits(a)));
    for(const b of box.querySelectorAll('[data-mode]'))b.setAttribute('aria-pressed',String(mode.value===b.dataset.mode));
    status.textContent=format(selected.length)+T(' kayıt',' records');
    list.textContent='';offset=0;next()
   }
   for(const b of box.querySelectorAll('[data-mode]'))b.onclick=()=>{mode.value=b.dataset.mode;place.value=input.value='';filter()};
   if(['local','cross'].includes(initial))mode.value=initial;
   if(initial&&lookup(initial))input.value=initial;
   list.onclick=e=>{const b=e.target.closest('[data-focus]');if(b)focus(b.dataset.focus)};
   mode.onchange=place.onchange=input.oninput=filter;more.onclick=next;filter()
  }catch{
   cache=null;if(host.isConnected){const b=document.createElement('button');b.className='act33';b.textContent=T('Yeniden dene','Retry');b.onclick=()=>show(panel,initial);host.replaceChildren(b)}
  }
 }
 return {apply,lookup,label,badge,show,search,focus}
})();

;
/* world.js */

const xy5=(lat,lng)=>[(lng+180)*16384/360-9506,(1-Math.asinh(Math.tan(lat*rad))/Math.PI)*8192-6138];
const coord5=(a,b)=>Number.isFinite(a)&&Number.isFinite(b)&&Math.abs(a)<=85.05&&Math.abs(b)<=180;
const tr5=new Intl.DisplayNames(['tr'],{type:'region'}),en5=new Intl.DisplayNames(['en'],{type:'region'});
const loc5=p=>p.foreign?[p.flags45&2&&p.d?'≈ '+p.d:p.d,/^[A-Z]{2}$/.test(p.cc)?(english?en5:tr5).of(p.cc):''].filter(Boolean).join(', '):[p.d,'İstanbul'].filter(Boolean).join(', ');
const fold5=s=>norm(String(s)).replace(/[^\p{L}\p{N}]+/gu,' ').trim();
const pins28=Speed28.spatial();
let cityIndex28=null;
const atlasN=atlasData.length,idx5=new Map(),memo5=new Map();
let cities5=[],land5=[],remote5=[],token5=0,last5=0,ctrl5=null,querying5=false;
function hash5(p){return p.foreign?'#geo/'+p.type+'/'+p.id+'/'+p.lat+'/'+p.lng+'/'+tol+'/'+encodeURIComponent(p.n.slice(0,92))+'/'+encodeURIComponent((p.d||'').slice(0,90))+'/'+(p.cc||''):'#'+(selected+1)+'-'+tol}
function shape5(poly,q){
 if(!poly||poly.length<4||poly.length>1200||poly.some(p=>!coord5(...p)))return null;
 const [[lat,lon]]=poly,[a,b]=poly.at(-1);if(a!==lat||b!==lon)return null;
 const pts=poly.map(([x,y])=>[(y-lon)*Math.cos(lat*rad)*111320,(x-lat)*111320]);
 const cross=([x,y],[a,b],[c,d])=>(a-x)*(d-y)-(b-y)*(c-x);
 const chain=points=>{const h=[];for(const p of points){while(h.length>1&&cross(h.at(-2),h.at(-1),p)<=0)h.pop();h.push(p)}h.pop();return h};
 const sorted=pts.slice().sort(([a,b],[x,y])=>a-x||b-y),h=chain(sorted).concat(chain(sorted.reverse()));if(h.length<3)return null;
 let area=Infinity,axis;
 for(let i=0;i<h.length;i++){
  const [x,y]=h[i],[a,b]=h[(i+1)%h.length],angle=Math.atan2(a-x,b-y),c=Math.cos(angle),s=Math.sin(angle);
  const u=h.map(([X,Y])=>X*s+Y*c),v=h.map(([X,Y])=>X*c-Y*s),cost=(Math.max(...u)-Math.min(...u))*(Math.max(...v)-Math.min(...v));
  if(cost<area){area=cost;axis=(angle/rad+180)%180}
 }
 if(area<6||area>1500000)return null;
 if(Math.abs(Optics.ax(axis-q))>45)axis=(axis+90)%180;
 const X=pts.map(p=>p[0]),Y=pts.map(p=>p[1]),x=(Math.max(...X)+Math.min(...X))/2,y=(Math.max(...Y)+Math.min(...Y))/2;
 const k=100/Math.max(Math.max(...X)-Math.min(...X),Math.max(...Y)-Math.min(...Y));
 return {axis,poly,outline:'M'+pts.map(([u,v])=>((u-x)*k).toFixed(2)+','+((y-v)*k).toFixed(2)).join(' ')+'Z'}
}
// Aggregate Wikimedia referrals + a bounded, in-memory count of explicit choices.
// Never store query strings, device IDs or coordinates.
const Interest131=(()=>{
 const session=new Map(),key=p=>p?.type?.[0]+String(p?.id);
 let counts={},period='';
 const place=i=>i<0?Turkey20.preview(-1-i):places[i];
 function choose(k,search){
  if(!/^[nwrgek]\d+$/.test(k))return;
  const row=session.get(k)||{count:0,last:0};
  if(Date.now()-row.last<15000)return;
  session.set(k,{...row,count:Math.min(4,row.count+(search?2:1)),last:Date.now()});
  if(session.size>100)session.delete(session.keys().next().value)
 }
 // Only count a settled name if it identifies one known result unambiguously.
 let settled;
 document.addEventListener('input',e=>{
  if(e.target.id!=='query')return;
  clearTimeout(settled);
  settled=setTimeout(()=>{
   if(results.hidden||near6||Turkey20.pending()||!hits.length||hits.length>250||results.querySelector('.searchrow')?.dataset.a?.startsWith('remote:'))return;
   const clean=s=>normalize6(s).replace(/ (camii|cami|mosque)$/,'').replaceAll(' ','');
   const q=clean($('#query').value);
   if(q.length<5)return;
   const exact=hits.map(place).filter(p=>p&&clean(p.n)===q);
   if(exact.length!==1)return;
   const k=key(exact[0]),row=session.get(k)||{count:0,last:0};
   if(!row.searched&&session.size<100)session.set(k,{...row,searched:true})
  },1100)
 });
 function score(k){
  const [ref,links]=counts[k]||[0,0];
  return Math.log1p(ref)+.6*Math.log1p(links)+.7*(session.get(k)?.count||0)+(session.get(k)?.searched ? .35 : 0)
 }
 function sort(ids,q,landmark){
  if(ids.length<2||ids.length>2000)return;
  const terms=normalize6(q).split(' ').filter(t=>t.length>=2&&!Places18.words.test(t));
  if(!terms.length)return;
  const weight=new Map();
  for(const i of ids){
   const p=place(i),k=key(p);
   if(!p)continue;
   const name=normalize6(p.n+' '+(p.tags?.['name:en']||'')).replaceAll(' ','');
   // A street, district or city match alone does not imply interest in this mosque.
   if(terms.every(t=>name.includes(t))){
    const prefix=name.startsWith(terms.join(''));
    const s=score(k);
    if(s||prefix)weight.set(i,s+(prefix?6:0))
   }
  }
  if(!weight.size||![...weight.keys()].some(i=>score(key(place(i)))>0))return;
  const first=landmark&&!score(key(place(ids[0])))?ids[0]:null;
  const value=i=>i===first?100:weight.get(i)||0;
  ids.sort((a,b)=>value(b)-value(a))
 }
 function mark(p){
  const pair=counts[key(p)];
  if(!pair||pair[0]+pair[1]<500)return '';
  const label=T('Popüler · Wiki','Popular · Wiki');
  return ' <em class="popular131" title="'+esc('Wikimedia · '+period+' · '+pair[0]+' '+T('arama yönlendirmesi','search referrals')+' · '+pair[1]+' '+T('bağlantı tıklaması','link clicks'))+'">'+label+'</em>'
 }
 fetch('interest131.json',{cache:'no-cache'}).then(r=>r.ok?r.json():null).then(data=>{
  if(!data?.counts)return;
  counts=data.counts;period=data.period;
  if(typeof results!=='undefined'&&!results.hidden&&$('#query').value&&!near6&&!querying5&&cursor<0&&!results.scrollTop)showResults()
 }).catch(()=>{});
 return {sort,mark,score,choose,select:(i,search)=>choose(key(place(i)),search)}
})();

// Upgrade the existing atlas entry in place by index. A location without a
// verified polygon never receives a made-up bearing or a zero-degree offset.
// Independent directory entries are never OSM objects. Keep inferred footprints
// outside the measured-axis model, route filters and alignment statistics.
const Directory133=(()=>{
 let records=new Map(),possible={};
 const counts=Object.create(null);
 const urls={Japan:'https://yumaki5555.github.io/mosque-map/mosque.html#',Halalmap:'https://halalmap.org/en/places/mosques/south-korea',Overture:'https://explore.overturemaps.org/?id='};
 const key=p=>p.type[0]+p.id;
 function info(p){
  if(p.type!=='directory')return;
  const r=records.get(p.id);
  if(r&&r.cc===p.cc&&Math.abs(r.lat-p.lat)+Math.abs(r.lng-p.lng)<.00001)return r
 }
 function source(p){
  const r=info(p);
  if(!r)return '<div class="note9">'+T('Dizin kaydı doğrulanamadı','Directory record unavailable')+'</div>';
  const name=r.from133==='Japan'?'Japan Mosque Map':r.from133;
  const ref=urls[r.from133]+(r.from133==='Halalmap'?'':encodeURIComponent(r.ref));
  const links=[link(ref,name+' ↗')];
  if(r.proof)links.push(r.cc==='US'?link('https://www.arcgis.com/home/item.html?id=4dba295e62e64b4d9ca53bd90b35c2c7','HIFLD ↗'):link(urls.Overture+encodeURIComponent(r.proof),'Overture ↗'));
  if(r.provider)links.push(link('https://qible.app/atlas/credits133.html',T('Lisans','License')));
  return '<div class="note9 dir133">'+links.join(' · ')+'</div>'
 }
 function estimate(p){
  if(!p.unknown||p.city||!['directory','node'].includes(p.type)||p.type==='directory'&&!info(p))return '';
  const row=possible[key(p)];
  if(!row||!Geometry131.usable(p,row[1]))return '';
  const shape=shape5(row[1],p.q);
  if(!shape||!Number.isFinite(shape.axis))return '';
  const offset=Math.abs(Optics.ax(shape.axis-p.q));
  return '<details class="geometry131 guess133"><summary>'+T('Olası bina farkı','Possible building offset')+' ≈ '+format(offset)+'</summary>'+
   T('Konum bu binanın içinde. Camiyle eşleşmesi ve saf yönü doğrulanmadı.','The point lies inside this building. Its use and prayer rows are unverified.')+' '+link('https://www.openstreetmap.org/way/'+row[0],'© OpenStreetMap ↗')+'</details>'
 }
 async function load(pack){
  records=new Map(pack.rows.map(r=>[r.id,r]));possible=pack.possible;
  for(const [j,r] of pack.rows.entries()){
   if(!Number.isSafeInteger(r.id)||!coord5(r.lat,r.lng)||!['JP','US','KR'].includes(r.cc)||!Object.hasOwn(urls,r.from133))continue;
   const o={type:'directory',id:r.id,lat:r.lat,lng:r.lng,n:r.n,d:r.d,cc:r.cc,tags:{name:r.n,alt_name:r.alt||''}};
   const i=add5(o);
   if(i<0)continue;
   Object.assign(places[i],o,{search6:null});bundled8.add(dbKey(o));
   counts[o.cc]=(counts[o.cc]||0)+1;
   if(j%150===149)await new Promise(done=>setTimeout(done,0))
  }
 }
 return {source,estimate,load,count:cc=>counts[cc]||0}
})();

const Geometry131=(()=>{
 // Keep independent queues. A late response must only upgrade its own records.
 const packs=new Map(['LY','CN','HK','JP','KR','KP','US','GB','DE','FR','CA','NL','AU','EG','SA','AE','BG','MK','UZ','KZ','OM','KW','MY','BD','PK','IN','DZ'].map(cc=>[cc,{
  file:cc==='LY'?'libya131.json':'axes132-'+cc+'.json',waiting:new Set(),retryAt:0
 }]));
 function packFor(p){
  if(p.cc!=='ID')return packs.get(p.cc);
  const band=Math.floor(p.lng);
  if(!(band>=95&&band<=141))return;
  const id='ID-'+band;
  if(!packs.has(id))packs.set(id,{file:'axes132-'+id+'.json',waiting:new Set(),retryAt:0});
  return packs.get(id)
 }
 const attempted=new WeakSet(),busy=new WeakSet();
 const key=p=>p.type[0]+p.id;
 function usable(p,poly){
  if(!Array.isArray(poly)||poly.length<4||poly.length>256||poly.some(v=>!Array.isArray(v)||v.length!==2||!coord5(...v)))return false;
  const [[y,x]]=poly;
  if(y!==poly.at(-1)[0]||x!==poly.at(-1)[1])return false;
  let inside=false;
  for(let i=1;i<poly.length;i++){
   const [a,b]=poly[i-1],[c,d]=poly[i];
   if((a>p.lat)!==(c>p.lat)&&p.lng<(d-b)*(p.lat-a)/(c-a)+b)inside=!inside
  }
  return inside
 }
 function apply(p){
  const entry=packFor(p)?.items?.[key(p)];
  if(entry&&usable(p,entry[1])){
   p.poly=entry[1];p.source131=entry[0]
  }
 }
 function update(p){
  const i=idx5.get(dbKey(p));
  if(i==null||places[i]!==p||!p.unknown)return;
  const copy={...p};apply(copy);
  if(copy.poly){add5(copy);queuePaint(true)}
  if(selected===i&&cardOpen){cardUI();queuePaint()}
 }
 function attach(p){
  const pack=packFor(p);
  if(!pack||!['way','node','relation'].includes(p.type)||p.poly?.length)return;
  if(pack.items){apply(p);return}
  if(Date.now()<pack.retryAt)return;
  pack.waiting.add(dbKey(p));
  if(pack.loading)return;
  pack.loading=fetch(pack.file,{cache:'no-cache',signal:AbortSignal.timeout(16000)})
   .then(r=>{if(!r.ok)throw Error();return r.json()})
   .then(doc=>{
    if(!doc.items||p.cc!=='LY'&&doc.cc!==p.cc)throw Error();
    pack.items=doc.items
   })
   .catch(()=>{pack.retryAt=Date.now()+30000})
   .finally(()=>{
    pack.loading=null;
    const keys=[...pack.waiting];pack.waiting.clear();
    for(const id of keys){
     const row=places[idx5.get(id)];
     if(row&&row.cc===p.cc)update(row)
    }
   })
 }
 let clock;
 function selectedCard(p){
  clearTimeout(clock);
  if(!p?.unknown||p.city||p.cc==='TR'||!!packFor(p)||p.type!=='way'||attempted.has(p)||!Places18.kind(p.tags))return;
  clock=setTimeout(async()=>{
   if(selectedPlace()!==p||!cardOpen||!p.unknown)return;
   attempted.add(p);busy.add(p);cardUI();
   try{
    const [o]=await osm5('way('+p.id+');',AbortSignal.timeout(14000));
    if(!o||dbKey(o)!==dbKey(p)||!Places18.kind(o.tags)||!['mosque','yes','religious','place_of_worship'].includes(o.tags?.building))return;
    const {poly}=parse5(o);
    if(usable(p,poly)&&p.unknown&&places[idx5.get(dbKey(p))]===p)add5({...p,poly,source131:o.id})
   }catch{}finally{
    busy.delete(p);
    if(dbKey(selectedPlace())===dbKey(p)&&cardOpen){cardUI();queuePaint()}
   }
  },850)
 }
 function note(p){
  if(p.city||!p.unknown||!['node','way','relation'].includes(p.type))return '';
  const pack=packFor(p),pending=busy.has(p)||pack?.loading;
  if(pack&&!pack.items&&!pending)return '<div class="geometry131" role="status">'+T('Bina verisi yüklenemedi.','Building data unavailable.')+el('retry132',T('Yeniden dene','Retry'),'secondary')+'</div>';
  return '<div class="geometry131" role="status">'+(pending?T('Bina izi kontrol ediliyor…','Checking building footprint…'):T('Bina farkı hesaplanamadı. Uygun bina izi yok.','Building offset unavailable. No suitable footprint.'))+'</div>'
 }
 function retry(){
  const p=selectedPlace(),pack=packFor(p);
  if(!pack||pack.items||pack.loading)return;
  pack.retryAt=0;attach(p);cardUI()
 }
 return {attach,selectedCard,note,retry,usable,update,covered:p=>!!packFor(p)}
})();

function add5(o){
 if(!coord5(o.lat,o.lng)||!['city','point','way','relation','node','konya','eren','geonames','directory'].includes(o.type)||!Number.isSafeInteger(o.id))return -1;
 if(typeof Names50!=='undefined')o=Names50.apply({...o});
 Geometry131.attach(o);
 const old=idx5.get(dbKey(o));
 if(o.flags45!=null&&o.tags?.name)o={...o,n:o.tags.name};
 if(old!=null&&(!o.poly||!places[old].unknown)){
  if(places[old].unknown&&Places18.kind(o.tags)&&!Places18.kind(places[old].tags)){
   Object.assign(places[old],{tags:o.tags,n:o.n||places[old].n,search6:null})
  }
  return old
 }
 const [x,y]=xy5(o.lat,o.lng),p={n:o.n||T('İsimsiz cami','Unnamed mosque'),type:o.type,id:o.id,tags:o.tags||{},lat:o.lat,lng:o.lng,d:o.d||'',cc:o.cc||'',foreign:true,featured:true,x,y,axis:null,outline:'',poly:null};
 if(o.source131)p.source131=o.source131;
 if(o.flags45!=null){p.flags45=o.flags45;p.date18=o.date18;p.atlasCity=o.d}
 calc(p);
 const shape=shape5(o.poly,p.q);
 if(shape)Object.assign(p,shape);
 if(old!=null)p.atlasCity=places[old].atlasCity;
 p.unknown=!shape;p.city=o.city===true||['city','point'].includes(p.type);
 inputModel(p);
 p.words=fold5([p.n,...(typeof Locale52==='undefined'?[]:Object.values(Locale52.aliases(p))),p.d,loc5(p),p.id,...Object.entries(p.tags).filter(([s])=>s.includes('name')).map(a=>a[1])].join(' '));
 if(p.unknown){p.aux=true;p.axis=null;p.delta=null}
 const i=old??places.length;places[i]=p;pins28.update(p,i);idx5.set(dbKey(p),i);Turkey20.bind(p,i);return i
}
function parse5(o,d='',cc=''){
 const g=o.geometry||o.members?.filter(m=>m.role==='outer'&&m.geometry).sort((a,b)=>b.geometry.length-a.geometry.length)[0]?.geometry;
 const poly=g?.filter(Boolean).map(pt=>[pt.lat,pt.lon]),lat=o.lat??o.center?.lat??(poly?.reduce((s,p)=>s+p[0],0)/poly?.length),lng=o.lon??o.center?.lon??(poly?.reduce((s,p)=>s+p[1],0)/poly?.length);
 const tags=o.tags||{};
 return {type:o.type,id:o.id,lat,lng,tags,n:Places18.label(tags),d:tags['addr:city']||d,cc,poly}
}
function link5(){
 if(!location.hash.startsWith('#geo/'))return false;
 try{
  const [,type,id,x,y,t,n,d,cc]=location.hash.replace(/-(?:ic|3d|saf|kaynak)$/,'').split('/');
  const i=add5({type,id:+id,lat:+x,lng:+y,n:decodeURIComponent(n),d:decodeURIComponent(d),cc:/^[A-Z]{2}$/.test(cc)?cc:''});
  if(i<0)return false;
  tol=+t>=1&&+t<=45?+t:tol;selected=i;return true
 }catch{return false}
}
function remember5(){
 const p=selectedPlace();if(!p?.foreign)return;
 const list=read('world5',[]).filter(o=>dbKey(o)!==dbKey(p)),keys=read('savedWorld5',[]);
 write('world5',[p,...list].filter((o,k)=>o.type==='point'&&o.id===0?keys.includes(dbKey(o)):k<30||keys.includes(dbKey(o))))
}
const bundled8=new Set(atlasData.map(dbKey));
function importGlobal8(list){
 for(const [city,cc,o] of list){
  const i=add5(parse5(o,city,cc));
  if(i>=0){bundled8.add(dbKey(places[i]));places[i].atlasCity=city}
 }
}
async function import18(pack){
 for(const {city,cc,rows,timestamp,id} of pack.regions){
  for(let j=0;j<rows.length;j+=100){
   for(const o of rows.slice(j,j+100)){
    if(!Places18.valid(o))continue;
    const i=add5(parse5(o,city,cc)),p=places[i];if(!p)continue;
    bundled8.add(dbKey(p));p.atlasCity=city;p.region18=id;p.date18=timestamp.slice(0,10);p.search6=null
   }
   if(globalThis.document&&typeof requestAnimationFrame==='function')queuePaint();
   await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
  }
 }
}
function init5(){
 places.forEach((p,i)=>idx5.set(dbKey(p),i));
 for(const o of read('world5',[])){
  // Old coordinate-only history entries could have the translated alias as title.
  if(o.unknown&&o.cc&&o.cc!=='TR'&&o.tags?.name&&o.n===o.tags['name:tr'])o.n=o.tags.name;
  add5(o)
 }
 saved=[...new Set([...saved.filter(i=>i<atlasN),...read('savedWorld5',[]).map(k=>idx5.get(k)).filter(i=>i!=null)])];
 const json=s=>fetch(s+'.json',{signal:AbortSignal.timeout(20000)}).then(r=>{if(!r.ok)throw Error(s);return r.json()});
 // Independent downloads. Keep the original import order so numeric IDs stay stable.
 const optional=s=>json(s).catch(()=>{globalError8=true;return null});
 // Decode lightweight metro files concurrently, commit in canonical city order.
 const globalPack=optional('global');
 const metros=Promise.all(Packs29.metros.map(entry=>Region29.metro(entry))).then(regions=>({regions})).catch(()=>optional('places18'));
 const packs=[globalPack,metros,optional('gaps18'),optional('directory133')];
 json('cities').then(async list=>{
  const codes={},cities=[];
  // Yield to input and first paint while building the multilingual index.
  for(let i=0;i<list.length;i+=1500){
   cities.push(...list.slice(i,i+1500).map(row=>city6(row,codes)));
   if(i+1500<list.length)await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
  }
  cities5=cities;indexCities9(cities);ready8();
  buildCities28(cities);
  refresh6();
  if(!results.hidden&&!querying5&&$('#query').value)showResults();queuePaint()
 }).catch(()=>{refresh6(true);ready8()});
 json('land').then(a=>{land5=a.map(([l,t,r,b,d])=>[l,t,r,b,new Path2D(d),polygon64(d)]);queuePaint()}).catch(()=>{});
 packs.reduce((task,p,i)=>task.then(()=>p).then(async data=>{
  if(!data)return;
  await [importGlobal8,import18,importGaps18,Directory133.load][i](data);
  queuePaint()
 }).catch(()=>{globalError8=true}),Promise.resolve()).then(()=>{restore6();if(typeof Malls30!=='undefined')Malls30.seed();globalReady8=true;orbitUI.resume22?.();radar12.refresh();ready8();refresh6();updateInfo7();if(!results.hidden&&!querying5&&results.querySelector('.radius18')&&near6)nearList5(near6);else if(!results.hidden&&!querying5&&$('#query').value)showResults();cardUI();queuePaint()}).catch(()=>{});
}


async function buildCities28(cities){
 const ix=Speed28.index();
 for(let i=0;i<cities.length;i++){
  ix.add(cities[i].words,i);
  if(i%800===799)await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
 }
 if(cities===cities5)cityIndex28={ix,rows:cities}
}
function row5(o,i){return el('remote:'+i,`<i>${ic(o.type==='city'||o.level130!=null?'location':'world',19)}</i><span>${esc(Locale52.label(o))}<small>${esc(loc5({...o,foreign:true}))}</small></span>`,'searchrow')}
function stop5(){if(querying5&&$('#near5')?.disabled)cardUI();token5++;ctrl5?.abort();querying5=false}
async function get5(url,signal,timeout=10000){
 const resp=await fetch(url,{signal:AbortSignal.any([signal,AbortSignal.timeout(timeout)]),headers:{Accept:'application/json'}});
 if(!resp.ok)throw Error(resp.status);return resp.json()
}
async function osm5(query,signal,quick){
 const area=!!quick||query.startsWith('(nwr');
 const q=area?'[out:json][timeout:25];'+query+'out center qt 2501;':'[out:json][timeout:12];'+query+'out geom;';
 let err;
 for(const server of ['overpass-api.de','overpass.private.coffee']){
  if(signal.aborted)break;
  try{
   const fallback=quick&&server==='overpass.private.coffee';
   const data=await get5('https://'+server+'/api/interpreter?data='+encodeURIComponent(fallback?quick:q),signal,area?16000:13500);
   if(!Array.isArray(data.elements)||data.remark&&!data.elements.length)throw Error('busy');
   data.elements.partial=!!data.remark||!!fallback||area&&data.elements.length>=2501;
   return data.elements
  }catch(e){err=e;if(String(e.message)==='429')break}
 }throw err
}
function task5(){stop5();ctrl5=new AbortController();querying5=true;return [token5,ctrl5.signal]}
async function lookup5(){
 const q=$('#query').value.trim().slice(0,180);if(!q)return;
 const [ticket,signal]=task5();cursor=-1;results.hidden=false;results.scrollTop=0;
 results.innerHTML=el('world:cancel',T('Dünya genelinde aranıyor · İptal','Searching worldwide · Cancel'),'wide5');
 try{
  const direct=q.match(/^(way|node|relation)[ /:#]+(\d+)$/i),key=q+english;
  let data=memo5.get(key);
  if(!data){
   if(direct){data=(await osm5(direct[1].toLowerCase()+'('+direct[2]+');',signal)).filter(o=>Places18.kind(o.tags)).map(o=>parse5(o))}
   else{
    const due=Math.max(Date.now(),last5+1100);last5=due;
    await new Promise(r=>setTimeout(r,due-Date.now()));if(signal.aborted)return;
    const items=await get5('https://nominatim.openstreetmap.org/search?'+new URLSearchParams({q,format:'jsonv2',limit:40,extratags:1,addressdetails:1,namedetails:1,...(Places18.named(q)?{polygon_geojson:1}:{}),'accept-language':T('tr,en','en,tr')}),signal);
    data=items.filter(a=>a.osm_id&&coord5(+a.lat,+a.lon)).map(a=>({n:a.name||a.display_name.split(',')[0],d:[a.address?.city||a.address?.town||a.address?.province||a.address?.state,a.osm_type+' '+a.osm_id].filter(Boolean).join(' · '),cc:a.address?.country_code?.toUpperCase()||'',type:a.osm_type,id:a.osm_id,lat:+a.lat,lng:+a.lon,tags:a.namedetails||{},lookup:!!Places18.kind({...a.extratags,...a.namedetails,name:a.name,[a.category]:a.type})}))
   }
   if(memo5.size>45)memo5.clear();memo5.set(key,data)
  }
  if(token5!==ticket)return;remote5=data;
  results.innerHTML=`<div class="sectiontitle">OpenStreetMap · ${data.length}</div>`+remote5.map(row5).join('')+(!data.length?el('world:cancel',T('Eşleşme yok · Yerel sonuçlara dön','No matches · Back to local results'),'wide5'):'')
 }catch{if(ticket===token5)results.innerHTML=el('world:lookup',T('Servise ulaşılamadı · Tekrar dene','Service unavailable · Retry'),'wide5')+el('world:cancel',T('Yerel sonuçlar','Local results'),'wide5')}
 finally{if(ticket===token5)querying5=false}
}
async function around5(p,one=false){
 const [ticket,signal]=task5(),focus=selected;
 const prompt=$('#near5');if(prompt){prompt.textContent=T('Aranıyor…','Searching…');prompt.disabled=true}
 try{
  if(!one){
   const status=await loadArea6(p,3000,signal);
   if(token5===ticket&&focus===selected)nearList5(p,status);
   return
  }
  const rows=await osm5(p.type+'('+p.id+');',signal);if(token5!==ticket||focus!==selected)return;
  for(const o of rows)if(dbKey(o)===dbKey(p)&&Places18.kind(o.tags))add5(parse5(o,p.d,p.cc));
  toast(places[focus].unknown?T('Bina izi bulunamadı','No building footprint'):T('Bina izi alındı','Footprint loaded'));
  remember5()
 }catch{if(ticket===token5)toast(T('Cami servisine ulaşılamadı.','Mosque service unavailable.'))}
 finally{if(ticket===token5){querying5=false;cardUI();paint()}}
}
function profile5(p){
 const regional=!p.city&&Geometry131.covered(p),numbers=p.lat===21.4225&&p.lng===39.8262?'<div class="geoNumbers"><span>'+T('Kâbe noktası · Kıble açısı tanımsız','At the Kaaba · Bearing undefined')+'</span></div>':`<div class="geoNumbers"><span>${qLabel()}<b>${format(p.q)}</b></span><span>${T('Kabe’ye','To Kaaba')}<b>${p.km.toLocaleString(english?'en':'tr')} km</b></span></div>`;
 const geo=p.type==='point'&&p.id>=7000000000000000;
 const source=p.type==='directory'?Directory133.source(p):geo?'<div class="note9">'+link('https://www.geonames.org/'+(p.id-7000000000000000),'GeoNames ↗')+' · '+T('Doğrulanmamış konum','Unverified location')+'</div>':Places18.kind(p.tags)?'<div class="note9">'+link('https://www.openstreetmap.org/'+p.type+'/'+p.id,'OpenStreetMap ↗')+' · '+T('Bina ekseni bilinmiyor','Building axis unknown')+(p.flags45&2?T(' · Yakın yerleşim, GeoNames',' · Nearby locality, GeoNames'):'')+(p.flags45&4?T(' · Tahmini ülke',' · Approximate country'):'')+(p.tags.access==='private'?T(' · Özel erişim',' · Private access'):'')+'</div>':'';
 const retry=!Geometry131.covered(p)&&!p.city&&p.unknown&&['way','relation'].includes(p.type)&&(Places18.kind(p.tags)||Places18.named(p.n));
 return `<div class="panel geo5">${Live67.eligible(p)&&Selected67.display(p).length?'<button class="cover pending67" data-a="detail" aria-label="'+T('Detaylı analiz','Analysis')+'">'+imageFor(p)+Profile69.credit(Selected67.display(p)[0])+'</button>':Selected67.photoSource(p)}<div class="row cardtitle"><div><h1>${Live67.eligible(p)?el('detail',esc(Locale52.label(p)),'name101'):esc(p.type==='city'?name6(p):Locale52.label(p))}</h1><div class="location">${ic('location',15)}${esc(loc5(p)||coords(p))}</div></div>${ib('closecard','x',T('Kapat','Close'),'icon',18)}</div>${regional?numbers:''}${typeof Names50==='undefined'?'':Names50.badge(p)}${p.type==='directory'?'<div class="pair67">'+Routes67.routeButton()+'</div>':(Live67.eligible(p)||Enrich121.context(p)||Enrich121.candidate(p))?'<div class="pair67">'+el('tab:1',ic('building',16)+Selected67.profileLabel(),'secondary')+(Routes67.available(p)?Routes67.routeButton():'')+(Live67.allowed(p)?Process68.trigger(true):'')+'</div>':''}${Footprint66.note(p)||Turkey20.badge(p)||source}${typeof Review46==='undefined'?'':Review46.badge(p)}${typeof Malls30!=='undefined'?Malls30.context(p):''}${Directory133.estimate(p)||(p.type==='directory'?'<div class="geometry131">'+T('Dizin konumu · Bina izi doğrulanmadı','Directory location · Footprint unverified')+'</div>':Geometry131.note(p))}${regional?'':numbers}${p.type==='directory'||typeof Trust33==='undefined'?'':Trust33.badge(p)}<div class="flex cardactions"><button data-a="${retry?'world:shape':'world:list'}" id="near5" class="primary">${ic('search',16)}${retry?T('Yapı izini getir','Find footprint'):T('Yakındaki camiler','Nearby mosques')}</button>${ib('save','bookmark',T('Kaydet','Save'),'secondary'+(saved.includes(selected)?' saved':''),19,saved.includes(selected))}${ib('share','share',T('Paylaş','Share'),'secondary',19)}</div></div>`
}
document.addEventListener('click',e=>{
 const [a,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='retry132'){Geometry131.retry();return}
 if(a==='remote'){
  const p=remote5[+id];if(!p)return;
  if(orbitUI.active)orbitUI.flip(false);
  const k=add5(p.lookup===false?{...p,type:'point',id:Math.round((p.lat+90)*1e5)*36000001+Math.round((p.lng+180)*1e5)}:p);if(k<0)return;if(p.zoom130)places[k].zoom130=p.zoom130;moveTo(k);if(p.lookup&&places[k].unknown)around5(places[k],true)
 }
 if(a!=='world')return;
 if(id==='lookup')lookup5();if(id==='cancel')showResults();
 if(id==='list')nearList5(selectedPlace());
 if(id==='shape'){results.hidden=true;around5(selectedPlace(),true)}
});


const background5=document.createElement('canvas'),retry5=document.createElement('button');
background5.id='backup5';map.prepend(background5);retry5.id='retry5';retry5.hidden=true;map.after(retry5);
let delay5=0,save5='';
// Clip continent polygons to the visible area before scaling. At street
// zoom their original bounds may span millions of device pixels.
function polygon64(d){
 return d.slice(1,-1).trim().split(/\s+/).map(p=>p.split(',').map(Number))
}
function clip64(vertices,left,top,right,bottom){
 let v=vertices;
 for(const [axis,bound,sign] of [[0,left,1],[0,right,-1],[1,top,1],[1,bottom,-1]]){
  if(!v.length)break;
  const out=[];let prev=v[v.length-1],a=(prev[axis]-bound)*sign;
  for(const p of v){
   const b=(p[axis]-bound)*sign;
   if((a<0)!==(b<0)){
    const t=a/(a-b),other=1-axis;
    const cross=[bound,bound];cross[other]=prev[other]+t*(p[other]-prev[other]);out.push(cross)
   }
   if(b>=0)out.push(p);
   prev=p;a=b
  }
  v=out
 }
 return v
}
function land64(ctx){
 const x0=cx-(screenX+2)/S,y0=cy-(screenY+2)/S,x1=cx+(screenX+2)/S,y1=cy+(screenY+2)/S;
 for(const [x,y,r,b,path,coords] of land5){
  if(x>x1||r<x0||y>y1||b<y0)continue;
  if(!coords||Math.max(r-x,b-y)*S<8192){ctx.fill(path);continue}
  const clipped=clip64(coords,x0,y0,x1,y1);
  if(clipped.length<3)continue;
  ctx.beginPath();ctx.moveTo(...clipped[0]);
  for(let i=1;i<clipped.length;i++)ctx.lineTo(...clipped[i]);
  ctx.closePath();ctx.fill()
 }
}
function backup5(){
 const k=[W,H,cx,cy,S,dark,english,cities5.length,land5.length,layers.labels].join('|');if(k===save5)return;
 background5.labels64=layers.labels;background5.en64=english;
 background5.land64=land5.length;background5.cities64=cities5.length;
 save5=k;background5.dark11=dark;background5.x9=cx;background5.y9=cy;background5.s9=S;background5.style.transform='none';
 background5.width=W;background5.height=H;
 const ctx=background5.getContext('2d');
 ctx.fillStyle=dark?'#303844':'#e4e4e4';ctx.fillRect(0,0,W,H);
 ctx.save();ctx.translate(screenX-cx*S,screenY-cy*S);ctx.scale(S,S);
 ctx.fillStyle=dark?'#464648':'#fafafa';
 land64(ctx);
 ctx.restore();ctx.strokeStyle=dark?'#ffffff13':'#6868680e';ctx.beginPath();
 for(let x=(screenX-cx*S)%100;x<W;x+=100){ctx.moveTo(x,0);ctx.lineTo(x,H)}
 for(let y=(screenY-cy*S)%100;y<H;y+=100){ctx.moveTo(0,y);ctx.lineTo(W,y)}
 ctx.stroke();
 if(layers.labels){
  ctx.fillStyle=dark?'#dedee1':'#5f5f5f';ctx.font='500 13px Inter';const drawn=[];
  for(const p of visibleCities9(cx,cy,screenX/S,screenY/S)){
   if(Math.abs(p.x-cx)*S>screenX||Math.abs(p.y-cy)*S>screenY)continue;
   const [x,y]=position(p.x,p.y);
   if(drawn.every(([a,b])=>Math.abs(x-a)>113||Math.abs(y-b)>30)){ctx.fillText(name6(p),x,y);drawn.push([x,y])}if(drawn.length>70)break
  }
 }
}
retry5.onclick=()=>{cache.forEach((im,k)=>{if(im.dataset.fail){detach9(k,im);cache.delete(k)}});paint()};

;
/* features.js */

paths.tools='M4 4h6v6H4zM14 4h6v6h-6zM4 14h6v6H4zM14 17h6m-3-3v6';
const featureState={heat:false,satellite:false};
function inFrame(all=true){
 const base=[];
 pins28.each(places,cx,cy,W/(2*S),H/(2*S),p=>{if(!p.city&&!p.duplicate20&&Math.abs(p.x-cx)*S<W/2&&Math.abs(p.y-cy)*S<H/2)base.push(p)});
 return all?Turkey20.frame(base):base
}
function tools5(){return Tools87.open()}
function entries87(){
 return [
  ['center33','layers','Tarama merkezi','Scan center'],['trust33','analysis','Kanıt düzeyi','Evidence level'],
  ['nearest67','route67',Routes67.nearest(),Routes67.nearest()],['geo','center','Konumum','My location'],['satellite','layers','Uydu görünümü','Satellite view'],['heat','angle','Sapma yoğunluğu','Deviation map'],['compass','compass','Canlı pusula','Live compass'],
  ['malls30','building','AVM mescitleri','Mall prayer rooms'],['turkey20','map','Türkiye envanteri','Türkiye inventory'],['totals','world','Cami sayıları','Mosque counts'],['compare','compare','Çevre karşılaştır','Compare areas'],['history','building','Tarihsel analiz','History'],['leader','analysis','Şehir sıralaması','City rankings'],['lab','scan','İstatistikler','Insights'],
  ['photos28','photo','İç ve dış görseller','Interior & exterior'],['radar','scan','Küresel tarama','Global scan'],['vision10','photo','Görüntü analizi','Image analysis'],['classic','map','Tüm araçlar','All tools'],['export','share','Rapor ve paylaşım','Reports & sharing']
 ];
}
async function areaExport(ext){
 if(!await Turkey20.start()){toast(T('Dizin yüklenemedi','Index unavailable'));return}
 const list=inFrame();if(!list.length){toast(T('Görünür kayıt yok.','No visible records.'));return}
 const rows=list.map(p=>({id:dbKey(p),name:p.n,location:loc5(p),lat:p.lat,lon:p.lng,qibla:p.q,axis:p.aux?null:Optics.wrap(p.q+sign(p)),deviation:p.aux?null:p.delta,tolerance:tol,rows:p.unknown?'unknown':resultFor(p).kind,source:Turkey20.provenance(p)}));
 const csv=s=>{let v=String(s??'');if(typeof s==='string'&&/^\s*[=+\-@\t\r]/.test(v))v="'"+v;return '"'+v.replaceAll('"','""')+'"'};
 const body=ext==='CSV'?'\uFEFF'+[Object.keys(rows[0]),...rows.map(Object.values)].map(r=>r.map(csv).join(',')).join('\r\n'):JSON.stringify({type:'FeatureCollection',features:rows.map((properties,i)=>({type:'Feature',properties,geometry:list[i].poly?.length>=4?{type:'Polygon',coordinates:[list[i].poly.map(([y,x])=>[x,y])]}:{type:'Point',coordinates:[properties.lon,properties.lat]}}))});
 const a=document.createElement('a');a.download='qible.'+ext.toLowerCase();a.href=URL.createObjectURL(new Blob([body],{type:ext==='CSV'?'text/csv':'application/geo+json'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function heat5(){
 let pane=$('#heat5');
 if(!pane){pane=document.createElement('canvas');pane.id='heat5';grid.after(pane)}
 pane.hidden=!featureState.heat;
 if(pane.hidden)return;
 if(pane.width!==W||pane.height!==H){pane.width=W;pane.height=H}
 const ctx=pane.getContext('2d');ctx.clearRect(0,0,W,H);
 for(const p of inFrame(false).filter(p=>!p.aux&&p.delta>tol)){
  const [x,y]=position(p.x,p.y),r=Math.max(24,Math.min(86,S*.17));
  const g=ctx.createRadialGradient(x,y,0,x,y,r);g.addColorStop(0,`rgba(253,75,36,${Math.min(.65,.25+p.delta/100)})`);g.addColorStop(1,'rgba(248,93,29,0)');ctx.fillStyle=g;ctx.fillRect(x-r,y-r,2*r,2*r)
 }
}
document.addEventListener('click',e=>{
 const [a,k]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='tools5')return tools5();
 if(a==='cut5'){dlg.close();orbitUI.flip(true,true);return}
 if(a!=='feature')return;
 if(k!=='CSV'&&k!=='GeoJSON')Tools87.leave();
 if(k==='nearest67')return Routes67.open(true);
 if(k==='center33')return Center33.scans();
 if(k==='add33')return Center33.form('new');
 if(k==='reports33')return Center33.reports();
 if(k==='trust33')return Center33.trust();
 if(k==='malls30')return Malls30.show();
 if(k==='turkey20')return Turkey20.open(null,'');
 if(k==='photos28')return gallery28();
 if(k==='radar')return radar12.show();
 if(k==='vision10')return inspection10.show('ist');
 if(k==='leader')return showBoard8();
 if(k==='export')return showReport8();
 if(k==='compass')return compass7(true);
 if(['history','lab','proof'].includes(k))return openInfo7(k);
 if(k==='totals')return openModal('compare');
 if(k==='compare')return compare6();
 if(k==='CSV'||k==='GeoJSON')return areaExport(k);
 dlg.close();
 if(k in featureState){
  featureState[k]=!featureState[k];map.classList.toggle('sat5',featureState.satellite);
  if(orbitUI.active)orbitUI.flip(false);
  if(k==='heat'&&featureState.heat)toast(T('Turuncu alanlar toleransı aşan bina eksenlerini gösterir.','Orange marks building axes beyond tolerance.'));
  paint();return
 }
 if(k==='geo')return Location76.mapRequest();
 const p=selectedPlace();
 const params=new URLSearchParams({tool:k,lat:p.lat.toFixed(6),lon:p.lng.toFixed(6),lang:T('tr','en'),tol});
 location.assign('tools/?'+params)
});
async function gallery28(){
 hideMenus();modal='photos28';dlg.classList.remove('review');
 dlg.innerHTML=`<div class="dialogbody gallery28"><div class="row"><h2>${T('İç ve dış görseller','Interior & exterior')}</h2>${ib('close','x',T('Kapat','Close'))}</div><div id="shelf28" aria-live="polite">${T('Görseller alınıyor…','Loading images…')}</div></div>`;
 if(!dlg.open)dlg.showModal();
 dlg.scrollTop=0;
 const host=$('#shelf28');
 try{
  const offline=true,db=await (await fetch('photos29.json')).json();
  const data=db.data.map(m=>{
   const valid=k=>m[k].filter(o=>o.key===m.key&&o.kind===k&&Discovery12.safe(o));
   return {...m,interior:valid('interior'),exterior:valid('exterior')}
  });
  if(typeof Photos54!=='undefined'){
   try{
    const seed=await Photos54.snapshot();
    const joined=Photos54.combine({data},seed);Photos54.remember(joined);
    data.splice(0,data.length,...joined)
   }catch{}
  }
  const partial=!!db.partial;
  const stats=k=>data.filter(m=>m[k].length).length;
  const pairs=data.filter(m=>m.interior.length&&m.exterior.length);
  const label=k=>k==='interior'?T('İç mekan','Interior'):T('Dış cephe','Exterior');
  const card=(m,k)=>{
   const images=m[k];
   if(!images.length)return `<div><b>${label(k)}</b><span>${m.failed?T('Tarama eksik','Incomplete scan'):T('Aday bulunamadı','No candidate')}</span></div>`;
   return `<div><b>${label(k)} · ${images.length}</b>`+images.map((o,i)=>`<a href="${esc(o.url)}" target="_blank" rel="noopener noreferrer" title="${esc(o.title)}">${i===0?`<img src="${esc(o.img)}" loading="lazy" decoding="async" referrerpolicy="no-referrer" alt="${esc(o.title)}">`:''}${esc(o.by)} · ${esc(o.license)} ↗</a>`).join('')+'</div>'
  };
  host.innerHTML=`<p>Wikimedia Commons · ${data.length} ${T('cami','mosques')} · ${esc(db.date)} · ${offline?T('Kayıtlı kopya','Snapshot'):T('Tarama günlüğü','Scan log')}</p>
  <div class="counts28">${[[stats('interior'),label('interior')],[stats('exterior'),label('exterior')],[pairs.length,T('Her ikisi','Both')]].map(([v,k])=>`<div><strong>${v}</strong>${k}</div>`).join('')}</div>
  <p>${T('Görseller inceleme bekliyor. Kıble ve saf ölçümleri bu adaylardan etkilenmez.','Pending review. These candidates do not affect bearings.')}</p>
  ${typeof Photos54==='undefined'?'':'<button class="act33" data-a="v33:photos54">'+Photos54.title()+' ↗</button>'}
  <input id="lookup29" type="search" aria-label="${T('Görsellerde ara','Find photos')}" placeholder="${T('Cami veya şehir ara','Mosque or city')}">
  ${partial?'<p>'+T('Son taramada bazı kaynaklara ulaşılamadı.','Some sources were unavailable during the last scan.')+'</p>':''}
  <div class="filters32" role="group" aria-label="${T('Görsel kapsamı','Image coverage')}">${[T('Tümü','All'),T('İkisi de','Both'),T('Tek tür','One type'),T('Eksik tarama','Partial scan')].map((title,i)=>`<button type="button" aria-pressed="${i===0}">${title}</button>`).join('')}</div>
  <div id="list29"></div><button class="more32" hidden>${T('Devamını göster','Show more')}</button>`;
  const list=host.querySelector('#list29'),input=host.querySelector('input');
  const both=new Set(pairs),ordered=[...pairs,...data.filter(m=>!both.has(m))];
  const filters=[...host.querySelectorAll('.filters32 button')],more=host.querySelector('.more32');
  let mode=0,limit=20;
  const render=()=>{
   const q=normalize6(input.value),subset=ordered.filter(m=>(!mode||(mode===1?both.has(m):mode===2?!!m.interior.length!==!!m.exterior.length:!!m.failed))&&(!q||normalize6(m.city+' '+m.name).includes(q)));
   more.hidden=subset.length<=limit;
   list.innerHTML=subset.length?`${subset.slice(0,limit).map((m,i)=>`<details ${i?'':'open'}><summary>${esc(m.name)}<small>${esc(m.city)}${m.failed?T(' · Kısmi tarama',' · Partial scan'):''}</small></summary><div class="pair28">${card(m,'interior')+card(m,'exterior')}</div></details>`).join('')}`:T('Eşleşme yok','No matches')
  };
  filters.forEach((button,i)=>button.onclick=()=>{
   mode=i;filters.forEach((b,j)=>b.setAttribute('aria-pressed',String(i===j)));limit=20;render()
  });
  input.oninput=()=>{limit=20;render()};
  more.onclick=()=>{
   const open=[...list.querySelectorAll('details')].map(d=>d.open),first=limit;
   limit+=20;render();
   const rows=list.querySelectorAll('details');
   open.forEach((v,i)=>{rows[i].open=v});
   rows[first]?.querySelector('summary').focus({preventScroll:true})
  };
  render()
 }catch{host.textContent=T('Tarama verileri yüklenemedi.','Scan data unavailable.')}
}
async function readPhotos54(){return {...await (await fetch('photos29.json')).json(),offline:true}}
const Tools87=(()=>{
 const copy={
  province:['İller','Provinces','Provinzen','Provinces','省份','省份','주'],
  country:['Ülkeler','Countries','Länder','Pays','国家','國家','국가'],
  city:['Dünya şehirleri','World cities','Städte','Villes','城市','城市','세계 도시'],
  total:['Toplam kayıt','Total records','Einträge','Total','总记录','總記錄','전체 기록'],
  m:['Cami','Mosques','Moscheen','Mosquées','清真寺','清真寺','모스크'],
  r:['Mescit','Prayer rooms','Gebetsräume','Salles de prière','祈祷室','祈禱室','기도실'],
  gps:['İlimi bul','Locate me','Mein Standort','Me localiser','定位','定位','내 위치'],
  compare:['İlleri karşılaştır','Compare provinces','Provinzen vergleichen','Comparer les provinces','比较省份','比較省份','주 비교'],
  list:['Ülke envanteri','Country inventory','Länderverzeichnis','Pays et territoires','国家名录','國家名錄','국가 목록'],
  tr:['Türkiye envanteri','Türkiye inventory','Türkei','Turquie','土耳其','土耳其','튀르키예'],
  more:['Diğer araçlar','More tools','Weitere Tools','Autres outils','更多工具','更多工具','도구 더보기'],
  rate:['100 bin kişide','Per 100k people','Je 100.000','Pour 100 000 hab.','每10万人','每10萬人','10만 명당'],
  pop:['Nüfus','Population','Bevölkerung','Population','人口','人口','인구'],
  search:['Ara','Search','Suche','Rechercher','搜索','搜尋','검색'],
  map:['Harita merkezi','Map center','Kartenmitte','Centre de la carte','地图中心','地圖中心','지도 중심'],
  detail:['Kaynaklar ve ayrıntılı analiz','Sources & detailed analysis','Quellen und Analyse','Sources et analyse','来源和分析','來源與分析','자료 및 분석'],
  source:['Konumum','My location','Mein Standort','Ma position','我的位置','我的位置','내 위치']
 };
 const tr=k=>copy[k][['tr','en','de','fr','zh-Hans','zh-Hant','ko'].indexOf(Locale52.current)]||copy[k][1];
 const fmt=n=>Number.isFinite(n)?n.toLocaleString(Locale52.current,{maximumFractionDigits:2}):'—';
 const btn=(key,body,cls='')=>el('hub87:'+key,body,cls);


 const provinces=()=>Totals19.entries('provinces');
 const countNote=()=>T('16 Kasım 2026 · Diyanet cami listesi','16 Nov 2026 · Diyanet mosque list');
 function summary(id){
  const o=Totals19.registry137(id||'TR');
  if(!o)return '';
  return '<div class="counts87"><div><small>'+countNote()+'</small><strong>'+fmt(o.total)+'</strong></div></div>'
 }
 function breakdown137(id){
  const o=Totals19.registry137(id),a=o.refs[1],extra=a.total-o.total;
  const pair=(title,n)=>'<div class="line137"><span>'+title+'</span><b>'+fmt(n)+'</b></div>';
  return '<section class="split137"><h3>'+T('Qible sınıflandırması','Qible classification')+'</h3>'+
   pair(T('Cami olarak sınıflandırılan','Classified as mosques'),a.m)+pair(T('Mescit olarak sınıflandırılan','Classified as prayer rooms'),a.r)+
   pair(T('Envanter toplamı','Inventory total'),a.total)+
   '<p>'+T('Ad ve işletme bilgilerine göre ayrım.','Based on names and venue data.')+' '+(extra?fmt(o.total)+' + '+fmt(extra)+T(' ek mescit kaydı.',' extra prayer room entries.'):'')+'</p>'+
   '<details><summary>'+T('Harita kayıtları','Map records')+' · '+fmt(o.mapped)+'</summary>'+
   pair(T('Ham konum','Raw points'),o.rawMap)+pair(T('Birlikte sayılan ek kayıt','Grouped entries'),o.rawMap-o.mapped)+pair(T('Gruplama sonrası','After grouping'),o.mapped)+
   '<p>'+T('Konumlar liste toplamına eklenmez.','Map points are not added to the list.')+'</p></details></section>'
 }
 function inventory(id){
  return '<div class="nav87">'+btn('home',T('Araçlar','Tools'))+btn('provinces',tr('compare'))+btn('countries',tr('list'))+'</div><div class="tr87">'+summary(id)+'<p>'+countNote()+'</p></div>'
 }
 function inside(x,y,ring){
  let hit=false;
  for(let i=0,j=ring.length-1;i<ring.length;j=i++){
   const [a,b]=ring[i],[c,d]=ring[j];
   if((b>y)!==(d>y)&&x<(c-a)*(y-b)/(d-b)+a)hit=!hit
  }
  return hit
 }
 function province(p,outline){
  const x=p.lng*1e4,y=p.lat*1e4;
  for(const [name,polys] of Object.entries(outline))if(polys.some(([outer,...holes])=>inside(x,y,outer)&&!holes.some(r=>inside(x,y,r))))return name
 }
 const assets={};
 function load(key){
  return assets[key]??=fetch(key==='rank136'?'rank136.json':key==='global129'?'global129.json?v=129':key.endsWith('95')?key+'.json':key==='trCities'?'trCities88.json':key+'87.json',{signal:AbortSignal.timeout(9000)}).then(r=>{
   if(!r.ok)throw Error('Network');return r.json()
  }).catch(e=>{delete assets[key];throw e})
 }
 const center=()=>({lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180});
 function nearby(p,rows){
  let best=30000,item;
  for(const row of rows){
   if(Math.abs(row[2]-p.lat)>.3)continue;
   const d=metric6(p,{lat:row[2],lng:row[3]}).m;
   if(d<best){best=d;item=row}
  }
  return item
 }
 const labels={
  stats:['İstatistikler','Statistics','Statistik','Statistiques','统计','統計','통계'],
  vs:['Karşılaştır','Compare','Vergleichen','Comparer','比较','比較','비교'],
  layers:['Harita araçları','Map tools','Kartenwerkzeuge','Outils de carte','地图工具','地圖工具','지도 도구'],
  pro:['Gelişmiş araçlar','Advanced tools','Erweiterte Werkzeuge','Outils avancés','高级工具','進階工具','고급 도구'],
  back:['Geri','Back','Zurück','Retour','返回','返回','뒤로'],
  count:['Sayı','Count','Anzahl','Nombre','数量','數量','개수'],
  per:['Kayıt başına kişi','People per record','Menschen je Eintrag','Habitants par fiche','每条记录人口','每筆紀錄人口','기록당 인구'],
  add:['Yer ekle','Add place','Ort hinzufügen','Ajouter un lieu','添加地点','加入地點','장소 추가'],
  all:['Tümü','All','Alle','Tout','全部','全部','전체'],
  kinds:['Kayıt türü','Category','Kategorie','Catégorie','类型','類型','유형'],
  unit:['Ölçü','Measure','Maß','Mesure','指标','指標','단위']
 };
 Object.assign(copy,labels);
 const modes=['provinces','countries','cities'];
 const titleFor=k=>k==='cities'?T('Şehirler','Cities')+' · 5 km':tr(k==='countries'?'country':'province');
 const totalNote=()=>T('Qible sınıflandırması.','Qible classification.');
 const cityNote=()=>T('Şehir merkezinin 5 km çevresindeki OpenStreetMap kayıtları. Kapsam kısmi, aynı yer birden çok kez sayılabilir.','OpenStreetMap records within 5 km of each city center. Partial coverage, possibly including duplicates.');
 const metro=r=>({id:String(r[4]),name:r[0]+' · '+r[1],cc:r[1],total:r[5],kind:'city',by:'OpenStreetMap',y:r[2],x:r[3]});
 let seq=0,metros=[],scope='provinces',page='home',trail=[],area='',foreign=null,origin='',status='',pending=false;
 let choices={},sets={},last={},category='total',unit='count',editing=-1;
 const selectedScope=()=>foreign?'cities':area?'provinces':'countries';
 const leave=()=>{seq++;pending=false};
 dlg.addEventListener('close',()=>{if(!dlg.open)leave()});
 const tag=(s,cls='')=>'<span class="tag88 '+cls+'">'+esc(s)+'</span>';
 const activeBtn=(k,s,on)=>'<button type="button" data-a="hub87:'+k+'" aria-pressed="'+on+'">'+s+'</button>';
 function tabs(keys,cur,label,format,prefix=''){
  return '<div role="group" aria-label="'+esc(label)+'" class="toggle88">'+keys.map(k=>activeBtn(prefix+k,format(k),k===cur)).join('')+'</div>'
 }
 function show(title,html){
  modal='tools87';hideMenus();dlg.classList.remove('review','compare6');
  dlg.innerHTML='<div class="hub87 ui88"><header>'+(page==='home'?'':btn('back',tr('back'),'back87'))+'<h2>'+title+'</h2>'+ib('close','x',T('Kapat','Close'))+'</header>'+html+'</div>';
  if(!dlg.open)dlg.showModal();
  dlg.scrollTop=0
 }
 function navigate(next,s=scope){
  if(next!==page)trail.push({page,scope,scroll:dlg.scrollTop});
  page=next;scope=s;editing=-1;paintHub()
 }
 function back(){
  const prev=trail.pop()||{page:'home',scope:selectedScope()};
  page=prev.page;scope=prev.scope;editing=-1;paintHub();dlg.scrollTop=prev.scroll||0
 }
 function home(){
  const task=(key,i,t,d)=>btn(key,ic(i,21)+'<span>'+t+'<small>'+d+'</small></span>','line87');
  show(T('Araçlar','Tools'),'<section id="where87" aria-live="polite"></section><div class="tasks88">'+
   el('feature:nearest67',ic('route67',21)+'<span>'+Routes67.nearest()+'<small>'+T('Konumuma göre listele ve yol tarifi al','List by distance and get directions')+'</small></span>','line87')+
   Plus200.control()+UX120.link()+task('location','center',tr('source'),T('Haritada göster · Canlı kıble','Show on map · Live Qibla'))+
   task('stats','analysis',tr('stats'),T('İl, ülke ve şehir kayıtları','Provinces, countries and cities'))+
   task('rank','world',rankName(),T('Ülkeler, şehir merkezleri ve iller','Countries, city centers and provinces'))+
   task('world:old','world',globalName129(),T('En eski ve en büyük camiler','Oldest and largest mosques'))+
   task('vs','compare',tr('vs'),T('Sayı ve nüfusa oran','Counts and population ratios'))+
   Extend250.controls()+task('layers','layers',tr('layers'),T('Uydu, sapma ve AVM mescitleri','Satellite, deviations, mall prayer rooms'))+
   '</div>'+UX120.measure()+'<div class="shortcuts97">'+
    el('bookmarks',ic('bookmark',17)+T('Kaydedilenler','Saved'))+
    el('theme',ic(dark?'sun':'moon',17)+T('Tema','Theme'))+
    el('lang',ic('world',17)+T('Dil','Language'))+
    el('v33:guide',ic('help',17)+T('Yardım','Help'))+
   '</div>'+btn('pro',tr('pro'),'pro88'));
  locationBox()
 }
 function locationBox(){
  const box=dlg.querySelector('#where87');if(!box)return;
  const label=origin==='gps'?tr('source')+' · '+T('Cihaz','Device'):origin==='map'?tr('map'):T('Manuel seçim','Manual selection');
  const head=foreign?esc(foreign.name):area?esc(area):T('Türkiye geneli','All of Türkiye');
  box.innerHTML='<div class="loc87"><div><small>'+esc(origin?label:T('Bölge seçimi','Area'))+'</small>'+btn('choose',head+ic('down',16),'pick88')+'</div>'+
   btn('gps',ic('center',16)+(pending?Location76.locating():T('Konumumu bul','Locate me')),'gps87')+'</div>'+
   (foreign?'<div class="world87"><strong>'+fmt(foreign.total)+'</strong>'+T('Şehir merkezi · 5 km · Kısmi kayıt','City center · 5 km · Partial records')+'</div>':summary(area))+
   '<small>'+(esc(status)||(!foreign?T('Konum sayıları ayrı tutulur.','Location counts are separate.'):cityNote()))+'</small>';
  box.querySelector('.gps87').disabled=pending
 }
 async function cities(){
  if(!metros.length)metros=(await Promise.all([load('metros'),load('trCities')])).flat().map(metro);
  return metros
 }
 const prime=()=>{
  if(area)choices.provinces=area;
  const mode=selectedScope(),id=foreign?.id||area||'TR';
  if(sets[mode]&&sets[mode][0]!==id)sets[mode]=[id,...sets[mode].filter(x=>x!==id)].slice(0,sets[mode].length);
  if(foreign)choices.cities=foreign.id;
  choices.countries=foreign?.cc||'TR'
 };
 async function discover(source){
  const id=++seq;
  pending=true;status='';locationBox();
  try{
   const fix=source==='gps'?Location76.get()||await Location76.request():null;
   if(id!==seq)return;
   if(fix)Location76.save(fix);
   const p=fix||center();
   const name=p.lat>35.6&&p.lat<42.3&&p.lng>25.5&&p.lng<45?province(p,(await load('provinces')).outline):null;
   const row=name?null:nearby(p,await load('metros'));
   if(id!==seq)return;
   area=name||'';foreign=row?metro(row):null;origin=source;
   if(!name&&!row){origin='';status=T('Bölge belirlenemedi. Türkiye geneli gösteriliyor.','Area unavailable. Showing Türkiye.')}
   else if(row)status=T('Yakın şehir merkezine uzaklık ','Distance to nearby city center ')+range6(metric6(p,{lat:row[2],lng:row[3]}).m);
   last={};prime()
  }catch(e){
   if(id===seq)status=e?.code?Location76.error(e):T('Bölge yüklenemedi. Listeden seçebilirsin.','Area unavailable. Select manually.')
  }finally{
   if(id===seq){pending=false;locationBox()}
  }
 }
 function misc(){
  const loc=page==='location',map=page==='layers';
  const groups=loc?[[tr('source'),['geo','nearest67','compass']]]:map?
   [[tr('layers'),['satellite','heat','malls30','compare']],[T('Katkılar','Contributions'),['add33','reports33']]]:
   [[T('Analiz ve kanıt','Analysis & evidence'),['trust33','leader','history','lab','photos28','vision10']],
    [T('Veri denetimi','Data audit'),['center33','radar']],[T('Dışa aktar','Export'),['export','CSV','GeoJSON']]];
  const names={geo:T('Konumumu haritada göster','Show me on the map'),compass:T('Canlı kıble','Live Qibla'),compare:T('Çevrede kıble uyumu','Local Qibla alignment'),leader:T('Şehirlerde kıble uyumu','City Qibla alignment'),lab:T('Yön istatistikleri','Direction statistics')};
  const extra=entries87();
  const render=k=>{
   const [,i,a,b]=extra.find(e=>e[0]===k)||[k,'share',k,k];
   return el('feature:'+k,ic(i,19)+'<span>'+(names[k]||T(a,b))+(featureState[k]?' ✓':'')+'</span>','line87')
  };
  show(loc?tr('source'):map?tr('layers'):tr('pro'),(loc?'<section id="where87" aria-live="polite"></section>':'')+groups.filter(([,keys])=>keys.some(k=>extra.some(e=>e[0]===k))).map(([name,keys],i)=>
   '<div class="tasks88">'+(!i&&(loc||map)?'':'<h3>'+name+'</h3>')+keys.filter(k=>extra.some(e=>e[0]===k)||k==='CSV'||k==='GeoJSON').map(render).join('')+
   (!i&&map?btn('return',ic('mosque',19)+T('Seçili camiye dön','Recenter on selected mosque'),'line87'):'')+
   (!i&&loc?btn('map',ic('map',19)+tr('map'),'line87'):'')+
   (!i&&!map&&!loc?btn('tables',ic('analysis',19)+T('Kaynak tabloları ve CSV','Source tables and CSV'),'line87')+btn('raw',ic('map',19)+T('Türkiye harita kayıtlarını incele','Inspect Türkiye map records'),'line87'):'')+'</div>').join(''));
  if(loc)locationBox()
 }
 // Use one source per metric, never impute a split or add catalogues together.
 function record(o,k){
  if(o.atlas&&o[k]==null){
   const a=o.refs.find(r=>!r.held&&r[k]!=null);
   if(a)return {...o,...a,alternate:true,local:a.kind==='local',estimate:a.kind==='estimate'}
  }
  return o
 }
 function measure(o,k,u){
  const a=record(o,k),n=a[k];
  if(u==='pop')return a.pop??null;
  if(n==null||a.local&&u!=='count')return null;
  if(u==='rate')return a.pop?n*100000/a.pop:null;
  if(u==='per')return n&&a.pop?a.pop/n:null;
  return n
 }
 function pretty(o,k,u){
  const n=measure(o,k,u),a=record(o,k);
  if(n==null)return '—';
  const flag=u==='pop'?'':a.local?'≥ ':a.estimate?'≈ ':'';
  return flag+(n>0&&n<.01?'&lt; '+fmt(.01):fmt(n))
 }
 function comparable(rows,k,u){
  if(rows.length<2||rows.some(o=>measure(o,k,u)==null))return false;
  if(u==='pop')return true;
  const a=rows.map(o=>record(o,k));
  return a.every(o=>!o.local&&!o.estimate&&o.kind===a[0].kind&&o.by===a[0].by&&o.date===a[0].date)
 }
 const placesFor=()=>scope==='cities'?metros:scope==='provinces'?provinces():Totals19.entries('atlas');
 const title=()=>page==='vs'?tr('vs'):page==='manual'?T('Yer seç','Select a place'):tr('stats');
 const kinds=k=>k==='total'?tr('all'):tr(k);
 function coverage(o){
  if(o.kind==='inventory')return tag(T('Qible sınıflandırması','Qible classification'),'bank88');
  if(o.kind==='missing'||o.total==null&&o.m==null&&o.r==null)return tag(T('Veri bekleniyor','Awaiting data'));
  if(o.local)return tag(T('Yerel kayıt · Toplam bilinmiyor','Local record · Total unknown'),'partial88');
  if(o.kind==='city'||['directory','osm','missingRooms'].includes(o.kind))return tag(T('Kısmi veri','Partial data'),'partial88');
  return tag(Totals19.description(o)||T('Kaynak kaydı','Source record'),'partial88')
 }
 const src=o=>[o.by,o.date].filter(Boolean).join(' · ');
 const sourceLink=(url,title)=>/^https?:\/\//.test(url||'')?'<a href="'+esc(url)+'" target="_blank" rel="noreferrer">'+esc(title)+'</a>':esc(title);
 function info(o,k,u){
  const a=record(o,k);
  if(a[k]==null&&u!=='pop')return tag(T('Veri bekleniyor','Awaiting data'));
  if(u==='pop')return tag(tr('pop')+' · 2025','bank88');
  return coverage(a)+'<small>'+esc([a.alternate?T('Alternatif kaynak','Alternate source'):'',src(a)].filter(Boolean).join(' · '))+'</small>'
 }
 function details(rows,k,u){
  const body=rows.map(o=>{
   const a=record(o,k);
   const refs=(o.refs||[o]).filter(x=>!x.held);
   return '<section><h3>'+esc(o.name)+'</h3>'+
    (o.kind==='city'?'<p>'+cityNote()+'</p><p>'+o.y+', '+o.x+' · © OpenStreetMap contributors</p>':
    refs.map(r=>'<p>'+sourceLink(r.url,src(r))+' · '+esc(Totals19.description(r)||r.kind)+'<br>'+
     (r.kind==='list137'?tr('total')+' '+fmt(r.total):[tr('total')+' '+fmt(r.total),tr('m')+' '+fmt(r.m),tr('r')+' '+fmt(r.r)].join(' · '))+(r.scope?'<br>'+esc(T(...r.scope)):'')+'</p>').join('')+
    '<p>'+sourceLink(o.popUrl,tr('pop')+' · 2025')+' · '+fmt(o.pop)+'</p>'+
    ((u==='rate'||u==='per')&&measure(o,k,u)!=null?'<p>'+(u==='rate'?fmt(a[k])+' × '+fmt(100000)+' ÷ '+fmt(o.pop):fmt(o.pop)+' ÷ '+fmt(a[k]))+' = '+pretty(o,k,u)+'</p>':''))+'</section>'
  }).join('');
  return '<details class="sources88"><summary>'+tr('detail')+'</summary>'+body+'</details>'
 }
 const keyName=k=>k==='total'?tr('total'):tr(k);
 function searchText(o){
  return Places18.fold([o.name,o.id,scope==='countries'?en5.of(o.id)+' '+tr5.of(o.id)+' '+({US:'abd usa amerika',GB:'ingiltere uk',AE:'bae uae',TR:'turkey'}[o.id]||''):o.cc||''].join(' '))
 }
 const getById=(list,id)=>list.find(o=>o.id===id);
 function primary(list){
  return getById(list,choices[scope])||getById(list,scope==='countries'?'TR':scope==='cities'?foreign?.id||'745044':area||'İstanbul')||list[0]
 }
 function defaults(list){
  const first=primary(list),key=scope==='countries'?(first.id==='TR'?'DE':'TR'):scope==='cities'?(first.id==='2988507'?'745044':'2988507'):(first.id==='Ankara'?'İstanbul':'Ankara');
  const b=getById(list,key);
  return [first.id,(b&&b.id!==first.id?b:list.find(o=>o!==first)).id]
 }
 function pickButton(o,i=-2){
  return btn('pick:'+i,esc(o.name)+ic('down',16),'pick88')
 }
 const rankName=()=>T('Cami sıralaması','Mosque rankings');
 const mapName=()=>T('Haritadan seç','Select on map');
 const rankLink=()=>btn('rank',ic('analysis',18)+rankName(),'plain88');
 const cityLink=()=>btn('pair95',ic('compare',18)+T('İstanbul ve Paris’i karşılaştır','Compare Istanbul and Paris'),'plain88');
 let centers95,rankState95=null;
 function map95(list,exclude){
  const host=dlg.querySelector('.map95');
  if(!host)return;
  const names=new Map(list.filter(o=>!exclude.includes(o.id)).map(o=>[o.id,o.name]));
  const active=page==='vs'?sets[scope][editing]:primary(list).id;
  load('countries95').then(paths=>{
   if(!host.isConnected)return;
   const svg=Object.entries(paths).map(([code,d])=>{
    const name=names.get(code);
    return '<path d="'+esc(d)+'" '+(name?'data-a="hub87:set:'+code+'" role="button" aria-label="'+esc(name)+'" aria-pressed="'+(code===active)+'"':'')+'><title>'+esc(name||'')+'</title></path>'
   }).join('');
   host.innerHTML='<div class="zoom95"><b>'+mapName()+'</b><button type="button" aria-label="'+T('Uzaklaştır','Zoom out')+'">−</button><button type="button" aria-label="'+T('Yakınlaştır','Zoom in')+'">+</button></div>'+
    '<div class="globe95"><svg viewBox="0 0 1800 730" fill-rule="evenodd" aria-label="'+mapName()+'">'+svg+'</svg></div>'+
    '<small>Natural Earth · '+T('Küçük ülkeler için yakınlaştır veya listeden seç.','Zoom in or use the list for small countries.')+'</small>';
   const box=host.querySelector('.globe95'),world=box.firstElementChild,buttons=host.querySelectorAll('button');
   let zoom=1;
   buttons[0].disabled=true;
   buttons.forEach((b,i)=>b.onclick=()=>{
    const x=(box.scrollLeft+box.clientWidth/2)/box.scrollWidth,y=(box.scrollTop+box.clientHeight/2)/box.scrollHeight;
    zoom*=i?2:.5;world.style.width=zoom*100+'%';
    box.scrollLeft=x*box.scrollWidth-box.clientWidth/2;box.scrollTop=y*box.scrollHeight-box.clientHeight/2;
    buttons[0].disabled=zoom===1;buttons[1].disabled=zoom===8
   });
   // Desktop drag pans a zoomed map without selecting the country on release.
   let drag=null,moved=false;
   box.onpointerdown=e=>{
    moved=false;
    if(e.pointerType==='mouse'&&zoom>1&&e.button===0)drag={x:e.clientX,y:e.clientY,l:box.scrollLeft,t:box.scrollTop}
   };
   box.onpointermove=e=>{
    if(!drag||!e.buttons)return;
    const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
    if(!moved&&Math.hypot(dx,dy)<5)return;
    if(!moved)box.setPointerCapture(e.pointerId);
    moved=true;box.scrollLeft=drag.l-dx;box.scrollTop=drag.t-dy
   };
   box.onpointerup=box.onpointercancel=()=>{drag=null};
   box.addEventListener('click',e=>{if(moved)e.stopPropagation()},true);
   const label=host.querySelector('b');
   world.onpointerover=e=>{label.textContent=e.target.getAttribute('aria-label')||mapName()};
   world.onpointerleave=()=>{label.textContent=mapName()}
  }).catch(()=>{if(host.isConnected)host.textContent=T('Harita yüklenemedi. Listeden seçebilirsin.','Map unavailable. Use the list.')})
 }
 // Worldwide lists are independent of the selected country and of count rankings.
 const globalName129=()=>T('Dünya camileri','World mosques');
 const mode129=m=>({
  old:T('En eskiler','Oldest'),area:T('En büyükler','Largest'),
  foot:T('Bina izi','Footprint'),total:T('Cami alanı','Mosque area'),site:T('Yerleşke','Grounds'),hall:T('Ana salon','Main hall')
 })[m];
 function entry129(){
  return '<section class="entry129"><strong>'+ic('world',17)+globalName129()+'</strong><div>'+
   ['old','total'].map(m=>btn('world:'+m,mode129(m==='old'?'old':'area')+ic('next',14))).join('')+'</div></section>'
 }
 let country136='',province136='',auto136=false;
 function map136(r){
  const [cc,,lat,lng,key]=r.geo,type=({w:'way',r:'relation',n:'node',e:'eren',p:'point'})[key[0]];
  const n=r.name[Locale52.current==='tr'?0:1],id=Number(key.slice(1));
  const obj={type,id,n,cc,lat,lng,d:r.location[Locale52.current==='tr'?0:1].split(',')[0]};
  if(type==='point'){
   if(r.name[0]==='Buhara İlk Cuma Camii')obj.n+=' · '+T('Yaklaşık bölge','Approximate area');
  }else if(type!=='eren')obj.tags={name:n,amenity:'place_of_worship',religion:'muslim'};
  if(orbitUI.active)orbitUI.flip(false);
  const j=cc==='TR'?Turkey20.number(obj):null;
  if(j!=null&&metric6(Turkey20.preview(j),obj).m<100)return Turkey20.pick(j);
  const i=add5(obj);
  if(i<0)return toast(T('Konum açılamadı','Location unavailable'));
  if(type==='point')places[i].zoom130=r.name[0]==='Buhara İlk Cuma Camii' ? .35 : 1.8;
  if(cc==='TR')Turkey20.start();
  moveTo(i)
 }
 let measure129='old',traditional129=false,query129='';
 function ranking129(){
  const attempt=++seq,metric=measure129,old=metric==='old';
  if(!assets.global129)show(globalName129(),'<p role="status">'+T('Yükleniyor…','Loading…')+'</p>');
  Promise.all([load('global129'),load('rank136')]).then(([data,extra])=>{
   if(attempt!==seq||!dlg.open||page!=='world')return;
   const loc=a=>a[Locale52.current==='tr'?0:1];
   const trMode=Locale52.current==='tr',geo=r=>r.geo||extra.locations[r.name[0]];
   const all=Object.values(data).flat().concat(extra.total,extra.started);
   const region=r=>geo(r)[1]||loc(r.location).split(',')[0];
   const sorted=values=>[...new Set(values)].sort((a,b)=>a.localeCompare(b,Locale52.current));
   const countryLabel=cc=>cc==='TR'?T('Türkiye','Türkiye'):(trMode?tr5:en5).of(cc);
   const countries=sorted(all.map(r=>geo(r)[0])).sort((a,b)=>countryLabel(a).localeCompare(countryLabel(b),Locale52.current));
   const regions=country136==='TR'?sorted(extra.foot.map(x=>x[2][1])):sorted(all.filter(r=>geo(r)[0]===country136).map(region));
   const options=(values,current,first,label)=>'<option value="">'+esc(first)+'</option>'+values.map(x=>'<option value="'+esc(x)+'"'+(x===current?' selected':'')+'>'+esc(label(x))+'</option>').join('');
   const filter136='<div class="filters136"><select aria-label="'+T('Ülke','Country')+'">'+options(countries,country136,T('Dünya geneli','Worldwide'),countryLabel)+'</select>'+
    '<select aria-label="'+T('İl veya şehir','Province or city')+'">'+options(country136?regions:sorted(extra.foot.map(x=>x[2][1])),province136,country136&&country136!=='TR'?T('Tüm şehirler','All cities'):country136?T('Tüm iller','All provinces'):T('İl seç (Türkiye)','Province (Türkiye)'),x=>x)+'</select></div>';
   const within=r=>(!country136||geo(r)[0]===country136)&&(!province136||region(r)===province136);
   if(auto136){
    auto136=false;
    if(metric==='total'&&country136==='TR'&&!data.total.concat(extra.total).some(within)){
     measure129='foot';return ranking129()
    }
   }
   const footprint=metric==='foot';
   const subset=footprint?extra.foot.filter(x=>!province136||x[2][1]===province136).map(([value,n,g,town])=>{
    const k=g[4],location=town+', '+g[1];
    return {value,name:[n,n],location:[location,location],geo:g,flag:'approx',source:'https://www.openstreetmap.org/'+(k[0]==='w'?'way/':'relation/')+k.slice(1),
     note:['Dış sınırdan tahmin. İç avlular dahil olabilir. © OpenStreetMap katkıcıları · ODbL','Exterior footprint estimate. May include courtyards. © OpenStreetMap contributors · ODbL']}
   }):data[metric].concat(old?extra.started:metric==='total'?extra.total:[]);
   const note={
    foot:T('Her ilden en fazla 20 büyük bina izi. Dış sınır tahminine avlular dahil olabilir. Katlar toplanmaz. © OpenStreetMap · ODbL','Up to 20 large footprints per province. Exterior estimates may include courtyards. Floors excluded. © OpenStreetMap · ODbL'),
    old:T('İlk kuruluş veya inşa yılı. Bazı yapılar sonradan camiye çevrildi.','Known founding or construction start. Today’s structure may be newer.'),
    total:T('Kat ve avlu kapsamı kaynağa göre değişir.','Floors and courts vary by source. Choose grounds or main hall to compare like areas.'),
    site:T('Açık alanlar ve yan yapılarla birlikte yerleşkenin arazi büyüklüğü.','Land occupied by the complex, including open spaces and ancillary buildings.'),
    hall:T('Ana ibadet mekânının alanı. Diğer salonlar ve avlular hariç.','Area of the main prayer space, excluding other halls and courtyards.')
   }[metric];
   const compare=old?1:-1;
   const rows=subset.filter(within).filter(r=>traditional129||r.flag!=='tradition').slice().sort((a,b)=>compare*(a.value-b.value));
   let place=0;
   const ranked=rows.map((r,i)=>{
    if(!i||rows[i-1].value!==r.value)place=i+1;
    return {...r,place,geo:geo(r)}
   });
   const unit=old?T('Yıl (MS)','Year (CE)'):'m²';
   const more=T('Ölçüt ve kapsam','Method and coverage');
   const qualifier=r=>r.flag==='tradition'?T('Rivayet','Tradition'):r.flag==='lower'?T('Alt sınır','Lower bound'):r.flag==='approx'?T('Yaklaşık','Approximate'):'';
   const scopeLabel=r=>r.scope==='closed'?T('Kapalı alan','Enclosed'):r.scope==='mixed'?T('Katlar ve avlular','Floors and courts'):r.scope==='reported'?T('Bildirilen alan','Reported area'):'';
   const source=r=>{
    const u=new URL(r.source);
    const host=u.hostname.replace(/^www\./,'');
    return '<p>'+esc(loc(r.note))+'</p>'+link(u.href,esc(T('Kaynak','Source')+' · '+host)+' ↗','source129')
   };
   const undated=data.undated.filter(within);
   const unranked=old&&undated.length?'<details class="method129 undated129"><summary>'+T('Tarihi kesin olmayan camiler','Undated mosques')+'</summary>'+
    undated.map((r,i)=>'<button class="undated136" data-undated="'+i+'">'+ic('location',16)+esc(loc(r.name))+'</button>'+source(r)).join('')+'</details>':'';
   const caption=old?T('Kuruluş veya inşa','Foundation or construction'):mode129(metric);
   show(globalName129(),'<div class="global129">'+tabs(['old','area'],old?'old':'area',globalName129(),mode129,'world:')+
    (old?'':tabs(country136==='TR'?['total','site','hall','foot']:['total','site','hall'],metric,tr('unit'),mode129,'world:'))+
    filter136+'<div class="intro129"><b>'+caption+' · '+unit+'</b><p>'+note+'</p></div>'+
    (old?'<label class="trad129"><input type="checkbox" '+(traditional129?'checked':'')+'>'+T('Rivayete dayalı tarihleri ekle','Include traditional dates')+'</label>':'')+
    '<div class="find88 download95"><label>'+ic('search',19)+'<input type="search" autocomplete="off" aria-label="'+tr('search')+'" placeholder="'+T('Cami veya yer ara','Mosque or place')+'"></label>'+
    '<button type="button" aria-label="'+T('Görünen listeyi CSV indir','Download visible rows as CSV')+'">CSV</button></div>'+
    '<div class="coverage129"><small role="status"></small><span>'+T('Adına dokun → Harita','Tap name → Map')+'</span></div>'+
    '<section class="list129"></section>'+unranked+
    '<details class="method129"><summary>'+more+'</summary><p>'+T('Bu liste dünya genelinden kaynaklı örnekler içerir. Eksiksiz bir dünya envanteri değildir. Eşit değerler aynı sırayı paylaşır. Arama sıraları değiştirmez.','This selection is not a complete world inventory. Ties share a rank. Searching preserves ranks.')+'</p><p>'+
    (old?T('Tarih aralıklarında başlangıç yılı kullanıldı. Tarihî kalıntılar ve sonradan başka amaçla kullanılan yapılar da dahildir.','For date ranges the earliest year is used. Ruins and converted buildings are included.'):
     T('Yalnız seçilen ölçü için verisi bulunan camiler gösterilir. 1 hektar 10.000 m² eder. Alanlar toplanmaz. Ölçüm kaynağı için sağdaki oku aç.','Only mosques with a published figure for the selected measure appear. One hectare equals 10,000 m². Measures are never added together. Open the arrow to see each source.'))+
    '</p><p>'+T('≈ yaklaşık değer · &gt; bildirilen alt sınır','≈ approximate · &gt; reported lower bound')+'</p></details></div>');
   const box=dlg.querySelector('.global129'),input=box.querySelector('input[type=search]'),download=box.querySelector('.download95 button');
   const list=box.querySelector('.list129'),status=box.querySelector('[role=status]');
   const [country,province]=box.querySelectorAll('.filters136 select');
   function change136(){
    query129='';
    if(country136!=='TR'&&measure129==='foot')measure129='total';
    if(country136==='TR'&&measure129==='total'&&!data.total.concat(extra.total).some(within))measure129='foot';
    ranking129()
   }
   country.onchange=()=>{country136=country.value;province136='';change136()};
   province.onchange=()=>{province136=province.value;if(!country136&&province136)country136='TR';change136()};
   box.querySelectorAll('[data-undated]').forEach(b=>b.onclick=()=>{const r=undated[+b.dataset.undated];map136({...r,geo:geo(r)})});
   input.value=query129;
   let filtered=[];
   function render(){
    query129=input.value;
    const terms=Places18.fold(query129).split(/\s+/).filter(Boolean);
    filtered=ranked.filter(r=>terms.every(t=>Places18.fold([...r.name,...r.location].join(' ')).includes(t)));
    const other=box.querySelector('.undated129');
    if(other){
     other.open=!!terms.length&&undated.some(r=>terms.every(t=>Places18.fold([...r.name,...r.location].join(' ')).includes(t)));
    }
    download.disabled=!filtered.length;
    status.textContent=(filtered.length===ranked.length?'':filtered.length+' / ')+ranked.length+' '+T('cami · seçki','mosques · selection');
    let limit=40;
    const rowHTML=(r,i)=>{
     const val=(r.flag==='lower'?'&gt;':r.flag==='approx'||r.flag==='tradition'?'≈':'')+(old?r.value:fmt(r.value));
     const label=esc(loc(r.name)),where=esc(loc(r.location));
     return '<article class="row136"><button type="button" class="map136" data-map136="'+i+'" title="'+T('Haritada göster','Show on map')+'" aria-label="'+label+' · '+where+' · '+val+(old?'':' m²')+' · '+T('Haritada göster','Show on map')+'"><i>'+r.place+'</i><span><strong>'+label+'</strong><small>'+where+'</small>'+
      (r.flag==='tradition'?'<em>'+qualifier(r)+'</em>':'')+'</span><b>'+val+(old?'':'<small>m²</small>')+'</b></button>'+
      '<details><summary aria-label="'+label+' · '+T('Kaynak ve kapsam','Source and scope')+'">'+ic('down',16)+'</summary><div>'+(r.scope?'<em>'+scopeLabel(r)+'</em>':'')+source(r)+'</div></details></article>'
    };
    list.innerHTML=filtered.slice(0,limit).map(rowHTML).join('')||'<p>'+(other?.open?T('Tarihi sıralanamayan kayıtlar aşağıda.','See the undated entries below.'):terms.length?T('Eşleşme yok. Başka bir ad veya şehir dene.','No matches. Try another name or city.'):T('Bu seçim için kaynaklı veri yok. Başka bir ölçüt veya bölge seç.','No documented entries. Try another measure or region.'))+'</p>';
    list.onclick=e=>{
     const b=e.target.closest('[data-map136]');
     if(b)return map136(filtered[+b.dataset.map136]);
     if(e.target.closest('.more136')){
      const more=list.querySelector('.more136');
      more.insertAdjacentHTML('beforebegin',filtered.slice(limit,limit+40).map((r,i)=>rowHTML(r,limit+i)).join(''));
      limit+=40;if(limit>=filtered.length)more.remove()
     }
    };
    if(filtered.length>limit)list.insertAdjacentHTML('beforeend','<button class="more136">'+T('Daha fazla göster','Show more')+'</button>')
   }
   input.oninput=render;render();
   download.onclick=()=>csv8('qible-world-'+metric,[[T('Sıra','Rank'),T('Cami','Mosque'),T('Yer','Place'),caption+' ('+unit+')',T('Nitelik','Qualifier'),T('Kapsam','Scope'),'URL'],...filtered.map(r=>[r.place,loc(r.name),loc(r.location),r.value,[qualifier(r),scopeLabel(r)].filter(Boolean).join(' · '),loc(r.note),r.source])]);
   if(old)box.querySelector('.trad129 input').onchange=e=>{traditional129=e.target.checked;ranking129()};
  }).catch(()=>{
   if(attempt===seq&&dlg.open&&page==='world')show(globalName129(),btn('world:'+metric,T('Tekrar dene','Retry'),'plain88'))
  })
 }
 function ranking95(list){
  const city=scope==='cities',country=scope==='countries',k=city?'total':'m';
  const caption=city?T('Şehir merkezleri · 5 km','City centers · 5 km'):T('Cami sayısı','Mosque count');
  const note=city?cityNote()+' '+T('Yalnız seçili idari merkezler. Şehir toplamı değildir.','Selected administrative centers only. Not citywide totals.'):
   country?T('Kaynak ve yıl değişir. Türkiye için mescit adlarını da içeren Diyanet listesi kullanılır. Kısmi veriler ve tahminler işaretlidir.','Sources and years vary. Türkiye’s Diyanet list includes some prayer rooms. Partial counts and estimates are marked.'):
   countNote()+' · '+T('Adında mescit geçen kayıtlar dahil.','Includes entries named prayer rooms.');
  const prior=rankState95?.scope===scope?rankState95:null;
  const restricted=country&&!!prior?.restricted;
  const partial=a=>['osm','directory','missingRooms'].includes(a.kind);
  const rows=list.filter(o=>!restricted||!partial(record(o,k))&&!record(o,k).estimate).filter(o=>city?centers95.has(o.id)&&Number.isFinite(o.total):Number.isFinite(record(o,k).m)&&!record(o,k).local)
   .sort((a,b)=>measure(b,k,'count')-measure(a,k,'count')||a.name.localeCompare(b.name,Locale52.current));
  let rank=0;
  const data=rows.map((o,i)=>{
   const n=measure(o,k,'count');
   if(!i||n!==measure(rows[i-1],k,'count'))rank=i+1;
   return {o,n,rank,text:searchText(o)}
  });
  show(rankName(),tabs(modes,scope,tr('stats'),titleFor)+entry129()+'<h3>'+fmt(rows.length)+' '+(city?T('şehir merkezi · 5 km','city centers · 5 km'):country?T('ülke ve bölge','countries and regions'):T('il','provinces'))+'</h3><p class="hint88">'+note+'</p>'+
   (country?'<label class="strict95"><input type="checkbox" '+(restricted?'checked':'')+'>'+T('Kısmi kayıtları ve tahminleri gizle','Hide partial counts and estimates')+'</label>':'')+
   '<div class="find88 download95"><label>'+ic('search',19)+'<input type="search" aria-label="'+tr('search')+'" placeholder="'+titleFor(scope)+'"></label><button type="button" aria-label="'+T('Tüm sıralamayı CSV olarak indir','Download complete ranking as CSV')+'">CSV ↓</button></div><div class="rank95"></div>'+
   (city?'<small>© OpenStreetMap contributors · <a href="https://www.geonames.org/" target="_blank" rel="noreferrer">GeoNames</a> · CC BY 4.0</small>':''));
  const input=dlg.querySelector('.find88 input'),out=dlg.querySelector('.rank95');
  dlg.querySelector('.download95 button').onclick=()=>{
   const rows=data.map(({rank,o,n})=>{
    const a=record(o,k);
    return [rank,o.name,o.id,n,city?cityNote():a.kind==='register'?T('Kayıttaki camiler','Registered mosques'):Totals19.description(a),a.by,a.date,a.url,o.y,o.x]
   });
   csv8('qible-'+scope+'-95',[[T('Sıra','Rank'),T('Yer','Place'),'ID',caption,T('Kapsam','Coverage'),T('Kaynak','Source'),T('Tarih','Date'),'URL',T('Enlem','Latitude'),T('Boylam','Longitude')],...rows])
  };
  if(country)dlg.querySelector('.strict95 input').onchange=e=>{
   rankState95={scope,restricted:e.target.checked,query:input.value};ranking95(list)
  };
  let limit=prior?.limit||30;
  input.value=prior?.query||'';
  function render(){
   rankState95={scope,limit,restricted,query:input.value};
   const q=Places18.fold(input.value),matches=q?data.filter(r=>r.text.includes(q)):data;
   out.innerHTML=matches.slice(0,limit).map(({o,n,rank})=>{
    const a=record(o,k),label=country?[a.by,a.date,a.estimate?T('Tahmin','Estimate'):partial(a)?T('Kısmi','Partial'):''].filter(Boolean).join(' · '):'';
    return btn('rankrow:'+o.id,'<i>'+fmt(rank)+'</i><span>'+esc(o.name)+(label?'<small>'+esc(label)+'</small>':'')+
     '<em style="width:'+100*n/(data[0].n||1)+'%"></em></span><b>'+pretty(o,k,'count')+'</b>'+ic('next',14),'rankrow95')
   }).join('')+(matches.length>limit?btn('more',T('Daha fazla göster','Show more'),'plain88'):'')||'<p>'+T('Sonuç bulunamadı','No matches')+'</p>';
   const more=out.querySelector('[data-a="hub87:more"]');
   if(more)more.onclick=()=>{limit+=30;render()}
  }
  input.oninput=()=>{limit=30;render()};render()
 }
 function picker(list){
  show(T('Yer seç','Select a place'),(page==='manual'?tabs(['provinces','cities'],scope,tr('stats'),titleFor):'')+(scope==='countries'?'<div class="map95"></div>':'')+'<div class="find88"><label>'+ic('search',20)+'<input type="search" autocomplete="off" aria-label="'+tr('search')+'" placeholder="'+titleFor(scope)+'"></label><div class="options87"></div></div>');
  const input=dlg.querySelector('.find88 input'),out=dlg.querySelector('.options87');
  const collator=new Intl.Collator(Locale52.current);
  const ordered=list.map(o=>[o,searchText(o)]).sort(([a],[b])=>collator.compare(a.name,b.name));
  const exclude=page==='vs'?sets[scope].filter((_,i)=>i!==editing):[];
  let matches=[],limit=80;
  function render(){
   const q=Places18.fold(input.value);
   matches=ordered.filter(([o,s])=>!exclude.includes(o.id)&&s.includes(q));
   if(q){
    const priority=s=>s.split(' · ')[0]===q?2:s.startsWith(q)?1:0;
    matches.sort(([a],[b])=>priority(Places18.fold(b.name.split(' · ')[0]))-priority(Places18.fold(a.name.split(' · ')[0])))
   }
   out.innerHTML=matches.slice(0,limit).map(([o])=>btn('set:'+o.id,'<span>'+esc(o.name)+'</span>'+ic('plus',16))).join('')+
    (matches.length>limit?btn('more',T('Daha fazla göster','Show more')):'')||'<p>'+T('Sonuç bulunamadı','No matches')+'</p>';
   const more=out.querySelector('[data-a="hub87:more"]');
   if(more)more.onclick=()=>{limit+=80;render()}
  }
  input.oninput=()=>{limit=80;render()};
  input.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing){e.preventDefault();out.querySelector('button')?.click()}};
  render();
  if(scope==='countries')map95(list,exclude);else input.focus()
 }
 function overview(o){
  const city=scope==='cities';
  const split=!city&&['m','r'].some(k=>record(o,k).alternate);
  const metrics=city?['total']:['total','m','r'];
  if(o.kind==='list137')return '<section class="card88">'+pickButton(o)+summary(o.id)+'</section>'+
   '<p class="hint88">'+esc(T(...o.scope))+'</p>'+breakdown137(o.id)+actions137(o,city)+details([o],'total','count');
  const card='<section class="card88">'+pickButton(o)+
    '<div class="counts87">'+metrics.map(k=>'<div><small>'+keyName(k)+'</small><strong>'+pretty(o,k,'count')+'</strong></div>').join('')+'</div>'+
    info(o,'total','count')+'</section>';
  const note=city?cityNote():split?T('Tür sayıları farklı kaynaklardan gelir. Birbirine eklenmez.','Category counts use different sources. Do not add them.'):
    o.kind==='inventory'?totalNote():T('Kapsam kaynağa bağlıdır. Çizgi, veri eksikliğini gösterir.','Coverage varies. A dash means unavailable.');
  const sources=split?'<div class="sub88">'+['m','r'].map(k=>{
   const a=record(o,k);return a.alternate?'<small>'+tr(k)+' · '+esc(src(a))+' · '+(a.kind==='inventory'?T('sınıflandırma','classification'):T('ayrı kaynak','separate source'))+'</small>':''
  }).join('')+'</div>':'';
  return card+sources+'<p class="hint88">'+note+'</p>'+actions137(o,city)+details([o],'total','count')
 }
 function actions137(o,city){
  return (!city?'<div class="pop88"><span>'+tr('pop')+' · 2025</span><b>'+fmt(o.pop)+'</b></div>':'')+
   '<div class="actions95">'+btn('fromstats',ic('compare',18)+tr('vs'),'action88')+rankLink()+'</div>'+
   entry129()+
   (scope==='countries'?btn('pick:-2',ic('map',18)+mapName(),'plain88'):'')+
   (city||scope==='provinces'&&o.id==='İstanbul'?cityLink():'')+
   (scope==='countries'&&o.id==='TR'?btn('provinces',tr('province')+' · 81','plain88'):scope==='provinces'?btn('nation',tr('tr'),'plain88'):'')
 }
 function comparison(list){
  const city=scope==='cities',ids=sets[scope]??=defaults(list),rows=ids.map(id=>getById(list,id));
  const k=city?'total':category,u=city?'count':unit;
  const filters=city?'':tabs(['total','m','r'],category,tr('kinds'),kinds,'kind:')+
    tabs(['count','rate','per'],u,tr('unit'),tr,'unit:');
  const axis=city?tr('total')+' · 5 km':k==='total'?tr('total'):keyName(k);
  const caption=u==='count'?axis:axis+' · '+tr(u);
  const chart=comparable(rows,k,u),max=Math.max(...rows.map(o=>measure(o,k,u)||0));
  const warning=!chart?T('Kapsam, tarih veya kaynak farklı ya da veri eksik. Değerler ayrı gösteriliyor.','Coverage, date or source differs, or data is missing. Values shown separately.'):city?cityNote():rows.some(o=>o.kind==='directory'||o.kind==='osm')?T('Karşılaştırma kısmi kayıtları kapsar.','Comparison uses partial records.'):k==='total'?totalNote():'';
  return filters+'<h3 class="caption88">'+caption+'</h3>'+
   (warning?'<p class="hint88">'+warning+'</p>':'')+
   '<div class="results88">'+rows.map((o,i)=>{
    const n=measure(o,k,u);
    return '<section><div class="row88">'+pickButton(o,i)+'<strong>'+pretty(o,k,u)+'</strong>'+
     (rows.length>2?ib('hub87:remove:'+i,'x',T('Kaldır','Remove')+' · '+esc(o.name),'icon',16):'')+'</div>'+
     (chart&&max?'<div class="bar87"><i style="width:'+100*n/max+'%"></i></div>':'')+
     '<div class="coverage88">'+info(o,k,u)+'</div>'+
     (city?'':'<small>'+tr('pop')+' · 2025 · '+fmt(o.pop)+'</small>')+'</section>'
   }).join('')+'</div>'+
   (!city?cityLink():'')+
   (rows.length<4?btn('pick:'+rows.length,ic('plus',17)+tr('add'),'plain88'):'')+details(rows,k,u)
 }
 function paintHub(){
  if(page==='world')return ranking129();
  if(page==='stats'||page==='vs')last[page]=scope;
  if(page==='home')return home();
  if(page==='location'||page==='layers'||page==='pro')return misc();
  if(page==='rank'&&scope==='cities'&&!centers95){
   const attempt=++seq;
   show(rankName(),'<p role="status">'+T('Yükleniyor…','Loading…')+'</p>');
   Promise.all([cities(),load('centers95')]).then(([,ids])=>{
    centers95=new Set(ids.map(String));if(attempt===seq&&dlg.open)paintHub()
   }).catch(()=>{if(attempt===seq)show(rankName(),btn('cities',T('Tekrar dene','Retry'))+btn('countries',tr('country')))});
   return
  }
  if(scope==='cities'&&!metros.length){
   const attempt=++seq;
   show(title(),'<p role="status">'+T('Yükleniyor…','Loading…')+'</p>');
   cities().then(()=>{if(attempt===seq&&dlg.open)paintHub()}).catch(()=>{
    if(attempt===seq)show(title(),btn('cities',T('Tekrar dene','Retry'))+btn('countries',tr('country')))
   });return
  }
  const list=placesFor();
  if(page==='rank')return ranking95(list);
  if(editing!==-1)return picker(list);
  const o=primary(list);
  show(title(),tabs(modes,scope,tr('stats'),titleFor)+(page==='vs'?comparison(list):overview(o)))
 }
 function closePicker(){
  if(page==='manual')return back();
  const focus=editing;editing=-1;paintHub();
  dlg.querySelector('[data-a="hub87:pick:'+focus+'"]')?.focus()
 }
 dlg.addEventListener('cancel',e=>{
  if(modal==='tools87'&&editing!==-1){e.preventDefault();closePicker()}
 });
 async function open(next='home',idFromSearch){
  leave();trail=[];editing=-1;page='home';scope='provinces';origin='';foreign=null;area='';status='';
  choices={};sets={};last={};unit='count';category='total';
  if(modes.includes(next)&&idFromSearch){
   choices[next]=idFromSearch;
   if(next==='provinces'){area=idFromSearch;origin='manual'}else status='';
   return navigate('stats',next)
  }
  home();
  const id=seq+1;
  await discover(Location76.get()?'gps':'map');
  if(next==='compare'&&id===seq&&dlg.open)navigate('vs',selectedScope())
 }
 function startHere(){
  trail.push({page,scope,scroll:dlg.scrollTop});
  page='manual';scope=foreign?'cities':'provinces';editing=-2;paintHub()
 }
 function select(id){
  const selectedRow=getById(placesFor(),id);
  if(!selectedRow)return;
  if(page==='manual'){
   origin='manual';status='';last={};
   area=scope==='provinces'?id:'';
   foreign=scope==='cities'?selectedRow:null;
   prime();return back()
  }
  if(page==='vs'){
   if(sets[scope].some((v,i)=>v===id&&i!==editing))return;
   sets[scope][editing]=id
  }else choices[scope]=id;
  closePicker()
 }
 document.addEventListener('click',e=>{
  const action=e.target.closest('[data-a]')?.dataset.a||'';
  if(!action.startsWith('hub87:'))return;
  const [,key,param]=action.split(':');
  if(key==='more')return;
  const wasPending=pending;
  leave();
  if(wasPending)locationBox();
  if(key==='back')return editing===-1?back():closePicker();
  if(key==='gps'||key==='map')return discover(key);
  if(key==='return'){dlg.close();return moveTo(selected)}
  if(key==='raw')return Turkey20.open(null,'');
  if(key==='tables'){modal='compare';return compare6(true,true,area||'TR')}
  if(key==='home'){document.querySelector('#tr20')?.close();trail=[];page='home';return home()}
  if(key==='choose')return startHere();
  if(key==='stats'||key==='vs')return navigate(key,last[key]||selectedScope());
  if(key==='world'){
   if(page!=='world'){traditional129=false;query129='';country136=province136=''}
   const next=param==='area'&&page==='world'&&measure129!=='old'?measure129:['old','site','hall','foot'].includes(param)?param:'total';
   if(next!==measure129)query129='';
   auto136=param==='area';measure129=next;return navigate('world')
  }
  if(key==='rank'){rankState95=null;return navigate('rank',page==='home'?'countries':scope)}
  if(key==='rankrow'){
   choices[scope]=param;return navigate('stats')
  }
  if(key==='pair95'){
   sets.cities=['745044','2988507'];return navigate('vs','cities')
  }
  if(key==='fromstats'){
   category='m';unit='count';
   const id=primary(placesFor()).id;
   const ids=sets[scope]||defaults(placesFor());
   sets[scope]=[id,...ids.filter(v=>v!==id)].slice(0,Math.max(2,ids.length));
   if(scope==='cities'&&['745044','2988507'].includes(id))sets.cities=[id,id==='745044'?'2988507':'745044'];
   return navigate('vs')
  }
  if(key==='location'||key==='layers'||key==='pro')return navigate(key);
  if(key==='nation'){choices.countries='TR';scope='countries';return paintHub()}
  if(modes.includes(key)){
   const panel=document.querySelector('#tr20');
   if(panel?.open){
    const name=panel.querySelector('#area20')?.value;
    panel.close();trail=[{page:'home',scope:selectedScope()}];
    if(key==='countries'){choices.countries='TR';page='stats'}
    else{if(name)choices.provinces=name;delete sets.provinces;page='vs'}
   }
   scope=key;editing=page==='manual'?-2:-1;return paintHub()
  }
  if(key==='kind')category=param;
  else if(key==='unit')unit=param;
  else if(key==='pick')editing=Number(param);
  else if(key==='set')return select(param);
  else if(key==='remove'&&sets[scope].length>2)sets[scope].splice(Number(param),1);
  else return;
  paintHub();
  if(key==='kind'||key==='unit')dlg.querySelector('[data-a="'+action+'"]')?.focus({preventScroll:true})
 });
 return {open,leave,summary,inventory,province,nearby,defaults,measure,record,comparable,pretty}
})();
;
/* explore.js */
// Geographic calculations are independent of the map projection and screen zoom.
const metric6=(p,b)=>{
 const a=p.lat*rad,c=b.lat*rad,l=(b.lng-p.lng)*rad;
 const h=Math.sin((a-c)/2)**2+Math.cos(a)*Math.cos(c)*Math.sin(l/2)**2;
 return {m:12742017.6*Math.asin(Math.sqrt(Math.min(1,h))),bearing:Math.atan2(Math.sin(l)*Math.cos(c),Math.cos(a)*Math.sin(c)-Math.sin(a)*Math.cos(c)*Math.cos(l))}
};
function area6(center,radius){
 const rows=[];
 const [mx,my]=xy5(center.lat,center.lng);
 const span=radius/(2400*Math.max(.075,Math.cos(center.lat*rad)))*1.15;
 pins28.each(places,mx,my,Math.abs(center.lng)+span/45>=180?17000:span,span,(p,i)=>{
  if(p.duplicate20||p.city||p.tags?.['tower:type']==='minaret'||Math.abs(p.lat-center.lat)>radius/110000)return;
  p=Turkey20.measured(p);
  const d=metric6(center,p);
  if(d.m<=radius)rows.push({...d,p,i,deg:!p.aux&&Number.isFinite(p.baseAxis)?Math.abs(Optics.ax(p.baseAxis-p.q)):null})
 });
 Turkey20.near(center,radius,rows);
 return rows.sort((a,b)=>a.m-b.m)
}
function stats6(rows,t){
 const values=rows.map(x=>x.deg).filter(Number.isFinite).sort((a,b)=>a-b),n=values.length,inside=values.filter(x=>x<=t).length;
 return {n,inside,unknown:rows.length-n,median:n?(values[Math.floor((n-1)/2)]+values[n>>1])/2:null,rate:n?100*inside/n:null}
}
const aliases6={104515:'mecca makka',109223:'medina al madinah',745044:'constantinople',2643743:'londra',360630:'kahire',750269:'bursa'};
const ids6=new Map(),normalize6=v=>fold5(String(v).replace(/[\u064b-\u065f\u0670\u0640]/g,'').replace(/[أإآ]/g,'ا').replace(/ى/g,'ي'));
const name6=p=>english?p.n:({745044:'İstanbul',104515:'Mekke',109223:'Medine',2643743:'Londra',360630:'Kahire',3191281:'Saraybosna'})[p.id]||p.n;
function city6([n,cc,lat,lng,id,pop,other],codes){
 const country=codes[cc]??=normalize6([cc,tr5.of(cc),en5.of(cc),({GB:'uk england ingiltere',US:'usa abd',AE:'uae bae',SA:'ksa',DE:'deutschland',TR:'turkiye'})[cc]].join(' '));
 const [x,y]=xy5(lat,lng),main=normalize6(n),alt=normalize6((aliases6[id]||'')+' '+other);
 const p={n,cc,lat,lng,x,y,id,type:'city',pop,main,alt,words:main+' '+alt+' '+country};
 ids6.set(id,p);return p
}
function typo6(x,y){
 if(Math.abs(x.length-y.length)>1)return false;
 if(x.length<y.length)return typo6(y,x);
 let i=0;while(i<y.length&&x[i]===y[i])i++;
 if(x.length!==y.length)return x.slice(i+1)===y.slice(i);
 return x.slice(i+1)===y.slice(i+1)||(x[i]===y[i+1]&&x[i+1]===y[i]&&x.slice(i+2)===y.slice(i+2))
}
function match6(query,city=true){
 const raw=normalize6(query).slice(0,120),parts=raw.split(' '),list=city?cities5:places;
 if(!raw)return [];
 const ranked=[],close=[];
 const candidates=city&&cityIndex28&&cities5===cityIndex28.rows?cityIndex28.ix.shortlist(parts):null;
 for(let i=0,n=candidates?candidates.length:list.length;i<n;i++){
  const p=list[candidates?candidates[i]:i];
  if(!city){
   if(p.duplicate20||p.city||p.tags['tower:type']==='minaret')continue;
   if((!p.foreign||p.cc==='TR')&&parts.some(k=>Turkey20.room.test(k))&&!/\bmesci[dt]/.test(normalize6(p.n)))continue;
   if(!p.search6){
    p.main=normalize6(p.n);
    p.search6=normalize6([p.words,p.atlasCity,aliases6[p.region18],p.tags['addr:street'],p.tags['addr:district'],p.tags['addr:suburb'],p.tags['addr:neighbourhood'],...Object.entries(p.tags).filter(([k])=>k.includes('name')).map(([,v])=>v),p.foreign?'':'Türkiye Turkey TR',p.id===places[1]?.id?'Blue Mosque Sultan Ahmed Mosque':'',p.id===places[2]?.id?'Hagia Sophia Ayasofya':''].join(' '))
   }
  }
  const words=city?p.words:p.search6;
  if(!parts.every(k=>words.includes(k)||!city&&Places18.words.test(k))){
   if(!city&&raw.length>=5&&parts.length===1&&!ranked.length&&p.main.split(' ').some(x=>typo6(x,raw)))close.push(p);
   continue
  }
  const score=p.main===raw||city&&(' '+p.alt+' ').includes(' '+raw+' ')?5:p.main.startsWith(raw)?4:p.main.includes(raw)?3:parts.includes(p.main)?2:1;
  ranked.push({p,score})
 }
 if(!ranked.length){
  if(city&&raw.length>=5&&parts.length===1)for(const p of list)if(typo6(p.main,raw))close.push(p);
  close.fuzzy=true;return close
 }
 return ranked.sort((a,b)=>b.score-a.score||(b.p.pop||0)-(a.p.pop||0)).map(r=>r.p)
}
let current6=null,near6=null,radius18=3000,gaps18=[],maybe18=[];
function importGaps18({gaps}){
 gaps18=gaps.filter(g=>coord5(g.lat,g.lng)&&Number.isSafeInteger(g.id)).map(g=>({
  n:g.name,cc:g.cc,d:g.region,type:'point',id:7000000000000000+g.id,lat:g.lat,lng:g.lng,
  words:normalize6([g.region,g.cc,g.name,...g.other,g.cc==='EG'?'kahire مصر القاهرة':''].join(' '))
 }))
}
function candidates18(){
 return maybe18.length?'<div class="sectiontitle">'+T('Doğrulanmamış adaylar','Unverified candidates')+' · GeoNames · '+maybe18.length+'</div>'+batch6('g',0):''
}
let unknown102=false,missing102=0;
let order97=false,onlySaved97=false,lastQuery97='';
function results97(ids,q){
 if(lastQuery97!==q){lastQuery97=q;unknown102=order97=onlySaved97=false}
 missing102=0;
 const here=Location76.get(),seen=new Set(),bins=new Map(),out=[];
 for(const id of ids){
  if(seen.has(id)||onlySaved97&&!saved.includes(id))continue;
  seen.add(id);
  const p=id<0?Turkey20.preview(-1-id):places[id];
  if(!p||p.duplicate20)continue;
  if(!onlySaved97&&!Locale52.name102(p)&&!q.includes(String(p.id))){
   missing102++;
   if(!unknown102)continue
  }
  // A 0.002 degree latitude bin covers more than 120 m. Widen longitude
  // bins towards the poles. Never merge by similar names alone.
  const x=Math.floor(p.lng*50),y=Math.floor(p.lat*500);
  let match=false;
  for(let i=x-1;i<=x+1&&!match;i++)for(let j=y-1;j<=y+1&&!match;j++){
   const pool=bins.get(i+':'+j);
   if(pool)match=pool.find(t=>Routes67.same97(t.p,p,metric6(t.p,p).m))
  }
  const row={id,p,m:here&&order97?metric6(here,p).m:0};
  if(match){
   const proposed=p=>Locale52.name102(p)?.startsWith('≈ ');
   if((match.id<0&&id>=0&&!proposed(p))||(proposed(match.p)&&!proposed(p)))Object.assign(match,row);
   continue
  }
  const cell=x+':'+y;
  if(!bins.has(cell))bins.set(cell,[]);
  bins.get(cell).push(row);
  out.push(row)
 }
 if(order97&&here)out.sort((a,b)=>a.m-b.m);
 return out.map(o=>o.id)
}
function filters97(){
 const item=(id,active,text)=>'<button data-a="filter97:'+id+'" aria-pressed="'+active+'">'+text+'</button>';
 const content=(missing102?item('unnamed',unknown102,T('Adı eksik kayıtlar','Missing names')+' · '+missing102):'')+
  (Location76.get()?item('distance',order97,T('Yakından uzağa','Nearest first')):'')+
  (saved.length?item('saved',onlySaved97,T('Kaydedilenler','Saved')):'');
 return content?'<div class="filters97">'+content+'</div>':''
}
// Natural Earth label points, GeoNames fallback. Turkish units © OpenStreetMap
// contributors (ODbL 1.0), via osadikoglu/turkey-admin-units-osm.
const Search130=(()=>{
 const countries={"FJ":[-17.8261,177.97543,3],"TZ":[-6.05187,34.95918,3],"EH":[23.96759,-12.6303,6],"CA":[60.32429,-101.9107,1.7],"US":[39.53848,-97.4826,1.7],"KZ":[49.05415,68.68555,2.7],"UZ":[41.6936,64.00543,3],"PG":[-5.69529,143.91022,2.5],"ID":[-0.9544,101.89295,1.7],"AR":[-33.50116,-64.17333,2],"CL":[-38.15177,-72.31887,1.7],"CD":[-1.85817,23.45883,2],"SO":[3.56893,45.19238,4],"KE":[0.54904,37.90763,1.7],"SD":[16.33075,29.26066,2.5],"TD":[15.14296,18.64504,3],"HT":[19.26378,-72.22405,4],"DO":[19.10414,-70.654,4.5],"RU":[58.24936,44.68647,1.7],"BS":[26.40179,-77.14669,4],"FK":[-51.60891,-58.7386,4.5],"NO":[61.35709,9.67998,3],"GL":[74.31939,-39.33525,1.7],"TF":[-49.30372,69.12214,4],"TL":[-8.80371,125.85468,4],"ZA":[-29.70878,23.66573,1.7],"LS":[-29.48016,28.24664,4],"MX":[23.91999,-102.28945,2],"UY":[-32.96113,-55.96694,3],"BR":[-12.09869,-49.55945,1.7],"BO":[-16.66602,-64.59343,3],"PE":[-12.97668,-72.90016,2],"CO":[3.37311,-73.17435,3],"PA":[8.72198,-80.35211,4],"CR":[10.0651,-84.07792,2.5],"NI":[12.6707,-85.06935,4],"HN":[14.7948,-86.8876,4.5],"SV":[13.68537,-88.89012,5],"GT":[14.98213,-90.49713,3],"BZ":[17.20207,-88.71296,5],"VE":[7.18248,-64.59938,2.5],"GY":[5.12432,-58.94264,4],"SR":[4.14399,-55.91094,4],"FR":[46.69611,2.55227,1.7],"EC":[-1.25908,-78.18837,3],"PR":[18.23467,-66.48107,3],"JM":[18.13712,-77.31877,4],"CU":[21.33402,-77.97585,2.7],"ZW":[-18.91164,29.92544,2.5],"BW":[-22.10263,24.17922,4],"NA":[-20.5753,17.10817,3],"SN":[15.13813,-14.77859,2.7],"ML":[18.69271,-2.03845,3],"MR":[19.58706,-9.7403,3],"BJ":[10.32478,2.35202,4],"NE":[17.44619,9.50436,3],"NG":[9.4398,7.50322,1.7],"CM":[4.58504,12.47349,3],"TG":[8.80722,1.05811,5],"GH":[7.71764,-1.03694,2.7],"CI":[7.49139,-5.56862,2.5],"GN":[10.61852,-10.0164,3],"GW":[12.16371,-14.52413,5],"LR":[6.44718,-9.46038,4],"SL":[8.61745,-11.76368,4],"BF":[12.67305,-1.36388,3],"CF":[6.98968,20.9069,4],"CG":[0.14233,15.9005,4],"GA":[-0.43774,11.83594,3],"GQ":[2.333,8.9902,4],"ZM":[-14.6608,26.3953,3],"MW":[-13.38674,33.60808,4],"MZ":[-13.94323,37.83789,3],"SZ":[-26.53368,31.46726,4],"AO":[-12.18276,17.98425,3],"BI":[-3.33284,29.91709,4],"IL":[30.91115,34.84792,3],"LB":[34.13337,35.99289,4],"MG":[-18.62829,46.70424,2.7],"PS":[32.04743,35.29134,4.5],"GM":[13.64172,-14.99832,5],"TN":[33.68726,9.00788,3],"DZ":[27.39741,2.80824,2.5],"JO":[30.80503,36.37599,4],"AE":[23.46628,54.54726,4],"QA":[25.23738,51.14351,4],"KW":[29.41363,47.314,5],"IQ":[33.09403,43.26181,3],"OM":[22.12043,57.33655,4],"VU":[-15.37153,166.90876,4],"KH":[12.64758,104.50487,3],"TH":[15.45974,101.0732,2.7],"LA":[19.43182,102.53391,4],"MM":[21.57385,95.8045,3],"VN":[21.71542,105.38729,2],"KP":[39.88525,126.44452,3],"KR":[36.38492,128.1295,2.5],"MN":[45.99749,104.15041,3],"IN":[22.68685,79.3581,1.7],"BD":[24.21496,89.68496,3],"BT":[27.53668,90.04029,4],"NP":[28.29792,83.63991,3],"PK":[29.32839,68.54563,2.7],"AF":[34.16426,66.49659,3],"TJ":[38.19984,72.58728,4],"KG":[41.66854,74.53264,3],"TM":[39.85525,58.67665,3],"IR":[32.16622,54.93149,2.5],"SY":[35.00664,38.27778,3],"AM":[40.45908,44.80056,5],"SE":[65.85918,19.01705,2],"BY":[53.82189,28.4177,3],"UA":[49.72474,32.14086,2.7],"PL":[51.99032,19.49047,2.5],"AT":[47.51886,14.13052,3],"HU":[47.08684,19.44787,4],"MD":[47.435,28.4879,5],"RO":[45.73324,24.97262,3],"LT":[55.1037,24.08993,4],"LV":[57.06687,25.45872,4],"EE":[58.72487,25.86713,3],"DE":[50.96173,9.67835,1.7],"BG":[42.50879,25.15709,4],"GR":[39.49276,21.72568,2.7],"TR":[39.34539,34.50827,2],"AL":[40.65485,20.11384,5],"HR":[45.8058,16.37241,4],"CH":[46.71911,7.46396,4],"LU":[49.73373,6.07762,5.7],"BE":[50.78539,4.80045,4],"NL":[52.42221,5.61144,4],"PT":[39.60668,-8.27175,3],"ES":[40.09095,-3.46472,2],"IE":[53.07873,-7.79859,3],"NC":[-21.0647,165.084,4.6],"SB":[-8.02955,159.17047,3],"NZ":[-39.759,172.787,2],"AU":[-12.43257,123.58637,4.5],"LK":[7.5811,80.70482,3],"CN":[32.49818,106.33729,1.7],"TW":[23.65241,120.8682,4.5],"IT":[44.73248,11.07691,2],"DK":[55.96697,9.01816,3],"GB":[54.40274,-2.11635,1.7],"IS":[64.77929,-18.67371,2],"AZ":[40.40239,47.21099,4],"GE":[41.87009,43.73572,4],"PH":[11.198,122.465,2.5],"MY":[2.52867,113.83708,3],"BN":[4.4483,114.55194,4],"SI":[46.06076,14.91531,5],"FI":[63.25236,27.27645,3],"SK":[48.73404,19.04987,4],"CZ":[49.88236,15.37755,4],"ER":[15.7874,38.28557,4],"JP":[36.14254,138.44217,1.7],"PY":[-21.67451,-60.14639,3],"YE":[15.32823,45.87438,3],"SA":[23.80691,44.6996,1.7],"AQ":[-79.84322,35.88546,4],"CY":[34.91333,33.08418,4.5],"MA":[31.65072,-7.1873,2.7],"EG":[26.18617,29.44584,1.7],"LY":[26.63894,18.01102,3],"ET":[8.0328,39.0886,2],"DJ":[11.97634,42.49882,4],"UG":[1.97259,32.94855,3],"RW":[-1.8972,30.10389,3],"BA":[44.09105,18.06841,4.5],"MK":[41.55822,21.55584,5],"RS":[44.18992,20.78799,4],"ME":[42.8031,19.14373,5],"XK":[42.59359,20.86072,5],"TT":[10.9989,-60.9184,4.5],"SS":[7.23048,30.39015,3],"VA":[41.90332,12.45342,5],"FM":[6.88755,158.23402,5],"MH":[7.08257,171.19361,5],"MP":[15.18819,145.7344,5],"VI":[17.74671,-64.77917,5],"GU":[13.35417,144.70361,3],"AS":[-14.32671,-170.74715,4],"GS":[-55.6834,-31.06318,5],"IO":[-6.19083,71.34835,5],"SH":[-15.95049,-5.71262,5],"PN":[-24.36458,-128.31754,5],"AI":[18.24298,-63.02636,5],"KY":[19.31986,-81.24055,5],"BM":[32.29659,-64.76357,4],"VG":[18.42661,-64.63661,5],"TC":[21.81663,-71.7527,5],"MS":[16.73717,-62.18825,5],"JE":[49.22081,-2.09015,5],"GG":[49.46353,-2.56174,5],"IM":[54.22083,-4.53007,5],"TO":[-21.21003,-175.16301,4],"SG":[1.36659,103.81692,4],"SC":[-4.67666,55.48018,5],"ST":[0.9709,7.021,5],"SM":[43.93392,12.44121,5],"WS":[-13.63914,-172.43824,3],"VC":[13.0879,-61.3359,5],"LC":[13.89237,-60.98009,5],"KN":[17.33656,-62.75798,5],"PW":[7.51825,134.58016,5],"NU":[-19.04596,-169.86256,4],"CK":[-21.21599,-159.78567,4],"AW":[12.5174,-69.9728,5],"CW":[12.14504,-68.92058,5],"NR":[-0.52026,166.93264,5],"MC":[43.73965,7.39829,5],"MU":[-20.29951,57.56585,4],"MT":[35.89289,14.433,4],"MV":[4.17444,73.50755,4],"LI":[47.1114,9.55944,5],"KI":[1.82044,-157.38458,5],"GD":[12.11316,-61.68046,4],"PM":[47.04034,-56.33235,5],"WF":[-14.28641,-178.13744,4.7],"MF":[18.0813,-63.0494,5],"BL":[17.90199,-62.83319,5.7],"PF":[-17.62808,-149.46157,3.5],"AX":[60.15647,19.86967,5],"DM":[15.45883,-61.34496,4],"FO":[62.1856,-7.05843,4],"KM":[-11.72768,43.31809,4],"MO":[22.12974,113.55604,4],"HK":[22.44883,114.09777,4],"CV":[15.07476,-23.63943,4],"BB":[13.16371,-59.56897,4.5],"BH":[26.05597,50.55482,4],"HM":[-53.10346,73.50521,4.5],"NF":[-29.03304,167.95453,4.5],"AG":[17.35225,-61.79061,5],"AD":[42.54764,1.53941,5],"SX":[18.04088,-63.07013,5],"TV":[-8.51372,179.20959,5],"RE":[-20.88231,55.4504,6],"MQ":[14.60365,-61.07418,6],"GF":[4.9381,-52.33455,6],"YT":[-12.78234,45.22878,6],"GP":[16.273,-61.50507,6],"GI":[36.14474,-5.35257,6],"BQ":[12.15,-68.26667,6],"SJ":[78.22334,15.64689,6],"CX":[-10.42172,105.67912,6],"CC":[-12.15681,96.82251,6]},units=[["Adana",-1,0,36.98636,35.32529,167216,""],["Adıyaman",-1,0,37.7603,38.2773,223141,""],["Afyonkarahisar",-1,0,38.75686,30.5387,223171,"Afyon"],["Ağrı",-1,0,39.71912,43.05049,186433,""],["Aksaray",-1,0,38.37054,34.02691,154454,""],["Amasya",-1,0,40.65032,35.83291,223452,""],["Ankara",-1,0,39.92078,32.85405,223422,""],["Antalya",-1,0,36.88657,30.70302,223132,""],["Ardahan",-1,0,41.1103,42.70356,1251450,""],["Artvin",-1,0,41.18308,41.82874,223448,""],["Aydın",-1,0,37.84838,27.84359,223166,""],["Balıkesir",-1,0,39.64739,27.88798,223464,""],["Bartın",-1,0,41.63505,32.33662,223458,""],["Batman",-1,0,37.88357,41.12776,223437,""],["Bayburt",-1,0,40.25516,40.2205,223446,""],["Bilecik",-1,0,40.14351,29.97529,223420,"Ertuğrul"],["Bingöl",-1,0,38.88613,40.49723,223444,""],["Bitlis",-1,0,38.40205,42.10846,223441,""],["Bolu",-1,0,40.7333,31.61105,223461,""],["Burdur",-1,0,37.72484,30.28873,2319368,""],["Bursa",-1,0,40.18257,29.0675,223463,""],["Çanakkale",-1,0,40.14627,26.40289,223471,""],["Çankırı",-1,0,40.59719,33.62127,223454,""],["Çorum",-1,0,40.54991,34.95373,223453,""],["Denizli",-1,0,37.78279,29.09665,223169,""],["Diyarbakır",-1,0,37.91622,40.23635,223435,""],["Düzce",-1,0,40.83915,31.15954,223460,""],["Edirne",-1,0,41.67593,26.55872,223465,""],["Elâzığ",-1,0,38.67472,39.22271,223443,""],["Erzincan",-1,0,39.74676,39.49103,223445,""],["Erzurum",-1,0,39.90632,41.27277,186432,""],["Eskişehir",-1,0,39.77439,30.51912,223421,""],["Gaziantep",-1,0,37.06283,37.37926,223139,""],["Giresun",-1,0,40.91763,38.38415,223449,""],["Gümüşhane",-1,0,40.46178,39.47573,223541,""],["Hakkâri",-1,0,37.5767,43.73779,174742,""],["Hatay",-1,0,36.20255,36.16029,223122,""],["Iğdır",-1,0,39.92188,44.0468,186434,""],["Isparta",-1,0,37.76367,30.55506,223134,""],["İstanbul",-1,0,41.00638,28.97587,223474,""],["İzmir",-1,0,38.41925,27.12847,223167,""],["Kahramanmaraş",-1,0,37.58127,36.92751,223138,"Maraş;Mereş"],["Karabük",-1,0,41.19554,32.62312,223455,""],["Karaman",-1,0,37.18085,33.21946,223137,""],["Kars",-1,0,40.60708,43.09475,186431,""],["Kastamonu",-1,0,41.37654,33.77701,223456,""],["Kayseri",-1,0,38.7219,35.48732,154451,""],["Kırıkkale",-1,0,39.84105,33.50585,223423,""],["Kırklareli",-1,0,41.73702,27.22355,223469,""],["Kırşehir",-1,0,39.14611,34.16056,154452,""],["Kilis",-1,0,36.71656,37.11461,223140,""],["Kocaeli",-1,0,40.76539,29.94074,223473,""],["Konya",-1,0,37.87273,32.49244,223133,""],["Kütahya",-1,0,39.41991,29.98579,223172,""],["Malatya",-1,0,38.34872,38.31907,223426,""],["Manisa",-1,0,38.61258,27.4334,223168,""],["Mardin",-1,0,37.31326,40.73544,223436,""],["Mersin",-1,0,36.79784,34.62984,223131,"İçel"],["Muğla",-1,0,37.21518,28.36373,223136,""],["Muş",-1,0,38.73222,41.48989,223440,""],["Nevşehir",-1,0,38.62504,34.71507,154449,""],["Niğde",-1,0,37.96985,34.67645,154456,""],["Ordu",-1,0,40.98523,37.87977,223450,""],["Osmaniye",-1,0,37.07336,36.25077,167232,""],["Rize",-1,0,41.02482,40.51991,223542,""],["Sakarya",-1,0,40.77263,30.40386,223462,""],["Samsun",-1,0,41.29461,36.33206,223451,""],["Siirt",-1,0,37.92736,41.94218,223543,""],["Sinop",-1,0,42.02658,35.15115,223457,""],["Sivas",-1,0,39.75036,37.01452,223425,""],["Şanlıurfa",-1,0,37.15962,38.79193,223434,"Urfa;Edessa"],["Şırnak",-1,0,37.52196,42.45703,223438,""],["Tekirdağ",-1,0,40.97812,27.51078,223470,""],["Tokat",-1,0,40.32335,36.55216,223424,""],["Trabzon",-1,0,41.00546,39.73015,223447,""],["Tunceli",-1,0,39.10606,39.54827,223537,"Dersim"],["Uşak",-1,0,38.67404,29.40584,223170,""],["Van",-1,0,38.50088,43.39461,223442,""],["Yalova",-1,0,40.65825,29.26999,223472,""],["Yozgat",-1,0,39.8222,34.8081,154450,""],["Zonguldak",-1,0,41.45268,31.7876,223459,""],["Aladağ",0,1,37.54525,35.39444,1249246,"Karaköy;Karsantı"],["Ceyhan",0,1,37.02591,35.817,1249250,"Hamidiye;Urfiye"],["Çukurova",0,1,37.04689,35.28233,1249253,""],["Feke",0,1,37.81476,35.91165,1249248,""],["İmamoğlu",0,1,37.25771,35.66134,1249260,""],["Karaisalı",0,1,37.25718,35.05864,1249251,""],["Karataş",0,1,36.5646,35.38414,1249254,"Margasus;Margasos"],["Kozan",0,1,37.44779,35.81663,1249252,"Sis;Siski;Flavias;Flaviopolis"],["Pozantı",0,1,37.42151,34.87182,1249256,""],["Saimbeyli",0,1,37.98456,36.08883,1249249,"Hadjin;Haçin"],["Sarıçam",0,1,37.01974,35.39899,1249247,""],["Seyhan",0,1,36.98991,35.32142,1249257,""],["Tufanbeyli",0,1,38.22598,36.21313,1249258,"Mağara;Höketçe"],["Yumurtalık",0,1,36.76759,35.79159,1249259,"Ayas;Ajazzo;Lajazzo;Aigeai"],["Yüreğir",0,1,36.98946,35.34088,1249255,""],["Adıyaman Merkez",1,1,37.7603,38.2773,1825792,"Adiyaman"],["Besni",1,1,37.69109,37.86227,1825239,""],["Çelikhan",1,1,38.06031,38.27977,1825796,"Çêlikan, Paẍnîk, Porẍe"],["Gerger",1,1,38.02934,39.03332,1807479,""],["Gölbaşı",1,1,37.7844,37.63956,1389197,""],["Kâhta",1,1,37.78607,38.62172,1825793,"Kahta;Kölük"],["Samsat",1,1,37.5785,38.48092,1825794,"Sumeysat;Samosata;Şamuşad"],["Sincik",1,1,38.02913,38.61943,1825795,""],["Tut",1,1,37.79445,37.91495,1825241,""],["Afyonkarahisar Merkez",2,1,38.75686,30.5387,1263753,"Afyonkarahisar;Afyon Karahisar;Karahisar"],["Başmakçı",2,1,37.89736,30.00978,1263748,"Paşmakçı"],["Bayat",2,1,38.98442,30.92558,1263745,""],["Bolvadin",2,1,38.71159,31.04549,1263749,""],["Çay",2,1,38.59257,31.02737,1263743,""],["Çobanlar",2,1,38.70162,30.78152,1263747,""],["Dazkırı",2,1,37.91936,29.86045,1263751,""],["Dinar",2,1,38.16225,30.27341,1263741,""],["Emirdağ",2,1,39.0195,31.15026,1263757,""],["Evciler",2,1,38.04171,29.88574,1263746,""],["Hocalar",2,1,38.58081,29.96688,1263744,""],["İhsaniye",2,1,39.0472,30.45776,1263742,"Belcemeşe"],["İscehisar",2,1,38.86209,30.75097,1263752,"İsce Karahisar;Dokimeíon;Dokimía"],["Kızılören",2,1,38.2584,30.16613,1824754,"Kızılviran"],["Sandıklı",2,1,38.46103,30.1777,1263755,""],["Sinanpaşa",2,1,38.74519,30.24521,1263756,"Sincanlı"],["Sultandağı",2,1,38.53226,31.22901,1263750,"Sultandağ;İshaklı"],["Şuhut",2,1,38.53396,30.54613,1263754,""],["Ağrı Merkez",3,1,39.71912,43.05049,1837704,"Karaköse"],["Diyadin",3,1,39.53977,43.6712,1837705,"Diadin"],["Doğubayazıt",3,1,39.54834,44.07936,1837706,"Doğubeyazıt;Bayazıt"],["Eleşkirt",3,1,39.79838,42.67547,1780207,"Zêdkan;Zeydikan;Alashkert"],["Hamur",3,1,39.60933,42.9882,1837707,"Xemûr"],["Patnos",3,1,39.23342,42.86123,1780615,""],["Taşlıçay",3,1,39.59634,43.40236,1837708,""],["Tutak",3,1,39.53936,42.77275,1780622,""],["Ağaçören",4,1,38.86897,33.91558,1717634,""],["Aksaray Merkez",4,1,38.37054,34.02691,1717633,""],["Eskil",4,1,38.4017,33.41282,1714007,""],["Gülağaç",4,1,38.39409,34.34605,1717635,"Ağaçlı;Ağaçlıköy:Aschlikoi"],["Güzelyurt",4,1,38.27468,34.31708,1717636,""],["Ortaköy",4,1,38.73662,34.04122,1246396,""],["Sarıyahşi",4,1,38.97239,33.86355,1713915,""],["Sultanhanı",4,1,38.24742,33.54898,8100757,""],["Amasya Merkez",5,1,40.65032,35.83291,1837141,""],["Göynücek",5,1,40.39715,35.52369,1837142,""],["Gümüşhacıköy",5,1,40.87362,35.2159,1724394,"Artukabad;Gemara;Gemari;Hacıköy"],["Hamamözü",5,1,40.7832,35.02421,1724395,""],["Merzifon",5,1,40.87214,35.46354,1837143,""],["Suluova",5,1,40.83641,35.64556,1837144,""],["Taşova",5,1,40.76035,36.32197,1837145,""],["Akyurt",6,1,40.13075,33.08707,1667099,""],["Altındağ",6,1,39.95236,32.8662,1812317,""],["Ayaş",6,1,40.01514,32.33242,1710801,""],["Balâ",6,1,39.55336,33.12375,1809594,""],["Beypazarı",6,1,40.16565,31.92046,1738278,""],["Çamlıdere",6,1,40.49148,32.47583,1811108,""],["Çankaya",6,1,39.88533,32.8555,1812321,""],["Çubuk",6,1,40.2389,33.02895,1667201,""],["Elmadağ",6,1,39.91732,33.23439,1809674,""],["Etimesgut",6,1,39.94894,32.66208,1812354,""],["Evren",6,1,39.02212,33.80786,1713914,"Çıkınağıl"],["Gölbaşı",6,1,39.79253,32.80667,1809464,""],["Güdül",6,1,40.21046,32.24323,1739269,""],["Haymana",6,1,39.43414,32.49879,1810229,"Haymanateyn"],["Kahramankazan",6,1,40.20544,32.68131,1812355,"Kazan"],["Kalecik",6,1,40.10383,33.41023,1811252,""],["Keçiören",6,1,39.97771,32.86698,1811393,""],["Kızılcahamam",6,1,40.47009,32.65286,1811128,"Yabanabad"],["Mamak",6,1,39.93298,32.90822,1812319,""],["Nallıhan",6,1,40.18882,31.35035,1738279,"Karahisar-ı Nallı"],["Polatlı",6,1,39.58522,32.1437,1799855,""],["Pursaklar",6,1,40.03811,32.89691,1811454,""],["Sincan",6,1,39.96551,32.57944,1811046,""],["Şereflikoçhisar",6,1,38.93893,33.54388,1713916,"Koçhisar"],["Yenimahalle",6,1,39.96611,32.80878,1812356,""],["Akseki",7,1,37.04564,31.78968,1726997,""],["Aksu",7,1,36.94751,30.84771,1727534,""],["Alanya",7,1,36.54367,32.00194,1726977,""],["Demre",7,1,36.24457,29.98762,1727262,""],["Döşemealtı",7,1,37.02296,30.60133,1727454,""],["Elmalı",7,1,36.73838,29.91836,1727263,""],["Finike",7,1,36.30461,30.14453,1727264,""],["Gazipaşa",7,1,36.26827,32.31751,1443174,"Selinti"],["Gündoğmuş",7,1,36.81434,31.99833,1726981,""],["İbradı",7,1,37.09694,31.59694,1726998,"İbradi"],["Kaş",7,1,36.19938,29.64134,1727265,""],["Kemer",7,1,36.60138,30.56386,1727292,""],["Kepez",7,1,36.91763,30.71499,1727470,""],["Konyaaltı",7,1,36.87261,30.65036,1727384,""],["Korkuteli",7,1,37.06823,30.16213,1727032,""],["Kumluca",7,1,36.3669,30.28584,1727186,""],["Manavgat",7,1,36.78701,31.44067,1726993,"Düşenbe;Pazarcı;Mánaua;Manaba;Mánausa"],["Muratpaşa",7,1,36.88886,30.72089,1727535,""],["Serik",7,1,36.91687,31.10475,1727536,""],["Ardahan Merkez",8,1,41.06673,42.71716,1651536,"Ardahan merkez ilçesi;Ardahan ilçesi;Ardahan merkez"],["Çıldır",8,1,41.13977,43.17021,1649770,""],["Damal",8,1,41.34233,42.841,1651535,""],["Göle",8,1,40.79305,42.60784,1651532,"Mardenik;Merdenik;Kola"],["Hanak",8,1,41.23677,42.8449,1651533,""],["Posof",8,1,41.50838,42.72795,1651534,"Duğur;Diğviri;Poshov;Potshovi"],["Ardanuç",9,1,41.12229,42.06818,1838462,""],["Arhavi",9,1,41.35207,41.30935,1838463,""],["Artvin Merkez",9,1,41.18308,41.82874,1838464,""],["Borçka",9,1,41.39439,41.83372,1838465,""],["Hopa",9,1,41.38875,41.41816,1596278,""],["Kemalpaşa",9,1,41.48108,41.52705,8101358,"Kemalpaşa ilçesi,Kemalpaşa District"],["Murgul",9,1,41.27968,41.56413,1838466,"Göktaş"],["Şavşat",9,1,41.25249,42.35689,1838467,""],["Yusufeli",9,1,40.81083,41.52709,1385155,"Perterek;Pertarek"],["Bozdoğan",10,1,37.67391,28.3132,1813255,""],["Buharkent",10,1,37.96547,28.7435,1246169,"Burhaniye;Çubukdağı"],["Çine",10,1,37.61247,28.06231,1812967,""],["Didim",10,1,37.4492,27.3209,1814655,"Yenihisar"],["Efeler",10,1,37.84717,27.83373,1814654,"Aydın merkez"],["Germencik",10,1,37.87252,27.60468,1812965,"Değirmencik;Eyneabad"],["İncirliova",10,1,37.8538,27.72346,1814657,""],["Karacasu",10,1,37.73068,28.60626,1701079,""],["Karpuzlu",10,1,37.55903,27.83609,1622039,"Demircidere"],["Koçarlı",10,1,37.76222,27.70734,1812966,""],["Köşk",10,1,37.8532,28.0518,1813052,""],["Kuşadası",10,1,37.86324,27.26687,1814656,""],["Kuyucak",10,1,37.91492,28.45964,1246164,""],["Nazilli",10,1,37.90975,28.32421,1813256,"Naylı;Nasli"],["Söke",10,1,37.75198,27.40563,1612669,""],["Sultanhisar",10,1,37.89008,28.15434,1813257,""],["Yenipazar",10,1,37.82329,28.19573,1813273,""],["Altıeylül",11,1,39.64463,27.88344,1820740,""],["Ayvalık",11,1,39.3181,26.69167,1814983,""],["Balya",11,1,39.74986,27.57966,1588165,""],["Bandırma",11,1,40.35547,27.96976,1820912,""],["Bigadiç",11,1,39.3913,28.13196,1820741,""],["Burhaniye",11,1,39.50302,26.98074,1820913,"Kemer"],["Dursunbey",11,1,39.58801,28.62538,1820649,""],["Edremit",11,1,39.59384,27.01568,1815033,""],["Erdek",11,1,40.39744,27.79099,1814782,""],["Gömeç",11,1,39.39015,26.84116,1815034,""],["Gönen",11,1,40.10441,27.6564,1820914,""],["Havran",11,1,39.55762,27.10025,1819456,"Freneli;Evrenli"],["İvrindi",11,1,39.58202,27.48526,1815035,""],["Karesi",11,1,39.64642,27.88534,3666900,""],["Kepsut",11,1,39.68987,28.15288,1820708,""],["Manyas",11,1,40.04769,27.96799,1820787,""],["Marmara",11,1,40.58615,27.55678,1814783,"Prokonnesos"],["Savaştepe",11,1,39.3856,27.65599,1819457,""],["Sındırgı",11,1,39.23871,28.17491,1821207,""],["Susurluk",11,1,39.91838,28.15319,1820788,""],["Amasra",12,1,41.74892,32.3867,1423095,"Amastra;Samastra;Ámastris;Amastreía;Sésamos;Ἄμαστρις;Σήσαμος"],["Bartın Merkez",12,1,41.63505,32.33662,1423097,""],["Kurucaşile",12,1,41.78556,32.66187,1423096,""],["Ulus",12,1,41.58394,32.64102,1423094,""],["Batman Merkez",13,1,37.88357,41.12776,1842145,"Batman"],["Beşiri",13,1,37.91625,41.29277,1842146,""],["Gercüş",13,1,37.56831,41.38524,1842147,""],["Hasankeyf",13,1,37.73047,41.41609,1361162,""],["Kozluk",13,1,38.19259,41.48829,1842148,""],["Sason",13,1,38.3339,41.4202,1842149,"Sassoun;Sasun;Gabelcevz;Kabilcewz;Kabilcoz;Sanasin;Sanasun;Sanasana;Sanasina;Sanasnaye"],["Aydıntepe",14,1,40.38899,40.14739,1596964,""],["Bayburt Merkez",14,1,40.25516,40.2205,1596962,"Papert;Baberc;Baybert"],["Demirözü",14,1,40.16303,39.89129,1596963,"Kısanta"],["Bilecik Merkez",15,1,40.14351,29.97529,1238969,""],["Bozüyük",15,1,39.90678,30.03462,1238965,""],["Gölpazarı",15,1,40.28394,30.31654,1238964,""],["İnhisar",15,1,40.05029,30.38485,1238967,""],["Osmaneli",15,1,40.35907,30.01662,1238963,""],["Pazaryeri",15,1,39.99541,29.90313,1238968,"Pazarcık"],["Söğüt",15,1,40.01555,30.18143,1238966,""],["Yenipazar",15,1,40.17668,30.51908,1238962,"Kırka"],["Adaklı",16,1,39.22853,40.48266,1836190,"Azakpert;Azaxpert"],["Bingöl Merkez",16,1,38.88613,40.49723,1836191,"Bingöl"],["Genç",16,1,38.74954,40.55661,1836192,"Darahênî"],["Karlıova",16,1,39.2946,41.01024,1836193,""],["Kiğı",16,1,39.31037,40.34963,1836194,""],["Solhan",16,1,38.96594,41.05181,1836195,""],["Yayladere",16,1,39.22751,40.06858,1836196,""],["Yedisu",16,1,39.43396,40.54512,1836197,""],["Adilcevaz",17,1,38.80431,42.73464,1836395,""],["Ahlat",17,1,38.75465,42.48333,1836396,""],["Bitlis Merkez",17,1,38.40205,42.10846,1836397,"Bitlis"],["Güroymak",17,1,38.57417,42.02533,1836398,""],["Hizan",17,1,38.22501,42.42632,1668092,""],["Mutki",17,1,38.40897,41.92194,1836399,"Miritak;Mérét'ağ"],["Tatvan",17,1,38.4932,42.28781,1836400,""],["Bolu Merkez",18,1,40.7333,31.61105,1795630,""],["Dörtdivan",18,1,40.72074,32.06266,1795631,""],["Gerede",18,1,40.79875,32.20091,1795632,""],["Göynük",18,1,40.39832,30.78662,1392574,""],["Kıbrıscık",18,1,40.40879,31.84872,1795633,""],["Mengen",18,1,40.93966,32.07483,1795634,""],["Mudurnu",18,1,40.4657,31.21123,1392573,""],["Seben",18,1,40.40851,31.57135,1795635,""],["Yeniçağa",18,1,40.77039,32.03364,1795636,"Reşadiye;Mumlupınar"],["Ağlasun",19,1,37.64966,30.53319,1280041,""],["Altınyayla",19,1,36.99618,29.54677,1280045,"Dirmil"],["Bucak",19,1,37.45674,30.58554,1280042,""],["Burdur Merkez",19,1,37.72484,30.28873,1280048,"Burdur"],["Çavdır",19,1,37.15499,29.69,1280050,""],["Çeltikçi",19,1,37.5338,30.48261,1280043,""],["Gölhisar",19,1,37.15109,29.51072,1280047,""],["Karamanlı",19,1,37.37093,29.8226,1280051,""],["Kemer",19,1,37.3539,30.06113,1280046,"Bebekler;Böbekler;Kemeri Hamid;Sertac"],["Tefenni",19,1,37.31325,29.77598,1280049,""],["Yeşilova",19,1,37.50644,29.75524,1280044,""],["Büyükorhan",20,1,39.77091,28.88541,1273944,""],["Gemlik",20,1,40.43017,29.15707,1273958,""],["Gürsu",20,1,40.21758,29.19356,1273957,"Susığırlık"],["Harmancık",20,1,39.67722,29.15382,1273945,""],["İnegöl",20,1,40.08004,29.50965,1273938,""],["İznik",20,1,40.43034,29.72237,1273931,"Nikea"],["Karacabey",20,1,40.21598,28.35906,1273950,"Mihaliç"],["Keles",20,1,39.91289,29.23417,1273941,""],["Kestel",20,1,40.20075,29.21287,1273939,""],["Mudanya",20,1,40.37526,28.88379,1273953,""],["Mustafakemalpaşa",20,1,40.03505,28.41327,1273947,"Kirmasti;Kremaste"],["Nilüfer",20,1,40.217,28.98479,1273952,""],["Orhaneli",20,1,39.90266,28.98669,1273951,"Beyce"],["Orhangazi",20,1,40.49554,29.31083,1273933,""],["Osmangazi",20,1,40.19822,29.06121,1273954,""],["Yenişehir",20,1,40.26263,29.65219,1273936,""],["Yıldırım",20,1,40.18664,29.12819,1273955,""],["Ayvacık",21,1,39.60119,26.40313,1815261,""],["Bayramiç",21,1,39.80862,26.613,1816956,""],["Biga",21,1,40.22698,27.24284,1593709,""],["Bozcaada",21,1,39.83473,26.07019,1815262,""],["Çan",21,1,40.02895,27.05116,1816958,""],["Çanakkale Merkez",21,1,40.14627,26.40289,1816280,""],["Eceabat",21,1,40.18521,26.3591,1815219,"Maydos"],["Ezine",21,1,39.7857,26.34339,1816957,""],["Gelibolu",21,1,40.51315,26.69635,1815220,"Callipolis;Gallipoli"],["Gökçeada",21,1,40.16148,25.83967,1815263,"İmroz"],["Lapseki",21,1,40.26739,26.79743,1815245,"Lampsakos"],["Yenice",21,1,39.92975,27.25554,1589927,""],["Atkaracalar",22,1,40.81614,33.07539,1647150,""],["Bayramören",22,1,40.94307,33.20396,1647148,"Bayramviran"],["Çankırı Merkez",22,1,40.59719,33.62127,1647154,"Çankırı"],["Çerkeş",22,1,40.81132,32.89094,1647157,""],["Eldivan",22,1,40.53068,33.49662,1647153,""],["Ilgaz",22,1,40.92489,33.62534,1647151,"Koçhisar;Olgassys"],["Kızılırmak",22,1,40.34598,33.98724,1647156,"İnallıballı"],["Korgun",22,1,40.73484,33.51849,1647147,""],["Kurşunlu",22,1,40.84072,33.26135,1647155,""],["Orta",22,1,40.62703,33.10775,1647152,""],["Şabanözü",22,1,40.48316,33.28262,1647158,""],["Yapraklı",22,1,40.75709,33.77877,1647149,""],["Alaca",23,1,40.16901,34.84148,1331281,""],["Bayat",23,1,40.64457,34.25666,1331277,""],["Boğazkale",23,1,40.02154,34.60923,1331282,"Boğazköy"],["Çorum Merkez",23,1,40.64523,34.99986,1331279,""],["Dodurga",23,1,40.85531,34.81033,1330571,""],["İskilip",23,1,40.73069,34.47101,1331274,""],["Kargı",23,1,41.13275,34.49122,1331194,""],["Laçin",23,1,40.78625,34.90334,1331275,""],["Mecitözü",23,1,40.52059,35.29534,1331283,""],["Oğuzlar",23,1,40.75337,34.70433,1331280,""],["Ortaköy",23,1,40.28396,35.24782,1331276,""],["Osmancık",23,1,40.97148,34.80104,1331195,"Aflanos"],["Sungurlu",23,1,40.16382,34.37534,1331278,""],["Uğurludağ",23,1,40.44631,34.45249,1331284,"Kızılören"],["Acıpayam",24,1,37.42738,29.35051,1605790,""],["Babadağ",24,1,37.80771,28.85638,1606200,"Beşikkaya;Kadıkeriyesi;Kadıköy"],["Baklan",24,1,37.97668,29.60697,1606207,""],["Bekilli",24,1,38.22949,29.42082,1606203,""],["Beyağaç",24,1,37.23568,28.89603,1606209,""],["Bozkurt",24,1,37.82247,29.60729,1606199,""],["Buldan",24,1,38.04424,28.83267,1606204,""],["Çal",24,1,38.08135,29.39729,1606205,""],["Çameli",24,1,37.07611,29.34472,1605791,""],["Çardak",24,1,37.82755,29.67339,1606202,""],["Çivril",24,1,38.30059,29.73738,1606210,""],["Güney",24,1,38.15393,29.06522,1606208,""],["Honaz",24,1,37.75239,29.2697,1606206,""],["Kale",24,1,37.43257,28.77482,1607200,""],["Merkezefendi",24,1,37.78439,29.08417,1606211,""],["Pamukkale",24,1,37.91656,29.12231,1606201,""],["Sarayköy",24,1,37.92443,28.92308,1606212,""],["Serinhisar",24,1,37.58013,29.26389,3446022,""],["Tavas",24,1,37.57293,29.07126,1605440,""],["Bağlar",25,1,37.91732,40.20829,1665230,""],["Bismil",25,1,37.84812,40.66344,1357023,""],["Çermik",25,1,38.13549,39.44968,1665601,""],["Çınar",25,1,37.72368,40.41511,1404649,"Melkis;Akpınar;Hanakpınar"],["Çüngüş",25,1,38.21174,39.28817,1665602,""],["Dicle",25,1,38.37281,40.07182,1846360,""],["Eğil",25,1,38.25755,40.08452,1846361,""],["Ergani",25,1,38.11673,39.74854,1354885,""],["Hani",25,1,38.41899,40.39204,1846362,""],["Hazro",25,1,38.25383,40.78085,1842158,""],["Kayapınar",25,1,37.94378,40.18458,1665231,""],["Kocaköy",25,1,38.29057,40.50435,1354018,"Karas;Karaz"],["Kulp",25,1,38.50043,41.012,1842159,""],["Lice",25,1,38.46031,40.64769,1846363,""],["Silvan",25,1,38.14115,41.00561,1842160,""],["Sur",25,1,37.91107,40.23665,1664708,""],["Yenişehir",25,1,37.92005,40.2299,1665091,""],["Akçakoca",26,1,41.08823,31.12398,1393955,""],["Cumayeri",26,1,40.87469,30.95041,1393949,""],["Çilimli",26,1,40.89325,31.04663,1393950,""],["Düzce Merkez",26,1,40.83915,31.15954,1393953,"Düzce"],["Gölyaka",26,1,40.77672,30.99644,1393951,""],["Gümüşova",26,1,40.84658,30.9386,1393956,""],["Kaynaşlı",26,1,40.7721,31.3192,1393952,""],["Yığılca",26,1,40.96,31.44467,1393954,""],["Edirne Merkez",27,1,41.67593,26.55872,1834221,"Edirne"],["Enez",27,1,40.72503,26.08457,1834460,""],["Havsa",27,1,41.5493,26.82056,1834461,""],["İpsala",27,1,40.92171,26.38398,1834586,""],["Keşan",27,1,40.85488,26.63031,1277696,""],["Lalapaşa",27,1,41.83904,26.7361,1833421,""],["Meriç",27,1,41.19134,26.42008,1834584,""],["Süloğlu",27,1,41.7657,26.90801,1834222,"Süleoğlu;Selyolu;Selyoli"],["Uzunköprü",27,1,41.26259,26.6856,1834585,""],["Ağın",28,1,38.94391,38.71398,1830505,""],["Alacakaya",28,1,38.46217,39.86252,1829615,""],["Arıcak",28,1,38.56343,40.1345,1829616,""],["Baskil",28,1,38.56146,38.65776,1830506,""],["Elâzığ Merkez",28,1,38.67472,39.22271,1830507,"Elazığ"],["Karakoçan",28,1,38.99612,40.06214,1829562,"Tepe"],["Keban",28,1,38.76577,38.75985,1830508,""],["Kovancılar",28,1,38.71893,39.86591,1829599,""],["Maden",28,1,38.39323,39.67023,1830509,""],["Palu",28,1,38.69348,39.92888,1829617,""],["Sivrice",28,1,38.40647,39.17694,1830510,""],["Çayırlı",29,1,39.80408,40.03718,1754250,""],["Erzincan Merkez",29,1,39.74676,39.49103,1754243,"Erzincan"],["İliç",29,1,39.45641,38.56483,1754244,""],["Kemah",29,1,39.60049,39.03539,1754245,"Kemakh;Gamakh;Kamacha;Kamachon;Κάμαχα;Κάμαχον"],["Kemaliye",29,1,39.2621,38.49653,1754246,"Eğin"],["Otlukbeli",29,1,39.97195,40.02168,1754247,"Karakulak"],["Refahiye",29,1,39.90275,38.76817,1754248,""],["Tercan",29,1,39.77649,40.383,1754249,""],["Üzümlü",29,1,39.71011,39.70103,1754251,""],["Aşkale",30,1,39.92172,40.69431,1832853,""],["Aziziye",30,1,39.94547,41.10601,1832781,"Ilıca;Çêrmik;Ջերմուկ"],["Çat",30,1,39.61195,40.97742,1832479,""],["Hınıs",30,1,39.35849,41.70033,1831341,""],["Horasan",30,1,40.04001,42.16901,1832453,"Xuristan"],["İspir",30,1,40.48338,40.99996,1832625,""],["Karaçoban",30,1,39.35049,42.11163,1832452,""],["Karayazı",30,1,39.70167,42.14312,1832451,"Bayraktar"],["Köprüköy",30,1,39.97064,41.87279,1832469,"Avnîk;Kamurj"],["Narman",30,1,40.3452,41.87114,1832937,"İd;İdi"],["Oltu",30,1,40.54594,41.99598,1832682,""],["Olur",30,1,40.82682,42.13324,1832462,""],["Palandöken",30,1,39.887,41.27059,1832938,""],["Pasinler",30,1,39.97731,41.67449,1832939,"Hasankale"],["Pazaryolu",30,1,40.41431,40.77383,1832624,""],["Şenkaya",30,1,40.56114,42.34525,1832461,"Örtülü"],["Tekman",30,1,39.64675,41.50938,1832940,""],["Tortum",30,1,40.29708,41.55083,1832941,"托尔图姆"],["Uzundere",30,1,40.53268,41.54833,1832683,""],["Yakutiye",30,1,39.91833,41.27939,1832942,""],["Alpu",31,1,39.76584,30.95836,1238927,""],["Beylikova",31,1,39.69222,31.20756,1238933,"Beylikahır"],["Çifteler",31,1,39.37574,31.03787,1238932,"Çıfıtlar"],["Günyüzü",31,1,39.38427,31.80968,1238928,"Kozağacı"],["Han",31,1,39.15843,30.86344,1238925,"Husrevpaşa;Barçınlı;Barçınhanı"],["İnönü",31,1,39.81604,30.14275,1238922,""],["Mahmudiye",31,1,39.4947,30.98755,1238923,""],["Mihalgazi",31,1,40.02639,30.57823,1238929,"Gümele"],["Mihalıççık",31,1,39.86664,31.49607,1238921,""],["Odunpazarı",31,1,39.76555,30.52376,1238924,""],["Sarıcakaya",31,1,40.03895,30.61895,1238926,""],["Seyitgazi",31,1,39.44432,30.69602,1238930,""],["Sivrihisar",31,1,39.45103,31.5368,1238931,""],["Tepebaşı",31,1,39.78099,30.51405,1687970,""],["Araban",32,1,37.42529,37.68942,1808031,""],["İslahiye",32,1,37.02511,36.63313,1808098,""],["Karkamış",32,1,36.83198,37.99945,1808093,"Kargamış"],["Nizip",32,1,37.01011,37.7972,1808094,""],["Nurdağı",32,1,37.17791,36.74094,1808095,""],["Oğuzeli",32,1,36.96511,37.50855,1808096,"Kızılhisar"],["Şahinbey",32,1,37.05759,37.3794,1808099,""],["Şehitkamil",32,1,37.07276,37.39498,1808100,""],["Yavuzeli",32,1,37.31787,37.56694,1808097,"Cingife"],["Alucra",33,1,40.3748,38.79053,1835980,"Mesudiye"],["Bulancak",33,1,40.93892,38.23188,1835981,""],["Çamoluk",33,1,40.13517,38.73398,1806690,""],["Çanakçı",33,1,40.91699,39.00932,1835993,""],["Dereli",33,1,40.73904,38.44913,1835982,"Dölçukuru"],["Doğankent",33,1,40.80992,38.91473,1835983,"Manastırbükü;Harşit;Xarşid"],["Espiye",33,1,40.94832,38.71172,1835984,"Zefre;Zephyrion"],["Eynesil",33,1,41.06469,39.1434,1835985,"Ayvasil"],["Giresun Merkez",33,1,40.91763,38.38415,1835986,"Kerasunt"],["Görele",33,1,41.03352,38.99862,1835987,""],["Güce",33,1,40.89403,38.80803,1835988,""],["Keşap",33,1,40.91515,38.51386,1835989,"Kassiópê"],["Piraziz",33,1,40.95257,38.12476,1835990,"Abdal;Abdalırum"],["Şebinkarahisar",33,1,40.2886,38.42361,1806620,"Şebin Karahisar;Karahisar-ı Şarki"],["Tirebolu",33,1,41.0072,38.81463,1835991,"Tireboli"],["Yağlıdere",33,1,40.86054,38.62516,1835992,""],["Gümüşhane Merkez",34,1,40.46178,39.47573,1835700,"Gümüşhane"],["Kelkit",34,1,40.12552,39.43598,1835701,""],["Köse",34,1,40.20962,39.65302,1835702,""],["Kürtün",34,1,40.70186,39.08571,1835703,"Uluköy"],["Şiran",34,1,40.18983,39.12523,1835704,""],["Torul",34,1,40.55766,39.29264,1835646,""],["Çukurca",35,1,37.24682,43.61104,1776630,"Çal"],["Derecik",35,1,37.08128,44.31193,9218922,""],["Hakkari Merkez",35,1,37.5767,43.73779,1381572,"Hakkari;Çölemerik"],["Şemdinli",35,1,37.30676,44.57251,1381574,""],["Yüksekova",35,1,37.57177,44.28217,1381573,""],["Altınözü",36,1,36.11434,36.24956,1240897,"Kuseyr"],["Antakya",36,1,36.20365,36.16376,1240898,""],["Arsuz",36,1,36.41257,35.88654,3664512,"Uluçınar"],["Belen",36,1,36.49167,36.19445,1240901,""],["Defne",36,1,36.19519,36.14766,3663389,""],["Dörtyol",36,1,36.86009,36.3024,1240902,"Umraniye;Çokmerzimen;Çork' Marzman"],["Erzin",36,1,36.95588,36.19911,1240894,""],["Hassa",36,1,36.80011,36.51722,1240899,""],["İskenderun",36,1,36.59023,36.17104,1240891,"Alexandretta;Scanderoon"],["Kırıkhan",36,1,36.49896,36.36217,1240900,""],["Kumlu",36,1,36.36479,36.45409,1240893,""],["Payas",36,1,36.75593,36.2152,3664639,"Yakacık"],["Reyhanlı",36,1,36.28453,36.50649,1240895,""],["Samandağ",36,1,36.08516,35.97994,1240896,"Samandağı;Süveydiye"],["Yayladağı",36,1,35.90295,36.0626,1240892,""],["Aralık",37,1,39.8737,44.51604,1251329,"Başköy;Başkend"],["Iğdır Merkez",37,1,39.92188,44.0468,1251330,""],["Karakoyunlu",37,1,39.97115,44.17366,1251331,""],["Tuzluca",37,1,40.04022,43.66379,1251328,"Elîdizk;Koğb;Kulp"],["Aksu",38,1,37.73734,31.17588,1601952,"Yenice;Anamas"],["Atabey",38,1,37.95093,30.63741,1827186,"Agras;Agros;Agrai;Agrôn"],["Eğirdir",38,1,37.87443,30.85004,1827187,"Eğridir;Prostanna"],["Gelendost",38,1,38.12147,31.01371,1827188,"Gelandos;Galandos;Gelendos;Kelainai"],["Gönen",38,1,37.95754,30.51286,1827189,"Konánês;Konána;Conana"],["Isparta Merkez",38,1,37.76367,30.55506,1827190,"Isparta;Hamidabad;Isbarta;Sabarta;Baris;Βάρις;Σπάρτη της Πισιδίας;Βάρη"],["Keçiborlu",38,1,37.90101,30.25732,1827191,""],["Senirkent",38,1,38.1078,30.55035,1827192,""],["Sütçüler",38,1,37.49499,30.98056,1827193,"Cebel;Bavlu;Bavli;Pavli"],["Şarkikaraağaç",38,1,38.08071,31.36609,1827196,"Şarkîkaraağaç;Karaağaç;Kara Agatch"],["Uluborlu",38,1,38.07874,30.44918,1827194,"Oluborlu;Borlu"],["Yalvaç",38,1,38.30029,31.17435,1827195,"Yalovaç;Jalowatsch;Antiokhia;Antiochien;Antiochia"],["Yenişarbademli",38,1,37.70727,31.38784,10012274,"Yenişar Bademli"],["Adalar",39,1,40.87417,29.12933,963209,"Prens Adaları;İstanbul Adaları;Kızıl Adalar"],["Arnavutköy",39,1,41.18447,28.74124,1766093,""],["Ataşehir",39,1,40.99294,29.11352,1276672,""],["Avcılar",39,1,40.97994,28.72167,1766094,""],["Bağcılar",39,1,41.03455,28.85676,1766098,""],["Bahçelievler",39,1,41.00305,28.86577,1766095,""],["Bakırköy",39,1,40.97826,28.87445,1766096,""],["Başakşehir",39,1,41.10758,28.79507,1766099,""],["Bayrampaşa",39,1,41.03455,28.91184,1766097,""],["Beşiktaş",39,1,41.04285,29.00753,1765893,""],["Beykoz",39,1,41.1343,29.09204,1276910,""],["Beylikdüzü",39,1,41.00381,28.63729,1766100,""],["Beyoğlu",39,1,41.02842,28.97368,1765892,""],["Büyükçekmece",39,1,41.02165,28.57976,1275387,""],["Çatalca",39,1,41.14368,28.46052,1275389,""],["Çekmeköy",39,1,41.03516,29.17391,1276034,""],["Esenler",39,1,41.03762,28.88245,1766101,""],["Esenyurt",39,1,41.03429,28.68011,1766102,""],["Eyüpsultan",39,1,41.04784,28.93274,1766103,"Eyüp"],["Fatih",39,1,41.01928,28.94793,1766104,""],["Gaziosmanpaşa",39,1,41.05783,28.91225,1766105,""],["Güngören",39,1,41.02528,28.87265,1766106,"Vidos"],["Kadıköy",39,1,40.9913,29.02456,1276548,""],["Kâğıthane",39,1,41.08121,28.97302,1765894,""],["Kartal",39,1,40.8885,29.18589,1276013,""],["Küçükçekmece",39,1,40.99187,28.7712,7786498,""],["Maltepe",39,1,40.92475,29.13108,1276407,""],["Pendik",39,1,40.87687,29.23497,1276011,""],["Sancaktepe",39,1,40.99052,29.22886,1276014,""],["Sarıyer",39,1,41.16858,29.05726,1765895,""],["Silivri",39,1,41.07425,28.24817,1275379,""],["Sultanbeyli",39,1,40.96702,29.26713,1276012,""],["Sultangazi",39,1,41.10433,28.86144,1766108,""],["Şile",39,1,41.17441,29.61252,1275310,""],["Şişli",39,1,41.06379,28.98316,1765896,""],["Tuzla",39,1,40.81617,29.30342,1276010,""],["Ümraniye",39,1,41.02564,29.0963,1276890,""],["Üsküdar",39,1,41.02655,29.01513,1276889,""],["Zeytinburnu",39,1,40.98987,28.90375,1766109,""],["Aliağa",40,1,38.80343,26.97137,1268453,""],["Balçova",40,1,38.39531,27.05787,1269253,""],["Bayındır",40,1,38.22003,27.64837,1841223,""],["Bayraklı",40,1,38.46508,27.16336,1268481,""],["Bergama",40,1,39.11895,27.17736,1819082,""],["Beydağ",40,1,38.08703,28.21069,1823316,""],["Bornova",40,1,38.46619,27.21919,1269252,"Bîrûnabad;Burnova;Burnava"],["Buca",40,1,38.38349,27.16865,1269254,""],["Çeşme",40,1,38.3244,26.30296,1268454,""],["Çiğli",40,1,38.49438,27.06164,1268482,""],["Dikili",40,1,39.07497,26.88925,1819083,""],["Foça",40,1,38.66892,26.75477,1268452,""],["Gaziemir",40,1,38.32133,27.12693,1269251,""],["Güzelbahçe",40,1,38.37552,26.87555,1269194,""],["Karabağlar",40,1,38.39899,27.12693,1269256,""],["Karaburun",40,1,38.63544,26.5098,1269193,""],["Karşıyaka",40,1,38.4554,27.11962,1268483,""],["Kemalpaşa",40,1,38.42757,27.41643,1269520,"Nif;Nymphaíon"],["Kınık",40,1,39.0876,27.38048,1820958,""],["Kiraz",40,1,38.23037,28.20158,1823317,""],["Konak",40,1,38.41872,27.12827,1269255,""],["Menderes",40,1,38.25516,27.13814,1269196,""],["Menemen",40,1,38.61139,27.0718,1268484,""],["Narlıdere",40,1,38.39544,27.0011,1269257,""],["Ödemiş",40,1,38.22815,27.97725,1823318,""],["Seferihisar",40,1,38.19503,26.83422,1269195,"Sivrihisar"],["Selçuk",40,1,37.94796,27.3685,1841225,""],["Tire",40,1,38.0895,27.73182,1841226,""],["Torbalı",40,1,38.14998,27.36164,1269519,""],["Urla",40,1,38.32282,26.7673,1269192,"烏爾拉縣"],["Afşin",41,1,38.24385,36.91529,1341117,"Yarpuz;Arabissos;Efsus;Ephesós"],["Andırın",41,1,37.57502,36.35525,1336189,"Andirin"],["Çağlayancerit",41,1,37.74997,37.29278,1340567,""],["Dulkadiroğlu",41,1,37.57977,36.93124,3671448,""],["Ekinözü",41,1,38.00904,37.10475,1341116,""],["Elbistan",41,1,38.20223,37.1903,1341120,""],["Göksun",41,1,38.02131,36.49456,1335884,"Kokussos;Kokusus;Cocussus;Kokson;Köksün"],["Nurhak",41,1,37.98722,37.41322,1340568,""],["Onikişubat",41,1,37.57776,36.92374,3671449,""],["Pazarcık",41,1,37.48949,37.29352,1341119,""],["Türkoğlu",41,1,37.38648,36.84742,1341115,""],["Eflani",42,1,41.42294,32.95819,1245156,""],["Eskipazar",42,1,40.94467,32.53142,1245155,"Mecidiye"],["Karabük Merkez",42,1,41.19554,32.62312,1245154,""],["Ovacık",42,1,41.07589,32.92001,1245157,""],["Safranbolu",42,1,41.24567,32.69296,1245158,""],["Yenice",42,1,41.20067,32.32793,1245153,"耶尼傑"],["Ayrancı",43,1,37.36021,33.68938,1477818,"Osmaniye"],["Başyayla",43,1,36.75303,32.67985,1446934,""],["Ermenek",43,1,36.6389,32.88887,1446437,"Ermenak;Germanicopolis"],["Karaman Merkez",43,1,37.18085,33.21946,1477819,""],["Kazımkarabekir",43,1,37.22653,32.95826,1477820,"Kazım Karabekir;Gaferiyat;Gafferiyat;Kâfiriyat;Pyrgoi"],["Sarıveliler",43,1,36.69853,32.61822,1446935,""],["Akyaka",44,1,40.74001,43.62381,1838389,"Kızılcakçak;Şöregel"],["Arpaçay",44,1,40.84643,43.32901,1838390,""],["Digor",44,1,40.37651,43.41195,1838391,"Tekor"],["Kağızman",44,1,40.14068,43.12046,1838393,""],["Kars Merkez",44,1,40.60708,43.09475,1838392,""],["Sarıkamış",44,1,40.33374,42.58947,1838394,""],["Selim",44,1,40.46407,42.79084,1838395,""],["Susuz",44,1,40.77923,43.12869,1838396,"Cilavuz"],["Abana",45,1,41.9785,34.00772,1801985,""],["Ağlı",45,1,41.68715,33.55379,1801988,""],["Araç",45,1,41.2412,33.32493,1801986,""],["Azdavay",45,1,41.64208,33.30094,1801987,""],["Bozkurt",45,1,41.9588,34.01263,1801989,""],["Cide",45,1,41.89157,33.00371,1801990,""],["Çatalzeytin",45,1,41.95311,34.22268,1801998,""],["Daday",45,1,41.47516,33.46375,1801991,""],["Devrekani",45,1,41.67902,33.92429,1801992,""],["Doğanyurt",45,1,42.0056,33.46046,1801993,""],["Hanönü",45,1,41.62557,34.468,1426790,"Gökçeağaç"],["İhsangazi",45,1,41.20401,33.55592,1801999,""],["İnebolu",45,1,41.97858,33.7599,1802000,""],["Kastamonu Merkez",45,1,41.37654,33.77701,1801994,"Kastamonu;Tumana"],["Küre",45,1,41.80588,33.71026,1801995,""],["Pınarbaşı",45,1,41.6036,33.11088,1801996,""],["Seydiler",45,1,41.61885,33.71863,1801997,""],["Şenpazar",45,1,41.8086,33.23287,1802001,""],["Taşköprü",45,1,41.50748,34.21283,1426789,""],["Tosya",45,1,40.99272,34.05913,1781114,""],["Akkışla",46,1,39.00146,36.17099,1798518,""],["Bünyan",46,1,38.84582,35.85774,1798519,""],["Develi",46,1,38.38793,35.4901,1798542,""],["Felahiye",46,1,39.09071,35.56749,1797399,""],["Hacılar",46,1,38.64427,35.44977,1797158,""],["İncesu",46,1,38.62338,35.18382,1797157,""],["Kocasinan",46,1,38.73626,35.49498,1797400,""],["Melikgazi",46,1,38.71991,35.50566,1797146,""],["Özvatan",46,1,39.10593,35.69921,1798521,""],["Pınarbaşı",46,1,38.72145,36.39413,1798306,""],["Sarıoğlan",46,1,39.07706,35.96725,1798520,""],["Sarız",46,1,38.48024,36.49703,1731539,""],["Talas",46,1,38.69295,35.54946,1797260,"Mutalaske;Mutalaski;Tallas"],["Tomarza",46,1,38.44769,35.80091,1798307,""],["Yahyalı",46,1,38.10034,35.3541,1798543,""],["Yeşilhisar",46,1,38.35228,35.08868,1798544,""],["Bahşılı",47,1,39.81325,33.47179,1251200,""],["Balışeyh",47,1,39.90972,33.71834,1251198,"Balışıh"],["Çelebi",47,1,39.4637,33.52441,1251085,""],["Delice",47,1,39.94552,34.0313,1251197,""],["Karakeçili",47,1,39.59321,33.378,1251090,"Karakeçeli"],["Keskin",47,1,39.67399,33.61517,1251131,"Denek madeni"],["Kırıkkale Merkez",47,1,39.84105,33.50585,1251199,""],["Sulakyurt",47,1,40.15768,33.71567,1251201,"Yukarı Şamil;Yukarı Şamlı;Yukarışamı;Şeyhşami-i Kebîr"],["Yahşihan",47,1,39.84975,33.45242,1251196,""],["Babaeski",48,1,41.43026,27.09178,1835616,""],["Demirköy",48,1,41.87947,27.80028,1835617,"Samokofçuk"],["Kırklareli Merkez",48,1,41.73702,27.22355,1834227,"Kırkkilise"],["Kofçaz",48,1,41.94496,27.15785,1834226,"Keşirlik"],["Lüleburgaz",48,1,41.40414,27.35547,1835618,""],["Pehlivanköy",48,1,41.34704,26.92025,1835619,"Pavli"],["Pınarhisar",48,1,41.66331,27.54504,1835620,""],["Vize",48,1,41.57287,27.76704,1835621,"Byzia;Bizye;Bida;Biza"],["Akçakent",49,1,39.62502,34.09622,1830535,"Şehricedit"],["Akpınar",49,1,39.44797,33.96393,1830534,""],["Boztepe",49,1,39.27161,34.26399,1830536,""],["Çiçekdağı",49,1,39.6036,34.4158,1830539,"Mecidiye"],["Kaman",49,1,39.3589,33.7244,1830537,""],["Kırşehir Merkez",49,1,39.14611,34.16056,1830538,""],["Mucur",49,1,39.05987,34.38001,1721351,""],["Elbeyli",50,1,36.67504,37.46687,1240869,""],["Kilis Merkez",50,1,36.71656,37.11461,1240868,""],["Musabeyli",50,1,36.88613,36.91559,1240870,""],["Polateli",50,1,36.84387,37.13732,1240867,"Güldüzü;Ispanak"],["Başiskele",51,1,40.71293,29.9287,1211497,""],["Çayırova",51,1,40.83369,29.38151,1211204,"Güzeltepe"],["Darıca",51,1,40.75748,29.38406,1211490,""],["Derince",51,1,40.75745,29.83076,1211495,""],["Dilovası",51,1,40.77561,29.5261,1211488,""],["Gebze",51,1,40.80067,29.43177,1211496,"Dakibyza;Libyssa;Gekbuze;Ghviza;Gavize"],["Gölcük",51,1,40.71692,29.81959,1211494,""],["İzmit",51,1,40.77211,29.95056,1211493,""],["Kandıra",51,1,41.07039,30.15233,1211491,""],["Karamürsel",51,1,40.69125,29.61659,1211489,""],["Kartepe",51,1,40.74544,30.01128,1211033,""],["Körfez",51,1,40.76076,29.78394,1211492,""],["Ahırlı",52,1,37.23871,32.11895,1250964,""],["Akören",52,1,37.45233,32.37252,1250957,"Akviran"],["Akşehir",52,1,38.36041,31.45894,1250956,"Akschehr;Akshehr;Philomêlion;Philomelium"],["Altınekin",52,1,38.30731,32.86915,1250963,"Zıvarık"],["Beyşehir",52,1,37.68023,31.72284,1250954,"Beğşehr;Bey Sheher;Bey Shehr;Káralis;Karalia;Karallia"],["Bozkır",52,1,37.18987,32.2472,1250955,"Leontopolis"],["Cihanbeyli",52,1,38.65899,32.92373,1250971,"Mürseliefendi;Esbkeşan"],["Çeltik",52,1,39.0234,31.79062,1250965,""],["Çumra",52,1,37.57133,32.78118,280991,""],["Derbent",52,1,37.99177,31.99814,1250966,""],["Derebucak",52,1,37.3915,31.51068,1250970,""],["Doğanhisar",52,1,38.14602,31.67686,1250968,""],["Emirgazi",52,1,37.90355,33.83595,1250953,""],["Ereğli",52,1,37.51407,34.04734,1250945,"Heraclea;Herakleia;Herakleia Kybistra;Kybistra;Cybistra;Κύβιστρα;Ήράκλεια"],["Güneysınır",52,1,37.29807,32.72114,1250948,""],["Hadim",52,1,36.98609,32.4558,1250950,"Aşağıhadım;Hadım"],["Halkapınar",52,1,37.4335,34.18661,1250949,"Zanapa"],["Hüyük",52,1,37.95478,31.59733,1250974,"Höyük;Kıreli;Kirili"],["Ilgın",52,1,38.26627,31.91997,1250973,""],["Kadınhanı",52,1,38.24005,32.21221,1250962,"Saideli"],["Karapınar",52,1,37.72245,33.49984,1250961,"Sultaniye;Hyda;Hyde"],["Karatay",52,1,37.87104,32.50304,1250951,""],["Kulu",52,1,39.09031,33.08053,1250969,""],["Meram",52,1,37.86795,32.49465,1250958,""],["Sarayönü",52,1,38.48976,32.45369,1250960,""],["Selçuklu",52,1,37.87687,32.48739,1250972,""],["Seydişehir",52,1,37.46437,31.94563,1250967,""],["Taşkent",52,1,36.92392,32.49262,1250946,"Pirlerkondu"],["Tuzlukçu",52,1,38.47292,31.62706,1250959,""],["Yalıhüyük",52,1,37.30057,32.08542,1250952,"Yalıhöyük"],["Yunak",52,1,38.81086,31.73801,1250947,""],["Altıntaş",53,1,39.06035,30.10758,1824948,"Altuntaş;Kurtköy"],["Aslanapa",53,1,39.21522,29.86963,1824949,"Gireği"],["Çavdarhisar",53,1,39.19439,29.61952,1824811,""],["Domaniç",53,1,39.8014,29.61185,1671338,""],["Dumlupınar",53,1,38.85436,29.97764,1824950,"Dondupınar"],["Emet",53,1,39.34146,29.25859,1824831,""],["Gediz",53,1,38.98984,29.39396,1668902,""],["Hisarcık",53,1,39.25051,29.23129,1824832,""],["Kütahya Merkez",53,1,39.41991,29.98579,1824951,""],["Pazarlar",53,1,38.99463,29.12312,1669548,""],["Simav",53,1,39.08867,28.98001,1593755,""],["Şaphane",53,1,39.02541,29.21995,1669549,""],["Tavşanlı",53,1,39.54512,29.49553,1824952,""],["Akçadağ",54,1,38.34436,37.97113,1826235,""],["Arapgir",54,1,39.04224,38.48983,1826363,"Daskuza;Arapkir"],["Arguvan",54,1,38.78206,38.26429,1826364,""],["Battalgazi",54,1,38.42505,38.3655,1826542,""],["Darende",54,1,38.55731,37.49265,1826260,"Timelkia;Tiranda;Tiryandafil;Derindere"],["Doğanşehir",54,1,38.09341,37.87844,1825945,"Muhacîr"],["Doğanyol",54,1,38.30995,39.03808,1246231,""],["Hekimhan",54,1,38.81651,37.9307,1826311,""],["Kale",54,1,38.4175,38.76871,1826120,"Îzolî"],["Kuluncak",54,1,38.88486,37.67074,1826312,"Tirsekan;Ayvalı"],["Pütürge",54,1,38.19734,38.87023,1246232,"Pötürge"],["Yazıhan",54,1,38.59567,38.18011,1826497,""],["Yeşilyurt",54,1,38.29549,38.24745,1826216,"Çırmıhtı"],["Ahmetli",55,1,38.5203,27.93858,1761487,""],["Akhisar",55,1,38.92405,27.84019,1822655,"Thyatira;Thyateira"],["Alaşehir",55,1,38.35075,28.51657,1822974,""],["Demirci",55,1,39.04742,28.65837,1821131,""],["Gölmarmara",55,1,38.71219,27.9157,1822723,""],["Gördes",55,1,38.93304,28.28865,1820450,""],["Kırkağaç",55,1,39.10994,27.67303,1758898,"克爾卡阿奇"],["Köprübaşı",55,1,38.74802,28.40295,1821042,""],["Kula",55,1,38.54689,28.64743,1821205,""],["Salihli",55,1,38.48606,28.139,1821255,""],["Sarıgöl",55,1,38.23823,28.69658,1822975,"萨勒格尔"],["Saruhanlı",55,1,38.73494,27.57192,1822901,""],["Selendi",55,1,38.74343,28.87021,1821206,""],["Soma",55,1,39.18517,27.60888,1758899,""],["Şehzadeler",55,1,38.64586,27.50284,1822900,""],["Turgutlu",55,1,38.50005,27.70842,1822902,"Kasaba"],["Yunusemre",55,1,38.60865,27.41946,3668268,"Yunus Emre"],["Artuklu",56,1,37.32098,40.72513,1693939,""],["Dargeçit",56,1,37.54595,41.7206,1361267,""],["Derik",56,1,37.3647,40.26988,1694026,""],["Kızıltepe",56,1,37.19166,40.5848,1694027,""],["Mazıdağı",56,1,37.47732,40.48649,1693976,"Şamrah;Mazudağı"],["Midyat",56,1,37.41527,41.37331,1692098,""],["Nusaybin",56,1,37.06674,41.21662,1692099,"Nisibis"],["Ömerli",56,1,37.40213,40.95388,1358708,"Mehsertê;Maserti"],["Savur",56,1,37.53684,40.88737,1849197,""],["Yeşilli",56,1,37.33961,40.82301,1693940,""],["Akdeniz",57,1,36.80206,34.63321,1827891,""],["Anamur",57,1,36.08032,32.83121,1827892,""],["Aydıncık",57,1,36.1452,33.32242,1827893,""],["Bozyazı",57,1,36.10482,32.97429,1827894,""],["Çamlıyayla",57,1,37.16654,34.59344,1626475,"Namrun;Lambron"],["Erdemli",57,1,36.60571,34.31029,1827895,""],["Gülnar",57,1,36.33866,33.39901,1442756,""],["Mezitli",57,1,36.74953,34.5307,1827896,""],["Mut",57,1,36.64342,33.43726,1442351,""],["Silifke",57,1,36.55917,33.83592,1442334,""],["Tarsus",57,1,36.91648,34.89515,1586057,""],["Toroslar",57,1,36.82076,34.61042,1626398,""],["Yenişehir",57,1,36.78228,34.59245,1827897,""],["Bodrum",58,1,37.0344,27.43065,1827275,"Halikarnassos"],["Dalaman",58,1,36.76721,28.80027,1827399,""],["Datça",58,1,36.72634,27.68739,1645432,""],["Fethiye",58,1,36.62212,29.11534,1827656,""],["Kavaklıdere",58,1,37.44563,28.36492,1624125,""],["Köyceğiz",58,1,36.9585,28.68894,1827377,""],["Marmaris",58,1,36.85225,28.27427,1827293,""],["Menteşe",58,1,37.21788,28.36459,1827294,"Muğla Merkez;Çardaklı"],["Milas",58,1,37.31627,27.77998,1827276,""],["Ortaca",58,1,36.8389,28.76542,1827378,""],["Seydikemer",58,1,36.64816,29.36218,3671798,"Kemer"],["Ula",58,1,37.10292,28.41637,1827295,""],["Yatağan",58,1,37.34167,28.13951,1613889,""],["Bulanık",59,1,39.09239,42.27083,1831009,""],["Hasköy",59,1,38.68262,41.68853,1831010,""],["Korkut",59,1,38.7388,41.783,1831011,"Til"],["Malazgirt",59,1,39.14614,42.54095,1831012,"Manzikert"],["Muş Merkez",59,1,38.73222,41.48989,1831013,""],["Varto",59,1,39.17209,41.45466,1831014,""],["Acıgöl",60,1,38.55016,34.50897,282353,"Topada;Tobada;Dobada"],["Avanos",60,1,38.71874,34.84687,281083,""],["Derinkuyu",60,1,38.37439,34.73362,281360,"Malakopi;Μαλακοπή;Melegob;Melegobi;Malakopaia"],["Gülşehir",60,1,38.74263,34.61926,282354,"Arapsun;Arabsun;Arebsun;Zoropassós;Αραβισός;Αραμπισόν;Ζοροπασσός;Ζωρόπασος;Ζοροπασσος"],["Hacıbektaş",60,1,38.94288,34.56088,281228,"Sulucakarahöyük;Sulucahöyük;Karahöyük"],["Kozaklı",60,1,39.21474,34.85321,281080,""],["Nevşehir Merkez",60,1,38.62504,34.71507,282342,""],["Ürgüp",60,1,38.63005,34.9116,281359,""],["Altunhisar",61,1,37.99901,34.37151,1249729,""],["Bor",61,1,37.89632,34.56273,1249728,"Μπορ"],["Çamardı",61,1,37.84054,35.0601,1249727,"Maden;Bereketlimaden;Bereketli Maden;Μπερεκετλί Μαντέν"],["Çiftlik",61,1,38.17497,34.4848,1249731,""],["Niğde Merkez",61,1,37.96985,34.67645,1249730,"Niğde"],["Ulukışla",61,1,37.54653,34.48427,1249726,"Hamidiye;Loûlon Kástron;Şücaeddin;Φαυστινούπολις"],["Akkuş",62,1,40.7925,37.01774,1839057,"Karakuş"],["Altınordu",62,1,40.97866,37.89643,1839066,""],["Aybastı",62,1,40.68462,37.39881,1839058,""],["Çamaş",62,1,40.90256,37.52811,1839069,""],["Çatalpınar",62,1,40.87899,37.45318,1839070,"Çatak"],["Çaybaşı",62,1,41.01719,37.09866,1806052,"Çilader"],["Fatsa",62,1,41.03088,37.50022,1839059,""],["Gölköy",62,1,40.68735,37.6156,1839060,""],["Gülyalı",62,1,40.96625,38.05858,1839061,"Abulhayr;Ebulhayr"],["Gürgentepe",62,1,40.78862,37.60086,1839062,""],["İkizce",62,1,41.05443,37.0778,1805920,"Laleli;Beyceli"],["Kabadüz",62,1,40.85981,37.89089,1806539,""],["Kabataş",62,1,40.75239,37.44993,1839063,"Karay"],["Korgan",62,1,40.82956,37.34414,1839064,""],["Kumru",62,1,40.87198,37.26182,1839065,""],["Mesudiye",62,1,40.46356,37.77357,1806483,""],["Perşembe",62,1,41.03681,37.71288,1839067,""],["Ulubey",62,1,40.87303,37.75854,1839068,""],["Ünye",62,1,41.12624,37.28536,1806116,""],["Bahçe",63,1,37.20421,36.58205,1248429,""],["Düziçi",63,1,37.24012,36.45341,1248436,"Haruniye"],["Hasanbeyli",63,1,37.13093,36.55554,1248432,""],["Kadirli",63,1,37.37396,36.09745,1248435,""],["Osmaniye Merkez",63,1,37.07336,36.25077,1248433,""],["Sumbas",63,1,37.45362,36.02476,1248434,"Sunbas"],["Toprakkale",63,1,37.06734,36.14579,1248430,"Til Hamdun;Tell Hamdûn"],["Ardeşen",64,1,41.19188,40.98942,1725592,""],["Çamlıhemşin",64,1,41.04557,41.0057,1838683,"Aşağı Vice;Vicealtı"],["Çayeli",64,1,41.08783,40.7237,1838684,"Yenipazar;Murçiva;Mapavri"],["Derepazarı",64,1,41.02433,40.42158,1838677,"Filandoz;Filyandos"],["Fındıklı",64,1,41.27123,41.14142,1725593,""],["Güneysu",64,1,40.97715,40.61359,1838678,""],["Hemşin",64,1,41.04752,40.8988,1838679,"Tambur;Zuğa Ortaköy;Hamamaşén;Hamşén"],["İkizdere",64,1,40.77799,40.55957,1725548,""],["İyidere",64,1,41.01198,40.36097,1838685,""],["Kalkandere",64,1,40.92795,40.44251,1838680,"Karadere"],["Pazar",64,1,41.18026,40.88685,1838681,"Atina"],["Rize Merkez",64,1,40.95181,40.56021,1838682,"Rize"],["Adapazarı",65,1,40.77552,30.40203,1252526,""],["Akyazı",65,1,40.68142,30.62461,1252522,""],["Arifiye",65,1,40.71447,30.36212,1775177,""],["Erenler",65,1,40.75636,30.41089,1775571,""],["Ferizli",65,1,40.94018,30.48462,1252528,""],["Geyve",65,1,40.50905,30.29025,1252524,""],["Hendek",65,1,40.7955,30.74527,1252530,""],["Karapürçek",65,1,40.64218,30.53752,1252531,""],["Karasu",65,1,41.09561,30.69246,4161128,""],["Kaynarca",65,1,41.03405,30.30554,1252521,"Şeyhler"],["Kocaali",65,1,41.05428,30.85074,1252532,""],["Pamukova",65,1,40.50562,30.1693,1775627,""],["Sapanca",65,1,40.69161,30.26738,1775628,""],["Serdivan",65,1,40.76041,30.36296,6989045,""],["Söğütlü",65,1,40.90392,30.47166,1252523,""],["Taraklı",65,1,40.39658,30.49216,1252527,""],["19 Mayıs",66,1,41.49366,36.08105,1837369,"Ondokuzmayıs"],["Alaçam",66,1,41.60686,35.59733,1837360,""],["Asarcık",66,1,41.03603,36.23482,1837361,""],["Atakum",66,1,41.33226,36.27047,1837362,""],["Ayvacık",66,1,40.98906,36.63049,1837363,""],["Bafra",66,1,41.5666,35.90248,1837364,""],["Canik",66,1,41.26713,36.35563,1837365,""],["Çarşamba",66,1,41.19829,36.72702,1837374,""],["Havza",66,1,40.96606,35.66535,1837366,""],["İlkadım",66,1,41.2902,36.33468,1837375,""],["Kavak",66,1,41.07734,36.04314,1837367,""],["Ladik",66,1,40.90822,35.89457,1837368,""],["Salıpazarı",66,1,41.08129,36.82574,1837370,""],["Tekkeköy",66,1,41.2135,36.4578,1837371,""],["Terme",66,1,41.20904,36.97217,1837372,""],["Vezirköprü",66,1,41.14339,35.46047,1722709,""],["Yakakent",66,1,41.63295,35.53159,1837373,""],["Baykan",67,1,38.16287,41.78569,1246478,"Havil"],["Eruh",67,1,37.7506,42.18084,1246475,"Dihé"],["Kurtalan",67,1,37.92611,41.70019,1246476,""],["Pervari",67,1,37.9325,42.54799,1246474,""],["Siirt Merkez",67,1,37.92736,41.94218,1246473,""],["Şirvan",67,1,38.06179,42.02993,1246472,""],["Tillo",67,1,37.95006,42.01252,1246477,"Aydınlar"],["Ayancık",68,1,41.94607,34.58831,1428702,""],["Boyabat",68,1,41.46897,34.76723,1428709,""],["Dikmen",68,1,41.65162,35.26506,1428710,""],["Durağan",68,1,41.40477,35.18565,1428706,""],["Erfelek",68,1,41.87936,34.90805,1428707,""],["Gerze",68,1,41.80327,35.19962,1428705,""],["Saraydüzü",68,1,41.31357,34.81159,1428708,""],["Sinop Merkez",68,1,42.02658,35.15115,1428703,""],["Türkeli",68,1,41.9483,34.33959,1427183,""],["Akıncılar",69,1,40.07872,38.34684,1507008,"Ezbider;Adzbıder"],["Altınyayla",69,1,39.27167,36.75155,1742197,"Tonus;Dirmil"],["Divriği",69,1,39.37117,38.11554,1483861,"Tephrike"],["Doğanşar",69,1,40.21423,37.53651,1843703,""],["Gemerek",69,1,39.18312,36.0711,1335056,""],["Gölova",69,1,40.06129,38.60843,1507010,""],["Gürün",69,1,38.72133,37.27094,1731766,"Gurne;Gaurênê"],["Hafik",69,1,39.85459,37.38896,1742198,""],["İmranlı",69,1,39.876,38.11293,1503860,""],["Kangal",69,1,39.23566,37.39091,1482222,""],["Koyulhisar",69,1,40.30132,37.83228,1493876,""],["Sivas Merkez",69,1,39.75036,37.01452,1440079,"Sivas"],["Suşehri",69,1,40.16273,38.08557,1502459,"Enderes;Endires"],["Şarkışla",69,1,39.3505,36.4098,1335055,""],["Ulaş",69,1,39.44436,37.04123,1742199,""],["Yıldızeli",69,1,39.86672,36.60163,1438944,"Yenihan"],["Zara",69,1,39.8972,37.75907,1493364,""],["Akçakale",70,1,36.7884,38.93343,1747576,""],["Birecik",70,1,37.03153,37.98003,1747577,""],["Bozova",70,1,37.36196,38.52536,1747578,""],["Ceylanpınar",70,1,36.84332,40.05141,1747579,"Raselayn"],["Eyyübiye",70,1,37.14814,38.78247,3677452,""],["Halfeti",70,1,37.23092,37.94574,1747580,""],["Haliliye",70,1,37.16749,38.79556,1747584,""],["Harran",70,1,36.83868,39.19954,1747581,""],["Hilvan",70,1,37.58617,38.95469,1747582,"Karacürün"],["Karaköprü",70,1,37.20465,38.79585,3677455,""],["Siverek",70,1,37.75409,39.31774,1596129,""],["Suruç",70,1,36.97518,38.4243,1747583,""],["Viranşehir",70,1,37.23289,39.76201,1694298,""],["Beytüşşebap",71,1,37.60776,43.13473,1751837,"Beytüşebap"],["Cizre",71,1,37.33244,42.18547,1751838,""],["Güçlükonak",71,1,37.47116,41.91113,1751839,""],["İdil",71,1,37.34019,41.8924,1751842,""],["Silopi",71,1,37.24916,42.47075,1751840,""],["Şırnak Merkez",71,1,37.52196,42.45703,1751843,"Şirnah"],["Uludere",71,1,37.42138,42.93952,1751841,"Qileban;Guyan;Kılaban"],["Çerkezköy",72,1,41.28625,27.99947,1771126,"Çerkesköy"],["Çorlu",72,1,41.15909,27.80411,1771127,""],["Ergene",72,1,41.18774,27.76778,3525530,""],["Hayrabolu",72,1,41.21467,27.10818,1771120,""],["Kapaklı",72,1,41.32686,27.97615,3527588,"Kapakli"],["Malkara",72,1,40.89308,26.90238,1771121,""],["Marmaraereğlisi",72,1,40.96937,27.955,1771122,"Marmara Ereğlisi"],["Muratlı",72,1,41.17229,27.50151,1771123,""],["Saray",72,1,41.44268,27.9214,1771124,""],["Süleymanpaşa",72,1,40.97717,27.50385,1771125,"Süleymanpaşa İlçesi;Tekirdağ Merkez"],["Şarköy",72,1,40.61487,27.11219,1771128,""],["Almus",73,1,40.29504,37.04582,1804073,""],["Artova",73,1,40.12687,36.26253,1804176,""],["Başçiftlik",73,1,40.54691,37.16832,1802583,""],["Erbaa",73,1,40.6728,36.57151,1802575,""],["Niksar",73,1,40.59133,36.94349,1804071,"Nikisar;Neokaisária"],["Pazar",73,1,40.24545,36.23463,1804177,"Şorba;Çorba;Yabanabad"],["Reşadiye",73,1,40.39207,37.33832,1802584,""],["Sulusaray",73,1,39.9975,36.08361,1804160,"Sebastopolis"],["Tokat Merkez",73,1,40.32335,36.55216,1804178,""],["Turhal",73,1,40.38776,36.08339,1804179,""],["Yeşilyurt",73,1,39.99329,36.22913,1804161,"Arabacı Musa;Arabacımusa"],["Zile",73,1,40.23107,35.78701,1804180,""],["Akçaabat",74,1,41.02163,39.57067,1236156,"Platana;Polathane"],["Araklı",74,1,40.93582,40.05804,1236151,""],["Arsin",74,1,40.95373,39.93259,1236155,""],["Beşikdüzü",74,1,41.05273,39.22804,1236144,"Şarlı;Büyük Liman"],["Çarşıbaşı",74,1,41.08258,39.37849,1236159,""],["Çaykara",74,1,40.74786,40.24204,1236158,"Katoxor;Kataxor;Kadoxor;Kadaxor;Pazarcık"],["Dernekpazarı",74,1,40.79963,40.24789,1236146,"Kondi;Kondu;Çömlekçi"],["Düzköy",74,1,40.87383,39.42611,1236145,"Haçka"],["Hayrat",74,1,40.88917,40.36805,1236143,"Yerkesik;Humruk Kapan"],["Köprübaşı",74,1,40.80721,40.12424,1236149,""],["Maçka",74,1,40.81204,39.61272,1236152,"Cevizlik;Karídia"],["Of",74,1,40.94764,40.26941,1236154,""],["Ortahisar",74,1,41.00622,39.72576,1236157,""],["Sürmene",74,1,40.91277,40.11348,1236153,""],["Şalpazarı",74,1,40.94181,39.19384,1236160,"Ağasar"],["Tonya",74,1,40.88635,39.29081,1236148,""],["Vakfıkebir",74,1,41.04724,39.27619,1236150,""],["Yomra",74,1,40.95925,39.84712,1236147,""],["Çemişgezek",75,1,39.06286,38.91043,1829331,"Çemişkezek"],["Hozat",75,1,39.12493,39.16744,1829324,""],["Mazgirt",75,1,38.95192,39.71527,1829325,"Mezingirt;Medzgerd"],["Nazımiye",75,1,39.17943,39.82883,1829326,"Nazimiye;Nazmiye"],["Ovacık",75,1,39.35838,39.21445,1829327,""],["Pertek",75,1,38.86556,39.32765,1829328,""],["Pülümür",75,1,39.45776,39.99956,1829329,"Plumuri"],["Tunceli Merkez",75,1,39.10606,39.54827,1829330,"Mamiki;Mameki;Dersim;Kalan;Qalan"],["Banaz",76,1,38.73997,29.75319,1609673,""],["Eşme",76,1,38.39987,28.96701,1609670,""],["Karahallı",76,1,38.32063,29.53134,1609674,""],["Sivaslı",76,1,38.50003,29.68395,1609671,""],["Ulubey",76,1,38.41931,29.29095,1609672,""],["Uşak Merkez",76,1,38.67404,29.40584,1609669,""],["Bahçesaray",77,1,38.12372,42.80773,1778676,"Müküs;Moxoene;Mokq;Moxos;Moks;Mokks;Mukus"],["Başkale",77,1,38.04491,44.01627,1778014,""],["Çaldıran",77,1,39.12691,43.98773,1779035,""],["Çatak",77,1,38.00691,43.0592,1778679,"Şatak;Şatakh;Tağ"],["Edremit",77,1,38.42581,43.26023,1778677,"Sarmansuyu;Gümüşdere;Artemêrd"],["Erciş",77,1,39.02899,43.35911,1779032,""],["Gevaş",77,1,38.33588,42.94222,1778678,"Vastan;Vostan"],["Gürpınar",77,1,38.32398,43.40918,1778557,"Havasor"],["İpekyolu",77,1,38.50382,43.39551,3678626,""],["Muradiye",77,1,38.9651,43.72097,1779033,"Bargiri;Bergiri;Pergri"],["Özalp",77,1,38.72578,44.01284,1779036,""],["Saray",77,1,38.64935,44.16955,1779034,""],["Tuşba",77,1,38.51231,43.37528,1778550,""],["Altınova",78,1,40.69635,29.50994,1840930,""],["Armutlu",78,1,40.52503,28.90822,1840931,""],["Çınarcık",78,1,40.6434,29.1193,1840935,""],["Çiftlikköy",78,1,40.66452,29.32292,1840934,"Karakilise"],["Termal",78,1,40.60618,29.17429,1840932,""],["Yalova Merkez",78,1,40.65825,29.26999,1840933,""],["Akdağmadeni",79,1,39.66122,35.88055,1559325,""],["Aydıncık",79,1,40.13025,35.28516,1561852,""],["Boğazlıyan",79,1,39.19126,35.24628,1561855,""],["Çandır",79,1,39.2446,35.51386,1561848,""],["Çayıralan",79,1,39.3048,35.64637,1561853,"Çayırşehri"],["Çekerek",79,1,40.06496,35.50725,1561851,""],["Kadışehri",79,1,39.99747,35.79176,1561845,"Devecidağı"],["Saraykent",79,1,39.69316,35.51079,1561846,""],["Sarıkaya",79,1,39.49359,35.37551,1561850,""],["Sorgun",79,1,39.80987,35.18543,1561856,""],["Şefaatli",79,1,39.49614,34.75652,1561854,""],["Yenifakılı",79,1,39.21105,35.00189,1561847,"Fakılı"],["Yerköy",79,1,39.64138,34.46836,1240430,""],["Yozgat Merkez",79,1,39.8222,34.8081,1561849,"Yozgat"],["Alaplı",80,1,41.18037,31.38618,1793737,""],["Çaycuma",80,1,41.42695,32.07282,1830383,""],["Devrek",80,1,41.21888,31.95583,1840248,""],["Ereğli",80,1,41.24036,31.61331,1840250,"Ereğli;Karadeniz Ereğlisi"],["Gökçebey",80,1,41.30564,32.14296,1840249,""],["Kilimli",80,1,41.48695,31.83842,3680552,""],["Kozlu",80,1,41.43387,31.74728,3680519,""],["Zonguldak Merkez",80,1,41.45268,31.7876,1840251,"Zonguldak"]];
 const keys=new Map();
 const compact=s=>normalize6(s).replace(/ (mahallesi|mahalle|koyu)$/,'').replaceAll(' ','');
 function index(row){
  const names=[row[0],...row[6].split(';')];
  for(const key of new Set(names.map(compact))){
   if(key.length<2)continue;
   if(!keys.has(key))keys.set(key,[]);
   keys.get(key).push(row)
  }
 }
 units.forEach(index);
 let loading=false;
 async function load(){
  if(loading)return;
  loading=true;
  try{
   const r=await fetch('localities130.json',{signal:AbortSignal.timeout(20000)});
   if(!r.ok)throw Error();
   const {rows}=await r.json();
   for(let i=0;i<rows.length;i+=1800){
    rows.slice(i,i+1800).forEach(index);
    await new Promise(done=>setTimeout(done,0))
   }
  }catch{loading=false;return}
  if(!results.hidden&&!near6&&!querying5&&$('#query').value&&cursor<0&&!results.scrollTop)showResults()
 }
 document.addEventListener('focusin',e=>{if(e.target.id==='query')load()});
 const names=new Map();
 function register(cc,name){
  if(name)names.set(normalize6(name),cc)
 }
 const aliases={TR:'Turkey|Türkiye',US:'ABD|USA|United States of America|Amerika',GB:'UK|İngiltere',DE:'Deutschland',AE:'BAE|UAE',SA:'Suudi Arabistan',NL:'Hollanda',FR:'Fransa',RU:'Rusya'};
 function regions(q,cities){
  load();
  if(!names.size)for(const cc of Object.keys(countries)){
   for(const s of [tr5.of(cc),en5.of(cc),...(aliases[cc]||'').split('|')])register(cc,s)
  }
  const raw=normalize6(q),cc=names.get(raw),list=[];
  if(cc){
   const [lat,lng,z]=countries[cc];
   list.push({n:(english?en5:tr5).of(cc),lat,lng,d:T('Ülke','Country'),zoom130:Math.min(.1,.001*2**z),id:6600000000000000+cc.charCodeAt(0)*100+cc.charCodeAt(1)})
  }
  const suffix=raw.match(/ (ili|ilcesi|ilce|koyu|koy|mahallesi|mahalle|mah|province|district|village|neighborhood)$/);
  const type=suffix?({ili:0,province:0,ilcesi:1,ilce:1,district:1,koy:2,koyu:2,village:2,mahalle:3,mahallesi:3,mah:3,neighborhood:3})[suffix[1]]:null;
  const parts=(suffix?raw.slice(0,-suffix[0].length):raw).split(' ');
  const matches=new Map();
  function add(key,context){
   for(const row of keys.get(key)||[]){
    const [n,parent,t]=row;
    if(type!=null&&type!==t)continue;
    const district=units[parent],province=units[district?.[1]];
    const path=[district?.[0],province?.[0]].filter(Boolean);
    const lineage=path.map(compact);
    if(context&&![...lineage,lineage.join(''),lineage.reverse().join(''),'turkiye','turkey'].includes(context))continue;
    const score=(context?0:20)+(compact(n)===key?10:0)-t;
    if(!matches.has(row)||score>matches.get(row).score)matches.set(row,{score,path,alias:compact(n)!==key})
   }
  }
  add(parts.join(''),'');
  for(let i=1;i<Math.min(parts.length,8);i++){
   const a=parts.slice(0,i).join(''),b=parts.slice(i).join('');
   add(a,b);add(b,a)
  }
  const labels=english?['Province','District','Village','Neighborhood']:['İl','İlçe','Köy','Mahalle'];
  const exact=cities.filter(p=>p.main===raw||normalize6(name6(p))===raw||!cities.fuzzy&&(' '+p.alt+' ').includes(' '+raw+' '));
  const primary=exact.some(p=>p.main===raw||normalize6(name6(p))===raw);
  for(const [[n,,t,lat,lng,id],{path,alias}] of [...matches].sort((a,b)=>b[1].score-a[1].score)){
   if(type==null&&compact(n)!==parts.join('')&&parts.length===1&&(primary||cc))continue;
   if(type==null&&t===0&&exact.some(c=>c.cc==='TR'&&c.main===raw))continue;
   list.push({n,lat,lng,d:[labels[t],...path].join(' · '),cc:'TR',zoom130:[.035,.13,.35,.48][t],id:6700000000000000+id,level130:t,alias130:alias})
  }
  const priority=list.filter(o=>type!=null||!(primary&&(o.level130>=2||o.alias130)));
  const rest=list.filter(o=>!priority.includes(o));
  const seen=new Set(exact);
  if(!list.length&&!exact.length)return false;
  const other=cities.fuzzy?[]:cities.filter(o=>!seen.has(o)&&!list.some(p=>p.cc===o.cc&&compact(p.n)===compact(o.n)&&metric6(p,o).m<5000));
  cities.splice(0,cities.length,...priority,...exact.filter(o=>!priority.some(p=>p.cc===o.cc&&compact(p.n)===compact(o.n)&&metric6(p,o).m<5000)),...rest,...other);
  for(const p of list){p.type='point';p.city=true}
  cities.fuzzy=false;
  return true
 }
 // Editorial relevance, independent of inventory order and anonymous usage.
 const landmarks={sultanahmet:['relation:18055570'],ayasofya:['way:109862851','way:220046416','way:192225327','way:702942532']};
 function rank(q,ids){
  const key=normalize6(q).split(' ').filter(w=>!['istanbul','fatih','mosque','cami','camii','trabzon','iznik','bursa','enez','edirne'].includes(w)).join('');
  const order=landmarks[key];
  if(!Array.isArray(order))return false;
  const main=idx5.get(order[0]);
  if(main!=null&&!ids.includes(main)&&!/(trabzon|iznik|bursa|enez|edirne)/.test(q))ids.unshift(main);
  const weight=id=>{
   const p=id<0?Turkey20.preview(-1-id):places[id];
   const i=p?order.indexOf(dbKey(p)):-1;
   return i<0?order.length:i
  };
  ids.sort((a,b)=>weight(a)-weight(b));
  return ids.length>0
 }
 return {regions,rank}
})();
function local5(q){
 // Small explicit aliases only. Do not override exact locality matches.
 const alias={'آيا صوفيا':'ayasofya','ايا صوفيا':'ayasofya','مسجد السلطان أحمد':'sultanahmet','المسجد الأزرق':'sultanahmet','собор святой софии':'ayasofya','голубая мечеть':'sultanahmet','ayasofia':'ayasofya','sultanahmed camii':'sultanahmet','suleymaniye mosque':'suleymaniye'};
 const plain=q.replace(/[\u064b-\u065f\u0640]/g,'').trim();
 if(Object.hasOwn(alias,plain))q=alias[plain];
 q=q.replace(/['’](?:yi|yu|i|u|de|da|te|ta|ye|ya|e|a|den|dan|nin|nun|in|un)$/,'').replace(/\b(?:sultan ahme[td]|sultanahmed|blue mosque)\b/g,'sultanahmet').replace(/\b(?:aya sofya|hagia sophia)\b/g,'ayasofya');
 const pair=q.match(/^(-?\d+\.?\d*)\s*[,; ]\s*(-?\d+\.?\d*)$/);
 remote5=normalize6(q).length>=2?match6(q):[];
 const mosques=match6(q,false);const ids=Turkey20.search(q,mosques.map(p=>idx5.get(dbKey(p))));
 const landmark=Search130.rank(q,ids);
 Interest131.sort(ids,q,landmark);
 const region=!pair&&normalize6(q).length>=2&&Search130.regions(q,remote5);
 if(region&&!landmark&&remote5[0].level130===1){
  const district=remote5[0],local=[],rest=[];
  for(const id of ids){
   const p=id<0?Turkey20.preview(-1-id):places[id];
   (p&&metric6(p,district).m<16000&&normalize6(p.n).includes(normalize6(district.n))?local:rest).push(id)
  }
  ids.splice(0,ids.length,...local,...rest)
 }
 hits=results97(ids,q);hits.fuzzy=mosques.fuzzy&&hits.length===mosques.length;
 if(pair&&coord5(+pair[1],+pair[2]))remote5.unshift({type:'point',lat:+pair[1],lng:+pair[2],id:Math.round((+pair[1]+90)*1e5)*36000001+Math.round((+pair[2]+180)*1e5),n:q});
 const parts=normalize6(q).split(' ');
 maybe18=normalize6(q).length>=2?gaps18.filter(g=>Turkey20.number({type:"geonames",id:g.id-7000000000000000})==null&&parts.every(k=>g.words.includes(k)||Places18.words.test(k))):[];
 const title=(s,a)=>s+(a.fuzzy?' · '+T('Yakın eşleşme','Similar'):'')+' · '+a.length;
 const split=landmark&&region&&hits.length&&remote5[0]?.level130===3&&!order97&&!onlySaved97;
 const lead=split?'<div class="sectiontitle">'+T('Öne çıkan','Featured')+'</div>'+entry(hits[0])+c130():'';
 const grouped=split?hits.slice(1):hits;
 const m=grouped.length?`<div class="sectiontitle">${title(T('Cami ve mescitler','Mosques & prayer rooms'),grouped)}</div>`+batch6('m',split?1:0):'';
 function c130(){return remote5.length?`<div class="sectiontitle">${title(T('Şehir ve konum','Cities & locations'),remote5)}</div>`+batch6('c',0):''}
 const c=split?'':c130();
 const first=pair||!hits.length||mosques.fuzzy||remote5[0]?.main===normalize6(q)||remote5.length&&!remote5.fuzzy&&(' '+remote5[0].alt+' ').includes(' '+normalize6(q)+' ');
 const overview=Totals19.suggestion(q)+(typeof Malls30==='undefined'?'':Malls30.suggestion(q));
 const pending=!globalReady8||Turkey20.pending();
 const status=Turkey20.failed()?el('retry29',T('Türkiye dizini eksik · Yeniden dene','Incomplete index · Retry'),'more6'):pending?`<div role="status" class="sectiontitle">${T('Yerel dizin hazırlanıyor…','Loading local index…')}</div>`:'';
 const extra30=typeof Geo30==='undefined'?'':Geo30.search(q);
 const other=candidates18();
 const extra50=typeof Names50==='undefined'?'':Names50.search(q);
 const extra53=typeof Asia53==='undefined'?'':Asia53.suggestion(q);
 const extra45=typeof Atlas45==='undefined'?'':Atlas45.search(q,!(extra53||c||overview||m||extra30||other||status));
 const filters=filters97();
 if(onlySaved97)return filters+(m||'<p class="muted">'+T('Kayıtlı eşleşme yok','No saved matches')+'</p>');
 return ((region&&!landmark?c+overview+filters+m+extra53:lead+filters+(landmark?m+c+overview+extra53:extra53+(first?c+overview+m:overview+m+c)))+extra50+extra45+extra30+other+status||`<div class="sectiontitle">${T('Eşleşme yok. İlçe veya kısa cami adıyla dene.','No match. Try a district or shorter name.')}</div>`)+el('world:lookup',ic('world',18)+T('Dünya genelinde ara','Search worldwide')+' ↗','wide5')
}
function batch6(kind,start){
 const list=kind==='m'?hits:kind==='c'?remote5:kind==='g'?maybe18:current6;
 const end=start+(start?30:kind==='c'?(list[0]?.zoom130?2:6):12);
 return list.slice(start,end).map((o,j)=>kind==='g'?el('gap18:'+(start+j),'<i>'+ic('location',19)+'</i><span>'+esc(o.n)+'<small>GeoNames · '+esc(o.d)+'</small></span>','searchrow'):kind==='m'?entry(o):kind==='c'?row5({...o,n:name6(o)},start+j):nearRow6(o)).join('')+
 (list.length>end?el('page6:'+kind+':'+end,T('Daha fazla göster','Show more')+' · '+(list.length-end),'more6'):'')
}
const range6=m=>m<1000?Math.round(m)+' m':(m/1000).toFixed(1).replace('.',T(',','.'))+' km';
function nearRow6({p,i,m,deg}){
 return el('pick:'+i,`<i>${ic('mosque',20)}</i><span>${esc(Locale52.label(p))}<small>${esc(loc5(p))}</small></span><b>${range6(m)}<small>${deg==null?'—':format(deg)}</small></b>`,'searchrow')
}
// Keep the nearest representative without changing statistical samples.
function nearby286(rows){
 const bins=new Map();
 return rows.filter(({p})=>{
  const y=Math.floor(p.lat*500);
  for(let j=y-1;j<=y+1;j++){
   if(bins.get(j)?.some(q=>Routes67.same97(q,p,metric6(q,p).m)))return false
  }
  if(!bins.has(y))bins.set(y,[]);
  bins.get(y).push(p);return true
 })
}
function nearList5(p,state='',radius=p===near6?radius18:3000){
 if(!Turkey20.failed())Turkey20.start();
 stop5();near6=p;radius18=radius;current6=nearby286(area6(p,radius));
 maybe18=gaps18.filter(g=>Turkey20.number({type:"geonames",id:g.id-7000000000000000})==null&&metric6(p,g).m<=radius).sort((a,b)=>metric6(p,a).m-metric6(p,b).m);
 results.hidden=false;cursor=-1;results.scrollTop=0;state=state||cacheNote6(p,radius);
 const distance=[1000,3000,5000].map(r=>'<button data-a="near6:radius:'+r+'" aria-pressed="'+(r===radius)+'">'+r/1000+' km</button>').join('');
 const date=current6.find(x=>x.p.date18)?.p.date18;
 const stamp=current6.some(x=>Turkey20.number(x.p)!=null)?' · Qible TR':date?' · OSM '+date:'';
 const note=state||(!globalReady8||Turkey20.pending()?T('Yükleniyor…','Loading…'):globalError8?T('Yerel veri eksik','Partial local data'):current6.length?T('Kayıtlı sonuçlar','Saved results'):T('Kayıt yok. Çevrimiçi aramayı dene.','No local data. Try searching online.'));
 results.innerHTML='<div class="sectiontitle">'+esc(p.type==='city'?name6(p):Locale52.label(p))+' · '+current6.length+' '+T('kayıt','records')+'</div><div class="radius18">'+distance+'</div><div class="sectiontitle">'+esc(note+stamp)+'</div>'+batch6('n',0)+candidates18()+el('near6:online',ic('world',17)+radius/1000+T(' km içinde çevrimiçi ara',' km · Search online'),'wide5')
}

// Only named public city centres are persisted. Device and free-map searches stay in memory.
const archiveKey6='area-snapshots-6',time6=24*3600*1000;
function snapshot6(now=Date.now()){
 const saved=read(archiveKey6,[]);
 return Array.isArray(saved)?saved.filter(x=>x&&Array.isArray(x.rows)&&Number.isSafeInteger(x.id)&&Number.isFinite(x.at)&&x.at<=now&&now-x.at<time6):[]
}
function keep6(p,r,rows){
 if(!rows.length||p.type!=='city'||!ids6.has(p.id)||metric6(p,ids6.get(p.id)).m>10)return;
 if(rows.partial&&snapshot6().some(x=>x.id===p.id&&x.r===r&&!x.partial))return;
 const stamp={id:p.id,name:p.n,cc:p.cc,r,rows,at:Date.now(),partial:!!rows.partial};
 const data=[stamp,...snapshot6().filter(x=>x.id!==p.id||x.r!==r)].slice(0,6);
 while(data.length&&JSON.stringify(data).length>450000)data.pop();
 if(data.length)write(archiveKey6,data)
}
function restore6(){
 const data=snapshot6();
 for(const x of data)for(const o of x.rows){
  try{if(Places18.kind(o.tags)&&['way','node','relation'].includes(o.type))add5(parse5(o,x.name||'',x.cc||''))}catch{}
 }
 write(archiveKey6,data)
}
function cacheNote6(p,r,cache=snapshot6()){
 const c=p.type==='city'&&cache.find(x=>x.id===p.id&&x.r===r);
 if(!c)return '';
 return (c.partial?T('Kısmi kayıt','Partial cache'):T('Son tarama','Last scan'))+' · '+new Date(c.at).toLocaleString(T('tr-TR','en-GB'),{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'})
}


const query6=Places18.query;
async function loadArea6(p,r,signal){
 const raw=await osm5(query6(p,r),signal,Places18.fast(p,r));
 if(signal.aborted)return '';
 const rows=Places18.clean(raw).filter(o=>Places18.within(p,o,r)).map(Places18.compact);
 rows.partial=!!raw.partial;
 keep6(p,r,rows);
 for(const o of rows)add5(parse5(o,p.type==='city'?p.n:'',p.cc));
 queuePaint();
 return (rows.partial?T('Kısmi tarama','Partial scan'):T('Çevrimiçi tarama','Online scan'))+' · '+rows.length
}
function areaButton6(){
 const b=$('#area6');if(!b)return;
 b.hidden=locked||orbitUI.active||!results.hidden||H<360||S<30;
 if(!b.hidden){
  if(!b.firstElementChild)b.innerHTML='<span></span><small></small>';
  const title=T('Bu alanda ara','Search this area');if(b.firstElementChild.textContent!==title)b.firstElementChild.textContent=title;
  b.classList.toggle('shift6',orbitUI.supported(selected)&&cardOpen)
 }
}
document.addEventListener('click',async e=>{
 const b=e.target.closest('[data-a]'),[a,k,n]=b?.dataset.a.split(':')||[];
 if(a==='globe45')return Atlas45.open(+k,+n);
 if(a==='again45')return Atlas45.retry();
 if(a==='region30')return Geo30.open(+k);
 if(a==='again30')return Geo30.retry();
 if(a==='retry29'){Turkey20.start();showResults();return}
 if(a==='page6'){b.insertAdjacentHTML('beforebegin',batch6(k,+n));b.remove();cursor=-1}
 if(a==='gap18'&&maybe18[k]){const i=add5(maybe18[k]);if(i>=0)moveTo(i);return}
 if(a!=='near6')return;
 if(k==='radius'&&near6&&[1000,3000,5000].includes(+n)){nearList5(near6,'',+n);return}
 if(k==='map'){
  hideMenus();
  const x=cx+(fx-screenX)/S,y=cy+(fy-screenY)/S;
  nearList5({n:T('Harita merkezi','Map center'),lat:Math.atan(Math.sinh(Math.PI*(1-(y+6138)/8192)))/rad,lng:(x+9506)*360/16384-180});
 }else if(k==='online'){
  const [ticket,signal]=task5(),p=near6;
  b.dataset.a='near6:cancel';b.textContent=T('Aranıyor · İptal','Searching · Cancel');
  try{const status=await loadArea6(p,radius18,signal);if(ticket===token5)nearList5(p,status)}
  catch{if(ticket===token5)nearList5(p,T('Bağlantı kurulamadı. Kayıtlı sonuçlar gösteriliyor.','Offline. Showing local results.'))}
 }else if(k==='cancel')nearList5(near6)
});
let added28=0;
async function nearby28(cell,signal){
 const q=Places18.fast(cell,cell.radius).replace('[timeout:30]','[timeout:8]').replace(');out center;',`nwr["amenity"~"^(prayer_room|musalla|mosque)$"](around:${cell.radius},${cell.lat},${cell.lng}););out center qt 251;`);
 const data=await get5('https://overpass-api.de/api/interpreter?data='+encodeURIComponent(q),signal,9000);
 if(!Array.isArray(data?.elements)||data.remark)throw Error('incomplete');
 const list=Places18.clean(data.elements).filter(o=>Places18.within(cell,o,cell.radius)).map(Places18.compact);
 list.partial=data.elements.length>=251;return list
}
function merge28(cell,list){
 if(!layers.auto28||document.hidden||!layers.pins)return;
 let count=0;
 for(const o of list){
  if(added28>=1500)break;
  if(!Places18.valid(o)||idx5.has(dbKey(o))||Turkey20.number(o)!=null)continue;
  if(add5(parse5(o))>=0){added28++;count++}
 }
 if(count)queuePaint()
}
const roam28=Speed28.roaming(nearby28,merge28);
function browse28(count){
 const p=selectedPlace();
 const skip=dlg.open||!layers.auto28||!layers.pins||added28>=1500||count>=4||drag.size||!globalReady8||orbitUI.active||
  !results.hidden||document.hidden||globalThis.navigator?.connection?.saveData||globalThis.navigator?.onLine===false||
  (locked&&p.type!=='city')||p.type==='point';
 roam28.move(skip?null:Speed28.viewport({x:cx,y:cy,scale:S,w:W,h:H}))
}
document.addEventListener('visibilitychange',()=>document.hidden?roam28.cancel():queuePaint());
function areaStatus30(pending,count){
 const b=$('#area6');if(!b||b.hidden||!b.lastElementChild)return;
 const txt=pending?'…':String(count);
 if(b.lastElementChild.textContent===txt)return;
 b.lastElementChild.textContent=txt;
 b.setAttribute('aria-busy',String(pending));
 const note=pending?T('Kayıtlar yükleniyor','Loading records'):count+T(' görünür bölge kaydı',' records in view');
 b.title=note;b.setAttribute('aria-label',b.firstElementChild.textContent+' · '+note)
}

;
/* wd49.js */
const WD49={"AE":[28,9,24],"AF":[9,3,4],"AL":[25,0,10],"AM":[1,1,8],"AR":[2,1,0],"AT":[2,0,1],"AU":[12,1,10],"AW":[1,0,0],"AZ":[149,24,163],"BA":[206,12,32],"BB":[3,0,0],"BD":[49,12,76],"BE":[11,1,1],"BF":[5,0,3],"BG":[23,0,11],"BH":[1,1,1],"BJ":[4,1,1],"BN":[13,1,1],"BO":[0,0,1],"BR":[2,0,0],"BS":[1,0,0],"BT":[0,0,1],"BW":[3,0,1],"BY":[8,0,4],"CA":[13,2,2],"CH":[3,0,1],"CI":[3,1,7],"CL":[2,0,0],"CM":[1,0,3],"CN":[82,11,55],"CO":[2,0,0],"CR":[1,0,0],"CU":[1,0,0],"CW":[1,0,0],"CY":[40,2,49],"CZ":[1,0,0],"DE":[84,6,7],"DJ":[2,1,0],"DK":[9,0,6],"DO":[0,0,1],"DZ":[4859,667,10273],"EC":[1,0,0],"EE":[1,0,0],"EG":[1541,1003,51899],"ER":[2,0,1],"ES":[21,0,31],"ET":[63,5,1],"FI":[3,0,0],"FJ":[1,0,1],"FR":[87,6,20],"GA":[1,0,0],"GB":[79,7,13],"GE":[7,0,8],"GH":[7,3,9],"GM":[1,1,3],"GN":[0,2,0],"GQ":[1,0,0],"GR":[16,7,72],"GT":[1,0,0],"GW":[0,0,1],"GY":[1,0,0],"HK":[1,0,0],"HR":[3,0,1],"HT":[0,0,2],"HU":[4,1,3],"ID":[371,88,573],"IE":[2,2,2],"IL":[32,8,12],"IN":[111,32,223],"IQ":[45,11,43],"IR":[186,50,113],"IS":[0,1,0],"IT":[6,1,2],"JM":[1,0,0],"JO":[7,2,8],"JP":[13,2,11],"KE":[1,0,3],"KG":[3,0,2],"KH":[2,0,2],"KM":[2,0,0],"KP":[1,0,0],"KR":[4,0,2],"KW":[5,1,0],"KZ":[33,2,7],"LA":[2,0,0],"LB":[21,4,1],"LK":[2,0,2],"LT":[4,0,1],"LU":[1,0,0],"LY":[35,3,16],"MA":[2729,444,18633],"ME":[6,1,0],"MK":[142,12,142],"ML":[7,1,6],"MM":[1,0,1],"MN":[8,1,4],"MR":[4,3,4],"MT":[1,0,0],"MU":[1,0,0],"MV":[6,2,0],"MX":[0,0,1],"MY":[260,94,364],"MZ":[0,0,1],"NA":[2,0,0],"NE":[14,0,3],"NG":[21,18,357],"NO":[4,0,2],"NP":[0,0,2],"NZ":[5,1,1],"OM":[6,3,0],"PE":[2,0,0],"PG":[1,0,1],"PH":[5,1,2],"PK":[28,8,21],"PL":[6,0,0],"PS":[33,10,10],"PT":[1,0,4],"PY":[1,0,0],"QA":[2,0,0],"RO":[9,0,4],"RS":[7,0,5],"RU":[137,8,47],"RW":[1,0,0],"SA":[10749,1248,48021],"SC":[1,1,0],"SD":[8,1,2],"SE":[11,3,5],"SG":[43,9,3],"SI":[0,1,2],"SL":[1,0,1],"SN":[10,6,3],"SO":[2,1,3],"SR":[2,0,0],"SV":[0,0,1],"SY":[71,15,6],"SZ":[0,0,1],"TD":[2,0,4],"TH":[21,3,6],"TJ":[2,1,0],"TL":[2,0,0],"TM":[6,2,2],"TN":[55,19,38],"TR":[2378,440,1110],"TT":[2,0,2],"TW":[8,0,1],"TZ":[2,2,2],"UA":[5,1,9],"UG":[0,1,3],"US":[43,14,31],"UZ":[101,48,79],"VE":[1,0,1],"VN":[5,0,1],"XK":[37,3,14],"YE":[2040,399,27030],"ZA":[11,3,0]};

;
/* totals19.js */
const counts19={"info":{"audit34":{"before":26656,"starting":51638,"added":{"district34":1756,"spelling34":368,"village34":3396,"alias34":445},"remaining":{"duplicate":9243,"other":14474,"ambiguous":3457,"unnamed":14771,"generic":3710,"conflict":23,"area":2,"private":12},"anchors":69798,"withheld":19,"masked":{"same":1795,"different":2}},"cross":{"same":12274,"local32":1475,"street32":177,"conflict":4},"scan":{"extracts":15,"polygons":2710,"hits":18,"pending":[],"added":15,"registry":47},"facilities":[["İstanbul","SAW",null,["T2-arr-E","T2-dom-400","intl-300","T1-602","T1-607-608"],"https://www.sabihagokcen.aero/yolcu-ve-ziyaretciler/hizmetlerimiz/mescit"],["Tekirdağ","TEQ",47207,["terminal"],"https://www.dhmi.gov.tr/Sayfalar/Havalimani/Corlu/IcHatlarTerminali.aspx"],["Iğdır","IGD",85768,["terminal"],"https://www.dhmi.gov.tr/sayfalar/havalimani/igdir/IcHatlarTerminali.aspx"]],"added":5,"date":"2026-12-26","registry":"2026-11-16","osm":"2026-12-24","sha256":"6629f04da77b024b1408c1685b94d2d355850234b21cc584c75938003aca5d7d","raw":90711,"duplicates":0,"geoRaw":105534,"merged":21017,"excluded":6223,"localDocs":263,"unresolvedDocs":313,"methods":{"name":22937,"address":938,"address+name":1108,"mall":8,"local32":1469,"street32":177,"district34":1756,"spelling34":368,"village34":3396,"alias34":445},"legacy":{"linked":2534,"excluded":25,"unresolved":4}},"malls":[{"id":"r43824","name":"A-City","city":"Ankara","district":"Yenimahalle","cc":"TR","row":43824,"building":["w304767538",32.762088,39.946369],"units":1},{"id":"r45485","name":"Gebze Center","city":"Kocaeli","district":"Gebze","cc":"TR","row":45485,"points":[["n4579847809",29.442511,40.7958873,null]],"way":"w165140213","units":1},{"id":"r45591","name":"Highway Outlet","city":"Bolu","district":"Merkez","cc":"TR","row":45591,"points":[["n2895296676",31.4662638,40.7221372,null]],"way":"w223745797","units":1},{"id":"r45673","name":"Yunus","city":"Çankırı","district":"Merkez","cc":"TR","row":45673,"units":1},{"id":"r46537","name":"Barutçuoğlu","city":"Kastamonu","district":"Merkez","cc":"TR","row":46537,"building":["w303044552",33.780243,41.382831],"units":1},{"id":"r46648","name":"KC Göksu","city":"Ankara","district":"Etimesgut","cc":"TR","row":46648,"units":1},{"id":"r46649","name":"Optimum","city":"Ankara","district":"Etimesgut","cc":"TR","row":46649,"building":["w52058533",32.631788,39.965218],"units":1},{"id":"r46914","name":"Yimpaş","city":"Yozgat","district":"Merkez","cc":"TR","row":46914,"building":["w452373757",34.818422,39.824781],"units":1},{"id":"r47044","name":"Ergan","city":"Erzincan","district":"Merkez","cc":"TR","row":47044,"units":1},{"id":"r47373","name":"World Mar","city":"Batman","district":"Merkez","cc":"TR","row":47373,"points":[["n3255392177",41.1297293,37.8961843,null]],"way":"w218993945","units":1},{"id":"r49862","name":"Dalya","city":"Aydın","district":"Efeler","cc":"TR","row":49862,"units":1},{"id":"r57890","name":"Next Level","city":"Ankara","district":"Çankaya","cc":"TR","row":57890,"building":["w246515286",32.812782,39.911064],"units":1},{"id":"r67695","name":"Galaksi","city":"Ankara","district":"Etimesgut","cc":"TR","row":67695,"units":1},{"id":"r74777","name":"Kentpark","city":"Ankara","district":"Çankaya","cc":"TR","row":74777,"url":"https://www.kentpark.com.tr/etkinlikler/","levels":[],"building":["w420040753",32.776321,39.909939],"units":1},{"id":"r75161","name":"İstinye Park","city":"İstanbul","district":"Sarıyer","cc":"TR","row":75161,"building":["w163625174",29.032642,41.110329],"units":1},{"id":"r76262","name":"Batman Park","city":"Batman","district":"Merkez","cc":"TR","row":76262,"points":[["n3255392180",41.1309026,37.9035295,"-2"]],"way":"w221191166","units":1},{"id":"r77358","name":"CarrefourSA","city":"Mersin","district":"Yenişehir","cc":"TR","row":77358,"units":1},{"id":"r77363","name":"Forum Mersin","city":"Mersin","district":"Yenişehir","cc":"TR","row":77363,"points":[["n13372505201",34.5880794,36.7857616,null]],"way":"w217477732","units":1},{"id":"r78984","name":"Dolphin","city":"Ankara","district":"Etimesgut","cc":"TR","row":78984,"building":["w192518124",32.622211,39.974304],"units":1},{"id":"r79239","name":"Viaport Venezia","city":"İstanbul","district":"Gaziosmanpaşa","cc":"TR","row":79239,"units":1},{"id":"r79248","name":"CEPA","city":"Ankara","district":"Çankaya","cc":"TR","row":79248,"url":"https://cepaavm.com.tr/kat1/","levels":[],"building":["w420040682",32.778342,39.910547],"units":1},{"id":"r79249","name":"Taurus","city":"Ankara","district":"Çankaya","cc":"TR","row":79249,"building":["w352066721",32.811201,39.88839],"units":1},{"id":"r79734","name":"Erzincan Park","city":"Erzincan","district":"Merkez","cc":"TR","row":79734,"units":1},{"id":"r79813","name":"Optimum","city":"İzmir","district":"Gaziemir","cc":"TR","row":79813,"building":["w402049604",27.134816,38.337856],"units":1},{"id":"r80129","name":"Osmanlı Halk Çarşısı","city":"Ankara","district":"Keçiören","cc":"TR","row":80129,"points":[["n4138127315",32.8620715,39.9994982,null]],"way":"w405422766","units":1},{"id":"r81302","name":"AHL Park","city":"Çorum","district":"Merkez","cc":"TR","row":81302,"points":[["n14507839002",34.9471844,40.5451117,"2"]],"way":"w516907766","units":1},{"id":"r81401","name":"Kule Site","city":"Konya","district":"Selçuklu","cc":"TR","row":81401,"building":["w527615714",32.493452,37.889571],"units":1},{"id":"r81908","name":"Symbol","city":"Kocaeli","district":"Başiskele","cc":"TR","row":81908,"building":["w866045612",29.979561,40.757872],"units":1},{"id":"r82012","name":"Mall of İstanbul","city":"İstanbul","district":"Başakşehir","cc":"TR","row":82012,"url":"https://www.mallofistanbul.com.tr/sss","levels":["Giriş","4"],"building":["w315709788",28.807557,41.063232],"units":2},{"id":"r82187","name":"Metromall","city":"Ankara","district":"Etimesgut","cc":"TR","row":82187,"building":["w544461570",32.610658,39.983213],"units":1},{"id":"r82829","name":"M1","city":"Adana","district":"Seyhan","cc":"TR","row":82829,"building":["w1202381128",35.241867,37.01766],"units":1},{"id":"r83960","name":"Novamall","city":"Antalya","district":"Manavgat","cc":"TR","row":83960,"units":1},{"id":"r84273","name":"Flyinn","city":"İstanbul","district":"Bakırköy","cc":"TR","row":84273,"building":["w508088771",28.804346,40.972841],"units":1},{"id":"r84525","name":"Ncity","city":"Diyarbakır","district":"Bağlar","cc":"TR","row":84525,"units":1},{"id":"r84564","name":"Forum Ankara","city":"Ankara","district":"Keçiören","cc":"TR","row":84564,"building":["w1007476424",32.823503,40.017405],"units":1},{"id":"r86237","name":"Kumsmall","city":"Kayseri","district":"Kocasinan","cc":"TR","row":86237,"units":1},{"id":"r86328","name":"Forum","city":"Trabzon","district":"Ortahisar","cc":"TR","row":86328,"building":["w157111157",39.761395,40.9998],"units":1},{"id":"r86401","name":"Mobilyum","city":"Bursa","district":"İnegöl","cc":"TR","row":86401,"units":1},{"id":"r87063","name":"Olimpa","city":"İstanbul","district":"Başakşehir","cc":"TR","row":87063,"building":["w733998245",28.788723,41.109478],"units":1},{"id":"r87415","name":"Westalife","city":"Zonguldak","district":"Merkez","cc":"TR","row":87415,"building":["w1331977640",31.794638,41.451773],"units":1},{"id":"r88248","name":"Vega","city":"İstanbul","district":"Sultangazi","cc":"TR","row":88248,"building":["w948545270",28.903517,41.092749],"units":1},{"id":"r88758","name":"Serdivan","city":"Sakarya","district":"Serdivan","cc":"TR","row":88758,"building":["w238059640",30.365655,40.778766],"units":1},{"id":"r89721","name":"Marmara Forum","city":"İstanbul","district":"Bakırköy","cc":"TR","row":89721,"points":[["n14518216701",28.886556,40.9972306,"-1"]],"way":"w1273541163","url":"https://www.marmaraforum.com.tr/hizmetler","levels":[],"units":1},{"id":"r90225","name":"V Metroway","city":"İstanbul","district":"Başakşehir","cc":"TR","row":90225,"units":1},{"id":"r90425","name":"Forum İstanbul","city":"İstanbul","district":"Bayrampaşa","cc":"TR","row":90425,"building":["w401781146",28.897661,41.046838],"units":1},{"id":"r90660","name":"Merkez Ankara","city":"Ankara","district":"Yenimahalle","cc":"TR","row":90660,"units":1},{"id":"w555789947","name":"Jouri Mall","city":"Taif","district":"","cc":"SA","points":[["n10577761214",40.4432698,21.2762271,null],["n10577761215",40.4432296,21.2763346,null]],"way":"w555789947","units":1},{"id":"w44536024","name":"Serafi Megamall","city":"Jeddah","district":"","cc":"SA","points":[["n14004242901",39.1853547,21.5605359,"2"]],"way":"w44536024","units":1},{"id":"w1556751322","name":"عسيب","city":"Buraydah","district":"","cc":"SA","points":[["n14159365574",43.9712905,26.3153531,null],["n14159365575",43.9724001,26.315965,null]],"way":"w1556751322","units":1},{"id":"w863227716","name":"The Exchange TRX","city":"Kuala Lumpur","district":"","cc":"MY","points":[["n11393996400",101.7186171,3.142979,null]],"way":"w863227716","url":"https://www.theexchange.my/visit/services/","levels":["Concourse","Park"],"units":2},{"id":"w23034336","name":"Suria KLCC","city":"Kuala Lumpur","district":"","cc":"MY","points":[["n12960329177",101.7125101,3.1572555,"-1"]],"way":"w23034336","url":"https://www.suriaklcc.com.my/about/facilities-services","units":1},{"id":"w277203139","name":"KremPark AVM","city":"Düzce","district":"Merkez","cc":"TR","points":[["n2924673414",31.1525257,40.8409045,null]],"way":"w277203139","units":1},{"id":"w1360403892","name":"Konak Pier","city":"İzmir","district":"Konak","cc":"TR","points":[["n10031675872",27.1289213,38.4233116,null]],"way":"w1360403892","units":1},{"id":"w402126793","name":"Palm City AVM","city":"Mersin","district":"Yenişehir","cc":"TR","points":[["n14461542402",34.5948009,36.8030159,null]],"way":"w402126793","units":1},{"id":"zorlu","name":"Zorlu Center","city":"İstanbul","district":"Beşiktaş","cc":"TR","url":"https://www.zorlucenter.com.tr/avm/hizmetler/","levels":["Köprü"],"building":["r4840435",29.018037,41.066486],"units":1},{"id":"cevahir","name":"İstanbul Cevahir","city":"İstanbul","district":"Şişli","cc":"TR","url":"https://istanbulcevahir.com/hizmetler/mescit/","levels":["2"],"building":["w46962419",28.992994,41.062604],"units":1},{"id":"vadi","name":"Vadistanbul","city":"İstanbul","district":"Sarıyer","cc":"TR","url":"https://www.vadistanbul.com/hizmetler","levels":["2"],"building":["w655013017",28.987478,41.107385],"units":1},{"id":"pavilion","name":"Pavilion Kuala Lumpur","city":"Kuala Lumpur","district":"","cc":"MY","url":"https://www.pavilion-kl.com/store/surau/","levels":["B2","3","5"],"building":["w28271276",101.712953,3.149154],"units":3},{"id":"dubai","name":"Dubai Mall","city":"Dubai","district":"","cc":"AE","url":"https://www.thedubaimall.com/en/services","levels":[],"units":1},{"id":"doha","name":"Doha Festival City","city":"Doha","district":"","cc":"QA","url":"https://www.dohafestivalcity.com/home/whats-inside/signature-service/prayer_rooms/Prayer%20Rooms_config","levels":["LG"],"building":["w727490601",51.441417,25.385811],"units":1},{"id":"ankamall","name":"ANKAmall","city":"Ankara","district":"Yenimahalle","cc":"TR","url":"https://www.ankamall.com.tr/hizmetler","levels":["3"],"building":["r12002789",32.831301,39.950215],"units":1},{"id":"r3823","name":"Armada 1","city":"Ankara","district":"Yenimahalle","cc":"TR","row":3823,"url":"https://www.armadaavm.com.tr/hakkimizda","levels":["P1"],"building":["w130536412",32.808925,39.912659],"units":1},{"id":"metropol","name":"Metropol İstanbul","city":"İstanbul","district":"Ataşehir","cc":"TR","url":"https://metropolistanbul.com/hizmetler","levels":[],"building":["n6862325256",29.121846,40.994175],"units":1},{"id":"mavibahce","name":"MaviBahçe","city":"İzmir","district":"Karşıyaka","cc":"TR","url":"https://www.mavibahce.com.tr/hizmetlerimiz/","levels":["C · -1"],"building":["r5960237",27.074941,38.473559],"units":1},{"id":"sunway","name":"Sunway Pyramid","city":"Subang Jaya","district":"","cc":"MY","url":"https://www.sunwaypyramid.com/faq/surau-is-there-a-surau-or-muslim-prayer-room-in-sunway-p-3416e2d7139cea15aa979e41b1489245","levels":["LG1","LG2"],"building":["w133076254",101.60655,3.072485],"units":2},{"id":"midvalley","name":"Mid Valley Megamall","city":"Kuala Lumpur","district":"","cc":"MY","url":"https://www.midvalley.com.my/about/services-facilities/","levels":["2","3"],"building":["w922804567",101.677374,3.117655],"units":2},{"id":"festival","name":"Dubai Festival City Mall","city":"Dubai","district":"","cc":"AE","url":"https://www.dubaifestivalcitymall.com/home/whats-inside/signature-service/Prayer%2BRooms","levels":[],"units":1},{"id":"galleria","name":"The Galleria","city":"Abu Dhabi","district":"","cc":"AE","url":"https://www.thegalleria.ae/en/visitors-information?language_content_entity=en&page=27","levels":["4","L1"],"building":["w241510436",54.389055,24.501449],"units":2},{"id":"grand","name":"Grand Indonesia","city":"Jakarta","district":"","cc":"ID","url":"https://www.grand-indonesia.com/prayer-rooms","levels":["East 3A","West LG","West 6"],"units":3},{"id":"packages","name":"Packages Mall","city":"Lahore","district":"","cc":"PK","url":"https://www.packagesmall.com/services/","levels":["02"],"units":1},{"id":"centaurus","name":"The Centaurus Mall","city":"Islamabad","district":"","cc":"PK","url":"https://thecentaurusmall.com/mallservices/","levels":[],"units":1},{"id":"avenues","name":"The Avenues","city":"Al Rai","district":"","cc":"KW","url":"https://the-avenues.com/kuwait/en/services","levels":[],"building":["w164140967",47.939084,29.303536],"units":1},{"id":"oman","name":"Mall of Oman","city":"Muscat","district":"","cc":"OM","url":"https://www.mallofoman.net/en/services/prayer-rooms","levels":[],"building":["w1420847924",58.405052,23.572147],"units":1},{"id":"terra","name":"TerraCity","city":"Antalya","district":"Muratpaşa","cc":"TR","url":"https://www.terracity.com.tr/hizmetler/kadin-mescit-s23419/","levels":[],"building":["w168667578",30.757174,36.852484],"units":1},{"id":"capacity","name":"Capacity","city":"İstanbul","district":"Bakırköy","cc":"TR","url":"https://www.capacity.com.tr/hizmetlerimiz","levels":[],"building":["w957439942",28.87129,40.977501],"units":1},{"id":"espark","name":"Espark","city":"Eskişehir","district":"Tepebaşı","cc":"TR","url":"https://www.espark.com.tr/avm/kat-planlari/?location=p896-10","levels":["Zemin"],"building":["w207891035",30.510494,39.782637],"units":1},{"id":"outlet212","name":"212 Outlet","city":"İstanbul","district":"Bağcılar","cc":"TR","url":"https://212outlet.com/kurumsal/hakkimizda/","levels":[],"building":["w288197584",28.810284,41.047787],"units":1},{"id":"trump","name":"Trump Alışveriş Merkezi","city":"İstanbul","district":"Şişli","cc":"TR","url":"https://www.trumpalisverismerkezi.com/hizmetler","levels":["B4"],"building":["w163629174",28.992325,41.068421],"units":1},{"id":"siam","name":"Siam Paragon","city":"Bangkok","district":"","cc":"TH","url":"https://www.siamparagon.co.th/directory?category=services","levels":["BF"],"units":1},{"id":"iconsiam","name":"ICONSIAM","city":"Bangkok","district":"","cc":"TH","url":"https://iconsiam.com/en/facilities","levels":[],"units":1},{"id":"centralworld","name":"centralwOrld","city":"Bangkok","district":"","cc":"TH","url":"https://www.centralworld.co.th/en/news/CTW-Where-to-Eat-at-centralwOrld","levels":["1 · Eden"],"units":1},{"id":"mbk","name":"MBK Center","city":"Bangkok","district":"","cc":"TH","url":"https://www.mbk-center.co.th/en/service/","levels":["5 · D","6 · D"],"units":2},{"id":"ioi","name":"IOI City Mall","city":"Putrajaya","district":"","cc":"MY","url":"https://www.ioicitymall.com.my/about-tenant/?pid=5328","levels":[],"building":["w787651639",101.714224,2.969845],"units":1},{"id":"gardens","name":"The Gardens Mall","city":"Kuala Lumpur","district":"","cc":"MY","url":"https://www.thegardensmall.com.my/services-and-amenities","levels":["1 · North"],"building":["w1447921006",101.675832,3.118644],"units":1},{"id":"dohaCC","name":"City Center Doha","city":"Doha","district":"","cc":"QA","url":"https://citycenterdoha.com/services/","levels":[],"units":1},{"id":"moq","name":"Mall of Qatar","city":"Al Rayyan","district":"","cc":"QA","url":"https://www.mallofqatar.com.qa/en/services","levels":["G","1"],"building":["w463697424",51.349877,25.326737],"units":2},{"id":"klgateway","name":"KL Gateway Mall","city":"Kuala Lumpur","district":"","cc":"MY","url":"https://www.klgatewaymall.com/mall-services","levels":["B1","B2"],"building":["w479429086",101.663263,3.113618],"units":2},{"id":"avenuek","name":"Avenue K","city":"Kuala Lumpur","district":"","cc":"MY","url":"https://www.avenuek.com.my/services/","levels":["M"],"units":1},{"id":"mytown","name":"MyTOWN","city":"Kuala Lumpur","district":"","cc":"MY","url":"https://www.mytownkl.com.my/en/facilities","levels":["L5"],"building":["w408780563",101.723002,3.13476],"units":1}],"provinces":[["Adana",{"m":1450,"r":69,"mapped":1269,"linked":735,"review":77,"extra":10,"mall":1}],["Adıyaman",{"m":793,"r":10,"mapped":547,"linked":217,"review":50,"extra":3}],["Afyonkarahisar",{"m":1218,"r":10,"mapped":1210,"linked":392,"review":118,"extra":7}],["Aksaray",{"m":606,"r":13,"mapped":642,"linked":195,"review":37,"extra":9}],["Amasya",{"m":680,"r":16,"mapped":580,"linked":277,"review":35,"extra":5}],["Ankara",{"m":2825,"r":438,"mapped":3623,"linked":1413,"review":409,"extra":47,"mall":15}],["Antalya",{"m":2262,"r":55,"mapped":2263,"linked":761,"review":184,"extra":19,"mall":2}],["Ardahan",{"m":282,"r":2,"mapped":171,"linked":61,"review":4,"extra":2}],["Artvin",{"m":679,"r":13,"mapped":339,"linked":107,"review":27,"extra":3}],["Aydın",{"m":1123,"r":22,"mapped":920,"linked":365,"review":81,"extra":6,"mall":1}],["Ağrı",{"m":929,"r":18,"mapped":499,"linked":223,"review":19,"extra":4}],["Balıkesir",{"m":1660,"r":35,"mapped":1549,"linked":800,"review":120,"extra":18}],["Bartın",{"m":775,"r":9,"mapped":522,"linked":127,"review":27,"extra":1}],["Batman",{"m":684,"r":38,"mapped":513,"linked":220,"review":31,"extra":6,"mall":2}],["Bayburt",{"m":247,"r":10,"mapped":280,"linked":119,"review":22,"extra":0}],["Bilecik",{"m":405,"r":25,"mapped":467,"linked":213,"review":31,"extra":1}],["Bingöl",{"m":613,"r":27,"mapped":273,"linked":92,"review":15,"extra":2}],["Bitlis",{"m":733,"r":18,"mapped":372,"linked":170,"review":25,"extra":5}],["Bolu",{"m":1234,"r":34,"mapped":733,"linked":274,"review":36,"extra":5,"mall":1}],["Burdur",{"m":530,"r":7,"mapped":510,"linked":208,"review":40,"extra":2}],["Bursa",{"m":1771,"r":59,"mapped":2066,"linked":1062,"review":156,"extra":24,"mall":1}],["Denizli",{"m":1226,"r":21,"mapped":1157,"linked":481,"review":85,"extra":14}],["Diyarbakır",{"m":1960,"r":99,"mapped":974,"linked":370,"review":58,"extra":9,"mall":1}],["Düzce",{"m":675,"r":15,"mapped":691,"linked":259,"review":61,"extra":7,"mall":1}],["Edirne",{"m":407,"r":5,"mapped":433,"linked":207,"review":39,"extra":9}],["Elazığ",{"m":1012,"r":11,"mapped":676,"linked":264,"review":44,"extra":3}],["Erzincan",{"m":565,"r":25,"mapped":412,"linked":160,"review":39,"extra":2,"mall":2}],["Erzurum",{"m":1620,"r":17,"mapped":1089,"linked":500,"review":60,"extra":8}],["Eskişehir",{"m":781,"r":17,"mapped":888,"linked":425,"review":61,"extra":5,"mall":1}],["Gaziantep",{"m":1107,"r":22,"mapped":1083,"linked":502,"review":86,"extra":9}],["Giresun",{"m":1575,"r":52,"mapped":1136,"linked":275,"review":46,"extra":3}],["Gümüşhane",{"m":545,"r":7,"mapped":442,"linked":151,"review":31,"extra":0}],["Hakkari",{"m":495,"r":6,"mapped":203,"linked":68,"review":5,"extra":2}],["Hatay",{"m":1110,"r":21,"mapped":876,"linked":390,"review":62,"extra":10}],["Isparta",{"m":718,"r":27,"mapped":646,"linked":217,"review":49,"extra":12}],["Iğdır",{"m":249,"r":6,"mapped":178,"linked":58,"review":6,"extra":3}],["Kahramanmaraş",{"m":1355,"r":39,"mapped":1039,"linked":357,"review":90,"extra":17}],["Karabük",{"m":901,"r":50,"mapped":479,"linked":141,"review":38,"extra":4}],["Karaman",{"m":515,"r":3,"mapped":400,"linked":192,"review":23,"extra":5}],["Kars",{"m":511,"r":9,"mapped":256,"linked":117,"review":13,"extra":2}],["Kastamonu",{"m":2548,"r":27,"mapped":1145,"linked":335,"review":51,"extra":9,"mall":1}],["Kayseri",{"m":1417,"r":19,"mapped":1865,"linked":967,"review":186,"extra":10,"mall":1}],["Kilis",{"m":223,"r":7,"mapped":155,"linked":80,"review":11,"extra":1}],["Kocaeli",{"m":1186,"r":70,"mapped":1319,"linked":520,"review":131,"extra":11,"mall":2}],["Konya",{"m":3220,"r":63,"mapped":4447,"linked":2556,"review":761,"extra":22,"mall":1}],["Kütahya",{"m":1231,"r":27,"mapped":1204,"linked":472,"review":101,"extra":12}],["Kırklareli",{"m":297,"r":13,"mapped":364,"linked":166,"review":19,"extra":3}],["Kırıkkale",{"m":368,"r":15,"mapped":348,"linked":154,"review":28,"extra":3}],["Kırşehir",{"m":497,"r":6,"mapped":401,"linked":176,"review":18,"extra":9}],["Malatya",{"m":999,"r":17,"mapped":720,"linked":250,"review":48,"extra":3}],["Manisa",{"m":1733,"r":37,"mapped":1400,"linked":660,"review":97,"extra":20}],["Mardin",{"m":1187,"r":11,"mapped":889,"linked":451,"review":61,"extra":5}],["Mersin",{"m":1555,"r":53,"mapped":1287,"linked":631,"review":113,"extra":12,"mall":3}],["Muğla",{"m":1078,"r":15,"mapped":1081,"linked":520,"review":83,"extra":10}],["Muş",{"m":604,"r":27,"mapped":361,"linked":140,"review":19,"extra":3}],["Nevşehir",{"m":497,"r":9,"mapped":574,"linked":196,"review":52,"extra":4}],["Niğde",{"m":440,"r":2,"mapped":436,"linked":140,"review":32,"extra":2}],["Ordu",{"m":2044,"r":38,"mapped":1509,"linked":359,"review":81,"extra":10}],["Osmaniye",{"m":607,"r":8,"mapped":532,"linked":200,"review":48,"extra":5}],["Rize",{"m":1062,"r":37,"mapped":814,"linked":134,"review":59,"extra":4}],["Sakarya",{"m":1299,"r":55,"mapped":1278,"linked":508,"review":155,"extra":8,"mall":1}],["Samsun",{"m":2695,"r":72,"mapped":2641,"linked":925,"review":156,"extra":10}],["Siirt",{"m":598,"r":50,"mapped":272,"linked":79,"review":21,"extra":8}],["Sinop",{"m":1130,"r":28,"mapped":459,"linked":126,"review":22,"extra":2}],["Sivas",{"m":1371,"r":16,"mapped":1100,"linked":512,"review":44,"extra":5}],["Tekirdağ",{"m":539,"r":40,"mapped":677,"linked":371,"review":58,"extra":4}],["Tokat",{"m":1156,"r":29,"mapped":874,"linked":339,"review":56,"extra":4}],["Trabzon",{"m":2043,"r":37,"mapped":1754,"linked":396,"review":125,"extra":16,"mall":1}],["Tunceli",{"m":79,"r":9,"mapped":132,"linked":22,"review":3,"extra":0}],["Uşak",{"m":572,"r":12,"mapped":727,"linked":386,"review":50,"extra":4}],["Van",{"m":1392,"r":48,"mapped":1840,"linked":1240,"review":97,"extra":1}],["Yalova",{"m":161,"r":10,"mapped":252,"linked":70,"review":23,"extra":3}],["Yozgat",{"m":981,"r":18,"mapped":981,"linked":399,"review":54,"extra":5,"mall":1}],["Zonguldak",{"m":1512,"r":22,"mapped":911,"linked":206,"review":57,"extra":10,"mall":1}],["Çanakkale",{"m":828,"r":9,"mapped":701,"linked":345,"review":44,"extra":2}],["Çankırı",{"m":687,"r":28,"mapped":616,"linked":241,"review":38,"extra":8,"mall":1}],["Çorum",{"m":1249,"r":31,"mapped":901,"linked":381,"review":48,"extra":7,"mall":1}],["İstanbul",{"m":3216,"r":442,"mapped":5143,"linked":2208,"review":674,"extra":60,"mall":17}],["İzmir",{"m":1814,"r":131,"mapped":1905,"linked":877,"review":182,"extra":9,"mall":3}],["Şanlıurfa",{"m":2195,"r":37,"mapped":1479,"linked":555,"review":83,"extra":7}],["Şırnak",{"m":579,"r":11,"mapped":394,"linked":144,"review":16,"extra":4}]],"countries":[["TR",{"m":87715,"r":3016,"mapped":78294,"linked":32602,"review":6445,"extra":638,"mall":62}],["SA",{"m":4065,"r":20,"mapped":4085,"mall":3}],["MY",{"m":426,"r":451,"mapped":863,"mall":16}],["AE",{"m":604,"r":5,"mapped":605,"mall":4}],["QA",{"m":534,"r":4,"mapped":534,"mall":4}],["ID",{"m":0,"r":3,"mapped":0,"mall":3}],["PK",{"m":0,"r":2,"mapped":0,"mall":2}],["KW",{"m":797,"r":2,"mapped":798,"mall":1}],["OM",{"m":204,"r":6,"mapped":209,"mall":1}],["TH",{"m":0,"r":5,"mapped":0,"mall":5}],["GB",{"m":264,"r":2,"mapped":266}],["FR",{"m":170,"r":1,"mapped":171}],["US",{"m":5,"r":0,"mapped":5}],["DE",{"m":70,"r":2,"mapped":72}],["EG",{"m":607,"r":3,"mapped":610}],["BA",{"m":1428,"r":1,"mapped":1429}],["JP",{"m":2,"r":0,"mapped":2}],["JO",{"m":989,"r":4,"mapped":993}],["LB",{"m":1109,"r":2,"mapped":1111}],["XK",{"m":653,"r":0,"mapped":653}],["AL",{"m":668,"r":0,"mapped":668}],["AZ",{"m":1142,"r":2,"mapped":1144}],["TN",{"m":2383,"r":2,"mapped":2385}],["MA",{"m":4390,"r":11,"mapped":4401}],["BH",{"m":513,"r":3,"mapped":516}],["SG",{"m":48,"r":0,"mapped":48}],["BN",{"m":38,"r":6,"mapped":44}]]};
const pop43={"year":2025,"provinces":{"Adana":2283609,"Giresun":455074,"Samsun":1392403,"Adıyaman":617821,"Gümüşhane":138807,"Siirt":332369,"Afyonkarahisar":751808,"Hakkari":279681,"Sinop":225848,"Ağrı":491489,"Hatay":1577531,"Sivas":631401,"Amasya":342242,"Isparta":445303,"Tekirdağ":1208441,"Ankara":5910320,"Mersin":1956428,"Tokat":614141,"Antalya":2777677,"İstanbul":15754053,"Trabzon":823323,"Artvin":167531,"İzmir":4504185,"Tunceli":85083,"Aydın":1172107,"Kars":268991,"Şanlıurfa":2265800,"Balıkesir":1284517,"Kastamonu":379934,"Uşak":374405,"Bilecik":228995,"Kayseri":1458991,"Van":1112013,"Bingöl":282299,"Kırklareli":379595,"Yozgat":413208,"Bitlis":360423,"Kırşehir":242777,"Zonguldak":585203,"Bolu":327173,"Kocaeli":2161171,"Aksaray":441136,"Burdur":277226,"Konya":2343409,"Bayburt":82836,"Bursa":3263011,"Kütahya":570478,"Karaman":262355,"Çanakkale":573976,"Malatya":755854,"Kırıkkale":282830,"Çankırı":200549,"Manisa":1477756,"Batman":662626,"Çorum":519590,"Kahramanmaraş":1146278,"Şırnak":573666,"Denizli":1060975,"Mardin":903576,"Bartın":206663,"Diyarbakır":1852356,"Muğla":1099547,"Ardahan":90392,"Edirne":422438,"Muş":389127,"Iğdır":205071,"Elazığ":605678,"Nevşehir":320150,"Yalova":311635,"Erzincan":239625,"Niğde":374492,"Karabük":249614,"Erzurum":736877,"Ordu":768087,"Kilis":157363,"Eskişehir":927956,"Rize":346947,"Osmaniye":564123,"Gaziantep":2222415,"Sakarya":1123693,"Düzce":415622},"pops":{"AW":109545,"AF":43844111,"AO":39040039,"AL":2349622,"AD":82904,"AE":11513149,"AR":45851378,"AM":3086600,"AS":46029,"AG":94209,"AU":27611026,"AT":9206585,"AZ":10243620,"BI":14390003,"BE":11919402,"BJ":14814460,"BF":24074580,"BD":175686899,"BG":6430284,"BH":1603260,"BS":403033,"BA":3140095,"BY":9082690,"BZ":422924,"BM":64555,"BO":12581843,"BR":212812405,"BB":282623,"BN":466330,"BT":796682,"BW":2562122,"CF":5513282,"CA":41651653,"CH":9087659,"JG":168466,"CL":19859921,"CN":1406585000,"CI":32711547,"CM":29879337,"CD":112832473,"CG":6484437,"CO":53425635,"KM":882847,"CV":527326,"CR":5152950,"CU":10937203,"CW":157060,"KY":75844,"CY":1370754,"CZ":10912670,"DE":83522129,"DJ":1184076,"DM":65871,"DK":6009169,"DO":11520487,"DZ":47435312,"EC":18289896,"EG":118365995,"ER":3607003,"ES":49359198,"EE":1365370,"ET":135472051,"FI":5644426,"FJ":933154,"FR":68997455,"FO":54862,"FM":113683,"GA":2593130,"GB":69502000,"GE":3935766,"GH":35064272,"GI":40126,"GN":15099727,"GM":2822093,"GW":2249515,"GQ":1938431,"GR":10369461,"GD":117303,"GL":56831,"GT":18687881,"GU":168999,"GY":835986,"HK":7498900,"HN":11005850,"HR":3874993,"HT":11906095,"HU":9513965,"ID":285721236,"IM":84118,"IN":1463865525,"IE":5475422,"IR":92417681,"IQ":47020774,"IS":391884,"IL":10122800,"IT":58943146,"JM":2837077,"JO":11520684,"JP":123366734,"KZ":20843754,"KE":57532493,"KG":7343064,"KH":17847982,"KI":136488,"KN":46922,"KR":51684564,"KW":4865298,"LA":7873046,"LB":5849421,"LR":5731206,"LY":7458555,"LC":180149,"LI":41057,"LK":21756000,"LS":2363325,"LT":2889128,"LU":686466,"LV":1852831,"MO":685900,"MF":24941,"MA":38430770,"MC":38341,"MD":2377108,"MG":32740678,"MV":529676,"MX":131946900,"MH":36282,"MK":1820509,"ML":25198821,"MT":581252,"MM":54850648,"ME":623115,"MN":3572835,"MP":43541,"MZ":35631653,"MR":5315065,"MU":1243741,"MW":22216120,"MY":35977838,"NA":3092816,"NC":295333,"NE":27917831,"NG":237527782,"NI":7007502,"NL":18087118,"NO":5610870,"NP":29618118,"NR":12025,"NZ":5324700,"OM":5494691,"PK":255219554,"PA":4571189,"PE":34576665,"PH":116786962,"PW":17663,"PG":10762817,"PL":36415130,"PR":3184835,"KP":26571036,"PT":11405627,"PY":7013078,"PS":5413596,"PF":282465,"QA":2873401,"RO":19042237,"RU":143513328,"RW":14569341,"SA":36973555,"SD":51662147,"SN":18931966,"SG":6111175,"SB":838645,"SL":8819794,"SV":6365503,"SM":34109,"SO":19654739,"RS":6549901,"SS":12188788,"ST":240254,"SR":639850,"SK":5414429,"SI":2132979,"SE":10596620,"SZ":1256174,"SX":43923,"SC":122730,"SY":25731836,"TC":46855,"TD":21003705,"TG":8591626,"TH":71619863,"TJ":10786734,"TM":7618847,"TL":1418517,"TO":103742,"TT":1367764,"TN":12348573,"TR":86092168,"TV":9492,"TZ":70545865,"UG":51384894,"UA":38980376,"UY":3384688,"US":341784857,"UZ":37053428,"VC":99924,"VE":28516896,"VG":39732,"VI":103792,"VN":101598527,"VU":335169,"WS":219306,"XK":1583956,"YE":41773878,"ZA":64747319,"ZM":21913874,"ZW":16950795,"TW":23299132,"EH":601000},"osm":{"ID":[67169,12104],"TR":[47926,458],"IR":[16582,189],"SA":[14486,174],"BD":[12497,2],"IN":[9689,12],"PK":[9001,8],"DZ":[8235,54],"MY":[4770,2510],"IQ":[5803,16],"LY":[5465,13],"RU":[4943,2],"SD":[4397,3],"MA":[4271,10],"AF":[3653,2],"YE":[3535,10],"SY":[3103,1],"AE":[3065,28],"SN":[3025,0],"EG":[2676,5],"BF":[2620,0],"OM":[2252,42],"TN":[2291,2],"UZ":[2290,1],"CN":[2278,0],"PS":[2233,9],"KW":[1837,1],"DE":[1662,16],"SO":[1723,0],"TZ":[1570,0],"GB":[1404,33],"BA":[1407,1],"ML":[1399,0],"US":[1281,5],"CI":[1381,0],"NE":[1311,0],"GN":[1296,0],"KZ":[1276,1],"PH":[1216,11],"GH":[1152,0],"FR":[1126,1],"CM":[1129,0],"AZ":[1096,5],"LB":[1084,2],"JO":[972,5],"BH":[859,4],"KG":[835,0],"MR":[779,0],"NG":[737,0],"QA":[714,5],"AL":[665,1],"TG":[656,0],"KE":[646,1],"BJ":[640,0],"XK":[633,1],"TH":[625,2],"LK":[568,1],"UG":[558,0],"IL":[476,1],"NL":[369,2],"MK":[358,2],"CA":[346,6],"ET":[346,2],"NP":[336,0],"BG":[330,0],"MV":[325,2],"SL":[309,0],"ZA":[297,5],"BE":[289,0],"KM":[264,0],"TJ":[263,0],"ES":[234,0],"GM":[236,0],"RS":[207,0],"MM":[203,0],"AT":[183,3],"TM":[195,0],"TD":[191,0],"CY":[174,3],"AU":[141,5],"ME":[159,0],"DJ":[150,0],"IT":[141,0],"GE":[125,0],"MZ":[120,0],"BN":[109,11],"MG":[113,0],"CD":[105,0],"GR":[103,1],"MW":[98,0],"KH":[95,1],"MU":[90,1],"CH":[76,0],"SE":[69,0],"SG":[75,1],"NZ":[65,4],"GY":[69,0],"ER":[68,0],"TT":[67,0],"PL":[23,0],"RO":[61,0],"BR":[40,0],"LR":[56,0],"JP":[43,3],"DK":[39,0],"SR":[35,0],"NO":[31,0],"VN":[28,0],"ZM":[31,0],"GA":[29,0],"IE":[24,1],"UA":[28,0],"FI":[26,0],"SS":[27,0],"PT":[22,0],"RW":[24,0],"TW":[12,3],"HR":[21,0],"FJ":[17,0],"BI":[18,0],"BW":[16,1],"BY":[17,0],"HU":[14,0],"KR":[11,1],"GW":[15,0],"MX":[11,0],"EC":[6,0],"HK":[8,0],"CF":[12,0],"MN":[12,0],"ZW":[12,0],"CG":[11,0],"PA":[9,1],"AR":[6,0],"CL":[7,0],"VE":[8,0],"CO":[6,0],"PR":[7,0],"CZ":[4,0],"LS":[6,0],"NA":[6,0],"BB":[5,0],"TL":[5,0],"AO":[4,0],"HT":[4,0],"LT":[4,0],"LU":[4,0],"PE":[4,0],"PG":[4,0],"PY":[4,0],"AM":[3,0],"BS":[2,0],"BZ":[3,0],"EE":[3,0],"GT":[2,0],"NC":[3,0],"SC":[3,0],"SI":[3,0],"AW":[2,0],"CR":[1,0],"DO":[2,0],"GI":[2,0],"GQ":[2,0],"IS":[2,0],"LA":[2,0],"MD":[2,0],"SK":[2,0],"SZ":[2,0],"UY":[1,0],"WS":[1,0],"BM":[1,0],"BO":[1,0],"CU":[1,0],"CW":[1,0],"DM":[1,0],"EH":[1,0],"GD":[1,0],"IM":[1,0],"JM":[1,0],"KI":[1,0],"KN":[1,0],"KP":[1,0],"LC":[1,0],"LV":[1,0],"MH":[1,0],"MO":[1,0],"MT":[1,0],"NI":[1,0],"SX":[1,0],"TV":[1,0]},"osmDate":"2026-12-20","wbDate":"2026-12-16","urls":{"TR":"https://veriportali.tuik.gov.tr/Bulten/Index?p=53899","WB":"https://data.worldbank.org/indicator/SP.POP.TOTL","TW":"https://www.moi.gov.tw/News_Content.aspx?n=9&s=335870","EH":"https://data.un.org/legacy/en/iso/eh.html","OSM":"https://deen2u.com/api/mosques/countries"}};
const coverage44={"asOf":"2026-12-26","more":{"YT":[337000,"https://data.un.org/legacy/en/iso/yt.html"],"RE":[882000,"https://data.un.org/legacy/en/iso/re.html"],"GF":[314000,"https://data.un.org/legacy/en/iso/gf.html"],"BQ":[31000,"https://data.un.org/legacy/en/iso/bq.html"],"AI":[15000,"https://data.un.org/legacy/en/iso/ai.html"],"MQ":[340000,"https://data.un.org/legacy/en/iso/mq.html"]},"directory":{"SA":[69811,"https://masajed.org/explore/saudi-arabia"],"EG":[63481,"https://masajed.org/explore/egypt"],"ID":[60902,"https://masajed.org/explore/indonesia"],"YE":[34557,"https://masajed.org/explore/yemen"],"MA":[26520,"https://masajed.org/explore/morocco"],"NG":[23331,"https://masajed.org/explore/nigeria"],"TR":[22432,"https://masajed.org/explore/turkiye"],"DZ":[19152,"https://masajed.org/explore/algeria"],"IN":[14861,"https://masajed.org/explore/india"],"MY":[13588,"https://masajed.org/explore/malaysia"],"TH":[4237,"https://masajed.org/explore/thailand"],"US":[3569,"https://masajed.org/explore/united-states"],"BD":[2638,"https://masajed.org/explore/bangladesh"],"PK":[2615,"https://masajed.org/explore/pakistan"],"GB":[1866,"https://masajed.org/explore/united-kingdom"],"DE":[1733,"https://masajed.org/explore/germany"],"JO":[1716,"https://masajed.org/explore/jordan"],"FR":[1325,"https://masajed.org/explore/france"],"BH":[1049,"https://masajed.org/explore/bahrain"],"IR":[1037,"https://masajed.org/explore/iran"],"QA":[909,"https://masajed.org/explore/qatar"],"AE":[878,"https://masajed.org/explore/united-arab-emirates"],"IQ":[747,"https://masajed.org/explore/iraq"],"LY":[687,"https://masajed.org/explore/libya"],"CA":[662,"https://masajed.org/explore/canada"],"CD":[620,"https://masajed.org/explore/congo-kinshasa"],"NL":[529,"https://masajed.org/explore/netherlands"],"BA":[512,"https://masajed.org/explore/bosnia-herzegovina"],"TN":[463,"https://masajed.org/explore/tunisia"],"PH":[463,"https://masajed.org/explore/philippines"],"ZA":[442,"https://masajed.org/explore/south-africa"],"SY":[434,"https://masajed.org/explore/syria"],"AZ":[394,"https://masajed.org/explore/azerbaijan"],"KW":[364,"https://masajed.org/explore/kuwait"],"AU":[345,"https://masajed.org/explore/australia"],"MK":[344,"https://masajed.org/explore/north-macedonia"],"RU":[323,"https://masajed.org/explore/russia"],"BE":[319,"https://masajed.org/explore/belgium"],"LK":[313,"https://masajed.org/explore/sri-lanka"],"UZ":[290,"https://masajed.org/explore/uzbekistan"],"PS":[286,"https://masajed.org/explore/palestine"],"YT":[286,"https://masajed.org/explore/mayotte"],"BR":[284,"https://masajed.org/explore/brazil"],"LB":[262,"https://masajed.org/explore/lebanon"],"ES":[257,"https://masajed.org/explore/spain"],"OM":[249,"https://masajed.org/explore/oman"],"XK":[227,"https://masajed.org/explore/kosovo"],"CN":[220,"https://masajed.org/explore/china"],"KE":[216,"https://masajed.org/explore/kenya"],"AT":[213,"https://masajed.org/explore/austria"],"IT":[210,"https://masajed.org/explore/italy"],"CH":[198,"https://masajed.org/explore/switzerland"],"AL":[153,"https://masajed.org/explore/albania"],"GR":[152,"https://masajed.org/explore/greece"],"CY":[147,"https://masajed.org/explore/cyprus"],"BN":[141,"https://masajed.org/explore/brunei"],"CI":[140,"https://masajed.org/explore/cote-d-ivoire"],"JP":[140,"https://masajed.org/explore/japan"],"SE":[133,"https://masajed.org/explore/sweden"],"IL":[126,"https://masajed.org/explore/israel"],"SD":[121,"https://masajed.org/explore/sudan"],"GH":[120,"https://masajed.org/explore/ghana"],"TZ":[119,"https://masajed.org/explore/tanzania"],"KZ":[105,"https://masajed.org/explore/kazakhstan"],"BG":[104,"https://masajed.org/explore/bulgaria"],"SN":[104,"https://masajed.org/explore/senegal"],"DK":[99,"https://masajed.org/explore/denmark"],"UA":[97,"https://masajed.org/explore/ukraine"],"SG":[94,"https://masajed.org/explore/singapore"],"NO":[87,"https://masajed.org/explore/norway"],"MU":[86,"https://masajed.org/explore/mauritius"],"ET":[85,"https://masajed.org/explore/ethiopia"],"AF":[81,"https://masajed.org/explore/afghanistan"],"NZ":[80,"https://masajed.org/explore/new-zealand"],"RS":[75,"https://masajed.org/explore/serbia"],"KR":[74,"https://masajed.org/explore/south-korea"],"UG":[71,"https://masajed.org/explore/uganda"],"MV":[65,"https://masajed.org/explore/maldives"],"SO":[61,"https://masajed.org/explore/somalia"],"TT":[61,"https://masajed.org/explore/trinidad-tobago"],"RO":[49,"https://masajed.org/explore/romania"],"CM":[45,"https://masajed.org/explore/cameroon"],"IE":[45,"https://masajed.org/explore/ireland"],"ME":[44,"https://masajed.org/explore/montenegro"],"PT":[43,"https://masajed.org/explore/portugal"],"MX":[42,"https://masajed.org/explore/mexico"],"MZ":[41,"https://masajed.org/explore/mozambique"],"FI":[37,"https://masajed.org/explore/finland"],"MR":[37,"https://masajed.org/explore/mauritania"],"MM":[33,"https://masajed.org/explore/myanmar-burma"],"GN":[30,"https://masajed.org/explore/guinea"],"NP":[30,"https://masajed.org/explore/nepal"],"KH":[30,"https://masajed.org/explore/cambodia"],"GE":[28,"https://masajed.org/explore/georgia"],"ML":[28,"https://masajed.org/explore/mali"],"VN":[28,"https://masajed.org/explore/vietnam"],"HK":[27,"https://masajed.org/explore/hong-kong-sar-china"],"TW":[26,"https://masajed.org/explore/taiwan"],"NE":[24,"https://masajed.org/explore/niger"],"RE":[22,"https://masajed.org/explore/reunion"],"BJ":[21,"https://masajed.org/explore/benin"],"ZM":[20,"https://masajed.org/explore/zambia"],"SR":[19,"https://masajed.org/explore/suriname"],"FJ":[18,"https://masajed.org/explore/fiji"],"BF":[17,"https://masajed.org/explore/burkina-faso"],"PL":[17,"https://masajed.org/explore/poland"],"GY":[17,"https://masajed.org/explore/guyana"],"KG":[17,"https://masajed.org/explore/kyrgyzstan"],"HU":[17,"https://masajed.org/explore/hungary"],"CO":[16,"https://masajed.org/explore/colombia"],"HR":[15,"https://masajed.org/explore/croatia"],"AM":[15,"https://masajed.org/explore/armenia"],"GM":[15,"https://masajed.org/explore/gambia"],"BY":[14,"https://masajed.org/explore/belarus"],"AR":[14,"https://masajed.org/explore/argentina"],"SL":[14,"https://masajed.org/explore/sierra-leone"],"KM":[12,"https://masajed.org/explore/comoros"],"MN":[11,"https://masajed.org/explore/mongolia"],"CL":[11,"https://masajed.org/explore/chile"],"DJ":[11,"https://masajed.org/explore/djibouti"],"TD":[11,"https://masajed.org/explore/chad"],"TM":[11,"https://masajed.org/explore/turkmenistan"],"VE":[11,"https://masajed.org/explore/venezuela"],"CZ":[10,"https://masajed.org/explore/czechia"],"MG":[10,"https://masajed.org/explore/madagascar"],"LU":[9,"https://masajed.org/explore/luxembourg"],"PR":[9,"https://masajed.org/explore/puerto-rico"],"LT":[8,"https://masajed.org/explore/lithuania"],"PE":[8,"https://masajed.org/explore/peru"],"MW":[8,"https://masajed.org/explore/malawi"],"GA":[7,"https://masajed.org/explore/gabon"],"SI":[7,"https://masajed.org/explore/slovenia"],"ER":[6,"https://masajed.org/explore/eritrea"],"EC":[6,"https://masajed.org/explore/ecuador"],"SV":[6,"https://masajed.org/explore/el-salvador"],"BO":[6,"https://masajed.org/explore/bolivia"],"LR":[6,"https://masajed.org/explore/liberia"],"TG":[6,"https://masajed.org/explore/togo"],"BB":[5,"https://masajed.org/explore/barbados"],"PA":[5,"https://masajed.org/explore/panama"],"TJ":[5,"https://masajed.org/explore/tajikistan"],"HT":[5,"https://masajed.org/explore/haiti"],"NA":[5,"https://masajed.org/explore/namibia"],"GT":[5,"https://masajed.org/explore/guatemala"],"ZW":[5,"https://masajed.org/explore/zimbabwe"],"CG":[5,"https://masajed.org/explore/congo-brazzaville"],"CR":[4,"https://masajed.org/explore/costa-rica"],"BW":[4,"https://masajed.org/explore/botswana"],"PY":[4,"https://masajed.org/explore/paraguay"],"TL":[4,"https://masajed.org/explore/timor-leste"],"MT":[4,"https://masajed.org/explore/malta"],"IS":[4,"https://masajed.org/explore/iceland"],"LV":[4,"https://masajed.org/explore/latvia"],"BI":[4,"https://masajed.org/explore/burundi"],"GF":[4,"https://masajed.org/explore/french-guiana"],"PG":[3,"https://masajed.org/explore/papua-new-guinea"],"JM":[3,"https://masajed.org/explore/jamaica"],"SC":[3,"https://masajed.org/explore/seychelles"],"BS":[3,"https://masajed.org/explore/bahamas"],"DO":[3,"https://masajed.org/explore/dominican-republic"],"CF":[3,"https://masajed.org/explore/central-african-republic"],"SK":[3,"https://masajed.org/explore/slovakia"],"LI":[3,"https://masajed.org/explore/liechtenstein"],"BM":[3,"https://masajed.org/explore/bermuda"],"UY":[3,"https://masajed.org/explore/uruguay"],"BZ":[2,"https://masajed.org/explore/belize"],"CW":[2,"https://masajed.org/explore/curacao"],"CU":[2,"https://masajed.org/explore/cuba"],"RW":[2,"https://masajed.org/explore/rwanda"],"SZ":[2,"https://masajed.org/explore/eswatini"],"LA":[2,"https://masajed.org/explore/laos"],"GW":[2,"https://masajed.org/explore/guinea-bissau"],"NC":[2,"https://masajed.org/explore/new-caledonia"],"LS":[2,"https://masajed.org/explore/lesotho"],"MD":[2,"https://masajed.org/explore/moldova"],"VI":[2,"https://masajed.org/explore/u-s-virgin-islands"],"HN":[2,"https://masajed.org/explore/honduras"],"SS":[2,"https://masajed.org/explore/south-sudan"],"BT":[1,"https://masajed.org/explore/bhutan"],"MH":[1,"https://masajed.org/explore/marshall-islands"],"MF":[1,"https://masajed.org/explore/st-martin"],"TO":[1,"https://masajed.org/explore/tonga"],"DM":[1,"https://masajed.org/explore/dominica"],"TV":[1,"https://masajed.org/explore/tuvalu"],"GQ":[1,"https://masajed.org/explore/equatorial-guinea"],"EE":[1,"https://masajed.org/explore/estonia"],"NI":[1,"https://masajed.org/explore/nicaragua"],"KP":[1,"https://masajed.org/explore/north-korea"],"AQ":[1,"https://masajed.org/explore/antarctica"],"BQ":[1,"https://masajed.org/explore/caribbean-netherlands"],"AO":[1,"https://masajed.org/explore/angola"],"CX":[1,"https://masajed.org/explore/christmas-island"],"AI":[1,"https://masajed.org/explore/anguilla"],"MQ":[1,"https://masajed.org/explore/martinique"],"MO":[1,"https://masajed.org/explore/macao-sar-china"]},"records":{"ID":{"name":"SIMAS","date":"2026","m":320217,"r":396540,"total":716757,"kind":"register","url":"https://simas.kemenag.go.id/statistik"},"PK":{"name":"PBS · Economic Census","date":"2023","m":600403,"r":null,"total":600403,"kind":"mosques","url":"https://www.pbs.gov.pk/wp-content/uploads/2020/07/Economic_Census_Report.pdf#page=67"},"SA":{"name":"GASTAT","date":"2024","m":78094,"r":null,"total":78094,"kind":"mosques","url":"https://www.stats.gov.sa/documents/20117/2435281/__Services%2BStatistics%2B2024%2BEn.pdf/6046dff8-3898-d85d-83c1-51f0c748c09d?t=1761111547986#page=1"},"EG":{"name":"CAPMAS · Islam Museum","date":"2024","m":101115,"r":55153,"total":156268,"kind":"register","url":"https://islam.museum/en/figure/egypt-mosques-capmas-2024/"},"UZ":{"name":"gov.uz","date":"2026","m":2160,"r":null,"total":2160,"kind":"mosques","url":"https://gov.uz/oz/religions/news/view/194128"},"MY":{"name":"JAKIM · SISMIM","date":"2026","m":6924,"r":null,"total":25793,"kind":"registryTotal","url":"https://masjid.islam.gov.my/maklumatMasjidSurau","mUrl":"https://masjid.islam.gov.my/cetakMasjidDanSurau"},"SG":{"name":"MUIS","date":"2026","m":70,"r":null,"total":70,"kind":"mosques","url":"https://www.muis.gov.sg/community/mosque/mosque-directory/"},"TH":{"name":"CICOT","date":"2026","m":3808,"r":null,"total":3808,"kind":"mosques","url":"https://cicot.or.th/mosque/lists/2"},"GB":{"name":"Muslims in Britain","date":"2026","m":null,"r":null,"total":2187,"kind":"registryTotal","url":"https://muslimsinbritain.org/statistics/statistics01.php"},"BD":{"name":"BSS · Parliament","date":"2020","m":331125,"r":null,"total":331125,"kind":"estimate","url":"https://www.bssnews.net/js-session/399630"},"US":{"name":"US Mosque Survey","date":"2020","m":2769,"r":null,"total":2769,"kind":"mosques","url":"https://ispu.org/reports-and-analysis/report-1-mosque-survey-2020/"},"AE":{"name":"WAM","date":"2020","m":9123,"r":null,"total":9123,"kind":"estimate","url":"https://www.wam.ae/ar/article/hszre1cc-%D8%A7%D9%84%D8%AA%D9%86%D8%A7%D9%81%D8%B3%D9%8A%D8%A9-%D9%88%D8%A7%D9%84%D8%A5%D8%AD%D8%B5%D8%A7%D8%A1-9123-%D9%85%D8%B3%D8%AC%D8%AF%D8%A7-%D8%A8%D8%A7%D9%84%D8%AF%D9%88%D9%84%D8%A9-%D8%A8%D9%86%D9%87%D8%A7%D9%8A%D8%A9-2020"},"AD":{"name":"IRF","date":"2022","m":0,"r":2,"total":2,"kind":"report","url":"https://2021-2025.state.gov/wp-content/uploads/2023/04/441219-ANDORRA-2022-INTERNATIONAL-RELIGIOUS-FREEDOM-REPORT.pdf#page=7"},"MC":{"name":"IRF","date":"2022","m":0,"r":null,"total":null,"kind":"missingRooms","url":"https://2021-2025.state.gov/wp-content/uploads/2023/04/441219-MONACO-2022-INTERNATIONAL-RELIGIOUS-FREEDOM-REPORT.pdf#page=4"},"AG":{"kind":"local","links":[["Antigua & Barbuda International Islamic Society","https://directory.alfafaa.com/listing/antigua-barduda-international-islamic-society-masjid/"]]},"JG":{"kind":"local","links":[["Jersey Islamic Centre","https://www.jerseyislamiccenter.com/home"],["Guernsey Islamic Charitable Trust","https://islaminguernsey.com/"]]},"CV":{"kind":"local","links":[["Achada São Filipe","https://www.baraafrika.com/listings/mesquita-da-comunidade-islamica-de-cabo-verde-praia"]]},"KY":{"kind":"local","links":[["Islamic Society of the Cayman Islands","https://islam.ky/services-and-facilities/masjid-services/"]]},"GU":{"kind":"local","links":[["Masjid Al-Noor","https://www.islapublic.org/news/2024-04-15/guams-muslim-community-faces-food-challenges-during-a-sacred-month"]]},"MP":{"kind":"local","links":[["Garapan Muslim Mosque","https://marianaslabor.net/jvapub_view.asp?jvaID=81594"]]},"PW":{"kind":"local","links":[["Palau Central Mosque","https://www.palaucentralmosque.com/"]]},"SB":{"kind":"local","links":[["Mbokonavera Mosque","https://www.solomonstarnews.com/indonesia-strengthens-friendship-with-si-through-humanitarian-community-engagement-activities/"],["White River Mosque","https://www.solomonwater.com.sb/files/docs/IEE_Report_Honiara_WS_ver6_5Oct21%28Final%29%281%29_compressed.pdf#page=140"]]},"SM":{"kind":"local","links":[["Gualdicciolo","https://rm.coe.int/fifth-report-on-san-marino-italian-translation-/16808b5bd8#page=22"]]},"ST":{"kind":"local","links":[["Escola Portuguesa · São Tomé","https://www.escolaportuguesastp.com/_files/ugd/cf1fe3_17454523df484743b4f90a6c465401be.pdf#page=1"]]},"TC":{"kind":"local","links":[["TCI Muslim Association","https://www.tcimuslims.com/about-tci/"]]},"VC":{"kind":"local","links":[["Masjid Al Islam","https://directory.alfafaa.com/listing/masjid-al-islam/"]]},"VG":{"kind":"local","links":[["Masjid Al Rahma","https://dawa.center/islamic_centre/3668?lang=en"]]},"VU":{"kind":"local","links":[["Port Vila Grand Mosque","https://en.wikipedia.org/wiki/Port_Vila_Grand_Mosque"]]}}};
const sources46={"AZ":{"name":"SCARA","date":"2026-12-26","m":2389,"r":null,"total":2389,"kind":"mosques","url":"https://scara.gov.az/az/dini-abideler/statistika","scope":["İstatistik sayfasının erişim tarihi","Statistics page access date"]},"KZ":{"name":"Gov.kz","date":"2026-12-26","m":2857,"r":null,"total":2857,"kind":"mosques","url":"https://www.gov.kz/org/mam/activities/141?lang=en","scope":["Bakanlık sayfasının erişim tarihi","Ministry page access date"]},"KG":{"name":"SAMK · Asia-Plus","date":"2026-10-23","m":4470,"r":null,"total":4470,"kind":"mosques","url":"https://asiaplus.news/en/2026/10/23/all-mosques-in-kyrgyzstan-to-be-transferred-to-the-muftiates-balance-sheet/","scope":["Envanter kontrolü sürüyor","Inventory under review"]},"DZ":{"name":"MARW","date":"2025","m":19985,"r":null,"total":19985,"kind":"mosques","url":"https://marw.gov.dz/%D8%A3%D8%AE%D8%A8%D8%A7%D8%B1/%D9%88%D8%B2%D9%8A%D8%B1-%D8%A7%D9%84%D8%B4%D8%A4%D9%88%D9%86-%D8%A7%D9%84%D8%AF%D9%8A%D9%86%D9%8A%D8%A9-%D9%88%D8%A7%D9%84%D8%A3%D9%88%D9%82%D8%A7%D9%81-%D9%8A%D9%82%D8%AF%D9%85-%D8%B9%D8%B1%D8%B6%D8%A7-%D8%B9%D9%86-%D8%A7%D9%84%D9%82%D8%B7%D8%A7%D8%B9-%D8%A8%D8%A7%D9%84%D9%85%D8%AC%D9%84%D8%B3-%D8%A7%D9%84%D8%B4%D8%B9%D8%A8%D9%8A-%D8%A7%D9%84%D9%88%D8%B7%D9%86%D9%8A","scope":["24.461 kayıt içinde faal camiler","Active mosques among 24,461 listings"]},"BN":{"name":"DEPS · 13.2","date":"2024","m":103,"r":16,"total":119,"kind":"register","url":"https://deps.mofe.gov.bn/wp-content/uploads/2025/09/YearBook.pdf#page=114","scope":["5 surau ve 11 balai ibadat mescit grubunda","Room count includes 5 surau and 11 balai ibadat"]},"OM":{"name":"NCSI · 20.7","date":"2025","m":null,"r":null,"total":15910,"kind":"registryTotal","url":"https://api.ncsi.gov.om/uploads/pdfs/statistical_year_book_2026___issue_54_1777550341.pdf","scope":["Bayram namazı alanları dahil","Includes Eid prayer grounds"]},"QA":{"name":"NPC","date":"2022","m":null,"r":null,"total":2237,"kind":"registryTotal","url":"https://www.npc.qa/en/statistics/Statistical%20Releases/Social/General%20Social%20Statistics/QatarSocialStatistics/Qatar%20Social%20Statistics%202013-%202022.pdf#page=31","scope":["Geçici ve özel ibadet alanları dahil","Includes temporary and private prayer spaces"]}};
const directory47={"date":"2026-12-26","more":{"GP":[374000,"https://data.un.org/legacy/en/iso/gp.html"],"CK":[13000,"https://data.un.org/legacy/en/iso/ck.html"],"NU":[2000,"https://data.un.org/legacy/en/iso/nu.html"],"SH":[5000,"https://data.un.org/legacy/en/iso/sh.html"]},"records":{"ID":[25081,664,"indonesia"],"PK":[20848,0,"pakistan"],"IN":[15378,9,"india"],"DZ":[12408,1,"algeria"],"BD":[12097,0,"bangladesh"],"MA":[11410,0,"morocco"],"MY":[9692,3214,"malaysia"],"SA":[9132,2,"saudi-arabia"],"AF":[4110,0,"afghanistan"],"EG":[3605,0,"egypt"],"US":[3485,8,"united-states"],"IR":[3293,0,"iran"],"OM":[3219,3,"oman"],"TR":[2894,0,"turkey"],"LY":[2842,0,"libya"],"TN":[2835,0,"tunisia"],"UG":[2542,1,"uganda"],"SY":[2501,0,"syria"],"JO":[2298,0,"jordan"],"GB":[2290,2,"united-kingdom"],"NG":[2233,1,"nigeria"],"AZ":[1882,0,"azerbaijan"],"KE":[1761,0,"kenya"],"ZA":[1697,39,"south-africa"],"SD":[1685,0,"sudan"],"CN":[1683,0,"china"],"FR":[1564,1,"france"],"PH":[1516,2,"philippines"],"DE":[1473,0,"germany"],"LK":[1426,0,"sri-lanka"],"BA":[1360,0,"bosnia-and-herzegovina"],"TH":[1185,13,"thailand"],"IL":[1119,0,"israel"],"RU":[1104,0,"russia"],"UZ":[1040,0,"uzbekistan"],"BF":[1013,0,"burkina-faso"],"CA":[985,6,"canada"],"AE":[983,2,"united-arab-emirates"],"IQ":[958,0,"iraq"],"MW":[952,1,"malawi"],"GH":[892,0,"ghana"],"IT":[843,0,"italy"],"NP":[824,4,"nepal"],"AL":[822,5,"albania"],"SO":[777,0,"somalia"],"ET":[774,0,"ethiopia"],"CI":[766,0,"ivory-coast"],"AU":[739,10,"australia"],"QA":[715,0,"qatar"],"KZ":[671,0,"kazakhstan"],"BJ":[652,0,"benin"],"LB":[648,0,"lebanon"],"ML":[647,0,"mali"],"ES":[645,0,"spain"],"MV":[637,0,"maldives"],"GM":[632,0,"gambia"],"TZ":[610,0,"tanzania"],"MM":[515,0,"myanmar"],"MZ":[483,0,"mozambique"],"BG":[479,0,"bulgaria"],"JP":[447,7,"japan"],"MK":[445,0,"north-macedonia"],"BE":[434,0,"belgium"],"KM":[422,0,"comoros"],"CM":[414,0,"cameroon"],"NE":[413,1,"niger"],"TM":[393,0,"turkmenistan"],"KW":[375,0,"kuwait"],"SN":[352,0,"senegal"],"AT":[342,0,"austria"],"BH":[330,0,"bahrain"],"ER":[326,0,"eritrea"],"SE":[324,0,"sweden"],"MU":[319,0,"mauritius"],"YE":[319,0,"yemen"],"RS":[308,0,"serbia"],"NL":[299,0,"netherlands"],"BR":[285,0,"brazil"],"KR":[282,8,"south-korea"],"KG":[277,0,"kyrgyzstan"],"MG":[271,0,"madagascar"],"CD":[236,0,"dr-congo"],"BI":[229,0,"burundi"],"GN":[228,0,"guinea"],"ZM":[223,0,"zambia"],"CY":[220,0,"cyprus"],"TJ":[216,0,"tajikistan"],"TD":[215,0,"chad"],"MX":[197,6,"mexico"],"DK":[184,0,"denmark"],"CH":[184,0,"switzerland"],"ZW":[184,1,"zimbabwe"],"TT":[183,0,"trinidad-and-tobago"],"RW":[181,0,"rwanda"],"MR":[177,0,"mauritania"],"XK":[176,0,"kosovo"],"NO":[176,0,"norway"],"SL":[167,0,"sierra-leone"],"DJ":[166,0,"djibouti"],"BN":[155,7,"brunei"],"GY":[140,0,"guyana"],"KH":[139,7,"cambodia"],"VN":[139,4,"vietnam"],"NZ":[138,2,"new-zealand"],"PT":[136,0,"portugal"],"SG":[123,6,"singapore"],"RO":[122,0,"romania"],"SR":[120,0,"suriname"],"YT":[118,0,"mayotte"],"IE":[116,0,"ireland"],"AO":[104,0,"angola"],"GE":[101,0,"georgia"],"FI":[99,0,"finland"],"FJ":[97,0,"fiji"],"GR":[96,0,"greece"],"TG":[95,0,"togo"],"CG":[92,0,"congo"],"HK":[90,1,"hong-kong"],"TW":[87,23,"taiwan"],"CO":[86,2,"colombia"],"AM":[79,0,"armenia"],"GW":[79,0,"guinea-bissau"],"LR":[77,0,"liberia"],"SS":[72,0,"south-sudan"],"CL":[68,3,"chile"],"RE":[68,0,"reunion"],"AR":[66,4,"argentina"],"UA":[66,0,"ukraine"],"ME":[63,0,"montenegro"],"PL":[58,1,"poland"],"GA":[53,0,"gabon"],"MN":[53,0,"mongolia"],"VE":[52,5,"venezuela"],"PE":[50,0,"peru"],"HU":[49,0,"hungary"],"BW":[39,0,"botswana"],"PS":[37,0,"palestine"],"CF":[36,0,"central-african-republic"],"EC":[36,1,"ecuador"],"LS":[35,0,"lesotho"],"GT":[33,0,"guatemala"],"HT":[33,0,"haiti"],"BO":[31,0,"bolivia"],"LA":[31,2,"laos"],"CZ":[28,0,"czechia"],"JM":[27,0,"jamaica"],"SI":[27,0,"slovenia"],"NA":[25,0,"namibia"],"LT":[24,0,"lithuania"],"LU":[24,0,"luxembourg"],"PA":[24,6,"panama"],"BB":[22,0,"barbados"],"LV":[21,0,"latvia"],"HR":[20,0,"croatia"],"MT":[20,0,"malta"],"PY":[19,0,"paraguay"],"TL":[18,3,"timor-leste"],"CU":[17,0,"cuba"],"BY":[16,0,"belarus"],"SZ":[16,0,"eswatini"],"GQ":[15,0,"equatorial-guinea"],"PG":[15,0,"papua-new-guinea"],"SV":[14,0,"el-salvador"],"MD":[14,0,"moldova"],"PR":[13,0,"puerto-rico"],"CV":[12,0,"cabo-verde"],"DO":[12,0,"dominican-republic"],"SK":[12,0,"slovakia"],"NI":[11,0,"nicaragua"],"GF":[9,0,"french-guiana"],"HN":[9,0,"honduras"],"UY":[9,0,"uruguay"],"CR":[8,0,"costa-rica"],"EE":[7,0,"estonia"],"AW":[6,0,"aruba"],"BS":[6,0,"bahamas"],"BM":[6,0,"bermuda"],"KP":[6,0,"north-korea"],"SC":[6,0,"seychelles"],"VU":[6,0,"vanuatu"],"GD":[5,0,"grenada"],"BZ":[4,0,"belize"],"GU":[4,0,"guam"],"IS":[4,0,"iceland"],"MP":[4,0,"northern-mariana-islands"],"WS":[4,0,"samoa"],"SB":[4,0,"solomon-islands"],"TO":[4,0,"tonga"],"AD":[3,0,"andorra"],"AG":[3,0,"antigua-and-barbuda"],"KY":[3,0,"cayman-islands"],"DM":[3,0,"dominica"],"GP":[3,0,"guadeloupe"],"MQ":[3,0,"martinique"],"KN":[3,0,"saint-kitts-and-nevis"],"ST":[3,0,"sao-tome-and-principe"],"BT":[2,0,"bhutan"],"VG":[2,0,"british-virgin-islands"],"BQ":[2,0,"caribbean-netherlands"],"CW":[2,0,"curacao"],"GI":[2,0,"gibraltar"],"LI":[2,0,"liechtenstein"],"MO":[2,0,"macau"],"FM":[2,0,"micronesia"],"NC":[2,0,"new-caledonia"],"PW":[2,0,"palau"],"LC":[2,0,"saint-lucia"],"VC":[2,0,"saint-vincent-and-the-grenadines"],"AI":[1,0,"anguilla"],"CK":[1,0,"cook-islands"],"GL":[1,0,"greenland"],"IM":[1,0,"isle-of-man"],"MH":[1,0,"marshall-islands"],"NU":[1,0,"niue"],"SH":[1,0,"saint-helena"],"SX":[1,0,"sint-maarten"],"TV":[1,0,"tuvalu"],"VI":[1,0,"u-s-virgin-islands"]},"held":["GL","NU","VG","KY","ST","AG","VU","GP"],"supplement":["CV","FM","MP","SB","VC","SH"],"reports":{"GP":{"name":"Moustaqim","date":"2026-12-26","total":1,"kind":"directory","url":"https://www.moustaqim.com/mosquees/guadeloupe/","scope":["Erişim tarihi · kısmi dizin","Access date · partial directory"]},"CK":{"name":"Cook Islands News","date":"2024","m":1,"total":1,"kind":"mosques","url":"https://www.cookislandsnews.com/internal/national/local/culture/cook-islands-has-its-first-mosque/"},"GU":{"name":"Isla Public","date":"2024-04-15","m":1,"total":1,"kind":"mosques","url":"https://www.islapublic.org/news/2024-04-15/guams-muslim-community-faces-food-challenges-during-a-sacred-month"},"PW":{"name":"AFCLC","date":"2024","m":2,"total":2,"kind":"mosques","url":"https://www.airuniversity.af.edu/Portals/10/AFCLC/04.%20Ready%20Airman/Field%20Guides/INDOPACOM/CG%20Palau%202025r.pdf?timestamp=1741801130076&ver=0JSpWd3Baxy3bvMuxp6cOw%3D%3D#page=49"}}};
const registry30='https://burakkocer.com/veri-setleri/kultur-ve-spor/diyanet-isleri-baskanligi-cami-listesi-2026';
const snapshot137={"Adana":[1519,1269],"Adıyaman":[803,547],"Afyonkarahisar":[1228,1210],"Aksaray":[619,642],"Amasya":[696,580],"Ankara":[3262,3623],"Antalya":[2316,2264],"Ardahan":[284,171],"Artvin":[692,339],"Aydın":[1145,920],"Ağrı":[947,499],"Balıkesir":[1695,1552],"Bartın":[784,522],"Batman":[722,513],"Bayburt":[257,280],"Bilecik":[430,467],"Bingöl":[640,273],"Bitlis":[751,372],"Bolu":[1268,733],"Burdur":[537,511],"Bursa":[1830,2067],"Denizli":[1247,1157],"Diyarbakır":[2059,976],"Düzce":[689,691],"Edirne":[412,433],"Elazığ":[1023,676],"Erzincan":[590,413],"Erzurum":[1637,1089],"Eskişehir":[797,888],"Gaziantep":[1129,1083],"Giresun":[1627,1136],"Gümüşhane":[552,442],"Hakkari":[501,203],"Hatay":[1131,876],"Isparta":[745,646],"Iğdır":[255,178],"Kahramanmaraş":[1394,1039],"Karabük":[951,479],"Karaman":[518,400],"Kars":[520,256],"Kastamonu":[2575,1145],"Kayseri":[1436,1865],"Kilis":[230,155],"Kocaeli":[1256,1320],"Konya":[3283,4477],"Kütahya":[1258,1204],"Kırklareli":[310,364],"Kırıkkale":[383,348],"Kırşehir":[503,401],"Malatya":[1016,720],"Manisa":[1770,1400],"Mardin":[1198,890],"Mersin":[1607,1293],"Muğla":[1093,1081],"Muş":[631,361],"Nevşehir":[506,574],"Niğde":[442,436],"Ordu":[2082,1509],"Osmaniye":[615,532],"Rize":[1099,814],"Sakarya":[1354,1278],"Samsun":[2767,2641],"Siirt":[648,272],"Sinop":[1158,459],"Sivas":[1387,1100],"Tekirdağ":[579,677],"Tokat":[1185,874],"Trabzon":[2080,1754],"Tunceli":[88,132],"Uşak":[584,728],"Van":[1440,1840],"Yalova":[171,253],"Yozgat":[999,981],"Zonguldak":[1534,911],"Çanakkale":[837,701],"Çankırı":[715,616],"Çorum":[1280,901],"İstanbul":[3645,5153],"İzmir":[1943,1905],"Şanlıurfa":[2232,1480],"Şırnak":[590,394]};
const Totals19=(()=>{
 // Keep the dated list, name-based classification and map rows separate.
 const national137=Object.values(snapshot137).reduce(([n,m],[x,y])=>[n+x,m+y],[0,0]);
 function registry137(id='TR'){
  const a=id==='TR'?counts19.countries[0][1]:counts19.provinces.find(([k])=>k===id)?.[1];
  if(!a)return null;
  const [n,rawMap]=id==='TR'?national137:snapshot137[id];
  const primary={kind:'list137',by:T('Diyanet listesi','Diyanet list'),date:info.registry,m:n,total:n,r:null,url:registry30,
   scope:['Dökümdeki tüm kayıtlar. Adında mescit geçenler de bulunur.','All listed entries, including some named prayer rooms.']};
  const inventory={kind:'inventory',date:info.date,by:'Qible',url:registry30,m:a.m,r:a.r,total:a.m+a.r,
   scope:['Ad ve işletme bilgilerine göre sınıflandırma. Ek kayıtlar dahil.','Classified by name and venue, including supplemental records.']};
  return {mall:0,...a,...primary,rawMap,refs:[primary,inventory],secondary:{r:inventory},atlas:true}
 }
 const extra47={...coverage44.more,...directory47.more};
 function index47(id){
  const data=directory47.records[id];
  if(!data)return null;
  const [total,rooms,slug]=data,held=directory47.held.includes(id);
  return {kind:'directory',by:'Masjid4All',date:directory47.date,total,held,url:'https://masjid4all.com/mosque/'+slug+'/',
   scope:held?['Ad veya tekrar şüphesiyle kıyas dışında','Name or duplicate pending review']:rooms?['Ada göre mescit alt kümesi · '+fmt(rooms),'Name-based prayer room subset · '+fmt(rooms)]:['Tür ayrımı doğrulanmadı','Type split unverified']}
 }
 const fmt=n=>n==null?'—':n.toLocaleString(english?'en-US':'tr-TR');
 const country=code=>code==='JG'?T('Manş Adaları','Channel Islands'):(english?en5:tr5).of(code);
 const aliases43=id=>({US:'abd usa amerika',GB:'ingiltere uk',AE:'bae uae',TR:'turkey',SA:'suudi arabistan'})[id]||'';
 const info=counts19.info;
 const source=id=>pop43.urls[id]||pop43.urls.WB;
 function located45(id){
  if(typeof Coverage45==='undefined')return null;
  if(id==='TR')return counts19.countries[0][1].mapped;
  return ((Coverage45.previous[id]||0)+(Coverage45.counts[id]||0)+(typeof Directory133==='undefined'?0:Directory133.count(id)))||null
 }
 function sources44(id){
  const info44=sources46[id]||coverage44.records[id],osm=pop43.osm[id],dir=coverage44.directory[id];
  const options=[];
  const report=directory47.reports[id];
  if(report)options.push({...report,by:report.name});
  if(directory47.supplement.includes(id))options.push(index47(id));
  if(id==='TR'){
   options.push(...registry137().refs)
  }
  if(info44){
   if(info44.links)options.push({kind:'local',total:info44.links.length,by:T('Yerel kayıt','Local record'),links:info44.links,url:info44.links[0][1],date:''});
   else options.push({...info44,by:info44.name})
  }
  // Select exactly one catalogue. The larger index is a discovery count,
  // never merged with the other index or promoted to a census.
  const catalogues=[];
  if(osm)catalogues.push({kind:'osm',m:osm[0],r:osm[1]??null,total:osm[0]+osm[1],by:'OSM',url:pop43.urls.OSM,date:pop43.osmDate});
  if(dir)catalogues.push({kind:'directory',total:dir[0],by:'Masajed',url:dir[1],date:coverage44.asOf});
  const refs=options.concat(catalogues.sort((a,b)=>b.total-a.total));
  if(!directory47.supplement.includes(id)&&index47(id))refs.push(index47(id));
  return refs
 }
 function common47(){
  return atlas44().map(o=>{
   const entry=index47(o.id),n=entry&&!entry.held?entry.total:null;
   return {...o,kind:n?'directory':'missing',local:false,estimate:false,by:entry?.by||'',date:entry?.date||'',
    total:n,m:null,r:null,secondary:{},scope:entry?.scope,url:entry?.url||'',refs:entry?[entry]:[]}
  })
 }
 function atlas44(category='both'){
  return [...Object.keys(pop43.pops),...Object.keys(extra47)].map(id=>{
   const refs=sources44(id),other=extra47[id],key=category==='both'?'total':category;
   const a=refs.find(row=>!row.held&&row[key]!=null)||refs.find(row=>!row.held)||{kind:'missing',by:'',url:'',date:''};
   // Separate partial category counts from the chosen total and its denominator.
   const alternate=field=>a[field]==null&&refs.find(row=>!row.held&&row[field]!=null);
   const secondary={m:alternate('m'),r:alternate('r')};
   return {id,name:country(id),date:a.date,pop:other?.[0]??pop43.pops[id],popUrl:other?.[1]??source(id),
    m:a.m??null,r:a.r??null,total:a.total??null,kind:a.kind,world:true,atlas:true,by:a.by,url:a.url,refs,secondary,scope:a.scope,
    mapped:null,mall:null,local:a.kind==='local',estimate:a.kind==='estimate'}
  })
 }
 const description=o=>({
  list137:T('Cami listesi','Mosque list'),wd:T('Kısmi dizin','Partial index'),points:T('Konum adayı','Map candidates'),inventory:T('Envanter','Inventory'),osm:T('Harita · kısmi','Partial map'),directory:T('Dizin · kısmi','Partial index'),
  register:T('Cami ve mescit','Mosques & rooms'),registryTotal:T('Dizin toplamı','Registry total'),
  mosques:T('Yalnız cami','Mosques only'),estimate:T('Cami tahmini','Mosque estimate'),
  local:T('Yerel kayıt · toplam bilinmiyor','Local record · total unknown'),missing:T('Sayım bekleniyor','No count'),
  missingRooms:T('Mescit verisi eksik','No room count'),report:T('Tarihli rapor','Dated report')
 })[o.kind];
 function details44(o){
  const item=a=>a.links?a.links.map(([name,url])=>link(url,esc(name)+' ↗')).join('<br>'):
   link(a.url,esc(a.by)+' ↗')+' · '+a.date+'<br>'+description(a)+' · '+fmt(a.total??a.m)+(a.scope?'<br>'+esc(T(...a.scope)):'')+(a.mUrl?'<br>'+link(a.mUrl,T('Cami listesi','Mosque list')+' ↗'):'');
  return o.refs.length?'<details class="refs44"><summary>'+T('Kaynaklar','Sources')+' · '+o.refs.length+'</summary>'+o.refs.map(a=>'<div>'+item(a)+'</div>').join('')+'</details>':''
 }
 const entries=(mode,k)=>{
  if(mode==='wd')return atlas44().map(o=>{
   const bands=typeof WD49!=='undefined'?WD49[o.id]:null,total=bands?bands.reduce((n,v)=>n+v,0):null;
   const scope=['Wikidata konumları · kapsam kısmi, aktiflik teyit bekliyor','Wikidata locations · partial, activity unverified'];
   const entry={total,scope,kind:bands?'wd':'missing',date:'2026-12-26',by:'Wikidata',url:'https://www.wikidata.org/wiki/Q32815'};
   return {...o,...entry,bands,m:null,r:null,mapped:null,secondary:{},local:false,estimate:false,refs:bands?[entry]:[]}
  });
  if(mode==='points')return atlas44().map(o=>{
   const total=located45(o.id),tr=o.id==='TR',supplement=typeof Directory133!=='undefined'&&Directory133.count(o.id);
   const scope=supplement?['OSM ve ek dizin kayıtları, resmî toplam değildir','OSM and directory entries, unofficial count']:tr?['Ham konum: '+fmt(national137[1])+' · Gruplama sonrası: '+fmt(total),'Raw points: '+fmt(national137[1])+' · After grouping: '+fmt(total)]:['OSM nesneleri, aynı mekan tekrarlanabilir','OSM objects, possible repeated sites'];
   const item={total,scope,kind:total==null?'missing':'points',date:supplement?'2026-12-30':tr?info.osm:Coverage45.date,by:supplement?'Qible · OSM + '+supplement:tr?'Qible':'Qible · OSM',url:supplement?'https://qible.app/atlas/credits133.html':tr?registry30:'https://qlever.dev/osm-planet'};
   return {...o,...item,m:null,r:null,mapped:total,secondary:{},local:false,estimate:false,refs:total==null?[]:[item]}
  });
  if(mode==='common')return common47();
  if(mode==='atlas')return atlas44(k);
  if(mode==='countries')return atlas44(k);
  if(mode==='global')return Object.entries(pop43.pops).map(([id,pop])=>{
   const [m=null,r=null]=pop43.osm[id]||[];
   return {id,name:country(id),date:pop43.osmDate,pop,popUrl:source(id),m,r,mall:null,mapped:null,world:true,url:pop43.urls.OSM}
  });
  if(mode==='provinces')return counts19.provinces.map(([id])=>{
   const o=registry137(id);
   return {...o,...(k==='r'||k==='mall'?o.refs[1]:{}),id,name:id,pop:pop43.provinces[id],popUrl:pop43.urls.TR}
  });
  return []
 };
 const metric=(o,k)=>k==='both'?o.atlas?o.total:o.m==null?null:o.m+o.r:o[k];
 function value(o,k,unit){
  if(unit==='pop')return o.pop;
  const n=metric(o,k);
  if(o.local&&unit!=='count')return null;
  if(unit==='rate')return n==null||!o.pop?null:n*1e5/o.pop;
  if(unit==='per')return !n||!o.pop?null:o.pop/n;
  return n
 }
 const pretty=(n,unit)=>n==null?'—':unit==='rate'?n>0&&n<.01?'<'+fmt(.01):n.toLocaleString(english?'en-US':'tr-TR',{minimumFractionDigits:2,maximumFractionDigits:2}):fmt(Math.round(n));
 const diff=()=>counts19.provinces.reduce((sum,[,a])=>sum+a.m+a.r,0)-metric(counts19.countries[0][1],'both');
 function initial(name){
  const c=Object.hasOwn(pop43.pops,name)||Object.hasOwn(extra47,name),p=counts19.provinces.some(x=>x[0]===name);
  const local=name==='TR';
  return {mode:c?'atlas':'provinces',atlas:[c?name:'TR',name==='MY'?'TR':'MY'],k:'both',unit:'count',provinces:[p?name:'İstanbul',name==='Ankara'?'İstanbul':'Ankara'],countries:[local?name:'TR',name==='MY'?'TR':'MY'],global:[c?name:'TR',name==='MY'?'TR':'MY']}
 }
 function draw(v){
  const s=v.totalsState??=initial(),regions=s.mode==='provinces',wd=s.mode==='wd',points=s.mode==='points',common=s.mode==='common'||points||wd,atlas=s.mode==='atlas'||common,world=atlas||s.mode==='global',list=entries(s.mode,s.k),pair=s[s.mode],k=s.k,unit=s.unit||'count';
  const selected=pair.map(id=>list.find(o=>o.id===id));
  const nums=selected.map(o=>value(o,k,unit)),max=Math.max(0,...nums)||1;
  const names=wd?{both:T('Wikidata konumları','Wikidata locations')}:points?{both:T('Konum adayları','Map candidates')}:common?{both:T('Dizin kayıtları','Directory records')}:{both:atlas?T('Kayıtlar','Records'):T('Toplam','Total'),m:T('Cami','Mosques'),r:T('Mescit','Prayer rooms'),...world?{}:{mall:T('AVM','Malls'),mapped:T('Harita','Map')}};
  const units={count:T('Sayı','Count'),rate:T('100 bin kişide','Per 100k'),per:T('Kayıt başına kişi','People per record'),pop:T('Nüfus','Population')};
  const btn=(act,title,pressed)=>`<button data-a="counts19:${act}" aria-pressed="${pressed}">${title}</button>`;
  const tr=counts19.countries[0][1],trBase=registry137(),trTotal=unit==='pop'?pop43.pops.TR:value({...trBase,...(k==='r'||k==='mall'?trBase.refs[1]:{}),pop:pop43.pops.TR},k,unit);
  const alpha=(a,b)=>a.name.localeCompare(b.name,english?'en':'tr');
  const sorted=list.slice().sort(alpha);
  const label=wd||points?names.both:atlas&&k==='both'?T('Kayıt','Records'):k==='mapped'?T('Gruplu konum','Grouped points'):k==='mall'?T('AVM mescidi','Mall prayer sites'):k==='both'?T('Liste kayıtları','List entries'):names[k];
  const density=T('100 bin kişide','Per 100k'),per=T('Kişi / kayıt','People / site');
  const caption=unit==='count'?label:unit==='pop'?units.pop+' · 2025':unit==='per'?per:density+' · '+label.toLocaleLowerCase(english?'en':'tr');
  const render=(o,i)=>{
   const detail46=field=>{
    const extra=o.secondary?.[field];
    return extra?line(names[field]+' · '+extra.by+' '+T('(kısmi)','(partial)'),extra[field]):line(names[field],o[field])
   };
   const opts=sorted.map(a=>`<option value="${esc(a.id)}" ${a.id===o.id?'selected':''}>${esc(a.name)}</option>`).join('');
   const subtitle=regions&&o.kind==='list137'?esc(o.by)+' · '+o.date:atlas?(o.by&&!o.local?esc(o.by)+' · '+o.date.slice(0,4)+'<br>':'')+description(o):world?o.m==null?T('Sadece nüfus','Population only'):T('OSM · Kısmi','OSM · Partial'):o.linked!=null?T('Qible envanteri','Qible inventory'):T('Kısmi kapsam','Partial coverage');
   const line=(a,n,u)=>`<div class="detail19"><span>${a}</span><b>${pretty(n,u)}</b></div>`;
   return `<section class="countPane19"><div class="pick19"><span aria-hidden="true">${esc(o.name)}</span><select data-idx="${i}" aria-label="${T('Konum','Location')} ${i+1}">${opts}</select>${ic('down',17)}</div>
    <small>${subtitle}</small><div class="data44">
    <div class="number19 ${pretty(nums[i],unit).length>7?'wide43':''}">${o.local&&unit==='count'&&nums[i]!=null?'≥ ':o.estimate&&unit!=='pop'&&nums[i]!=null?'≈ ':''}${pretty(nums[i],unit)}</div><div class="unit19">${caption}</div>
    ${mixed||anyMissing?'':`<div class="track19"><i style="width:${100*(nums[i]??0)/max}%"></i></div>`}
    ${o.local?line(T('Yerel kayıt','Local records'),o.total):unit==='count'?'':line(label,metric(o,k))}
    ${unit==='pop'?'':line(T('Nüfus','Population')+' · 2025',o.pop)}
    ${unit==='rate'?'':line(density,value(o,k,'rate'),'rate')}
    ${unit==='per'?'':line(per,value(o,k,'per'))}
    ${common?'':`<div class="source19">${o.kind==='list137'?(regions?'<small>'+esc(T(...o.scope))+'</small>':''):detail46('m')+detail46('r')+(world?'':line(T('AVM içinde','In malls'),o.mall))}</div>`}
    ${o.linked==null?'':`<div class="source19">${line(T('Eşleşme önerisi','Proposed links'),o.linked)}${line(T('İncelenecek çift','Pairs to review'),o.review)}</div>`}
    ${wd&&o.bands?`<div class="source19">${line(T('0–35 m','0–35 m'),o.bands[0])}${line(T('35–150 m','35–150 m'),o.bands[1])}${line(T('150 m üzeri','Over 150 m'),o.bands[2])}</div>`:''}
    ${atlas&&!wd&&!points&&located45(o.id)?`<div class="source19">${line(o.id==='TR'?T('Gruplu konum','Grouped points'):T('Harita adayı','Map candidates'),located45(o.id))}<small>${T('Sayılara eklenmez','Not added to totals')}</small></div>`:''}
    ${atlas&&o.scope?'<small class="scope46">'+esc(T(...o.scope))+'</small>':''}
    ${atlas&&metric(o,k)==null?'<small class="scope46">'+T('Bu başlıkta sayı bulunamadı.','No count for this category.')+'</small>':''}
    ${atlas&&!common&&index47(o.id)&&o.by!=='Masjid4All'?`<div class="source19">${line(T('Ayrı dizin · Masjid4All','Separate index · Masjid4All'),index47(o.id).total)}<small>${index47(o.id).held?T('Kontrol bekliyor','Pending review'):T('Toplama eklenmez','Excluded from total')}</small></div>`:''}
    ${atlas?details44(o):''}</div>
    </section>`
  };
  const mixed=unit!=='pop'&&(s.mode==='countries'&&pair.includes('TR')||atlas&&(selected[0].by!==selected[1].by||selected[0].date!==selected[1].date||selected.some(o=>o.local||o.estimate)||selected[0].kind!==selected[1].kind));
  const anyMissing=nums.includes(null);
  const byValue=(a,b)=>Number(a.local&&unit!=='pop'||!a.pop)-Number(b.local&&unit!=='pop'||!b.pop)||(value(b,k,unit)??-1)-(value(a,k,unit)??-1)||alpha(a,b);
  const row=o=>`<button data-a="counts19:item:${esc(o.id)}"><span>${esc(o.name)}${atlas?'<small class="scope44">'+(o.local||!o.by?description(o):esc(o.by)+' · '+o.date.slice(0,4)+' · '+description(o))+'</small>':''}</span><span>${fmt(o.pop)}</span><span>${metric(o,k)==null?'':o.local?'≥ ':o.estimate?'≈ ':''}${fmt(metric(o,k))}</span><span>${pretty(value(o,k,'rate'),'rate')}</span><span>${pretty(value(o,k,'per'))}</span></button>`;
  const listing=items=>items.sort(byValue).map(row).join('')||`<p>${T('Sonuç bulunamadı','No matches')}</p>`;
  const title=unit==='pop'&&!regions?list.length+T(' ülke ve bölge',' countries & regions'):regions?'Türkiye · '+pretty(trTotal,unit):world?list.filter(o=>metric(o,k)!=null&&!o.local).length+' / '+list.length+T(' ülke ve bölge',' countries & regions'):list.length+T(' ülke ve bölge',' countries & regions');
  const body=`<div class="totals19"><div class="summary19"><div><small>${atlas?T('Ülke karşılaştırması','Country comparison'):world?'OpenStreetMap · '+pop43.osmDate:regions&&(k==='both'||k==='m')?esc(registry137().by)+' · '+info.registry:'Qible · '+info.date} · ${unit==='count'?label:caption}</small>
    <h3>${title}</h3></div>
    <div class="switch6">${btn('provinces',T('İller','Provinces'),regions)}${btn('atlas',T('Ülkeler','Countries'),!regions)}</div></div>
    ${regions?'':`<div class="metric19 sources43">${btn('atlas',T('Genel','Overview'),atlas&&!common)}${btn('common',T('Ortak dizin','Same index'),common&&!points&&!wd)}${btn('points',T('Harita kapsamı','Map coverage'),points)}${btn('wd','Wikidata',wd)}${btn('global',T('OSM haritası','OSM map'),s.mode==='global')}${btn('countries',T('Qible','Qible'),!world)}</div>`}
    <div class="metric19">${Object.keys(names).map(a=>btn(a,names[a],a===k)).join('')}</div>
    <div class="metric19 units43">${Object.keys(units).map(a=>btn(a,units[a],a===unit)).join('')}</div>
     ${wd?`<p class="note43">${T('Mesafeler en yakın OSM ibadet kaydına göredir. 150 metreyi aşan konumlar inceleme adayıdır. Sayılar kısmi olup ülke toplamına eklenmez.','Distances to the nearest Muslim worship record in the OSM extract. Locations over 150 m away need review. This partial index is excluded from national totals.')}</p>`:points?`<p class="note43">${T('Koordinatlı kayıtlar 2025 nüfusuna oranlanır. Türkiye envanteri ile diğer ülkelerdeki OSM nesnelerinin kapsamı farklıdır. Eksikler ve tekrarlar olabilir.','Located records relative to the 2025 population. The Turkish inventory and OSM objects elsewhere differ in coverage. Gaps and duplicates are possible.')}</p>`:common?`<p class="note43">${T('İki taraf da Masjid4All dizininden. Sayılar kayıt kapsamını gösterir. Şüpheli kayıtlar ve doğrulanmamış tür ayrımları oranlara girmez.','Both sides use the Masjid4All directory. Values reflect index coverage. Suspect records and unverified type splits are excluded from rates.')}</p>`:atlas?`<p class="note43">${T('Her toplam tek kaynağa dayanır. Kısmi satırlar ayrıca gösterilir, toplama eklenmez.','Each total uses one source. Partial rows are shown separately and never added.')}</p>`:world&&pair.includes('TR')?`<p class="note43">${T('Türkiye · OSM kesiti','Türkiye · OSM snapshot')} ${fmt(pop43.osm.TR[0]+pop43.osm.TR[1])} · ${T('Qible toplamı','Qible total')} ${fmt(tr.m+tr.r)}</p>`:''}
    <div class="pair19">${selected.map(render).join('')}</div>
    <div class="result19" role="status">${selected.some(o=>o.local)&&unit!=='pop'?T('Yerel kayıtlardan nüfus oranı çıkarılmaz.','Local leads are excluded from rates.'):anyMissing?T('Bu ölçü için iki değer de gerekli.','Both values are required.'):mixed?T('Kapsam veya tarih farklı. Aynı kaynakla kıyaslamak için Ortak dizin’i seçin.','Different coverage or years. Select Same index for a common source.'):T('Fark','Difference')+' · '+caption+'<b>'+pretty(Math.abs(nums[0]-nums[1]),unit)+'</b>'}</div>
    <div class="bar19"><button data-a="counts19:all" aria-expanded="${!!s.open}">${ic('compare',16)}${T('Tümünü gör','All records')} · ${list.length}</button><button data-a="counts19:csv">${ic('save8',16)} CSV</button></div>
    <div class="all19" ${s.open?'':'hidden'}>
    ${s.open?`<input type="search" aria-label="${T('Listede ara','Search list')}" placeholder="${T('Listede ara','Search list')}">
    <div class="head43">${[regions?T('İl','Province'):T('Ülke','Country'),units.pop,names[k],T('100 binde','Per 100k'),per].map(t=>'<span>'+t+'</span>').join('')}</div>
    <div class="rows43">${listing(list)}</div>`:''}</div>
    <div class="caveat19">
    ${atlas?`<p>${T('Önce Türkiye cami listesi ve ülke kaynakları, ardından seçilen türde daha çok kayıt içeren dizin kullanılır. Her kaynak kendi yılını ve kapsamını taşır. Dizinlerde eksik veya mükerrer kayıtlar olabilir. ≥ yerel iz, ≈ tahmin. Boş alan eksik veridir.','Türkiye inventory and country reports take priority, followed by the larger available index for this category. Dates and coverage vary. Indexes may omit or duplicate sites. ≥ local lead, ≈ estimate. Blanks mean missing data.')}</p>
    <p>${T('Harita adayları açık harita ve ek dizinlerden gelir. Türkiye’de gruplama sonrası kayıtlar sayılır. Bir mekan birden fazla nesneyle temsil edilebilir.','Map candidates include map and directory records. Counts for Türkiye are grouped. Multiple objects can represent a single site.')} · ${link('https://qlever.dev/osm-planet','QLever ↗')} · ${link('https://www.naturalearthdata.com/','Natural Earth ↗')} · ${link('https://www.geonames.org/','GeoNames CC BY 4.0 ↗')}</p>
    <p>${link('https://masjid4all.com/statistics/','Masjid4All ↗')} · ${link('https://masajed.org/explore','Masajed ↗')} · ${link('https://masajed.org/about','Overture · GeoNames · Wikidata ↗')} · ${link(pop43.urls.OSM,'deen2u ↗')} · ${link('https://www.openstreetmap.org/copyright','© OpenStreetMap · ODbL 1.0 ↗')}</p>`:world?`<p>${T('OSM kayıtları kısmi. Boş alanlar eksik veriyi gösterir.','OSM coverage is partial. Blanks indicate missing data.')} ${T('Kaynaklar ayrı tutulur.','Sources are kept separate.')}</p>
    <p>${link(pop43.urls.OSM,'deen2u ↗')} · ${link('https://www.openstreetmap.org/copyright','© OpenStreetMap · ODbL 1.0 ↗')} · ${T('Çok dinli odalar ve ülkesiz kayıtlar hariç.','Excludes multi-faith and unassigned sites.')}</p>`:''}
    <p>${T('Oran, seçilen kayıt sayısının 2025 toplam nüfusuna göre hesaplanmasıyla bulunur.','Rates use the selected category and total population in 2025.')} ${[...new Set(selected.map(o=>o.popUrl))].map(url=>link(url,(url===pop43.urls.TR?'TÜİK':url===pop43.urls.TW?'Taiwan MOI':url.startsWith('https://data.un.org/')?'UN · ≈':T('Dünya Bankası','World Bank'))+' ↗')).join(' · ')}</p>
    ${world?'':`<p>${T('Diyanet listesi mescit adlarını da içerir. Qible’ın ek mescitleri bu listeye eklenmez. Harita sayıları gruplama sonrasıdır.','The Diyanet list includes some prayer rooms. Additional Qible entries are kept separate. Map counts are grouped.')}</p>
    ${regions?'':'<p>'+T('Türkiye dışındaki sayılar taranan alanlara aittir. Sıfır, kayıt bulunmadığını gösterir.','Only surveyed areas outside Türkiye. Zero means no record found.')+'</p>'}
    <details><summary>${T('Nasıl saydık?','How we counted')}</summary>
    <p>${T('Türkiye · 16 Kasım 2026 Diyanet dökümündeki','Türkiye · 16 Nov 2026 Diyanet register,')} ${fmt(info.raw)} ${T('satırda il, ilçe, ad ve adres tekrarı','rows. Rows repeating province, district, name and address')} ${fmt(info.duplicates)}. ${fmt(info.added)} ${T('terminal ve','airport and')} ${fmt(info.scan.added)} ${T('ek AVM noktası yalnızca Qible envanterine dahildir. Mescit ayrımı ad ve işletme bilgilerine dayanır. Aynı yerdeki kadın ve erkek bölümleri birlikte sayılır.','additional mall sites in the Qible inventory only. Type inferred from names and venue directories. Paired rooms count once.')}</p>
    <p>${T('24 Aralık kesitiyle','As of 24 Dec,')} ${fmt(info.geoRaw)} ${T('konum satırı','map rows')} · ${fmt(info.excluded)} ${T('ayrıldı','excluded')} · ${fmt(info.merged)} ${T('birleştirildi','merged')} · ${fmt(tr.mapped)} ${T('aday','candidates')}. ${fmt(tr.linked)} ${T('bire bir eşleşme önerisi. Eşleşmeyen konumlar ayrıca incelenir. Faal durum sahada doğrulanmadı.','one-to-one proposals. Unlinked records stay separate. Activity unverified.')}</p>
    <p>${fmt(Object.values(info.audit34.added).reduce((a,b)=>a+b,0))} ${T('yeni önerinin','new proposals include')} ${fmt(info.audit34.added.village34)} ${T('tanesi köy adı, adres ve çevrede tek bina adayı ölçütlerine dayanıyor. Tüm öneriler inceleme bekliyor. Çelişkili kayıtlar','isolated building candidates matched by village name and address. All proposals need review. Conflicting rows')} · ${fmt(info.audit34.remaining.conflict)}</p>
    <p>${fmt(tr.mapped-tr.linked)} ${T('konum henüz listeyle eşleşmedi. Bunlardan','map candidates unmatched, including')} ${fmt(tr.extra)} ${T('kayıt öncelikli incelemede.','priority records.')}</p>
    <p>${link(registry30,'Burak Koçer · CSV ↗')} · ${link('https://www.openstreetmap.org/copyright','© OpenStreetMap ↗')} · GeoNames · Konya BŞB · erenfazlioglu · ${info.facilities.map(([,code,,,url])=>link(url,code+' ↗')).join(' · ')}</p></details>
    <button class="badge20" data-a="malls30">${ic('building',16)}${T('AVM mescitleri','Mall prayer rooms')} ↗</button>

    <button class="badge20" data-a="tr20:open">${ic("map",16)}${T("Türkiye envanteri","Türkiye inventory")} ↗</button>`}</div></div>`;
  dlg.innerHTML=`<div class="shell6">${heading19(v)}${body}</div>`;
  if(s.open){
   const input=dlg.querySelector('.all19 input');
   input.oninput=()=>{
    const q=Places18.fold(input.value);
    dlg.querySelector('.rows43').innerHTML=listing(list.filter(o=>Places18.fold(o.name+' '+o.id+' '+aliases43(o.id)+(regions?'':' '+tr5.of(o.id)+' '+en5.of(o.id))).includes(q)))
   }
  }
  dlg.querySelectorAll('.pick19 select').forEach(x=>x.onchange=()=>{
   const j=Number(x.dataset.idx);
   if(pair[1-j]===x.value)pair.reverse();else pair[j]=x.value;
   draw(v);dlg.querySelectorAll('.pick19 select')[j].focus({preventScroll:true})
  })
 }
 function action(k,id){
  const v=view6;if(!v?.totals)return;
  const s=v.totalsState;
  if(k==='csv'){
   const rows=entries(s.mode,s.k);
   return csv8('qible-'+s.mode+'-'+s.k,[['location','date','mosque_category','room_category','combined','mall_subset','map_candidates','linked','review_pairs','scope','source','population_2025','population_source','category','selected_count','per_100k','people_per_record','attribution','code','source_links','local_leads','accessed','osm_listings','masajed_listings','atlas_map_candidates','atlas_new_points','scope_note','partial_mosques','partial_rooms','partial_source','masjid4all_listings','masjid4all_status','masjid4all_url',...(s.mode==='wd'?['osm_within_35m','osm_over35_through150m','osm_over150m']:[])],...rows.map(o=>[o.name,o.date,o.m,o.r,o.atlas&&['list137','local','mosques','estimate','missingRooms','directory','points','wd'].includes(o.kind)?null:metric(o,'both'),o.mall,o.mapped,o.linked??'',o.review??'',o.atlas?o.kind:o.m==null?'population-only':o.linked==null?'partial':'inventory',o.url,o.pop,o.popUrl,s.k,o.local?null:metric(o,s.k),value(o,s.k,'rate'),value(o,s.k,'per'),s.mode==='wd'?'Wikidata (CC0) / Natural Earth / © OpenStreetMap contributors (ODbL 1.0)':o.kind==='points'?'Qible / © OpenStreetMap contributors (ODbL 1.0)':o.kind==='list137'?o.by:o.atlas?o.by+' | Masajed (Overture, GeoNames, Wikidata) | deen2u / © OpenStreetMap contributors (ODbL 1.0)':o.world?'deen2u / © OpenStreetMap contributors (ODbL 1.0)':'Qible',o.id,o.refs?.map(a=>a.links?a.links.map(r=>r[1]).join(' '):[a.url,a.mUrl].filter(Boolean).join(' ')).join(' | ')||'',o.local?o.total:null,coverage44.asOf,o.atlas&&pop43.osm[o.id]?pop43.osm[o.id][0]+pop43.osm[o.id][1]:null,o.atlas?coverage44.directory[o.id]?.[0]??null:null,o.world&&o.atlas?located45(o.id):null,o.world&&o.atlas&&typeof Coverage45!=='undefined'?Coverage45.counts[o.id]??null:null,o.scope?T(...o.scope):'',o.secondary?.m?.m??null,o.secondary?.r?.r??null,(o.secondary?.m||o.secondary?.r)?.url||'',o.atlas?index47(o.id)?.total??null:null,o.atlas&&index47(o.id)?index47(o.id).held?'held':'partial':'',o.atlas?index47(o.id)?.url||'':'',...(s.mode==='wd'?o.bands||[null,null,null]:[])])])
  }
  if(k==='all'){
   s.open=!s.open;draw(v);
   if(s.open)dlg.querySelector('.bar19').scrollIntoView({block:'start'});return
  }
  if(k==='item'){
   const pair=s[s.mode];if(id===pair[0])pair.reverse();else pair[1]=id;s.open=false;dlg.scrollTop=0
  }
  if(['provinces','countries','global','atlas','common','points','wd'].includes(k)){
   if(k!=='provinces'&&s.mode!=='provinces'){
    const valid=new Set(entries(k).map(o=>o.id)),[a,b]=s[s.mode];
    const first=valid.has(a)?a:'TR';s[k]=[first,valid.has(b)&&first!==b?b:first==='TR'?'MY':'TR']
   }
   s.mode=k;if(k==='common'||k==='points'||k==='wd')s.k='both';if(['global','atlas'].includes(k)&&['mapped','mall'].includes(s.k))s.k='both';s.open=false
  }
  if(s.mode!=='common'&&s.mode!=='points'&&s.mode!=='wd'&&['m','r','both','mapped','mall'].includes(k))s.k=k;
  if(['count','rate','per','pop'].includes(k))s.unit=k;
  draw(v)
 }
 let cached43;
 function match(q){
  const term=Places18.fold(q).replace(/ (?:cami ve mescit|cami|mescit|mosque)(?: sayisi| count| sayilari)$/,'');
  if(term.length<2)return;
  if(!cached43||cached43.english!==english){
   const names=new Map();
   for(const mode of ['global','atlas','provinces'])for(const o of entries(mode)){
    for(const n of mode==='provinces'?[o.name]:[o.name,tr5.of(o.id),en5.of(o.id),o.id==='TR'?'turkey':o.id])names.set(Places18.fold(n),o)
   }
   for(const [key,id] of Object.entries({abd:'us',usa:'us',uk:'gb',bae:'ae',uae:'ae'}))names.set(key,names.get(id));
   cached43={english,names}
  }
  return cached43.names.get(term)
 }
 function suggestion(q){
  let o=match(q);if(!o)return '';
  if(Object.hasOwn(pop43.pops,o.id)||Object.hasOwn(extra47,o.id)){
   const a=entries('atlas').find(r=>r.id===o.id);
   const msg=a.local?T('Yerel kayıt','Local lead'):a.total==null?T('Sadece nüfus','Population only'):fmt(a.total)+T(' kayıt',' records');
   return el('total19:'+a.id,ic('compare',19)+'<span>'+esc(a.name)+' · '+msg+'<small>'+esc(a.by)+' · '+description(a)+'</small></span>'+ic('next',15),'searchrow countLink19')
  }
  if(o.world&&o.m==null)return '';
  if(o.kind==='list137')return el('total19:'+o.id,ic('compare',19)+'<span>'+esc(o.name)+' · '+fmt(o.total)+T(' kayıt',' records')+'<small>'+esc(o.by)+' · '+o.date+'</small></span>'+ic('next',15),'searchrow countLink19');
  const kind=o.world?'OSM · ':o.id==='TR'?'Qible · ':'';
  return el('total19:'+o.id,ic('compare',19)+'<span>'+esc(o.name)+' · '+kind+fmt(o.m+o.r)+T(' kayıt',' records')+'<small>'+fmt(o.m)+T(' cami · ',' mosques · ')+fmt(o.r)+T(' mescit',' prayer rooms')+(o.linked==null?T(' · Kısmi',' · Partial'):T(' · Ön veri',' · Provisional'))+'</small></span>'+ic('next',15),'searchrow countLink19')
 }
 return {initial,draw,action,match,suggestion,entries,metric,diff,value,description,registry137}
})();
function heading19(v){
 return `<div class="heading6"><h2>${T('Karşılaştır','Compare')}</h2><div class="switch6">${control6('mode:2',T('Sayılar','Counts'),!!v.totals)}${control6('mode:0',T('Çevre','Area'),!v.totals&&v.city)}${control6('mode:1',T('Cami','Mosque'),!v.totals&&!v.city)}</div>${ib('close','x',T('Kapat','Close'))}</div>`
}
document.addEventListener('click',e=>{
 const [a,k,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='counts19')Totals19.action(k,id);
 if(a==='total19'&&typeof Tools87!=='undefined')return Tools87.open(counts19.provinces.some(([name])=>name===k)?'provinces':'countries',k);
 if(a==='total19'){hideMenus();modal='compare';dlg.classList.remove('review');compare6(true,true,k)}
});
if(typeof window!=='undefined'&&typeof location!=='undefined'&&location.search?.includes('kiyas=')){
 window.addEventListener('load',()=>{
  const page=new URLSearchParams(location.search).get('kiyas');
  if(!['iller','ulkeler'].includes(page)||dlg.open)return;
  hideMenus();modal='compare';dlg.classList.remove('review');compare6(true,true);
  if(page==='ulkeler'){
   Totals19.action('atlas');
   const ids=new URLSearchParams(location.search).get('pair')?.toUpperCase().split(',');
   if(ids?.length===2&&ids[0]!==ids[1]&&ids.every(id=>Totals19.entries('atlas').some(o=>o.id===id)))view6.totalsState.atlas=ids
  }
  if(page==='ulkeler'&&new URLSearchParams(location.search).get('kaynak')==='ortak')Totals19.action('common');
  if(page==='ulkeler'&&new URLSearchParams(location.search).get('kaynak')==='harita')Totals19.action('points');
  if(page==='ulkeler'&&new URLSearchParams(location.search).get('kaynak')==='wikidata')Totals19.action('wd');
  Totals19.action('rate')
 },{once:true})
}
const Malls30=(()=>{
 const data=counts19.malls,region=cc=>(english?en5:tr5).of(cc);
 const fold=s=>Places18.fold(s).replace(/\s+/g,'');
 const levelsOf=o=>o.levels?.length?o.levels:[...new Set((o.points||[]).map(p=>p[3]).filter(Boolean))];
 const anchor=o=>o.points?.[0]||o.building;
 function buildingPoint(o){
  if(!o.building||o.points)return;
  const [key,lng,lat]=o.building;
  return {type:'point',id:6500000000000000+Number(key.slice(1))*4+'nwr'.indexOf(key[0]),lat,lng,d:o.city,cc:o.cc,n:o.name+T(' · AVM binası',' · Mall building')}
 }
 function context(p){
  if(p.type!=='node'&&p.type!=='point')return '';
  const building=p.type==='point';
  const o=data.find(x=>building?buildingPoint(x)?.id===p.id:x.points?.some(([id])=>id==='n'+p.id));
  if(!o)return '';
  const level=building?'':o.points.find(([id])=>id==='n'+p.id)?.[3];
  const levels=level?[level]:levelsOf(o);
  const label=building?T('Yaklaşık AVM konumu','Approximate mall location'):T('Mescit konumu','Room pin');
  const floor=levels.length?T('Kat ','Level ')+levels.map(esc).join(' / '):T('Kat bilgisi bekleniyor','Floor pending');
  return '<button class="context32" data-a="malls30:detail:'+data.indexOf(o)+'">'+label+' · '+floor+' ›</button>'
 }
 function nearest(o,center){
  const points=o.points||[o.building].filter(Boolean);
  return Math.min(...points.map(([,lng,lat])=>metric6(center,{lng,lat}).m))
 }
 function search(q){
  const term=Places18.fold(q).split(' ').filter(x=>!['avm','mall','mescit','mescidi','mescitleri','surau','prayer','room','rooms','musholla','musalla','mescid','mescitler'].includes(x));
  return data.filter(o=>{const label=fold([o.name,o.city,o.district,o.cc,region(o.cc)].join(' '));return term.every(x=>label.includes(fold(x)))})
 }
 function suggestion(q){
  if(fold(q).length<3)return '';
  const hit=search(q);
  if(!hit.length||(!/\b(avm|mall|surau|musholla|mescitleri)\b/.test(Places18.fold(q))&&!hit.some(o=>fold(o.name).includes(fold(q)))))return '';
  return el('malls30:find',ic('building',18)+'<span>'+T('AVM mescitleri','Mall prayer rooms')+' · '+hit.length+'<small>'+esc(hit.slice(0,2).map(o=>o.name).join(' · '))+'</small></span>'+ic('next',15),'searchrow countLink19')
 }
 function show(q=''){
  hideMenus();modal='malls30';dlg.classList.remove('review');dlg.classList.add('compare6');
  dlg.innerHTML=`<div class="shell6 mall30"><div class="row"><h2>${T('AVM mescitleri','Mall prayer rooms')}</h2>${ib('close','x',T('Kapat','Close'))}</div>
  <div class="filters30"><input type="search" aria-label="${T('AVM veya şehir','Mall or city')}" placeholder="${T('AVM veya şehir ara','Find a mall or city')}" maxlength="100"><select aria-label="${T('Ülke','Country')}"><option value="">${T('Tüm ülkeler','All countries')}</option>${[...new Set(data.map(o=>o.cc))].sort().map(cc=>`<option value="${cc}">${esc(region(cc))}</option>`).join('')}</select></div>
  <div class="options31">${[['all',T('Tümü','All')],['near',T('Merkeze yakın','By distance')],['level',T('Kat bilgisi','Floor known')],['room',T('Mescit konumu','Room pin')]].map(([k,label])=>`<button data-filter31="${k}" aria-pressed="${k==='all'}">${label}</button>`).join('')}</div>
  <div class="row"><strong role="status"></strong><button data-a="malls30:csv">CSV ↓</button></div>
  <p>${T('Aynı yerdeki kadın ve erkek bölümleri tek nokta sayılır. AVM binası yaklaşık konumu gösterir. Mesafeler harita merkezinden ölçülür.','Paired rooms count once. Building locations are approximate. Distances are from map centre.')}</p>
  <div id="list30"></div></div>`;
  const input=dlg.querySelector('input'),select=dlg.querySelector('select'),list=dlg.querySelector('#list30');
  input.value=q;
  const center={lat:Math.atan(Math.sinh(Math.PI*(1-(cy+6138)/8192)))/rad,lng:(cx+9506)*360/16384-180};
  const distances=new Map(data.map(o=>[o,nearest(o,center)]));
  let mode='all';
  const filters=dlg.querySelectorAll('[data-filter31]');
  for(const button of filters)button.onclick=()=>{
   mode=button.dataset.filter31;
   for(const b of filters)b.setAttribute('aria-pressed',String(b===button));
   draw()
  };
  function draw(){
   const rows=search(input.value).filter(o=>!select.value||o.cc===select.value)
    .filter(o=>mode==='near'?!!anchor(o):mode==='level'?levelsOf(o).length:mode==='room'?!!o.points:true)
    .sort((a,b)=>mode==='near'?distances.get(a)-distances.get(b):a.name.localeCompare(b.name,'tr'));
   dlg.querySelector('[role=status]').textContent=rows.length+T(' AVM · ',' malls · ')+rows.reduce((a,o)=>a+o.units,0)+T(' nokta',' sites');
   dlg.querySelector('[data-a="malls30:csv"]').onclick=()=>csv8('qible-malls',[['mall','country','city','district','sites','levels','register_row','operator','osm_nodes','location_type','osm_building','lat','lng','date'],...rows.map(o=>[o.name,o.cc,o.city,o.district,o.units,levelsOf(o).join('|'),o.row||'',o.url||'',(o.points||[]).map(p=>p[0]).join('|'),o.points?'room':o.building?'building':'unknown',o.building?.[0]||o.way||'',anchor(o)?.[2]??'',anchor(o)?.[1]??'',counts19.info.date])]);
   list.innerHTML=rows.map(o=>{
    const levels=levelsOf(o),meters=distances.get(o);
    const distance=mode==='near'?' · '+(meters<1000?Math.round(meters)+' m':(meters/1000).toLocaleString(english?'en':'tr',{maximumFractionDigits:1})+' km'):'';
    const ref=o.building?.[0];
    const refs=[ref&&link('https://www.openstreetmap.org/'+({w:'way',r:'relation',n:'node'})[ref[0]]+'/'+ref.slice(1),'OSM ↗'),o.url&&link(o.url,T('İşletme ↗','Operator ↗')),o.row&&link(registry30,'CSV #'+o.row),o.way&&link('https://www.openstreetmap.org/way/'+o.way.slice(1),'OSM ↗')].filter(Boolean);
    const id=data.indexOf(o),place=[o.district,o.city,region(o.cc)].filter(Boolean).join(' · ');
    const floor=levels.length?T('Kat ','Level ')+levels.join(' / '):T('Kat bilgisi yok','Floor unknown');
    const pin=(label,action,icon)=>`<button data-a="malls30:${action}" title="${esc(label)}" aria-label="${esc(o.name+' · '+label)}">${ic(icon,16)}<span>${esc(label)}</span></button>`;
    const actions=o.points?o.points.map(([node],j)=>pin(o.points.length===1?T('Mescit konumu','Room pin'):['n10577761214','n14159365575'].includes(node)?T('Kadın','Women'):T('Erkek','Men'),'pin:'+id+':'+j,'map')).join(''):
     o.building?pin(T('AVM binası','Mall building'),'building:'+id,'building'):'';
    const pending=T('Konum bekliyor','Location pending');
    return `<article>
     <button type="button" class="toggle138" aria-expanded="false" aria-controls="mall138-${id}" title="${esc([o.name,place,floor].join(' · '))}">
      ${ic('down',14)}<b dir="auto">${esc(o.name)}</b><span class="place138${distance?' distance138':''}" >${esc(distance?distance.slice(3):[o.district,o.city].filter(Boolean).join(' · ')||region(o.cc))}</span>
      <span class="floor138">${levels.length>1?levels.length+T(' kat',' levels'):levels.length?esc(floor.split(' · ')[0]):'—'}</span>
     </button>
     <div class="action138 ${o.points?'pins30':o.building?'building31':'pending138'}">${actions||`<small title="${pending}">${pending}</small>`}</div>
     <div class="detail138" id="mall138-${id}" hidden><b dir="auto">${esc(o.name)}</b> · ${esc(place)}${distance}<br>${esc(floor)} · ${o.units+T(' nokta',' sites')}${!actions?' · '+pending:''}<div>${refs.join(' · ')}</div></div>
    </article>`
   }).join('')||`<p>${T('Bu aramayla eşleşen kayıt yok.','No matching records.')}</p>`
  }
  list.onclick=e=>{
   const b=e.target.closest('.toggle138');if(!b)return;
   const panel=document.getElementById(b.getAttribute('aria-controls'));
   panel.hidden=!panel.hidden;b.setAttribute('aria-expanded',String(!panel.hidden))
  };
  input.oninput=select.onchange=draw;draw();if(!dlg.open)dlg.showModal();dlg.scrollTop=0
 }
 document.addEventListener('click',e=>{
  const [a,k,id,j]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
  if(a!=='malls30'||k==='csv')return;
  if(k==='detail'){show(data[+id].name);return}
  if(k==='building'){
   const p=buildingPoint(data[+id]);if(!p)return;
   if(orbitUI.active)orbitUI.flip(false);
   const i=add5(p);if(i>=0){moveTo(i);toast(T('Yaklaşık AVM konumu · Mescit için kat bilgisine bakın','Approximate mall location · See room floor details'))}
   return
  }
  if(k==='pin'){
   const o=data[+id],[node,lng,lat]=o.points[+j];
   if(orbitUI.active)orbitUI.flip(false);
   const i=add5({type:'node',id:+node.slice(1),lat,lng,cc:o.cc,d:o.city,n:o.name+T(' Mescidi',' Prayer Room'),tags:{religion:'muslim',amenity:'prayer_room'}});
   if(i>=0)moveTo(i);
   return
  }
  show(k==='find'?$('#query').value:'')
 });
 function seed(){
  for(const o of data)for(const [node,lng,lat,level] of o.points||[]){
   const name=o.name+T(' Mescidi',' Prayer Room')+(level?' · '+T('Kat ','Level ')+level:'');
   const i=add5({type:'node',id:+node.slice(1),lat,lng,cc:o.cc,d:o.city,n:name,tags:{religion:'muslim',amenity:'prayer_room',name}});
   if(i>=0)bundled8.add(dbKey(places[i]))
  }
 }
 if(typeof dlg!=='undefined')dlg.addEventListener?.('close',()=>{if(!dlg.open&&!view6)dlg.classList.remove('compare6')});
 return {show,suggestion,search,seed,nearest,buildingPoint,levelsOf,context}
})();

;
/* probe25.js */
// Dense six-way token classifier. Class scores are margins, not calibrated probabilities.
const Probe25=(()=>{
 const round=x=>+x.toFixed(5);
 function detect(z,head){
  if(z.length!==577*384||head.types.join(',')!=='bg,m,b,w,c,d'||head.w.length!==6||head.b.length!==6||head.w.some(a=>a.length!==384))throw Error('class shape');
  const labels=new Uint8Array(576),values=new Float32Array(576),parts=[];
  for(let i=0;i<576;i++){
   const base=(i+1)*384;
   let norm=0;for(let d=0;d<384;d++)norm+=z[base+d]**2;
   if(!Number.isFinite(norm)||!norm)throw Error('class token');
   norm=Math.sqrt(norm);
   let best=-Infinity,next=-Infinity;
   for(let c=0;c<6;c++){
    const w=head.w[c];let score=0;
    for(let d=0;d<384;d++)score+=w[d]*z[base+d];
    score=score/norm+head.b[c];
    if(score>best){next=best;best=score;labels[i]=c}
    else if(score>next)next=score
   }
   values[i]=best-next
  }
  for(let i=0;i<576;i++){
   const c=labels[i];if(!c)continue;
   const pixels=[i];labels[i]=0;
   let left=24,right=0,top=24,base=0,sum=0,peak=0;
   for(const p of pixels){
    const x=p%24,y=p/24|0;
    left=Math.min(x,left);right=Math.max(x+1,right);top=Math.min(y,top);base=Math.max(y+1,base);
    sum+=values[p];peak=Math.max(peak,values[p]);
    for(const t of [p-24,p+24,x?p-1:-1,x<23?p+1:-1])if(labels[t]===c){pixels.push(t);labels[t]=0}
   }
   if(pixels.length<2)continue;
   const box=[(left+right)/48,top/24,(right-left)/24,base/24].map(round);
   parts.push({type:head.types[c],box,n:pixels.length,score:round(sum/pixels.length),peak:round(peak)})
  }
  const rank=p=>p.score*Math.log1p(p.n);
  return parts.sort((a,b)=>rank(b)-rank(a))
 }
 function refine(q,peak,spatial,light,parts){
  const [a,y,s]=peak,{x:u,y:v,score}=spatial;
  const near=(p,x,d)=>Math.abs(p.box[0]-x)<=d;
  const has=(type,n,x,d)=>parts.some(p=>p.type===type&&p.n>=n&&near(p,x,d));
  const features25=parts.filter(p=>p.n>=5&&p.peak>=2&&p.score>=.65&&p.type!=='m')
    .filter((p,i,list)=>list.slice(0,i).filter(o=>o.type===p.type).length<(p.type==='w'?2:1)).slice(0,5);
  let action25='stable',x=q.x,reviewX=q.reviewX;
  if(x!=null&&score<1.5&&!q.lines.length&&has('d',6,x,.1)&&!has('m',5,x,.08)){
   action25='door';reviewX=x;x=null
  }else if(x==null&&q.action23!=='hold'&&q.method17!=='sky'&&light.sky<.8&&v>.2&&v<.9&&s>=-1&&!has('d',5,u,.20)){
   const same=Math.abs(a-u)<=.08&&Math.abs(y-v)<=.09;
   const small=has('m',3,u,.06)&&parts.some(p=>p.type==='m'&&near(p,u,.06)&&p.n<=14&&p.peak>1.5);
   const major=parts.some(p=>p.type==='m'&&p.n>=18&&near(p,u,.065)&&p.peak>=2&&p.box[2]>.18);
   const distant=q.context16>=1.5&&q.lines.length&&has('w',5,u,.32);
   if(same&&(score>=5||score>=3&&distant||score>=2.9&&small&&!has('b',50,u,.3))){
    action25='aligned';x=round((a+u)/2)
   }else if(major&&score>=4&&Math.abs(a-u)<=.09&&q.context16>0){
    action25='arch';x=round((a+u)/2)
   }else if(score>=1.5&&s>=2&&has('b',30,u,.2)&&parts.filter(p=>p.type==='w'&&p.n>=14).length>=2){
    const niche=parts.find(p=>p.type==='m'&&p.peak>=2&&p.n>=6&&p.box[3]>.6&&near(p,a,.16));
    if(niche){x=niche.box[0];action25='flanked'}
   }
   if(x!=null)reviewX=null
  }
  return {...q,x,reviewX,action25,features25}
 }
 // Projective strip between two measured image lines, with a common horizontal vanishing point.
 function strip(lines){
  const pair=lines?.slice(0,2);
  if(pair?.length!==2||!pair.every(l=>l.length===4&&l.every(x=>Number.isFinite(x)&&x>=0&&x<=1)&&Math.abs(l[2]-l[0])>.1))return null;
  const at=([x,y,u,v],t)=>y+(t-x)*(v-y)/(u-x);
  const L=Math.max(...pair.map(l=>Math.min(l[0],l[2]))),R=Math.min(...pair.map(l=>Math.max(l[0],l[2])));
  if(R-L<.32)return null;
  const [a,b]=pair.sort((a,b)=>at(a,L)-at(b,L));
  const d0=at(b,L)-at(a,L),d1=at(b,R)-at(a,R);
  if(Math.min(d0,d1)<.02||Math.max(d0/d1,d1/d0)>5)return null;
  return {L,R,d0,d1,point:(u,v)=>{
   const t=u*d0/((1-u)*d1+u*d0),x=L+t*(R-L);
   return [x,(1-v)*at(a,x)+v*at(b,x)]
  }}
 }
 return {detect,refine,strip}
})();
if(typeof module==='object')module.exports=Probe25;

;
/* review25.js */
const Review25=(()=>{
  let pending,pairs=[];
  const load=()=>pending??=fetch('results25.json').then(r=>{if(!r.ok)throw Error('V25');return r.json()}).then(async data=>{
   try{pairs=await fetch('pairs25.json').then(r=>r.json())}catch{}
   return data
  }).catch(e=>{pending=null;throw e});
  let fresh;
  const load26=()=>fresh??=Promise.all([fetch('results26.json').then(r=>r.json()),fetch('pairs26.json').then(r=>r.json()).catch(()=>[])])
   .then(([data,links])=>({...data,links})).catch(e=>{fresh=null;throw e});
  let current;
  const load27=()=>current??=fetch('results27.json').then(r=>{if(!r.ok)throw Error('V27');return r.json()}).catch(e=>{current=null;throw e});
  function compare(previous,now){
   if(!previous||!now)return null;
   const incoming=previous.incoming.map(o=>{
    const prior=o.probe16.x,probe16={...o.probe16,...now.items[o.hash]};
    return {...o,prior,probe16,oldMiss:status(o)==='miss'}
   });
   return {...now,compare:true,folder:26,sites:previous.sites,incoming,links:now.previousLinks}
  }
  function amend(data,sites){
   const version=data.version||25;
   for(const s of sites)for(const o of s.rows){
    const patch=data.items[o.hash];
    if(!patch||o.detector!==version-1)continue;
    const probe16={...o.probe16,...patch};
    const next={...o,probe16,detector:version,pixels:Number(probe16.lines.length>0)+2*Number(probe16.x!=null)};
    if(Discovery12.safe(next))Object.assign(o,next)
   }
   for(const site of data.sites){
    if(sites.some(s=>s.key===site.key))continue;
    const rows=data.incoming.filter(o=>!o.quarantine&&o.key===site.key&&Discovery12.safe(o));
    sites.push({...site,rows:rows.map(o=>({...o,folder:version})),attempted:data.date,checked:site.success?data.date:null,missed:0})
   }
  }
  const label=k=>({b:T('Minber','Pulpit'),w:T('Pencere','Window'),d:T('Kapı','Door'),c:T('Sütun','Column')})[k];
  const status=o=>o.skip?'skip':o.ref==null?o.probe16.x==null?'none':'false':o.probe16.x==null?'miss':Math.abs(o.ref-o.probe16.x)<=.12?'hit':'offset';
  const labels=()=>({hit:T('Eşleşti','Hit'),miss:T('Kaçırdı','Missed'),false:T('Yanlış alarm','False alarm'),offset:T('Konum hatası','Offset'),none:T('Mihrap yok','No niche'),skip:T('Puan dışı','Unscored')});
  const reason=q=>({
   ceiling:T('İç mekan doğrulaması','Interior check'),extent:T('Nişin düşey uzanımı','Vertical niche support'),
   pair:T('İkinci açı desteği','Second view support')
  })[q.action27]||'';
  function summary(data){
   if(data.compare)return `<section class="panel23 report25"><strong>${T('Kaçan sekiz mihrap','Eight previous misses')}</strong><p>${T('Altı merkez bulundu. Elazığ ve Karaman’da birer kare açık kaldı. Sonuçlar geliştirme grubuna ait.','Six centres recovered. One view each in Elazığ and Karaman remains unresolved. These are development results.')}</p></section>`;
   const row=(text,pair,fn=z=>z.hit+' / '+z.visible)=>`<span>${text}</span>${pair.map(z=>`<b>${fn(z)}</b>`).join('')}`;
   const v=data.version||25,{all,fresh}=data.scores,n=new Set(data.incoming.map(o=>o.key)).size;
   return `<section class="panel23 report25"><strong>${T('Yeni Türkiye testi','New Turkey trial')}</strong>
    <p>${T(`${data.sites.length} cami tarandı. ${n} camiden ${data.incoming.length} yeni fotoğraf alındı. ${fresh[1].total} kare puanlandı.`,`${data.sites.length} mosques scanned. ${data.incoming.length} new photos from ${n} sites, ${fresh[1].total} scored.`)}</p>
    <div class="grid23"><span>${T('Mihrap merkezi','Niche centre')}</span><small>V${v-1}</small><small>V${v}</small>
    ${row(T('Yeni fotoğraflar','New frames'),fresh)}
    ${row(T('Yanlış alarm','False alarms'),fresh,z=>z.alarm)}
    ${row(T('Konum hatası','Position errors'),fresh,z=>z.wrong)}
    ${v===27?row(T('Önceki Türkiye testi','Previous Turkey trial'),data.scores.v26):''}
    ${v===26?row(T('Önceki Türkiye testi','Previous Turkey trial'),data.scores.v25):''}
    ${row(T('Eski arşiv','Prior archive'),all)}</div>
    ${v===27?`<p>${T('Önceki test arşive dahil. Altı yeni eşleşmenin ikisi başka bir çekimden destek aldı. Yeni grupta iki sürüm aynı sonucu verdi.','The archive includes the previous trial. Two of six recoveries used a second view. Both versions tied on the new group.')}</p>`:''}
    ${v===26?`<p>${T('Önceki Türkiye testi arşive dahildir. Modeli bu gruptaki 19 örnekle geliştirdik. Yeni testte bir kare puan dışında, yedi kare yer ve iç mekan kontrolü için haritadan ayrı tutuldu.','The archive includes the previous Turkey trial. We trained on 19 of its frames. One new frame is unscored and seven are withheld from the map pending site and interior checks.')}</p>
    <details><summary>${T('Önceki altı kaçırma','Six previous misses')}</summary><p>${T('Kars’ta kenar taraması, Konya ve Trabzon’da yakın plan denetimi, Mardin’de minber ve saf ipuçları sonucu düzeltti. Kocaeli’de eğik çekim, Manisa’da avize ve minber inceleme gerektiriyor.','Side scan in Kars, close views in Konya and Trabzon, and pulpit and row cues in Mardin recovered four. The oblique view in Kocaeli and the chandelier and pulpit in Manisa still need review.')}</p></details>`:''}
    <details><summary>${T('Testi nasıl yaptık?','How we tested')}</summary>
    <p>${T('Yeni fotoğraflar eğitim ve eşik seçiminden ayrı tutuldu. Tek görsel incelemede işaretlenen merkeze yatayda fotoğraf genişliğinin %12’si kadar sapma kabul edilir. Aynı caminin benzer kareleri sonucu etkileyebilir.','New photos were kept out of training and threshold selection. Estimates within 12% of frame width of one visual reference count as hits. Related photos may affect results.')}</p>
    <p>${T('Mihrap, minber, sütun, pencere ve kapı için ayrı adaylar aranır. Kıble yönü bu fotoğraflardan otomatik güncellenmez.','The model distinguishes niche, pulpit, column, window and door candidates. No bearing is updated from these photos.')}</p></details></section>`
  }
  function paint(canvas,img,lines){
   const map=Probe25.strip(lines);if(!map||!img?.naturalWidth)return;
   const ctx=canvas.getContext('2d'),w=img.naturalWidth,h=img.naturalHeight;
   ctx.imageSmoothingQuality='high';
   for(let i=0;i<canvas.width;i++){
    const [x,t]=map.point(i/canvas.width,0),[u,b]=map.point((i+1)/canvas.width,1);
    ctx.drawImage(img,x*w,t*h,Math.max(.1,(u-x)*w),(b-t)*h,i,0,1,canvas.height)
   }
  }
  function strip(lines){
   if(!Probe25.strip(lines))return '';
   return `<details class="strip25"><summary>${T('Saf perspektifi','Row perspective')}</summary><canvas width="540" height="84"></canvas><small>${T('İki aday çizgi arasındaki şerit düzleştirildi. Yalnız görsel kontrol içindir.','The strip between two candidate lines is rectified for visual review only.')}</small></details>`
  }
  function connect(node,img,lines){
   const detail=node.querySelector('.strip25');if(!detail||!img)return;
   detail.addEventListener('toggle',()=>{
    if(!detail.open)return;
    const show=()=>paint(detail.querySelector('canvas'),img,lines);
    if(img.complete)show();else img.addEventListener('load',show,{once:true})
   })
  }
  function hint(o,pair){
   const q=o.probe16;
   if(reason(q))return reason(q);
   if(!q.action26||q.x!=null)return '';
   if(pair)return T('İkinci açıdan aday var. Fotoğrafı karşılaştır.','A second angle suggests a candidate. Compare views.');
   if(q.method17==='sky'&&q.score23>2)return T('Gökyüzü filtresi ve mimari analiz çelişiyor. Tavanı kontrol et.','Sky filter conflicts with architectural cues. Check the ceiling.');
   if(q.action24==='abstain')return T('Yakın planlar yeterli destek vermedi.','Insufficient support in the detail views.');
   return ''
  }
  function evidence(o,data){
   const v=data.version||25,folder=data.folder||v,index=data.incoming.indexOf(o),pair=(data.links||pairs).find(p=>p.target===index),source=pair&&data.incoming[pair.source];
   const p=o.probe16,k=status(o);
   const coord=x=>x==null?'—':T('%'+Math.round(x*100),Math.round(x*100)+'%');
   const ref=o.ref==null?'':`<i style="left:${o.ref*100}%"></i>`;
   const estimate=p.x==null?'':`<b style="left:${p.x*100}%"></b>`;
   const tags=[...new Set(p.features25.map(f=>label(f.type)))];
   const boxes=p.features25.map(({box:[x,t,w,b]})=>`<span style="left:${100*(x-w/2)}%;top:${100*t}%;width:${100*w}%;height:${100*(b-t)}%"></span>`).join('');
   return `<article class="evidence25" data-photo="${index}">
    <p class="source-link">${link(o.url,T('Commons kaynağını aç ↗','View on Commons ↗'))}</p>
    <div class="caption24"><span>${esc(o.city)} · ${labels()[k]}</span><b>${o.quarantine?esc(o.title):esc(o.name)}</b>
    ${o.quarantine?`<small>${T("Yer veya iç mekan kontrolü bekliyor · Haritaya eklenmedi","Site or interior check pending · Withheld from map")}</small>`:""}
    <p>V${v-1} ${coord(o.prior)} · V${v} ${coord(p.x)} · ${T('Etiket','Label')} ${coord(o.ref)}</p>
     ${hint(o,pair)?`<small>${hint(o,pair)}</small>`:''}
    ${tags.length?`<div class="tags25">${tags.join(' · ')}</div>`:''}
    ${source&&source.key===o.key?`<details class="match25"><summary>${T('Diğer açı','Second angle')} · ${pair.matches} ${T('ortak nokta','matches')}</summary>
     <p class="source-link">${link(source.url,T('Commons kaynağını aç ↗','View on Commons ↗'))}</p>
     <small>${link(source.url,esc(source.by))} · ${source.link?link(source.link,esc(source.license)):esc(source.license)}</small>
     <p>${T('Bu açıdan ilk kareye taşınan aday','Transferred to the first frame')} · ${coord(pair.x)}. ${T('Aynı yapıda görsel karşılaştırma.','Same building, visual comparison only.')}</p></details>`:''}
    ${strip(p.lines.length>=2?p.lines:p.rows24?p.suggestions23:[])}
    <small>${link(o.url,esc(o.by)+' ↗')} · ${o.link?link(o.link,esc(o.license)):esc(o.license)}</small></div></article>`
  }
  function table(data){
   const sel=document.getElementById('place25')?.value||'',filter=document.getElementById('status25')?.value||'';
   const pool=data.incoming.filter(o=>!data.compare||o.oldMiss);
   const shown=pool.filter(o=>(!sel||o.key===sel)&&(!filter||status(o)===filter));
   const rows=shown.map(o=>evidence(o,data)).join('');
   return `<div class="count25">${shown.length} / ${pool.length} ${T('fotoğraf','photos')}</div><div class="cases24">${rows}</div>`
  }
  function list(data){
   const groups=data.sites.filter(s=>data.incoming.some(o=>o.key===s.key&&(!data.compare||o.oldMiss)));
   return `${summary(data)}${data.version===27?`<button class="swap27" data-a="v10:bench:${data.compare?'v27':'miss27'}">${data.compare?T('Yeni teste dön','Return to new trial'):T('Önceki sekiz kaçırmayı incele','Explore eight previous misses')} ↗</button>`:''}<section class="panel23 gallery25">
    <div class="pair25"><select id="place25" aria-label="${T('Cami','Mosque')}"><option value="">${T('Tüm camiler','All mosques')}</option>${groups.map(o=>`<option value="${esc(o.key)}">${esc(o.city+' · '+o.name)}</option>`).join('')}</select>
    <select id="status25" aria-label="${T('Sonuç','Result')}"><option value="">${T('Tüm sonuçlar','All results')}</option>${Object.entries(labels()).map(([k,t])=>`<option value="${k}">${t}</option>`).join('')}</select></div>
    <label class="toggle24"><input type="checkbox" checked>${T('İşaretleri göster','Show marks')}</label>
    <div class="key24"><i></i>${T('Etiket','Label')}<b></b>V${data.version||25} <em></em>${T('Mimari aday','Structure')}</div>
    <button class="export24" data-a="v10:csv25">${T('Tüm sonuçlar','All results')} · CSV</button>
    <div id="list25">${table(data)}</div></section>`
  }
  function csv(data){
   const v=data.version||25;
   csv8('qible-v'+v+(data.compare?'-review':'-tr'),[['site','city','osm','title','source','author','license','sha256','reference_x','v'+(v-1)+'_x','v'+v+'_x','status','action','structure_candidates','site_check'],...data.incoming.filter(o=>!data.compare||o.oldMiss).map(o=>[o.name,o.city,o.key,o.title,o.url,o.by,o.license,o.sha256,o.ref,o.prior,o.probe16.x,status(o),o.probe16.action26||o.probe16.action25,o.probe16.features25.map(f=>label(f.type)).join(' / '),o.quarantine?'withheld':'candidate'])])
  }
  function setup(data){
   for(const node of document.querySelectorAll('.evidence25')){
    const q=data.incoming[+node.dataset.photo].probe16;
    connect(node,node.querySelector('img'),q.lines.length>=2?q.lines:q.suggestions23)
   }
  }
  return {load,load26,load27,compare,hint,reason,amend,list,table,csv,status,summary,strip,setup,connect}
 })();
 if(typeof module==='object')module.exports=Review25;

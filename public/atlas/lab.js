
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

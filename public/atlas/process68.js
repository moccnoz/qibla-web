const Process68=(()=>{
 let timer,session;
 const tr=(...a)=>Locale52.current==='ko'?Locale52.t(a[0],a[1]):a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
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
  const a=s.analysis,n=a?.rows?.length||0,done=!(s.pending&&!s.mediaDone69||s.computing||s.radar);
  const phase=!done&&n?tr('Diğer fotoğraflar inceleniyor…','Checking other photos…','Weitere Fotos werden geprüft…','Analyse des autres photos…','正在检查其他照片…','正在檢查其他照片…'):n?n+' '+T('olası saf çizgisi bulundu','possible row lines found'):
   s.computing?T('Halı çizgileri ve mihrap aranıyor…','Looking for carpet lines and a mihrab…'):
   !done?T('İç mekan fotoğrafları aranıyor…','Looking for interior photos…'):
   a?T('Belirgin saf çizgisi bulunamadı','No clear row lines found'):
   s.analysisError?T('Fotoğraf işlenemedi','Photo processing failed'):
   s.r?.errors?T('Bazı kaynaklara erişilemedi. Uygun fotoğraf bulunamadı.','Some sources unavailable. No suitable photo found.'):
   T('Uygun iç mekan fotoğrafı bulunamadı','No suitable interior photo found');
  const msg=panel.querySelector('[role=status]');
  if(session.phase!==phase||session.processed!==s.processed){
   session.processed=s.processed;
   session.phase=phase;
   msg.innerHTML='<strong>'+phase+'</strong><p>'+(done?(a?Multi77.summary(s.samples,Locale52.current)+'<br>'+Multi77.describe(a)+'<br>':'')+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.'):T('İç mekandaki saf çizgilerini ve mihrap izlerini kontrol ediyoruz.','Checking the interior for prayer rows and mihrab cues.'))+'</p>'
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

// Each image stays in its own camera frame. Never combine slopes or write a bearing.
const Multi77=(()=>{
 function usable(o){
  const t=(o.title||o.file||'').toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/ı/g,'i').replace(/_/g,' ');
  return !/\b(hazire\w*|mezar\w*|gravestones?|graves?|graveyard|tombstones?|cemetery|burial ground)\b/.test(t)&&
   (!/\b(minber\w*|minbar\w*|mimber\w*|pulpit)\b/.test(t)||/mihr[ae][bp]|prayer hall|general view|genel gorunum|محراب/.test(t))
 }
 function unique(items){
  const seen=new Set();
  return items.filter(o=>{
   if(!usable(o))return false;
   const ids=[o.hash,o.url,o.img].filter(Boolean);
   if(!ids.length||ids.some(k=>seen.has(k)))return false;
   ids.forEach(k=>seen.add(k));return true
  })
 }
 // Ignore a resized or recompressed copy of the same photograph in a single
 // mosque session. Retain the original source and never vote on a compass axis.
 function signature(pixels,w,h){
  if(w<32||h<32||pixels.length!==w*h*4)return;
  const cells=new Float32Array(144),n=new Uint16Array(144);
  for(let y=0;y<h;y+=2)for(let x=0;x<w;x+=2){
   const k=Math.floor(y*12/h)*12+Math.floor(x*12/w),i=(y*w+x)*4;
   cells[k]+=pixels[i]*.299+pixels[i+1]*.587+pixels[i+2]*.114;n[k]++
  }
  let mean=0;
  for(let k=0;k<144;k++){cells[k]/=n[k];mean+=cells[k]/144}
  const sigma=Math.sqrt(cells.reduce((s,x)=>s+(x-mean)**2,0)/144);
  if(sigma<12)return;
  return {aspect:w/h,mean,sigma,cells}
 }
 function samePhoto(a,b){
  if(!a||!b||Math.abs(a.aspect/b.aspect-1)>.012||Math.abs(a.mean-b.mean)>12||Math.abs(a.sigma-b.sigma)>9)return false;
  let d=0;
  for(let k=0;k<144;k++)d+=((a.cells[k]-a.mean)/a.sigma-(b.cells[k]-b.mean)/b.sigma)**2;
  return d/144<.012
 }
 // Pair tests use the common visible span; extrapolated intersections and
 // two edges of the same narrow band must not create a second row.
 function family(rows,w=1,h=1){
  if(!Array.isArray(rows)||![w,h].every(x=>Number.isFinite(x)&&x>0))return [];
  const bands=[];
  for(const line of rows.slice(0,40)){
   if(!Array.isArray(line)||line.length!==4||!line.every(v=>Number.isFinite(v)&&v>=0&&v<=1))continue;
   let [x,y,u,v]=line;
   if(u<x)[x,y,u,v]=[u,v,x,y];
   if(u-x<.18||(y+v)/2<.42)continue;
   const slope=(v-y)/(u-x),angle=Math.atan2((v-y)*h,(u-x)*w)*180/Math.PI;
   if(Math.abs(angle)>48)continue;
   bands.push({line:[x,y,u,v],x,u,span:u-x,angle,at:t=>y+slope*(t-x)})
  }
  bands.sort((a,b)=>b.span-a.span||a.x-b.x||a.at(.5)-b.at(.5)||a.angle-b.angle);
  function pair(a,b){
   const l=Math.max(a.x,b.x),r=Math.min(a.u,b.u);
   if(r-l<.15||Math.abs(a.angle-b.angle)>12)return false;
   const left=a.at(l)-b.at(l),right=a.at(r)-b.at(r);
   return left*right>0&&Math.min(Math.abs(left),Math.abs(right))>=.012&&Math.abs(left+right)/2>=.028
  }
  let best=[],score=0;
  for(const seed of bands){
   const set=[seed];
   for(const b of bands)if(set.every(a=>pair(a,b)))set.push(b);
   const weight=set.length+set.reduce((sum,b)=>sum+b.span,0)/50;
   if(weight>score){best=set;score=weight}
  }
  return best.map(b=>b.line)
 }
 function repeated(rows,w,h){return family(rows,w,h).length>=2}
 function inspect(pred,w,h,f){
  const rows=family(pred.rows,w,h),x=pred.x;
  const angles=rows.map(([a,b,c,d])=>Math.atan2((d-b)*h,(c-a)*w)*180/Math.PI);
  const result={rows,x,slope:angles.length?Optics.med(angles):null,reason:'few'};
  if(rows.length<2)return result;
  if(!Number.isFinite(f)||f<12||f>250)return {...result,reason:'lens'};
  // Very wide or tall frames may be cropped or stitched. A nominal EXIF
  // focal length alone cannot certify the field of view for these frames.
  if(Math.max(w/h,h/w)>2)return {...result,reason:'crop'};
  if(pred.refs?.length!==3)return {...result,reason:'wall'};
  try{
   const lines=[...pred.refs,...rows].map(l=>l.map((v,i)=>v*(i%2?h:w)));
   // Zero is only a coordinate origin. Neither the Kaaba nor the footprint
   // participates in the relative measurement, and no azimuth is returned.
   const options={w,h,f,lines,ref:0,err:.1};
   const plan=Optics.plan(options);
   if(!plan)return {...result,reason:'horizon'};
   const solution=Optics.solve(options);
   if(!solution.unstable&&solution.uncertainty<=12){
    result.fit={delta:solution.delta,uncertainty:solution.uncertainty};
    result.reason='relative';return result
   }
  }catch{}
  return {...result,reason:'unstable'}
 }
 function describe(a){
  if(!a)return '';
  if(a.fit)return T('Saf çizgisi − duvar çizgisi','Row line vs. wall')+' '+signed(a.fit.delta)+' ±'+format(a.fit.uncertainty);
  if(a.reason==='lens'&&Number.isFinite(a.o?.focusHint94))return T('Tahmini odak','Estimated focal length')+' · '+String(a.o.focusHint94).replace('.',T(',','.'))+' mm · '+T('Doğrulama gerekli','Verify before use');
  if(!a.rows.length)return T('Belirgin saf izi yok.','No clear row cue.');
  return ({
   few:T('Tek çizgi yeterli değil.','One line is insufficient.'),
   crop:T('Kadraj çok geniş veya uzun. Kırpma ve odak bilgisini kontrol et.','Extreme aspect ratio. Check crop and focal length.'),
   lens:T('35 mm eşdeğer odak uzaklığı eksik.','Missing 35 mm equivalent focal length.'),
   wall:T('İki düşey ve bir duvar çizgisi gerekli.','Two verticals and a wall line are required.'),
   horizon:T('Çizgiler zemin düzlemine aktarılamadı.','Lines could not be projected onto the floor.'),
   unstable:T('Perspektif çözümü kararsız.','Unstable perspective fit.')
  })[a.reason]||''
 }
 // A relative fit belongs to one wall in one frame. Count capture groups
 // for coverage only, since different walls need not have the same yaw.
 function coverage(frames){
  const fits=frames.filter(a=>a.fit),dated=fits.filter(({o})=>{
   const day=Date.parse(o.date+'T00:00:00Z');
   return (o.hash||o.url||o.video)&&Number.isFinite(day)&&new Date(day).toISOString().slice(0,10)===o.date&&day<=Date.now()
  });
  // Group before filtering so a repeated video or date can bridge two fits.
  const eligible=new Set(dated.map(a=>a.o));
  const groups=Optics.groups(frames.map(a=>a.o)).filter(g=>g.some(o=>eligible.has(o))).length;
  return {fits:fits.length,groups}
 }
 function best(frames){
  const score=a=>(a.rows.length?100:0)+(a.rows.length>=2?30:0)+(a.fit?20:0)+(a.x!=null?10:0)+Math.min(6,a.rows.length);
  return frames.reduce((a,b)=>!a||score(b)>score(a)?b:a,null)
 }
 function summary(frames,lang){
  const n=frames.length,r=frames.filter(a=>a.rows.length).length,m=frames.filter(a=>a.x!=null).length;
  const [photo,row,niche]=({tr:['Fotoğraf','Saf izi','Mihrap adayı'],de:['Fotos','Reihenspuren','Möglicher Mihrab'],fr:['Photos','Traces de rangs','Mihrab possible'],'zh-Hans':['照片','排线线索','疑似米哈拉布'],'zh-Hant':['照片','排線線索','疑似米哈拉布']})[lang]||['Photos','Row cues','Possible mihrab'];
  return n?photo+' '+n+' · '+row+' '+r+'/'+n+' · '+niche+' '+m+'/'+n:''
 }
 return {coverage,usable,unique,best,summary,signature,samePhoto,repeated,family,inspect,describe}
})();
if(typeof module==='object')module.exports=Multi77;

// Only a settled selection starts a lookup. Keep the local base immutable.
const Selected67=(()=>{
 const cache=new Map(),bad=new Map(),gallery=new Map();
 for(const m of [...(typeof Refine63==='undefined'?[]:Refine63),...(typeof Refine64==='undefined'?[]:Refine64),...(typeof Inside66==='undefined'?[]:Inside66)])gallery.set(m.key,m);
 let active;
 // A transient CDN error should not hide a photo for the entire session.
 function failed(url){
  if(!bad.has(url))return false;
  if(bad.get(url)>Date.now())return true;
  bad.delete(url);return false
 }
 const say=(...a)=>Locale52.current==='ko'?Locale52.t(a[0],a[1]):a[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||a[1];
 const current=s=>s===active&&cardOpen&&selectedPlace()===s.p&&!s.ctrl.signal.aborted;
 const state=p=>active?.p===p?active:null;
 const key=p=>[dbKey(p),p.lat,p.lng,p.tags?.wikidata,Locale52.current,read('live67',true)].join('/');
 const profileLabel=()=>say('Künye','Profile','Profil','Fiche','详情','詳情');
 const missing=()=>say('Fotoğraf bulunamadı','No photo found','Kein Foto','Photo indisponible','暂无照片','暫無相片');
 const waiting=()=>say('Kaynaklar taranıyor…','Checking sources…','Quellen werden geprüft…','Recherche en cours…','正在查询…','正在查詢…');
 function national(s){
  if(!s?.national||s.r?.mismatch||!Live67.allowed({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  const h=s.national;
  if([s.p.tags?.wikidata,s.r?.tags?.wikidata,s.hint?.q].some(q=>q&&q!==h.q))return;
  return h
 }
 function local91(s){
  const h=s?.local91;
  if(!h||s.r?.mismatch||!Live67.eligible({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  if(h.q&&[s.p.tags?.wikidata,s.r?.tags?.wikidata,s.hint?.q,s.national?.q].some(q=>q&&q!==h.q))return;
  return h
 }
 function profileId(s){
  return s.p.tags?.wikidata||Fast70.valid(s.p,s)?.q||national(s)?.q
 }
 function view(p){
  const s=state(p),r=s?.r;
  const wiki={...p.wiki},tags={...p.tags};
  const h=Fast70.valid(p,s);
  if(h){
   for(const [k,v] of Object.entries(h.f||{}))wiki[k]||=v;
   for(const [k,v] of Object.entries(h.t||{}))tags[k]||=v;
   if(h.q)tags.wikidata||=h.q;
   if(h.n)tags.alt_name||=h.n
  }
  for(const [k,v] of Object.entries(local91(s)?.tags||{}))tags[k]||=v;
  const record=national(s);
  if(record){
   tags.wikidata||=record.q;
   for(const [k,v] of Object.entries(record.f))wiki[k]||=v
  }
  if(r){
   for(const k in r.wiki)if(r.wiki[k])wiki[k]=r.wiki[k];
   for(const k in r.tags)if(r.tags[k])tags[k]=r.tags[k]
  }
  return {...p,tags,wiki,photos:display(p)}
 }
 let bundled102;
 function display(p){
  return candidates102(p).map(o=>{
   if(!bundled102?.has(o.hash)||!/^https:\/\/(?:upload|thumb)\.wikimedia\.org\//.test(o.img))return o;
   const img='facades102/'+o.hash+'.webp';
   if(failed(img))return o;
   crops19[img]=o.meta||crops19[o.img];
   return {...o,img,bundled102:true}
  }).filter(o=>state(p)?.auto!==false||!/^https?:/i.test(o.img))
 }
 function candidates102(p){
  const s=state(p),local=(p.photos||[]).filter(o=>o.img&&!failed(o.img));
  if(local.some(o=>crops19[o.img]))return local;
  const pin=s?.auto&&!s.r?.mismatch&&Live67.allowed({...p,tags:{...p.tags,...s.r?.tags}})&&Profile69.preview(p);
  if(pin&&!failed(pin.img)){crops19[pin.img]=pin.meta;return [pin]}
  const featured=Local71.preview(p,s);
  if(featured&&!failed(featured.img)){crops19[featured.img]=featured.meta;return [featured]}
  if(!s)return local;
  const reviewed=Fast70.valid(p,s)?.cover||Fast70.cover72(p,s)||Fast70.cover73(p,s);
  if(reviewed&&!failed(reviewed.img)&&Evidence9.photo(reviewed.img)&&Live67.permitted(dbKey(p),reviewed,'exterior')){
   crops19[reviewed.img]=reviewed.meta;
   return [{...reviewed,file:'File:'+reviewed.title,facade65:true,candidate69:true}]
  }
  const town=s.town125;
  if(town&&(!town.q||![p.tags?.wikidata,s.r?.tags?.wikidata,s.national?.q,s.hint?.q].some(v=>v&&v!==town.q))&&!s.r?.mismatch&&!failed(town.img)&&!['private','no'].includes(s.r?.tags?.access)){
   crops19[town.img]=town.meta;return [town]
  }
  const indexed=s.image101;
  if(indexed&&national(s)?.q===indexed.q&&!failed(indexed.img)){
   crops19[indexed.img]=indexed.meta;
   return [{...indexed,facade65:true,candidate69:true}]
  }
  const fallback=(s.auto&&s.r?.exterior||[]).filter(o=>!failed(o.img)).map(o=>{
   crops19[o.img]=o.meta;return {...o,file:'File:'+o.title,facade65:true}
  });
  if(fallback.length)return [fallback[0]];
  const photo=Fast70.valid(p,s)?.photo;
  if(photo&&!failed(photo.img)&&Evidence9.photo(photo.img)&&Live67.permitted(dbKey(p),photo,'exterior')){
   crops19[photo.img]=photo.meta;
   return [{...photo,file:'File:'+photo.title,facade65:true,candidate69:true}]
  }
  if(!local.length&&s.inside121&&national(s)?.q===s.inside121.q&&!failed(s.inside121.img)){
   crops19[s.inside121.img]=s.inside121.meta;return [s.inside121]
  }
  if(!s.auto)return local;
  const candidate74=Lookup74.preview(p,s);
  if(candidate74&&!failed(candidate74.img)&&!local.length){
   crops19[candidate74.img]=candidate74.meta;return [candidate74]
  }
  const ke=s?.r?.ke69;
  if(ke?.preview&&!local.length){
   const img=ke.url.replace(/\/$/,'')+'/og-image';
   if(!failed(img)){
    crops19[img]={x:.5,y:.49,w:1200,h:630,quality:.75};
    return [{...ke.preview,img,url:ke.url,title:ke.name,facade65:true,provider69:'Kültür Envanteri',preview69:true,link:ke.preview.license==='CC BY 4.0'?'https://creativecommons.org/licenses/by/4.0/':'https://creativecommons.org/licenses/by-sa/4.0/'}]
   }
  }
  if(s?.r?.flickr69&&!local.length&&!failed(s.r.flickr69.img)){
   const o=s.r.flickr69;crops19[o.img]=o.meta;return [o]
  }
  if(s?.street&&!failed(s.street.img)&&!local.length)return [s.street];
  return local
 }
 function inline81(p){
  const data=Fast70.directory81(p,state(p));
  if(!data?.address)return '';
  return '<button type="button" class="address81" data-a="tab:1" aria-label="'+esc(profileLabel()+' · '+data.address)+'">'+ic('location',18)+'<span>'+esc(data.address)+'</span></button>'
 }
 function photoSource(p){
  const url=Lookup74.page(p,state(p));
  if(!url)return inline81(p);
  if(url.startsWith('https://yandex.com.tr/')){
   const title=say('Fotoğraflara bak','View photos','Fotos ansehen','Voir les photos','查看照片','查看相片');
   return link(url,ic('photo',19)+'<span>'+title+' ↗</span><small>Yandex Maps</small>','photoSource72')
  }
  const title=say('Fotoğrafları kaynağında gör','View photos at source','Fotos bei der Quelle','Photos sur le site source','前往来源查看照片','前往來源查看相片');
  return link(url,ic('photo',19)+'<span>'+title+' ↗</span><small>Kültür Envanteri</small>','photoSource72')
 }
 function placeholder(p){
  const s=state(p);
  if(s?.pending)return waiting();
  if(s?.r?.errors)return say('Bazı kaynaklara ulaşılamadı','Some sources unavailable','Einige Quellen fehlen','Certaines sources indisponibles','部分来源不可用','部分來源無法使用');
  return missing()
 }
 function failure(p,src){
  if(!src||failed(src)||p!==selectedPlace())return;
  bad.set(src,Date.now()+60000);if(bad.size>80)bad.delete(bad.keys().next().value);
  if(cardOpen){
   const s=state(p);
   if(s?.auto&&!s.pending&&!s.recovered77&&!s.r?.rate&&!display(p).length&&p.photos?.some(o=>o.img===src)){
    activate(p,true,false,true);if(active)active.recovered77=true
   }
   cardUI();if(state(p))redraw(state(p));street(state(p))
  }
 }
 function merge(p,list){
  const s=state(p);
  const local=gallery.get(dbKey(p))?.interior||[];
  for(const o of [...local.filter(o=>!o.check56).map(o=>({...o,img:o.local60,file:'File:'+o.title,model67:true})),...(s?.r?.interior||[])]){
   if(o.key!==dbKey(p)||o.review!=='candidate')continue;
   const ix=list.findIndex(x=>x.hash===o.hash||x.url===o.url);
   if(ix<0)list.push(o);else if(o.model67)list[ix]=o;
   else if(o.hash&&list[ix].hash===o.hash){
    const prior=list[ix];
    list[ix]={...prior,date:prior.date||o.date,f:prior.f??o.f,focusHint94:prior.focusHint94??o.focusHint94}
   }
  }
 }
 function candidates(p){
  const localIndex=typeof sourcesByIndex==='undefined'?-1:places.indexOf(p);
  const photos=[...(localIndex>=0?sourcesByIndex[localIndex]||[]:[]),...(p.interior||[])];
  Media55.merge(p,photos);if(typeof Auto56!=='undefined')Auto56.merge(p,photos);merge(p,photos);
  for(const o of feed9.rows(p))if(!photos.some(a=>a.hash===o.hash||a.url===o.url))photos.push(o);
  return Multi77.unique(photos.filter(o=>o?.img&&!o.check56&&!failed(o.img)&&(!o.key||o.key===dbKey(p))&&Live67.permitted(dbKey(p),o,'interior')).sort((a,b)=>score(b)-score(a)))
 }
 function score(o){return (Live67.rear(o)?-10:0)+(o.probe16?.lines?.length?8:0)+(o.probe16?.x!=null?4:0)+(o.img.startsWith('https:')?0:2)+(o.front||o.floor?1:0)}
 async function street(s){
  if(!s||!current(s)||!s.auto||s.pending||s.checkedStreet||s.r?.mismatch||display(s.p).length||!Live67.allowed({...s.p,tags:{...s.p.tags,...s.r?.tags}}))return;
  if(!read('live67',true))return;
  s.checkedStreet=true;
  const o=await Street68.find(s.p,s.ctrl).catch(()=>null);
  if(!o||!current(s)||display(s.p).length)return;
  s.street=o;crops19[o.img]=o.meta;redraw(s)
 }
 function activate(p,force=false,manual=false,keepFailures=false){
  if(!Live67.eligible(p))p=null;
  const id=p?key(p):'';
  if(active&&p===active.p&&id===active.id&&!force)return;
  if(active){if(active.street)delete crops19[active.street.img];active.ctrl.abort();clearTimeout(active.timer);active.task?.terminate();active=null}
  if(!p)return;
  if(force&&!keepFailures)bad.clear();
  const cached=cache.get(id),auto=manual||read('live67',true);
  const fresh=!force&&cached&&cached.until>Date.now();
  const samples=fresh?[...(cached.samples||[])]:[];
  const s=active={p,id,manual,localPending:true,ctrl:new AbortController(),r:cached?.r,auto,pending:auto&&!fresh,samples,processed:samples.length,attempts:new Set(samples.map(a=>a.o.img)),analysis:Multi77.best(samples)};
  s.timer=setTimeout(()=>run(s),manual?0:180)
 }
 function redraw(s){
  if(!current(s))return;
  Process68.refresh(s);
  const ready=!!s.analysis?.rows?.length;
  if(ready&&!s.marked&&!s.p.aux&&!s.p.unknown){s.marked=true;cardUI()}
  const prev=card.querySelector('img.facade19,.pending65 img')?.getAttribute('src');
  const next=display(s.p)[0]?.img;
  const src72=next?null:Lookup74.page(s.p,s);
  const expected81=!next&&!src72&&Fast70.directory81(s.p,s)?.address||'';
  const changed72=(card.querySelector('.address81 span')?.textContent||'')!==expected81||(card.querySelector('.photoSource72')?.getAttribute('href')||'')!==(src72||'');
  if(changed72||(prev!==next&&((!next&&prev)||crops19[next])&&!card.querySelector('[data-origin67]'))||(!s.pending&&s.p.unknown&&!s.updated)){s.updated=true;cardUI()}
  const tip=card.querySelector('.missing66 span');if(tip)tip.textContent=placeholder(s.p);
  const cue=card.querySelector('[data-cue67]');if(cue)cue.innerHTML=cueBadge(s.p);
  if(dlg.open&&modal==='detail'&&section===0){
   refresh101(s.p);
   const node=dlg.querySelector('#auto92'),html=auto92(s);
   if(node&&node.innerHTML!==html)node.innerHTML=html
  }
  if(dlg.open&&modal==='detail'&&section===1){
   const main=dlg.querySelector('.rev-main');
   if(main){const scroll=main.scrollTop;const info=main.querySelector('.factsBody121');if(info)info.innerHTML=facts(s.p);refresh101(s.p);Enrich121.hydrate(s.p);main.scrollTop=scroll;if(!s.pending&&s.auto)wikiRead(view(s.p))}
  }
  if(work?.p===s.p&&labNode.open){
   const n=work.photos.length;merge(s.p,work.photos);
   if(work.index<0&&work.photos.length&&!work.dirty&&!work.changed&&work.mode===0)pickPhoto(0);
   else if(n!==work.photos.length&&work.mode===0&&$('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 async function run(s){
  if(!current(s))return;
  // Same-origin inventory remains useful with third-party lookups disabled.
  const showHint=h=>{
    if(h&&current(s)&&h!==s.hint){s.hint=h;redraw(s)}
   };
  const previews=bundled102?Promise.resolve():Fast70.photos102().then(hashes=>{if(hashes)bundled102=hashes});
  const local=Promise.allSettled([
   Enrich121.town125(s.p).then(o=>{if(o&&current(s)){s.town125=o;redraw(s)}}),
   Promise.all([Fast70.load(s.p),previews]).then(([h])=>showHint(h)),
   Fast70.local91(s.p).then(h=>{if(h&&current(s)){s.local91=h;redraw(s)}}),
   Fast70.national(s.p).then(async h=>{
    if(!h||!current(s))return;
    s.national=h;redraw(s);
    if(!national(s))return;
    const [image,inside]=await Promise.all([Fast70.photo101(s.p,h),Enrich121.interior(s.p,h),previews]);
    if(current(s)){s.image101=image;s.inside121=inside;redraw(s)}
   })
  ]).then(()=>{if(current(s)){s.localPending=false;redraw(s)}});
  if(s.auto){
   if(s.p.unknown&&typeof Footprint66!=='undefined'&&typeof Vector14!=='undefined'){
    Footprint66.lookup(s.p,s.ctrl.signal,Vector14.buildings).then(shape=>{
     if(shape&&current(s)){cardUI();paint()}
    }).catch(()=>{})
   }
   if(Live67.allowed(s.p)){
   s.radar=true;analyze(s);
   radar12.load().catch(()=>{}).finally(()=>{s.radar=false;if(current(s)){analyze(s);redraw(s)}});
   }
   if(!s.pending){redraw(s);street(s);return}
   if(!s.p.tags?.wikidata)await Promise.race([local,new Promise(done=>setTimeout(done,350))]);
   if(!current(s))return;
   const q=profileId(s);
   const site=q?{...s.p,tags:{...s.p.tags,wikidata:q}}:s.p;
   const signal=AbortSignal.any([s.ctrl.signal,AbortSignal.timeout(26000)]);
   try{
    const r=await Live67.resolve(site,Locale52.current,signal,undefined,partial=>{
     if(!current(s))return;
     s.r=partial;s.mediaDone69=partial.mediaDone69;analyze(s);redraw(s)
    },()=>s.manual,()=>current(s)&&!!display(s.p).length);
    if(!current(s))return;
    s.r=r
   }catch{if(!current(s))return;s.r={...s.r,errors:1}}
   s.pending=false;if(read('live67',true))cache.set(s.id,{r:s.r,samples:[...s.samples],until:Date.now()+(s.r.errors?60000:900000)});
   if(cache.size>36){
    const id=cache.keys().next().value;
    const previous=cache.get(id).r;
    if(previous.flickr69)delete crops19[previous.flickr69.img];
    if(previous.ke69?.preview)delete crops19[previous.ke69.url.replace(/\/$/,'')+'/og-image'];
    for(const o of previous.exterior||[])if(crops19[o.img]===o.meta)delete crops19[o.img];
    cache.delete(id)
   }
   analyze(s);redraw(s);street(s)
  }else redraw(s)
 }
 function calculate(p,o,pred,w,h){
  return {o,...Multi77.inspect(pred,w,h,o.f)}
 }
 async function analyze(s){
  if(!Live67.allowed(s.p)||!current(s)||s.computing||s.attempts.size>=(s.manual?4:globalThis.navigator?.connection?.saveData?1:3))return;
  const o=candidates(s.p).find(o=>!s.attempts.has(o.img)&&!s.samples.some(a=>o.hash&&o.hash===a.o.hash||o.url&&o.url===a.o.url));if(!o)return;
  s.computing=true;s.attempts.add(o.img);
  const signal=AbortSignal.any([s.ctrl.signal,AbortSignal.timeout(10000)]);
  try{
   const im=new Image();im.referrerPolicy='no-referrer';
   if(/^https?:/.test(o.img)){if(!Evidence9.photo(o.img))throw Error('url');im.crossOrigin='anonymous'}
   const stop=new Promise((_,reject)=>signal.addEventListener('abort',()=>{im.removeAttribute('src');reject(Error('stop'))},{once:true}));
   const decode=url=>{im.src=url;return Promise.race([im.decode(),stop])};
   try{await decode(o.img)}catch(e){
    const retry=Evidence9.alternate75(o.img);
    if(!retry||signal.aborted||!current(s))throw e;
    await decode(retry)
   }
   if(!current(s)||signal.aborted)return;
   const w=im.naturalWidth,h=im.naturalHeight;
   if(!w||!h)throw Error('size');
   const size=Math.min(1,480/Math.max(w,h)),cv=document.createElement('canvas');
   const width=cv.width=Math.round(w*size),height=cv.height=Math.round(h*size),ctx=cv.getContext('2d');
   ctx.drawImage(im,0,0,width,height);
   const pixels=ctx.getImageData(0,0,width,height).data;
   const signature=Multi77.signature(pixels,width,height);
   if(signature&&s.samples.some(frame=>Multi77.samePhoto(signature,frame.signature))){
    s.processed=(s.processed||0)+1;return
   }
   const task=s.task=new Worker('worker14.js?v=84');
   let pred=await new Promise((resolve,reject)=>{
    signal.addEventListener('abort',()=>reject(Error('stop')),{once:true});
    task.onmessage=e=>resolve(e.data);task.onerror=reject;task.postMessage({width,height,pixels},[pixels.buffer])
   });
   if(!current(s))return;
   if(o.probe16?.lines?.length)pred={...pred,x:o.probe16.x,rows:o.probe16.lines};
   else if(o.probe16?.x!=null)pred={...pred,x:o.probe16.x};
   s.processed=(s.processed||0)+1;
   // Use the same archived annotations as the lab only on an exact hash.
   let archived=false;
   if(o.hash&&o.img.startsWith('photos/')&&typeof inspection10!=='undefined'){
    await Promise.race([inspection10.read().catch(()=>{}),stop]);
    if(!current(s)||signal.aborted)return;
    const saved=inspection10.photoData(o);
    if(saved?.hash===o.hash){pred=saved;archived=true}
   }
   const a=calculate(s.p,o,Live67.screen(o,pred),w,h);
   a.preview93=Live67.screen(o,pred);a.archived=archived||!!o.probe16?.lines?.length;
   a.signature=signature;s.samples.push(a);s.analysis=Multi77.best(s.samples);
   if(cache.has(s.id)&&!s.pending)cache.get(s.id).samples=[...s.samples]
  }catch{if(current(s))s.analysisError=true}
  finally{s.task?.terminate();s.task=null;s.computing=false;if(current(s)){analyze(s);redraw(s)}}
 }
 function cueBadge(p){
  const a=state(p)?.analysis;
  return a?.rows.length?'<b class="cue67">'+a.rows.length+'</b>':''
 }
 function status(p){
  const s=state(p);if(!s)return '';
  const r=s.r||{},a=s.analysis;
  const msg=!s.auto?say('Otomatik tarama kapalı','Auto scan is off','Automatik aus','Recherche désactivée','自动扫描已关闭','自動掃描已關閉'):s.pending?waiting():r.mismatch?T('Konum eşleşmedi','Location mismatch'):!r.errors&&Live67.secondary(p)&&!r.tags?.wikidata&&!Fast70.valid(p,s)?.q&&!Local71.match(p)?T('Güvenilir eşleşme bulunamadı','No reliable match'):r.errors?T('Bazı kaynaklara ulaşılamadı','Some sources unavailable'):T('Kaynaklar kontrol edildi','Sources checked');
  const h=Fast70.valid(p,s),q=r.sources?.includes('Wikidata')?r.tags.wikidata:h?.q||national(s)?.q;
  const sources=[Live67.allowed(p)&&!local91(s)?.tags?link('https://www.openstreetmap.org/'+p.type+'/'+p.id,'OpenStreetMap'):'',
   q&&!national(s)?link('https://www.wikidata.org/wiki/'+q,'Wikidata ↗'):'',
   h?.k&&!r.keId69&&!national(s)?.ke?link('https://kulturenvanteri.com/yer/?p='+h.k,'Kültür Envanteri ↗'):''].filter(Boolean).join(' ');
  return '<label class="switch67"><input type="checkbox" id="live67" '+(read('live67',true)?'checked':'')+'>'+say('Seçilen caminin verilerini canlı getir','Fetch live data on selection','Daten beim Auswählen abrufen','Actualiser à la sélection','选中后获取实时数据','選取後取得即時資料')+'</label><div class="live67"><div>'+msg+(sources?' · '+sources:'')+'</div>'+
  (!s.pending&&s.auto?el('retry67',ic('retry67',16),'',T('Yenile','Refresh')):'')+'</div>'+
  (r.missing69?.length?'<small class="caption69">'+T('Eksik yanıt','No response')+' · '+esc([...new Set(r.missing69)].join(', '))+'</small>':'')+
  (r.open68?'<p>'+link(r.open68.url,'Openverse · Flickr · '+T('Fotoğraf adayı','Photo candidate')+' ↗')+'</p>':'')+
  (Live67.allowed(p)&&!a?.rows?.length?Process68.trigger():'')+
  (a?'<div class="model67"><b>'+T('Otomatik ön analiz','Automatic preview')+'</b><p>'+Multi77.summary(s.samples,Locale52.current)+'</p><p>'+
   (a.rows.length?(a.rows.length>=2?T('Tekrarlanan saf izleri','Repeated row cues'):T('İncelenecek çizgi','Line for review'))+' · '+a.rows.length+' · '+T('Fotoğraftaki eğim','Image slope')+' '+signed(a.slope):T('Saf izi bulunamadı','No row cue'))+
   (a.x!=null?' · '+T('Mihrap adayı','Mihrab candidate'):'')+'</p>'+
   '<p>'+Multi77.describe(a)+'</p>'+
   '<small>'+T('Coğrafi yön doğrulanmadı.','Geographic direction unverified.')+'</small>'+link(a.o.url,esc(a.o.by||'Commons')+' · '+esc(a.o.license)+' ↗')+(!p.aux&&!p.unknown?(s.samples.length>1?'<div class="frames77">'+s.samples.map((frame,i)=>el('preview67:'+i,
    '<span>'+ic('scan',16)+' '+(i+1)+'</span><span>'+esc([frame.rows.length?T('Saf izi','Row cues')+' · '+frame.rows.length:'',frame.x!=null?T('Mihrap adayı','Possible mihrab'):''].filter(Boolean).join(' / ')||T('İz bulunamadı','No cues'))+'</span>'+ic('next',16),'frame77')).join('')+'</div>':el('preview67',labName()+' ↗','subaction')):'')+'</div>':
   '<p class="muted">'+(s.computing?waiting():s.analysisError?T('Görüntü analizi açılamadı','Image analysis unavailable'):T('İç mekan kanıtı bekleniyor','Interior evidence pending'))+'</p>')
 }
 document.addEventListener('change',e=>{
  if(e.target.id!=='live67')return;
  write('live67',e.target.checked);activate(selectedPlace(),true);cardUI();
  if(active)redraw(active)
 });
 function stop(){activate(null)}
 function preview(index){if(!active)return;const a=index==null||index===''?active.analysis:active.samples[Number(index)];
  if(active.p.aux||active.p.unknown)return;
  dlg.close();startLab(active.p,0,a?.o.hash,a)}
 return {local91:p=>local91(state(p)),national:p=>national(state(p)),infobox:p=>national(state(p))?.box,activate,stop,view,merge,display,photoSource,placeholder,redraw,calculate,status,failure,cueBadge,profileLabel,preview,waiting,missing,state}
})();

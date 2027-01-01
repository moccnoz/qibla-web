// Local-only Turkish Latin-script OCR. Load model and worker only on demand.
const Scan126=(()=>{
 const root='/vendor/ocr126/';
 let loaded;
 function engine(){
  if(!loaded)loaded=new Promise((resolve,reject)=>{
   const s=document.createElement('script');s.src=root+'tesseract.min.js';
   s.onload=()=>resolve(window.Tesseract);
   s.onerror=()=>{loaded=null;s.remove();reject(Error('ocr'))};
   document.head.append(s)
  });
  return loaded
 }
 function normalize(c){
  const w=c.width,h=c.height,ctx=c.getContext('2d'),im=ctx.getImageData(0,0,w,h),p=im.data;
  // Local paper brightness compensates for shadows and faded panels.
  const pitch=w+1,sum=new Uint32Array(pitch*(h+1));
  for(let y=0;y<h;y++){
   let row=0;
   for(let x=0;x<w;x++){
    const i=(y*w+x)*4;
    p[i]=(p[i]*3+p[i+1]*6+p[i+2])/10;
    row+=p[i];sum[(y+1)*pitch+x+1]=sum[y*pitch+x+1]+row
   }
  }
  const r=Math.max(12,Math.round(w/55));
  for(let y=0;y<h;y++){
   const t=Math.max(0,y-r),b=Math.min(h,y+r+1);
   for(let x=0;x<w;x++){
    const l=Math.max(0,x-r),a=Math.min(w,x+r+1);
    const mean=(sum[b*pitch+a]-sum[b*pitch+l]-sum[t*pitch+a]+sum[t*pitch+l])/((a-l)*(b-t));
    const i=(y*w+x)*4;
    p[i]=p[i+1]=p[i+2]=235+(p[i]-mean)*4
   }
  }
  ctx.putImageData(im,0,0)
 }
 async function raster(file,local=true){
  if(!/^image\/(?:jpeg|png|webp)$/.test(file.type)||file.size>16*1024*1024)throw Error('format');
  const img=await createImageBitmap(file);
  try{

   const scale=Math.min(local?3:2,1900/Math.max(img.width,img.height));
   const c=document.createElement('canvas');c.width=Math.round(scale*img.width);c.height=Math.round(scale*img.height);
   const ctx=c.getContext('2d');ctx.fillStyle='#fff';ctx.fillRect(0,0,c.width,c.height);
   if(!local)ctx.filter='grayscale(1) contrast(135%)';
   ctx.drawImage(img,0,0,c.width,c.height);if(local)normalize(c);return c
  }finally{img.close()}
 }
 function years(text){
  const plain=text.replace(/[٠-٩۰-۹]/g,c=>String(c.charCodeAt(0)&15));
  const result=new Set();
  for(const m of plain.matchAll(/[0-9]+/g)){
   const n=m[0],before=plain.slice(Math.max(0,m.index-20),m.index),after=plain.slice(m.index+n.length);
   if(n.length!==4||+n<1000||+n>new Date().getFullYear())continue;
   if(/^(?:\s*(?:m²|m2\b|m\b|metre|kişi|kişilik|adet|cm\b|tl\b|₺|kg\b|ft\b|sqm\b|people))/iu.test(after))continue;
   if(/(?:kapasite(?:si)?|telefon|tel|capacity|alanı|sicil|no)\s*[:.]?\s*$/iu.test(before))continue;
   result.add(n)
  }
  return [...result].sort()
 }
 function lines267(text){
  return text.split(/\r?\n/).map(s=>s.trim()).filter(s=>years(s).length)
 }
 function fields273(text){
  const out=[];
  for(const raw of text.split(/[\r\n;]+/)){
   const line=raw.trim(),dates=years(line);
   if(!line)continue;
   const norm=line.toLocaleLowerCase('tr').normalize('NFD').replace(/\p{M}/gu,'').replaceAll('ı','i');
   const build=/\b(insaa?|yapim|yapilis|yapildi|kurulus|built|construction)\w*/.test(norm);
   const repair=/\b(onarim|onarildi|tamir|restorasyon|restore|tadilat|yenile|ihya|renovat)\w*/.test(norm);
   if(dates.length)out.push({kind:build===repair?'date':build?'build':'repair',line});
   const author=line.match(/^(?:m[iİıI]mar[ıi]?|architect)\s*[:–-]\s*(.{3,80})$/iu);
   if(author&&/^[\p{L} .’'-]+$/u.test(author[1]))out.push({kind:'architect',line:author[1].trim()})
  }
  return out
 }
 function bind(panel){
  const file=panel.querySelector('[data-file126]'),status=panel.querySelector('[data-scan126]'),field=panel.querySelector('textarea');
  let stopped=false,worker;
  panel.addEventListener('close',()=>{stopped=true;worker?.terminate();worker=null});
  file.onchange=async()=>{
   const src=file.files[0];if(!src||stopped)return;
   file.disabled=true;panel.querySelector('.raw203')?.remove();panel.querySelector('.dates253')?.remove();panel.querySelector('.lines267')?.remove();
   status.textContent=T('Türkçe okuma modeli hazırlanıyor…','Loading Turkish model…');
   try{
    const canvas=await raster(src),t=await engine();if(stopped)return;
    worker=await t.createWorker('tur',1,{
     workerPath:root+'worker.min.js',workerBlobURL:false,corePath:root+'tesseract-core-lstm.wasm.js',langPath:root,
     logger:m=>{if(m.status==='recognizing text')status.textContent=T('Okunuyor ','Reading ')+Math.round(100*m.progress)+'%'}
    });
    if(stopped)return;
    await worker.setParameters({tessedit_pageseg_mode:'3'});
    let alternative;
    let {data}=await worker.recognize(canvas);
    if(stopped)return;
    if(years(data.text).length||data.confidence<68||data.text.trim().length<10||data.text.length>field.maxLength){
     const other=await raster(src,false);if(stopped)return;
     await worker.setParameters({tessedit_pageseg_mode:'6'});
     const retry=(await worker.recognize(other)).data;
     if(retry.text.trim().length>=6||years(retry.text).length){
      const score=o=>o.confidence-100*(o.text.match(/[^\p{L}\p{N}\s.,()’'-]/gu)||[]).length/o.text.length;
      if(!data.text.trim()||score(retry)>score(data)){alternative=data;data=retry}else alternative=retry
     }
    }
    if(stopped)return;
    const raw=data.text.trim().replace(/\n{3,}/g,'\n\n');
    if(!raw||data.confidence<25){status.textContent=T('Metin seçilemedi. Daha yakın ve aydınlık bir fotoğraf dene.','No clear text. Try a closer, brighter image.');return}
    const box=document.createElement('details'),label=document.createElement('summary'),full=document.createElement('p');
    box.className='raw203';label.textContent=T('Okunan metnin tamamı','Full transcription')+' · '+raw.length;
    full.textContent=raw;full.style.cssText='white-space:pre-wrap;overflow-wrap:anywhere;max-height:36dvh;overflow:auto;user-select:text';
    box.append(label,full);status.after(box);
    const contexts=[...new Map([raw,alternative?.text||''].flatMap(fields273).map(row=>[row.kind+'|'+row.line,row])).values()];
    if(contexts.length){
     const details=document.createElement('details'),caption=document.createElement('summary');
     caption.textContent=T('Künye adayları · fotoğrafla doğrula','Possible plaque details · verify in photo')+' · '+contexts.length;
     details.className='lines267';details.append(caption);
     const tags={date:T('Tarih','Date'),build:T('Yapım','Construction'),repair:T('Onarım','Restoration'),architect:T('Mimar','Architect')};
     for(const {kind,line:text} of contexts){
      const line=document.createElement('p');line.textContent=tags[kind]+' · '+text;details.append(line)
     }
     box.before(details)
    }
    if(alternative?.text.trim()&&alternative.text.trim()!==raw){
     const alt=full.cloneNode(false),heading=document.createElement('strong');
     heading.textContent=T('İkinci okuma · Rakamları karşılaştır','Alternate reading · Compare numbers');
     alt.textContent=alternative.text;box.append(heading,alt)
    }
    const insert=text=>{
     const value=[field.value,text].filter(Boolean).join('\n');
     field.value=value.slice(0,field.maxLength);field.dispatchEvent(new Event('input',{bubbles:true}));
     panel.querySelector('select').selectedIndex=2;
     status.textContent=(data.confidence<65?T('Düşük güven. ','Low confidence. '):'')+(value.length>field.maxLength?T('Öneri alanına yalnızca ilk bölüm sığdı. ','Only part fits in the suggestion. '):'')+T('Adı ve tarihleri fotoğrafla karşılaştır. Görsel eklenmedi.','Check names and dates against the photo. Image not attached.');
     field.scrollIntoView({block:'nearest'})
    };
    const texts=[raw,alternative?.text.trim()||''],dates=texts.map(years);
    if(texts[1]&&dates[0].join()!==dates[1].join()){
     status.textContent=T('Tarihler uyuşmuyor. Fotoğrafla karşılaştırıp bir okuma seç veya elle yaz.','Dates differ. Compare with the photo and choose a reading or type manually.');
     const choices=document.createElement('div');choices.className='dates253';
     box.open=true;
     dates.forEach((d,i)=>{
      const button=document.createElement('button');button.type='button';
      button.style.cssText='width:100%;min-height:44px;white-space:normal;overflow-wrap:anywhere;margin:3px 0';
      const fits=text=>field.value.length+(field.value?1:0)+text.length<=field.maxLength;
      const all=fits(texts[i]),part=all?texts[i]:texts[i].split('\n').filter(line=>years(line).length).join('\n');
      const title=all?(i?T('İkinci metni ekle','Insert alternate'):T('İlk metni ekle','Insert first')):(i+1)+T('. okuma · Tarih satırlarını ekle',' · Insert date lines');
      if(!part.trim())return;
      button.textContent=title+' · '+(d.length?d.join(', '):T('Tarih bulunamadı','No date found'));
      button.onclick=()=>{
       if(!fits(part)){status.textContent=T('Yeterli alan yok. Notu kısalt veya metinden bir bölüm kopyala.','Not enough space. Shorten the note or copy an excerpt.');return}
       choices.remove();box.open=false;insert(part)
      };
      choices.append(button)
     });
     box.before(choices);status.scrollIntoView({block:'nearest'})
    }else insert(raw)
   }catch(e){
    status.textContent=e.message==='format'?T('En fazla 16 MB JPEG, PNG veya WebP seç.','Choose a JPEG, PNG or WebP up to 16 MB.'):T('Okuma tamamlanamadı. Tekrar dene veya metni elle gir.','Reading failed. Retry or enter the text manually.')
   }finally{worker?.terminate();worker=null;file.value='';file.disabled=false}
  }
 }
 return {bind,years,lines267,fields273}
})();

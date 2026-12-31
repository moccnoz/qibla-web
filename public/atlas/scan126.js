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
 function bind(panel){
  const file=panel.querySelector('[data-file126]'),status=panel.querySelector('[data-scan126]'),field=panel.querySelector('textarea');
  let stopped=false,worker;
  panel.addEventListener('close',()=>{stopped=true;worker?.terminate();worker=null});
  file.onchange=async()=>{
   const src=file.files[0];if(!src||stopped)return;
   file.disabled=true;panel.querySelector('.raw203')?.remove();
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
    if(data.confidence<68||data.text.trim().length<10||data.text.length>field.maxLength){
     const other=await raster(src,false);if(stopped)return;
     await worker.setParameters({tessedit_pageseg_mode:'6'});
     const retry=(await worker.recognize(other)).data;
     if(retry.text.trim().length>=6){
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
    if(alternative?.text.trim()&&alternative.text.trim()!==raw){
     const alt=full.cloneNode(false),heading=document.createElement('strong');
     heading.textContent=T('İkinci okuma · Rakamları karşılaştır','Alternate reading · Compare numbers');
     alt.textContent=alternative.text;box.append(heading,alt)
    }
    const value=[field.value,raw].filter(Boolean).join('\n');
    field.value=value.slice(0,field.maxLength);field.dispatchEvent(new Event('input',{bubbles:true}));
    panel.querySelector('select').selectedIndex=2;
    status.textContent=(data.confidence<65?T('Düşük güven. ','Low confidence. '):'')+(value.length>field.maxLength?T('Öneri alanına yalnızca ilk bölüm sığdı. ','Only part fits in the suggestion. '):'')+T('Adı ve tarihleri fotoğrafla karşılaştır. Görsel eklenmedi.','Check names and dates against the photo. Image not attached.');
    field.scrollIntoView({block:'nearest'})
   }catch(e){
    status.textContent=e.message==='format'?T('En fazla 16 MB JPEG, PNG veya WebP seç.','Choose a JPEG, PNG or WebP up to 16 MB.'):T('Okuma tamamlanamadı. Tekrar dene veya metni elle gir.','Reading failed. Retry or enter the text manually.')
   }finally{worker?.terminate();worker=null;file.value='';file.disabled=false}
  }
 }
 return {bind}
})();

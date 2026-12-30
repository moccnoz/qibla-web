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
 async function raster(file){
  if(!/^image\/(?:jpeg|png|webp)$/.test(file.type)||file.size>16*1024*1024)throw Error('format');
  const img=new Image(),url=URL.createObjectURL(file);
  try{
   img.src=url;await img.decode();
   const scale=Math.min(2,1900/Math.max(img.naturalWidth,img.naturalHeight));
   const c=document.createElement('canvas');c.width=Math.round(scale*img.naturalWidth);c.height=Math.round(scale*img.naturalHeight);
   const ctx=c.getContext('2d');ctx.fillStyle='#fff';ctx.fillRect(0,0,c.width,c.height);
   ctx.filter='grayscale(1) contrast(135%)';ctx.drawImage(img,0,0,c.width,c.height);return c
  }finally{URL.revokeObjectURL(url)}
 }
 function bind(panel){
  const file=panel.querySelector('[data-file126]'),status=panel.querySelector('[data-scan126]'),field=panel.querySelector('textarea');
  let stopped=false,worker;
  panel.addEventListener('close',()=>{stopped=true;worker?.terminate();worker=null});
  file.onchange=async()=>{
   const src=file.files[0];if(!src||stopped)return;
   file.disabled=true;file.value='';
   status.textContent=T('Türkçe okuma modeli hazırlanıyor…','Loading Turkish model…');
   try{
    const canvas=await raster(src),t=await engine();if(stopped)return;
    worker=await t.createWorker('tur',1,{
     workerPath:root+'worker.min.js',workerBlobURL:false,corePath:root+'tesseract-core-lstm.wasm.js',langPath:root,
     logger:m=>{if(m.status==='recognizing text')status.textContent=T('Okunuyor ','Reading ')+Math.round(100*m.progress)+'%'}
    });
    if(stopped)return;
    const {data}=await worker.recognize(canvas);
    if(stopped)return;
    const raw=data.text.trim().replace(/\n{3,}/g,'\n\n');
    if(!raw||data.confidence<25){status.textContent=T('Metin seçilemedi. Daha yakın ve aydınlık bir fotoğraf dene.','No clear text. Try a closer, brighter image.');return}
    const value=[field.value,raw].filter(Boolean).join('\n');
    field.value=value.slice(0,field.maxLength);field.dispatchEvent(new Event('input',{bubbles:true}));
    panel.querySelector('select').selectedIndex=2;
    status.textContent=(value.length>field.maxLength?T('Metin kısaltıldı. ','Text shortened. '):'')+T('Adı ve tarihleri fotoğrafla karşılaştır. Görsel eklenmedi.','Check names and dates against the photo. Image not attached.');
    field.scrollIntoView({block:'nearest'})
   }catch(e){
    status.textContent=e.message==='format'?T('En fazla 16 MB JPEG, PNG veya WebP seç.','Choose a JPEG, PNG or WebP up to 16 MB.'):T('Okuma tamamlanamadı. Tekrar dene veya metni elle gir.','Reading failed. Retry or enter the text manually.')
   }finally{worker?.terminate();worker=null;file.disabled=false}
  }
 }
 return {bind}
})();

const Covers19=(()=>{
 const options=p=>typeof Selected67==='undefined'?p.photos||[]:Selected67.display(p);
 const select=(p,r)=>Framing19.pick(options(p),crops19,r);
 function apply(img,p,r){
  const picked=select(p,r);
  if(!picked)return;
  if(img.dataset.origin67!==picked.item.img&&img.getAttribute('src')!==picked.item.img)img.src=picked.item.img;
  img.style.objectPosition=(100*picked.x).toFixed(2)+'% '+(100*picked.y).toFixed(2)+'%'
 }
 const pending=new Map();
 async function inspectNew(file){
  if(!/^photos\/[\w.-]+\.(webp|jpe?g|png)$/i.test(file))return;
  const img=new Image();img.src=file;
  await img.decode();
  const canvas=document.createElement('canvas');canvas.width=canvas.height=96;
  const ctx=canvas.getContext('2d');
  ctx.drawImage(img,0,0,96,96);
  const bytes=ctx.getImageData(0,0,96,96).data;
  const rgb=bytes.filter((_,i)=>i%4!==3);
  crops19[file]=Framing19.inspect(rgb,img.naturalWidth,img.naturalHeight)
 }
 function prepare(p){
  const items=options(p).filter(o=>o.img&&!Object.hasOwn(crops19,o.img));
  if(!items.length||typeof Image==='undefined')return;
  Promise.all(items.map(({img})=>{
   if(!pending.has(img))pending.set(img,inspectNew(img).catch(()=>{}).finally(()=>{
    if(!Object.hasOwn(crops19,img))crops19[img]=null;
    pending.delete(img)
   }));
   return pending.get(img)
  })).then(()=>{if(cardOpen&&selectedPlace()===p)cardUI()})
 }
 function markup(p){
  prepare(p);
  const pick=select(p,small()?1:342/154);
  if(!pick)return diagram(p);
  if(pick.item.street68)return `<img class="facade19" src="${pick.item.img}" alt="${esc(pick.item.title)}"><span class="streetLabel68">${T('Sokak görüntüsü · aday','Street view · candidate')}</span>`;
  if(pick.item.local55||pick.item.contain66)return `<div class="frame55"><img referrerpolicy="no-referrer" aria-hidden="true" alt="" src="${esc(pick.item.img)}"><img class="facade19" referrerpolicy="no-referrer" src="${esc(pick.item.img)}" alt="${esc(p.n)}" decoding="async"></div>`;
  return `<img class="facade19" referrerpolicy="no-referrer" src="${esc(pick.item.img)}" style="object-position:${100*pick.x}% ${100*pick.y}%" alt="${esc(p.n)}" decoding="async">`
 }
 let watch=null;
 function update(){
  watch?.disconnect();
  const img=card.querySelector('.facade19'),p=selectedPlace();
  if(!img)return;
  const refresh=()=>{if(img.isConnected&&img.clientHeight&&img.clientWidth)apply(img,p,img.clientWidth/img.clientHeight)};
  img.onerror=()=>{if(!img.isConnected)return;
   const src=img.getAttribute('src');
   if(src?.startsWith('https://thumb.wikimedia.org/')){img.dataset.origin67=src;img.src=src.replace('thumb.wikimedia.org','upload.wikimedia.org');return}
   if(typeof Selected67!=='undefined')Selected67.failure(p,img.dataset.origin67||src);
   else (img.closest('.frame55')||img).outerHTML=diagram(p)};
  if(typeof ResizeObserver==='function'){watch=new ResizeObserver(refresh);watch.observe(img)}
  else requestAnimationFrame(refresh)
 }
 return {markup,update}
})();

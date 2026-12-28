const overlays9=(()=>{
 const pins=new Map(),names9=new Map(),icon=ic('mosque');
 let tick=0;
 function place(group,key,x,y,make){
  let n=group.get(key);
  if(!n){n=make();group.set(key,n);(group===pins?points:names).append(n)}
  n.tick9=tick;
  const pos=x.toFixed(2)+'px '+y.toFixed(2)+'px';
  if(n.pos9!==pos){n.style.translate=pos;n.pos9=pos}
  return n
 }
 function pin(i,p,x,y){
  const n=place(pins,i,x,y,()=>{
   const b=document.createElement('button');b.dataset.a='pick:'+i;b.innerHTML=icon;return b
  });
  const lang=typeof Locale52==='undefined'?'':Locale52.current;
  if(n.name9!==p.n||n.lang52!==lang){n.name9=p.n;n.lang52=lang;n.setAttribute('aria-label',lang?Locale52.label(p):p.n)}
  const cls=p.aux?'pin aux':valid(p)?'pin':'pin out';
  if(n.className!==cls)n.className=cls
 }
 function label(name,x,y,kind,angle){
  place(names9,name,x,y,()=>{
   const n=document.createElement('span');n.className='label '+kind;n.textContent=name;
   n.style.transform=`translate(-50%,-50%) rotate(${angle}deg)`;return n
  })
 }
 function sweep(){
  for(const pool of [pins,names9])for(const [id,n] of pool)if(n.tick9!==tick){n.remove();pool.delete(id)}
  tick++
 }
 return {pin,label,sweep}
})();
const memory9=new Map();
let bytes9=0,expire9,prior9=null,fade9,layer9='';
function trim9(){
 const limit=(small()?12:24)*1024**2;
 for(const [key,img] of memory9){
  if(bytes9<=limit&&Date.now()-img.used9<45000)break;
  bytes9-=img.size9;memory9.delete(key)
 }
}
function detach9(k,img){
 map14.detach(img);
 clearTimeout(img.wait5);clearTimeout(img.kick5);img.onload=img.onerror=null;img.remove();
 if(!img.complete||!img.naturalWidth||img.dataset.fail||memory9.has(k))return;
 img.used9=Date.now();img.size9=img.naturalWidth*img.naturalHeight*4;bytes9+=img.size9;
 memory9.set(k,img);trim9();clearTimeout(expire9);expire9=setTimeout(trim9,46000)
}
function oldLayer9(){
 clearTimeout(fade9);
 if(prior9)for(const [k,img] of prior9.tiles)detach9(k,img);
 prior9=null
}
function state9(){
 let failed=false,pending=false;
 for(const img of cache.values()){
  if(img.dataset.fail)failed=true;
  else if(img.style.opacity!=='1')pending=true
 }
 if(prior9&&!pending&&!failed){clearTimeout(fade9);fade9=setTimeout(oldLayer9,205)}
 if(retry5.hidden===failed)retry5.hidden=!failed;
 const txt=T('Kısmi harita · Yenile','Partial map · Retry');
 if(retry5.textContent!==txt)retry5.textContent=txt
}
function positionTile9(img){
 const [x,y,res]=img.geo9,w=S/res;
 const a=Math.round(screenX+(x-cx)*S),b=Math.round(screenY+(y-cy)*S);
 const width=Math.round(screenX+(x-cx)*S+w)-a,height=Math.round(screenY+(y-cy)*S+w)-b;
 if(img.a50!==a||img.b50!==b){
  img.style.transform=`translate3d(${a}px,${b}px,0)`;
  img.a50=a;img.b50=b
 }
 if(img.w9!==width){img.style.width=width+'px';img.w9=width}
 if(img.h9!==height){img.style.height=height+'px';img.h9=height}
}
// Use the parent grid at city scale on large viewports. Pick a stable level
// from screen geometry, independent of longitude and tile boundaries.
function level42(sat,scale,width,height){
 const z=Math.min(sat?18:14,Math.max(2,Math.round(14+Math.log2(scale/(sat?256:440)))));
 if(sat||z!==14||scale>=465)return z;
 const span=(Math.ceil(width/scale)+1)*(Math.ceil(height/scale)+1);
 return span>=12?13:z
}
let last50;
function releasePan65(){
 // Paint the final viewport first so that stale requests have already been removed.
 for(const img of [...cache.values()].filter(i=>i.dispatch65).sort((a,b)=>a.priority42-b.priority42)){
  clearTimeout(img.kick5);img.dispatch65()
 }
}
function tiles5(){
 if(!$('#esri5'))$('#attribution').insertAdjacentHTML('afterbegin','<span id="esri5">Esri World Imagery · </span>');
 const sat=featureState.satellite;
 if($('#esri5').hidden===sat)$('#esri5').hidden=!sat;
 const z=level42(sat,S,W,H);
 const local=!sat&&S>140&&cx-screenX/S>=0&&cx+screenX/S<=10&&cy-screenY/S>=-2&&cy+screenY/S<=8;
 const layer=local?(dark?'night':'atlas'):(sat?'sat':dark?'night-osm':'osm')+z;
 if(layer!==layer9){
  const loaded=new Map([...cache].filter(([,img])=>img.style.opacity==='1'));
  const keep=layer9.startsWith('sat')===sat&&(sat||layer9.startsWith('night')===dark);
  if(loaded.size||!keep){
   oldLayer9();
   if(keep&&loaded.size){
    prior9={tiles:loaded};
    fade9=setTimeout(oldLayer9,2200)
   }
  }
  for(const [k,img] of cache)if(!prior9?.tiles.has(k))detach9(k,img);
  cache.clear();layer9=layer
 }
 // A city jump must not leave a composited layer thousands of screens away.
 if(prior9){
  for(const [key,img] of prior9.tiles){
   const [x,y,n]=img.geo9;
   if(x>cx+screenX/S||x+1/n<cx-screenX/S||y>cy+screenY/S||y+1/n<cy-screenY/S){
    prior9.tiles.delete(key);detach9(key,img)
   }else positionTile9(img)
  }
  if(!prior9.tiles.size)oldLayer9()
 }
 const n=local?1:2**(z-14),w=S/n,ox=local?0:9506,oy=local?0:6138,startX=(cx+ox)*n,startY=(cy+oy)*n;
 // A marker or a decoded tile does not invalidate the fallback canvas.
 const view50=[cx,cy,S,W,H,screenX,screenY,layer,cache.size];
 if(cache.size&&last50&&view50.every((v,i)=>v===last50[i])){
  if(!local&&save5&&(background5.labels64!==layers.labels||background5.en64!==english||
    background5.land64!==land5.length||background5.cities64!==cities5.length))backup5();
  state9();return
 }
 clearTimeout(delay5);
 if(!local){
  if(!save5||background5.dark11!==dark||Math.abs(cx-background5.x9)*S>W/3||Math.abs(cy-background5.y9)*S>H/3||Math.abs(Math.log2(S/background5.s9))>.6)backup5();
  else{
   background5.style.transform=`translate(${(background5.x9-cx)*S}px,${(background5.y9-cy)*S}px) scale(${S/background5.s9})`;
   delay5=setTimeout(backup5,85)
  }
 }
 const live=new Set(),pending31=[];
 for(let x=Math.floor(startX-screenX/w);x<startX+screenX/w;x++)for(let y=Math.floor(startY-screenY/w);y<startY+screenY/w;y++){
  if(!local&&(y<0||y>=2**z||x<0||x>=2**z))continue;
  pending31.push([x,y,(x+.5-startX)**2+(y+.5-startY)**2])
 }
 // Dispatch the centre tile before the corners, including after rapid pans.
 pending31.sort((a,b)=>a[2]-b[2]);
 for(const [x,y] of pending31){
  const k=sat?'https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/'+z+'/'+y+'/'+x:local?layer+'/'+x+y+'.webp':`vector:${layer}/${x}/${y}`;
  live.add(k);let img=cache.get(k);
  if(!img){
   img=memory9.get(k)||prior9?.tiles.get(k);
   if(img){
    if(memory9.delete(k))bytes9-=img.size9;
    prior9?.tiles.delete(k)
   }else{
    img=new Image();img.alt='';img.decoding='async';img.draggable=false;img.className=sat?'osm5':'';img.style.opacity='0';
    img.fetchPriority=Math.abs(x+.5-startX)<1.25&&Math.abs(y+.5-startY)<1.25?'high':'auto';
    img.onload=()=>{map14.release(img);if(cache.get(k)!==img)return;img.style.opacity='1';delete img.dataset.fail;clearTimeout(img.wait5);state9();if(img.info14)queuePaint()};
    img.onerror=()=>{
     map14.release(img);if(cache.get(k)!==img)return;clearTimeout(img.wait5);
     if(!local&&!sat&&!img.retried31&&navigator.onLine!==false){
      img.retried31=true;
      img.kick5=setTimeout(()=>{if(cache.get(k)===img&&img.isConnected)map14.load(img,z,x,y)},350);
      return
     }
     img.dataset.fail='1';backup5();state9()
    };
    img.wait5=setTimeout(()=>{if(!img.job14&&img.style.opacity!=='1')img.onerror?.()},9000);
    if(local)img.src=k;
    else if(!sat&&map14.hot(z,x,y))map14.load(img,z,x,y);
    else{
     // On release, dispatch visible tiles without waiting for the drag debounce.
     const launch=()=>{
      img.dispatch65=null;
      if(cache.get(k)!==img||!img.isConnected)return;
      if(sat)img.src=k;else map14.load(img,z,x,y)
     };
     img.dispatch65=launch;
     img.kick5=setTimeout(launch,drag.size?img.fetchPriority==='high'?36:85:img.fetchPriority==='high'?0:20)
    }
   }
   img.geo9=[x/n-ox,y/n-oy,n];cache.set(k,img);grid.append(img)
  }
  img.priority42=(x+.5-startX)**2+(y+.5-startY)**2;
  positionTile9(img)
 }
 for(const [k,img] of cache)if(!live.has(k)){detach9(k,img);cache.delete(k)}
 view50[8]=cache.size;last50=view50;state9()
}
const cityGrid9=new Map();
function indexCities9(cities){
 cityGrid9.clear();
 cities.forEach((p,i)=>{
  const k=Math.floor(p.x/64)*1024+Math.floor(p.y/64);
  if(!cityGrid9.has(k))cityGrid9.set(k,[]);
  cityGrid9.get(k).push(i)
 })
}
function visibleCities9(x,y,w,h){
 if(!cityGrid9.size||w>870||h>870)return cities5;
 const rows=[];
 for(let i=Math.floor((x-w)/64);i<=Math.floor((x+w)/64);i++)for(let j=Math.floor((y-h)/64);j<=Math.floor((y+h)/64);j++){
  const bucket=cityGrid9.get(i*1024+j);if(bucket)rows.push(...bucket)
 }
 return rows.sort((a,b)=>a-b).map(i=>cities5[i])
}

// Offline worker and benchmark share every inference step. Input has no metadata or labels.
const Vision10=(()=>{
 const rad=Math.PI/180,round=x=>+x.toFixed(5);
 function frame(data,w,h){
  const n=w*h,c=data.length/n;
  if(![3,4].includes(c)||Math.min(w,h)<40||Math.max(w,h)>480)throw Error('frame');
  const g=new Float32Array(n),s=new Float32Array(n);
  for(let i=0,j=0;i<n;i++,j+=c){
   const r=data[j],b=data[j+2],a=data[j+1];
   g[i]=(.3*r+.58*a+.12*b);s[i]=Math.max(r,b,a)-Math.min(r,b,a)
  }
  // unsigned orientation histograms plus local grey/chroma levels
  function hog(x0,y0,width,height,nx,ny){
   const cells=Array.from({length:nx*ny},()=>new Float64Array(9)),arr=[];
   for(let y=2;y<h-2;y+=2){
    const v=Math.floor((y/h-y0)*ny/height);if(v<0||v>=ny)continue;
    for(let x=2;x<w-2;x+=2){
     const u=Math.floor((x/w-x0)*nx/width);if(u<0||u>=nx)continue;
     const k=y*w+x,t=cells[v*nx+u],a=g[k+2]-g[k-2],b=g[k+2*w]-g[k-2*w];
     const m=Math.min(95,Math.hypot(a,b)),j=(Math.round(Math.atan2(b,a)*6/Math.PI)+6)%6;
     t[j]+=m;t[6]+=g[k];t[7]+=s[k];t[8]++
    }
   }
   for(const a of cells){
    const n=a[8]||1,z=Math.hypot(...a.slice(0,6),n*5);
    for(let i=0;i<6;i++)arr.push(a[i]/z);
    arr.push((a[6]/n-120)/135,a[7]/n/95)
   }
   return [...arr.map(v=>v/Math.sqrt(nx*ny)),1]
  }
  function bilateral(x){
   const features=[];
   for(const y of [.12,.4,.68]){
    let error=0,n=0,bright=0;
    for(let i=Math.floor(y*h);i<(y+.26)*h;i+=3)for(let j=2;j<w*Math.min(.36,x,1-x);j+=3){
     const k=i*w+Math.round(x*w);
     error+=Math.abs(g[k-j]-g[k+j]);bright+=Math.min(g[k-j],g[k+j])>182?1:0;n++
    }
    features.push(error/n/60,bright/n*3)
   }
   return features
  }
  const front=[...hog(0,0,1,1,10,10),...bilateral(.5).map(a=>a*.3)];
  const floor=hog(0,.74,1,.26,9,5);
  for(const y of [.6,.78,.9]){
   let dx=0,dy=0,n=0;
   for(let i=Math.floor(y*h);i<(y+.09)*h-2;i+=2)for(let j=2;j<w-2;j+=2){
    const k=i*w+j;
    dx+=Math.abs(g[k-2]-g[k+2]);dy+=Math.abs(g[k-2*w]-g[k+2*w]);n++
   }
   floor.push(dx/n/80,dy/n/80,dy/(dx+dy+1)*.6)
  }
  return {w,h,g,s,front,floor,crop:x=>[...hog(x-.14,.28,.28,.69,5,8),...bilateral(x).map(a=>a*.25)]}
 }
 // Project signed gradients across scan lines, rewarding long, consistent support.
 function segments({w,h,g,s},vert){
  const W=vert?h:w,H=vert?w:h,d=vert?1:w,edge=new Float32Array(W*H),out=[];
  for(let y=2;y<H-2;y++)for(let x=2;x<W-2;x++){
   const k=vert?x*w+y:y*w+x;
   const a=g[k+d]+g[k+2*d]-g[k-d]-g[k-2*d],b=s[k+d]+s[k+2*d]-s[k-d]-s[k-2*d];
   edge[y*W+x]=Math.max(-1,Math.min(1,(Math.abs(a)>Math.abs(b)?a:b)/67))
  }
  const limit=vert?19:36;
  for(let deg=-limit;deg<=limit;deg++){
   const m=Math.tan(deg*rad),shift=new Int32Array(W);
   for(let x=0;x<W;x++)shift[x]=Math.round((x-W/2)*m);
   for(let y=Math.floor(H*(vert?.06:.53));y<H*(vert?.95:1);y++){
    let sum=0,mag=0,left=W,right=0;
    for(let x=2;x<W-2;x+=2){
     const j=y+shift[x];if(j<2||j>=H-2)continue;
     const v=edge[j*W+x];sum+=v;mag+=Math.abs(v);
     if(Math.abs(v)>.31){if(left===W)left=x;right=x}
    }
    const strength=(Math.abs(sum)*.82+mag*.18)*2/W;
    if(strength<.185||right-left<W*.32)continue;
    const a=y+shift[left],b=y+shift[right];
    out.push({deg,t:y/H,strength,line:(vert?[a/H,left/W,b/H,right/W]:[left/W,a/H,right/W,b/H]).map(round)})
   }
  }
  return out.sort((a,b)=>b.strength-a.strength)
 }
 function geometry(im){
  if(im.geo)return im.geo;
  const seg=segments(im,false),bands=[];
  for(const a of seg){
   if(a.t<.735||bands.some(b=>Math.abs(a.t-b.t)<.026))continue;
   bands.push(a);if(bands.length===10)break
  }
  const score=a=>a.strength*(.45+.55*(a.t-.735)/.265)*(1+.22*bands.filter(b=>b!==a&&Math.abs(b.deg-a.deg)<6).length);
  bands.sort((a,b)=>score(b)-score(a));
  const best=bands[0],rows=bands.filter(x=>Math.abs(x.deg-best.deg)<=13&&x.strength>=best.strength*.43).slice(0,3);
  const v=segments(im,true),left=v.find(x=>x.t<.38),right=v.find(x=>x.t>.62);
  const wall=seg.find(x=>x.t>.56&&x.t<Math.min(.89,...rows.map(r=>r.t))-.025&&Math.abs(x.deg)<25);
  im.floor.push(Math.min(4,rows.length)/12, ...[0,1,2].map(i=>(rows[i]?.strength||0)*.3));
  return im.geo={rows:rows.map(a=>a.line),refs:left&&right&&wall?[left.line,right.line,wall.line]:[],quality:best?.strength||0}
 }
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 function predict(im,model,geo=geometry(im)){
  const {rows,refs,quality}=geo;
  let x=null;
  if(dot(im.front,model.front)>-.1){
   let max=-Infinity;
   for(let i=2;i<=18;i++){
    const t=i/20,r=dot(im.crop(t),model.crop)-2*Math.abs(t-.5);
    if(r>max){max=r;x=t}
   }
  }
  // Require planar support in the foreground and reject very busy ceilings.
  const texture=im.floor.slice(-7,-4);
  const gate=dot(im.floor,model.floor);
  const ok=texture[0]<.22 && (gate>-.13 || gate>-.42&&texture[1]>1.35*texture[0]) && quality>.34 && rows.length>=2;
  return {x,rows:ok?rows:[],refs:(x!=null||ok)&&rows.length?refs:[]}
 }
 return {frame,predict,geometry,dot}
})();
if(typeof module==='object')module.exports=Vision10;
else if(typeof importScripts==='function'){
 importScripts('weights10.js');
 onmessage=({data:{pixels,width,height}})=>postMessage(Vision10.predict(Vision10.frame(pixels,width,height),weights10))
}

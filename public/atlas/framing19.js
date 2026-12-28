// Estimate the top of the main facade from sustained, broad edge support.
 // All coordinates refer to the untouched photograph. No derivative is saved.
 const Framing19=(()=>{
  const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
  function inspect(buf,width,height){
   const n=96;
   if(buf.length!==n*n*3||width<280||height<150)return null;
   const lum=Array.from({length:n*n},(_,i)=>.299*buf[i*3]+.587*buf[i*3+1]+.114*buf[i*3+2]);
   const coverage=[],weights=[];let detail=0,cx=0,bright=0;
   for(let y=1;y<n-1;y++){
    const bins=new Array(12).fill(0);
    for(let x=1;x<n-1;x++){
     const i=y*n+x,l=lum[i];
     if(l<9||l>249)bright++;
     const gradient=Math.max(Math.abs(lum[i+1]-lum[i-1]),Math.abs(lum[i+n]-lum[i-n]));
     if(gradient<18)continue;
     const mass=Math.min(gradient,65)*Math.sin(x/n*Math.PI)**.7;
     bins[x>>3]++;
     if(y<79){cx+=mass*x/n;detail+=mass}
    }
    coverage.push(bins.slice(2,10).filter(k=>k>=2).length/8);weights.push(bins[5]+bins[6])
   }
   if(detail<1600||bright>7610)return null;
   const edge=coverage.findIndex((v,i)=>v>=.25&&weights.slice(i,i+6).filter(k=>k>=3).length>=3&&coverage.slice(i,i+7).filter(k=>k>=.5).length>=4);
   const roof=edge<0||edge>69?null:(edge+1)/n;
   const focus=roof==null||roof<.15?.48:clamp(roof+.18,.38,.77);
   return {w:width,h:height,x:+clamp(cx/detail,.29,.71).toFixed(3),y:+focus.toFixed(3),roof,quality:Math.min(1,detail/65000)*(1-bright/8836)}
  }
  function fit(o,ratio){
   const aspect=o.w/o.h,visibleX=Math.min(1,ratio/aspect),visibleY=Math.min(1,aspect/ratio);
   const at=(anchor,len)=>len>.999?.5:clamp((anchor-len/2)/(1-len),0,1);
   const x=at(o.x,visibleX);
   let y=at(o.y,visibleY);
   if(o.roof>.15&&visibleY<.999)y=Math.min(y,clamp((o.roof-.18*visibleY)/(1-visibleY),0,1));
   return {x,y,score:Math.min(o.w*visibleX/680,o.h*visibleY/300,1)*.4+visibleX*visibleY*.25+.35*o.quality}
  }
  function pick(list,meta,ratio){
   return list.filter(item=>item.img&&meta[item.img]).map(item=>({item,...fit(meta[item.img],ratio)})).sort((a,b)=>b.score-a.score)[0]
  }
  return {fit,pick,inspect}
 })();
 if(typeof module==='object')module.exports=Framing19;

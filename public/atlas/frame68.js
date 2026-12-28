// Rectilinear view of an equirectangular image. Offsets are relative to building bearing.
const Frame68=(()=>{
 const rad=Math.PI/180;
 function project({data,width:w,height:h},a,{yaw,pitch,fov},W,H){
  const out=new Uint8ClampedArray(W*H*4),f=W/2/Math.tan(rad*fov/2),mid=.5+(a.h-a.az+yaw)/360;
  const cs=Math.cos(rad*pitch),sn=Math.sin(rad*pitch);
  for(let y=0;y<H;y++){
   const up=(H/2-y-.5)/f,v=sn+up*cs,z=cs-up*sn;
   for(let x=0;x<W;x++){
    const u=(x+.5-W/2)/f,lon=mid+Math.atan2(u,z)/(2*Math.PI);
    const i=Math.floor((lon-Math.floor(lon))*w),j=Math.floor((.5-Math.atan2(v,Math.sqrt(z*z+u*u))/Math.PI)*h);
    const k=(j*w+i)*4,t=(y*W+x)*4;
    out[t]=data[k];out[t+1]=data[k+1];out[t+2]=data[k+2];out[t+3]=255
   }
  }
  return out
 }
 function features(src,a,c){
  const w=64,h=32,b=project(src,a,c,w,h),out=[];
  for(const [x0,x1,y0,y1] of [[0,64,0,32],[12,52,6,26],[0,64,24,32]]){
   let light=0,green=0,sky=0,dark=0,dx=0,dy=0,sat=0,n=0;
   for(let y=y0+1;y<y1;y++)for(let x=x0+1;x<x1;x++){
    const i=4*(x+y*w),r=b[i],g=b[i+1],v=b[i+2];
    light+=g/255;green+=g>r*1.03&&g>v*1.1;sky+=v>r*1.18&&v>135;
    dark+=g<45;dx+=Math.abs(g-b[i-3])>25;dy+=Math.abs(g-b[i+1-w*4])>25;
    sat+=(Math.max(r,g,v)-Math.min(r,g,v))/255;n++
   }
   out.push(...[light,green,sky,dark,dx,dy,sat].map(x=>x/n))
  }
  return [...out,Math.abs(c.yaw)/10,Math.abs(c.pitch-16)/9,Math.abs(c.fov-a.span-16)/27]
 }
 function options(a){
  const choices=[];
  for(const yaw of [0,-9,9])for(const pitch of [7,16,25])for(const fov of new Set([12,26].map(x=>Math.min(113,Math.max(65,a.span+x)))))
   if(fov>=a.span+Math.abs(yaw))choices.push({yaw,pitch,fov});
  return choices
 }
 function best(src,a,model){
  if(!(a.span>=12&&a.span<=106&&Number.isFinite(a.az)&&Number.isFinite(a.h))||Math.abs(src.width/src.height-2)>.04)return;
  return options(a).map(c=>{
   const score=features(src,a,c).reduce((v,x,i)=>v+(x-model.mean[i])*model.w[i],model.bias);
   return {...c,score}
  }).sort((x,y)=>y.score-x.score)[0]
 }
 return {project,features,options,best}
})();
if(typeof module==='object')module.exports=Frame68;

// Small multi-class appearance detector. Never use file names, dates or map bearings as inputs.
const Structure11=(()=>{
 const types=['m','b','w','c','d'],clamp=(x,l,h)=>Math.min(h,Math.max(l,x));
 function grid({w,h,g,s}){
  const stride=w+1,planes=Array.from({length:6},()=>new Float64Array(stride*(h+1)));
  for(let j=0;j<h;j++){
   const acc=new Float64Array(6);
   for(let i=0;i<w;i++){
    const k=j*w+i,a=i>=2&&i<w-2?g[k+2]-g[k-2]:0,b=j>=2&&j<h-2?g[k+w*2]-g[k-w*2]:0;
    const q=(j+1)*stride+i+1,ax=Math.abs(a),ay=Math.abs(b);
    acc[0]+=g[k];acc[1]+=s[k];acc[2]+=Math.min(95,ax);acc[3]+=Math.min(95,ay);
    acc[4]+=Math.min(ax,ay,70)*(a*b<0?-1:1);acc[5]+=g[k]>186?1:0;
    for(let z=0;z<6;z++)planes[z][q]=planes[z][q-stride]+acc[z]
   }
  }
  function cell(x,y,X,Y){
   const l=clamp(Math.round(x*w),0,w-1),t=clamp(Math.round(y*h),0,h-1),r=clamp(Math.round(X*w),l+1,w),b=clamp(Math.round(Y*h),t+1,h);
   return planes.map(p=>(p[b*stride+r]-p[t*stride+r]-p[b*stride+l]+p[t*stride+l])/((b-t)*(r-l)))
  }
  return ([x,y,width,bottom])=>{
   const height=bottom-y,left=x-width/2,top=cell(left,y,left+width,bottom),feat=[];
   const mean=top[0],edge=top[2]+top[3]+10;
   for(let j=0;j<4;j++)for(let i=-1;i<=3;i++){
    const a=cell(left+i*width/3,y+j*height/4,left+(i+1)*width/3,y+(j+1)*height/4);
    feat.push((a[0]-mean)/70,(a[1]-top[1])/65,a[2]/edge,a[3]/edge,a[4]*3/edge,a[5])
   }
   const ratio=width*w/(height*h);
   feat.push(mean/100,top[1]/55,edge/40,top[5]*3,Math.log(ratio),width*2,height*2,bottom*2,1);
   return feat
  }
 }
 function windows(im,patch=grid(im)){
  const all=[];
  for(const [h,q] of [[.22,.4],[.34,.41],[.47,.5],[.64,.51],[.78,.55],[.48,.26],[.5,.8]]){
   const width=Math.min(.8,h*q*im.h/im.w);
   if(width*im.w<12)continue;
   for(const b of [.62,.74,.84,.93,.99]){
    if(b<h)continue;
    for(let i=1;i<20;i++){
     const x=i/20;
     if(x<width*.4||1-x<width*.4)continue;
     const box=[x,b-h,width,b].map(v=>+v.toFixed(4));
     all.push({box,feat:patch(box)})
    }
   }
  }
  return all
 }
 function reflect(v){
  const a=v.slice();
  for(let y=0;y<4;y++)for(let i=0;i<5;i++)for(let j=0;j<6;j++)
   a[(y*5+i)*6+j]=(j===4?-1:1)*v[(y*5+4-i)*6+j];
  return a
 }
 function symmetry({w,h,g},x){
  const center=Math.round(x*w);
  let total=0,match=0,l=0,r=0,n=0;
  for(let y=Math.floor(h*.44);y<h*.94;y+=3)for(let d=3;d<Math.min(center,w-center,w*.29)-2;d+=2){
   const k=y*w+center,a=g[k-d],b=g[k+d];
   total+=Math.abs(a-b);match+=Math.abs(a-100)+Math.abs(b-100);
   l+=Math.abs(g[k-d+2]-g[k-d-2]);r+=Math.abs(g[k+d+2]-g[k+d-2]);n++
  }
  return Math.min(1,Math.min(l,r)/(n*11+1))*(1-total/(match+1))
 }
 // Paired light openings flanking a darker, recessed centre.
 function flanks({w,h,g},x){
  const k=Math.round(x*w);
  let best=0;
  for(const f of [.44,.55,.65,.72,.8]){
   const p=new Float64Array(w);let n=0;
   for(let y=Math.round(f*h);y<(f+.14)*h;y+=2){
    for(let i=0;i<w;i++)p[i]+=g[y*w+i];n++
   }
   const sum=[0];for(let i=0;i<w;i++)sum.push(sum[i]+p[i]/n);
   const mean=(a,d)=>(sum[a+d]-sum[a-d])/(2*d);
   for(let d=Math.max(6,Math.round(.065*w));d<Math.min(k,w-k,w*.4)/1.3;d+=2){
    const u=Math.max(2,Math.round(d*.21)),left=mean(k-d,u),right=mean(k+d,u),c=mean(k,2*u);
    const v=Math.min(left,right);
    best=Math.max(best,(v-c)/115*Math.min(1,v/160))
   }
  }
  return Math.min(1,best)
 }
 function context({w,h,g}){
  const values=[];
  for(const [l,r] of [[.07,.93],[.28,.72]])for(const [t,b] of [[.3,.68],[.62,.91],[.83,.99]]){
   let vx=0,vy=0,n=0,light=0,mirror=0,bright=0;
   for(let y=Math.round(t*h);y<Math.min(h-2,b*h);y+=3)for(let x=Math.round(w*l);x<w*r-2;x+=3){
    const k=y*w+x;
    vx+=Math.min(60,Math.abs(g[k-2]-g[k+2]));vy+=Math.min(60,Math.abs(g[k-2*w]-g[k+2*w]));
    mirror+=Math.abs(g[k]-g[y*w+w-1-x]);light+=g[k];bright+=g[k]>195?1:0;n++
   }
   values.push(vx/n/35,vy/n/35,vx/(vx+vy+1),light/n/200,mirror/n/100,bright/n)
  }
  return [...values,...[.3,.4,.5,.6,.7].map(x=>symmetry({w,h,g},x)),1]
 }
 // Diagonal handrail next to the niche. A long, consistently oriented edge
 // is a separate cue for the pulpit. It never supplies a wall or a bearing.
 function rail({w,h,g},x){
  let best=null;
  const step=Math.max(2,Math.floor(h/135)),len=Math.floor(h*.3/step);
  if(len<10)return null;
  for(let slope=.38;slope<=1.18;slope+=.04)for(let t=Math.floor(.18*h);t<h*.49;t+=step*3){
   for(let left=Math.round(w*(x+.045));left+len*step*slope<w-4;left+=2){
    let sum=0,used=0;
    for(let j=0;j<len;j++){
     const i=(t+j*step)*w+Math.round(left+slope*step*j);
     const a=g[i+2]-g[i-2],b=g[i+2*w]-g[i-2*w];
     if(a*b>=0||Math.abs(a*slope+b)>Math.abs(a)*.7)continue;
     used++;sum+=Math.max(-1,Math.min(1,(a-b)/60))
    }
    const score=Math.abs(sum)/len;
    if(used/len<.62||score<.46||score<=(best?.score||0))continue;
    const width=len*step*slope/w;
    best={type:'b',box:[left/w+width*.5,t/h,width,(t+len*step)/h].map(a=>+a.toFixed(4)),score:+score.toFixed(3)}
   }
  }
  return best
 }
 function infer(im,base,model,features=windows(im)){
  const lights=Array.from({length:21},(_,i)=>flanks(im,i/20));
  const best={},sym=Array.from({length:21},(_,i)=>symmetry(im,i/20));
  for(const {box,feat} of features){
   const [x,y,w,b]=box;
   const logits=model.object.map(weights=>{
    let z=0;for(let i=0;i<feat.length;i++)z+=feat[i]*weights[i];
    return z
   });
   for(let i=0;i<types.length;i++){
    const type=types[i];if(type==='m'&&b<.73)continue;
    let other=0;for(let k=0;k<types.length;k++)if(k!==i)other=Math.max(other,logits[k]);
    let score=logits[i]-.4*other;
    if(type==='m')score+=.36*(base.x==null?0:1-Math.min(1,Math.abs(x-base.x)*6))+.14*lights[Math.round(x*20)]-.84*Math.abs(x-.5)+.22*(sym[Math.round(x*20)]-.46);
    if(!best[type]||best[type].score<score)best[type]={box,score:+score.toFixed(4)}
   }
  }
  let scene=0;for(let i=0;i<im.front.length;i++)scene+=im.front[i]*model.scene[i];
  const view=context(im),layout=view.reduce((s,v,i)=>s+model.layout[i]*v,0);
  const candidate=best.m,mid=candidate?.box[0],p=Math.round(mid*20);
  const agrees=base.x!=null&&Math.abs(mid-base.x)<=.11;
  const framing=lights[p]||0;
  const paired=framing>.45&&Math.abs(mid-.5)<.12&&view[8]>.46;
  const floor=base.rows.length&&view[14]<.415&&view[2]>.49;
  // Emphasise corroboration across image scales over the largest single patch score.
  const rank=(candidate?.score??-2)+.08*scene+.04*layout+.35*framing+(floor?.26:0);
  const upright=view[2]>=.49&&view[8]>=.49&&Math.abs(mid-.5)<.13;
  const x=(agrees&&(floor||upright||framing>.55)||paired||floor&&Math.abs(mid-.5)<.13)&&rank>=.63?mid:null;
  const handrail=x!=null?rail(im,x):null;
  if(handrail)best.b=handrail;
  const features11=Object.entries(best).filter(([k,a])=>k==='m'?x!=null:(k==='b'&&handrail)||a.score>(k==='w'?.66:.60)).map(([type,a])=>({type,...a}));
  return {...base,x,features11,rank:+rank.toFixed(3)}
 }
 return {grid,windows,infer,types,reflect,context}
})();
if(typeof module==='object')module.exports=Structure11;

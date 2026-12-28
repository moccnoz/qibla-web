const Probe27=(()=>{
 function evidence(z,scene,niche){
  if(z.length!==577*384||scene.w.length!==1152||niche.w.length!==384)throw Error('scene dimensions');
  const a=new Float32Array(576);
  let indoor=scene.b;
  for(let i=0;i<576;i++){
   const off=(i+1)*384,band=Math.floor(i/192)*384;
   let n=0,l=0,s=0;
   for(let j=0;j<384;j++){
    const value=z[off+j];
    n+=value*value;l+=niche.w[j]*value;s+=scene.w[band+j]*value
   }
   n=Math.sqrt(n);indoor+=s/(n*192);a[i]=l/n+niche.b
  }
  if(!Number.isFinite(indoor))throw Error('scene input');
  let best=-Infinity,x,y;
  for(let i=24;i<552;i++){
   const score=(a[i-24]+2*a[i]+a[i+24])/4;
   if(score>best){x=i%24;y=i/24|0;best=score}
  }
  // Estimate vertical coherence and horizontal extent without assuming a central niche.
  let size=0,height=0,width=0;
  const cols=new Set();
  for(let j=0;j<24;j++){
   let good=false;
   for(let k=0;k<24;k++)if(a[j*24+k]>.65&&Math.abs(k-x)<=6){
    size++;if(Math.abs(k-x)<=1)good=true;
    if(Math.abs(j-y)<=2)cols.add(k)
   }
   if(good)height++
  }
  width=cols.size;
  return {indoor:+indoor.toFixed(3),x:(x+.5)/24,y:(y+.5)/24,local:+best.toFixed(4),size,height,width}
 }
 function decide(q,[x,y,s],m,e){
  const base={...q,action27:'stable',prior27:q.x,scene27:e.indoor,spatial27:m.x,broad27:e.local>=.85&&e.size>=40&&e.height>=9&&e.width>=6};
  if(q.x!=null||e.indoor<1||q.action25==='door'||Math.abs(e.x-m.x)>.1||Math.abs(e.x-x)>.1)return base;
  let action;
  if(q.method17==='sky'){
   // Require affirmative interior, local, spatial and contextual evidence to undo the old sky veto.
   if(e.indoor>=2&&s>=3&&q.context16>=2&&e.local>=.8&&m.score>=2&&Math.abs(y-m.y)<.15)action='ceiling'
  }else if(e.local>=.82&&e.height>=8&&e.size>=38&&e.width>=5&&m.score>=.55&&
    (s>=1.8||q.context16>=1.8)&&e.y>.20&&e.y<.83)action='extent';
  if(!action)return base;
  return {...base,action27:action,x:+((e.x+x+m.x)/3).toFixed(5),peakY:e.y,reviewX:null}
 }
 function transfer(q,p){
  if(!p||q.x!=null||q.scene27<1.5||q.action25==='door'||q.method17==='sky'||
     (q.score23<.3&&!(q.broad27&&p.matches>=25&&p.support>=6&&p.residual<.028))||
     p.matches<15||p.residual>.033||p.support<3||p.spread<.1||p.conflict||
     ![p.x,p.y].every(x=>Number.isFinite(x)&&x>.04&&x<.96)||
     Math.abs(p.x-q.spatial27)>.105||Math.abs(p.y-q.peakY)>.21)return q;
  return {...q,action27:'pair',x:+((p.x+q.spatial27)/2).toFixed(5),peakY:p.y,reviewX:null,
   support27:{hash:p.hash,matches:p.matches,residual:p.residual}}
 }
 return {evidence,decide,transfer}
})();
if(typeof module==='object')module.exports=Probe27;

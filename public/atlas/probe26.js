const Probe26=(()=>{
 function peak(tokens,head){
  if(tokens.length!==577*384||head.w.length!==384)throw Error('shape');
  const scores=new Float64Array(576);
  for(let i=0;i<576;i++){
   let n=0,s=0;
   for(let k=0;k<384;k++){
    const a=tokens[(i+1)*384+k];n+=a*a;s+=head.w[k]*a
   }
   scores[i]=s/Math.sqrt(n)+head.b;
   if(!Number.isFinite(scores[i]))throw Error('invalid token')
  }
  let best=-Infinity,index;
  for(let i=24;i<552;i++){
   const s=(scores[i-24]+2*scores[i]+scores[i+24])/4;
   if(s>best){best=s;index=i}
  }
  return {x:(index%24+.5)/24,y:((index/24|0)+.5)/24,s:+best.toFixed(4)}
 }
 function assess(q,[x,y,s],spatial,z,head){
  const base={...q,prior26:q.x,action26:'stable'};
  if(q.x!=null||q.method17==='sky'||q.action25==='door')return base;
  const a=peak(z,head),{x:u,score}=spatial;
  const agree=Math.abs(a.x-x)<.09&&Math.abs(a.x-u)<.1&&a.y>.24&&a.y<.86;
  if(agree&&score>=.3&&s>=1.25){
   const close=s>=3&&q.context16>=4&&a.s>=.7||a.s>=.9&&s>=2&&q.context16>=1&&Math.abs(a.y-y)<.08;
   const small=score>=3&&a.s>=.75&&q.lines.length&&q.features25.some(f=>f.type==='b'&&f.box[0]>x);
   if(close||small)return {...base,x:+((a.x+x+u)/3).toFixed(5),reviewX:null,action26:close?'close':'small'}
  }
  return base
 }
 function boxes(q,[x,y,s],spatial){
  if(q.x!=null||q.method17==='sky'||q.action25==='door'||s<1||spatial.score<1.5||y<=.35||y>=.8)return [];
  const top=Math.min(.52,y-.2);
  return [[0,top,.38,.48],[.62,top,.38,.48]]
 }
 function measure(z,[x,y,w,h],[A,B,C],[a,b,c,d]){
  const p=A.locate(z,{...a,threshold:-Infinity}),context=B.measure(z,b,p,[]).context;
  const m=C.measure(z,c,b.carpet),l=peak(z,d);
  if(p[2]<3||context<2.5||m.score<2||l.s<.75||p[0]<.1||p[0]>.9||p[1]<.15||p[1]>.85)return null;
  if([m,l].some(o=>Math.abs(o.x-p[0])>.085||Math.abs(o.y-p[1])>.15))return null;
  return {x:+(x+w*(p[0]+m.x+l.x)/3).toFixed(5),peakY:+(y+h*p[1]).toFixed(5)}
 }
 function resolve(q,candidates){
  const hits=candidates.filter(Boolean);
  return q.x==null&&candidates.length===2&&hits.length===1?{...q,...hits[0],action26:'side',reviewX:null}:q
 }
 return {peak,assess,boxes,measure,resolve}
})();
if(typeof module==='object')module.exports=Probe26;

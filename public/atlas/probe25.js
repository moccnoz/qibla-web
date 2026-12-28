// Dense six-way token classifier. Class scores are margins, not calibrated probabilities.
const Probe25=(()=>{
 const round=x=>+x.toFixed(5);
 function detect(z,head){
  if(z.length!==577*384||head.types.join(',')!=='bg,m,b,w,c,d'||head.w.length!==6||head.b.length!==6||head.w.some(a=>a.length!==384))throw Error('class shape');
  const labels=new Uint8Array(576),values=new Float32Array(576),parts=[];
  for(let i=0;i<576;i++){
   const base=(i+1)*384;
   let norm=0;for(let d=0;d<384;d++)norm+=z[base+d]**2;
   if(!Number.isFinite(norm)||!norm)throw Error('class token');
   norm=Math.sqrt(norm);
   let best=-Infinity,next=-Infinity;
   for(let c=0;c<6;c++){
    const w=head.w[c];let score=0;
    for(let d=0;d<384;d++)score+=w[d]*z[base+d];
    score=score/norm+head.b[c];
    if(score>best){next=best;best=score;labels[i]=c}
    else if(score>next)next=score
   }
   values[i]=best-next
  }
  for(let i=0;i<576;i++){
   const c=labels[i];if(!c)continue;
   const pixels=[i];labels[i]=0;
   let left=24,right=0,top=24,base=0,sum=0,peak=0;
   for(const p of pixels){
    const x=p%24,y=p/24|0;
    left=Math.min(x,left);right=Math.max(x+1,right);top=Math.min(y,top);base=Math.max(y+1,base);
    sum+=values[p];peak=Math.max(peak,values[p]);
    for(const t of [p-24,p+24,x?p-1:-1,x<23?p+1:-1])if(labels[t]===c){pixels.push(t);labels[t]=0}
   }
   if(pixels.length<2)continue;
   const box=[(left+right)/48,top/24,(right-left)/24,base/24].map(round);
   parts.push({type:head.types[c],box,n:pixels.length,score:round(sum/pixels.length),peak:round(peak)})
  }
  const rank=p=>p.score*Math.log1p(p.n);
  return parts.sort((a,b)=>rank(b)-rank(a))
 }
 function refine(q,peak,spatial,light,parts){
  const [a,y,s]=peak,{x:u,y:v,score}=spatial;
  const near=(p,x,d)=>Math.abs(p.box[0]-x)<=d;
  const has=(type,n,x,d)=>parts.some(p=>p.type===type&&p.n>=n&&near(p,x,d));
  const features25=parts.filter(p=>p.n>=5&&p.peak>=2&&p.score>=.65&&p.type!=='m')
    .filter((p,i,list)=>list.slice(0,i).filter(o=>o.type===p.type).length<(p.type==='w'?2:1)).slice(0,5);
  let action25='stable',x=q.x,reviewX=q.reviewX;
  if(x!=null&&score<1.5&&!q.lines.length&&has('d',6,x,.1)&&!has('m',5,x,.08)){
   action25='door';reviewX=x;x=null
  }else if(x==null&&q.action23!=='hold'&&q.method17!=='sky'&&light.sky<.8&&v>.2&&v<.9&&s>=-1&&!has('d',5,u,.20)){
   const same=Math.abs(a-u)<=.08&&Math.abs(y-v)<=.09;
   const small=has('m',3,u,.06)&&parts.some(p=>p.type==='m'&&near(p,u,.06)&&p.n<=14&&p.peak>1.5);
   const major=parts.some(p=>p.type==='m'&&p.n>=18&&near(p,u,.065)&&p.peak>=2&&p.box[2]>.18);
   const distant=q.context16>=1.5&&q.lines.length&&has('w',5,u,.32);
   if(same&&(score>=5||score>=3&&distant||score>=2.9&&small&&!has('b',50,u,.3))){
    action25='aligned';x=round((a+u)/2)
   }else if(major&&score>=4&&Math.abs(a-u)<=.09&&q.context16>0){
    action25='arch';x=round((a+u)/2)
   }else if(score>=1.5&&s>=2&&has('b',30,u,.2)&&parts.filter(p=>p.type==='w'&&p.n>=14).length>=2){
    const niche=parts.find(p=>p.type==='m'&&p.peak>=2&&p.n>=6&&p.box[3]>.6&&near(p,a,.16));
    if(niche){x=niche.box[0];action25='flanked'}
   }
   if(x!=null)reviewX=null
  }
  return {...q,x,reviewX,action25,features25}
 }
 // Projective strip between two measured image lines, with a common horizontal vanishing point.
 function strip(lines){
  const pair=lines?.slice(0,2);
  if(pair?.length!==2||!pair.every(l=>l.length===4&&l.every(x=>Number.isFinite(x)&&x>=0&&x<=1)&&Math.abs(l[2]-l[0])>.1))return null;
  const at=([x,y,u,v],t)=>y+(t-x)*(v-y)/(u-x);
  const L=Math.max(...pair.map(l=>Math.min(l[0],l[2]))),R=Math.min(...pair.map(l=>Math.max(l[0],l[2])));
  if(R-L<.32)return null;
  const [a,b]=pair.sort((a,b)=>at(a,L)-at(b,L));
  const d0=at(b,L)-at(a,L),d1=at(b,R)-at(a,R);
  if(Math.min(d0,d1)<.02||Math.max(d0/d1,d1/d0)>5)return null;
  return {L,R,d0,d1,point:(u,v)=>{
   const t=u*d0/((1-u)*d1+u*d0),x=L+t*(R-L);
   return [x,(1-v)*at(a,x)+v*at(b,x)]
  }}
 }
 return {detect,refine,strip}
})();
if(typeof module==='object')module.exports=Probe25;

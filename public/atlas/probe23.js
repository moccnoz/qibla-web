// Score each spatial token at three heights and on a 5x5 local neighbourhood.
 const Probe23=(()=>{
  const clamp=n=>Math.min(23,Math.max(0,n));
  function measure(tokens,head,carpet){
   if(tokens.length!==577*384||head.w.length!==1536||carpet.w.length!==384)throw Error('feature shape');
   const values=new Float64Array(576*4),floor=new Float64Array(576);
   for(let i=0;i<576;i++){
    let len=0;
    for(let j=0;j<384;j++){
     const f=tokens[(i+1)*384+j];len+=f*f;
     for(let k=0;k<4;k++)values[4*i+k]+=f*head.w[k*384+j];
     floor[i]+=f*carpet.w[j]
    }
    len=Math.sqrt(len);if(!len||!Number.isFinite(len))throw Error('invalid token');
    for(let k=0;k<4;k++)values[4*i+k]/=len;
    floor[i]=carpet.b+floor[i]/len
   }
   const avg=(x,y,k)=>{
    let sum=0;
    for(let u=x-2;u<=x+2;u++)for(let v=y-2;v<=y+2;v++)sum+=values[(clamp(v)*24+clamp(u))*4+k];
    return sum/25
   };
   const m=new Float64Array(576);
   for(let i=0;i<576;i++){
    const x=i%24,y=Math.floor(i/24);
    m[i]=head.b+values[4*i]+avg(x,y,1)+avg(x,clamp(y+4),2)+avg(x,clamp(y-4),3)
   }
   let best=-Infinity,ix=0;
   for(let i=0;i<576;i++){
    const s=.5*m[i]+.25*m[i<24?i:i-24]+.25*m[i>=552?i:i+24];
    if(s>best){best=s;ix=i}
   }
   return {x:(ix%24+.5)/24,y:(Math.floor(ix/24)+.5)/24,score:+best.toFixed(3),floor}
  }
 function recovery(pixels,floor){
  if(!pixels||![336*336*3,336*336*4].includes(pixels.length))return [];
  const stride=pixels.length/(336*336),grey=new Float32Array(336*336),lines=[];
  let strong=0;
  for(let i=312;i<576;i++)if(floor[i]>2)strong++;
  if(strong<24)return [];
  for(let i=0;i<grey.length;i++)grey[i]=pixels[i*stride]*.299+pixels[i*stride+1]*.587+pixels[i*stride+2]*.114;
  for(let tilt=-60;tilt<=60;tilt+=2)for(let y=193;y<332;y+=2){
   let positive=0,negative=0,hit=0,first=336,last=0;
   for(let x=7;x<331;x+=5){
    const v=Math.round(y+tilt*(x/336-.5));
    if(v<5||v>330||floor[Math.floor(v/14)*24+Math.floor(x/14)]<1.25)continue;
    const i=v*336+x;
    const contrast=(grey[i+672]+grey[i+1008]-grey[i-672]-grey[i-1008])/2;
    positive+=Math.min(1,Math.max(0,contrast/23));negative+=Math.min(1,Math.max(0,-contrast/23));
    hit++;first=Math.min(first,x);last=x
   }
   const score=Math.max(positive,negative)-.4*Math.min(positive,negative);
   if(hit>=31&&score>17&&score>hit*.37)lines.push({tilt,y,score,first,last})
  }
  lines.sort((a,b)=>b.score-a.score);
  for(const a of lines){
   const found=lines.find(b=>Math.abs(b.tilt-a.tilt)<=12&&Math.abs(a.y-b.y)>=12&&Math.abs(a.y-b.y)<=90&&Math.abs(a.y-b.y)>Math.abs(a.tilt-b.tilt)*.6);
   if(found)return [a,found].map(o=>[o.first,o.last].flatMap(x=>[x/336,(o.y+o.tilt*(x/336-.5))/336]).map(f=>+f.toFixed(5)))
  }
  return []
 }
 function decide(q,peak,pixels,rows,light){
  let {x,reviewX}=q,action='stable';
  const agree=x==null||Math.abs(x-peak.x)<.13;
  if(x!=null&&(peak.score<.8||!agree)){
   action='hold';reviewX=x;x=null
  }else if(x==null&&q.reviewX==null&&(light?.sky??0)<.8&&q.method17!=='sky'&&peak.score>=1.5&&q.context16>=2.25&&q.score15>=1.5&&Math.abs(peak.y-q.peakY)<.2){
   action='recover';x=+peak.x.toFixed(5);reviewX=null
  }
  const original=q.lines??rows.filter((_,i)=>q.keep[i]);
  const more=original.length||light?.sky>=.8?[]:recovery(pixels,peak.floor);
  const lines=original;
  return {...q,action23:action,score23:peak.score,x,reviewX,rows23:more.length>0,suggestions23:more,lines}
 }
 return {measure,recovery,decide}
 })();
 if(typeof module==='object')module.exports=Probe23;

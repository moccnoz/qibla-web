// Additional tests for low, narrow sections of floor. Does not estimate geographic bearing.
const Rows13=(()=>{
 const deg=180/Math.PI;
 function strip({w,h,g,s},a,b){
  let x=0,y=0,sat=0,glare=0,shadow=0,n=0;
  for(let j=Math.max(1,Math.floor(a*h));j<Math.min(h-1,Math.floor(b*h));j++){
   for(let i=2;i<w-2;i+=2){
    const k=j*w+i;
    x+=Math.abs(g[k+1]-g[k-1]);y+=Math.abs(g[k+w]-g[k-w]);sat+=s[k];
    glare+=+(g[k]>175);shadow+=+(g[k]<45);n++
   }
  }
  n=n||1;
  return {x:x/n,y:y/n,sat:sat/n,glare:glare/n,shadow:shadow/n,ratio:y/(x+n)}
 }
 // Test short sections independently: a column or worshipper can occlude the middle.
 function support({w,h,g,s},line){
  const [x,y,u,v]=line,m=(v-y)/(u-x),base=y+m*(.5-x);
  const slope=Math.atan(m*h/w)*deg;
  let peak=0,span=0;
  for(const radius of [1,2,4]){
   for(let offset=-2;offset<=2;offset++){
    const blocks=new Float32Array(12),color=new Float32Array(12);
    for(let i=1;i<w-1;i++){
     const j=Math.round((base+(i/w-.5)*m)*h)+offset;
     if(j<radius||j+radius>=h)continue;
     const k=j*w+i,t=Math.floor(i*12/w),d=radius*w;
     blocks[t]+=Math.max(-45,Math.min(45,g[k+d]-g[k-d]));
     color[t]+=Math.max(-45,Math.min(45,s[k+d]-s[k-d]))
    }
    let best=0,num=0;
    for(const p of [blocks,color])for(const sign of [-1,1]){
     let sum=0,count=0;
     for(const t of p){
      const z=t*sign*12/w;
      sum+=Math.min(1,Math.max(0,z/20));if(z>7)count++
     }
     if(sum>best){best=sum;num=count}
    }
    if(best>peak){peak=best;span=num}
   }
  }
  return {line,base,slope,peak:peak/12,span}
 }
 function analyse(im,geo){
  const fg=strip(im,.955,1),mid=strip(im,.74,.9);
  const bands=geo.rows.map(l=>support(im,l));
  return {fg,mid,bands}
 }
 function refine(im,base,geo,gate,view=analyse(im,geo)){
  const {fg,mid,bands}=view;
  const first=bands[0],rhythm=bands.filter(b=>Math.abs(b.slope-first.slope)<=6);
  const empty={...base,rows:[],refs:base.x==null?[]:base.refs,method13:'none'};
  if(!first||first.peak<.45||first.span<5)return empty;
  // On uncertain scenes, avoid extrapolating from an isolated façade or a dark crowd.
  if(gate<.4){
   const sky=strip(im,0,.16);
   if(sky.glare>.8||sky.shadow>.95)return empty
  }
  const near=first.base>=.9;
  const occlusion=fg.x*1.12<mid.x&&fg.ratio>1.22&&fg.sat>mid.sat*1.22;
  const edge=near&&occlusion&&first.span>=9&&first.peak>=.68&&fg.glare<.1&&fg.sat>=12&&fg.x<20;
  const pattern=rhythm.length>=2&&rhythm.some(b=>b!==first&&b.peak>.48&&b.span>=6);
  const oblique=pattern&&fg.ratio>.75&&Math.abs(first.slope)>7&&rhythm.some(b=>b.span>=8)&&Math.max(...rhythm.map(b=>b.peak))>.55&&fg.sat>14&&fg.glare<.1&&fg.x<20;
  const coherent=rhythm.every(b=>Math.abs(b.slope-first.slope)<2);
  const series=pattern&&first.peak>.7&&rhythm.length===3&&fg.glare<.1&&fg.sat>14&&fg.x<19&&fg.ratio>.9&&(coherent||Math.abs(first.slope)>3);
  const mono=fg.sat<12&&mid.sat<12;
  const strongFloor=fg.ratio>2&&fg.sat>mid.sat*1.4&&first.peak>.6&&near&&pattern;
  const prior=base.rows.length&&(gate>.25||gate>-.2&&Math.abs(first.slope)>2);
  if((mono&&gate<.25)||(!prior&&!edge&&!oblique&&!series&&!strongFloor))return empty;
  const keep=rhythm.filter(b=>b.peak>=.4&&b.span>=5&&(prior||!edge||b.base>=.9));
  if(!keep.length)return empty;
  // Give the most continuous stripe priority on oblique partial views.
  if(oblique&&keep.length===2&&first.peak<.65)keep.sort((a,b)=>b.peak-a.peak);
  if(keep.length===3&&Math.abs(first.slope)>1.5){
   const ordered=keep.slice().sort((a,b)=>b.base-a.base);
   // An isolated distant edge can be the wall, prefer the supported inner stripe.
   if(first===ordered[2]&&ordered[1].peak>.65*first.peak)keep.unshift(...keep.splice(keep.indexOf(ordered[1]),1))
  }
  const rows=keep.map(b=>b.line);
  return {...base,rows,refs:geo.refs,method13:prior?'floor':edge?'strip':oblique?'angle':'repeat'}
 }
 // Structure11 uses its original floor prior. Refine rows after inferring the niche.
 function predict(V,im,model,base=V.predict(im,model)){
  const geo=V.geometry(im);
  return refine(im,base,geo,V.dot(im.floor,model.floor))
 }
 return {analyse,refine,predict}
})();
if(typeof module==='object')module.exports=Rows13;

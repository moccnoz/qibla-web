const Niche14=(()=>{
 function refine(A,im,r){
  const v=A.context(im),sym=v[38],peak=Math.max(...v.slice(36,41));
  const floor=r.rows.length>0,features=r.features11||[];
  const has=type=>features.some(f=>f.type===type);
  let x=r.x,cue14='none';
  if(x!=null){
   const competing=features.some(({type,box:[mid,,width]})=>type!=='m'&&Math.abs(mid-x)<width*.42);
   const weakFacade=!floor&&(v[2]<.5||v[8]<.5&&r.rank<1.2||has('w')&&r.rank<1.2||competing&&r.rank<1.25);
   const ambiguous=floor&&!has('b')&&(sym<.4&&r.rank<1||has('w')&&(has('d')||has('c'))&&r.rank<1.3||competing&&r.rank<.82);
   if(weakFacade||ambiguous){x=null;cue14='abstain'}
   else cue14='patch'
  }else if(floor&&r.rank>=.35&&sym>=.43&&peak-sym<.05&&v[2]>.49&&!features.length){
   // A centred composition can support a point hypothesis, never a synthetic box.
   x=.5;cue14='symmetry'
  }
  return {...r,x,x13:r.x,cue14,features11:x==null?features.filter(f=>f.type!=='m'):features}
 }
 return {refine}
})();
if(typeof module==='object')module.exports=Niche14;

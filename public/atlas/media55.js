// The reviewed catalogue affects presentation and Lab inputs only.
const Media55=(()=>{
 const rows=Object.values(Pilot55);
 const images=new Map(rows.flatMap(m=>m.interior.concat(m.exterior).map(o=>[o.hash,o])));
 const entry=p=>Pilot55[p.type+':'+p.id];
 // No unpublished photographs in the public collection.
 function attach(){}
 function merge(){}
 function lookup(o){
  const a=images.get(o.hash);
  return a?.key===o.key&&a.kind===o.kind?a:null
 }
 return {entry,attach,lookup,merge,quick:rows}
})();

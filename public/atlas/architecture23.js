const Architecture23=(()=>{
  let data,pending,profiles={},loading;
  const key=p=>p.type[0]+p.id;
  function load(){
   if(!loading)loading=fetch('tr21/profiles27.json',{signal:AbortSignal.timeout(10000)}).then(r=>r.json()).then(d=>{
    profiles=d;if(orbitUI.active&&profile(selectedPlace()))orbitUI.sync(true)
   }).catch(()=>{setTimeout(()=>{loading=null},30000)});
   if(!pending)pending=fetch('tr21/parts23.json',{signal:AbortSignal.timeout(10000)}).then(r=>{if(!r.ok)throw Error('parts');return r.json()}).then(d=>{
    if(!d?.mapped||!d?.candidate)throw Error('parts');
    data=d;
    if(orbitUI.active&&parts(selectedPlace()).length)orbitUI.sync()
   }).catch(()=>{setTimeout(()=>{pending=null},30000)});
   return pending
  }
  const parts=p=>data?.mapped?.[key(p)]||[];
  function name(list){
   const m=list.filter(a=>a[1]==='m').length,d=list.length-m;
   return [m&&m+' '+T('minare','minaret'+(m===1?'':'s')),d&&d+' '+T('kubbe','dome'+(d===1?'':'s'))].filter(Boolean).join(' · ')
  }
  function record(k){
   const list=data?.mapped[k]||data?.candidate[k];
   if(!list?.length)return '';
   return `<article class="parts23"><strong>${name(list)}</strong><p>${data.candidate[k]?T('Uydu izi yakınındaki harita öğeleri. Eşleşme inceleme bekliyor.','Map details near a satellite candidate. Review pending.'):T('Bina çizimine yakın OpenStreetMap kayıtları. Yükseklikler ve biçimler temsilidir.','Nearby OpenStreetMap records. Heights and profiles are illustrative.')}</p><div>${list.map(([id,t])=>link('https://www.openstreetmap.org/'+(id[0]==='w'?'way':'node')+'/'+id.slice(1),(t==='m'?T('Minare','Minaret'):T('Kubbe','Dome'))+' ↗')).join(' ')}</div></article>`
  }
  const profile=p=>profiles[key(p)]||null;
  return {parts,name,load,record,profile}
 })();

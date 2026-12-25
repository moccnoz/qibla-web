
const bridgeOptions=new URLSearchParams(location.search);
window.addEventListener('DOMContentLoaded',async()=>{
 const lat=Number(bridgeOptions.get('lat')),lng=Number(bridgeOptions.get('lon')),t=Number(bridgeOptions.get('tol')),key=bridgeOptions.get('tool');
 if(!map)return;
 if(t>=1&&t<=45){tol=t;document.getElementById('tol').value=t;document.getElementById('tol-val').textContent=t+'°'}
 if(Math.abs(lat)<85.06&&Math.abs(lng)<=180)map.setView([lat,lng],14,{animate:false});
 const back=document.getElementById('return5');
 back.textContent=currentLang==='en'?'← Atlas':'← Atlasa dön';
 back.onclick=()=>{
  const ref=document.referrer&&new URL(document.referrer);
  if(ref&&ref.origin===location.origin&&ref.pathname===new URL('../',location).pathname){history.back();return false}
 };
 if(key==='history'||key==='export'||key==='lab')await showIstanbulSnapshot();
 const actions={history:toggleHistoryMode,compare:openCompare,leader:openLeaderboard,export:openExport,lab:openLab,compass:openCompass};
 if(Object.hasOwn(actions,key))actions[key]()
});

function fixTime140(timestamp,now,webkit){
  let time=timestamp??now;
// On some Apple devices Safari returns milliseconds since 2001 instead
// of 1970. Only accept that epoch if the corrected fix is itself fresh.
if(Number.isFinite(time)&&now-time>60000&&webkit){
 const appleTime=time+Date.UTC(2001,0,1);
 if(appleTime>=now-60000&&appleTime<=now+2000)time=appleTime
}
 return Number.isFinite(time)&&now-time<=60000&&time<=now+2000?Math.min(time,now):NaN
}
// One in-flight fix across map, compass and nearby. Never persist coordinates.
const Geo139=(()=>{
 function decode({coords:c,timestamp}={}){
  const time=fixTime140(timestamp,Date.now(),/AppleWebKit/.test(navigator.userAgent));
  if(!c||![c.latitude,c.longitude,c.accuracy,time].every(Number.isFinite)||Math.abs(c.latitude)>90||Math.abs(c.longitude)>180||c.accuracy<0)return null;
  return {lat:c.latitude,lng:c.longitude,accuracy:c.accuracy,time}
 }
 // Only fixed categories, never coordinates, raw errors, device IDs or user agents.
 function report(code,mode){
  if(typeof metric80!=='function'||navigator.globalPrivacyControl||navigator.doNotTrack==='1')return;
  try{if(localStorage.getItem('qible-measure120')!=='yes')return}catch{return}
  const ua=navigator.userAgent;
  const browser=/Edg/.test(ua)?'edge':/Firefox|FxiOS/.test(ua)?'firefox':/Chrome|CriOS/.test(ua)?'chrome':/Safari/.test(ua)?'safari':'other';
  const device=/iPad|Tablet/.test(ua)||navigator.platform==='MacIntel'&&navigator.maxTouchPoints>1?'tablet':/Mobile|Android|iPhone/.test(ua)?'mobile':'desktop';
  const reason=({1:'denied',2:'unavailable',3:'timeout',4:'insecure',5:'unsupported',6:'system'})[code]||'unknown';
  metric80('location_error',{reason,geo_browser:browser,geo_device:device,geo_mode:mode})
 }
 function observe(mode,onFix,onEnd){
  let watch,timer,retry,deadline,closed=false,attempts=0,generation=0;
  const geo=navigator.geolocation;
  function release(){
   generation++;
   clearTimeout(timer);clearTimeout(retry);
   if(watch!=null){geo.clearWatch(watch);watch=null}
  }
  function close(e,notify=true){
   if(closed)return;
   closed=true;release();clearTimeout(deadline);
   if(e)report(e.code,mode);
   if(notify)onEnd(e)
  }
  function start(){
   const id=++generation;
   const fail=e=>{
    if(closed||id!==generation)return;
    release();
    if(e.code!==1&&mode==='follow'&&attempts++<2)retry=setTimeout(start,1500*attempts);
    else close(e)
   };
   if(!geo?.watchPosition||!geo.clearWatch)return close({code:5});
   const arm=()=>{clearTimeout(timer);timer=setTimeout(()=>fail({code:3}),45000)};
   if(mode==='follow')arm();
   try{
    const n=geo.watchPosition(raw=>{
     if(closed||id!==generation)return;
     const fix=decode(raw);if(!fix)return;
     attempts=0;
     if(mode==='follow')arm();
     if(onFix(fix)===true)close()
    },e=>{if(e.code===1||mode==='follow'&&e.code===3)fail(e)},{enableHighAccuracy:true,maximumAge:0,timeout:20000});
    if(closed||id!==generation)geo.clearWatch(n);else watch=n
   }catch(e){fail({code:e.name==='SecurityError'?1:2})}
  }
  if(mode==='refine')deadline=setTimeout(()=>close(),15000);
  start();
  return ()=>close(null,false)
 }
 let current;
 function request(){
  if(current)return current;
  current=new Promise((resolve,reject)=>{
   let done=false,timer,watch,seq=0;
   const finish=(ok,value)=>{
    if(done)return;
    done=true;clearTimeout(timer);
    if(watch!=null)navigator.geolocation.clearWatch(watch);
    if(!ok)report(value.code,'single');
    (ok?resolve:reject)(value)
   };
   if(!globalThis.isSecureContext)return finish(false,{code:4});
   const geo=navigator.geolocation;
   if(!geo)return finish(false,{code:5});
   function attempt(step){
    const id=++seq,precise=step===0;
    const fail=e=>{
     if(done||seq!==id)return;
     ++seq;clearTimeout(timer);
     if(e?.code===1){
      // An explicit denial must not trigger a second permission prompt.
      if(!navigator.permissions?.query)return finish(false,e);
      timer=setTimeout(()=>finish(false,e),1500);
      Promise.resolve().then(()=>navigator.permissions.query({name:'geolocation'})).then(s=>{
       if(done)return;
       clearTimeout(timer);
       if(s.state!=='granted')return finish(false,e);
       if(precise)return attempt(1);
       finish(false,{code:6})
      }).catch(()=>finish(false,e));
      return
     }
     if(precise)return attempt(1);
     if(step===1&&geo.watchPosition&&geo.clearWatch)return attempt(2);
     finish(false,{code:e?.code===3?3:2})
    };
    const success=raw=>{
     if(done||seq!==id)return;
     const fix=decode(raw);
     if(fix)return finish(true,fix);
     if(step!==2)fail({code:2})
    };
    // Provider timeout excludes time spent answering the permission prompt.
    const timeout=[8000,5000,18000][step];
    timer=setTimeout(()=>fail({code:3}),precise?45000:timeout+1500);
    const options={enableHighAccuracy:precise,timeout,maximumAge:step===1?55000:0};
    try{
     if(step===2){
      watch=geo.watchPosition(success,e=>{if(e.code===1)fail(e)},options);
      if(done)geo.clearWatch(watch)
     }else geo.getCurrentPosition(success,fail,options)
    }catch(e){fail(e?.name==='SecurityError'?{code:1}:e)}
   }
   attempt(0)
  }).finally(()=>{current=null});
  return current
 }
 return {request,observe}
})();

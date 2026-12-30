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
 let current;
 function request(){
  if(current)return current;
  current=new Promise((resolve,reject)=>{
   let done=false,timer,watch,seq=0;
   const finish=(ok,value)=>{
    if(done)return;
    done=true;clearTimeout(timer);
    if(watch!=null)navigator.geolocation.clearWatch(watch);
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
    const success=({coords:c,timestamp}={})=>{
     if(done||seq!==id)return;
     const now=Date.now();
     const time=fixTime140(timestamp,now,/AppleWebKit/.test(navigator.userAgent));
     if(!c||![c.latitude,c.longitude,c.accuracy,time].every(Number.isFinite)||Math.abs(c.latitude)>90||Math.abs(c.longitude)>180||c.accuracy<0){
      if(step!==2)fail({code:2});
      return
     }
     finish(true,{lat:c.latitude,lng:c.longitude,accuracy:c.accuracy,time})
    };
    // Provider timeout excludes time spent answering the permission prompt.
    const timeout=[8000,5000,7000][step];
    timer=setTimeout(()=>fail({code:3}),precise?60000:timeout+1500);
    const options={enableHighAccuracy:precise,timeout,maximumAge:step===1?55000:0};
    try{
     if(step===2){
      watch=geo.watchPosition(success,e=>{if(e.code!==2)fail(e)},options);
      if(done)geo.clearWatch(watch)
     }else geo.getCurrentPosition(success,fail,options)
    }catch(e){fail(e?.name==='SecurityError'?{code:1}:e)}
   }
   attempt(0)
  }).finally(()=>{current=null});
  return current
 }
 return {request}
})();

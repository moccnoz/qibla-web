// Shared camera for the rasterizer and geographic overlay. World units, clockwise yaw.
function camera9(t,detail=true){
 const v=Math.max(0,Math.min(1,(t-.32)/.68)),f=v*v*(3-2*v);
 return {zoom:1+(detail?.57:0)*f,tilt:.579+.786*t,cy:.678-.152*t,shift:f}
}
if(typeof module!=='undefined')module.exports=camera9;

// Shared camera for the rasterizer and geographic overlay. World units, clockwise yaw.
function camera9(t,detail=true,auto=false){
 const v=Math.max(0,Math.min(1,(t-.32)/.68)),f=v*v*(3-2*v);
 if(auto)return {zoom:.88+(detail?.4:.12)*f,tilt:.61+.78*t,cy:.642-.134*t,shift:f};
 return {zoom:1+(detail?.57:0)*f,tilt:.579+.786*t,cy:.678-.152*t,shift:f}
}
if(typeof module!=='undefined')module.exports=camera9;

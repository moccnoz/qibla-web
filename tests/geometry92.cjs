const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const load=name=>fs.readFileSync('public/atlas/'+name+'.js','utf8');
const {Optics:O,Multi77:M,applyAxisFusion}=vm.runInNewContext(
 'const read=(k,d)=>d,tol=15;'+load('optics')+load('model')+load('process68')+';({Optics,Multi77,applyAxisFusion})');
const near=(x,y,e=1e-6)=>assert(Math.abs(x-y)<e,x+' vs '+y);
const l=[.08,.6,.92,.6],r=[.05,.79,.96,.79];
assert.equal(M.family([l,l,[.92,.61,.08,.61],r,[.1,.5,.9,.95]],800,600).length,2);
assert(!M.repeated([l,[.08,.53,.92,.67]]));
assert(!M.repeated([[0,.6,.25,.6],[.7,.8,1,.8]]));
assert(!M.repeated([l,[NaN,1,1,1],[-1,.9,1,.9],null]));
assert(M.repeated([l,[.96,.79,.05,.79]]));
assert.equal(M.inspect({rows:[l,r]},800,600,null).reason,'lens');
assert.equal(M.inspect({rows:[l,r]},800,600,35).reason,'wall');
// Known flat floor at unit camera height, pinhole camera looking horizontally.
// Increasing a row's real clockwise angle decreases its depth to the right.
const w=1200,h=800,f=28,px=f*Math.hypot(w,h)/Math.hypot(36,24);
const line=(z,angle)=>{
 const point=x=>{const depth=z-x*Math.tan(angle*Math.PI/180);return [.5+x*px/depth/w,.5+px/depth/h]};
 return [...point(-1.35),...point(1.35)]
};
const refs=[[.1,.08,.1,.82],[.9,.08,.9,.82],line(6,0)];
for(const angle of [-12,-5,0,5,12]){
 const rows=[line(3.7,angle),line(2.95,angle)];
 const pred=M.inspect({rows,refs},w,h,f);
 assert.equal(pred.reason,'relative');
 near(pred.fit.delta,angle);
 assert(!('axis' in pred.fit));
 const lines=[...refs,...rows].map(a=>a.map((x,i)=>x*(i%2?h:w)));
 const options={w,h,f,ref:358,err:1,lines};
 const a=O.solve(options);near(a.axis,O.wrap(358+angle));
 const item={...options,...a,confirmed:true,date:'2024-01-01',hash:'h1'};
 const unanchored=O.check22(item);
 assert.equal(O.combine([unanchored],145,15).axis,null);
 const anchor=O.check22({...item,north92:true});
 assert.equal(O.combine([anchor],145,15).reason,'single');
 assert.equal(O.combine([anchor,{...anchor,date:'2024-02-02'}],145,15).axis,null);
 const second={...anchor,hash:'h2',date:'2024-02-02'};
 near(O.combine([anchor,second],145,15).axis,a.axis);
}
near(O.ax(179-1),-2);near(O.diff(359,1),-2);
const field=(axis,date='2024-02-01')=>({axis,direct:axis,uncertainty:2,confirmed:true,date});
assert.equal(O.combine([field(359),field(1,'2024-03-01')],0,5).kind,'inside');
assert.equal(O.combine([field(179),field(359)],0,5).kind,'conflict');
assert.equal(O.combine([field(179)],359,5).gap,180);
assert.equal(O.combine([O.check22({...field(1),row:true,direct:91})],1,5).kind,'inside');
assert.equal(O.combine([O.check22({...field(1),direct:91})],1,5).axis,null);
const p={qibla:150,baseAxis:130,baseMethod:'edge-analysis',tags:{'roof:direction':80,'prayer:direction':155,direction:90},id:1,name:'Test'};
applyAxisFusion(p);near(p.axis,130);near(p.diff,20);
console.log('geometry92 OK');

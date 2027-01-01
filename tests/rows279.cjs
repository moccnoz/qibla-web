const {chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs'),assert=require('node:assert/strict');
// Manually labelled development sample. A pair of stable lines is a candidate only.
const images=[
 [
  1,
  "photos/floor6-0.webp",
  true
 ],
 [
  2,
  "photos/floor6-4.webp",
  true
 ],
 [
  3,
  "photos/floor8-4.webp",
  true
 ],
 [
  4,
  "photos/floor8-5.webp",
  true
 ],
 [
  6,
  "photos/in0-0.webp",
  true
 ],
 [
  7,
  "photos/in0-1.webp",
  true
 ],
 [
  8,
  "photos/in2-0.webp",
  false
 ],
 [
  9,
  "photos/in2-1.webp",
  false
 ],
 [
  10,
  "photos/in2-2.webp",
  false
 ],
 [
  12,
  "photos/v10-p7.jpg",
  true
 ],
 [
  13,
  "facades102/ed795f382a5fd50f2c8843e619d5518cc6a07cca.webp",
  true
 ],
 [
  14,
  "facades102/c918255032ee7d244a57b4279d5440f057439f59.webp",
  true
 ],
 [
  15,
  "facades102/6277d82fdbc1b79104d0ced1365afd8de9ac1002.webp",
  true
 ],
 [
  16,
  "facades102/af118a6476dae11cd9554534d3e5d5aa9f8acd95.webp",
  true
 ],
 [
  17,
  "facades102/b2516ab1614d696b28d3ab5799c51935a5a36d7b.webp",
  true
 ],
 [
  18,
  "facades102/7a486134cdd2085134f86b1c6ccf3ab5ee3a9e77.webp",
  true
 ],
 [
  19,
  "facades102/9a36e48bf3f9acab774c8837d04b76ffbb743550.webp",
  true
 ],
 [
  20,
  "facades102/16c5956818bbf890f1645217504f81ea42534649.webp",
  false
 ],
 [
  21,
  "facades102/d9cb1723ccabded0eaee7c39ffd26030c943af8a.webp",
  false
 ],
 [
  22,
  "facades102/34448d55145a9e9b1f05bceeb0a7a684c6664646.webp",
  false
 ],
 [
  23,
  "facades102/1f067269246efc50b4032387c82e23d8a7f0409a.webp",
  false
 ],
 [
  24,
  "facades102/74e72bfde962a4df816f1c06d44f19e818af534e.webp",
  false
 ],
 [
  25,
  "facades102/da1f21f72c8c10a3785e0a12ab3679129885edfc.webp",
  false
 ],
 [
  26,
  "facades102/d502fc0001e188a2625ce332dc37499fe2496253.webp",
  false
 ],
 [
  27,
  "facades102/b76fc5dc01852529650236d9c74a376238aee9b1.webp",
  false
 ],
 [
  28,
  "facades102/aafa657aa1bb202d936ae7c53d74a0c3431eb2f6.webp",
  false
 ],
 [
  29,
  "facades102/c5b050e674c9391be4f613d4545b8b433437c134.webp",
  false
 ],
 [
  30,
  "facades102/98f3cd9df9d72c4a36469f7cbdb4e97155931119.webp",
  false
 ],
 [
  31,
  "facades102/5c62a62fe886a872db78d7ea362e32a6b32f00b8.webp",
  false
 ]
];
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b);await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const data=await p.evaluate(async images=>{
 const host=document.createElement('div');host.id='lab-status';document.body.prepend(host);const out=[];
 for(const [i,n,y] of images){
  await Plus200.batch([{img:'/atlas/'+n}],()=>true);
  if(!host.querySelector('details'))throw Error(n);
  out.push([i,n,y,host.querySelectorAll('line').length,host.querySelectorAll('line:not([stroke-dasharray])').length])
 }
 return out
 },images);
 const stable=data.filter(v=>v[4]>=2);
 assert.deepEqual(stable.filter(v=>!v[2]),[],driver.name());
 assert(stable.length>=6,driver.name()+' lost floor candidates');
 for(const j of [3,4])console.log(driver.name(),j,[true,false].map(y=>[data.filter(v=>v[2]===y).length,data.filter(v=>v[2]===y&&v[j]>=2).length]))
 }finally{await b.close()}
}})()

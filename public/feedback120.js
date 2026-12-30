document.addEventListener('click',e=>{
 const b=e.target.closest('[data-answer120]');if(!b)return;
 const p=b.parentElement;
 p.setAttribute('role','status');
 if(b.dataset.answer120==='no'){
  const a=document.querySelector('.city120 a').cloneNode(true);
  p.replaceChildren(a);a.focus()
 }else p.textContent=document.documentElement.lang.startsWith('tr')?'Teşekkürler.':'Thank you.'
});

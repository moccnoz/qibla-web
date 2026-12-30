const name120='qible-direction-141-v1';
self.addEventListener('install',e=>e.waitUntil(caches.open(name120).then(c=>c.addAll(['./','style.css','math.js','geo139.js?v=141','guide.js','points.json','/atlas/vendor/leaflet/leaflet.js','/atlas/vendor/leaflet/leaflet.css']))));
self.addEventListener('activate',e=>e.waitUntil(caches.keys().then(keys=>Promise.all(keys.filter(k=>k.startsWith('qible-direction-')&&k!==name120).map(k=>caches.delete(k)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',e=>{
 const url=new URL(e.request.url);
 if(e.request.method==='GET'&&url.origin===location.origin)e.respondWith(caches.open(name120).then(c=>c.match(e.request,{ignoreSearch:true})).then(r=>r||fetch(e.request)))
});

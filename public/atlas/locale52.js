// Locale negotiation needs no precise coordinates. Existing explicit language wins.
const Locale52=(()=>{
 const languages={auto:'Auto',tr:'Türkçe',en:'English',de:'Deutsch',fr:'Français','zh-Hans':'简体中文','zh-Hant':'繁體中文 · 香港'};
 const langs=Object.keys(languages);
 function detect(hints){
  for(const hint of hints){
   try{
    const {language:l,region:r,script:s}=new Intl.Locale(hint);
    if(l==='yue'||l==='zh'&&s!=='Hans'&&(s==='Hant'||['HK','MO','TW'].includes(r)))return 'zh-Hant';
    if(l==='zh')return 'zh-Hans';
    if(['tr','en','fr','de'].includes(l))return l
   }catch{}
  }
  return 'en'
 }
 let choice='auto',current='tr';
 function select(pref,prior,hints){
  choice=langs.includes(pref)?pref:typeof prior==='boolean'?prior?'en':'tr':'auto';
  current=choice==='auto'?detect(hints):choice;
  return current
 }
 const dictionary={
 'Harita':['Karte','Carte','地图','地圖'],
 'Canlı kıble':['Live-Qibla','Qibla en direct','实时朝向','即時朝向'],
 'Kıble pusulası':['Qibla-Kompass','Boussole de la qibla','朝向指南针','朝向指南針'],
 'Karşılaştır':['Vergleich','Comparer','比较','比較'],
 'Kaydedilenler':['Favoriten','Favoris','收藏','收藏'],
 'Araçlar':['Extras','Outils','工具','工具'],
 'Nasıl kullanılır?':['Wie funktioniert das?','Comment ça marche ?','使用指南','使用指南'],
 'Temayı değiştir':['Design ändern','Changer de thème','切换主题','切換主題'],
 'Dil':['Sprache','Langue','语言','語言'],
 'Otomatik':['Automatisch','Automatique','自动','自動'],
 'Şehir, cami veya koordinat ara':['Stadt, Moschee, Koordinaten','Ville, mosquée, coordonnées','搜索城市、清真寺或坐标','搜尋城市、清真寺或座標'],
 'Katmanlar':['Ebenen','Calques','图层','圖層'],
 'Kıble yönü':['Qibla-Richtung','Direction de la qibla','朝向','朝向'],
 'Bina ekseni':['Gebäudeachse','Axe du bâtiment','建筑轴线','建築軸線'],
 'Sapma':['Abweichung','Écart','偏差','偏差'],
 'Tolerans içinde':['Im Bereich','Dans la marge','容差内','容差內'],
 'Tolerans dışında':['Außerhalb','Hors marge','超出容差','超出容差'],
 'Kapat':['Schließen','Fermer','关闭','關閉'],
 'Kaydet':['Speichern','Enregistrer','收藏','收藏'],
 'Detaylı analiz':['Analyse','Analyse','详细分析','詳細分析'],
 'Saf analizi':['Reihen','Rangs','礼拜行列','禮拜行列'],
 'Paylaş':['Teilen','Partager','分享','分享'],
 'Kanıt':['Beleg','Indice','证据','證據'],
 'İsimsiz cami':['Unbenannte Moschee','Mosquée sans nom','未命名清真寺','未命名清真寺'],
 'Sensörü aç':['Sensor starten','Activer le capteur','启用传感器','啟用感應器'],
 'Konumumu kullan':['Mein Standort','Ma position','使用我的位置','使用我的位置'],
 'Konumum':['Mein Standort','Ma position','我的位置','我的位置'],
 'Seçili konum':['Auswahl','Lieu sélectionné','选定位置','已選位置'],
 'Elle yön ayarı':['Manuelle Ausrichtung','Orientation manuelle','手动调节方向','手動調整方向'],
 'Elle ayarla':['Manuell','Manuel','手动','手動'],
 'Kıble':['Qibla','Qibla','朝向','朝向'],
 'Yön':['Richtung','Cap','方向','方向'],
 'Kabe’ye':['Zur Kaaba','Distance','距离','距離'],
 'ELLE AYAR':['MANUELL','MANUEL','手动','手動'],
 'Hizada':['Ausgerichtet','Aligné','已对准','已對準'],
 'Sağa dön':['Nach rechts','Tournez à droite','向右转','向右轉'],
 'Sola dön':['Nach links','Tournez à gauche','向左转','向左轉'],
 'SENSÖR':['SENSOR','CAPTEUR','传感器','感應器'],
 'BEKLENİYOR':['WARTEN','EN ATTENTE','等待中','等候中'],
 'Cihazı yatay tut.':['Handy flach halten.','Gardez le téléphone à plat.','保持手机水平。','保持手機水平。'],
 'Telefonu düz tut. Kıble gerçek kuzeye göredir. Cihaz manyetik kuzeyi kullanıyorsa yerel sapma sonucu etkiler.':['Handy flach halten. Die Qibla bezieht sich auf geografisch Nord. Magnetisch Nord kann abweichen.','Tenez le téléphone à plat. La qibla se réfère au nord vrai. Le nord magnétique peut différer.','保持手机水平。朝向以真北为准，磁北可能存在偏差。','保持手機水平。朝向以真北為準，磁北可能有偏差。'],
 'Hakkında':['Über Qible','À propos','关于','關於'],
 'Yakınlaştır':['Vergrößern','Zoom avant','放大','放大'],
 'Uzaklaştır':['Verkleinern','Zoom arrière','缩小','縮小']
 };
 const t=(a,b)=>current==='tr'?a:dictionary[a]?.[langs.indexOf(current)-3]??b;
 const tag=()=>current==='zh-Hant'?'繁':current==='zh-Hans'?'简':current.toUpperCase();
 function aliases(p){
  const k=p.type?.[0]+p.id,a=typeof Aliases52==='undefined'?null:Aliases52[k],b=typeof Aliases55==='undefined'?null:Aliases55[k];
  return a&&b?{...b,...a}:a||b||{}
 }
 function label(p){
  const n=p.n||'';
  if(p.type==='city'||!n)return n;
  if(/^(?:İsimsiz cami|Unnamed mosque|Unbenannte Moschee|Mosquée sans nom|未命名清真寺)$/i.test(n))return t('İsimsiz cami','Unnamed mosque');
  const prefix=n.startsWith('≈ ')?'≈ ':'',v=aliases(p);
  const local=typeof Asia53==='undefined'?'':Asia53.labels(p.type?.[0]+p.id,current);
  if(local&&(current!=='en'||!p.tags?.['name:en']))return prefix+local;
  const langs=current==='zh-Hant'?['zh-hk','zh-hant','zh']:current==='zh-Hans'?['zh-cn','zh-hans','zh']:[current];
  for(const lang of langs){
   const s=p.tags?.['name:'+lang]||p.tags?.['name:'+lang.replace('hant','Hant').replace('hans','Hans')]||v[lang];
   if(typeof s==='string'&&s.trim())return prefix+s
  }
  if(current==='tr')return n;
  const [m,room]=({en:[' Mosque',' Prayer Room'],de:[' Moschee',' Gebetsraum'],fr:['Mosquée de ','Salle de prière de '],'zh-Hans':['清真寺','祈祷室'],'zh-Hant':['清真寺','祈禱室']})[current];
  const base=n.slice(prefix.length).replace(/\s+(?:Cami|Camii|Cami-i)\s+Şerifi$/iu,' Camii');
  if(/^cami mescidi$/iu.test(base))return prefix+room.trim();
  const match=base.match(/^(.+?)\s+(Cam[iİ][iİ]?|Camisi|Mescid[iİ]?|Mescit|Mosque|Moschee|Prayer Room)$/iu);
  if(!match){
   const head=base.match(/^(Mosquée|Mosque|Moschee|Salle de prière)\s+(?:(?:de la|de|du|des|of)\s+|d['’])?(.+)$/iu);
   const tail=base.match(/^(.+?)[-–](Moschee|Mosque)$/iu);
   if(!head&&!tail)return n;
   if(head&&((current==='fr'&&/^(mosquée|salle)/iu.test(head[1]))||(current==='de'&&/^moschee$/i.test(head[1]))||(current==='en'&&/^mosque$/i.test(head[1])))||tail&&current==='de'&&/moschee/i.test(tail[2]))return n;
   const core=head?head[2]:tail[1],term=head&&/^salle/i.test(head[1])?room:m;
   return prefix+(current==='fr'?term+core:core+term)
  }
  const suffix=/^(mes|prayer)/i.test(match[2])?room:m;
  return prefix+(current==='fr'?suffix+match[1]:match[1]+suffix)
 }
 function menu(){
  return langs.map(lang=>el('lang:'+lang,'<span>'+(lang==='auto'?t('Otomatik','Automatic')+' · '+languages[detect(navigator.languages||[navigator.language])]:languages[lang])+'</span>'+(choice===lang?ic('check',18):''),'choice')).join('')
 }
 return {select,detect,t,menu,label,tag,aliases,get current(){return current}}
})();
if(typeof module==='object')module.exports=Locale52;

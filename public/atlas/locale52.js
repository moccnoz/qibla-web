// Locale negotiation needs no precise coordinates. Existing explicit language wins.
const Locale52=(()=>{
 const languages={auto:'Auto',tr:'Türkçe',en:'English',de:'Deutsch',fr:'Français','zh-Hans':'简体中文','zh-Hant':'繁體中文 · 香港',ko:'한국어'};
 const langs=Object.keys(languages);
 function detect(hints){
  for(const hint of hints){
   try{
    const {language:l,region:r,script:s}=new Intl.Locale(hint);
    if(l==='yue'||l==='zh'&&s!=='Hans'&&(s==='Hant'||['HK','MO','TW'].includes(r)))return 'zh-Hant';
    if(l==='zh')return 'zh-Hans';
    if(['tr','en','fr','de','ko'].includes(l))return l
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
 const dictionary={"Cami rehberi": ["Moscheeführer", "Guide des mosquées", "清真寺指南", "清真寺指南", "모스크 안내"], "İstanbul camileri ve kıble açıları": ["Moscheen in Istanbul", "Mosquées d’Istanbul", "伊斯坦布尔清真寺", "伊斯坦堡清真寺", "이스탄불 모스크"], "Bina izi adayı": ["Möglicher Gebäudeumriss", "Emprise probable", "建筑轮廓候选", "可能的建築輪廓", "건물 윤곽 후보"], "Yapı sınırları farklı": ["Abweichende Umrisse", "Contours différents", "建筑边界不同", "建築邊界不同", "건물 경계 불일치"], "İşaret bu binanın içinde. Saf yönü henüz bilinmiyor.": ["Der Punkt liegt im Gebäude. Die Gebetsrichtung im Inneren ist unbekannt.", "Le point se situe dans ce bâtiment. L’orientation des rangées reste inconnue.", "标记位于建筑内，室内礼拜队列方向未知。", "標記位於建築物內，室內禮拜隊列方向未明。", "건물 내부의 예배 대열 방향은 알 수 없습니다."], "Haritada, işareti çevreleyen yapı gösteriliyor. İbadet alanının sınırları ve yönü bilinmiyor.": ["Die Karte zeigt das umgebende Gebäude. Lage und Ausrichtung des Gebetsraums sind unbekannt.", "La carte montre le bâtiment autour du point. Les limites et l’orientation de la salle de prière restent inconnues.", "地图显示标记所在的建筑。礼拜区域边界和朝向未知。", "地圖顯示標記所在的建築物。禮拜區域的邊界和方向未明。", "지도에는 건물 외곽선이 표시됩니다. 예배 공간의 경계와 방향은 알 수 없습니다."],
 'Harita':['Karte','Carte','地图','地圖','지도'],
 'Canlı kıble':['Live-Qibla','Qibla en direct','实时朝向','即時朝向','실시간 키블라'],
 'Kıble pusulası':['Qibla-Kompass','Boussole de la qibla','朝向指南针','朝向指南針','키블라 나침반'],
 'Karşılaştır':['Vergleich','Comparer','比较','比較','비교'],
 'Kaydedilenler':['Favoriten','Favoris','收藏','收藏','저장됨'],
 'Araçlar':['Extras','Outils','工具','工具','도구'],
 'Nasıl kullanılır?':['Wie funktioniert das?','Comment ça marche ?','使用指南','使用指南','Qible 사용법'],
 'Temayı değiştir':['Design ändern','Changer de thème','切换主题','切換主題','테마 변경'],
 'Dil':['Sprache','Langue','语言','語言','언어'],
 'Otomatik':['Automatisch','Automatique','自动','自動','자동'],
 'Şehir, cami veya koordinat ara':['Stadt, Moschee, Koordinaten','Ville, mosquée, coordonnées','搜索城市、清真寺或坐标','搜尋城市、清真寺或座標','도시, 모스크 또는 좌표 검색'],
 'Katmanlar':['Ebenen','Calques','图层','圖層','레이어'],
 'Kıble yönü':['Qibla-Richtung','Direction de la qibla','朝向','朝向','키블라 방향'],
 'Bina ekseni':['Gebäudeachse','Axe du bâtiment','建筑轴线','建築軸線','건물 축'],
 'Sapma':['Abweichung','Écart','偏差','偏差','각도 차이'],
 'Tolerans içinde':['Im Bereich','Dans la marge','容差内','容差內','허용 범위 내'],
 'Tolerans dışında':['Außerhalb','Hors marge','超出容差','超出容差','허용 범위 밖'],
 'Kapat':['Schließen','Fermer','关闭','關閉','닫기'],
 'Kaydet':['Speichern','Enregistrer','收藏','收藏','저장'],
 'Detaylı analiz':['Analyse','Analyse','详细分析','詳細分析','상세 분석'],
 'Saf analizi':['Reihen','Rangs','礼拜行列','禮拜行列','예배 대열 분석'],
 'Paylaş':['Teilen','Partager','分享','分享','공유'],
 'Kanıt':['Beleg','Indice','证据','證據','근거'],
 'İsimsiz cami':['Unbenannte Moschee','Mosquée sans nom','未命名清真寺','未命名清真寺','이름 없는 모스크'],
 'Sensörü aç':['Sensor starten','Activer le capteur','启用传感器','啟用感應器','센서 켜기'],
 'Konumumu kullan':['Mein Standort','Ma position','使用我的位置','使用我的位置','내 위치 사용'],
 'Konumum':['Mein Standort','Ma position','我的位置','我的位置','내 위치'],
 'Seçili konum':['Auswahl','Lieu sélectionné','选定位置','已選位置','선택한 위치'],
 'Elle yön ayarı':['Manuelle Ausrichtung','Orientation manuelle','手动调节方向','手動調整方向','수동 방향 설정'],
 'Elle ayarla':['Manuell','Manuel','手动','手動','수동 설정'],
 'Kıble':['Qibla','Qibla','朝向','朝向','키블라'],
 'Yön':['Richtung','Cap','方向','方向','방향'],
 'Kabe’ye':['Zur Kaaba','Distance','距离','距離','카바까지'],
 'ELLE AYAR':['MANUELL','MANUEL','手动','手動','수동 설정'],
 'Hizada':['Ausgerichtet','Aligné','已对准','已對準','정렬됨'],
 'Sağa dön':['Nach rechts','Tournez à droite','向右转','向右轉','오른쪽으로'],
 'Sola dön':['Nach links','Tournez à gauche','向左转','向左轉','왼쪽으로'],
 'SENSÖR':['SENSOR','CAPTEUR','传感器','感應器','센서'],
 'BEKLENİYOR':['WARTEN','EN ATTENTE','等待中','等候中','대기 중'],
 'Cihazı yatay tut.':['Handy flach halten.','Gardez le téléphone à plat.','保持手机水平。','保持手機水平。','휴대전화를 수평으로 잡으세요.'],
 'Telefonu düz tut. Kıble gerçek kuzeye göredir. Cihaz manyetik kuzeyi kullanıyorsa yerel sapma sonucu etkiler.':['Handy flach halten. Die Qibla bezieht sich auf geografisch Nord. Magnetisch Nord kann abweichen.','Tenez le téléphone à plat. La qibla se réfère au nord vrai. Le nord magnétique peut différer.','保持手机水平。朝向以真北为准，磁北可能存在偏差。','保持手機水平。朝向以真北為準，磁北可能有偏差。','휴대전화를 평평하게 놓으세요. 키블라는 진북을 기준으로 하며 자북과 차이가 날 수 있습니다.'],
 'Hakkında':['Über Qible','À propos','关于','關於','소개'],
 'Yakınlaştır':['Vergrößern','Zoom avant','放大','放大','확대'],
 'Uzaklaştır':['Verkleinern','Zoom arrière','缩小','縮小','축소']
 };
 const korean84={"Künye": "상세 정보", "Kaynaklar taranıyor…": "출처 검색 중…", "Fotoğraf bulunamadı": "사진을 찾을 수 없습니다", "Fotoğraflara bak": "사진 보기", "Fotoğrafları kaynağında gör": "원본 사진 보기", "Bazı kaynaklara ulaşılamadı": "일부 출처에 접근하지 못했습니다", "Otomatik tarama kapalı": "자동 검색 꺼짐", "Seçilen caminin verilerini canlı getir": "이 모스크의 최신 정보 가져오기", "Yaya": "도보", "Araç": "자동차", "Toplu taşıma": "대중교통", "Yol tarifi": "길찾기", "Kuş uçuşu": "직선거리", "kuş uçuşu": "직선거리", "Konumum": "내 위치", "Harita merkezi": "지도 중심", "En yakın cami": "가장 가까운 모스크", "Konumumu ve camiyi göster": "내 위치와 모스크 표시", "Aranıyor…": "검색 중…", "Yakındaki kayıtlar kontrol ediliyor…": "주변 장소 확인 중…", "Saf analizi": "예배 대열 분석", "Saf analizini başlat": "예배 대열 분석 시작", "Diğer fotoğraflar inceleniyor…": "다른 사진 분석 중…", "Bina izi adayı": "건물 윤곽 후보", "Yapı sınırları farklı": "건물 경계 불일치", "Haritada, işareti çevreleyen yapı gösteriliyor. İbadet alanının sınırları ve yönü bilinmiyor.": "지도에 표시된 건물은 해당 지점을 포함합니다. 예배 공간의 경계와 방향은 확인되지 않았습니다.", "İşaret bu binanın içinde. Saf yönü henüz bilinmiyor.": "해당 지점이 이 건물 안에 있습니다. 예배 대열의 방향은 확인되지 않았습니다.", "25 km içinde uygun kayıt bulunamadı.": "25km 이내에 해당 장소가 없습니다.", "Arama tamamlanamadı. Tekrar dene.": "검색에 실패했습니다. 다시 시도하세요.", "Başlangıç noktasını harita uygulaması belirler.": "지도 앱이 출발지를 결정합니다.", "Eksik veri · Yalnızca yüklenen kayıtlar": "일부 데이터만 표시됩니다", "Konum alınamadı. Harita merkezini kullanabilirsin.": "위치를 가져올 수 없습니다. 지도 중심을 사용할 수 있습니다.", "Seçtiğin ulaşım türüyle başlangıç ve varış konumu paylaşılır.": "선택한 이동 수단과 함께 출발지와 도착지가 공유됩니다."};
 const t=(a,b)=>current==='ko'&&korean84[a]?korean84[a]:current==='tr'?a:dictionary[a]?.[langs.indexOf(current)-3]??b;
 const tag=()=>current==='zh-Hant'?'繁':current==='zh-Hans'?'简':current.toUpperCase();
 function aliases(p){
  const k=p.type?.[0]+p.id,a=typeof Aliases52==='undefined'?null:Aliases52[k],b=typeof Aliases55==='undefined'?null:Aliases55[k];
  return a&&b?{...b,...a}:a||b||{}
 }
 // A location descriptor is for presentation only. Never feed it back into matching.
 const unnamed102=n=>!n||/^(?:(?:isimsiz|unnamed|unknown) (?:cami|mescit|mosque|prayer room)|unbenannte moschee|mosquee sans nom|未命名清真寺|cami[i]?|mescit|mescid|mosque|masjid|prayer room|yapi|building|mosquee|moschee|مسجد|جامع|清真寺)(?:\s*#?\d+)?$/u.test(String(n).normalize('NFD').replace(/\p{M}/gu,'').toLowerCase().replaceAll('ı','i').replace(/^≈\s*/,'').trim());
 function name102(p){
  if(!unnamed102(p.n))return p.n;
  const tags=p.tags||{},k=p.type?.[0]+p.id;
  const options=[tags['name:'+current],tags.name,tags.official_name,tags['name:tr'],tags['name:en'],...Object.values(aliases(p))];
  if(typeof Names50!=='undefined'&&['node','way','relation','eren'].includes(p.type))options.push(Names50.label(k));
  if(typeof Turkey20!=='undefined'&&(!p.cc||p.cc==='TR')&&p.lat>=35&&p.lat<=43&&p.lng>=25&&p.lng<=45)options.push(Turkey20.known102?.(p));
  const resolved=options.find(x=>typeof x==='string'&&!unnamed102(x));
  if(resolved)return resolved;
  const hint=typeof Turkey20!=='undefined'&&p.type&&p.cc==='TR'&&Turkey20.suggestion103?.(p);
  const name=hint||(typeof Enrich121!=='undefined'&&Enrich121.candidate(p));
  return name?'≈ '+name:''
 }
 function descriptor102(p){
  const context=typeof Enrich121!=='undefined'&&Enrich121.context(p);
  const area=p.tags?.['addr:street']||p.tags?.['addr:neighbourhood']||p.d?.split(',')[0];
  const kind=/mesci|prayer room/i.test(p.n||'')?t('Mescit','Prayer room'):t('Cami','Mosque');
  return [context?context+t(' yakınında',' nearby'):area,kind+(p.id?' #'+String(p.id).slice(-5):'')].filter(Boolean).join(' · ')
 }
 function label(p){
  if(p.type==='city'||p.city)return p.n||'';
  const n=name102(p);
  if(!n)return descriptor102(p);
  const prefix=n.startsWith('≈ ')?'≈ ':'',v=aliases(p);
  const local=typeof Asia53==='undefined'?'':Asia53.labels(p.type?.[0]+p.id,current);
  if(local&&(current!=='en'||!p.tags?.['name:en']))return prefix+local;
  const langs=current==='zh-Hant'?['zh-hk','zh-hant','zh']:current==='zh-Hans'?['zh-cn','zh-hans','zh']:[current];
  for(const lang of langs){
   const s=p.tags?.['name:'+lang]||p.tags?.['name:'+lang.replace('hant','Hant').replace('hans','Hans')]||v[lang];
   if(typeof s==='string'&&!unnamed102(s))return prefix+s
  }
  if(current==='tr')return n;
  const [m,room]=({ko:[' 모스크',' 기도실'],en:[' Mosque',' Prayer Room'],de:[' Moschee',' Gebetsraum'],fr:['Mosquée de ','Salle de prière de '],'zh-Hans':['清真寺','祈祷室'],'zh-Hant':['清真寺','祈禱室']})[current];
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
 const intro84={"tr": ["Qible ne işe yarar?", "Qible, bulunduğun yerden Kabe’nin yönünü gösterir. Yakındaki camileri bulabilir, yol tarifi alabilir ve seçtiğin caminin bina yönünü kıbleyle karşılaştırabilirsin.", "Haritada gördüğün sapma, bina ekseni ile kıble arasındaki açıdır. İçerideki saflar farklı bir yöne bakabilir. Fotoğraf varsa halı çizgilerini ve mihrabı ayrıca inceleyebilirsin.", "Qible hakkında", "Hesaplama ve veri kaynakları"], "en": ["What does Qible do?", "Qible shows the direction of the Kaaba from your location. Find nearby mosques, get directions and compare a building’s orientation with the qibla.", "The angle on the map compares the building axis with the qibla. Prayer rows inside can face another way. When photos are available, inspect the carpet lines and mihrab separately.", "About Qible", "Method and data sources"], "de": ["Was bietet Qible?", "Qible zeigt die Richtung zur Kaaba von deinem Standort aus. Finde Moscheen in der Nähe, plane deinen Weg und vergleiche die Gebäudeachse mit der Gebetsrichtung.", "Die Abweichung bezieht sich auf die Gebäudeachse. Die Gebetsreihen können anders ausgerichtet sein. Auf verfügbaren Fotos kannst du Teppichlinien und Gebetsnische prüfen.", "Über Qible", "Berechnung und Quellen"], "fr": ["À quoi sert Qible ?", "Qible indique la direction de la Kaaba depuis votre position. Trouvez une mosquée à proximité, obtenez un itinéraire et comparez son axe à la qibla.", "L’écart affiché concerne l’axe du bâtiment. Les rangées de prière peuvent suivre une autre direction. Les photos disponibles permettent d’examiner le tapis et le mihrab.", "À propos de Qible", "Calcul et sources"], "ko": ["Qible은 어떤 서비스인가요?", "현재 위치에서 카바가 있는 방향을 확인하고 가까운 모스크를 찾아 길 안내를 받을 수 있습니다. 건물 축과 키블라 방향도 비교할 수 있습니다.", "지도에 표시된 각도는 건물 축과 키블라 방향의 차이입니다. 실내 예배 대열의 방향은 다를 수 있습니다. 사진이 있으면 카펫의 선과 미흐라브를 따로 살펴보세요.", "Qible 소개", "계산 방법 및 자료 출처"], "zh-Hans": ["Qible 有什么用途？", "Qible 显示从当前位置前往克尔白的方向。您可以查找附近的清真寺、获取路线，并比较建筑轴线和礼拜朝向。", "地图显示的是建筑轴线与礼拜朝向的夹角。室内礼拜队列的方向可能有所不同。如有照片，可另行查看地毯线条和米哈拉布。", "关于 Qible", "计算方法与数据来源"], "zh-Hant": ["Qible 有甚麼用途？", "Qible 顯示從目前位置望向天房的方向。你可以尋找附近的清真寺、查閱路線，並比較建築軸線與禮拜方向。", "地圖顯示建築軸線與禮拜方向的夾角。室內禮拜隊列的方向可能有所不同。如有相片，可另行查看地毯線條和米哈拉布。", "關於 Qible", "計算方法及資料來源"]};
 const guidePath=()=>({tr:'/rehber/',en:'/en/guide/',de:'/de/guide/',fr:'/fr/guide/',ko:'/ko/guide/','zh-Hans':'/zh-cn/guide/','zh-Hant':'/zh-hk/guide/'})[current];
 function requested(){const l=new URLSearchParams(globalThis.location?.search).get('hl');return langs.includes(l)?l:null}
 return {name102,unnamed102,requested,select,detect,t,menu,label,tag,aliases,guidePath,get intro(){return intro84[current]}, get current(){return current}}
})();
if(typeof module==='object')module.exports=Locale52;

# Qible V96 · Mobil kullanım ve yakın camiler

## Konumdan listeye

Araçlar → Yakındaki camiler seçildiğinde uygulama varsa son beş dakikadaki konumu kullanır. Konumum düğmesi yeniden konum ister. Cihazın bildirdiği hassasiyet metreyle gösterilir. İzin verilmezse Harita merkezi seçilebilir. Uygulama Google Maps bağlantısını yalnızca kullanıcı yolculuk türüne dokunduğunda açar.

İlk arama yarıçapı 2 km. Beşten az uygun sonuç bulunduğunda arama 8 km ve gerekirse 25 km’ye genişler. En fazla on sonuç kuş uçuşu uzaklığa göre sıralanır. İlk dört sonucun altında Tümünü göster bulunur. Kayıtlar arasında mescitler de bulunabilir. Farklı kaynaklardan gelen 18 metreden yakın noktalar tek sonuç sayılabildiği için bitişik yapılar birleşebilir. Güzergâh süresi, geçilebilir yollar, giriş kapısı ve açık olma durumu ölçülmez.

## Düzeltilen sorunlar

| Alan | Bulgu | Uygulanan düzeltme |
|---|---|---|
| Yakındaki camiler | Liste iki menünün altında kalıyordu | Araçlar ana ekranına doğrudan giriş |
| Yakındaki camiler | Tek sonuçta arama kesiliyor, en fazla üç sonuç geliyordu | Kademeli yarıçap ve 10 sonuç |
| Konum izni | Ret ve zaman aşımı aynı mesajı gösteriyordu | Duruma özgü mesaj ve harita merkezi seçeneği |
| Panel geçişi | Geciken kapanış işlemi yeni yol tarifi panelini boşaltabiliyordu | Kapanan panelin kimliği kontrol ediliyor |
| Kaynak birleştirme | Kısıtlı yerin ikinci kaydı listede görünebiliyordu | Aynı kimliğe sahip kısıtlı kayıtlar birlikte eleniyor |
| Kayıt adı | Yapı numarası, bilinen cami adının yerini alıyordu | Aynı envanter kimliği ve 100 m içinde eşleşme aranıyor |
| Harita | Kart büyüyünce konum ve tolerans denetimleri kapanıyordu | Düğmeler kartın gerçek yüksekliğine göre yerleşiyor |
| Cami kartı | Yol tarifi simgesi dar ekranda tek başına alt satıra düşüyordu | Adres, Künye ve Yol tarifi ayrı satırlarda gruplandı |
| Kanıt göstergesi | İngilizce eksen etiketi kesiliyordu | Çok satırlı etiket |
| Yol tarifi | Harita merkezi düğmesi 46 piksel genişliğe sıkışıyordu | Eşit genişlik, esnek yükseklik |
| İstatistikler | Almanca mescit başlığı kırılıyordu | Dar ekranlarda dil bazlı sütun payı |
| Klasik görünüm | İstatistikler radar grafiğini itiyordu | Dört metrik alt alta dizildi |
| Klasik görünüm | Uzun cami isimleri kesiliyor, tanıtım metni üst şeride giriyordu | Çok satırlı isim, sınırlandırılmış kart ve kaydırma |
| Rehber | Korece sözcükler arasından bölünüyordu | Sözcük sınırlarına göre satır kırma |

## Doğrulama ve sınırlar

Mobil Chromium’da 320, 360, 390 ve 430 piksel genişlikler kullanıldı. Site doğrulama dosyası dışındaki 270 HTML giriş sayfasına ve ayrıca 45 uygulama görünümüne bakıldı. Yedi dilde sekiz temel görünüm 320 ve 390 pikselde tekrar kontrol edildi. Testler metin boyutlarını, sözcük kırılmalarını, ekran dışına taşmaları ve harita düğmelerinin kartla çakışmasını inceler. Çincenin doğal satır kırılımları, bilinçli yatay kaydırma ve haritanın taşan çizim katmanı ayrı tutulur.

Test verileri yerel dosyalardan sunuldu. İstanbul’da örnek koordinat kullanıldı. Gerçek kullanıcı konumu okunmadı. Konum izni reddi simüle edildi. Otomatik testler her veri kombinasyonunu, harici servisleri, iOS Safari’yi ve fiziksel cihazları kapsamaz.

## Sonraki iyileştirmeler

1. Gerçek iOS ve Android cihazlarda büyük yazı, ekran klavyesi ve yatay yön için kabul testi. Özellikle rota ve arama ekranlarında odaklanan alanın görünürlüğünü ölç.
2. Aynı yerin giriş ve bina kayıtlarını ayırmak için yakınlık kuralına ad ve bina sınırı kontrolü ekle. Açık olma durumu için doğrulanmış kaynak gereklidir.
3. Liste ve haritadaki seçimleri eşleştir. Geri dönüşte seçilen satır ve kaydırma konumu korunsun.

Testler Node.js, Playwright ve Chromium ile proje kökünden çalıştırılır.

```sh
node tests/mobile96.cjs
node tests/panels96.cjs
node tests/languages96.cjs
node tests/near96.cjs
```

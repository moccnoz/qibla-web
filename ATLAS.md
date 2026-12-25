# Qible Atlas 13

Yeni arayüz public/atlas altında çalışır. Kök sayfa, Türkçe ve İngilizce girişler ile 487 kayıtlık özgün veri paketi korunur. Giriş kartında yeni atlasa geçiş bağlantısı bulunur.

## V13 · [Saf çizgileri ve karşılaştırma](VISION13.md)

## V11 · Harita ve kanıt karşılaştırması

Açık haritada İstanbul, küresel karolar ve çevrimdışı altlık beyaz ve açık gri kalır. Uydu, gece, yön ve durum işaretleri kendi renklerini korur.

Görüntü analizi ekranında cami ve sonuç durumuna göre filtreleyin. Liste ve CSV filtreleri izler. Üstteki özet şehir genelini gösterir. V10 karşılaştırması önceki testi korur. Fotoğraftaki mor çerçeve ana mihrap, mavi çerçeveler diğer mimari adaylardır. Aynı camide bölümünden diğer çekimlere geçebilirsiniz.

- V10 ile aynı 89 kare ve aynı yatay toleransla İstanbul'da 25 önerinin 12'si, Paris'te 9 önerinin 4'ü eşleşti. Görünür mihrapların 12/24 ve 4/7'si yakalandı. Paris'te V10 bir ek hedef bulmuştu. Önceden incelenen bu örnekler yeni bir kör test oluşturmaz.
- İstanbul yapıları dönüşümlü olarak eğitimin dışında bırakılır. Paris ağırlık eğitimine girmez. V10 halı sonuçları korunur. V11 mimari bölgeleri çok ölçekli parlaklık, simetri ve kenar karşılaştırmasıyla değerlendirir. Minber, kapı, sütun ve pencere adayları deneysel olup ayrıca doğrulanmadı. Görüntü işaretleri coğrafi azimut doğruluğunu göstermez.
- `node tools/train11.cjs /dosyalar` V10 küçük resimlerini ve sabit tahminlerini kullanır. Görüntü verisi dosya özetinden denetlenir. `tools/regions11.json` örnek mimari kutuları yüzde cinsinden içerir. Yeni görsellerde aynı çıkarım tarayıcıdaki iş parçacığında çalışır.
- Saf analizi → Kayıtlar, kullanıcı onaylı coğrafi ölçümleri gruplar. Ortak gün, dosya özeti, kaynak URL'si veya video kimliği ile bağlanan kayıtlar tek gruptur. Birden çok grupta her grubun açı aralığının merkezi bir oy alır. Kuzeyden geçen açı aralıkları ortak bir başlangıca göre hesaplanır. Grup merkezlerinin ortancası kullanılır. Her aralık korunur.
- Pilot puanı kaynak için en fazla 40, belirsizlik için 35 ve uyum için 25 puan verir. İki ayrı fotoğraf grubu veya bir onaylı saha ölçümü gerekir. Çelişki, eksik onay, kararsız ölçüm, 15° üstü toplam yarıçap, 8° üstü grup ayrışması veya 60 altı puan iç yönü gizler. Bu kurallar ölçüm doğruluğu için kalibre edilmedi. Ham kayıtlar korunur. Demo kesiti ve tek fotoğraf önizlemeleri örnektir.

## V10 · Görüntü analizi

Araçlar → Görüntü analizi. Kısayollar `/atlas/#1-15-goruntu` ve `/atlas/#1-15-paris`. Örneğe dokunun, Çizgileri dene ile laboratuvara aktarın. İki düşeyi, duvarı ve her safı kontrol edin. Önerilen mavi duvarı iki noktayla yeniden çizin. Tarih, odak, kuzey referansı ve yön onayı gerekir. Arşiv, harita ve kesit mevcut doğrulanmış kayıt akışını kullanır. Cihazdaki fotoğraflar tarayıcıda işlenir. Kaynağın piksel okumaya izin vermediği uzak dosyalarda elle işaretleme kullanılabilir.

**Kapsam**. V9'dan dondurulan 67 İstanbul fotoğrafı yedi yapıdan geldi. Paris için Wikimedia Commons [ibadet salonu](https://commons.wikimedia.org/wiki/Category:Prayer_hall_of_the_Grand_Mosque_of_Paris) kategorisindeki 22 fotoğraf ve OSM way 437812893 kullanıldı. Paris tek bir yapıdır. Haftalık aday taraması bağımsız kalır. Yeni adaylar fotoğraf açıldığında cihazda analiz edilir. Test, fotoğrafın dosya kimliğiyle eşleşen kayıt için saklanmış sınama çıktısını kullanır.

| Grup | Hedef | Eşleşme / öneri | Eşleşme / görünen | Hedef yokken öneri |
|---|---|---:|---:|---:|
| İstanbul | İlk halı şeridi | 16/27 | 16/23 | 7 |
| İstanbul | Ana mihrap merkezi | 10/26 | 10/24 | 13 |
| Paris | İlk halı şeridi | 4/5 | 4/13 | 1 |
| Paris | Ana mihrap merkezi | 5/12 | 5/7 | 7 |

Referanslar tek değerlendiricinin yaklaşık görsel işaretleridir. İlk işaretler yeniden gözden geçirildi. İstanbul geliştirme kümesidir. Her caminin tahminleri diğer altı camiden öğrenilen ağırlıklarla hesaplandı. Eşikler İstanbul sonuçlarına göre ayarlandı. Paris eğitimde ve eşik seçiminde kullanılmadı. Aynı yapının farklı kareleri ilişkili olabilir. Halıda ilk çizginin eğimi ±3° ve karenin orta dikeyindeki yüksekliği görüntü boyunun ±%4'ü içinde olmalıdır. Örnek bantlar tam sayım içermez. Ana niş için yatay tolerans genişliğin ±%12'sidir. Modelin mihrap önerdiği karelerde her zaman merkezi seçmek İstanbul'da 8, Paris'te 5 eşleşme verir. Paris'te merkez varsayımına üstünlük gösterilemedi. Simetrik kapılar, balkonlar ve ters açı yanıltabilir.

**Geometri**. Piksel düzeyinde parlaklık ve renk farkı çizgi izdüşümleri, yön gradyanı histogramları, iki taraflı simetri ve sınıf dengeli ridge regresyonu kullanılır. 17 yatay konum taranır. Mor çizgi yatay niş konumunu gösterir. Merkeze göre yatay bakış ofseti, odak ve yatay uzaklıktan bulunur. Olası duvar normali, iki düşeyden yerçekimi doğrultusunu ve üçüncü çizgiden duvar teğetini kestirir. Kameraya göre işaretli sapma ön duvar varsayımına bağlıdır. ± değeri simülasyon duyarlılığıdır. Gerçek azimut ve yerinde ölçülmüş doğruluk bu sette bulunmuyor. Fiziksel doğrulama öncesinde mihrap ya da kıble hükmü vermeyin.

**Tekrar üretim**. Node 22+ ve ImageMagick 7.1.1-43 ile çalışır. `public/atlas/samples10.json` içindeki img küçük resimlerini id.jpg adıyla ayrı dizine yerleştirin. `tools/frames10.json` tam giriş dosyasının SHA-256 değerini denetler. Wikimedia küçük resimleri yeniden oluşturursa dosya değişebilir. `tools/labels10.json` referans ölçülerini içerir. `node tools/train10.cjs /dosyalar --istanbul` yalnız geliştirme grubunu çalıştırır. `node tools/train10.cjs /dosyalar` modeli eğitir, ağırlıkları ve sonuçları yeniler. İki çevrimdışı örnek orijinal Commons küçük resimleridir, çizgiler ayrı bir katmandır.

- [Şehzade Camii · Dosseman](https://commons.wikimedia.org/wiki/File:%C5%9Eehzade_Mosque_mihrab_and_minbar_in_2008_0921.jpg) · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)
- [Paris Büyük Camii · Zairon](https://commons.wikimedia.org/wiki/File:Paris_Grande_Mosqu%C3%A9e_Innen_Gebetsraum_1.jpg) · [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)

## Yerel deneme

Repo kökünde Node 22 veya üzeri ve Python 3 ile çalıştırın.

```sh
node tests/atlas.cjs
node tests/harvest.cjs
node tests/optics.cjs
node tests/vision.cjs
node tests/atlas11.cjs
node tests/sources.cjs
python3 -m http.server 8080 --directory public --bind 127.0.0.1
```

[Atlas](http://127.0.0.1:8080/atlas/) · [Şehzade kesiti](http://127.0.0.1:8080/atlas/#7-15-ic) · [Kaynaklar](http://127.0.0.1:8080/atlas/#7-15-kaynak)

## Atlas 9

[İç kanıt kuyruğu](http://127.0.0.1:8080/atlas/#1-15-kanit) · [Sultanahmet kaynakları](http://127.0.0.1:8080/atlas/#2-15-kaynak) · [Şehzade kesiti](http://127.0.0.1:8080/atlas/#7-10-ic)

- Harita hareketinde işaretçi ve yazı öğeleri korunur. Dünya yedek haritası yakın şehirleri hücre dizininden okur. Ekrandan çıkan ve yüklenmiş karolar için bellek bütçesi telefonda yaklaşık 12 MiB, masaüstünde 24 MiB. Son karolar 45 saniye sonra temizlenir. Bu bütçe görüntüdeki karoları veya tarayıcının kendi önbelleğini kapsamaz. Çevrimdışı dünya sokak haritası sağlamaz.
- Çatı açıldığında model ve üç yön ortak kamera kullanır. Yakın ve geniş görünüm düğmesi halı ayrıntısını değiştirir. Web Worker hareket sırasında düşük çözünürlükte, durduğunda yüksek çözünürlükte çizer. Modelin boyutları, halı deseni ve renkleri temsilidir.
- İç kanıt kuyruğunda sekiz cami için Wikimedia Commons adaylarının son raporu gösterilir. Yerel taramada aynı yapılar için ek sonuçlar bulunabilir. Yeni tarama betiği public/atlas/harvest.cjs yalnızca Commons üst verisini okur. [Haftalık güncelleme adımları](COMMONS.md). Önceki scan.cjs başka kaynakları da destekler. Çalıştırma için Node 22+ gerekir.
- Dosya adı, konum ve kategori aday üretir. Yapı, tarih, lisans ve içerik filtrelerinden geçen görseller halı ve mihrap ipuçlarına göre önceliklendirilir. Fotoğrafın kullanılabilirliği, bakış yönü ve tarihsel geçerliliği insan incelemesine tabidir. Eksik ölçümler otomatik doldurulmaz.

## Atlas 8

[Şehir sıralaması](http://127.0.0.1:8080/atlas/#1-15-siralama) · [Şehzade raporu](http://127.0.0.1:8080/atlas/#7-10-rapor)

- Araçlar menüsünden 14 örnek şehir ve dizinden eklediğiniz şehirler aynı yarıçap ve tolerans ile hesaplanır. Başlangıç yarıçapı 5 km. Şehir sıralamasında varsayılan alt sınır 10 ölçümdür. 5, 10, 20 veya 50 seçilebilir. Sınır bir görüntüleme tercihidir, istatistiksel güven garantisi vermez. Eşit puanlar aynı sırayı paylaşır. Eşik altındaki şehirler ayrı listelenir.
- Şehre tıklayarak tarama başlatabilir, iki şehri karşılaştırabilir veya sonuçları indirebilirsiniz. Sıralama CSV dosyası seçilen filtreleri ve eşik altındaki satırları içerir. Örnekler şehir sınırlarının tamamını kapsamaz. Yapı ekseni geometrik tahmindir. Harita izinin yönü, içeride namaz kılınan yönü doğrulamaz.
- Raporlar seçili cami, şehir çevresi, harita alanı veya yüklenmiş atlas için hazırlanır. 1080 × 1080 PNG, çevrimdışı HTML (yazdırma ile PDF), JSON ve CSV çıktıları tarayıcıda oluşur. Harita bağlantısı konumu ve toleransı açar, tarayıcıya özgü verileri taşımaz.
- Paket kimlikleri ve ilave OSM kayıtları ayrı sayılır. Temiz pakette bağımsız minareler hariç 742 kayıt vardır. Sonraki taramalar, kayıtlı nesneler ve kısmi yanıtlar sayıyı değiştirebilir. Yeni rapora GPS noktası, elle girilen eksenler ve kişisel saf kanıtları eklenmez. Laboratuvarın kendi arşiv çıktısı ayrı bir işlemdir.

## Atlas 7

[İstatistik](http://127.0.0.1:8080/atlas/#1-15-analiz) · [Tarih](http://127.0.0.1:8080/atlas/#1-15-tarih) · [Pusula](http://127.0.0.1:8080/atlas/#7-15-pusula) · [İç kanıt](http://127.0.0.1:8080/atlas/#1-15-kanit)

- Atlas, İstanbul ve ekrandaki bölge için seçimi filtreleyip CSV indirebilirsiniz. Paket 744 nesne içerir. İki bağımsız minare analiz dışında tutulur. Yeni çevrimiçi kayıtlar ve önbellek toplamları değiştirebilir.
- years.js 25 Aralık 2026 tarihli Wikidata P571 ve P1619 alanlarını içerir. 392 farklı OSM Wikidata kimliği arasından 83 tanesinde tarih verisi bulundu. [Wikidata](https://www.wikidata.org/) yapılandırılmış veri lisansı CC0. Kuruluş ile açılış ayrı gösterilir. Tek bir kesin yılın bulunduğu 75 kayıt dönemlere ayrılır. 20 belirsiz veya birden fazla tarih ve 647 tarihsiz kayıt ayrı gruplarda kalır. Grafikte her dönemin kendi ölçüm dağılımı gösterilir. Yapının mevcut ekseninden geçmişteki ibadet yönü çıkarılamaz.
- Pusula seçilen noktada ve manuel modda başlar. Geçici cihaz konumu ve yön izni ayrı düğmelerden alınır. Yatay ekranda mutlak yön veya WebKit verisi, ekran dönüşü ve dairesel yumuşatma kullanılır. Manyetik sapma otomatik düzeltilmez. [W3C yön standardı](https://www.w3.org/TR/orientation-event/). Fiziksel iOS ve Android denemeleri gereklidir.
- İç kanıt sekmesinde dört pilot için Commons taraması başlatılabilir. Durum her yapı için ayrıdır. Tam yanıtlar 24 saat, kısmi yanıtlar otomatik tekrar öncesinde 15 dakika bekler. Adaylar doğrulanana kadar kayıtlı saf ölçümüne katılmaz. Uzaktaki haftalık işin etkinleştirilmesi ve API erişimleri aşağıda açıklanır.

## Karşılaştırma ve harita araması

[İstanbul ve Ankara](http://127.0.0.1:8080/atlas/#1-15-sehir) · [Şehzade ve Sultanahmet](http://127.0.0.1:8080/atlas/#7-15-kiyas)

- Şehirler için GeoNames merkezinden 1, 3 veya 5 km yarıçapta küresel mesafe kullanılır. Noktalar kuzey yukarı olacak şekilde gerçek uzaklığa ve başlangıç açısına yerleştirilir. Nokta, şehir ve bağımsız minareler yapı istatistiği dışındadır. Eksensiz cami kayıtları ayrıca sayılır. Çift sayıda ölçümde ortadaki iki değerin ortalaması alınır.
- Tolerans karşılaştırmaya özeldir. Şehir oranı, seçili eşik içinde kalan ölçülebilir dış eksenlerin payıdır. OSM nesne kimliğiyle tekrarlar ayıklanır. Farklı nesneler aynı tesisi temsil edebilir. Örneklem şehir geneline veya güncel saf yönüne genellenemez.
- Şehzade arşiv tahmini ve 3B görünüm aynı hesaplamayı kullanır. Kayıtlı ölçüm varsa önceliklidir. Çelişkili veya doğrulanmamış verilerde mor yön gizlenir. Temsili halı yönleri karşılaştırmaya girmez.
- Harita kaydırılınca 3 km çevredeki camiler yakınlık sırasıyla açılır. Yerel dizinde alternatif adlar, Arapça harekeler ve sınırlı yazım hataları desteklenir. Sonuçların devamı istek üzerine yüklenir.
- Overpass şehir taraması en fazla 65 OSM nesnesi alır. Eksik sonuç işaretlenir. Başarılı şehir sorguları tarayıcıda qible-area-snapshots-6 altında en çok 6 grup ve 450.000 karakterle sınırlıdır. 24 saati aşan gruplar bir sonraki yüklemede elenir. Serbest harita ve cihaz konumu sorguları bu alana yazılmaz. Kayıtlı paket ve oturumdaki veriler bağlantı kesildiğinde kullanılabilir. Harita karoları ve canlı sorgular dış hizmetlere bağlıdır.

## Geçiş durumu

- 504 İstanbul kaydı, ek 240 OSM kaydı, şehir araması, koordinat, yer imi, paylaşım, harita, uydu, sapma yoğunluğu, CSV ve GeoJSON dışa aktarma, bina ve saf ölçümleri yeni arayüzde çalışır.
- Eski qibla-interior-v1 ve qibla-manual-axis-v1 alanları aynı tarayıcı ve alan adından okunur. Yeni ölçümler qible-saf-3 alanında tutulur. Özel önizleme farklı bir alan adıdır.
- Şehir sıralaması ve paylaşım yeni arayüzde açılır. Eski araçlar ve idari bölgelere ait ek göstergeler tools yolunda korunur. Dinamik taramalar harita servisine bağlıdır.
- Üretime geçmeden cihaz yön sensörü, konum izinleri, harita sağlayıcı kotası, erişilebilirlik, eski ekranlarda dil değişimi ve mobil yatay görünüm sınanmalı. Arama ve harita hizmetleri için yüksek trafikte yönetilen servis veya kendi sunucunuzu kullanın. Nominatim sorguları yalnızca açık arama eylemiyle gönderilir.
- Çatı ve halılar temsili mimari geometridir. Mavi büyük daire başlangıç yönü, turuncu yapı ekseni, mor safın dik yönüdür. Şehzade için 2008 fotoğrafındaki varsayılan çizgiler kullanılır. Ölçüm yoksa +7° temsili örnek gösterilir. Bu örnekler kayda veya harita sınıflandırmasına eklenmez.

## Kaynak taraması

Kaynaklar bölümündeki anahtar, o tarayıcıda açılan her caminin Commons sonucunu 24 saat saklar. Tarayıcı kapalıyken çalışmaz.

```sh
node public/atlas/scan.cjs --ids 1,2,3,7 --providers commons,nearby --limit 8 --max-requests 48 --out adaylar.json
```

Dört pilot cami dışındaki yerler için uygulamadan atlas.json indirip komuta --catalog atlas.json ve seçili kimlikleri ekleyin. Raporu Saf analizi → Kaynak bul → JSON raporu yükle ile inceleyin. Önce doğru binayı, çekim dönemini, lensi ve mihrap yönünü doğrulayın. Sonuçlar doğrudan karar üretmez.

GitHub Actions taslağında yazma izni yoktur. İş akışı varsayılan dala alındıktan sonra önce elle test edin. Zamanlama için QIBLE_SCAN_ENABLED değişkenine true verin. Pazartesi 03.17 UTC, İstanbul saatiyle 06.17. QIBLE_IDS varsayılanı 1,2,3,7. QIBLE_PROVIDERS varsayılanı commons,nearby. İsteğe bağlı youtube,web,x,yelp kaynakları için ilgili GitHub Actions secrets adları YOUTUBE_API_KEY, BRAVE_SEARCH_API_KEY, X_BEARER_TOKEN ve YELP_API_KEY. Brave, herkese açık dizinlerdeki sayfaları tarar. Yelp işletme eşleşmesi sağlar. Hizmet kotalarını ve koşullarını kontrol edin. Anahtarları istemciye veya repoya eklemeyin.

Actions sonuç dosyası 7 gün saklanacak şekilde yapılandırıldı. Her koşu ayrı rapor üretir. Herkese açık bir repoda çıktıların da görünür olabileceğini hesaba katın. Raporu uygulamaya aktarmak inceleyen kişinin işlemidir. Kalıcı otomatik paylaşım için özel depolama ve onay servisi gerekir.

## Veri kaynakları

- [OpenStreetMap](https://www.openstreetmap.org/copyright) katılımcıları, ODbL. İstanbul arşivi ve Overpass yapı örnekleri. Global dosya seçili 13 şehirde merkez çevresinden alınmış sınırlı örnekler içerir.
- [GeoNames](https://download.geonames.org/export/dump/) cities15000, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Ad, seçili alternatif adlar, ülke kodu, koordinat ve nüfus.
- [Natural Earth](https://www.naturalearthdata.com/) 1:50m kara alanları, sadeleştirilmiş Web Mercator görünümü. Ayrıntı karolarına erişilemediğinde kullanılır.
- İstanbul haritası OpenFreeMap, OpenMapTiles ve OSM. Uydu Esri World Imagery. Fotoğrafların kaynak ve lisans bilgileri ilgili ekranlardadır. Süleymaniye kapağı temsili üretimdir.

## V12

Araçlar → Küresel tarama, 14 şehirdeki 734 yapının dönüşümlü Commons taramasını izler. Sekiz İstanbul yapısı için haftalık tarama ayrı sürer. [İşleyiş ve kısıtlar](GLOBAL12.md).

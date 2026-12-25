# Qible Atlas V14

## Harita

Varsayılan açık görünüm İstanbul merkezindeki yerel paketi ve dünya vektörlerini aynı paletle çizer. Gece ve uydu seçimleri ayrıdır. OpenFreeMap vektörlerinde transportation / ferry çizgilerini zeminden ayırıyoruz. Katmanlar → Deniz ulaşım hatları seçimi tarayıcıda saklanır. İstanbul merkezindeki yerel paketin hatları, aynı 100 karonun 45'inde bulunan geometrilerden gelir. Diğer bölgelerde kapsam ve yakınlaştırma düzeyi sağlayıcıya bağlıdır. Hatlar ulaşım tarifesi içermez. Dünya haritası çevrim dışıyken sade yedek haritaya döner.

Harita verileri © OpenStreetMap contributors (ODbL), OpenMapTiles, OpenFreeMap. Uygulama içindeki bağlantılar korunur.

## Görüntü analizi

Saf modeli V13 ile aynı. V14 deneysel mihrap filtresi yüzey dokusunu, pencere ve kapı gibi diğer nesne adaylarını, simetriyi ve saf desteğini karşılaştırır. Simetriden önerilen orta noktanın gerçek nişi gösterdiği varsayılamaz. İnceleme filtresinde iki sürümün ayrıştığı kareler seçilebilir. Tarama kuyruğunda iki sürümden herhangi birinin ürettiği aday korunur. Bu tarama, doğrulanmış iç yön kayıtlarına yazmaz.

| Geliştirme kümesi | Görünür mihrap | V13 eşleşme / öneri | V14 eşleşme / öneri | V14 saf eşleşmesi / görünür |
|---|---:|---:|---:|---:|
| İstanbul | 24 | 12 / 25 | 12 / 17 | 20 / 23 |
| Paris | 7 | 4 / 9 | 7 / 7 | 12 / 13 |

V13'ün kayıtlı çapraz doğrulama sonuçlarına yeni filtre uygulandı. İki şehir de filtre geliştirilirken görüldü. Paris'teki üç ek eşleşme simetri tahminidir. İstanbul'da iki yeni doğru ve iki kayıp var.

## Ayrı tutulan 200 görsel

Wikimedia Commons'taki 13 kategori sırayla örneklendi. Önceki 124 kaynakla aynı SHA-1 değerini taşıyanlar dışarıda bırakıldı. Kategori bir konum doğrulaması sağlamaz. Koleksiyonda dış cepheler, lambalar, detaylar, aynı sahnenin farklı kadrajları ve kategori hataları da var. Kareler birbirinden istatistiksel olarak bağımsız sayılamaz. Bu gruptan cami kaydı üretilmedi.

Filtre kuralları yeni görseller incelenmeden önce sabitlendi. Önizlemeleri tek geçişte görsel olarak işaretledik. Tahminler etiketlemeden sonra açıldı. Ayrı uzman doğrulaması bulunmuyor. Mihrap merkezi toleransı görüntü genişliğinin ±%12'si. 39 belirsiz kare dışarıda kaldı.

| 161 puanlanan kare | V13 | V14 filtresi |
|---|---:|---:|
| Görünen 17 mihrapta konum eşleşmesi | 9 | 4 |
| Görünmeyen 144 karede yanlış alarm | 38 | 24 |
| Puanlanan karelerde toplam öneri | 49 | 29 |
| Belirsizler dahil 200 karede toplam öneri | 71 | 43 |

Filtre bu sette gerçek mihrapları da eliyor. Bu nedenle otomatik ret uygulanmıyor. Saf görünen 34 karenin 13'ünde ve görünmeyen 138 karenin 24'ünde çizgi önerildi. 28 belirsiz kare bu ölçümün dışında. Burada sadece öneri varlığı sayıldı. Açı, konum ve coğrafi kıble doğruluğu puanlanmadı.

## Geometri ve test

Üstten görünüm iki düşey, bir zemin referansı, en az bir saf ve odak uzunluğu kullanır. Işınlar birim kamera yüksekliğindeki düzlemle kesiştirilir. Ufka yakın çözümler gizlenir. Piksel erişimi kısıtlıysa sadece çizgiler görünür. Farklı yükseklikteki referanslar, eğri lensler ve hatalı odak sonucu bozabilir. Birleştirilmiş ölçümlerde bir çekim grubunu çıkarmanın medyanı ne kadar değiştirdiği ayrıca gösterilir.

- Node ile tests altındaki her .cjs dosyasını çalıştır. 252 yapay projeksiyon için geri dönüşü ve saf açısını denetle.
- node tools/score14.cjs kayıtlı tahmin ve etiketlerden karşılaştırmayı yeniden hesaplar.
- node tools/benchmark14.cjs <89 klasörü> <35 klasörü> <200 klasörü> komutu ImageMagick 7 ile arşivi yeniden sınar. İlk grupta dosya adları id.jpg, diğerlerinde hash.jpg biçimindedir. SHA-256 kontrolleri içerik değişimini yakalar. Ayrıca 43 uygulama görseli çalıştırılır. Fotoğraflar repoya eklenmedi.
- tools/extra14.json kaynak ve lisans bilgilerini, tools/labels14.json sıfırdan başlayan önizleme sıra numaralarını, tools/audit14.json tahminleri içerir. results14.json geliştirme skorlarını ve ayrı test özetini taşır.

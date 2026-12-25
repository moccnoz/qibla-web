# V15 · Fotoğrafta mihrap merkezi

[DINOv2-S/14](https://huggingface.co/onnx-community/dinov2-small/tree/8b1f705a3a7f6f062f6bdd21986c1583d3ef105d) ağırlıkları sabit tutuldu. 336 × 336 girdinin 24 × 24 bölgesinden alınan 384 boyutlu vektörler normalize edildi. Üzerlerine İstanbul ve Paris’teki 89 kareden 31 niş kutusu, aynı karelerin arka planları ve 58 negatif kareyle bir lojistik sınıflandırıcı eğitildi. Yakın dikey bölgeler yumuşatıldı. Yatay konum tepe çevresindeki güçlü yanıtların ağırlıklı merkezidir. Halı ve simetri artık mihrap önerisi için ön şart taşımıyor. Saf hesaplaması V13 ile aynı.

Sekiz cami sırayla dışarıda bırakıldı. Geliştirme tahminlerinin F1 değerine göre 2,00 skoru seçildi. Skor bir olasılık ifade etmez. Fotoğraf adı, yer, saat ve kıble açısı modele verilmez. Uygulamanın örnek ekranları her caminin dışarıda kaldığı sonuçları gösterir. Diğer görsellerde 89 kareyle eğitilmiş tek sınıflandırıcı kullanılır. Testteki 200, 35 ve 64 kare bu eğitime ve eşik seçimine girmedi. Önceki 200 karedeki hatalar yöntem geliştirme sırasında incelendi. 64 yeni kare model sabitlendikten sonra etiketlendi.

## Sonuç

Eşleşme için etiketin yatay konumundan en fazla ±%12 görüntü genişliği fark kabul edildi. Yanlış alarm görünür mihrap bulunmayan karedeki öneridir. Konumu hatalı öneriler toplam öneriye dahildir. Sütunlar V13 / V14 / V15 sırasındadır.

| Grup | Puanlanan / tümü | Görünür | Eşleşen | Yanlış alarm | Toplam öneri |
|---|---:|---:|---:|---:|---:|
| İstanbul | 67 / 67 | 24 | 12 / 12 / 22 | 10 / 2 / 4 | 25 / 17 / 26 |
| Paris | 22 / 22 | 7 | 4 / 7 / 7 | 5 / 0 / 5 | 9 / 7 / 12 |
| V14 testi | 161 / 200 | 17 | 9 / 4 / 15 | 38 / 24 / 11 | 49 / 29 / 26 |
| Ek arşiv | 33 / 35 | 16 | 8 / 8 / 11 | 3 / 1 / 2 | 11 / 9 / 13 |
| Yeni kontrol | 51 / 64 | 6 | 2 / 0 / 4 | 13 / 9 / 4 | 15 / 9 / 9 |

388 ayrı Commons kaynağı ile 43 uygulama dosyası tarandı. Uygulama görsellerinde tekrarlar ve kapaklar bulunur. 54 belirsiz kare ve 43 uygulama dosyası skor dışında. 334 puanlanabilir kare kalır. Etiketler tek görsel incelemeye dayanır. Benzer kadrajlar, ikincil nişler ve kategori hataları vardır. Bu ölçüm mihrabın ana mihrap olduğunu veya coğrafi yönünü doğrulamaz.

## V14’ün kaçırdığı 13 kare

- #10, #54, #61, #85, #189 için V13 konumları doğruydu. V14 adayları eledi. Düşük ışık, yakın plan, avize, panorama ve pencere parlaması örneklerde görülüyor.
- #49 ve #74’te V13’ün %60 konumu sağdaki minbere kaydı. V15’in konumları %34 ve %27. Referanslar %32 ve %25.
- #21, #34, #47, #104, #109, #193’te eski iki sürüm de çekimserdi. Solda küçük nişler, kalabalık veya avizeyle örtülü duvarlar var.
- V15 yukarıdaki 13 hedefi yakaladı. #75 ve #156’da benzer sade, açık renkli nişler 1,51 ve 1,23 puanla eşik altında kaldı. Paris’te p1, p2, p9, p11 ve p16 karelerindeki sütunlar, kemerler ve kapı çevresinde yanlış alarmlar oluştu. Bu nedenle hiçbir otomatik aday doğrulanmış yöne dönüştürülmez.

## Yeniden üretim

- Node 22+, ImageMagick 7, Linux libseccomp, Python 3.12, numpy 2.3.5, Pillow 13, onnxruntime 1.32.0 ve scikit-learn 1.8.0 kullanıldı. Python işleminde ağ soketleri yerel kısıtla engellenir. Çalışma zamanı telemetrisi kapalıdır.
- dino15.json adresindeki dosya ayrı indirilir. SHA-256 eşleşmesi zorunludur. Ham fotoğraflar ve model ağırlıkları repoya eklenmez. JPEG dizinleri sırasıyla id.jpg ve kalan üç grupta hash.jpg içerir. Yeni kaynaklar tools/extra15.json içinde kayıtlıdır.
- `node tools/baseline15.cjs /yeni64` ile 64 yeni karenin eski tahminlerini hesapla.
- `python tools/benchmark15.py /tmp/eski /tmp/yeni /model.onnx /arsiv89 /ek35 /test200 /yeni64` tüm görselleri yeniden işler ve eğitim sonucunu denetler.
- `node tools/score15.cjs` ve `node tests/vision15.cjs` kayıtlı çıktıları doğrular. `--write` skor raporunu yeniler. `--feed` sadece donmuş 41 kaynağın pilot güncellemesinde kullanıldı.
- Otomatik tarama Linux üzerinde QIBLE_DINO15 veya ~/.cache/qible/dino15.onnx yerel modelini bulursa V15 kullanır. Ağırlık yoksa yeni kayıtlar V14 olarak etiketlenir. Önceden taranmış V15 satırları korunur. Zamanlanmış ortamda model kurulumu bu testte doğrulanmadı.
- Tarayıcıda hazır sonuç yoksa önce hızlı analiz gelir. V15 isteğe bağlı çalışır. ONNX Runtime Web ve model ilk çalıştırmada yaklaşık 36 MB indirir. Dosyaların özeti kontrol edildikten sonra görsel cihazdaki iş parçacığında işlenir. Tarayıcı ve Python ölçekleme yöntemleri küçük sayısal farklar üretebilir.

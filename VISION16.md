# V16 · Mihrap çevresi, saf desteği ve fotoğraf karşılaştırması

## Veri ve sınırlar

431 dosyada V15'in sabit DINOv2-S/14 öznitelikleri yeniden kullanıldı. 43 uygulama görseli tekrarlar içerebileceği için başarı ölçümüne girmedi. 388 farklı Commons kaydının 54'ünde mihrap etiketi belirsiz. Kalan 334 karede 70 görünür ana mihrap, 264 negatif var. Tek görsel etiketleme ve benzer çekimler nedeniyle bu sonuçlar yeni şehirler için garanti vermez.

İstanbul ve Paris geliştirme kümesidir. Sekiz cami sırayla dışarıda tutularak yeni sınıflandırıcılar eğitildi. Eşikler bu 89 karede seçildi. V14 ve V15 tahminleri kendi arşivlerinden geliyor. Diğer 299 kare sınıflandırıcılara eğitim örneği olarak verilmedi. Bunlar önceki değerlendirmelerde kullanılmıştı.

| Küme | Görünür | V15 eşleşme | V16 eşleşme | V15 boş karede alarm | V16 boş karede alarm |
|---|---:|---:|---:|---:|---:|
| İstanbul | 24 | 22 | 22 | 4 | 0 |
| Paris | 7 | 7 | 7 | 5 | 0 |
| Ek 35 | 16 | 11 | 10 | 2 | 0 |
| 200 | 17 | 15 | 13 | 11 | 6 |
| Son 64 | 6 | 4 | 3 | 4 | 2 |

Mihrap merkezi yatayda ±%12 toleransla ölçülür. Eğitim dışındaki 245 puanlı karede 39 görünür hedef var. 48 öneride 30 eşleşmeden 35 öneride 26 eşleşmeye geçildi. Son sette görünür bir hedef üzerindeki yanlış konum da hatadır. Boş kare alarmı sütununda yer almaz. İncelemeye düşen 13 adayın 4'ü doğru eşleşmeydi (ek 12, 200 grubunda 21 ve 104, son grupta 51). Paris p1 ve p2 sütun ve kemer, p9 ve p11 kapı, p16 avize ve kırpılmış duvar içeriyor. Bunlar görsel yorum, model yanıtının nedensel açıklaması sınırlı.

İnceleme kuyruğundaki dört doğru konumu tekrar kontrol ettik. Şehitlik’te niş kadrajı kaplıyor, Putra ve Kayrevan’da uzak hedef avize ve mimari öğelerin yanında küçük kalıyor. Kul Şerif’te güçlü ters ışık ve karanlık ön plan var. Bunlar yeni örnekleme için ipuçlarıdır. Eşikler bu örneklere göre değiştirilmedi.

## İşleyiş

- V15 puanı en az 2 olan konumun 3×3 ve 9×9 çevresi ile dört hücre yukarı ve aşağıdaki 5×5 bölgelerin ortalamaları birleştirilir. Merkez ve çevre için tek bir 1536 boyutlu lojistik sınıflandırıcı kullanılır. V14 merkezi ±%12 içinde destekliyorsa eşik 1,50, diğer durumlarda 2,25. Skorlar olasılık ifade etmez. Düşük puanlı V15 önerisi ikinci inceleme için saklanır.
- Etiketli bantların çevresindeki özniteliklerden zemin desteği öğrenilir. V13 geometrisinin her çizgisinden 24 noktada komşu üç hücrenin en yüksek puanı alınır. En az 10 noktada 0,5 desteği aranır. Yeni çizgi üretilmez. İlk kalan çizgide ±3° ve merkez yüksekliğinde ±%4 ile İstanbul 20/23, Paris 12/13 korunur. İstanbul'da 27 öneri 25'e düşer. 200 grubunda 28 belirsiz kare hariç 34 pozitiften 13'ü korunur. 138 negatifte alarm 24'ten 9'a iner. Burada sadece çizgi varlığı etiketli.
- Testte 20 karede iki aday birlikte var. Üç camide birden çok çekim günü var. Mevcut etiketlerde iki hedefin de eşleştiği kareler sayılınca 18 kare ve birden fazla gün içeren iki cami kalıyor. Duvar yönü ölçülmediği için otomatik coğrafi doğrulama yapılmaz. Kayıtlarda en az iki ayrı grupta kullanıcı tarafından doğrulanan ön duvar normali ve ona göre ölçülmüş saf yönü karşılaştırılır. Ortak dosya, video, adres veya gün tek grup sayılır. Çelişki ve geniş aralıklar sonucu durdurur. Bina ekseni 180° modunda kalır. Duvar ve saf aynı referansa bağlı olduğundan iki bağımsız pusula ölçümü sayılamaz. Belirsizlikler duyarlılık aralığıdır.
- Yeni yüklemede hızlı analiz V14, isteğe bağlı tam analiz V16. Otomatik tarayıcı mevcut QIBLE_DINO15 model yolunu kullanır. Model dosyası yoksa V14 etiketi korunur. Yerel analizde tek model geçişi her iki sınıflandırıcıyı besler. Zamanlama değişmedi.

## Yeniden üretim

V15 yönergeleriyle doğrulanmış iki önbelleği ve aynı kaynak görselleri hazırlayın. Linux çevrimdışı çıkarım kısıtlaması korunur. Gruplar dosya sırasına ve kimliklerine göre denetlenir.

```sh
node tools/frames16.cjs "$ARCHIVE" "$EXTRA" "$BLIND" "$FRESH"
OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python3 tools/train16.py "$CACHE" "$FOLDS"
node tools/verify16.cjs "$CACHE" "$NEWCACHE" "$FOLDS"
node tools/score16.cjs
node tests/vision16.cjs
```

Yeni ağırlık ve puanları yazmak için verify16 ve score16 komutlarına --write eklenebilir. score16 için --feed yalnızca kayıt kimlikleri eşleşen sabit test arşivinde kullanılmalıdır. Günlük yeni kayıtlar harvest12 üzerinden işlenir.

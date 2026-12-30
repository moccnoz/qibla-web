# Qible V94 · Saf analizi ve geliştirme planı

## Ölçümleri nasıl okumalı?

Kıble, seçilen konumdan Kâbe’ye giden büyük dairenin gerçek kuzeye göre başlangıç yönüdür. Bina dış sınırından çıkarılan eksenin iki ucu vardır. Harita, yapıyı çevreleyen dikdörtgenin kıbleye daha yakın eksenini seçer. Dolayısıyla haritanın küçük bir fark göstermesi içerideki ibadet yönünü doğrulamaz.

| Ölçüm | Nasıl hesaplanır? | Nasıl yorumlanır? |
|---|---|---|
| Bina ekseni ile kıble | 180° periyotta en küçük mutlak fark | 0–90° arasında geometrik fark |
| Saf çizgisi ile duvar çizgisi | İki düşey, yatay duvar çizgisi, odak bilgisi ve zemin izdüşümü | Göreli açı. Artı değer saat yönünde dönüşü gösterir. |
| İbadet yönü ile kıble | Kuzeye bağlı iki yönün 360° periyotta en küçük mutlak farkı | 0–180° arasında yön farkı. Ters yön korunur. |
| İbadet yönü ile bina ekseni | Ölçülen yönün bina ekseninin iki ucundan en yakınına farkı | İç düzenin dış geometriye göre farkı |

Saha ölçümünde mihraba bakarken soldan sağa ölçülen saf çizgisinden 90° çıkarılır. Doğrudan ibadet yönü ölçülmüşse bu dönüş uygulanmaz. Kullanıcı ölçüm hatasını ayrıca girer. Fotoğrafta verilen ± değer, çizgilerin ve kamera parametrelerinin değiştirilmesiyle hesaplanan duyarlılık aralığıdır. İstatistiksel güven düzeyi veya sahada doğrulanmış hata oranı sayılmaz.

## Fazlar ve çıkış ölçütleri

### Faz 1 · Ölçüm ayrımı — V92’de uygulandı

- Haritada bina farkını, analizde ibadet yönünü ve ibadet yönünün kıbleye farkını ayrı göster.
- Çatı, kapı ve ibadet yönü etiketlerinin dış geometriyi döndürmesini engelle.
- Bağımsız referansı bulunmayan eski fotoğraf kayıtlarını sakla ve coğrafi sonuçtan çıkar. Şehzade arşiv örneğini karşılaştırma ve 3B ekranında gerçek bir ölçüm olarak kullanma.
- **Çıkış ölçütü** — Sahadan yeni yön girildiğinde bina ekseni sabit kalır. 359° ile 1° arasındaki yön farkı 2°, ters yön farkı 180° çıkar. Kaynak yoksa ibadet yönü alanında “—” görünür.

### Faz 2 · Otomatik saf adayları — V92’de ilk sürüm uygulandı

- Aynı fotoğraftaki çizgileri gerçek görüntü boyutuyla karşılaştır. Görünür ortak alanı kısa, birbirini kesen veya aynı dar şeridi temsil eden çizgileri bağımsız iki saf sayma.
- En az iki uyumlu çizgi, 35 mm eşdeğer odak bilgisi, iki düşey ve bir duvar referansı varsa perspektifi çöz. Zemin izdüşümü başarısızsa, çözüm kararsızsa veya duyarlılık 12° üstündeyse açı üretme.
- Her fotoğrafın piksel eğimini kendi kamera açısında değerlendir. Arşiv çizgileri kullanıldığında kaynağı ayrıca göster.
- **Çıkış ölçütü** — Aynı çizginin ters sırada girilmiş kopyası, kesişen çizgiler ve birbirinden kopuk parçalar tek başına ölçüm oluşturamaz. İnternete bağlanmadan yerel fotoğraflar ve yapay perspektifler test edilebilir.

### Faz 3 · Saha doğrulaması ve çoklu fotoğraf — kare karşılaştırması hazır, saha doğrulaması açık

- Bina dış sınırları ile halı düzeni farklı olan camileri de kapsayan ayrı bir doğrulama kümesi hazırla. Her konumda bağımsız kuzey referansı, çekim tarihi, odak bilgisi ve ölçüm belirsizliği kaydet.
- Aynı gün, kare, dosya veya videodan türetilmiş tekrarları tek grupta tut. V92’deki mevcut birleştirme kuralını saha sonuçlarıyla denetle. Tek fotoğrafı kesin coğrafi sonuç olarak gösterme.
- **Çıkış ölçütü** — Görünür safı yakalama oranı, yanlış çizgi kabul oranı, sonuç üretilemeyen örnek oranı ve ölçülebilen yönlerde medyan ve yüzde 90 açısal hata ayrı raporlanır. Aynı cami hem ayar hem değerlendirme grubuna girmez.

### Faz 4 · Fotoğraf bulma ve mobil inceleme

- Kullanım koşulları uygun kaynaklarda iç mekân fotoğrafı kapsamını genişlet. Aynı kareyi farklı boyutlarda tekilleştir. Birden fazla fotoğraf varsa kaynakları yan yana karşılaştır.
- Fotoğraf üzerinde dikey, duvar ve saf çizgilerinin neden kabul edildiğini veya elendiğini göster. Düşük bağlantı hızında tekrar deneme ve yerel fotoğraf seçme akışlarını test et.
- **Çıkış ölçütü** — Eksik odak, eksik referans, kopan bağlantı ve yanlış yapı senaryolarında anlaşılır uyarı görünür. Küçük ekranlarda fotoğraf ve işaretleme araçlarına erişilebilir.

### Faz 5 · Tarihsel künyeler

- Belediye, vakıf ve müftülük kayıtlarında kaynak sürümünü ve yapı kimliğini izle. İnşaat, ibadete açılış ve restorasyon tarihlerini ayrı koru. Aynı isimli camilerde ad benzerliğini tek başına yeterli sayma.
- **Çıkış ölçütü** — V91 tabanına göre gerçekten yeni bilgi gösteren künye sayısı, kimlik uyuşmazlıkları ve kaynak çelişkileri raporlanır.

### Faz 6 · Şehir ve ilçe istatistikleri

- Geometrik ekseni olan yapıları, yalnız fotoğraf adayı bulunanları ve bağımsız yön ölçümü olanları farklı paydalarda say. Kapsamı düşük bölgeleri belirt.
- **Çıkış ölçütü** — Bir şehir veya ilçenin oranı, aynı filtreyle listelenen yapı sayılarından yeniden hesaplanabilir. Ölçümü olmayan camiler doğru ya da hatalı ibadet yönü sınıfına eklenmez.

## V94 · Odak bilgisi ve çekim tarihi

- Wikimedia Commons aramasında çekim tarihi, geçerli ve çelişkisiz olduğunda fotoğrafa bağlanır. Süleymaniye’de fotoğraf sırasına bağlı tarih ataması kaldırıldı. Aynı kaynak kimliğiyle gelen bilgiler birleştirilirken eksik alanlar tamamlanır.
- JPEG, PNG ve WebP dosyalarındaki EXIF bölümünden yalnız 35 mm eşdeğer odak etiketi okunur. Yerel dosya tarayıcıda kalır. GPS, cihaz ve çekim tarihi bu okuyucudan alınmaz.
- Fiziksel odak uzunluğu tek başına 35 mm eşdeğeri kabul edilmez. Wikimedia kayıtlarında iki eksenin sensör çözünürlüğü ve birimi varsa, görüntü köşegeniyle 36 × 24 mm referans köşegeni karşılaştırılarak bir tahmin sunulabilir. Yeniden boyutlandırma ve kırpma bu tahmini bozabilir. Tahmin ölçüm alanına otomatik yazılmaz.
- Uzun kenar kısa kenarın iki katını aştığında otomatik açı çözümü durur. Bu, kırpma ihtimaline karşı seçilmiş bir ürün eşiğidir. Fotoğrafın kesin olarak kırpıldığını göstermez. Laboratuvarda doğrulanmış eşdeğer odak elle girilebilir.
- [Süleymaniye, José Luiz](https://commons.wikimedia.org/wiki/File:Interior_of_S%C3%BCleymaniye_Mosque_(3).jpg) için 15 Eylül 2011 tarihli kayıttan 44,2 mm tahmin edildi. [Takeaway’in Süleymaniye karesinde](https://commons.wikimedia.org/wiki/File:S%C3%BCleymaniye_mosque_interior_Istanbul_Turkey.jpg) 19 Eylül 2007 tarihli kayıtta 25 mm eşdeğer mevcut. 1280 × 505 boyutlu bu kare için kadraj uyarısı gösterildi. [Şehzade, Giovanni Dall’Orto](https://commons.wikimedia.org/wiki/File:DSC04626_Istanbul_-_Sehzade_camii_-_Foto_G._Dall%27Orto_29-5-2006.jpg) kaydında yalnız fiziksel 8 mm odak bulundu.
- 13 yerel karede 6 yetersiz çizgi, 3 kararsız perspektif, 1 geniş kadraj, 1 eksik odak, 1 doğrulanmamış odak tahmini ve 1 göreli açı elde edildi. V93’e göre otomatik açı sayısı aynı kaldı. Bağımsız saha yönü eklenmedi.

## V93 · Kare karşılaştırması ve doğrulama

Analiz ekranı, bina ekseninin kıbleye en yakın ucundan kıbleye dönüşü gösterir. Saat yönü ifadesi harita üzerindeki dönüşü anlatır. Kişinin bulunduğu yerde hangi yöne dönmesi gerektiğini belirtmez. Fark yuvarlandığında 0° veya 90° oluyorsa dönüş yönü yazılmaz.

Fotoğraf listesinde her karenin çizgi sayısı, kaynağı, varsa tarihi ve açı elde edilememe nedeni bulunur. Kareye dokununca aynı görüntü ve aynı çizgiler açılır. Örnek çizimleri geri yüklemek ayrı bir işlemdir. Otomatik duvar çizgisi kontrol edilip yeniden işaretlenmeden ölçüm kaydedilemez. Çekim grubu sayısı yalnız göreli açısı hesaplanabilen tarihli kaynakları kapsar. Aynı tarih, dosya, video veya kaynakla bağlanan kareler bir kez sayılır. Farklı duvarlara ait olabilecek açılar ortalanmaz.

### Piksel testi

V92 testinin iki yerel JPEG için atladığı odak bilgisi arşiv manifestosundan alındı. Güncel testte 13 kareden 7’sinde en az iki uyumlu çizgi bulundu. Üçünde odak eksik, üçünde perspektif kararsız. Paris p7 karesinin saf–duvar farkı yaklaşık −0,04° çıktı. Kalan 6 karede çizgi yetersiz. Tek sonuç sahada doğrulanmadı. Bu değişim test girdilerinin düzeltilmesinden kaynaklanıyor.

### Arşiv filtresi testi

Sekiz camiye ait 89 karede results23.json dosyasındaki önceden üretilmiş çizgilere yeniden filtre uygulandı. Görüntü boyutları bulunmadığı için en/boy oranları 0,5, 2/3, 1, 1,5 ve 2 olarak ayrı ayrı denendi. Sonuçlar arşiv etiketlerine göre hesaplandı.

| Gösterge | Sonuç |
|---|---|
| Görünür saf bulunan 36 karede eşleşen aday | 28–29 (%77,8–80,6) |
| Görünür saf bulunan karede yanlış aday | 2/36 |
| Saf görünmeyen karede yanlış aday | 2/53 (%3,8) |
| Yeterli çizgi çifti olmayan kare | 56–57/89 |

Bunlar aynı arşivdeki adayların filtrelenmesine ait sonuçlardır. Yeni camilerde gerçek yön doğruluğunu ölçmez. Sıradaki doğrulamada camileri ayar ve değerlendirme gruplarına ayırıp her çekim için gerçek boyut, odak, bağımsız kuzey ve saha belirsizliği kaydedilmeli. Açısal hata için henüz bağımsız saha verisi yok.

## V92 test bulguları · Odak bilgisi sayıları V93’te güncellendi

Doğrudan görüntü işleyicisi 13 yerel kareden 7’sinde iki veya daha fazla uyumlu çizgi adayı buldu. Bu 7 karede 5 odak eksikliği ve 2 kararsız perspektif nedeniyle yalnız piksel taramasından güvenilir bir saf–duvar açısı üretilemedi. Altı karede yeterli çizgi yoktu. Bu sayılar doğruluk oranı değildir.

Şehzade Camii örneğinde aynı dosya kimliğiyle kayıtlı arşiv çizgileri kullanıldığında saf–duvar farkı +1,1° ±5,0° çıktı. Örnek ekranındaki elle tanımlı çizimler farklı bir çizgi kümesidir. İki sonuç da coğrafi ibadet yönü sağlamaz. Kaynak görsel [Dosseman, Wikimedia Commons, 2008](https://commons.wikimedia.org/wiki/File:%C5%9Eehzade_Mosque_mihrab_and_minbar_in_2008_0921.jpg), [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

Sentetik perspektiflerde −12°, −5°, 0°, +5° ve +12° göreli açılar geri elde edildi. Tarayıcı testinde örnek olarak girilen 241,6° saf doğrultusu 151,6° ibadet yönüne çevrildi. Bu deneme gerçek bir camiye ait saha kaydı değildir. Gerçek cihaz ve bağımsız saha doğrulaması Faz 3 kapsamındadır.

## Çalıştırma

Proje kökünde Node.js ile aşağıdaki testler çalıştırılır. Tarayıcı testleri Playwright ve Chromium gerektirir. Dış istekler engellenir ve yerel uygulama dosyaları kullanılır.

```sh
node tests/geometry92.cjs
node tests/archive93.cjs
node tests/camera94.cjs
node tests/rows92.cjs
node tests/profile89.cjs
python3 -m http.server 8080 --directory public --bind 127.0.0.1
```

Önizleme için [Türkçe haritayı](http://127.0.0.1:8080/tr/) açın. Yayın kökü public klasörüdür.

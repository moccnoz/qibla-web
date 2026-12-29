# Qible V90 künye kapsamı

V90, V89 üzerine kuruldu. Çalıştırma yönergesi aşağıda. Canlı tarama kapalıyken de uygulama kendi sunucusundan profiles90.json paketini yükler.

## Kapsam ve sınırlar

V89 ulusal paketindeki OSM anahtarı ve Wikidata kimliği eşleşmiş yapılardan 576 Türkçe ve 201 İngilizce Vikipedi madde başlığı tarandı. Yalnızca aynı Wikidata kimliğini taşıyan sayfalardaki tekil cami ve dinî yapı bilgi kutuları işlendi. Türkçe önceliklidir. İngilizce bilgi kutusu eksik alanları tamamlar. Tarih, mimar ve bani bilgileri serbest metinden tahmin edilmez. Tek yıl olarak okunamayan tarihler ve 120 yılı aşan başlangıç ile bitiş çiftleri bu aktarımda atlandı.

496 yapı için ek alan çıkarıldı. Türkiye envanterindeki önizleme nesneleriyle yapılan Chromium testinde 442 künyede toplam 936 ek alan görüntülendi. Bunların 288'inde en az bir tarih, mimar veya bani alanı görüntülendi. 54 kayıtta önceki kaynakların önceliği nedeniyle yeni alan gösterilmedi. Canlı kaynaklar ve haritadaki daha zengin nesneler farklı sonuç verebilir. Ulusal pakette başlık dışında bilgi taşıyan kayıt sayısı 589'dan 797'ye, tarih, mimar veya bani bilgisi taşıyan kayıt sayısı 212'den 384'e çıktı. Bu rakamlar 78.354 kaydın tamamının tarihsel olarak doğrulandığı anlamına gelmez.

Her ek değerin yanında [Türkçe](https://tr.wikipedia.org/) veya [İngilizce Vikipedi](https://en.wikipedia.org/) madde sürümüne bağlantı bulunur. Bilgi kutularından sadeleştirilmiş veriler [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) kapsamında sunulur. Madde sürümü ile kimlik eşleşmesi kontrol edildi. Tarihsel iddialar bağımsız arşiv belgeleriyle karşılaştırılmadı.

## Yenileme ve test

Veri toplama paket hazırlanırken yapılır. Her seçimde yeniden Vikipedi bilgi kutusu indirilmez. V89 tabanını güncellemek için önce tools/profiles89.py çalıştırılabilir. Sonra proje kökünde Python 3 ve mwparserfromhell 0.7.3 ile aşağıdaki komutu çalıştırın. Güncel maddeleri almak için boş bir önbellek dizini kullanın.

```sh
python3 tools/wiki90.py ../wiki90-cache
node tests/profile89.cjs
```

Test için Playwright ve Chromium gerekir. V90 testinde harita listesindeki 3.721 kayıt ile Türkiye envanterinden 4.123 örnekte künye tablosu hatasız oluşturuldu. Kümeler kesişebilir. Ayrıca Aksaray Ulu Camii örneğinde iki dildeki kaynak sürümleri, hızlı seçim, çakışan kimlik ve özel erişim kontrolleri sınandı.

---

# Qible V89 künye incelemesi

Bu çalışma V88 sürümünün 1eda0ce kaydı üzerine hazırlandı. Yerel önizleme için depo kökünde `python3 -m http.server 8080 --directory public --bind 127.0.0.1` komutunu çalıştırıp [Türkçe haritayı](http://127.0.0.1:8080/tr/) açın. Yayın kökü public klasörüdür.

## Veri kapsamı

profiles89.json, tr20 ve tr21 envanterleriyle İstanbul künye paketlerindeki kimlikleri kullanır. Wikidata kayıtlarında cami sınıfı, koordinat yakınlığı ve varsa OSM yol kimliği denetlenir. Uygulama ek olarak nesne türü, numarası, erişim, 45 metre konum sınırı ve Wikidata kimliği uyumunu kontrol eder. Fotoğraflar yön ölçümüne dönüştürülmez.

1.993 farklı Wikidata kimliği sorgulandı. 1.934 yapı eşleşmesinin 850 tanesinde ek alan veya madde başlığı var. 589 tanesinde başlık dışında en az bir alan bulunuyor. 212 tanesinde kuruluş, açılış, mimar veya bani alanlarından en az biri dolu. Bu sayılar paket kapsamını gösterir. Önceden var olan verilerle kesişim vardır.

Wikidata P571 kuruluş, P1619 açılış, P84 mimar, P88 bani, P149 üslup, P186 malzeme, P1435 koruma durumu ve P137 işletici için kullanılır. Farklı evreleri gösteren tarihler ayrı tutulur. Kayıtların tarihsel doğruluğu tek tek denetlenmedi. Türkçe etiket bulunmadığında İngilizce kullanılır. Canlı sonuçların dili değişebilir.

Kaynaklar [Wikidata](https://www.wikidata.org/wiki/Wikidata:Licensing) ve [OpenStreetMap](https://www.openstreetmap.org/copyright). Veri paketini yeniden oluşturmak için depo kökünde `python3 tools/profiles89.py` çalıştırılabilir. Bu işlem herkese açık Wikidata API'sine bağlanır.

## Testler

Playwright ve Chromium kurulu bir ortamda proje kökünden `node tests/profile89.cjs` çalıştırılır. Bu test dış ağ yanıtlarını engeller. 3.720 yüklü kayıtta ve Türkiye envanterinden örneklenen 4.123 kayıtta tablo oluşturma sınandı. İki küme kesişebilir. Ayrıca hızlı seçim, kimlik uyuşmazlığı, kapalı canlı tarama, bilinmeyen sapma, 320 ve 390 piksel mobil genişlikleri ve 1366 piksel masaüstü görünümü kontrol edildi.

Ayrı bir canlı kaynak testinde Süleymaniye ve Sultanahmet için OSM ile Wikidata, Sultanahmet için Vikipedi yanıtı alındı. Fotoğraf servisleri bu testte engellendi. Gerçek cihaz pusulası, tüm diller ve tüm kaynakların erişilebilirliği test kapsamı dışındadır.

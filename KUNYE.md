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

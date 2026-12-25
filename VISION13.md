# Qible Atlas V13 · Saf çizgileri

Araçlar → Görüntü analizi → Paris. Üç eski hata ve bir açık örnek doğrudan açılabilir. V12'nin algılayıcısı V11 ile aynıydı. Fotoğraf üzerindeki eğim coğrafi yön değildir. Bu modül doğrulanmış saf yönü üretmez.

## Aynı referanslarla karşılaştırma

| Arşiv | Etiketli saf | V12 doğru / öneri | V13 doğru / öneri | Çizgisiz karede öneri |
|---|---:|---:|---:|---:|
| İstanbul (67) | 23 | 16 / 27 | 20 / 27 | 7 → 4 |
| Paris (22) | 13 | 4 / 5 | 12 / 12 | 1 → 0 |
| Toplam | 36 | 20 / 32 | 32 / 39 | 8 → 4 |

İlk çizginin eğim farkı en çok 3°, görüntü ortasındaki dikey farkı kare yüksekliğinin en çok %4'ü. Yanlış öneri sayısı, yanlış konumları da içerir (12 → 7). İstanbul'da her cami dışarıda tutularak diğer altı camiyle eğitilen model kullanıldı. Paris ağırlık eğitiminde yoktu. Karar kuralları bu arşive bakılarak geliştirildi. Bu sonuçlar bağımsız doğrulama veya sahada kıble doğruluğu ölçümü değildir. Mihrap modeli ve onun önceki zemin girdisi korunur.

## Paris hata incelemesi

V12'de son doku eşiği 0,22 idi. #p5, #p17 ve #p20 için yaklaşık 0,34, 0,36 ve 0,27 ölçüldü. Üçü de zemin sınıflayıcısının kapısından da geçemiyordu. Doğruya yakın çizgiler geometri aşamasında zaten mevcuttu. Dar halı ile yoğun duvar aynı bölgede değerlendiriliyordu. V13 en alttaki %4,5'lik şeridi daha üstteki dokuyla karşılaştırır. Çizgi boyunca 12 kesitte, 1, 2 ve 4 piksel aralıklarla parlaklık ve renk farkının tutarlılığını ölçer. Perspektifli çizgileri sıralar, zayıf desteği eler. Sütunlar ve keskin perspektif nedeniyle #p18'de güvenilir aday yoktur.

Paris'te uzun kenar 480 pikselde 12, 420 pikselde 10, 360 pikselde 8 doğru eşleşme bulundu. Küçük boyutların her birinde bir hatalı öneri var. Üç hedef her boyutta eşleşti.

## Yeniden çalışma

Node 22+, ImageMagick 7. Repo kökünde `node tools/benchmark13.cjs /arsiv89 /ek35 --scales` çalıştırılır. İlk dizinde samples10.json içindeki id.jpg, ikinci dizinde tools/extra13.json içindeki hash.jpg beklenir. SHA-256 kontrolleri farklı küçük resimleri reddeder. Görseller repoya eklenmez. `--write` yalnızca sabit ölçüm raporlarını yeniden üretir. İlk pilot için kullanılan `--refresh-feed` tüm kimlikler bu testte bulunduğunda kullanılabilir. Yeni tarama verisi geldikten sonra normal güncellemeler için GLOBAL12.md izlenir.

tools/audit13.json çalışma anındaki tam model ile 89 + 35 ayrı kaynak ve ayrıca uygulamadaki 43 yerel dosyanın karşılaştırmasını saklar. Yerel dosyalarda dış mekan, kapak ve tekrarlar vardır. Her satırda kaynak, eski ve yeni işaretler yer alır. 1 saf, 2 mihrap, 3 her ikisi, 0 bulgu yok. Ek 35 kaynağın 13'ü saf adayıdır. Bunlar ve yerel dosyalar etiketli ölçüme katılmaz. Tam modelin sonuçları cami dışarıda tutulan testten farklı olabilir.

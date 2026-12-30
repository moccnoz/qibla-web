# Qible V95 · Cami sıralaması

Araçlar → Cami sıralaması ile açılır. Arama genel sıra numarasını korur. Aynı değere sahip yerler aynı sırayı paylaşır. Bir satıra basınca ayrıntılar ve kaynaklar açılır. CSV düğmesi etkin kapsam filtresiyle tüm listeyi indirir. Arama ve sayfalama dışa aktarılan listeyi daraltmaz.

- Ülkeler ve bölgeler için Qible kaynak havuzundaki ayrı cami alanı kullanılır. Mescitler toplama eklenmez. Toplamı bilinmeyen yerel örnekler ve askıdaki kaynaklar dışarıda tutulur. Kaynaklar farklı yılları, kayıt kurallarını ve eksik harita kapsamlarını içerir. Kısmi kayıtlar ve tahminler gizlenebilir. Bu liste kesin bir dünya sayımı olarak yorumlanmamalıdır.
- Türkiye illeri için Qible envanterindeki cami sayısı kullanılır.
- Dünya şehirleri için metros87 ve trCities88 veri kümelerindeki merkez noktalarının 5 km çevresindeki OpenStreetMap kayıtları kullanılır. Kapsam kısmi, tekrarlar mümkündür. Belediye sınırları, ibadet yeri türleri ve aktif kullanım doğrulanmamıştır. Sıralamaya GeoNames kimliği ve ülkesi eşleşen başkentler, birinci düzey idari merkezler ve Türkiye dışındaki ikinci düzey merkezler alınır. Türkiye için il düzeyi tercih edildi. Karşılaştırma daha geniş yer listesini korur.

## Veri ve yeniden üretim

Harita için [Natural Earth](https://www.naturalearthdata.com/) kamu malı sınırları sadeleştirildi. Küçük bölgeler nokta ile gösterilebilir. Haritada olmayan yerler listeden aranabilir. Kent filtresi [GeoNames](https://www.geonames.org/) cities15000 listesinden türetildi, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Konum sayımları © [OpenStreetMap katkıcıları](https://www.openstreetmap.org/copyright).

```sh
python3 tools/stats95.py ne_110m_admin_0_countries.geojson cities15000.zip ne_50m_admin_0_countries.geojson
node tests/stats95.cjs
```

Sınır dosyaları [Natural Earth GeoJSON deposundan](https://github.com/nvkelso/natural-earth-vector/tree/master/geojson), şehir dizini [GeoNames indirme sayfasından](https://download.geonames.org/export/dump/) alınmıştır. İşlenmiş JSON dosyaları projede yer alır. Test için Playwright ve Chromium gerekir.

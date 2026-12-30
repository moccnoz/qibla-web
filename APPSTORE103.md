# Qible • iPhone ve iPad için yayın değerlendirmesi

**Karar** — Mevcut web uygulaması iOS geliştirmesinde kullanılabilir. App Store’a yüklenebilir bir iOS uygulaması henüz yok. Yayın için en uygun ilk adım, mevcut analiz araçlarını koruyan ve konum ile yön ölçümünü iOS üzerinden yapan bir TestFlight sürümü.

## Neden yerel uygulama?

Apple [4.2 ve 5.1 inceleme kurallarında](https://developer.apple.com/app-store/review/guidelines/) uygulamanın sunduğu işlevi ve kişisel veri kullanımını değerlendiriyor. Qible’ın yön karşılaştırması ve saf analizi faydalı işlevler. Tek ekranlı bir web görünümünde yalnızca qible.app'i açmak 4.2 açısından riskli. İnceleme sonucunu Apple belirler.

Depoda HTML, JavaScript ve veri paketleri var. Xcode projesi ve imzalı iOS paketi bulunmuyor. Geliştirme bilgisayarında Xcode 26.5 ve iPhoneOS SDK 26.5 görüldü. Bunlar [Apple'ın yayımladığı Xcode 26 ve SDK 26 alt sınırını](https://developer.apple.com/support/upcoming-requirements/requirement-20260428a/) karşılıyor. Başvuru gününde [güncel koşullar](https://developer.apple.com/support/upcoming-requirements/) yeniden kontrol edilmeli.

## İlk sürümün kapsamı

1. SwiftUI ile iPhone'da harita ve alt kart, iPad'de yan yana liste ve harita. Mevcut fotoğraf analizini paketlenmiş web bileşeni olarak koru. Tek hesaplama kaynağı kullan ve aynı koordinatla her iki sürümü karşılaştır.
2. Core Location üzerinden yalnızca kullanım sırasında konum iste. İzin reddedilirse harita merkezinden devam et. Pusula bulunmayan cihazlarda yön ölçümü yerine kuzeye göre hesaplanan açıyı göster. Geçersiz yön okumalarını kaydetme. [Apple’ın konum yetkilendirmesi](https://developer.apple.com/documentation/corelocation/requesting-authorization-to-use-location-services)
3. İlk yerel özellik olarak **Çevrimdışı şehir paketi** sun. Kullanıcı şehrini seçsin, cami adları, konumlar, mevcut lisanslı görseller ve künyeler cihazda saklansın. İndirme boyutu, güncelleme tarihi ve silme seçeneği görünsün. Harita altlığı için çevrimdışı kullanım hakkı doğrulanmadan toplu indirme yapma. Altlık yoksa mesafe sıralaması ve kıble hesabı çalışsın.
4. Fotoğraf seçimi için iOS fotoğraf seçicisini kullan. Kayıtlı yerler ve saf ölçümleri yerel olarak saklansın. Kaynak gösterimi ve aday etiketi çevrimdışı da korunsun.

## Başvuru öncesi kontrol

- App kimliği, Apple Developer üyeliği, imzalama, ikonlar, destek sayfası, uygulama içi ve mağaza gizlilik bağlantısı, ekran görüntüleri ve inceleme notları hazırlanmalı.
- Mevcut sayfa Google Analytics betiği yüklüyor. iOS sürümünde başlangıçta bu betiği dışarıda bırakmayı öneriyorum. Konum, harita altlığı, fotoğraflar, tanılama ve harici navigasyon isteklerinin gerçek ağ trafiğini kayıt altına al. [App Privacy beyanını](https://developer.apple.com/app-store/app-privacy-details/) gerçek işlemlere göre hazırla. Üçüncü taraf SDK’larını, takip ve izin gereksinimlerini ayrıca denetle.
- Cami ziyaretleri ve kaydedilen yerler hassas tercihler hakkında bilgi verebilir. Analitik olaylara yer adı, kimlik, konum ve arama metni ekleme.
- Fiziksel iPhone ve iPad’de tam, yaklaşık ve reddedilmiş konumu, yön doğruluğunu, çevrimdışı açılışı, büyük yazıyı, VoiceOver’ı, ekran döndürmeyi ve iPad bölünmüş görünümü dene.

## Sonraki özellikler

**Saha doğrulaması** için kullanıcı eksik isim veya fotoğrafı bir kayıtla eşleştirip cihazında taslak olarak saklayabilsin. Birden çok kaynağın uyuşup uyuşmadığı, fotoğraf lisansı ve çekim tarihi gösterilsin. Herkese açık paylaşım devreye girerse moderasyon, bildirme ve silme süreci kurulmalı.

**Yol üzerindeki camiler** için kullanıcı iki nokta seçsin. Rota verisi varsa sapma süresiyle sırala. Yalnızca coğrafi mesafe biliniyorsa süre tahmini verme.

**Erişilebilirlik filtreleri** için tekerlekli sandalye erişimi, abdest alanı ve kadınlar bölümü ayrı ayrı gösterilsin. Eksik bilgi “yok” anlamına gelmesin. Her bilginin kaynağı ve güncellenme tarihi görünsün.

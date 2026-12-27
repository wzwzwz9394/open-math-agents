import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

-- Credit: @para1lel

/-
Use the nonrepresentable excess of a weird number to control the small
prime powers. Deficiency of the proper divisor omitting the largest prime
gives a product bound by AM–GM. Thus the four or five remaining primes
are single, and their successors must all be 2 modulo 3.

When 113 is present it is squared. The last three primes then give a
linear congruence modulo 36 times the current divisor sum. An elementary
Euclidean descent checks each possible first prime. With five primes
from 195, expanding four successors gives a modulus larger than the
unknown product, so it suffices to check one residue in each row.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 80) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [11], [1,11], [1,3,9], [3,11], [15],
    [1,15], [1,5,11], [3,15], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [9,15], [25], [1,25],
    [1,11,15], [3,25], [1,3,25], [5,25], [1,5,25], [1,5,11,15], [33], [1,33], [1,9,25], [3,33],
    [1,3,33], [5,33], [1,5,33], [15,25], [3,5,33], [9,33], [1,9,33], [11,33], [1,11,33], [1,3,9,33],
    [3,11,33], [15,33], [1,15,33], [1,5,11,33], [3,15,33], [1,3,15,33], [5,15,33], [1,5,15,33],
    [1,3,11,15,25], [3,5,15,33], [9,15,33], [25,33], [1,25,33], [1,11,15,33], [3,25,33], [1,3,25,33],
    [5,25,33], [1,5,25,33], [1,5,11,15,33], [3,5,25,33], [9,25,33], [1,9,25,33], [11,25,33],
    [1,11,25,33], [1,3,9,25,33], [3,11,25,33], [15,25,33], [1,15,25,33], [1,5,11,25,33], [3,15,25,33],
    [1,3,15,25,33], [5,15,25,33], [1,5,15,25,33]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2475 ∧ d ≤ 33) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 80, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 2475 ∧ d ≤ 33) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 80 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 22 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 2475 2200 := by
  have h : Limited 2475 33 79 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 45 (by decide)
  have h := extend h 55 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 165 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 275 (by decide)
  have h := extend h 495 (by decide)
  have h := extend h 825 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 2475 ∣ m) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 20 ∧ d % p = t % p ∧ Represents m d

private lemma digits_five : Digits 5 99 := by
  let f : Fin 5 → List ℕ := fun i => [[],[1],[1,11],[3],[1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 99) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_eleven : Digits 11 225 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[],[1],[1,3,9],[3],[1,3],[5],[1,5],[3,15],[3,5],[9],[1,9]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 20 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 23 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 23]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 2475 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 23 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-23)/p
    let d := (t-23)%p + 23
    have hd : d < p+23 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 23 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-23) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := ∃ hi, Covers m hi ∧ 9 * hi = 8 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hm : 2475 ∣ m) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hl : 9*(2*p + 23) ≤ 8*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hi,h,he⟩ := h
  refine ⟨hi*p^e, scale h hm hp hpm (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (b c s e : ℕ) := 9 * 5^b * 11^c * s^e

private lemma prefix_dvd {a b c d s e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core a c s e ∣ core b d s f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (9 * 5^b * 11^c) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 11) digits_eleven
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*11+20 ≤ 2200) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 2475 * 5^(b-2) * 11^(c-1) = 9 * 5^b * 11^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₁₁]; ring
  rw [hm] at h₂
  exact ⟨_,h₂,by rw [← hm]; ring⟩
private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 11 < p) (b c : ℕ) :
    p.Coprime (9 * 5^b * 11^c) := by
  apply hp.coprime_iff_not_dvd.mpr
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma prefix_coprime {s p : ℕ} (hp : p.Prime) (hl : 11 < p) (hs : s.Prime)
    (sp : s < p) (b c e : ℕ) : p.Coprime (core b c s e) :=
  (base_coprime hp hl b c).mul_right (((Nat.coprime_primes hp hs).mpr sp.ne').pow_right e)

private lemma sigma_prefix {s : ℕ} (hs' : s.Prime) (sl : 11 < s) (b c e : ℕ) :
    sigma 1 (core b c s e) = 13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (s^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((base_coprime hs' sl b c).symm.pow_right e) hc rfl

private lemma sig5_2 : sigma 1 (5^2) = 31 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig5_3 : sigma 1 (5^3) = 156 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig11_2 : sigma 1 (11^2) = 133 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_3 : sigma 1 (11^3) = 1464 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 11)).trans (by decide)

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma triple_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 27*L^3 ≤ p*q*r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
  linarith only [Nat.pow_le_pow_left h 3, Nat.mul_le_mul_left (L^3) (cubic_am (p*q) (p*r) (q*r))]

private lemma upper_first {s x p q r b d e f i j k t : ℕ} (hs : s.Prime) (hx : x.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (sx : s < x) (xp : x < p)
    (pq : p < q) (qr : q < r) (ht : 0 < t)
    (eq : sigma 1 (core b d s e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(core b d s e*x^f*p^i*q^j*r^k)+t) : s < 1050 := by
  by_contra! ge
  rw [sigma_prefix hs (by omega)] at eq
  have upper := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (upper_one (by decide : Nat.Prime 5) 4 (by decide) b)
      (upper_one (by decide : Nat.Prime 11) 10 (by decide) d))
    (upper_one hs 1049 ge e)) (upper_one hx 1049 (by omega) f)) (upper_one hp 1049 (by omega) i))
    (upper_one hq 1049 (by omega) j)) (upper_one hr 1049 (by omega) k)
  unfold core at eq
  linarith only [upper,eq,ht,Nat.zero_le (5^b*11^d*s^e*x^f*p^i*q^j*r^k)]

private lemma deficit {s x p q : ℕ} (hs : s.Prime) (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q)
    {b d e f i j k r : ℕ} (hf : 0 < f) (hi : 0 < i) (hj : 0 < j)
    (hdef : ∀ u ∈ (core b d s e*x^f*p^i*q^j*r^k).properDivisors, u.Deficient)
    (lt : core b d s e*x^f*p^i*q^j < core b d s e*x^f*p^i*q^j*r^k)
    {u v : ℕ} (ub : u ≤ b) (dd : 2 ≤ d) (ve : v ≤ e) :
    sigma 1 (core u 2 s v)*(x+1)*(p+1)*(q+1) < 2*(core u 2 s v*x*p*q) := by
  have sm : core u 2 s v*x*p*q ∣ core b d s e*x^f*p^i*q^j := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (prefix_dvd ub dd ve) (dvd_pow_self _ hf.ne'))
      (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have xp₀ := hx.pos
  have pp₀ := hp.pos
  have qp₀ := hq.pos
  have sp₀ := hs.pos
  have pos : 0 < core b d s e*x^f*p^i*q^j := by unfold core; positivity
  have hd := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd pos sm) lt)
  have cx := prefix_coprime hx (by omega) hs (by omega) u 2 v
  have cp := (prefix_coprime hp (by omega) hs (by omega) u 2 v).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) hs (by omega) u 2 v).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq] at hd
  exact hd


private lemma pair_mean (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]

private lemma four_mean (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 16 * ((4*(a*b))*(4*(c*d))) := by ring
    _ ≤ 16 * ((a+b)^2 * (c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair_mean a b) (pair_mean c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair_mean _ _) _
    _ = _ := by ring

private lemma five_bound {s x p q r : ℕ} (hs : s.Prime) (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (sl : 195 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 4 2 s 1)*(x+1)*(p+1)*(q+1) < 2*(core 4 2 s 1*x*p*q)) :
    492^5 ≤ s*x*p*q*r := by
  rw [sigma_prefix hs (by omega),sig11_2,
    show sigma 1 (5^4) = 781 from (sigma_one_apply_prime_pow (i:=4)
      (by decide : Nat.Prime 5)).trans (by decide),pow_one,sigma_prime hs] at hd
  simp only [core,pow_one] at hd
  change 1350349*(s+1)*(x+1)*(p+1)*(q+1) < 2*(680625*s*x*p*q) at hd
  have h : 492^4 ≤ s*x*p*q := by
    have hl : 123*(x*p*q+s*p*q+s*x*q+s*x*p) ≤ s*x*p*q := by
      linarith only [hd,Nat.zero_le (s*x*p*q),Nat.zero_le (s*x),Nat.zero_le (s*p),Nat.zero_le (s*q),
        Nat.zero_le (x*p),Nat.zero_le (x*q),Nat.zero_le (p*q),Nat.zero_le s,Nat.zero_le x,
        Nat.zero_le p,Nat.zero_le q]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs.pos hx.pos) hp.pos) hq.pos) 3)
    calc
      _ = 123^4*(256*((x*p*q)*(s*p*q)*(s*x*q)*(s*x*p))) := by ring
      _ ≤ 123^4*(x*p*q+s*p*q+s*x*q+s*x*p)^4 := Nat.mul_le_mul_left _ (four_mean _ _ _ _)
      _ = (123*(x*p*q+s*p*q+s*x*q+s*x*p))^4 := (mul_pow _ _ _).symm
      _ ≤ (s*x*p*q)^4 := Nat.pow_le_pow_left hl _
      _ = _ := by ring
  have up : 492 ≤ r := by
    by_contra! ge
    have hl : s*x*p*q ≤ 491*491*491*491 := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    exact (by decide : ¬492^4 ≤ 491*491*491*491) (h.trans hl)
  exact Nat.mul_le_mul h up

private lemma four_bound {x p q r : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 2 113 2)*(x+1)*(p+1)*(q+1) < 2*(core 2 2 113 2*x*p*q)) :
    435^4 ≤ x*p*q*r := by
  rw [sigma_prefix (by decide : Nat.Prime 113) (by decide),sig5_2,sig11_2,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 113)] at hd
  change 690515917*(x+1)*(p+1)*(q+1) < 2*(347636025*x*p*q) at hd
  have h : 145*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 435^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 435 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 434*434*434 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬435^3 ≤ 434*434*434) (ht.trans hl)
  exact Nat.mul_le_mul ht hr

private lemma force {b d e s x p q r f i j k u v : ℕ}
    (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hb : u ≤ b) (dd : 2 ≤ d) (he : v ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 10^21 ≤ core u 2 s v*(x*p*q*r)*100)
    (hn : core b d s e*x^f*p^i*q^j*r^k < 10^21) :
    b < u+3 ∧ d < 4 ∧ e=v ∧ f=1 ∧ i=1 ∧ j=1 ∧ k=1 := by
  let w := 5^(b-u)*11^(d-2)*s^(e-v)*x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)
  have eq : core b d s e*x^f*p^i*q^j*r^k = core u 2 s v*(x*p*q*r)*w := by
    unfold core w
    rw [show 5^b = 5^u*5^(b-u) by rw [← pow_add,Nat.add_sub_of_le hb],
      show 11^d = 11^2*11^(d-2) by rw [← pow_add,Nat.add_sub_of_le dd],
      show s^e = s^v*s^(e-v) by rw [← pow_add,Nat.add_sub_of_le he],
      show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
    ring
  rw [eq] at hn
  have wu : w < 100 := by
    by_contra! ge
    exact hn.not_ge (hl.trans (Nat.mul_le_mul_left _ ge))
  have wp : 0 < w := by
    have hs : 0 < s := by omega
    have hx : 0 < x := by omega
    have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    have hr : 0 < r := by omega
    unfold w
    positivity
  have part {a : ℕ} (h : a ∣ w) : a < 100 := lt_of_le_of_lt (Nat.le_of_dvd wp h) wu
  have b' : b<u+3 := by
    have h : 5^(b-u) < 100 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
    by_contra! ne
    exact (by decide : ¬5^3 < 100) (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 3 ≤ b-u)) h)
  have d' : d<4 := by
    have h : 11^(d-2) < 100 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
    by_contra! ne
    exact (by decide : ¬11^2 < 100) (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 2 ≤ d-2)) h)
  have e' : e=v := by
    have h : s^(e-v) < 100 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : e-v ≠ 0) s
    omega
  have f' : f=1 := by
    have h : x^(f-1) < 100 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : f-1 ≠ 0) x
    omega
  have i' : i=1 := by
    have h : p^(i-1) < 100 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : i-1 ≠ 0) p
    omega
  have j' : j=1 := by
    have h : q^(j-1) < 100 := part (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : j-1 ≠ 0) q
    omega
  have k' : k=1 := by
    have h : r^(k-1) < 100 := part (dvd_mul_left _ _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : k-1 ≠ 0) r
    omega
  exact ⟨b',d',e',f',i',j',k'⟩

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private lemma expansion {p q r : ℕ} (hp : p % 6 = 1) (hq : q % 6 = 1) (hr : r % 6 = 1) :
    ∃ w : ℕ, (p+1)*(q+1)*(r+1) + 72*w = 4*(p*q*r+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, p = 1+6*a := ⟨p/6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q = 1+6*b := ⟨q/6,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, r = 1+6*c := ⟨r/6,by omega⟩
  refine ⟨a*b+a*c+b*c + 9*a*b*c, ?_⟩
  ring

private lemma residue {x z y w b : ℕ} (he : b*y=2*(347636025*x*z)+22)
    (hw : y + 72*w = 4*(z+1)) : 36*b ∣ (347636025*x+34*b)*z+(11+34*b) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right (36*b) w)).mpr
  exact ⟨z+1,by linarith only [he, congrArg (fun z => b*z) hw]⟩

private lemma lift_mod {a m c u z : ℕ} (hd : m ∣ a*z+c)
    (h : Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) : z=u+m*(z/m) := by
  have he : a*z+c ≡ a*u+c [MOD m] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h.2.2).symm
  have hz : z % m = u := (show z % m = u % m from Nat.ModEq.cancel_left_of_coprime h.1
    (Nat.ModEq.add_right_cancel' c he)).trans (Nat.mod_eq_of_lt h.2.1)
  exact (Nat.mod_add_div z m).symm.trans (by rw [hz])

private lemma four_expansion {x p q r : ℕ} (hx : x%6=1) (hp : p%6=1)
    (hq : q%6=1) (hr : r%6=1) :
    ∃ w, (x+1)*(p+1)*(q+1)*(r+1)+144*w = 8*(x*p*q*r+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, x = 1+6*a := ⟨x/6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, p = 1+6*b := ⟨p/6,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, q = 1+6*c := ⟨q/6,by omega⟩
  obtain ⟨d,rfl⟩ : ∃ d, r = 1+6*d := ⟨r/6,by omega⟩
  refine ⟨a*b+a*c+a*d+b*c+b*d+c*d+9*(a*b*c+a*b*d+a*c*d+b*c*d)+63*a*b*c*d, ?_⟩
  ring

private lemma four_residue {s z y w b : ℕ} (he : b*y=2*(17015625*s*z)+2)
    (hw : y + 144*w = 8*(z+1)) : 72*b ∣ (17015625*s+68*b)*z+(1+68*b) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right (72*b) w)).mpr
  exact ⟨z+1,by linarith only [he,congrArg (fun z => b*z) hw]⟩

private lemma first_sieve (i : Fin 190) :
    let x := 169+6*i.val
    let b := 690515917*(x+1)
    smallmod (36*b) (10^21/(347636025*x)) 27 (36*b) (347636025*x+34*b) 0 (11+34*b) = true := by
  revert i
  decide +kernel

private lemma first_check {x z : ℕ} (xl : 165 ≤ x) (xu : x < 1303) (mx : x%6=1)
    (hn : 347636025*x*z < 10^21)
    (hd : 36*(690515917*(x+1)) ∣ (347636025*x+34*(690515917*(x+1)))*z+(11+34*(690515917*(x+1)))) :
    False := by
  let i : Fin 190 := ⟨(x-169)/6, by omega⟩
  have xi : 169+6*i.val=x := by unfold i; simp only; omega
  have h := first_sieve i
  rw [xi] at h
  let m := 36*(690515917*(x+1))
  have hz : z ≤ 10^21/(347636025*x) := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm]; exact hn.le)
  have h₁ : m ∣ m*z+0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound (by unfold m; positivity) hz _ _ _ _ _ h₁ hd h

private def start (i : Fin 62) : ℕ :=
  [0,284842987939,458024673181,0,272841428953,0,
   17758073077,0,0,318215813011,0,389904244879,
   532429642249,205344755227,408783519589,0,44971153057,0,
   0,633900458143,0,0,539988386293,325157631223,
   0,0,602408276653,0,1062472681,0,
   0,0,208192702657,684976391107,0,0,
   291157893529,72400536955,0,9469297735,0,385831221331,
   606907746925,835245845839,193587732553,0,0,0,
   631660140961,175849937155,0,0,0,826782167227,
   855938758165,0,911726467537,236892218947,1283963303341,0,
   0,512983028251][i.val]!

private def row (s u : ℕ) : Bool :=
  let b := 33769099*(s+1)
  let m := 72*b
  let a := 17015625*s+68*b
  let c := 1+68*b
  !decide (Nat.gcd a m ∣ c) ||
    (decide (Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) &&
      (decide (10^21 ≤ 17015625*s*u) || (List.range 91).all (fun j =>
        let x := 199+6*j
        decide (x ≤ s ∨ u < x^4 ∨ ¬x ∣ u))))

private lemma rows (i : Fin 62) : row (199+6*i.val) (start i) = true := by
  revert i
  decide +kernel

private lemma second_check {s x z : ℕ} (sl : 195 ≤ s) (su : s < 568) (ms : s%6=1)
    (sx : s < x) (mx : x%6=1) (zx : x^4 ≤ z) (dz : x ∣ z)
    (hn : 17015625*s*z < 10^21)
    (hd : 72*(33769099*(s+1)) ∣ (17015625*s+68*(33769099*(s+1)))*z+(1+68*(33769099*(s+1)))) :
    False := by
  let i : Fin 62 := ⟨(s-199)/6,by omega⟩
  have si : 199+6*i.val=s := by unfold i; simp only; omega
  have h := rows i
  rw [si] at h
  let b := 33769099*(s+1)
  let m := 72*b
  let a := 17015625*s+68*b
  let c := 1+68*b
  have dg : Nat.gcd a m ∣ c := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) z)).mpr (dvd_trans (Nat.gcd_dvd_right a m) hd)
  simp only [row, Bool.or_eq_true, Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨room,all⟩ := h.resolve_left (not_not.mpr dg)
  have zm : z < m := by
    by_contra! ge
    have ml : 72*(33769099*196) ≤ m := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    exact (by decide : ¬17015625*195*(72*(33769099*196)) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ sl) (ml.trans ge)) hn)
  have zu : z = start i := by
    have e := lift_mod hd room
    rw [Nat.div_eq_of_lt zm,mul_zero,add_zero] at e
    exact e
  have xu : x < 741 := by
    by_contra! ge
    exact (by decide : ¬17015625*195*741^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ sl)
        ((Nat.pow_le_pow_left ge 4).trans zx)) hn)
  rw [← zu] at all
  obtain ⟨j,hj,hx⟩ : ∃ j, j < 91 ∧ 199+6*j=x := ⟨(x-199)/6,by omega,by omega⟩
  have h' := List.all_eq_true.mp (all.resolve_left (not_le.mpr hn)) j (List.mem_range.mpr hj)
  simp only [hx,decide_eq_true_eq] at h'
  exact h'.elim sx.not_ge (fun k => k.elim zx.not_gt (fun no => no dz))

private lemma six {x : ℕ} (hx : x.Prime) (xl : 99 ≤ x) (h : (x+1)%3=2) : x%6=1 := by
  have := hx.eq_two_or_odd
  omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 99 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma small_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=2) : t=2 := by omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma big_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=1) : t=22 := by omega

private lemma four_impossible {x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 165 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : 347636025*x*p*q*r < 10^21)
    (ht : t=2 ∨ t=7 ∨ t=22)
    (eq : 690515917*(x+1)*(p+1)*(q+1)*(r+1) = 2*(347636025*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 347636025*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 347636025) _) _) _) _
  have even : 2 ∣ 690515917*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ 690515917*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (690515917*(x+1)*(p+1)*(q+1)*(r+1))%3 = 1 := by
    rw [Nat.mul_mod _ (r+1),Nat.mul_mod _ (q+1),Nat.mul_mod _ (p+1),Nat.mul_mod _ (x+1),
      mx,mp,mq,mr]
  have tt := big_gap eq ht h₃ even sm
  rw [tt] at eq
  have xu : x < 1303 := by
    by_contra! ge
    exact (by decide : ¬347636025*1303*1303*1303*1303 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)) hn)
  obtain ⟨w,hw⟩ := expansion (six hp (by omega) mp) (six hq (by omega) mq) (six hr (by omega) mr)
  have eq' : (690515917*(x+1))*((p+1)*(q+1)*(r+1)) = 2*(347636025*x*(p*q*r))+22 := by
    simpa only [← mul_assoc] using eq
  exact first_check xl xu (six hx (by omega) mx) (by simpa only [← mul_assoc] using hn)
    (residue eq' hw)

private lemma five_impossible {s x p q r t : ℕ}
    (hs : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 195 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : 17015625*s*x*p*q*r < 10^21)
    (ht : t=2 ∨ t=7 ∨ t=22)
    (eq : 33769099*(s+1)*(x+1)*(p+1)*(q+1)*(r+1) = 2*(17015625*s*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 17015625*s*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 17015625) _) _) _) _) _
  have even : 2 ∣ 33769099*(s+1)*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ 33769099*(s+1)*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have ms := prime_residue hs (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (33769099*(s+1)*(x+1)*(p+1)*(q+1)*(r+1))%3 = 2 := by
    rw [Nat.mul_mod _ (r+1),Nat.mul_mod _ (q+1),Nat.mul_mod _ (p+1),Nat.mul_mod _ (x+1),
      Nat.mul_mod _ (s+1),ms,mx,mp,mq,mr]
  have tt := small_gap eq ht h₃ even sm
  rw [tt] at eq
  have su : s < 568 := by
    by_contra! ge
    exact (by decide : ¬17015625*568*568*568*568*568 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)) (by omega)) hn)
  have mx' := six hx (by omega) mx
  obtain ⟨w,hw⟩ := four_expansion mx' (six hp (by omega) mp) (six hq (by omega) mq)
    (six hr (by omega) mr)
  have eq' : (33769099*(s+1))*((x+1)*(p+1)*(q+1)*(r+1)) = 2*(17015625*s*(x*p*q*r))+2 := by
    simpa only [← mul_assoc] using eq
  have zx : x^4 ≤ x*p*q*r := by
    rw [show x^4=x*x*x*x by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ xp.le) (by omega)) (by omega)
  exact second_check sl su (six hs (by omega) ms) sx mx' zx
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (by simpa only [← mul_assoc] using hn) (four_residue eq' hw)

private lemma incompatible {n t a b c d e : ℕ} (dn : 11 ∣ n) (dn' : 3 ∣ n)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (eq : 1350349*a*b*c*d*e = 2*n+t)
    (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) (he : e%3=2) : False := by
  have dm : 11 ∣ 1350349*a*b*c*d*e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 11 ∣ 1350349) _) _) _) _) _
  have hm : (1350349*a*b*c*d*e)%3=2 := by
    rw [Nat.mul_mod _ e,Nat.mul_mod _ d,Nat.mul_mod _ c,Nat.mul_mod _ b,Nat.mul_mod _ a,
        ha,hb,hc,hd,he]
  omega

private lemma mod_three {n t s x p q r : ℕ} (dn : 11 ∣ n) (dn' : 3 ∣ n)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (hs : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (eq : 1350349*(s+1)*(x+1)*(p+1)*(q+1)*(r+1)=2*n+t) : False := by
  have no : ¬3 ∣ 1350349*(s+1)*(x+1)*(p+1)*(q+1)*(r+1) := by rw [eq]; omega
  apply incompatible dn dn' gaps eq
  · exact prime_residue hs (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
  · exact prime_residue hx (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  · exact prime_residue hp (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  · exact prime_residue hq (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  · exact prime_residue hr (by omega) (fun h => no (dvd_mul_of_dvd_right h _))

private lemma exclude {b d e s x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (dd : 2 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hs₀ : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (kind : (b=2 ∧ s=113 ∧ 165 ≤ x) ∨ (3 ≤ b ∧ 195 ≤ s)) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b d s e * x^f * p^i * q^j * r^k < 10^21)
    (hw : (core b d s e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b d s e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have sl : 111 ≤ s := by omega
  have hd : 1 ≤ d := by omega
  have xl : 111 ≤ x := by omega
  have cx := prefix_coprime hx (by omega) hs₀ (by omega) b d e
  have cp := (prefix_coprime hp (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b d s e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have dh : 2475 ∣ 9*5^b*11^d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 hb)) (Nat.pow_dvd_pow 11 hd)
  have lb : 2475 ≤ 9*5^b*11^d := Nat.le_of_dvd (by positivity) dh
  have lm : 274725 ≤ core b d s e := Nat.mul_le_mul lb (sl.trans (Nat.le_self_pow (by omega : e ≠ 0) s))
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬274725*111*111*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 5000000000 := by
    by_contra! ge
    exact (by decide : ¬274725*111*111*111*5000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 10000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := ((ge.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (((ge.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬274725*10000*10000*10000*10000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) qq) rr) hn)
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hw.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mq
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 38 (by omega) k)
    change sigma 1 m * (38 * sigma 1 (r^k)) ≤ 2 * m * (39 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have su := upper_first hs₀ hx hp hq hr sx xp pq qr ht eq
  have dv : 2475 ∣ core b d s e := dvd_mul_of_dvd_left dh _
  have dx := dvd_mul_of_dvd_left dv (x^f)
  have dp := dvd_mul_of_dvd_left dx (p^i)
  have dq := dvd_mul_of_dvd_left dp (q^j)
  have dr := dvd_mul_of_dvd_left dq (r^k)
  have g : Good (core b d s e) := (prefix_good hb hd).mul dh hs₀.pos
    (hs₀.coprime_iff_not_dvd.mp (base_coprime hs₀ (by omega) b d)) (by omega) e
  have gx := g.mul dv hx.pos (hx.coprime_iff_not_dvd.mp cx) (by omega) f
  have gp := gx.mul dx hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) i
  have gq := gp.mul dp hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have gr : Good (m*r^k) := gq.mul dq hr.pos (hr.coprime_iff_not_dvd.mp cr) (by omega) k
  have gaps : t = 2 ∨ t = 7 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases hl : 23 ≤ t
      · obtain ⟨hi',cover,hhi⟩ := gr
        exact cover t hl (by omega)
      exact small dr (by omega) exc
    obtain ⟨s,ds,st⟩ := hrep
    apply represented_excess hw hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  have nd {v : ℕ} (ha : v ∣ core b d s e) (ht : ¬v ∣ t) : ¬v ∣ sigma 1 (core b d s e) := by
    intro hv
    have ha' : v ∣ 2*(core b d s e*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht
    apply (Nat.dvd_add_iff_right ha').mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ core b d s e := dvd_trans (by decide : 3 ∣ 2475) dv
  have n3 := nd ds (by omega)
  rw [sigma_prefix hs₀ (by omega)] at n3
  have ne3 : d ≠ 3 := by
    intro h
    rw [h,sig11_3] at n3
    exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have lt : m < m*r^k := lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
  rcases kind with ⟨b₂,s113,xl'⟩|⟨hb₀,sl'⟩
  · subst s
    have ee : 2 ≤ e := by
      by_contra! lt'
      rw [show e=1 by omega,pow_one,sigma_prime hs₀] at n3
      exact n3 (dvd_mul_of_dvd_right (by decide) _)
    have bound := deficit hs₀ hx hp hq sl sx xp pq hf hi hj hdef lt hb dd ee
    have lb := four_bound hx hp hq xp pq qr bound
    have min : 10^21 ≤ core 2 2 113 2*(x*p*q*r)*100 :=
      le_trans (by decide : 10^21 ≤ core 2 2 113 2*435^4*100)
        (Nat.mul_le_mul_right 100 (Nat.mul_le_mul_left _ lb))
    obtain ⟨_,dd',rfl,rfl,rfl,rfl,rfl⟩ := force sl sx xp pq qr hb dd ee hf hi hj hk min hn
    have d₂ : d=2 := by omega
    subst b d
    rw [sigma_prefix hs₀ (by decide),sig5_2,sig11_2,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 113)] at eq
    simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
    simp only [pow_one] at hn
    exact four_impossible hx hp hq hr xl' xp pq qr hn gaps eq
  have b₄ : b=4 ∨ 6 ≤ b := by
    have h₃ : b ≠ 3 := by
      intro h
      rw [h,sig5_3] at n3
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
    have h₅ : b ≠ 5 := by
      intro h
      rw [h,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at n3
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
    omega
  have hb' : 4 ≤ b := by omega
  have bound := deficit hs₀ hx hp hq sl sx xp pq hf hi hj hdef lt hb' dd he
  have lb := five_bound hs₀ hx hp hq sl' sx xp pq qr bound
  have min : 10^21 ≤ core 4 2 s 1*(x*p*q*r)*100 := by
    simp only [core,pow_one]
    change 10^21 ≤ 680625*s*(x*p*q*r)*100
    rw [mul_assoc 680625 s,← mul_assoc s,← mul_assoc s,← mul_assoc s]
    exact le_trans (by decide : 10^21 ≤ 680625*492^5*100)
      (Nat.mul_le_mul_right 100 (Nat.mul_le_mul_left _ lb))
  obtain ⟨bb,dd',rfl,rfl,rfl,rfl,rfl⟩ := force sl sx xp pq qr hb' dd he hf hi hj hk min hn
  have d₂ : d=2 := by omega
  subst d
  rw [sigma_prefix hs₀ (by omega),sig11_2] at eq
  simp only [pow_one,sigma_prime hs₀,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
  simp only [pow_one] at dr
  rcases (show b=4 ∨ b=6 by omega) with rfl|rfl
  · rw [show sigma 1 (5^4) = 781 from (sigma_one_apply_prime_pow (i:=4)
      (by decide : Nat.Prime 5)).trans (by decide)] at eq
    exact mod_three (dvd_trans (by decide : 11 ∣ 2475) dr)
      (dvd_trans (by decide : 3 ∣ 2475) dr) gaps hs₀ hx hp hq hr sl sx xp pq qr eq
  · rw [show sigma 1 (5^6) = 19531 from (sigma_one_apply_prime_pow (i:=6)
      (by decide : Nat.Prime 5)).trans (by decide)] at eq
    simp only [core,pow_one] at eq hn
    exact five_impossible hs₀ hx hp hq hr sl' sx xp pq qr hn gaps eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  constructor
  · intro xs ys h _
    obtain ⟨slot,hy,hl⟩ := h
    rcases ys with _ | ⟨⟨s,e⟩,ys⟩
    · simp at hl
    rcases ys with _ | ⟨⟨x,f⟩,ys⟩
    · simp at hl
    have hlen : ys.length = 3 := by simpa using hl
    obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨sl,sl',hs,os,he,sx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
    obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
    obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
    obtain ⟨⟨w,d⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
    obtain rfl := List.forall₂_nil_left_iff.mp s₃
    obtain rfl : 3 = a := ha.2.1
    obtain rfl : 5 = v := hb.2.1
    obtain rfl : 11 = w := hc.2.1
    obtain rfl : 2 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core b d s e * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude (le_trans (by decide : 2 ≤ 3) hb.2.2.1) hc.2.2.1 he hf hi hj hk hs hx hp hq hr
      (.inr ⟨hb.2.2.1,sl⟩) (by omega) (by omega) (by omega) (by omega) hn hw hdef
  · intro xs ys h _
    obtain ⟨slot,hy,hl⟩ := h
    rcases ys with _ | ⟨⟨x,f⟩,ys⟩
    · simp at hl
    have hlen : ys.length = 3 := by simpa using hl
    obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
    obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
    obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
    obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
    obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
    obtain rfl := List.forall₂_nil_left_iff.mp s₄
    obtain rfl : 3 = a := ha.2.1
    obtain rfl : 5 = v := hb.2.1
    obtain rfl : 11 = w := hc.2.1
    obtain rfl : 113 = y := hd.2.1
    obtain rfl : 2 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core b c 113 d * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hd.1 hx hp hq hr
      (.inl ⟨(hb.2.2.2 rfl).symm,rfl,xl⟩) (by omega)
      (by omega) (by omega) (by omega) hn hw hdef

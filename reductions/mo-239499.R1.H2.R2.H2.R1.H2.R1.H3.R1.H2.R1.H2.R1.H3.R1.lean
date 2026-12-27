import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

private theorem fermat_factors {m a b p q n : ℕ}
    (hm : 700 < m) (hn : n % 2 = 1) (hab : a < b)
    (hp : p = 4 * m * a + 1) (hq : q = 4 * m * b + 1)
    (heq : p * q = 4 + n ^ 2) :
    ∃ s t : ℕ, 27 ≤ s ∧ s ≤ t ∧ n = t - s ∧
      s + t = 2 * m * (a + b) + 1 ∧ s * t = (m * (b - a)) ^ 2 + 1 ∧
      m ∣ s ^ 2 + 1 - s := by
  let A := 2 * (m * (a + b)) + 1
  let R := m * (b - a)
  have hAz : (A : ℤ) = 2 * m * ((a : ℤ) + b) + 1 := by
    dsimp [A]
    push_cast
    ring
  have hRz : (R : ℤ) = m * ((b : ℤ) - a) := by
    dsimp [R]
    push_cast [Nat.cast_sub hab.le]
    ring
  have hpz : (p : ℤ) = 4 * (m : ℤ) * a + 1 := by exact_mod_cast hp
  have hqz : (q : ℤ) = 4 * (m : ℤ) * b + 1 := by exact_mod_cast hq
  have heqz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
  have hsq : (A : ℤ) ^ 2 = (n : ℤ) ^ 2 + 4 * (R : ℤ) ^ 2 + 4 := by
    calc
      _ = (p : ℤ) * q + 4 * (R : ℤ) ^ 2 := by rw [hAz, hRz, hpz, hqz]; ring
      _ = _ := by rw [heqz]; ring
  have hnA : n < A := by
    by_contra! h
    have h' : (A : ℤ) ≤ n := by exact_mod_cast h
    have hprod := mul_nonneg (sub_nonneg.mpr h')
      (show 0 ≤ (n : ℤ) + A by positivity)
    nlinarith [sq_nonneg (R : ℤ)]
  have hAo : A % 2 = 1 := by dsimp [A]; omega
  let s := (A - n) / 2
  let t := s + n
  have hsum : s + t = A := by dsimp [s, t]; omega
  have hdiff : n = t - s := by dsimp [t]; omega
  have hsumz : (s : ℤ) + t = A := by exact_mod_cast hsum
  have ht : (t : ℤ) = s + n := by exact_mod_cast (show t = s + n from rfl)
  have hprod : s * t = R ^ 2 + 1 := by
    suffices (s : ℤ) * t = (R : ℤ) ^ 2 + 1 by exact_mod_cast this
    rw [← hsumz, ht] at hsq
    rw [ht]
    nlinarith only [hsq]
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by decide) s
  have hmdiv : m ∣ s ^ 2 + 1 - s := by
    apply Int.natCast_dvd_natCast.mp
    push_cast [Nat.cast_sub (show s ≤ s ^ 2 + 1 by omega)]
    refine ⟨2 * (s : ℤ) * (a + b) - (m : ℤ) * ((b : ℤ) - a) ^ 2, ?_⟩
    have hz : (s : ℤ) * t = (R : ℤ) ^ 2 + 1 := by exact_mod_cast hprod
    rw [hRz] at hz
    rw [← hsumz] at hAz
    linear_combination (s : ℤ) * hAz - hz
  have hs27 : 27 ≤ s := by
    have hle := Nat.le_of_dvd (by omega : 0 < s ^ 2 + 1 - s) hmdiv
    by_contra! h
    have hpow : s ^ 2 ≤ 26 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact ⟨s, t, hs27, by dsimp [t]; omega, hdiff,
    by simpa [A, Nat.mul_assoc] using hsum, hprod, hmdiv⟩

private theorem no_integral_ratio (A : ℤ) (hA : 1 < A) (x s : ℤ)
    (hx : 0 < x) (hs : 0 < s)
    (h : x ^ 2 + s ^ 2 - s + 1 = 2 * A * x * s) : False := by
  by_cases hsx : s ≤ x
  · let y := 2 * A * s - x
    have hxy : x * y = s ^ 2 - s + 1 := by
      dsimp [y]
      linear_combination -h
    have hpos : 0 < x * y := by
      rw [hxy]
      nlinarith [mul_nonneg (show 0 ≤ s - 1 by omega) hs.le]
    have hy : 0 < y := by
      by_contra! hneg
      have := mul_nonpos_of_nonneg_of_nonpos hx.le hneg
      omega
    have hyx : y < x := by
      by_contra! hge
      have hxx := mul_le_mul_of_nonneg_left hge hx.le
      have hsq : s ^ 2 ≤ x ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hsx) (show 0 ≤ x + s by omega)]
      have hs1 : s = 1 := by nlinarith only [hxx, hsq, hxy, hs]
      have hx1 : x = 1 := by
        rw [hs1] at hxy
        nlinarith [mul_nonneg (show 0 ≤ x - 1 by omega) hx.le]
      have hy1 : y = 1 := by simpa [hx1, hs1] using hxy
      dsimp [y] at hy1
      rw [hx1, hs1] at hy1
      omega
    apply no_integral_ratio A hA y s hy hs
    calc
      y ^ 2 + s ^ 2 - s + 1 = y * (x + y) := by linear_combination -hxy
      _ = 2 * A * y * s := by dsimp [y]; ring
  · let t := 2 * A * x + 1 - s
    have hst : s * t = x ^ 2 + 1 := by
      dsimp [t]
      linear_combination -h
    have ht : 0 < t := by
      by_contra! hneg
      have := mul_nonpos_of_nonneg_of_nonpos hs.le hneg
      nlinarith
    have hts : t < s := by
      by_contra! hge
      have hss := mul_le_mul_of_nonneg_left hge hs.le
      have hh := mul_nonneg (show 0 ≤ s - (x + 1) by omega)
        (show 0 ≤ s + (x + 1) by omega)
      nlinarith
    apply no_integral_ratio A hA x t hx ht
    calc
      x ^ 2 + t ^ 2 - t + 1 = t * (s + t - 1) := by linear_combination -hst
      _ = 2 * A * x * t := by dsimp [t]; ring
termination_by (x + s).toNat
decreasing_by all_goals omega

private theorem gap_not_dvd {m a d s t : ℕ}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (hs : 0 < s)
    (hsum : s + t = 4 * m * a + 2 * m * d + 1)
    (hprod : s * t = (m * d) ^ 2 + 1) :
    ¬ d ∣ a := by
  rintro ⟨v, rfl⟩
  have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hsumz : (s : ℤ) + t = 4 * (m : ℤ) * (d * v) + 2 * (m : ℤ) * d + 1 := by
    exact_mod_cast hsum
  have hprodz : (s : ℤ) * t = ((m : ℤ) * d) ^ 2 + 1 := by exact_mod_cast hprod
  apply no_integral_ratio (2 * (v : ℤ) + 1) (by omega) ((m : ℤ) * d) s
  · positivity
  · exact_mod_cast hs
  · linear_combination (s : ℤ) * hsumz - hprodz

private theorem quotient_coordinates {m n p q d c j k u : ℕ} {X σ : ℤ}
    (hm : 700 < m) (hmod : m % 2 = 1) (hs : σ = 1 ∨ σ = -1) (hp : 0 < p)
    (hgap : q = p + 4 * (m * d)) (heq : p * q = 4 + n ^ 2)
    (hprod : j * k + 1 = 8 * c) (hsum : j + k = 8 * u)
    (hj : (p : ℤ) * j = 2 * X + σ * n)
    (hk : (q : ℤ) * k = 2 * X - σ * n)
    (hdiff : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) :
    ∃ v : ℕ, 53 ≤ v ∧ v % 2 = 1 ∧ v < 4 * u ∧
      16 * u ^ 2 + 1 = 8 * c + v ^ 2 ∧ 4 * m ∣ v ^ 2 + 3 ∧
      4 * X = 4 * ((p : ℤ) + q) * u - 4 * ((m : ℤ) * d) * v ∧
      2 * σ * n = ((p : ℤ) + q) * v - 16 * ((m : ℤ) * d) * u := by
  have hjodd : j % 2 = 1 := by
    have h := congrArg (· % 2) hprod
    change (j * k + 1) % 2 = (8 * c) % 2 at h
    rw [Nat.add_mod, Nat.mul_mod j k] at h
    by_contra! hh
    have hz : j % 2 = 0 := by omega
    simp [hz] at h
    omega
  have hkodd : k % 2 = 1 := by omega
  have hgapz : (q : ℤ) = p + 4 * ((m : ℤ) * d) := by exact_mod_cast hgap
  have hNz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
  have hmid : 2 * (n : ℤ) < (p : ℤ) + q := by
    by_contra! hle
    have hpz : (0 : ℤ) < p := by exact_mod_cast hp
    have hqz : (0 : ℤ) ≤ q := by positivity
    have haux := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 2 * (n : ℤ) + p + q by positivity)
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  have hjk : k ≤ j := by
    by_contra! h
    have hpz : (0 : ℤ) < p := by exact_mod_cast hp
    have hkj : (p : ℤ) * j + 2 * p ≤ p * k := by
      nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - j - 2 by omega) hpz.le]
    have hr : (0 : ℤ) ≤ (m : ℤ) * d := by positivity
    have hkc := mul_nonneg hr (show 0 ≤ (k : ℤ) - 1 by omega)
    have hbot : (p : ℤ) + q ≤ (q : ℤ) * k - p * j := by
      rw [hgapz]
      nlinarith only [hkc, hkj]
    rcases hs with hσ | hσ <;> rw [hσ] at hj hk
    · nlinarith [Int.natCast_nonneg n]
    · nlinarith
  let v := (j - k) / 2
  have hv : j = k + 2 * v := by dsimp [v]; omega
  have hvodd : v % 2 = 1 := by omega
  have hvu : v < 4 * u := by omega
  have hsumz : (j : ℤ) + k = 8 * (u : ℤ) := by exact_mod_cast hsum
  have hvz : (j : ℤ) = k + 2 * (v : ℤ) := by exact_mod_cast hv
  have hJ : (j : ℤ) = 4 * (u : ℤ) + v := by omega
  have hK : (k : ℤ) = 4 * (u : ℤ) - v := by omega
  have hc : 16 * u ^ 2 + 1 = 8 * c + v ^ 2 := by
    suffices 16 * (u : ℤ) ^ 2 + 1 = 8 * (c : ℤ) + (v : ℤ) ^ 2 by exact_mod_cast this
    have hprod' : (j : ℤ) * k + 1 = 8 * (c : ℤ) := by exact_mod_cast hprod
    rw [hJ, hK] at hprod'
    nlinarith only [hprod']
  have hd : m ∣ v ^ 2 + 3 := by
    obtain ⟨w, hw⟩ := hdiff
    apply Int.natCast_dvd_natCast.mp
    push_cast at hw ⊢
    refine ⟨w, ?_⟩
    rw [hvz] at hw
    nlinarith only [hw]
  have h4 : 4 ∣ v ^ 2 + 3 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod]
    have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
    rcases hv4 with h | h <;> norm_num [h]
  have h4m : 4 * m ∣ v ^ 2 + 3 := by
    have hcop : Nat.Coprime 4 m := by
      have hm2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      simpa using hm2.pow_left 2
    exact hcop.mul_dvd_of_dvd_of_dvd h4 hd
  have hv53 : 53 ≤ v := by
    by_contra! hle
    have hsq := Nat.pow_le_pow_left (show v ≤ 51 by omega) 2
    have hbound := Nat.le_of_dvd (by omega : 0 < v ^ 2 + 3) h4m
    omega
  rw [hJ] at hj
  rw [hK] at hk
  refine ⟨v, hv53, hvodd, hvu, hc, h4m, ?_, ?_⟩
  · linear_combination -hj - hk - (v : ℤ) * hgapz
  · linear_combination -hj + hk - (4 * (u : ℤ)) * hgapz
private theorem branch_dvd {m p q c : ℕ} {e : ℤ}
    (he : e = -1 ∨ e = 1)
    (hB : (2 : ℤ) ^ m + e * 2 ^ ((m + 1) / 2) + 1 = ((p : ℤ) * q) * c) :
    p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨
    p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 := by
  rcases he with rfl | rfl
  · left
    refine ⟨c, ?_⟩
    have hpow : (2 : ℕ) ^ ((m + 1) / 2) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h : ((2 ^ m - 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = ((p : ℤ) * q) * c := by
      push_cast [Nat.cast_sub hpow]
      simpa [sub_eq_add_neg] using hB
    exact_mod_cast h
  · right
    refine ⟨c, ?_⟩
    have h : ((2 ^ m + 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = ((p : ℤ) * q) * c := by
      push_cast
      simpa using hB
    exact_mod_cast h

private def Window (lo hi : ℕ) : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  lo < m → m ≤ hi → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

def H1 : Prop := Window 367 541
def H2 : Prop := Window 541 631
def H3 : Prop := Window 631 700

-- The gap fixes the product of the two Fermat factors.
-- Their sum determines the two primes once the smaller factor is known.
def H4 : Prop := ∀ m a d s t c u v : ℕ, ∀ ε σ : ℤ,
  let b := a + d
  let p := 4 * m * a + 1
  let q := 4 * m * b + 1
  let n := t - s
  let X : ℤ := (2 : ℤ) ^ ((m + 1) / 2) + ε
  700 < m → m % 2 = 1 → ¬ 9 ∣ m →
  (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) →
  1 ≤ a → 0 < d → d % 2 = 1 → ¬ d ∣ a → 6 ≤ a * b →
  27 ≤ s → s ≤ t → s + t = 4 * m * a + 2 * m * d + 1 →
  s * t = (m * d) ^ 2 + 1 → m ∣ s ^ 2 + 1 - s →
  n % 2 = 1 → p.Prime → q.Prime →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  (∀ z : ℕ, a * b = z ^ 2 → (16 * m - 15) * a < b) →
  (ε = -1 ∨ ε = 1) → (σ = 1 ∨ σ = -1) →
  c % 8 = 5 → ¬ 25 ∣ c → 1589 < c → 4 * m.minFac < c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  53 ≤ v → v % 2 = 1 → v < 4 * u →
  16 * u ^ 2 + 1 = 8 * c + v ^ 2 → 4 * m ∣ v ^ 2 + 3 →
  X = ((p : ℤ) + q) * u - (m : ℤ) * d * v →
  2 * σ * n = ((p : ℤ) + q) * v - 16 * ((m : ℤ) * d) * u →
  (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2) →
  False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 m p q n a b c j k ε σ hn hm hm9 hmr hm3 hm367 hp hq hp4 hq4
    hop hoq hpq hmod8 ha hab hpar hab6 hpeq hqeq hmod3 hmod9 hsquare hε hc8 hc25
    hcr hc hσ hj hk hjk hd _ hmin hsum hbranch _ heq
  have hB : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = ((p : ℤ) * q) * c := by
    have heqz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
    rw [heqz, mul_comm (4 + (n : ℤ) ^ 2) (c : ℤ)]
    exact hbranch
  have hdivp : 4 * m ∣ p - 1 := ⟨a, by rw [hpeq]; omega⟩
  have hdivq : 4 * m ∣ q - 1 := ⟨b, by rw [hqeq]; omega⟩
  have hbd := branch_dvd hε hB
  by_cases hm541 : m ≤ 541
  · exact h1 m p q n hm hm9 hmr hm367 hm541 hp hq hpq hmod8 hdivp hdivq hbd heq
  by_cases hm631 : m ≤ 631
  · exact h2 m p q n hm hm9 hmr (by omega) hm631 hp hq hpq hmod8 hdivp hdivq hbd heq
  by_cases hm700 : m ≤ 700
  · exact h3 m p q n hm hm9 hmr (by omega) hm700 hp hq hpq hmod8 hdivp hdivq hbd heq
  let d := b - a
  have hb : b = a + d := by dsimp [d]; omega
  have hdpos : 0 < d := by dsimp [d]; omega
  have hdodd : d % 2 = 1 := by
    dsimp [d]
    clear * - hpar hab
    omega
  obtain ⟨s, t, hs, hst, hn', hstsum, hstprod, hsm⟩ :=
    fermat_factors (by omega : 700 < m) hn hab hpeq hqeq heq
  have hstsum' : s + t = 4 * m * a + 2 * m * d + 1 := by
    rw [hstsum, hb]
    ring
  have hnd := gap_not_dvd (by omega : 0 < m) ha hdpos (by omega : 0 < s) hstsum' hstprod
  have hgap : q = p + 4 * (m * d) := by
    rw [hpeq, hqeq, hb]
    ring
  obtain ⟨u, hu, _⟩ := hsum
  let X : ℤ := (2 : ℤ) ^ ((m + 1) / 2) + ε
  have hj' : (p : ℤ) * j = 2 * X + σ * n := by
    dsimp [X]
    linear_combination hj
  have hk' : (q : ℤ) * k = 2 * X - σ * n := by
    dsimp [X]
    linear_combination hk
  obtain ⟨v, hv, hvodd, hvu, huc, hvm, hlin, hlin'⟩ :=
    quotient_coordinates (by omega : 700 < m) hm hσ hp.pos hgap heq hjk hu hj' hk' hd
  have hlinX : X = ((p : ℤ) + q) * u - (m : ℤ) * d * v := by
    have hz : 4 * (X - (((p : ℤ) + q) * u - (m : ℤ) * d * v)) = 0 := by
      linear_combination hlin
    omega
  have hop' : orderOf (2 : ZMod (4 * m * a + 1)) % 8 = 4 := hpeq ▸ hop
  have hoq' : orderOf (2 : ZMod (4 * m * (a + d) + 1)) % 8 = 4 := by
    rw [← hb, ← hqeq]
    exact hoq
  simp only [hpeq, hqeq, hb, hn'] at hp hq hlinX hlin' hbranch
  rw [hb, hn'] at hmod9
  simp only [hb] at hmod3 hsquare hab6
  exact h4 m a d s t c u v ε σ (by omega) hm hm9 hmr hm3 ha hdpos hdodd hnd hab6 hs hst
    hstsum' hstprod hsm (hn' ▸ hn) hp hq hop' hoq' hmod3 hmod9 hsquare hε hσ
    hc8 hc25 hc hmin hcr hv hvodd hvu huc hvm hlinX hlin' hbranch

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

private theorem branch_of_quotients {m p q n c j k : ℕ} {ε σ : ℤ}
    (hm : m % 2 = 1) (hε : ε ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hpq : p * q = 4 + n ^ 2) (hjk : j * k + 1 = 8 * c)
    (hj : (p : ℤ) * j = 2 * 2 ^ ((m + 1) / 2) + 2 * ε + σ * n)
    (hk : (q : ℤ) * k = 2 * 2 ^ ((m + 1) / 2) + 2 * ε - σ * n) :
    (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2) := by
  let t := (m + 1) / 2
  let x : ℤ := 2 ^ t
  have hx : x ^ 2 = 2 * 2 ^ m := by
    dsimp [x]
    rw [← pow_mul, show t * 2 = m + 1 by dsimp [t]; omega, pow_succ, mul_comm]
  change (p : ℤ) * j = 2 * x + 2 * ε + σ * n at hj
  change (q : ℤ) * k = 2 * x + 2 * ε - σ * n at hk
  change (2 : ℤ) ^ m + ε * x + 1 = _
  have hpqz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast hpq
  have hjkz : (j : ℤ) * k + 1 = 8 * (c : ℤ) := by exact_mod_cast hjk
  have hprod := congrArg₂ (· * ·) hj hk
  have hc : 8 * ((2 : ℤ) ^ m + ε * x + 1 - (c : ℤ) * (4 + (n : ℤ) ^ 2)) = 0 := by
    linear_combination (4 + (n : ℤ) ^ 2) * hjkz + ((j : ℤ) * k) * hpqz -
      hprod - 4 * hx - 4 * hε + (n : ℤ) ^ 2 * hσ
  omega

private theorem exponent_bound {m c j k : ℕ}
    (hc : 45 < c) (hjk : j * k + 1 = 8 * c)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) :
    4 * m ≤ (8 * c - 2) ^ 2 + 12 := by
  have hj : 0 < j := by
    by_contra! h
    simp [show j = 0 by omega] at hjk
    omega
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hjk
    omega
  have h1 := Nat.le_mul_of_pos_right j hk
  have h2 := Nat.le_mul_of_pos_left k hj
  have hlo : -((8 * c - 2 : ℕ) : ℤ) ≤ (j : ℤ) - k := by omega
  have hhi : (j : ℤ) - k ≤ ((8 * c - 2 : ℕ) : ℤ) := by omega
  have hprod := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
  have hp : 0 < ((j : ℤ) - k) ^ 2 + 12 := by positivity
  have hle := Int.le_of_dvd hp hd
  have hz : ((4 * m : ℕ) : ℤ) ≤ ((8 * c - 2 : ℕ) : ℤ) ^ 2 + 12 := by
    nlinarith [sq_nonneg ((j : ℤ) - k)]
  exact_mod_cast hz

private theorem least_prime_factor_bound {c m : ℕ} (hc : 45 < c) (hc25 : ¬ 25 ∣ c)
    (hcr : ∀ r : ℕ, r.Prime → r ∣ c →
      r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) :
    4 * m.minFac < c := by
  have hfactor : ∃ r : ℕ, r.Prime ∧ r ∣ c ∧ r ≠ 5 := by
    obtain ⟨s, hs, hsc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
    by_cases h : s = 5
    · subst s
      obtain ⟨u, hu⟩ := hsc
      have hu1 : u ≠ 1 := by omega
      obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd hu1
      refine ⟨r, hr, hru.trans ⟨5, by omega⟩, ?_⟩
      rintro rfl
      obtain ⟨v, hv⟩ := hru
      exact hc25 ⟨v, by rw [hu, hv]; ring⟩
    · exact ⟨s, hs, hsc, h⟩
  obtain ⟨r, hr, hrc, hr5⟩ := hfactor
  obtain ⟨hr4, ho8, hom⟩ := hcr r hr hrc
  let d := orderOf (2 : ZMod r)
  change d % 8 = 4 at ho8
  change d / 4 ∣ m at hom
  have hd : 2 ≤ d / 4 := by
    by_contra! h
    have h4 : d = 4 := by omega
    have hz : (2 : ZMod r) ^ 4 = 1 := by rw [← h4]; exact pow_orderOf_eq_one _
    have h15 : (15 : ZMod r) = 0 := by linear_combination hz
    have hdvd : r ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 r).mp (by simpa using h15)
    rcases hr.dvd_mul.mp hdvd with h3 | h5
    · have hre := Nat.le_of_dvd (by decide : 0 < 3) h3
      have hrge := hr.two_le
      omega
    · have hre := Nat.le_of_dvd (by decide : 0 < 5) h5
      have hrge := hr.two_le
      omega
  have hmin := Nat.minFac_le_of_dvd hd hom
  let _ : Fact r.Prime := ⟨hr⟩
  have hrge := hr.two_le
  have ht : (2 : ZMod r) ≠ 0 := by
    intro hz
    have h2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have horder : d ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht)
  have hle := Nat.le_of_dvd (by omega : 0 < r - 1) horder
  have hc' := Nat.le_of_dvd (by omega : 0 < c) hrc
  omega

private theorem sum_quotients {m p q n a b c j k : ℕ} {ε σ : ℤ}
    (hp : p = 4 * m * a + 1) (hq : q = 4 * m * b + 1) (hjk : j * k + 1 = 8 * c)
    (hj : (p : ℤ) * j = 2 * 2 ^ ((m + 1) / 2) + 2 * ε + σ * n)
    (hk : (q : ℤ) * k = 2 * 2 ^ ((m + 1) / 2) + 2 * ε - σ * n) :
    ∃ u : ℕ, j + k = 8 * u ∧
      (2 : ℤ) ^ ((m + 1) / 2) + ε = 2 * (u : ℤ) + m * (a * j + b * k) := by
  have hmk : (j * k) % 8 = 7 := by omega
  rw [Nat.mul_mod] at hmk
  have htable : ∀ s t : Fin 8, s.val * t.val % 8 = 7 → (s.val + t.val) % 8 = 0 := by
    decide +kernel
  have hsum : (j + k) % 8 = 0 := by
    rw [Nat.add_mod]
    exact htable ⟨j % 8, Nat.mod_lt _ (by decide)⟩ ⟨k % 8, Nat.mod_lt _ (by decide)⟩ hmk
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hsum
  refine ⟨u, hu, ?_⟩
  have huz : (j : ℤ) + k = 8 * (u : ℤ) := by exact_mod_cast hu
  have hpz : (p : ℤ) = 4 * (m : ℤ) * (a : ℤ) + 1 := by exact_mod_cast hp
  have hqz : (q : ℤ) = 4 * (m : ℤ) * (b : ℤ) + 1 := by exact_mod_cast hq
  let lhs := (2 : ℤ) ^ ((m + 1) / 2) + ε
  let rhs := 2 * (u : ℤ) + m * (a * j + b * k)
  have hfour : 4 * (lhs - rhs) = 0 := by
    dsimp [lhs, rhs]
    linear_combination -hj - hk + (j : ℤ) * hpz + (k : ℤ) * hqz + huz
  change lhs = rhs
  omega

def H1 : Prop := ∀ m n c j k : ℕ, ∀ ε : ℤ,
  367 < m → m % 2 = 1 → ¬ 9 ∣ m →
  (m % 9 = 3 → 3 ∣ n) →
  c % 8 = 5 → 45 < c → c ≤ 1589 → ¬ 25 ∣ c →
  (∀ r : ℕ, r.Prime → r ∣ c → r % 4 = 1) →
  ε ^ 2 = 1 →
  (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2) →
  j * k + 1 = 8 * c →
  ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12 →
  False

def H2 : Prop := ∀ r : ℕ, r.Prime → r % 8 = 1 →
  (r ∣ 2 ^ 373 - 2 ^ 187 + 1 → r ∣ 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301) ∧
  (r ∣ 2 ^ 373 + 2 ^ 187 + 1 → False)

def H3 : Prop := ∀ m p q n a b c j k : ℕ, ∀ ε σ : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 367 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  (ε = -1 ∨ ε = 1) → c % 8 = 5 → ¬ 25 ∣ c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  1589 < c →
  (σ = 1 ∨ σ = -1) →
  (p : ℤ) * j = (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) + σ * n →
  (q : ℤ) * k = (2 * (2 : ℤ) ^ ((m + 1) / 2) + 2 * ε) - σ * n →
  j * k + 1 = 8 * c →
  ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12 →
  4 * m ≤ (8 * c - 2) ^ 2 + 12 → 4 * m.minFac < c →
  (∃ u : ℕ, j + k = 8 * u ∧
    (2 : ℤ) ^ ((m + 1) / 2) + ε = 2 * (u : ℤ) + m * (a * j + b * k)) →
  (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2) →
  (m = 373 → ∀ r : ℕ, (r = p ∨ r = q) → r % 8 = 1 →
    (ε = -1 ∧ r ∣ 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301)) →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hsmall hwindow hlarge m p q n a b c j k ε σ hn hm hm9 hmr hm3 hm367 hp hq hp4 hq4
    hdp hdq hpq hmod8 ha hab hpar hab6 hpeq hqeq hmod3 hmod9 hsquare hε hc8 hc25 hcr
    hc45 hσ hj hk hjk hd heq
  have hεsq : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hbranch := branch_of_quotients hm hεsq hσsq heq hjk hj hk
  rcases le_or_gt c 1589 with hc | hc
  · exact hsmall m n c j k ε hm367 hm hm9 (fun h => (hmod9 h).1) hc8 hc45 hc hc25
      (fun r hr hrc => (hcr r hr hrc).1) hεsq hbranch hjk hd
  · have h373 : m = 373 → ∀ r : ℕ, (r = p ∨ r = q) → r % 8 = 1 →
        (ε = -1 ∧ r ∣ 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301) := by
      rintro rfl r hr hr8
      have hrp : r.Prime := by rcases hr with rfl | rfl <;> assumption
      have hrd : r ∣ p * q := by
        rcases hr with rfl | rfl
        · exact dvd_mul_right _ _
        · exact dvd_mul_left _ _
      have hElim := hwindow r hrp hr8
      have hpqz : (p : ℤ) * q = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
      rcases hε with rfl | rfl
      · have hnle : (2 : ℕ) ^ 187 ≤ 2 ^ 373 := by decide +kernel
        have hcast : ((2 ^ 373 - 2 ^ 187 + 1 : ℕ) : ℤ) = ((p : ℤ) * q) * c := by
          rw [mul_comm, hpqz]
          push_cast [Nat.cast_sub hnle]
          change (2 : ℤ) ^ 373 - 2 ^ 187 + 1 = _
          simpa [sub_eq_add_neg] using hbranch
        exact ⟨rfl, hElim.1 (hrd.trans ⟨c, by exact_mod_cast hcast⟩)⟩
      · have hcast : ((2 ^ 373 + 2 ^ 187 + 1 : ℕ) : ℤ) = ((p : ℤ) * q) * c := by
          rw [mul_comm, hpqz]
          push_cast
          change (2 : ℤ) ^ 373 + 2 ^ 187 + 1 = _
          simpa using hbranch
        exact (hElim.2 (hrd.trans ⟨c, by exact_mod_cast hcast⟩)).elim
    exact hlarge m p q n a b c j k ε σ hn hm hm9 hmr hm3 hm367 hp hq hp4 hq4
      hdp hdq hpq hmod8 ha hab hpar hab6 hpeq hqeq hmod3 hmod9 hsquare hε hc8 hc25 hcr
      hc hσ hj hk hjk hd (exponent_bound hc45 hjk hd) (least_prime_factor_bound hc45 hc25 hcr)
      (sum_quotients hpeq hqeq hjk hj hk) hbranch h373 heq

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

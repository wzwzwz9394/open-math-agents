import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of the lower critical-strip diagonal quadratic count bound H2 with exponent 299/500
via a 6x6 approximate determinant method in (a*v^2, a*u*v, b*v^2, b*u*v, b*u^2, 1) with M ~ X^(4/7),
Sylvester resultant decomposition (reducing Res = 0 to the 4x4 regime), degree-4 Jarnik lattice
counting O((UV/M)^(1/3)) for non-fourth-power quartics, and a 3-term bound (patch width,
quadratic second differences, and global small-slope sum) for perfect fourth powers. -/

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
open Finset
open scoped BigOperators

/-! Section 1: Elementary arithmetic, log, harmonic, and divisor bounds -/

private def P0 : ℕ := 2 ^ 60000

private lemma exists_big_X0 (N : ℕ) : ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ k ≤ N, 2 ^ k ≤ X0 :=
  ⟨2 ^ N, Nat.one_le_pow N 2 (by norm_num), fun _ hk => Nat.pow_le_pow_right (by norm_num) hk⟩

private lemma nat_linear_le_two_pow (q : ℕ) (hq : 30 ≤ q) : 120000 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma pow_le_two_pow_of_ge (e : ℕ) (he : 1800000 ≤ e) : (e + 1) ^ 60000 ≤ 2 ^ e := by
  have h1 : e + 1 ≤ 2 ^ (e / 60000) := by
    have hq : 30 ≤ e / 60000 := by omega
    have hlin := nat_linear_le_two_pow (e / 60000) hq
    omega
  calc
    (e + 1) ^ 60000 ≤ (2 ^ (e / 60000)) ^ 60000 := Nat.pow_le_pow_left h1 60000
    _ = 2 ^ (e / 60000 * 60000) := by rw [← pow_mul]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self e 60000)

private lemma log2_pow60000_le {X0 : ℕ} (hX0_1 : 1 ≤ X0) (hX0_pow : ∀ k ≤ 7000000, 2 ^ k ≤ X0)
    (X : ℕ) (hX : X0 ≤ X) : (Nat.log 2 X + 1) ^ 60000 ≤ X := by
  set k := Nat.log 2 X
  have h1800 : 2 ^ 1800000 ≤ X := le_trans (hX0_pow 1800000 (by norm_num)) hX
  have hk : 1800000 ≤ k := by
    have h := Nat.log_mono_right (b := 2) h1800
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have h1 : (k + 1) ^ 60000 ≤ 2 ^ k := pow_le_two_pow_of_ge k hk
  have hX1 : 1 ≤ X := le_trans hX0_1 hX
  have h2 : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  exact le_trans h1 h2

private lemma succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private lemma prime_factor_tau_bound (p e : ℕ) (hp : p.Prime) :
    (e + 1) ^ 60000 ≤ (if p < P0 then 1800001 ^ 60000 else 1) * p ^ e := by
  split_ifs with hlt
  · by_cases he : e ≤ 1800000
    · have h1 : (e + 1) ^ 60000 ≤ 1800001 ^ 60000 := Nat.pow_le_pow_left (by omega) 60000
      have h2 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      calc
        (e + 1) ^ 60000 ≤ 1800001 ^ 60000 := h1
        _ = 1800001 ^ 60000 * 1 := (Nat.mul_one (1800001 ^ 60000)).symm
        _ ≤ 1800001 ^ 60000 * p ^ e := Nat.mul_le_mul_left _ h2
    · have hge : 1800000 ≤ e := by omega
      have h1 : (e + 1) ^ 60000 ≤ 2 ^ e := pow_le_two_pow_of_ge e hge
      have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h3 : 1 ≤ 1800001 ^ 60000 := Nat.one_le_pow 60000 1800001 (by norm_num)
      calc
        (e + 1) ^ 60000 ≤ p ^ e := le_trans h1 h2
        _ = 1 * p ^ e := (Nat.one_mul (p ^ e)).symm
        _ ≤ 1800001 ^ 60000 * p ^ e := Nat.mul_le_mul_right _ h3
  · rw [one_mul]
    have hge : 2 ^ 60000 ≤ p := Nat.le_of_not_lt hlt
    have h1 : (e + 1) ^ 60000 ≤ (2 ^ e) ^ 60000 := Nat.pow_le_pow_left (succ_le_two_pow e) 60000
    have h2 : (2 ^ e) ^ 60000 = (2 ^ 60000) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : (2 ^ 60000) ^ e ≤ p ^ e := Nat.pow_le_pow_left hge e
    calc
      (e + 1) ^ 60000 ≤ (2 ^ e) ^ 60000 := h1
      _ = (2 ^ 60000) ^ e := h2
      _ ≤ p ^ e := h3

private lemma card_divisors_eq_prod_primeFactors (N : ℕ) (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  rw [Nat.card_divisors hN]

private lemma divisor_pow60000_le :
    ∃ Cdiv : ℕ, 1 ≤ Cdiv ∧ ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 60000 ≤ Cdiv * N := by
  let Cdiv : ℕ := ∏ p ∈ range P0, 1800001 ^ 60000
  have hCpos : 1 ≤ Cdiv := by
    dsimp [Cdiv]
    exact Finset.one_le_prod' fun _ _ => Nat.one_le_pow 60000 1800001 (by norm_num)
  refine ⟨Cdiv, hCpos, ?_⟩
  intro N hN
  have hN0 : N ≠ 0 := by omega
  rw [card_divisors_eq_prod_primeFactors N hN0, ← Finset.prod_pow]
  have hstep :
      ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ 60000 ≤
        ∏ p ∈ N.primeFactors, ((if p < P0 then 1800001 ^ 60000 else 1) * p ^ N.factorization p) := by
    apply Finset.prod_le_prod'
    intro p hp
    exact prime_factor_tau_bound p (N.factorization p) (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_mul_distrib] at hstep
  have hfac : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
    Nat.factorization_prod_pow_eq_self hN0
  rw [hfac] at hstep
  have hsmall :
      ∏ p ∈ N.primeFactors, (if p < P0 then 1800001 ^ 60000 else 1) ≤ Cdiv := by
    have h1 :
        ∏ p ∈ N.primeFactors, (if p < P0 then 1800001 ^ 60000 else 1) =
          ∏ p ∈ N.primeFactors.filter (· < P0), 1800001 ^ 60000 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [h1]
    dsimp [Cdiv]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp; exact mem_range.mpr (mem_filter.mp hp).2
    · intro p _ _; exact Nat.one_le_pow 60000 1800001 (by norm_num)
  exact le_trans hstep (Nat.mul_le_mul_right N hsmall)
private lemma harmonic_sum_le_pow (k : ℕ) :
    ∑ p ∈ Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (p : ℝ) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc (1 : ℕ) (2 ^ (m + 1)) = Icc (1 : ℕ) (2 ^ m) ∪ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ) := by
      ext p
      simp only [mem_Icc, mem_union, mem_Ioc]
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      omega
    have hdisj : Disjoint (Icc (1 : ℕ) (2 ^ m)) (Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_Icc, mem_Ioc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have hle : ∀ p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
        intro p hp
        have hlt : 2 ^ m < p := (mem_Ioc.mp hp).1
        have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
        have hleR : ((2 ^ m : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hlt
        exact one_div_le_one_div_of_le hpos hleR
      calc
        ∑ p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := sum_le_sum hle
        _ = ((Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card : ℝ) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ = 1 := by
            have hcard : (Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
              rw [Nat.card_Ioc, pow_succ]
              omega
            rw [hcard]
            have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    push_cast
    linarith

private lemma harmonic_sum_le (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ p ∈ Icc (1 : ℕ) Q, (1 : ℝ) / (p : ℝ) ≤ (Nat.log 2 Q : ℝ) + 2 := by
  have hsub : Icc (1 : ℕ) Q ⊆ Icc (1 : ℕ) (2 ^ (Nat.log 2 Q + 1)) := by
    intro p hp
    simp only [mem_Icc] at hp ⊢
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q
    omega
  have h1 : ∑ p ∈ Icc (1 : ℕ) Q, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Icc (1 : ℕ) (2 ^ (Nat.log 2 Q + 1)), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 := harmonic_sum_le_pow (Nat.log 2 Q + 1)
  push_cast at h2
  linarith


/-! Section 2: Pell-box bound (for fixed (a, b)) -/

private lemma pell_box_no_pair {a b U V h u₁ v₁ u₂ v₂ : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hu₁_lo : U ≤ u₁) (hu₂_hi : u₂ < 2 * U)
    (hv₁_lo : V ≤ v₁) (hv₂_hi : v₂ < 2 * V)
    (heq₁ : a * u₁ ^ 2 = b * v₁ ^ 2 + h)
    (heq₂ : a * u₂ ^ 2 = b * v₂ ^ 2 + h)
    (hlt : u₁ < u₂)
    (hmod_u : u₁ % h = u₂ % h)
    (hmod_v : v₁ % h = v₂ % h) : False := by
  have hv_lt : v₁ < v₂ := by
    have hsq : b * v₁ ^ 2 < b * v₂ ^ 2 := by
      have : u₁ ^ 2 < u₂ ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have hmul : a * u₁ ^ 2 < a * u₂ ^ 2 := Nat.mul_lt_mul_of_pos_left this (by omega)
      omega
    have hvsq : v₁ ^ 2 < v₂ ^ 2 := lt_of_mul_lt_mul_left hsq (Nat.zero_le b)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hvsq
  have hcross_lt : u₂ * v₁ < u₁ * v₂ := by
    have hdiff : a * (u₂ * v₁) ^ 2 < a * (u₁ * v₂) ^ 2 := by
      have h1 : a * (u₁ * v₂) ^ 2 = (a * u₁ ^ 2) * v₂ ^ 2 := by ring
      have h2 : a * (u₂ * v₁) ^ 2 = (a * u₂ ^ 2) * v₁ ^ 2 := by ring
      rw [h1, h2, heq₁, heq₂]
      have hvsq : v₁ ^ 2 < v₂ ^ 2 := Nat.pow_lt_pow_left hv_lt (by norm_num)
      have hmul : h * v₁ ^ 2 < h * v₂ ^ 2 := Nat.mul_lt_mul_of_pos_left hvsq (by omega)
      have hring1 : (b * v₁ ^ 2 + h) * v₂ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₂ ^ 2 := by ring
      have hring2 : (b * v₂ ^ 2 + h) * v₁ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₁ ^ 2 := by ring
      omega
    have hsq : (u₂ * v₁) ^ 2 < (u₁ * v₂) ^ 2 := lt_of_mul_lt_mul_left hdiff (Nat.zero_le a)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdiag_lt : b * v₁ * v₂ < a * u₁ * u₂ := by
    have hsq : (b * v₁ * v₂) ^ 2 < (a * u₁ * u₂) ^ 2 := by
      have h1 : (a * u₁ * u₂) ^ 2 = (a * u₁ ^ 2) * (a * u₂ ^ 2) := by ring
      have h2 : (b * v₁ * v₂) ^ 2 = (b * v₁ ^ 2) * (b * v₂ ^ 2) := by ring
      rw [h1, h2, heq₁, heq₂]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdu : h ∣ u₂ - u₁ := by
    refine ⟨u₂ / h - u₁ / h, ?_⟩
    have h1 := Nat.div_add_mod u₁ h
    have h2 := Nat.div_add_mod u₂ h
    have hle : u₁ / h ≤ u₂ / h := Nat.div_le_div_right (le_of_lt hlt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdv : h ∣ v₂ - v₁ := by
    refine ⟨v₂ / h - v₁ / h, ?_⟩
    have h1 := Nat.div_add_mod v₁ h
    have h2 := Nat.div_add_mod v₂ h
    have hle : v₁ / h ≤ v₂ / h := Nat.div_le_div_right (le_of_lt hv_lt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hY_dvd : (h : ℤ) ∣ (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
    have hrew : (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ =
        (u₁ : ℤ) * ((v₂ - v₁ : ℕ) : ℤ) - ((u₂ - u₁ : ℕ) : ℤ) * v₁ := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      rw [hv, hu]; ring
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_mul_of_dvd_right hdvZ _) (dvd_mul_of_dvd_left hduZ _)
  have hX_dvd : (h : ℤ) ∣ (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
    have hrew : (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ =
        (a : ℤ) * u₁ * ((u₂ - u₁ : ℕ) : ℤ) + (h : ℤ) - (b : ℤ) * v₁ * ((v₂ - v₁ : ℕ) : ℤ) := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      have he1 : (a : ℤ) * (u₁ : ℤ) ^ 2 = (b : ℤ) * (v₁ : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast heq₁
      rw [hv, hu]; linarith [he1]
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hduZ _) (dvd_refl _)) (dvd_mul_of_dvd_right hdvZ _)
  rcases hX_dvd with ⟨X₀, hX₀⟩
  rcases hY_dvd with ⟨Y₀, hY₀⟩
  have hX₀_pos : 1 ≤ X₀ := by
    have hpos : (0 : ℤ) < (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
      have : (b : ℤ) * v₁ * v₂ < (a : ℤ) * u₁ * u₂ := by exact_mod_cast hdiag_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < X₀ := by nlinarith only [hpos, hh_pos, hX₀]
    omega
  have hY₀_pos : 1 ≤ Y₀ := by
    have hpos : (0 : ℤ) < (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
      have : (u₂ : ℤ) * v₁ < (u₁ : ℤ) * v₂ := by exact_mod_cast hcross_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < Y₀ := by nlinarith only [hpos, hh_pos, hY₀]
    omega
  set sa : ℝ := Real.sqrt (a : ℝ)
  set sb : ℝ := Real.sqrt (b : ℝ)
  have hsa_sq : sa ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hsa_ge1 : (1 : ℝ) ≤ sa := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simpa [sa] using Real.sqrt_le_sqrt haR
  have hsb_ge1 : (1 : ℝ) ≤ sb := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    simpa [sb] using Real.sqrt_le_sqrt hbR
  have hX₀R : (a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) = (h : ℝ) * (X₀ : ℝ) := by
    exact_mod_cast hX₀
  have hY₀R : (u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ) = (h : ℝ) * (Y₀ : ℝ) := by
    exact_mod_cast hY₀
  have heq₁R : (a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2 = (h : ℝ) := by
    have : (a : ℝ) * (u₁ : ℝ) ^ 2 = (b : ℝ) * (v₁ : ℝ) ^ 2 + (h : ℝ) := by exact_mod_cast heq₁
    linarith
  have hid :
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb)) =
        (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
    have hexp :
        ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
          ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) =
        ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) *
          ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
      calc
        ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
          ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb)
          = ((sa ^ 2) * (u₁ : ℝ) * (u₂ : ℝ) - (sb ^ 2) * (v₁ : ℝ) * (v₂ : ℝ) +
              ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
              ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by rw [hsa_sq, hsb_sq]
        _ = ((sa ^ 2) * (u₁ : ℝ) ^ 2 - (sb ^ 2) * (v₁ : ℝ) ^ 2) *
              ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by ring
        _ = ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) *
              ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by rw [hsa_sq, hsb_sq]
    calc
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb))
        = ((h : ℝ) * (X₀ : ℝ) + ((h : ℝ) * (Y₀ : ℝ)) * (sa * sb)) *
            ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by ring
      _ = ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
            ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by rw [← hX₀R, ← hY₀R]
      _ = ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) *
            ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := hexp
      _ = (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by rw [heq₁R]
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hprod_eq :
      ((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) =
        (u₂ : ℝ) * sa + (v₂ : ℝ) * sb :=
    mul_left_cancel₀ hhR.ne' hid
  have hunit_ge2 : (2 : ℝ) ≤ (X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb) := by
    have hX1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_pos
    have hY1 : (1 : ℝ) ≤ (Y₀ : ℝ) := by exact_mod_cast hY₀_pos
    have hss : (1 : ℝ) ≤ sa * sb := by nlinarith
    nlinarith
  have hsum_pos : (0 : ℝ) < (u₁ : ℝ) * sa + (v₁ : ℝ) * sb := by
    have : (0 : ℝ) < (u₁ : ℝ) := by exact_mod_cast (show 0 < u₁ by omega)
    have : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast (show 0 < v₁ by omega)
    nlinarith
  have hlt2 : (u₂ : ℝ) * sa + (v₂ : ℝ) * sb < 2 * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by
    have hu2 : (u₂ : ℝ) < 2 * (u₁ : ℝ) := by exact_mod_cast (show u₂ < 2 * u₁ by omega)
    have hv2 : (v₂ : ℝ) < 2 * (v₁ : ℝ) := by exact_mod_cast (show v₂ < 2 * v₁ by omega)
    nlinarith
  nlinarith

private lemma card_fixed_ab_le {U V h a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ t ∈ T, t.1.1 = a ∧ t.1.2 = b ∧
      U ≤ t.2.1 ∧ t.2.1 < 2 * U ∧ V ≤ t.2.2 ∧ t.2.2 < 2 * V ∧
      t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h) :
    T.card ≤ h ^ 2 := by
  let f : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun t => (t.2.1 % h, t.2.2 % h)
  have hmaps : ∀ t ∈ T, f t ∈ (range h) ×ˢ (range h) := by
    intro t _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  have hinj : Set.InjOn f T := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rcases hT t₁ ht₁ with ⟨ha₁, hb₁, hu₁_lo, hu₁_hi, hv₁_lo, hv₁_hi, heq₁⟩
    rcases hT t₂ ht₂ with ⟨ha₂, hb₂, hu₂_lo, hu₂_hi, hv₂_lo, hv₂_hi, heq₂⟩
    rw [ha₁, hb₁] at heq₁
    rw [ha₂, hb₂] at heq₂
    have hmu : t₁.2.1 % h = t₂.2.1 % h := congrArg Prod.fst hfeq
    have hmv : t₁.2.2 % h = t₂.2.2 % h := congrArg Prod.snd hfeq
    have hu_eq : t₁.2.1 = t₂.2.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact pell_box_no_pair ha hb hh hu₁_lo hu₂_hi hv₁_lo hv₂_hi heq₁ heq₂ hlt hmu hmv
      · exact pell_box_no_pair ha hb hh hu₂_lo hu₁_hi hv₂_lo hv₁_hi heq₂ heq₁ hgt hmu.symm hmv.symm
    have hv_eq : t₁.2.2 = t₂.2.2 := by
      have hsq : b * t₁.2.2 ^ 2 = b * t₂.2.2 ^ 2 := by
        rw [hu_eq] at heq₁; omega
      have hvsq : t₁.2.2 ^ 2 = t₂.2.2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hsq
      nlinarith
    ext
    · omega
    · omega
    · exact hu_eq
    · exact hv_eq
  calc
    T.card ≤ ((range h) ×ˢ (range h)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = h ^ 2 := by rw [card_product, card_range]; ring


/-! Section 3: 6x6 approximate determinant method and orthogonal vector -/

-- 1. General Vandermonde-style 4x4 with missing degree 3: det(1, x, x^2, x^4)
private lemma det4_1_x_x2_x4 (x : Fin 4 → ℝ) :
    (Matrix.of fun i : Fin 4 => ![1, x i, x i ^ 2, x i ^ 4]).det =
      (x 0 + x 1 + x 2 + x 3) * (Matrix.vandermonde x).det := by
  have hL : (Matrix.of fun i : Fin 4 => ![1, x i, x i ^ 2, x i ^ 4]).det =
      (x 0 + x 1 + x 2 + x 3) *
        ((x 1 - x 0) * (x 2 - x 0) * (x 3 - x 0) * (x 2 - x 1) * (x 3 - x 1) * (x 3 - x 2)) := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  have hR : (Matrix.vandermonde x).det =
      (x 1 - x 0) * (x 2 - x 0) * (x 3 - x 0) * (x 2 - x 1) * (x 3 - x 1) * (x 3 - x 2) := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [hL, hR]

private lemma sum_fin_sub_eq (n : ℕ) : ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, add_zero]
    have hstep : ∑ i : Fin m, (m - i.1) = (∑ i : Fin m, (m - 1 - i.1)) + m := by
      cases m with
      | zero => simp
      | succ k =>
        have h1 : ∀ i : Fin (k + 1), k + 1 - i.1 = (k - i.1) + 1 := fun i => by omega
        have h2 : ∀ i : Fin (k + 1), k + 1 - 1 - i.1 = k - i.1 := fun i => by omega
        simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hstep, ih]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
      have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [h1, h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

-- Helper: bound |det (Matrix.vandermonde x)| when 0 <= x i <= W
private lemma abs_det_vandermonde_le {n : ℕ} {W : ℝ} (hW : 0 ≤ W) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ W) :
    |(Matrix.vandermonde x).det| ≤ W ^ (n * (n - 1) / 2) := by
  rw [Matrix.det_vandermonde, abs_prod]
  have hterm : ∀ i : Fin n, |∏ j ∈ Finset.Ioi i, (x j - x i)| ≤ ∏ _j ∈ Finset.Ioi i, W := by
    intro i
    rw [abs_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro j _
    rw [abs_le]
    have hi := hx i
    have hj := hx j
    constructor <;> linarith
  have h1 : ∏ i : Fin n, |∏ j ∈ Finset.Ioi i, (x j - x i)| ≤
      ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, W := by
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    exact hterm i
  refine h1.trans_eq ?_
  simp only [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hcard : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.1 := by
    intro i
    have hbij : (Finset.Ioi i).card = (Finset.Ioo i.1 n).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        have hlt : i.1 < j.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
        exact mem_Ioo.mpr ⟨hlt, j.2⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro m hm; rcases mem_Ioo.mp hm with ⟨h1, h2⟩
        exact ⟨⟨m, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr h1), rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  exact sum_fin_sub_eq n

-- Row-scaling determinant bound for Vandermonde
private lemma abs_det_scaled_vandermonde_le {n : ℕ} {Amax W : ℝ} (hA : 0 ≤ Amax) (hW : 0 ≤ W)
    (A x : Fin n → ℝ) (hAi : ∀ i, 0 ≤ A i ∧ A i ≤ Amax) (hxi : ∀ i, 0 ≤ x i ∧ x i ≤ W) :
    |(Matrix.of fun i j : Fin n => A i * x i ^ (j : ℕ)).det| ≤ Amax ^ n * W ^ (n * (n - 1) / 2) := by
  have hrew : (Matrix.of fun i j : Fin n => A i * x i ^ (j : ℕ)) =
      Matrix.diagonal A * Matrix.vandermonde x := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.vandermonde]
  rw [hrew, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
  have h1 : |∏ i : Fin n, A i| ≤ Amax ^ n := by
    rw [abs_prod]
    calc
      ∏ i : Fin n, |A i| ≤ ∏ _i : Fin n, Amax :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_of_nonneg (hAi i).1]; exact (hAi i).2
      _ = Amax ^ n := by simp
  exact mul_le_mul h1 (abs_det_vandermonde_le hW x hxi) (abs_nonneg _) (pow_nonneg hA n)

-- General 1-column Laplace bound along last column
private lemma abs_det_succ_last_col_le {n : ℕ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ i : Fin (n + 1), |M i (Fin.last n)| ≤ B)
    (hsub : ∀ i : Fin (n + 1), |(M.submatrix i.succAbove Fin.castSucc).det| ≤ C) :
    |M.det| ≤ ((n + 1 : ℕ) : ℝ) * B * C := by
  rw [Matrix.det_succ_column M (Fin.last n)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : Fin (n + 1), |(-1 : ℝ) ^ ((i : ℕ) + (Fin.last n : ℕ)) * M i (Fin.last n) *
        (M.submatrix i.succAbove (Fin.last n).succAbove).det|
      ≤ ∑ _i : Fin (n + 1), B * C := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hsc : (Fin.last n).succAbove = Fin.castSucc := by
          ext j; simp [Fin.succAbove, Fin.lt_def]
        rw [hsc]
        exact mul_le_mul (hcol i) (hsub i) (abs_nonneg _) hB
    _ = ((n + 1 : ℕ) : ℝ) * B * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

-- 6x6 exact column-shift + 5-term bound
private lemma abs_det4_scaled_1_x_x2_x4 {Amax W : ℝ} (hA : 0 ≤ Amax) (hW : 0 ≤ W)
    (A x : Fin 4 → ℝ) (hAi : ∀ i, 0 ≤ A i ∧ A i ≤ Amax) (hxi : ∀ i, 0 ≤ x i ∧ x i ≤ W) :
    |(Matrix.of fun p : Fin 4 => ![A p, A p * x p, A p * x p ^ 2, A p * x p ^ 4]).det| ≤
      4 * Amax ^ 4 * W ^ 7 := by
  have hfac : (Matrix.of fun p : Fin 4 => ![A p, A p * x p, A p * x p ^ 2, A p * x p ^ 4]) =
      Matrix.diagonal A * Matrix.of (fun p : Fin 4 => ![1, x p, x p ^ 2, x p ^ 4]) := by
    ext p c; fin_cases c <;> simp [Matrix.diagonal_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, det4_1_x_x2_x4, abs_mul, abs_mul]
  have hprod : |∏ p : Fin 4, A p| ≤ Amax ^ 4 := by
    rw [abs_prod]
    calc
      ∏ p : Fin 4, |A p| ≤ ∏ _p : Fin 4, Amax :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => by rw [abs_of_nonneg (hAi p).1]; exact (hAi p).2
      _ = Amax ^ 4 := by simp
  have hsum4 : |x 0 + x 1 + x 2 + x 3| ≤ 4 * W := by
    rw [abs_of_nonneg (by linarith [(hxi 0).1, (hxi 1).1, (hxi 2).1, (hxi 3).1])]
    linarith [(hxi 0).2, (hxi 1).2, (hxi 2).2, (hxi 3).2]
  have hvand : |(Matrix.vandermonde x).det| ≤ W ^ 6 := by
    simpa using abs_det_vandermonde_le hW x hxi
  have h23 := mul_le_mul hsum4 hvand (abs_nonneg _) (by positivity)
  have h123 := mul_le_mul hprod h23 (by positivity) (pow_nonneg hA 4)
  linarith [h123]

private lemma det6R_term4 {Amax hR W : ℝ} (hA : 0 ≤ Amax) (hh : 0 ≤ hR) (hW : 0 ≤ W)
    (A d : Fin 6 → ℝ) (hAi : ∀ i, 0 ≤ A i ∧ A i ≤ Amax) (hdi : ∀ i, 0 ≤ d i ∧ d i ≤ W) :
    |(Matrix.of fun i : Fin 6 => ![A i, A i * d i, A i * d i ^ 2, -hR * d i, A i * d i ^ 4, 1]).det| ≤
      120 * hR * Amax ^ 4 * W ^ 8 := by
  let sw : Equiv.Perm (Fin 6) := Equiv.swap 3 4
  let N : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i : Fin 6 => ![A i, A i * d i, A i * d i ^ 2, A i * d i ^ 4, -hR * d i, 1]
  have hsw : |(Matrix.of fun i : Fin 6 => ![A i, A i * d i, A i * d i ^ 2, -hR * d i, A i * d i ^ 4, 1]).det| =
      |N.det| := by
    have h1 : (Matrix.of fun i : Fin 6 => ![A i, A i * d i, A i * d i ^ 2, -hR * d i, A i * d i ^ 4, 1]).submatrix id sw = N := by
      ext i j; fin_cases j <;> simp [N, sw, Equiv.swap_apply_def]
    rw [← h1, Matrix.det_permute', abs_mul]
    simp [sw]
  rw [hsw]
  have h := abs_det_succ_last_col_le (B := 1) (C := 5 * (hR * W) * (4 * Amax ^ 4 * W ^ 7))
    (by norm_num) (by positivity) N (fun i => by simp [N])
    (fun i => by
      apply abs_det_succ_last_col_le (B := hR * W) (C := 4 * Amax ^ 4 * W ^ 7) (by positivity) (by positivity)
      · intro r
        have hval : (N.submatrix i.succAbove Fin.castSucc) r (Fin.last 4) = -hR * d (i.succAbove r) := rfl
        rw [hval, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hh (hdi _).1)]
        exact mul_le_mul_of_nonneg_left (hdi _).2 hh
      · intro r
        let f := fun p : Fin 4 => i.succAbove (r.succAbove p)
        have hsub_eq : (N.submatrix i.succAbove Fin.castSucc).submatrix r.succAbove Fin.castSucc =
            Matrix.of fun p : Fin 4 => ![A (f p), A (f p) * d (f p), A (f p) * d (f p) ^ 2, A (f p) * d (f p) ^ 4] := by
          ext p c; fin_cases c <;> rfl
        rw [hsub_eq]
        exact abs_det4_scaled_1_x_x2_x4 hA hW (fun p => A (f p)) (fun p => d (f p)) (fun p => hAi _) (fun p => hdi _))
  push_cast at h; linarith [h]

private lemma det6R_term5 {Amax hR W : ℝ} (hA : 0 ≤ Amax) (hh : 0 ≤ hR) (hW : 0 ≤ W)
    (A d : Fin 6 → ℝ) (hAi : ∀ i, 0 ≤ A i ∧ A i ≤ Amax) (hdi : ∀ i, 0 ≤ d i ∧ d i ≤ W) :
    |(Matrix.of fun i : Fin 6 => ![A i, A i * d i, A i * d i ^ 2, -hR * d i, -hR * d i ^ 2, 1]).det| ≤
      120 * hR ^ 2 * Amax ^ 3 * W ^ 6 := by
  let N : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i : Fin 6 => ![A i, A i * d i, A i * d i ^ 2, -hR * d i, -hR * d i ^ 2, 1]
  have h := abs_det_succ_last_col_le (B := 1) (C := 5 * (hR * W ^ 2) * (4 * (hR * W) * (Amax ^ 3 * W ^ 3)))
    (by norm_num) (by positivity) N (fun i => by simp [N])
    (fun i => by
      apply abs_det_succ_last_col_le (B := hR * W ^ 2) (C := 4 * (hR * W) * (Amax ^ 3 * W ^ 3))
        (by positivity) (by positivity)
      · intro r
        have hval : (N.submatrix i.succAbove Fin.castSucc) r (Fin.last 4) = -hR * d (i.succAbove r) ^ 2 := rfl
        rw [hval, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hh (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hdi _).1 (hdi _).2 2) hh
      · intro r
        apply abs_det_succ_last_col_le (B := hR * W) (C := Amax ^ 3 * W ^ 3) (by positivity) (by positivity)
        · intro q
          have hval : ((N.submatrix i.succAbove Fin.castSucc).submatrix r.succAbove Fin.castSucc) q (Fin.last 3) =
              -hR * d (i.succAbove (r.succAbove q)) := rfl
          rw [hval, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hh (hdi _).1)]
          exact mul_le_mul_of_nonneg_left (hdi _).2 hh
        · intro q
          let f := fun p : Fin 3 => i.succAbove (r.succAbove (q.succAbove p))
          have hsub_eq : ((N.submatrix i.succAbove Fin.castSucc).submatrix r.succAbove Fin.castSucc).submatrix q.succAbove Fin.castSucc =
              Matrix.of fun p c : Fin 3 => A (f p) * d (f p) ^ (c : ℕ) := by
            ext p c
            fin_cases c
            · change A (f p) = A (f p) * d (f p) ^ 0; ring
            · change A (f p) * d (f p) = A (f p) * d (f p) ^ 1; ring
            · change A (f p) * d (f p) ^ 2 = A (f p) * d (f p) ^ 2; rfl
          rw [hsub_eq]
          simpa using abs_det_scaled_vandermonde_le hA hW (fun p => A (f p)) (fun p => d (f p))
            (fun p => hAi _) (fun p => hdi _))
  push_cast at h; linarith [h]

private lemma det6R_bound {Amax hR t0 W : ℝ}
    (hA : 0 ≤ Amax) (hh : 0 ≤ hR) (ht0 : 0 ≤ t0) (hW : 0 ≤ W)
    (A d : Fin 6 → ℝ)
    (hAi : ∀ i, 0 ≤ A i ∧ A i ≤ Amax)
    (hdi : ∀ i, 0 ≤ d i ∧ d i ≤ W) :
    |(Matrix.of fun i : Fin 6 =>
      let r := t0 + d i
      ![A i, A i * r, A i * r ^ 2 - hR, A i * r ^ 3 - hR * r, A i * r ^ 4 - hR * r ^ 2, 1]).det| ≤
      6 * Amax ^ 5 * W ^ 10 + 60 * hR * t0 * Amax ^ 4 * W ^ 7 +
      150 * hR * Amax ^ 4 * W ^ 8 + 120 * hR ^ 2 * Amax ^ 3 * W ^ 6 := by
  let M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i : Fin 6 =>
    let r := t0 + d i
    ![A i, A i * r, A i * r ^ 2 - hR, A i * r ^ 3 - hR * r, A i * r ^ 4 - hR * r ^ 2, 1]
  let C1 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of ![
    ![1, -t0, t0 ^ 2, -t0 ^ 3, t0 ^ 4, 0],
    ![0, 1, -2 * t0, 3 * t0 ^ 2, -4 * t0 ^ 3, 0],
    ![0, 0, 1, -3 * t0, 6 * t0 ^ 2, 0],
    ![0, 0, 0, 1, -4 * t0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]
  ]
  let C2 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of ![
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, hR, -2 * hR * t0, 3 * hR * t0 ^ 2, 1]
  ]
  have hC1_det : C1.det = 1 := by
    have htri : C1.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [C1]
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [Fin.prod_univ_six, C1]
  have hC2_det : C2.det = 1 := by
    have htri : C2.transpose.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [C2]
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    simp [Fin.prod_univ_six, C2]
  let M2 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i : Fin 6 =>
    ![A i, A i * d i, A i * d i ^ 2, A i * d i ^ 3 - hR * d i,
      A i * d i ^ 4 + 2 * hR * t0 * d i - hR * d i ^ 2, 1]
  have hM_mul : M * C1 * C2 = M2 := by
    ext i j
    fin_cases j <;> simp [M, C1, C2, M2, Matrix.mul_apply, Fin.sum_univ_six] <;> ring
  have hdet_eq : M.det = M2.det := by
    rw [← hM_mul, Matrix.det_mul, Matrix.det_mul, hC1_det, hC2_det, mul_one, mul_one]
  rw [show (Matrix.of fun i : Fin 6 =>
      let r := t0 + d i
      ![A i, A i * r, A i * r ^ 2 - hR, A i * r ^ 3 - hR * r, A i * r ^ 4 - hR * r ^ 2, 1]).det = M.det from rfl, hdet_eq]
  -- Split col 3 and col 4 by multilinearity
  let mkM (c3 c4 : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i : Fin 6 =>
    ![A i, A i * d i, A i * d i ^ 2, c3 i, c4 i, 1]
  have hsplit3 : ∀ a3 b3 c4 : Fin 6 → ℝ,
      (mkM (fun i => a3 i + b3 i) c4).det = (mkM a3 c4).det + (mkM b3 c4).det := by
    intro a3 b3 c4
    have h := Matrix.det_updateCol_add (mkM a3 c4) 3 a3 b3
    have h1 : (mkM a3 c4).updateCol 3 (a3 + b3) = mkM (fun i => a3 i + b3 i) c4 := by
      ext i j; fin_cases j <;> simp [mkM]
    have h2 : (mkM a3 c4).updateCol 3 a3 = mkM a3 c4 := by
      ext i j; fin_cases j <;> simp [mkM]
    have h3 : (mkM a3 c4).updateCol 3 b3 = mkM b3 c4 := by
      ext i j; fin_cases j <;> simp [mkM]
    rw [h1, h2, h3] at h; exact h
  have hsplit4 : ∀ c3 a4 b4 : Fin 6 → ℝ,
      (mkM c3 (fun i => a4 i + b4 i)).det = (mkM c3 a4).det + (mkM c3 b4).det := by
    intro c3 a4 b4
    have h := Matrix.det_updateCol_add (mkM c3 a4) 4 a4 b4
    have h1 : (mkM c3 a4).updateCol 4 (a4 + b4) = mkM c3 (fun i => a4 i + b4 i) := by
      ext i j; fin_cases j <;> simp [mkM]
    have h2 : (mkM c3 a4).updateCol 4 a4 = mkM c3 a4 := by
      ext i j; fin_cases j <;> simp [mkM]
    have h3 : (mkM c3 a4).updateCol 4 b4 = mkM c3 b4 := by
      ext i j; fin_cases j <;> simp [mkM]
    rw [h1, h2, h3] at h; exact h
  have hM2_eq : M2 = mkM (fun i => A i * d i ^ 3 + (-hR * d i))
      (fun i => (A i * d i ^ 4 + 2 * hR * t0 * d i) + (-hR * d i ^ 2)) := by
    ext i j; fin_cases j <;> simp [M2, mkM] <;> ring
  have hzero_col : (mkM (fun i => -hR * d i) (fun i => 2 * hR * t0 * d i)).det = 0 := by
    let B0 := mkM (fun i => d i) (fun i => d i)
    let B1 := B0.updateCol 3 ((-hR) • fun i => d i)
    have h1 : mkM (fun i => -hR * d i) (fun i => 2 * hR * t0 * d i) =
        B1.updateCol 4 ((2 * hR * t0) • fun i => d i) := by
      ext i j; fin_cases j <;> simp [mkM, B1, B0]
    rw [h1, Matrix.det_updateCol_smul]
    have h2 : B1.updateCol 4 (fun i => d i) = B0.updateCol 3 ((-hR) • fun i => d i) := by
      ext i j; fin_cases j <;> simp [mkM, B1, B0]
    rw [h2, Matrix.det_updateCol_smul]
    have hB0 : (B0.updateCol 3 (fun i => d i)).det = 0 := by
      apply Matrix.det_zero_of_column_eq (show (3 : Fin 6) ≠ 4 by decide)
      intro i; simp [B0, mkM]
    rw [hB0, mul_zero, mul_zero]
  rw [hM2_eq, hsplit3, hsplit4, hsplit4, hsplit4, hsplit4, hzero_col, add_zero]
  -- Bound each of the 5 determinants!
  have hT1 : |(mkM (fun i => A i * d i ^ 3) (fun i => A i * d i ^ 4)).det| ≤ 6 * Amax ^ 5 * W ^ 10 := by
    have h := abs_det_succ_last_col_le (B := 1) (C := Amax ^ 5 * W ^ 10) (by norm_num) (by positivity)
      (mkM (fun i => A i * d i ^ 3) (fun i => A i * d i ^ 4))
      (fun i => by simp [mkM])
      (fun i => by
        have hsub_eq : (mkM (fun i => A i * d i ^ 3) (fun i => A i * d i ^ 4)).submatrix i.succAbove Fin.castSucc =
            Matrix.of fun r c : Fin 5 => A (i.succAbove r) * d (i.succAbove r) ^ (c : ℕ) := by
          ext r c; fin_cases c <;> simp [mkM]
        rw [hsub_eq]
        simpa using abs_det_scaled_vandermonde_le hA hW (fun r => A (i.succAbove r)) (fun r => d (i.succAbove r))
          (fun r => hAi _) (fun r => hdi _))
    push_cast at h; linarith [h]
  have hT2 : |(mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i)).det| ≤ 60 * hR * t0 * Amax ^ 4 * W ^ 7 := by
    have h := abs_det_succ_last_col_le (B := 1) (C := 5 * (2 * hR * t0 * W) * (Amax ^ 4 * W ^ 6))
      (by norm_num) (by positivity)
      (mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i))
      (fun i => by simp [mkM])
      (fun i => by
        apply abs_det_succ_last_col_le (B := 2 * hR * t0 * W) (C := Amax ^ 4 * W ^ 6) (by positivity) (by positivity)
        · intro r
          have hval : ((mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i)).submatrix i.succAbove Fin.castSucc) r (Fin.last 4) =
              2 * hR * t0 * d (i.succAbove r) := rfl
          rw [hval, abs_of_nonneg (mul_nonneg (by positivity) (hdi _).1)]
          exact mul_le_mul_of_nonneg_left (hdi _).2 (by positivity)
        · intro r
          have hsub_eq : ((mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i)).submatrix i.succAbove Fin.castSucc).submatrix r.succAbove Fin.castSucc =
              Matrix.of fun p c : Fin 4 => A (i.succAbove (r.succAbove p)) * d (i.succAbove (r.succAbove p)) ^ (c : ℕ) := by
            ext p c; fin_cases c <;> simp [mkM]
          rw [hsub_eq]
          simpa using abs_det_scaled_vandermonde_le hA hW
            (fun p => A (i.succAbove (r.succAbove p))) (fun p => d (i.succAbove (r.succAbove p)))
            (fun p => hAi _) (fun p => hdi _))
    push_cast at h; linarith [h]
  have hT3 : |(mkM (fun i => A i * d i ^ 3) (fun i => -hR * d i ^ 2)).det| ≤ 30 * hR * Amax ^ 4 * W ^ 8 := by
    have h := abs_det_succ_last_col_le (B := 1) (C := 5 * (hR * W ^ 2) * (Amax ^ 4 * W ^ 6))
      (by norm_num) (by positivity)
      (mkM (fun i => A i * d i ^ 3) (fun i => -hR * d i ^ 2))
      (fun i => by simp [mkM])
      (fun i => by
        apply abs_det_succ_last_col_le (B := hR * W ^ 2) (C := Amax ^ 4 * W ^ 6) (by positivity) (by positivity)
        · intro r
          have hval : ((mkM (fun i => A i * d i ^ 3) (fun i => -hR * d i ^ 2)).submatrix i.succAbove Fin.castSucc) r (Fin.last 4) =
              -hR * d (i.succAbove r) ^ 2 := rfl
          rw [hval, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hh (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hdi _).1 (hdi _).2 2) hh
        · intro r
          have hsub_eq : ((mkM (fun i => A i * d i ^ 3) (fun i => -hR * d i ^ 2)).submatrix i.succAbove Fin.castSucc).submatrix r.succAbove Fin.castSucc =
              Matrix.of fun p c : Fin 4 => A (i.succAbove (r.succAbove p)) * d (i.succAbove (r.succAbove p)) ^ (c : ℕ) := by
            ext p c; fin_cases c <;> simp [mkM]
          rw [hsub_eq]
          simpa using abs_det_scaled_vandermonde_le hA hW
            (fun p => A (i.succAbove (r.succAbove p))) (fun p => d (i.succAbove (r.succAbove p)))
            (fun p => hAi _) (fun p => hdi _))
    push_cast at h; linarith [h]
  have hT4 : |(mkM (fun i => -hR * d i) (fun i => A i * d i ^ 4)).det| ≤ 120 * hR * Amax ^ 4 * W ^ 8 :=
    det6R_term4 hA hh hW A d hAi hdi
  have hT5 : |(mkM (fun i => -hR * d i) (fun i => -hR * d i ^ 2)).det| ≤ 120 * hR ^ 2 * Amax ^ 3 * W ^ 6 :=
    det6R_term5 hA hh hW A d hAi hdi
  have habs := abs_add_le ((mkM (fun i => A i * d i ^ 3) (fun i => A i * d i ^ 4)).det +
      (mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i)).det +
      (mkM (fun i => A i * d i ^ 3) (fun i => -hR * d i ^ 2)).det)
    ((mkM (fun i => -hR * d i) (fun i => A i * d i ^ 4)).det +
      (mkM (fun i => -hR * d i) (fun i => -hR * d i ^ 2)).det)
  have habs1 := abs_add_le ((mkM (fun i => A i * d i ^ 3) (fun i => A i * d i ^ 4)).det +
      (mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i)).det)
    ((mkM (fun i => A i * d i ^ 3) (fun i => -hR * d i ^ 2)).det)
  have habs2 := abs_add_le ((mkM (fun i => A i * d i ^ 3) (fun i => A i * d i ^ 4)).det)
    ((mkM (fun i => A i * d i ^ 3) (fun i => 2 * hR * t0 * d i)).det)
  have habs3 := abs_add_le ((mkM (fun i => -hR * d i) (fun i => A i * d i ^ 4)).det)
    ((mkM (fun i => -hR * d i) (fun i => -hR * d i ^ 2)).det)
  linarith [habs, habs1, habs2, habs3, hT1, hT2, hT3, hT4, hT5]

-- 2. General orthogonal vector lemma for det6 = 0!
private lemma abs_det_int_le {r : ℕ} {B : ℤ} (hB : 1 ≤ B) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (Nat.factorial r : ℤ) * B ^ r := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin r), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, abs_prod]
        calc
          ∏ i : Fin r, |M (σ i) i| ≤ ∏ _i : Fin r, B :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hM (σ i) i
          _ = B ^ r := by simp
    _ = (Nat.factorial r : ℤ) * B ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma exists_ortho_vec_of_det6_zero {α : Type*} (S : Finset α)
    (f : α → Fin 6 → ℤ) {B : ℤ} (hB : 1 ≤ B)
    (hf : ∀ s ∈ S, ∀ j, |f s j| ≤ B)
    (hdet : ∀ s : Fin 6 → α, (∀ i, s i ∈ S) → (Matrix.of fun i j => f (s i) j).det = 0) :
    ∃ c : Fin 6 → ℤ, (∃ j, c j ≠ 0) ∧ (∀ j, |c j| ≤ 120 * B ^ 5) ∧
      (∀ s ∈ S, ∑ j : Fin 6, c j * f s j = 0) := by
  classical
  let good (r : ℕ) : Prop :=
    ∃ (s : Fin r → α) (col : Fin r → Fin 6), (∀ i, s i ∈ S) ∧
      (Matrix.of fun i j => f (s i) (col j)).det ≠ 0
  have hgood0 : good 0 := ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  have hnot6 : ¬ good 6 := by
    rintro ⟨s, col, hs, hne⟩
    by_cases hinj : Function.Injective col
    · let e : Equiv.Perm (Fin 6) := Equiv.ofBijective col (Finite.injective_iff_bijective.mp hinj)
      have h1 : (Matrix.of fun i j => f (s i) (col j)) = (Matrix.of fun i j => f (s i) j).submatrix id e := by
        ext i j; rfl
      rw [h1, Matrix.det_permute', hdet s hs, mul_zero] at hne
      exact hne rfl
    · rw [Function.Injective] at hinj
      push Not at hinj
      rcases hinj with ⟨j1, j2, heq, hne12⟩
      apply hne
      apply Matrix.det_zero_of_column_eq hne12
      intro i; simp [heq]
  -- Pick maximal r in {0, 1, 2, 3, 4, 5} with good r
  let Rset : Finset ℕ := (range 6).filter fun r => good r
  have hRne : Rset.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by norm_num), hgood0⟩⟩
  set r := Rset.max' hRne
  have hr_mem : r ∈ Rset := Finset.max'_mem Rset hRne
  have hr_lt6 : r < 6 := mem_range.mp (mem_filter.mp hr_mem).1
  have hr_good : good r := (mem_filter.mp hr_mem).2
  have hr1_not : ¬ good (r + 1) := by
    intro hg
    by_cases hlt : r + 1 < 6
    · have hmem : r + 1 ∈ Rset := mem_filter.mpr ⟨mem_range.mpr hlt, hg⟩
      have hle : r + 1 ≤ r := Finset.le_max' Rset (r + 1) hmem
      omega
    · have heq6 : r + 1 = 6 := by omega
      rw [heq6] at hg
      exact hnot6 hg
  rcases hr_good with ⟨s, col, hs, hdet_ne⟩
  have hcol_inj : Function.Injective col := by
    intro j1 j2 heq
    by_contra hne12
    apply hdet_ne
    apply Matrix.det_zero_of_column_eq hne12
    intro i; simp [heq]
  have hcard_img : (Finset.univ.image col).card < (Finset.univ : Finset (Fin 6)).card := by
    rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
    exact hr_lt6
  obtain ⟨j0, _, hj0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
  let col' : Fin (r + 1) → Fin 6 := Fin.snoc (α := fun _ => Fin 6) col j0
  have hcol'_inj : Function.Injective col' := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · refine Fin.lastCases (fun _ => rfl) (fun b' heq => ?_) b
      · exfalso
        simp only [col', Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact hj0_not (mem_image.mpr ⟨b', mem_univ _, heq.symm⟩)
    · refine Fin.lastCases (fun heq => ?_) (fun b' heq => ?_) b
      · exfalso
        simp only [col', Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact hj0_not (mem_image.mpr ⟨a', mem_univ _, heq⟩)
      · simp only [col', Fin.snoc_castSucc] at heq
        exact congrArg Fin.castSucc (hcol_inj heq)
  let Mrow (x : α) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun i j => f (Fin.snoc (α := fun _ => α) s x i) (col' j)
  let coef (k : Fin (r + 1)) : ℤ :=
    (-1 : ℤ) ^ (r + (k : ℕ)) *
      (Matrix.of fun i j : Fin r => f (s i) (col' (k.succAbove j))).det
  let c : Fin 6 → ℤ := fun j =>
    if h : ∃ k : Fin (r + 1), col' k = j then coef (Classical.choose h) else 0
  have hc_col' : ∀ k : Fin (r + 1), c (col' k) = coef k := by
    intro k
    have hex : ∃ k' : Fin (r + 1), col' k' = col' k := ⟨k, rfl⟩
    dsimp [c]
    rw [dif_pos hex]
    congr 1
    exact hcol'_inj (Classical.choose_spec hex)
  refine ⟨c, ?_, ?_, ?_⟩
  · refine ⟨j0, ?_⟩
    have hj0_eq : col' (Fin.last r) = j0 := Fin.snoc_last _ _
    rw [← hj0_eq, hc_col']
    dsimp [coef]
    have hsub : (Matrix.of fun i j : Fin r => f (s i) (col' ((Fin.last r).succAbove j))) =
        (Matrix.of fun i j : Fin r => f (s i) (col j)) := by
      ext i j
      simp [col', Fin.succAbove_last]
    rw [hsub]
    have hsign : (-1 : ℤ) ^ (r + (Fin.last r : ℕ)) ≠ 0 := by positivity
    exact mul_ne_zero hsign hdet_ne
  · intro j
    dsimp [c]
    split_ifs with h
    · set k := Classical.choose h
      dsimp [coef]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h1 := abs_det_int_le hB (Matrix.of fun i j : Fin r => f (s i) (col' (k.succAbove j)))
        (fun i l => hf (s i) (hs i) _)
      have hfac : (Nat.factorial r : ℤ) ≤ 120 := by
        have : Nat.factorial r ≤ Nat.factorial 5 := Nat.factorial_le (by omega)
        have h120 : Nat.factorial 5 = 120 := by decide
        omega
      have hBpow : B ^ r ≤ B ^ 5 := pow_le_pow_right₀ hB (by omega)
      calc
        _ ≤ (Nat.factorial r : ℤ) * B ^ r := h1
        _ ≤ 120 * B ^ 5 := mul_le_mul hfac hBpow (pow_nonneg (by omega) r) (by norm_num)
    · rw [abs_zero]; positivity
  · intro x hx
    have hdet0 : (Mrow x).det = 0 := by
      by_contra hne
      apply hr1_not
      refine ⟨Fin.snoc s x, col', ?_, hne⟩
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa using hx
      · simpa using hs i'
    have hexp : (Mrow x).det = ∑ k : Fin (r + 1), coef k * f x (col' k) := by
      rw [Matrix.det_succ_row (Mrow x) (Fin.last r)]
      apply Finset.sum_congr rfl
      intro k _
      have hsub : (Mrow x).submatrix (Fin.last r).succAbove k.succAbove =
          Matrix.of fun i j : Fin r => f (s i) (col' (k.succAbove j)) := by
        ext i j; simp [Mrow, Fin.succAbove_last]
      rw [hsub]
      simp only [Mrow, Matrix.of_apply, Fin.snoc_last, coef, Fin.val_last]
      ring
    have hsum_eq : ∑ j : Fin 6, c j * f x j = ∑ k : Fin (r + 1), coef k * f x (col' k) := by
      have hsplit : ∑ j : Fin 6, c j * f x j =
          ∑ j ∈ Finset.univ.image col', c j * f x j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hjnot
        have hno : ¬ ∃ k : Fin (r + 1), col' k = j := by
          rintro ⟨k, rfl⟩; exact hjnot (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
        simp [c, hno]
      rw [hsplit, Finset.sum_image (fun a _ b _ h => hcol'_inj h)]
      apply Finset.sum_congr rfl
      intro k _
      rw [hc_col']
    rw [hsum_eq, ← hexp, hdet0]


/-! Section 4: Diagonal set, Pell/case1/case3 helpers, and patch cover -/

private def diagSet (X U V h : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
    ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
      Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h)

private lemma diagSet_unique_ab {X U V h : ℕ} (hUV2 : X ≤ (U * V) ^ 2)
    {t1 t2 : (ℕ × ℕ) × (ℕ × ℕ)} (ht1 : t1 ∈ diagSet X U V h) (ht2 : t2 ∈ diagSet X U V h)
    (hu : t1.2.1 = t2.2.1) (hv : t1.2.2 = t2.2.2) : t1 = t2 := by
  rcases mem_filter.mp ht1 with ⟨hm1, hcop1, heq1⟩
  rcases mem_filter.mp ht2 with ⟨hm2, _, heq2⟩
  rcases mem_product.mp hm1 with ⟨hab1, huv1⟩
  rcases mem_product.mp hm2 with ⟨hab2, _⟩
  rcases mem_product.mp hab1 with ⟨ha1, _⟩
  rcases mem_product.mp hab2 with ⟨ha2, _⟩
  rcases mem_product.mp huv1 with ⟨hu1, hv1⟩
  have hUpos : 0 < U := by
    have := (mem_Ico.mp hu1).1; have := (mem_Ico.mp hu1).2; omega
  have hVpos : 0 < V := by
    have := (mem_Ico.mp hv1).1; have := (mem_Ico.mp hv1).2; omega
  have ha1_hi : t1.1.1 ≤ X / U ^ 2 := (mem_Icc.mp ha1).2
  have ha2_hi : t2.1.1 ≤ X / U ^ 2 := (mem_Icc.mp ha2).2
  have ha1_lo : 1 ≤ t1.1.1 := (mem_Icc.mp ha1).1
  have ha2_lo : 1 ≤ t2.1.1 := (mem_Icc.mp ha2).1
  have hv_lo : V ≤ t1.2.2 := (mem_Ico.mp hv1).1
  have hXdiv : X / U ^ 2 ≤ V ^ 2 := by
    apply Nat.div_le_of_le_mul
    calc
      X ≤ (U * V) ^ 2 := hUV2
      _ = U ^ 2 * V ^ 2 := by ring
  have hsubZ : ((t1.1.1 : ℤ) - (t2.1.1 : ℤ)) * (t1.2.1 : ℤ) ^ 2 =
      ((t1.1.2 : ℤ) - (t2.1.2 : ℤ)) * (t1.2.2 : ℤ) ^ 2 := by
    have h1 : (t1.1.1 : ℤ) * (t1.2.1 : ℤ) ^ 2 = (t1.1.2 : ℤ) * (t1.2.2 : ℤ) ^ 2 + (h : ℤ) := by
      exact_mod_cast heq1
    have h2 : (t2.1.1 : ℤ) * (t1.2.1 : ℤ) ^ 2 = (t2.1.2 : ℤ) * (t1.2.2 : ℤ) ^ 2 + (h : ℤ) := by
      rw [← hu, ← hv] at heq2; exact_mod_cast heq2
    linarith
  have hdvd : ((t1.2.2 : ℤ) ^ 2) ∣ ((t1.1.1 : ℤ) - (t2.1.1 : ℤ)) := by
    have hcopZ : IsCoprime ((t1.2.2 : ℤ) ^ 2) ((t1.2.1 : ℤ) ^ 2) :=
      (Nat.isCoprime_iff_coprime.mpr hcop1.symm).pow
    exact hcopZ.dvd_of_dvd_mul_right ⟨(t1.1.2 : ℤ) - (t2.1.2 : ℤ), by linarith⟩
  have ha_eq : t1.1.1 = t2.1.1 := by
    rcases hdvd with ⟨k, hk⟩
    have hvsq : (V : ℤ) ^ 2 ≤ (t1.2.2 : ℤ) ^ 2 := by
      have : V ≤ t1.2.2 := hv_lo
      nlinarith
    have hlt : |(t1.1.1 : ℤ) - (t2.1.1 : ℤ)| < (t1.2.2 : ℤ) ^ 2 := by
      have h1 : (t1.1.1 : ℤ) ≤ (V : ℤ) ^ 2 := by exact_mod_cast le_trans ha1_hi hXdiv
      have h2 : (t2.1.1 : ℤ) ≤ (V : ℤ) ^ 2 := by exact_mod_cast le_trans ha2_hi hXdiv
      have h1lo : (1 : ℤ) ≤ (t1.1.1 : ℤ) := by exact_mod_cast ha1_lo
      have h2lo : (1 : ℤ) ≤ (t2.1.1 : ℤ) := by exact_mod_cast ha2_lo
      rw [abs_lt]
      constructor <;> linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ |k| := Int.one_le_abs hkne
      have hge : (t1.2.2 : ℤ) ^ 2 ≤ |(t1.1.1 : ℤ) - (t2.1.1 : ℤ)| := by
        rw [hk, abs_mul, abs_of_nonneg (sq_nonneg _)]
        nlinarith only [hk1, hvsq]
      linarith
    rw [hk0, mul_zero] at hk
    omega
  have hb_eq : t1.1.2 = t2.1.2 := by
    rw [ha_eq, hu, hv] at heq1
    have hsq : t1.1.2 * t2.2.2 ^ 2 = t2.1.2 * t2.2.2 ^ 2 := by omega
    have hvpos : 0 < t2.2.2 ^ 2 := by
      have : 0 < t2.2.2 := lt_of_lt_of_le hVpos (hv ▸ hv_lo)
      positivity
    exact Nat.eq_of_mul_eq_mul_right hvpos hsq
  ext
  · exact ha_eq
  · exact hb_eq
  · exact hu
  · exact hv

private lemma card_linear_uv_le_one {X U V h : ℕ} (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT : T ⊆ diagSet X U V h)
    {p q : ℤ} (hne : p ≠ 0 ∨ q ≠ 0)
    (hlin : ∀ t ∈ T, p * (t.2.1 : ℤ) + q * (t.2.2 : ℤ) = 0) :
    T.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t1 ht1 t2 ht2
  have h1 := hlin t1 ht1
  have h2 := hlin t2 ht2
  have hcross : (t1.2.1 : ℤ) * (t2.2.2 : ℤ) = (t2.2.1 : ℤ) * (t1.2.2 : ℤ) := by
    rcases hne with hp | hq
    · have : p * ((t1.2.1 : ℤ) * (t2.2.2 : ℤ) - (t2.2.1 : ℤ) * (t1.2.2 : ℤ)) = 0 := by
        linear_combination (t2.2.2 : ℤ) * h1 - (t1.2.2 : ℤ) * h2
      have h0 := (mul_eq_zero.mp this).resolve_left hp
      linarith
    · have : q * ((t1.2.1 : ℤ) * (t2.2.2 : ℤ) - (t2.2.1 : ℤ) * (t1.2.2 : ℤ)) = 0 := by
        linear_combination -(t2.2.1 : ℤ) * h1 + (t1.2.1 : ℤ) * h2
      have h0 := (mul_eq_zero.mp this).resolve_left hq
      linarith
  have hcrossN : t1.2.1 * t2.2.2 = t2.2.1 * t1.2.2 := by exact_mod_cast hcross
  have hcop1 : Nat.Coprime t1.2.1 t1.2.2 := (mem_filter.mp (hT ht1)).2.1
  have hcop2 : Nat.Coprime t2.2.1 t2.2.2 := (mem_filter.mp (hT ht2)).2.1
  have hdvd1 : t1.2.1 ∣ t2.2.1 := hcop1.dvd_of_dvd_mul_right ⟨t2.2.2, by linarith⟩
  have hdvd2 : t2.2.1 ∣ t1.2.1 := hcop2.dvd_of_dvd_mul_right ⟨t1.2.2, by linarith⟩
  have hu : t1.2.1 = t2.2.1 := Nat.dvd_antisymm hdvd1 hdvd2
  have hu_pos : 0 < t1.2.1 := by
    have hm := (mem_filter.mp (hT ht1)).1
    have hu1 := (mem_product.mp (mem_product.mp hm).2).1
    have hU : U ≤ t1.2.1 := (mem_Ico.mp hu1).1
    have := (mem_Ico.mp hu1).2
    omega
  have hv : t1.2.2 = t2.2.2 := by
    rw [hu] at hcrossN
    exact Nat.eq_of_mul_eq_mul_left (by omega) hcrossN.symm
  exact diagSet_unique_ab hUV2 (hT ht1) (hT ht2) hu hv

private lemma case1_bound {X U V h : ℕ} (hh : 1 ≤ h) (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT : T ⊆ diagSet X U V h)
    {c1 c2 c3 c4 : ℤ} (hne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0)
    (hdelta : c2 * c3 = c1 * c4)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    T.card ≤ 1 + h ^ 3 := by
  classical
  by_cases h34 : c4 = 0 ∧ c3 = 0
  · have h12 : c2 ≠ 0 ∨ c1 ≠ 0 := by rcases hne with h | h | h | h <;> simp_all
    have hlin : ∀ t ∈ T, c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ) = 0 := by
      intro t ht
      have h0 := heq t ht
      rw [h34.1, h34.2] at h0
      have ha_pos : (0 : ℤ) < (t.1.1 : ℤ) := by
        have hm := (mem_filter.mp (hT ht)).1
        have ha := (mem_Icc.mp (mem_product.mp (mem_product.mp hm).1).1).1
        omega
      have hfac : (t.1.1 : ℤ) * (c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ)) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left ha_pos.ne'
    have hle1 := card_linear_uv_le_one hUV2 T hT h12 hlin
    omega
  · push_neg at h34
    let T0 := T.filter fun t => c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ) = 0
    let T1 := T.filter fun t => c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ) ≠ 0
    have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
    have hT0 : T0.card ≤ 1 := by
      apply card_linear_uv_le_one hUV2 T0 (Subset.trans (filter_subset _ _) hT)
      · by_cases hc4 : c4 = 0
        · right; exact h34 hc4
        · left; exact hc4
      · intro t ht; exact (mem_filter.mp ht).2
    have hT1 : T1.card ≤ h ^ 3 := by
      have hex_ab : ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ ∀ t ∈ T1, p * (t.1.1 : ℤ) + q * (t.1.2 : ℤ) = 0 := by
        by_cases hc4 : c4 ≠ 0
        · refine ⟨c2, c4, Or.inr hc4, ?_⟩
          intro t ht
          have htT := (mem_filter.mp ht).1
          have hLne := (mem_filter.mp ht).2
          have h0 := heq t htT
          have hfac : (c2 * (t.1.1 : ℤ) + c4 * (t.1.2 : ℤ)) * (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) = 0 := by
            linear_combination c4 * h0 + (t.1.1 : ℤ) * (t.2.2 : ℤ) * hdelta
          exact (mul_eq_zero.mp hfac).resolve_right hLne
        · push_neg at hc4
          have hc3 : c3 ≠ 0 := h34 hc4
          refine ⟨c1, c3, Or.inr hc3, ?_⟩
          intro t ht
          have htT := (mem_filter.mp ht).1
          have hLne := (mem_filter.mp ht).2
          have h0 := heq t htT
          have hfac : (c1 * (t.1.1 : ℤ) + c3 * (t.1.2 : ℤ)) * (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) = 0 := by
            linear_combination c3 * h0 - (t.1.1 : ℤ) * (t.2.1 : ℤ) * hdelta
          exact (mul_eq_zero.mp hfac).resolve_right hLne
      rcases hex_ab with ⟨p, q, hpq, hab⟩
      by_cases hT1_empty : T1 = ∅
      · rw [hT1_empty, card_empty]; positivity
      · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hT1_empty
        have hcross_ab : ∀ t ∈ T1, t.1.1 * t0.1.2 = t0.1.1 * t.1.2 := by
          intro t ht
          have h1 := hab t ht
          have h2 := hab t0 ht0
          have hZ : (t.1.1 : ℤ) * (t0.1.2 : ℤ) = (t0.1.1 : ℤ) * (t.1.2 : ℤ) := by
            rcases hpq with hp | hq
            · have : p * ((t.1.1 : ℤ) * (t0.1.2 : ℤ) - (t0.1.1 : ℤ) * (t.1.2 : ℤ)) = 0 := by
                linear_combination (t0.1.2 : ℤ) * h1 - (t.1.2 : ℤ) * h2
              linarith [(mul_eq_zero.mp this).resolve_left hp]
            · have : q * ((t.1.1 : ℤ) * (t0.1.2 : ℤ) - (t0.1.1 : ℤ) * (t.1.2 : ℤ)) = 0 := by
                linear_combination -(t0.1.1 : ℤ) * h1 + (t.1.1 : ℤ) * h2
              linarith [(mul_eq_zero.mp this).resolve_left hq]
          exact_mod_cast hZ
        let g := Nat.gcd t0.1.1 t0.1.2
        have ht0_mem := hT (mem_filter.mp ht0).1
        have ha0_pos : 1 ≤ t0.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht0_mem).1).1).1).1
        have hb0_pos : 1 ≤ t0.1.2 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht0_mem).1).1).2).1
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
        let a0 := t0.1.1 / g
        let b0 := t0.1.2 / g
        have ha0_eq : g * a0 = t0.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hb0_eq : g * b0 = t0.1.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hcop0 : Nat.Coprime a0 b0 := Nat.coprime_div_gcd_div_gcd hg_pos
        have ha0p : 1 ≤ a0 := by nlinarith
        have hb0p : 1 ≤ b0 := by nlinarith
        have hsub_bi : T1 ⊆ (Icc 1 h).biUnion fun k =>
            T1.filter fun t => t.1.1 = k * a0 ∧ t.1.2 = k * b0 := by
          intro t ht
          have hcr := hcross_ab t ht
          have hcr2 : t.1.1 * b0 = a0 * t.1.2 := by
            have : g * (t.1.1 * b0) = g * (a0 * t.1.2) := by
              calc
                g * (t.1.1 * b0) = t.1.1 * (g * b0) := by ring
                _ = t.1.1 * t0.1.2 := by rw [hb0_eq]
                _ = t0.1.1 * t.1.2 := hcr
                _ = (g * a0) * t.1.2 := by rw [ha0_eq]
                _ = g * (a0 * t.1.2) := by ring
            exact Nat.eq_of_mul_eq_mul_left hg_pos this
          have hdvd_a : a0 ∣ t.1.1 := hcop0.dvd_of_dvd_mul_right ⟨t.1.2, by linarith⟩
          rcases hdvd_a with ⟨k, hk⟩
          have hb_eq : t.1.2 = k * b0 := by
            rw [hk] at hcr2
            have : a0 * t.1.2 = a0 * (k * b0) := by linarith [show a0 * k * b0 = a0 * (k * b0) by ring]
            exact Nat.eq_of_mul_eq_mul_left ha0p this
          have ht_mem := hT (mem_filter.mp ht).1
          have hta_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht_mem).1).1).1).1
          have hteq : t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h := (mem_filter.mp ht_mem).2.2
          have hk_pos : 1 ≤ k := by nlinarith
          have hk_dvd_h : k ∣ h := by
            have : k * (a0 * t.2.1 ^ 2) = k * (b0 * t.2.2 ^ 2) + h := by
              rw [hk, hb_eq] at hteq; linarith [show a0 * k * t.2.1 ^ 2 = k * (a0 * t.2.1 ^ 2) by ring,
                show k * b0 * t.2.2 ^ 2 = k * (b0 * t.2.2 ^ 2) by ring]
            refine ⟨a0 * t.2.1 ^ 2 - b0 * t.2.2 ^ 2, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have hk_le : k ≤ h := Nat.le_of_dvd (by omega) hk_dvd_h
          exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_pos, hk_le⟩,
            mem_filter.mpr ⟨ht, by linarith, hb_eq⟩⟩
        calc
          T1.card ≤ ((Icc 1 h).biUnion fun k => T1.filter fun t => t.1.1 = k * a0 ∧ t.1.2 = k * b0).card :=
            card_le_card hsub_bi
          _ ≤ ∑ k ∈ Icc 1 h, (T1.filter fun t => t.1.1 = k * a0 ∧ t.1.2 = k * b0).card := card_biUnion_le
          _ ≤ ∑ _k ∈ Icc 1 h, h ^ 2 := by
            apply sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
            apply card_fixed_ab_le (show 1 ≤ k * a0 by nlinarith) (show 1 ≤ k * b0 by nlinarith) hh
            intro t ht
            rcases mem_filter.mp ht with ⟨ht1, hta, htb⟩
            have htd := hT (mem_filter.mp ht1).1
            rcases mem_filter.mp htd with ⟨hm, _, heqt⟩
            rcases mem_product.mp (mem_product.mp hm).2 with ⟨hu, hv⟩
            exact ⟨hta, htb, (mem_Ico.mp hu).1, (mem_Ico.mp hu).2,
              (mem_Ico.mp hv).1, (mem_Ico.mp hv).2, heqt⟩
          _ = h ^ 3 := by
            rw [sum_const, Nat.card_Icc, smul_eq_mul]
            have : h + 1 - 1 = h := by omega
            rw [this]; ring
    omega

private lemma case3_pos_and_bounds {a b u v h : ℕ} {q p : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 1 ≤ u) (hv : 1 ≤ v) (hh : 1 ≤ h)
    (hp : 1 ≤ p) (hU8h : 8 * h ≤ u ^ 2)
    (hd_ne : q * (v : ℤ) - p * (u : ℤ) ≠ 0)
    (heq_a : (a : ℤ) * (q * (v : ℤ) - p * (u : ℤ)) ^ 3 = (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)))
    (heq_b : (b : ℤ) * (q * (v : ℤ) - p * (u : ℤ)) ^ 3 = (h : ℤ) * q ^ 2 * (3 * p * (u : ℤ) - q * (v : ℤ))) :
    1 ≤ q ∧ 0 < q * (v : ℤ) - p * (u : ℤ) ∧
    p * (u : ℤ) < 3 * q * (v : ℤ) ∧ q * (v : ℤ) < 3 * p * (u : ℤ) ∧
    q * (v : ℤ) - p * (u : ℤ) ≤ p * (u : ℤ) := by
  set d := q * (v : ℤ) - p * (u : ℤ)
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0] at heq_b
    have : (b : ℤ) * d ^ 3 = 0 := by linarith
    have : d = 0 := by
      have hb0 : (b : ℤ) ≠ 0 := by omega
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left hb0)
    exact hd_ne this
  have hpos_d : 0 < d := by
    by_contra hle
    have hlt : d < 0 := lt_of_le_of_ne (not_lt.mp hle) hd_ne
    have hd3 : d ^ 3 < 0 := by nlinarith [sq_nonneg d]
    have h1 : 3 * q * (v : ℤ) - p * (u : ℤ) < 0 := by
      have : (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)) < 0 := by nlinarith
      have hhp : 0 < (h : ℤ) * p ^ 2 := by positivity
      nlinarith
    have h2 : 3 * p * (u : ℤ) - q * (v : ℤ) < 0 := by
      have : (h : ℤ) * q ^ 2 * (3 * p * (u : ℤ) - q * (v : ℤ)) < 0 := by nlinarith
      have hhq : 0 < (h : ℤ) * q ^ 2 := by nlinarith [sq_pos_of_ne_zero hq_ne]
      nlinarith
    have hsum : 2 * p * (u : ℤ) + 2 * q * (v : ℤ) < 0 := by linarith
    have hqv : q * (v : ℤ) < 0 := by nlinarith
    have hq_neg : q < 0 := by nlinarith
    have h3 : 3 * p * (u : ℤ) - q * (v : ℤ) > 0 := by nlinarith
    linarith
  have hq_pos : 1 ≤ q := by
    have : 0 < q * (v : ℤ) := by nlinarith
    have : 0 < q := by nlinarith
    omega
  have hd3_pos : 0 < d ^ 3 := by positivity
  have hlow : p * (u : ℤ) < 3 * q * (v : ℤ) := by
    have : 0 < (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)) := by nlinarith
    have hhp : 0 < (h : ℤ) * p ^ 2 := by positivity
    nlinarith
  have hhigh : q * (v : ℤ) < 3 * p * (u : ℤ) := by
    have : 0 < (h : ℤ) * q ^ 2 * (3 * p * (u : ℤ) - q * (v : ℤ)) := by nlinarith
    have hhq : 0 < (h : ℤ) * q ^ 2 := by positivity
    nlinarith
  have hd_le_pu : d ≤ p * (u : ℤ) := by
    by_contra hgt
    have h1 : p * (u : ℤ) < d := not_le.mp hgt
    have hpu_pos : 0 < p * (u : ℤ) := by positivity
    have h2 : (p * (u : ℤ)) ^ 3 < d ^ 3 := pow_lt_pow_left₀ h1 hpu_pos.le (by norm_num)
    have h3 : d ^ 3 ≤ (a : ℤ) * d ^ 3 := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      nlinarith only [ha1, hd3_pos]
    have h4 : 3 * q * (v : ℤ) - p * (u : ℤ) < 8 * p * (u : ℤ) := by linarith only [hhigh]
    have h5 : (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)) < 8 * (h : ℤ) * p ^ 3 * (u : ℤ) := by
      have hhp : 0 < (h : ℤ) * p ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left h4 hhp
      linarith only [hmul, show (h : ℤ) * p ^ 2 * (8 * p * (u : ℤ)) = 8 * (h : ℤ) * p ^ 3 * (u : ℤ) by ring]
    have h6 : p ^ 3 * (u : ℤ) ^ 3 < 8 * (h : ℤ) * p ^ 3 * (u : ℤ) := by
      have hpow : (p * (u : ℤ)) ^ 3 = p ^ 3 * (u : ℤ) ^ 3 := by ring
      linarith only [h2, h3, heq_a, h5, hpow]
    have h7 : (u : ℤ) ^ 2 < 8 * (h : ℤ) := by
      have hpu3 : 0 < p ^ 3 * (u : ℤ) := by positivity
      have h6' : (p ^ 3 * (u : ℤ)) * (u : ℤ) ^ 2 < (p ^ 3 * (u : ℤ)) * (8 * (h : ℤ)) := by
        linarith only [h6, show (p ^ 3 * (u : ℤ)) * (u : ℤ) ^ 2 = p ^ 3 * (u : ℤ) ^ 3 by ring,
          show (p ^ 3 * (u : ℤ)) * (8 * (h : ℤ)) = 8 * (h : ℤ) * p ^ 3 * (u : ℤ) by ring]
      exact lt_of_mul_lt_mul_left h6' hpu3.le
    have h8 : (8 : ℤ) * (h : ℤ) ≤ (u : ℤ) ^ 2 := by exact_mod_cast hU8h
    linarith only [h7, h8]
  exact ⟨hq_pos, hpos_d, hlow, hhigh, hd_le_pu⟩

private lemma case3_dvd_2hpq {a b u v h p q d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop_uv : Nat.Coprime u v) (hcop_pq : Nat.Coprime q p)
    (hd_eq : (d : ℤ) = (q : ℤ) * (v : ℤ) - (p : ℤ) * (u : ℤ))
    (heq_a : a * d ^ 3 = h * p ^ 2 * (2 * q * v + d))
    (heq_b : b * d ^ 3 = h * q ^ 2 * (2 * p * u - d))
    (hd_le : d ≤ 2 * p * u) :
    d ∣ 2 * h * p * q := by
  have h2hpq_ne : 2 * h * p * q ≠ 0 := by positivity
  have hd_ne : d ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hd_ne h2hpq_ne]
  intro r
  by_cases hr : r.Prime
  · have hpos_r : 0 < r := hr.pos
    set δ := d.factorization r
    by_cases hδ0 : δ = 0
    · simp [δ] at hδ0; omega
    · have hr_dvd_d : r ∣ d := hr.dvd_iff_one_le_factorization hd_ne |>.mpr (by omega)
      have hval_mul : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
          (m * n).factorization r = m.factorization r + n.factorization r := fun m n hm hn => by
        rw [Nat.factorization_mul hm hn]; rfl
      have hval_pow : ∀ m k : ℕ, (m ^ k).factorization r = k * m.factorization r := fun m k => by
        rw [Nat.factorization_pow]; rfl
      have h2hpq_val : (2 * h * p * q).factorization r =
          (2 : ℕ).factorization r + h.factorization r + p.factorization r + q.factorization r := by
        rw [hval_mul _ _ (by positivity) (by positivity),
            hval_mul _ _ (by positivity) (by positivity),
            hval_mul _ _ (by positivity) (by positivity)]
      by_cases hrp : r ∣ p
      · have hr_not_q : ¬ r ∣ q := fun hrq => hr.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd hrq hrp)
        have hr_dvd_v : r ∣ v := by
          have hdvdZ : (r : ℤ) ∣ (q : ℤ) * (v : ℤ) := by
            have h1 : (r : ℤ) ∣ (d : ℤ) := by exact_mod_cast hr_dvd_d
            have h2 : (r : ℤ) ∣ (p : ℤ) * (u : ℤ) := dvd_mul_of_dvd_left (by exact_mod_cast hrp) _
            have h3 : (q : ℤ) * (v : ℤ) = (d : ℤ) + (p : ℤ) * (u : ℤ) := by linarith
            rw [h3]; exact dvd_add h1 h2
          have hdvdN : r ∣ q * v := by exact_mod_cast hdvdZ
          exact (hr.dvd_mul.mp hdvdN).resolve_left hr_not_q
        have hr_not_u : ¬ r ∣ u := fun hru => hr.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd hru hr_dvd_v)
        by_contra hgt
        have hgt' : (2 : ℕ).factorization r + h.factorization r + p.factorization r < δ := by
          have : q.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_not_q
          omega
        set α := (2 : ℕ).factorization r + p.factorization r
        have hα_lt : α < δ := by omega
        have h2pu_val : (2 * p * u).factorization r = α := by
          have hu_ne : u ≠ 0 := fun h0 => hr_not_u (h0 ▸ dvd_zero r)
          rw [hval_mul _ _ (by positivity) hu_ne, hval_mul _ _ (by norm_num) (by omega),
              Nat.factorization_eq_zero_of_not_dvd hr_not_u, add_zero]
        have hpow_not_dvd : ¬ r ^ (α + 1) ∣ 2 * p * u - d := by
          intro hdiv
          have hd_div : r ^ (α + 1) ∣ d := by
            have : r ^ δ ∣ d := Nat.ordProj_dvd d r
            exact dvd_trans (Nat.pow_dvd_pow r (by omega)) this
          have hsum_div : r ^ (α + 1) ∣ 2 * p * u := by
            have hsum : 2 * p * u = (2 * p * u - d) + d := by omega
            rw [hsum]; exact dvd_add hdiv hd_div
          have hle := (hr.pow_dvd_iff_le_factorization (by
            have hu_ne : u ≠ 0 := fun h0 => hr_not_u (h0 ▸ dvd_zero r)
            positivity)).mp hsum_div
          omega
        have hsub_ne : 2 * p * u - d ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at heq_b
          have hpos_bd : 0 < b * d ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          omega
        have hsub_val : (2 * p * u - d).factorization r ≤ α := by
          by_contra hge
          exact hpow_not_dvd ((hr.pow_dvd_iff_le_factorization hsub_ne).mpr (by omega))
        have hb_val : 3 * δ ≤ (b * d ^ 3).factorization r := by
          rw [hval_mul _ _ (by omega) (by positivity), hval_pow]
          omega
        rw [heq_b, hval_mul _ _ (by positivity) hsub_ne, hval_mul _ _ (by omega) (by positivity),
            hval_pow, Nat.factorization_eq_zero_of_not_dvd hr_not_q] at hb_val
        omega
      · by_cases hrq : r ∣ q
        · have hr_dvd_u : r ∣ u := by
            have hdvdZ : (r : ℤ) ∣ (p : ℤ) * (u : ℤ) := by
              have h1 : (r : ℤ) ∣ (d : ℤ) := by exact_mod_cast hr_dvd_d
              have h2 : (r : ℤ) ∣ (q : ℤ) * (v : ℤ) := dvd_mul_of_dvd_left (by exact_mod_cast hrq) _
              have h3 : (p : ℤ) * (u : ℤ) = (q : ℤ) * (v : ℤ) - (d : ℤ) := by linarith
              rw [h3]; exact dvd_sub h2 h1
            have hdvdN : r ∣ p * u := by exact_mod_cast hdvdZ
            exact (hr.dvd_mul.mp hdvdN).resolve_left hrp
          have hr_not_v : ¬ r ∣ v := fun hrv => hr.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd hr_dvd_u hrv)
          by_contra hgt
          have hgt' : (2 : ℕ).factorization r + h.factorization r + q.factorization r < δ := by
            have : p.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrp
            omega
          set α := (2 : ℕ).factorization r + q.factorization r
          have hα_lt : α < δ := by omega
          have h2qv_val : (2 * q * v).factorization r = α := by
            have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
            rw [hval_mul _ _ (by positivity) hv_ne, hval_mul _ _ (by norm_num) (by omega),
                Nat.factorization_eq_zero_of_not_dvd hr_not_v, add_zero]
          have hpow_not_dvd : ¬ r ^ (α + 1) ∣ 2 * q * v + d := by
            intro hdiv
            have hd_div : r ^ (α + 1) ∣ d :=
              dvd_trans (Nat.pow_dvd_pow r (by omega)) (Nat.ordProj_dvd d r)
            have hsum_div : r ^ (α + 1) ∣ 2 * q * v := (Nat.dvd_add_left hd_div).mp hdiv
            have hle := (hr.pow_dvd_iff_le_factorization (by
              have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
              positivity)).mp hsum_div
            omega
          have hsum_ne : 2 * q * v + d ≠ 0 := by omega
          have hsum_val : (2 * q * v + d).factorization r ≤ α := by
            by_contra hge
            exact hpow_not_dvd ((hr.pow_dvd_iff_le_factorization hsum_ne).mpr (by omega))
          have ha_val : 3 * δ ≤ (a * d ^ 3).factorization r := by
            rw [hval_mul _ _ (by omega) (by positivity), hval_pow]
            omega
          rw [heq_a, hval_mul _ _ (by positivity) hsum_ne, hval_mul _ _ (by omega) (by positivity),
              hval_pow, Nat.factorization_eq_zero_of_not_dvd hrp] at ha_val
          omega
        · have hr_not_v : ¬ r ∣ v := by
            intro hrv
            have hdvdZ : (r : ℤ) ∣ (p : ℤ) * (u : ℤ) := by
              have h1 : (r : ℤ) ∣ (d : ℤ) := by exact_mod_cast hr_dvd_d
              have h2 : (r : ℤ) ∣ (q : ℤ) * (v : ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast hrv) _
              have h3 : (p : ℤ) * (u : ℤ) = (q : ℤ) * (v : ℤ) - (d : ℤ) := by linarith
              rw [h3]; exact dvd_sub h2 h1
            have hdvdN : r ∣ p * u := by exact_mod_cast hdvdZ
            have hru : r ∣ u := (hr.dvd_mul.mp hdvdN).resolve_left hrp
            exact hr.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd hru hrv)
          by_contra hgt
          have hgt' : (2 : ℕ).factorization r + h.factorization r < δ := by
            have : p.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrp
            have : q.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrq
            omega
          set α := (2 : ℕ).factorization r
          have hα_lt : α < δ := by omega
          have h2qv_val : (2 * q * v).factorization r = α := by
            have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
            rw [hval_mul _ _ (by positivity) hv_ne, hval_mul _ _ (by norm_num) (by omega),
                Nat.factorization_eq_zero_of_not_dvd hrq, Nat.factorization_eq_zero_of_not_dvd hr_not_v,
                add_zero, add_zero]
          have hpow_not_dvd : ¬ r ^ (α + 1) ∣ 2 * q * v + d := by
            intro hdiv
            have hd_div : r ^ (α + 1) ∣ d :=
              dvd_trans (Nat.pow_dvd_pow r (by omega)) (Nat.ordProj_dvd d r)
            have hsum_div : r ^ (α + 1) ∣ 2 * q * v := (Nat.dvd_add_left hd_div).mp hdiv
            have hle := (hr.pow_dvd_iff_le_factorization (by
              have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
              positivity)).mp hsum_div
            omega
          have hsum_ne : 2 * q * v + d ≠ 0 := by omega
          have hsum_val : (2 * q * v + d).factorization r ≤ α := by
            by_contra hge
            exact hpow_not_dvd ((hr.pow_dvd_iff_le_factorization hsum_ne).mpr (by omega))
          have ha_val : 3 * δ ≤ (a * d ^ 3).factorization r := by
            rw [hval_mul _ _ (by omega) (by positivity), hval_pow]
            omega
          rw [heq_a, hval_mul _ _ (by positivity) hsum_ne, hval_mul _ _ (by omega) (by positivity),
              hval_pow, Nat.factorization_eq_zero_of_not_dvd hrp] at ha_val
          omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

private lemma card_separated_nat {S : Finset ℕ} {V : ℕ} {step : ℝ}
    (hstep : 0 < step)
    (hmem : ∀ v ∈ S, V ≤ v ∧ v < 2 * V)
    (hsep : ∀ v1 ∈ S, ∀ v2 ∈ S, v1 < v2 → step ≤ (v2 : ℝ) - (v1 : ℝ)) :
    (S.card : ℝ) ≤ 1 + (V : ℝ) / step := by
  by_cases hS : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS
    have h2 : 0 ≤ (V : ℝ) / step := by positivity
    linarith
  · have h2 : 2 ≤ S.card := by omega
    let L := S.sort (· ≤ ·)
    have hLlen : L.length = S.card := Finset.length_sort (· ≤ ·)
    have hLsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
    have h0_lt : 0 < L.length := by omega
    have hstep_ind : ∀ i : ℕ, (hi : i < L.length) →
        (i : ℝ) * step ≤ (L[i] : ℝ) - (L[0]'h0_lt : ℝ) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm1 : m < L.length := by omega
        have hprev := ih hm1
        have hle : L[m] ≤ L[m + 1] := List.pairwise_iff_getElem.mp hLsorted m (m + 1) hm1 hm (by omega)
        have hne : L[m] ≠ L[m + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hLnodup).mp heq
          omega
        have hlt : L[m] < L[m + 1] := lt_of_le_of_ne hle hne
        have hm_mem : L[m] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm1)
        have hms_mem : L[m + 1] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm)
        have hgap := hsep _ hm_mem _ hms_mem hlt
        push_cast
        linarith
    have hlast_lt : S.card - 1 < L.length := by omega
    have hbound := hstep_ind (S.card - 1) hlast_lt
    have h0_mem : L[0]'h0_lt ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt)
    have hlast_mem : L[S.card - 1]'hlast_lt ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast_lt)
    have hlo : (V : ℝ) ≤ (L[0]'h0_lt : ℝ) := by exact_mod_cast (hmem _ h0_mem).1
    have hhi : (L[S.card - 1]'hlast_lt : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast le_of_lt (hmem _ hlast_mem).2
    have hdiff : ((S.card - 1 : ℕ) : ℝ) * step ≤ (V : ℝ) := by linarith
    have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    rw [hcast] at hdiff
    have hdiv : (S.card : ℝ) - 1 ≤ (V : ℝ) / step := (le_div_iff₀ hstep).mpr hdiff
    linarith

private lemma case3_v_step {a1 b1 u1 v1 a2 b2 u2 v2 h p q d : ℕ}
    (hh : 1 ≤ h) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop_pq : Nat.Coprime q p)
    (hlt : v1 < v2)
    (hd1 : (d : ℤ) = (q : ℤ) * (v1 : ℤ) - (p : ℤ) * (u1 : ℤ))
    (hd2 : (d : ℤ) = (q : ℤ) * (v2 : ℤ) - (p : ℤ) * (u2 : ℤ))
    (hea1 : a1 * d ^ 3 = h * p ^ 2 * (2 * q * v1 + d))
    (hea2 : a2 * d ^ 3 = h * p ^ 2 * (2 * q * v2 + d))
    (heb1 : b1 * d ^ 3 = h * q ^ 2 * (2 * p * u1 - d))
    (heb2 : b2 * d ^ 3 = h * q ^ 2 * (2 * p * u2 - d))
    (hle1 : d ≤ p * u1) (hle2 : d ≤ p * u2) :
    d ^ 3 ≤ 2 * h * q * (v2 - v1) := by
  have hZ_uv : (q : ℤ) * ((v2 : ℤ) - (v1 : ℤ)) = (p : ℤ) * ((u2 : ℤ) - (u1 : ℤ)) := by
    linarith only [hd1, hd2]
  have hu_lt : u1 < u2 := by
    have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hpZ : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    have hvZ : (v1 : ℤ) < (v2 : ℤ) := by exact_mod_cast hlt
    have hpos : (0 : ℤ) < (p : ℤ) * ((u2 : ℤ) - (u1 : ℤ)) := by nlinarith only [hZ_uv, hqZ, hvZ]
    have huZ : (u1 : ℤ) < (u2 : ℤ) := by nlinarith only [hpos, hpZ]
    exact_mod_cast huZ
  have hdiff_uv : q * (v2 - v1) = p * (u2 - u1) := by
    have h1 : ((v2 - v1 : ℕ) : ℤ) = (v2 : ℤ) - (v1 : ℤ) := by omega
    have h2 : ((u2 - u1 : ℕ) : ℤ) = (u2 : ℤ) - (u1 : ℤ) := by omega
    have : (q : ℤ) * ((v2 - v1 : ℕ) : ℤ) = (p : ℤ) * ((u2 - u1 : ℕ) : ℤ) := by
      rw [h1, h2]; exact hZ_uv
    exact_mod_cast this
  have hp_dvd : p ∣ v2 - v1 := hcop_pq.symm.dvd_of_dvd_mul_left ⟨u2 - u1, hdiff_uv⟩
  rcases hp_dvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hu_diff : u2 - u1 = q * k := by
    have : p * (u2 - u1) = p * (q * k) := by rw [← hdiff_uv, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hp this
  have hd3_dvd1 : d ^ 3 ∣ 2 * h * p ^ 3 * q * k := by
    have ha_le : a1 ≤ a2 := by
      have h1 : 2 * q * v1 + d ≤ 2 * q * v2 + d :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (2 * q) (le_of_lt hlt)) d
      have h2 : a1 * d ^ 3 ≤ a2 * d ^ 3 := by rw [hea1, hea2]; exact Nat.mul_le_mul_left _ h1
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    refine ⟨a2 - a1, ?_⟩
    have hsub : (a2 - a1) * d ^ 3 = 2 * h * p ^ 2 * q * (v2 - v1) := by
      have e1 : (a1 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (p : ℤ) ^ 2 * (2 * (q : ℤ) * (v1 : ℤ) + (d : ℤ)) := by
        exact_mod_cast hea1
      have e2 : (a2 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (p : ℤ) ^ 2 * (2 * (q : ℤ) * (v2 : ℤ) + (d : ℤ)) := by
        exact_mod_cast hea2
      have hZ : ((a2 : ℤ) - (a1 : ℤ)) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) * ((v2 : ℤ) - (v1 : ℤ)) := by
        linear_combination e2 - e1
      have h1 : ((a2 - a1 : ℕ) : ℤ) = (a2 : ℤ) - (a1 : ℤ) := by omega
      have h2 : ((v2 - v1 : ℕ) : ℤ) = (v2 : ℤ) - (v1 : ℤ) := by omega
      have : ((a2 - a1 : ℕ) : ℤ) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) * ((v2 - v1 : ℕ) : ℤ) := by
        rw [h1, h2]; exact hZ
      exact_mod_cast this
    rw [hk] at hsub
    calc
      2 * h * p ^ 3 * q * k = 2 * h * p ^ 2 * q * (p * k) := by ring
      _ = (a2 - a1) * d ^ 3 := hsub.symm
      _ = d ^ 3 * (a2 - a1) := by ring
  have hd3_dvd2 : d ^ 3 ∣ 2 * h * p * q ^ 3 * k := by
    have hb_le : b1 ≤ b2 := by
      have h1 : 2 * p * u1 - d ≤ 2 * p * u2 - d :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_left (2 * p) (le_of_lt hu_lt)) d
      have h2 : b1 * d ^ 3 ≤ b2 * d ^ 3 := by rw [heb1, heb2]; exact Nat.mul_le_mul_left _ h1
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    refine ⟨b2 - b1, ?_⟩
    have hsub : (b2 - b1) * d ^ 3 = 2 * h * p * q ^ 2 * (u2 - u1) := by
      have hle1' : d ≤ 2 * p * u1 :=
        calc d ≤ p * u1 := hle1
        _ ≤ 2 * (p * u1) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * p * u1 := by ring
      have hle2' : d ≤ 2 * p * u2 :=
        calc d ≤ p * u2 := hle2
        _ ≤ 2 * (p * u2) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * p * u2 := by ring
      have e1 : (b1 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * (2 * (p : ℤ) * (u1 : ℤ) - (d : ℤ)) := by
        have hs : ((2 * p * u1 - d : ℕ) : ℤ) = 2 * (p : ℤ) * (u1 : ℤ) - (d : ℤ) := by
          rw [Nat.cast_sub hle1']; push_cast; ring
        have e1' : (b1 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * ((2 * p * u1 - d : ℕ) : ℤ) := by
          exact_mod_cast heb1
        rw [hs] at e1'; exact e1'
      have e2 : (b2 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * (2 * (p : ℤ) * (u2 : ℤ) - (d : ℤ)) := by
        have hs : ((2 * p * u2 - d : ℕ) : ℤ) = 2 * (p : ℤ) * (u2 : ℤ) - (d : ℤ) := by
          rw [Nat.cast_sub hle2']; push_cast; ring
        have e2' : (b2 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * ((2 * p * u2 - d : ℕ) : ℤ) := by
          exact_mod_cast heb2
        rw [hs] at e2'; exact e2'
      have hZ : ((b2 : ℤ) - (b1 : ℤ)) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) * (q : ℤ) ^ 2 * ((u2 : ℤ) - (u1 : ℤ)) := by
        linear_combination e2 - e1
      have ha1 : ((b2 - b1 : ℕ) : ℤ) = (b2 : ℤ) - (b1 : ℤ) := by omega
      have ha2 : ((u2 - u1 : ℕ) : ℤ) = (u2 : ℤ) - (u1 : ℤ) := by omega
      have : ((b2 - b1 : ℕ) : ℤ) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) * (q : ℤ) ^ 2 * ((u2 - u1 : ℕ) : ℤ) := by
        rw [ha1, ha2]; exact hZ
      exact_mod_cast this
    rw [hu_diff] at hsub
    calc
      2 * h * p * q ^ 3 * k = 2 * h * p * q ^ 2 * (q * k) := by ring
      _ = (b2 - b1) * d ^ 3 := hsub.symm
      _ = d ^ 3 * (b2 - b1) := by ring
  have hd3_dvd : d ^ 3 ∣ 2 * h * p * q * k := by
    have hgcd : d ^ 3 ∣ Nat.gcd ((2 * h * p * q * k) * p ^ 2) ((2 * h * p * q * k) * q ^ 2) := by
      apply Nat.dvd_gcd
      · convert hd3_dvd1 using 1; ring
      · convert hd3_dvd2 using 1; ring
    rw [Nat.gcd_mul_left, (hcop_pq.symm.pow 2 2).gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hd3_le : d ^ 3 ≤ 2 * h * p * q * k := Nat.le_of_dvd (by positivity) hd3_dvd
  rw [hk]
  calc
    d ^ 3 ≤ 2 * h * p * q * k := hd3_le
    _ = 2 * h * q * (p * k) := by ring

private lemma case3_fixed_pqd_card {X U V h p q d : ℕ}
    (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) (hh : 1 ≤ h) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop_pq : Nat.Coprime q p)
    (hUV2 : X ≤ (U * V) ^ 2)
    (hq_lo : U * p < 6 * V * q)
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hS : S ⊆ diagSet X U V h)
    (hcube : ∀ t ∈ S,
      (d : ℤ) = (q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ) ∧
      t.1.1 * d ^ 3 = h * p ^ 2 * (2 * q * t.2.2 + d) ∧
      t.1.2 * d ^ 3 = h * q ^ 2 * (2 * p * t.2.1 - d) ∧
      d ≤ p * t.2.1) :
    (S.card : ℝ) ≤ 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
  by_cases hS0 : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS0
    have h2 : 0 ≤ 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) := by positivity
    linarith
  · obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have ht0_d := hS ht0
    rcases mem_filter.mp ht0_d with ⟨hm0, _, _⟩
    rcases mem_product.mp hm0 with ⟨hab0, huv0⟩
    have ha0_hi : t0.1.1 ≤ X / U ^ 2 := (mem_Icc.mp (mem_product.mp hab0).1).2
    have hb0_hi : t0.1.2 ≤ X / V ^ 2 := (mem_Icc.mp (mem_product.mp hab0).2).2
    have hu0_lo : U ≤ t0.2.1 := (mem_Ico.mp (mem_product.mp huv0).1).1
    have hv0_lo : V ≤ t0.2.2 := (mem_Ico.mp (mem_product.mp huv0).2).1
    rcases hcube t0 ht0 with ⟨_, hea0, heb0, hd_le0⟩
    have hda : 2 * h * U ^ 2 * V * p ^ 2 * q ≤ d ^ 3 * X := by
      have haX : t0.1.1 * U ^ 2 ≤ X :=
        le_trans (Nat.mul_le_mul_right (U ^ 2) ha0_hi) (Nat.div_mul_le_self X (U ^ 2))
      have h1 : 2 * h * p ^ 2 * q * V ≤ t0.1.1 * d ^ 3 := by
        rw [hea0]
        have h2 : 2 * q * V ≤ 2 * q * t0.2.2 + d :=
          le_trans (Nat.mul_le_mul_left (2 * q) hv0_lo) (Nat.le_add_right _ d)
        calc
          2 * h * p ^ 2 * q * V = h * p ^ 2 * (2 * q * V) := by ring
          _ ≤ h * p ^ 2 * (2 * q * t0.2.2 + d) := Nat.mul_le_mul_left _ h2
      calc
        2 * h * U ^ 2 * V * p ^ 2 * q = (2 * h * p ^ 2 * q * V) * U ^ 2 := by ring
        _ ≤ (t0.1.1 * d ^ 3) * U ^ 2 := Nat.mul_le_mul_right _ h1
        _ = d ^ 3 * (t0.1.1 * U ^ 2) := by ring
        _ ≤ d ^ 3 * X := Nat.mul_le_mul_left _ haX
    have hdb : h * U * V ^ 2 * p * q ^ 2 ≤ d ^ 3 * X := by
      have hbX : t0.1.2 * V ^ 2 ≤ X :=
        le_trans (Nat.mul_le_mul_right (V ^ 2) hb0_hi) (Nat.div_mul_le_self X (V ^ 2))
      have h1 : h * q ^ 2 * (p * U) ≤ t0.1.2 * d ^ 3 := by
        rw [heb0]
        have h2 : p * U ≤ 2 * p * t0.2.1 - d := by
          have hpu : p * U ≤ p * t0.2.1 := Nat.mul_le_mul_left p hu0_lo
          have h2p : 2 * p * t0.2.1 = p * t0.2.1 + p * t0.2.1 := by ring
          omega
        exact Nat.mul_le_mul_left _ h2
      calc
        h * U * V ^ 2 * p * q ^ 2 = (h * q ^ 2 * (p * U)) * V ^ 2 := by ring
        _ ≤ (t0.1.2 * d ^ 3) * V ^ 2 := Nat.mul_le_mul_right _ h1
        _ = d ^ 3 * (t0.1.2 * V ^ 2) := by ring
        _ ≤ d ^ 3 * X := Nat.mul_le_mul_left _ hbX
    have hd6 : 2 * h ^ 2 * U ^ 3 * V ^ 3 * p ^ 3 * q ^ 3 ≤ d ^ 6 * X ^ 2 := by
      have hmul := Nat.mul_le_mul hda hdb
      calc
        2 * h ^ 2 * U ^ 3 * V ^ 3 * p ^ 3 * q ^ 3 =
            (2 * h * U ^ 2 * V * p ^ 2 * q) * (h * U * V ^ 2 * p * q ^ 2) := by ring
        _ ≤ (d ^ 3 * X) * (d ^ 3 * X) := hmul
        _ = d ^ 6 * X ^ 2 := by ring
    let vof : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun t => t.2.2
    have hinj : Set.InjOn vof S := by
      intro t1 ht1 t2 ht2 hveq
      have hd1 := (hcube t1 ht1).1
      have hd2 := (hcube t2 ht2).1
      have huZ : (p : ℤ) * (t1.2.1 : ℤ) = (p : ℤ) * (t2.2.1 : ℤ) := by
        have hveqZ : (t1.2.2 : ℤ) = (t2.2.2 : ℤ) := by exact_mod_cast hveq
        rw [hveqZ] at hd1
        linarith only [hd1, hd2]
      have huN : t1.2.1 = t2.2.1 := by
        have : (t1.2.1 : ℤ) = (t2.2.1 : ℤ) := mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) huZ
        exact_mod_cast this
      exact diagSet_unique_ab hUV2 (hS ht1) (hS ht2) huN hveq
    have hcard_eq : S.card = (S.image vof).card := (Finset.card_image_of_injOn hinj).symm
    let step : ℝ := (d : ℝ) ^ 3 / (2 * (h : ℝ) * (q : ℝ))
    have hstep_pos : 0 < step := by positivity
    have hsep : ∀ v1 ∈ S.image vof, ∀ v2 ∈ S.image vof, v1 < v2 → step ≤ (v2 : ℝ) - (v1 : ℝ) := by
      intro v1 hv1 v2 hv2 hlt
      rcases mem_image.mp hv1 with ⟨t1, ht1, rfl⟩
      rcases mem_image.mp hv2 with ⟨t2, ht2, rfl⟩
      rcases hcube t1 ht1 with ⟨hd1, hea1, heb1, hle1⟩
      rcases hcube t2 ht2 with ⟨hd2, hea2, heb2, hle2⟩
      have hdiff_ge : d ^ 3 ≤ 2 * h * q * (t2.2.2 - t1.2.2) :=
        case3_v_step hh hp hq hd hcop_pq hlt hd1 hd2 hea1 hea2 heb1 heb2 hle1 hle2
      have hdiff_R : (d : ℝ) ^ 3 ≤ 2 * (h : ℝ) * (q : ℝ) * ((t2.2.2 : ℝ) - (t1.2.2 : ℝ)) := by
        have h1 : ((t2.2.2 - t1.2.2 : ℕ) : ℝ) = (t2.2.2 : ℝ) - (t1.2.2 : ℝ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hlt)
        have h2 : (d : ℝ) ^ 3 ≤ 2 * (h : ℝ) * (q : ℝ) * ((t2.2.2 - t1.2.2 : ℕ) : ℝ) := by
          exact_mod_cast hdiff_ge
        rwa [h1] at h2
      dsimp [step]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (h : ℝ) * (q : ℝ))).mpr (by linarith only [hdiff_R])
    have hcard_bd : ((S.image vof).card : ℝ) ≤ 1 + (V : ℝ) / step := by
      apply card_separated_nat hstep_pos
      · intro v hv
        rcases mem_image.mp hv with ⟨t, ht, rfl⟩
        have hm := (mem_filter.mp (hS ht)).1
        exact mem_Ico.mp (mem_product.mp (mem_product.mp hm).2).2
      · exact hsep
    have hVstep : (V : ℝ) / step ≤ 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
      have hsq : ((V : ℝ) / step) ^ 2 ≤ (4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) ^ 2 := by
        dsimp [step]
        rw [div_div_eq_mul_div, div_pow, div_pow]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hd6R : 2 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 3 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3 ≤
            (d : ℝ) ^ 6 * (X : ℝ) ^ 2 := by exact_mod_cast hd6
        have hqR : (U : ℝ) * (p : ℝ) ≤ 6 * (V : ℝ) * (q : ℝ) := by exact_mod_cast le_of_lt hq_lo
        have hstep1 :
            ((V : ℝ) * (2 * (h : ℝ) * (q : ℝ))) ^ 2 * ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) ^ 2 =
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * ((U : ℝ) * (p : ℝ)) := by ring
        have hstep2 :
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * ((U : ℝ) * (p : ℝ)) ≤
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * (6 * (V : ℝ) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hqR (by positivity)
        have hstep3 :
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * (6 * (V : ℝ) * (q : ℝ)) =
            12 * (2 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 3 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3) := by ring
        have hstep4 :
            12 * (2 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 3 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3) ≤
            12 * ((d : ℝ) ^ 6 * (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hd6R (by norm_num)
        have hstep5 : 12 * ((d : ℝ) ^ 6 * (X : ℝ) ^ 2) ≤ (4 * (X : ℝ)) ^ 2 * ((d : ℝ) ^ 3) ^ 2 := by
          have : (4 * (X : ℝ)) ^ 2 * ((d : ℝ) ^ 3) ^ 2 = 16 * ((d : ℝ) ^ 6 * (X : ℝ) ^ 2) := by ring
          rw [this]; nlinarith [show (0 : ℝ) ≤ (d : ℝ) ^ 6 * (X : ℝ) ^ 2 by positivity]
        linarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    rw [hcard_eq]
    linarith


private noncomputable def patchW (U V M : ℕ) : ℝ :=
  3 * (U : ℝ) / (2 * (M : ℝ) * (V : ℝ))

private noncomputable def patchT0 (U V M idx : ℕ) : ℝ :=
  (U : ℝ) / (2 * (V : ℝ)) + (idx : ℝ) * patchW U V M

open Classical in
private noncomputable def patchSet (X U V h M idx : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagSet X U V h).filter fun t =>
    patchT0 U V M idx ≤ (t.2.1 : ℝ) / (t.2.2 : ℝ) ∧
    (t.2.1 : ℝ) / (t.2.2 : ℝ) ≤ patchT0 U V M idx + patchW U V M

private def PQset (U V Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (Icc 1 (6 * U * Q / V + 1))).filter fun qp =>
    Nat.Coprime qp.2 qp.1 ∧ U * qp.1 < 6 * V * qp.2 ∧ V * qp.2 < 6 * U * qp.1

private def isCase3 (U V h Q : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ∃ pq ∈ PQset U V Q, ∃ d ∈ (2 * h * pq.1 * pq.2).divisors,
    (d : ℤ) = (pq.2 : ℤ) * (t.2.2 : ℤ) - (pq.1 : ℤ) * (t.2.1 : ℤ) ∧
    t.1.1 * d ^ 3 = h * pq.1 ^ 2 * (2 * pq.2 * t.2.2 + d) ∧
    t.1.2 * d ^ 3 = h * pq.2 ^ 2 * (2 * pq.1 * t.2.1 - d) ∧
    d ≤ pq.1 * t.2.1

private lemma patch_cover {X U V h M : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hMpos : 0 < M) :
    diagSet X U V h ⊆ (range M).biUnion (patchSet X U V h M) := by
  classical
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  intro t ht
  have hm := (mem_filter.mp ht).1
  rcases mem_product.mp (mem_product.mp hm).2 with ⟨hu, hv⟩
  have hu_lo : (U : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast (mem_Ico.mp hu).1
  have hu_hi : (t.2.1 : ℝ) < 2 * (U : ℝ) := by exact_mod_cast (mem_Ico.mp hu).2
  have hv_lo : (V : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast (mem_Ico.mp hv).1
  have hv_hi : (t.2.2 : ℝ) < 2 * (V : ℝ) := by exact_mod_cast (mem_Ico.mp hv).2
  have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by linarith
  set r : ℝ := (t.2.1 : ℝ) / (t.2.2 : ℝ)
  have hr_lo : (U : ℝ) / (2 * (V : ℝ)) ≤ r := by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) hv_pos]; nlinarith
  have hr_hi : r ≤ 2 * (U : ℝ) / (V : ℝ) := by
    dsimp [r]; rw [div_le_div_iff₀ hv_pos hVR]; nlinarith
  let idx := min (M - 1) ⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊
  have hidx_lt : idx < M := by dsimp [idx]; omega
  have htop : (r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M ≤ (M : ℝ) := by
    rw [div_le_iff₀ hWI_pos]
    have : (M : ℝ) * patchW U V M = 3 * (U : ℝ) / (2 * (V : ℝ)) := by
      dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
    rw [this]
    have h2U : 2 * (U : ℝ) / (V : ℝ) - (U : ℝ) / (2 * (V : ℝ)) = 3 * (U : ℝ) / (2 * (V : ℝ)) := by ring
    linarith
  have hmem_p : t ∈ patchSet X U V h M idx := by
    dsimp [patchSet]
    refine mem_filter.mpr ⟨ht, ?_, ?_⟩
    · have hle : (idx : ℝ) ≤ (r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M := by
        have h1 : (idx : ℝ) ≤ (⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊ : ℝ) := by
          dsimp [idx]; exact_mod_cast Nat.min_le_right _ _
        exact h1.trans (Nat.floor_le (div_nonneg (by linarith) hWI_pos.le))
      have hmul := (le_div_iff₀ hWI_pos).mp hle
      dsimp [patchT0]; linarith
    · by_cases hfl : ⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊ ≤ M - 1
      · have hidx_eq : idx = ⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊ := Nat.min_eq_right hfl
        have hlt' : (r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M < (idx : ℝ) + 1 := by
          rw [hidx_eq]; exact Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hWI_pos).mp hlt'
        dsimp [patchT0]; linarith
      · have hidx_eq : idx = M - 1 := Nat.min_eq_left (by omega)
        have hM1 : (idx : ℝ) + 1 = (M : ℝ) := by
          rw [hidx_eq]; exact_mod_cast (show M - 1 + 1 = M by omega)
        have hmul : r - (U : ℝ) / (2 * (V : ℝ)) ≤ (M : ℝ) * patchW U V M := (div_le_iff₀ hWI_pos).mp htop
        dsimp [patchT0]; rw [← hM1] at hmul; linarith
  exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, hmem_p⟩


/-! Section 5: 6x6 vector embedding and vanishing determinant on each patch -/

private def vecOf6 (t : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 6 → ℤ :=
  ![(t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2,
    (t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ),
    (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2,
    (t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ),
    (t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2,
    1]

private lemma vecOf6_bound {X U V h : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hU_hi : U ^ 100 ≤ X ^ 40) (hV_hi : V ^ 100 ≤ X ^ 40) (hUV_le_X : U * V ≤ X) :
    ∀ t ∈ diagSet X U V h, ∀ j : Fin 6, |vecOf6 t j| ≤ 4 * (X : ℤ) ^ 2 := by
  have hU2_le_X : U ^ 2 ≤ X := by
    have h100 : (U ^ 2) ^ 100 ≤ X ^ 100 := by
      calc
        (U ^ 2) ^ 100 = (U ^ 100) ^ 2 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (X ^ 40) ^ 2 := Nat.pow_le_pow_left hU_hi 2
        _ = X ^ 80 := by rw [← pow_mul]
        _ ≤ X ^ 100 := Nat.pow_le_pow_right hX1 (by norm_num)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h100
  have hV2_le_X : V ^ 2 ≤ X := by
    have h100 : (V ^ 2) ^ 100 ≤ X ^ 100 := by
      calc
        (V ^ 2) ^ 100 = (V ^ 100) ^ 2 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (X ^ 40) ^ 2 := Nat.pow_le_pow_left hV_hi 2
        _ = X ^ 80 := by rw [← pow_mul]
        _ ≤ X ^ 100 := Nat.pow_le_pow_right hX1 (by norm_num)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h100
  intro t ht j
  rcases mem_filter.mp ht with ⟨hm, _, _⟩
  rcases mem_product.mp hm with ⟨hab, huv⟩
  have ha_hi : t.1.1 ≤ X := le_trans (mem_Icc.mp (mem_product.mp hab).1).2 (Nat.div_le_self X (U ^ 2))
  have hb_hi : t.1.2 ≤ X := le_trans (mem_Icc.mp (mem_product.mp hab).2).2 (Nat.div_le_self X (V ^ 2))
  have hu_hi : t.2.1 ≤ 2 * U := le_of_lt (mem_Ico.mp (mem_product.mp huv).1).2
  have hv_hi : t.2.2 ≤ 2 * V := le_of_lt (mem_Ico.mp (mem_product.mp huv).2).2
  have hv2_le : t.2.2 ^ 2 ≤ 4 * X := by
    calc
      t.2.2 ^ 2 ≤ (2 * V) ^ 2 := Nat.pow_le_pow_left hv_hi 2
      _ = 4 * V ^ 2 := by ring
      _ ≤ 4 * X := Nat.mul_le_mul_left 4 hV2_le_X
  have hu2_le : t.2.1 ^ 2 ≤ 4 * X := by
    calc
      t.2.1 ^ 2 ≤ (2 * U) ^ 2 := Nat.pow_le_pow_left hu_hi 2
      _ = 4 * U ^ 2 := by ring
      _ ≤ 4 * X := Nat.mul_le_mul_left 4 hU2_le_X
  have huv_le : t.2.1 * t.2.2 ≤ 4 * X := by
    calc
      t.2.1 * t.2.2 ≤ (2 * U) * (2 * V) := Nat.mul_le_mul hu_hi hv_hi
      _ = 4 * (U * V) := by ring
      _ ≤ 4 * X := Nat.mul_le_mul_left 4 hUV_le_X
  have h1X : 1 ≤ 4 * X ^ 2 := by
    have : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X (by omega)
    omega
  fin_cases j <;> simp [vecOf6]
  · have hnat : t.1.1 * t.2.2 ^ 2 ≤ 4 * X ^ 2 := by
      calc t.1.1 * t.2.2 ^ 2 ≤ X * (4 * X) := Nat.mul_le_mul ha_hi hv2_le
      _ = 4 * X ^ 2 := by ring
    exact_mod_cast hnat
  · have hnat : t.1.1 * t.2.1 * t.2.2 ≤ 4 * X ^ 2 := by
      calc t.1.1 * t.2.1 * t.2.2 = t.1.1 * (t.2.1 * t.2.2) := by ring
      _ ≤ X * (4 * X) := Nat.mul_le_mul ha_hi huv_le
      _ = 4 * X ^ 2 := by ring
    exact_mod_cast hnat
  · have hnat : t.1.2 * t.2.2 ^ 2 ≤ 4 * X ^ 2 := by
      calc t.1.2 * t.2.2 ^ 2 ≤ X * (4 * X) := Nat.mul_le_mul hb_hi hv2_le
      _ = 4 * X ^ 2 := by ring
    exact_mod_cast hnat
  · have hnat : t.1.2 * t.2.1 * t.2.2 ≤ 4 * X ^ 2 := by
      calc t.1.2 * t.2.1 * t.2.2 = t.1.2 * (t.2.1 * t.2.2) := by ring
      _ ≤ X * (4 * X) := Nat.mul_le_mul hb_hi huv_le
      _ = 4 * X ^ 2 := by ring
    exact_mod_cast hnat
  · have hnat : t.1.2 * t.2.1 ^ 2 ≤ 4 * X ^ 2 := by
      calc t.1.2 * t.2.1 ^ 2 ≤ X * (4 * X) := Nat.mul_le_mul hb_hi hu2_le
      _ = 4 * X ^ 2 := by ring
    exact_mod_cast hnat
  · exact_mod_cast h1X

private lemma det6_zero_on_patch {X U V h M idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hh60000 : h ^ 60000 ≤ X)
    (hM_spec : 10000000 * h * X ^ 4 < M ^ 7)
    (s : Fin 6 → (ℕ × ℕ) × (ℕ × ℕ))
    (hs : ∀ i : Fin 6, s i ∈ patchSet X U V h M idx) :
    (Matrix.of fun i j => vecOf6 (s i) j).det = 0 := by
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  set t0 : ℝ := patchT0 U V M idx
  set W : ℝ := patchW U V M
  set Amax : ℝ := 4 * (X : ℝ) * (V : ℝ) ^ 2 / (U : ℝ) ^ 2
  have ht0_nn : 0 ≤ t0 := by dsimp [t0, patchT0, patchW]; positivity
  have ht0_le : t0 ≤ 2 * (U : ℝ) / (V : ℝ) := by
    have h0 := hs 0
    rcases mem_filter.mp h0 with ⟨h0d, hlo, _⟩
    rcases mem_product.mp (mem_product.mp (mem_filter.mp h0d).1).2 with ⟨hu, hv⟩
    have hu_hi : ((s 0).2.1 : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast le_of_lt (mem_Ico.mp hu).2
    have hv_lo : (V : ℝ) ≤ ((s 0).2.2 : ℝ) := by exact_mod_cast (mem_Ico.mp hv).1
    have hv_pos : (0 : ℝ) < ((s 0).2.2 : ℝ) := lt_of_lt_of_le hVR hv_lo
    have hr_hi : ((s 0).2.1 : ℝ) / ((s 0).2.2 : ℝ) ≤ 2 * (U : ℝ) / (V : ℝ) := by
      rw [div_le_div_iff₀ hv_pos hVR]; nlinarith
    exact le_trans hlo hr_hi
  let A : Fin 6 → ℝ := fun i => ((s i).1.1 : ℝ) * ((s i).2.2 : ℝ) ^ 2
  let d : Fin 6 → ℝ := fun i => ((s i).2.1 : ℝ) / ((s i).2.2 : ℝ) - t0
  have hAi : ∀ i, 0 ≤ A i ∧ A i ≤ Amax := by
    intro i
    rcases mem_filter.mp (hs i) with ⟨hd, _, _⟩
    rcases mem_product.mp (mem_filter.mp hd).1 with ⟨hab, huv⟩
    have ha_hi : (s i).1.1 ≤ X / U ^ 2 := (mem_Icc.mp (mem_product.mp hab).1).2
    have hv_hi : (s i).2.2 ≤ 2 * V := le_of_lt (mem_Ico.mp (mem_product.mp huv).2).2
    have haU2 : ((s i).1.1 : ℝ) * (U : ℝ) ^ 2 ≤ (X : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right (U ^ 2) ha_hi) (Nat.div_mul_le_self X (U ^ 2))
    have hv2 : ((s i).2.2 : ℝ) ^ 2 ≤ 4 * (V : ℝ) ^ 2 := by
      have : ((s i).2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hv_hi
      nlinarith only [this, show (0 : ℝ) ≤ ((s i).2.2 : ℝ) by positivity]
    refine ⟨by dsimp [A]; positivity, ?_⟩
    dsimp [A, Amax]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul haU2 hv2 (by positivity) (by positivity)
    linarith only [hmul, show ((s i).1.1 : ℝ) * ((s i).2.2 : ℝ) ^ 2 * (U : ℝ) ^ 2 =
      ((s i).1.1 : ℝ) * (U : ℝ) ^ 2 * ((s i).2.2 : ℝ) ^ 2 by ring,
      show 4 * (X : ℝ) * (V : ℝ) ^ 2 = (X : ℝ) * (4 * (V : ℝ) ^ 2) by ring]
  have hdi : ∀ i, 0 ≤ d i ∧ d i ≤ W := by
    intro i
    rcases mem_filter.mp (hs i) with ⟨_, hlo, hhi⟩
    dsimp [d, t0, W]
    exact ⟨by linarith, by linarith⟩
  have hmat_cast : (((Matrix.of fun i j => vecOf6 (s i) j).det : ℤ) : ℝ) =
      (Matrix.of fun i : Fin 6 =>
        let r := t0 + d i
        ![A i, A i * r, A i * r ^ 2 - (h : ℝ), A i * r ^ 3 - (h : ℝ) * r,
          A i * r ^ 4 - (h : ℝ) * r ^ 2, 1]).det := by
    have hmap : (((Matrix.of fun i j => vecOf6 (s i) j).det : ℤ) : ℝ) =
        ((Matrix.of fun i j => vecOf6 (s i) j).map (Int.castRingHom ℝ)).det := by
      simpa using RingHom.map_det (Int.castRingHom ℝ) (Matrix.of fun i j => vecOf6 (s i) j)
    rw [hmap]
    congr 1
    ext i j
    rcases mem_filter.mp (hs i) with ⟨hd, _, _⟩
    rcases mem_filter.mp hd with ⟨hm, _, heq⟩
    have hv_lo : V ≤ (s i).2.2 := (mem_Ico.mp (mem_product.mp (mem_product.mp hm).2).2).1
    have hv_pos : (0 : ℝ) < ((s i).2.2 : ℝ) := by exact_mod_cast (show 0 < (s i).2.2 by omega)
    have heqR : ((s i).1.1 : ℝ) * ((s i).2.1 : ℝ) ^ 2 = ((s i).1.2 : ℝ) * ((s i).2.2 : ℝ) ^ 2 + (h : ℝ) := by
      exact_mod_cast heq
    have hr_eq : t0 + d i = ((s i).2.1 : ℝ) / ((s i).2.2 : ℝ) := by dsimp [d]; ring
    fin_cases j <;> simp [vecOf6, hr_eq, A]
    · field_simp [hv_pos.ne']
    · field_simp [hv_pos.ne']; linarith only [heqR]
    · field_simp [hv_pos.ne']; linear_combination -((s i).2.1 : ℝ) * heqR
    · field_simp [hv_pos.ne']; linear_combination -((s i).2.1 : ℝ) ^ 2 * heqR
  have hdet_lt1 : |(((Matrix.of fun i j => vecOf6 (s i) j).det : ℤ) : ℝ)| < 1 := by
    rw [hmat_cast]
    have hbd := det6R_bound (by positivity : 0 ≤ Amax) hhR.le ht0_nn hWI_pos.le A d hAi hdi
    have hM_specR : 10000000 * (h : ℝ) * (X : ℝ) ^ 4 < (M : ℝ) ^ 7 := by exact_mod_cast hM_spec
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hh1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hterm1 : 6 * Amax ^ 5 * W ^ 10 < 1 / 4 := by
      have hrew : 6 * Amax ^ 5 * W ^ 10 = 354294 * (X : ℝ) ^ 5 / (M : ℝ) ^ 10 := by
        dsimp [Amax, W, patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew]
      have h7 : (354294 * (X : ℝ) ^ 5 / (M : ℝ) ^ 10) ^ 7 < (1 / 4 : ℝ) ^ 7 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        have hM70 : (10000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 10 < ((M : ℝ) ^ 7) ^ 10 :=
          pow_lt_pow_left₀ hM_specR (by positivity) (by norm_num)
        have hM70' : (10000000 : ℝ) ^ 10 * (X : ℝ) ^ 40 < (M : ℝ) ^ 70 := by
          have h1 : (1 : ℝ) ≤ (h : ℝ) ^ 10 := one_le_pow₀ hh1R
          have h2 : (10000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 10 =
              (h : ℝ) ^ 10 * ((10000000 : ℝ) ^ 10 * (X : ℝ) ^ 40) := by ring
          have hM70a : (h : ℝ) ^ 10 * ((10000000 : ℝ) ^ 10 * (X : ℝ) ^ 40) < (M : ℝ) ^ 70 := by
            have hpow70 : ((M : ℝ) ^ 7) ^ 10 = (M : ℝ) ^ 70 := by rw [← pow_mul]
            rw [h2, hpow70] at hM70; exact hM70
          nlinarith only [h1, hM70a, show (0 : ℝ) < (10000000 : ℝ) ^ 10 * (X : ℝ) ^ 40 by positivity]
        have hX35 : (X : ℝ) ^ 35 ≤ (X : ℝ) ^ 40 := pow_le_pow_right₀ (by exact_mod_cast hX1) (by norm_num)
        have hrewL : (354294 * (X : ℝ) ^ 5) ^ 7 = (354294 : ℝ) ^ 7 * (X : ℝ) ^ 35 := by ring
        have hrewR : ((M : ℝ) ^ 10) ^ 7 = (M : ℝ) ^ 70 := by rw [← pow_mul]
        rw [hrewL, hrewR]
        have hcoef : (354294 : ℝ) ^ 7 ≤ (1 / 4 : ℝ) ^ 7 * (10000000 : ℝ) ^ 10 := by norm_num
        calc
          (354294 : ℝ) ^ 7 * (X : ℝ) ^ 35
            ≤ ((1 / 4 : ℝ) ^ 7 * (10000000 : ℝ) ^ 10) * (X : ℝ) ^ 40 :=
              mul_le_mul hcoef hX35 (by positivity) (by positivity)
          _ = (1 / 4 : ℝ) ^ 7 * ((10000000 : ℝ) ^ 10 * (X : ℝ) ^ 40) := by ring
          _ < (1 / 4 : ℝ) ^ 7 * (M : ℝ) ^ 70 := mul_lt_mul_of_pos_left hM70' (by norm_num)
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 7 ≠ 0)).mp h7
    have hterm2 : 60 * (h : ℝ) * t0 * Amax ^ 4 * W ^ 7 < 1 / 4 := by
      have h1 : 60 * (h : ℝ) * t0 * Amax ^ 4 * W ^ 7 ≤
          60 * (h : ℝ) * (2 * (U : ℝ) / (V : ℝ)) * Amax ^ 4 * W ^ 7 := by
        have hm := mul_le_mul_of_nonneg_left ht0_le (show 0 ≤ 60 * (h : ℝ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ Amax ^ 4 * W ^ 7 by positivity)
        linarith only [hm2,
          show 60 * (h : ℝ) * t0 * (Amax ^ 4 * W ^ 7) = 60 * (h : ℝ) * t0 * Amax ^ 4 * W ^ 7 by ring,
          show 60 * (h : ℝ) * (2 * (U : ℝ) / (V : ℝ)) * (Amax ^ 4 * W ^ 7) =
            60 * (h : ℝ) * (2 * (U : ℝ) / (V : ℝ)) * Amax ^ 4 * W ^ 7 by ring]
      have hrew : 60 * (h : ℝ) * (2 * (U : ℝ) / (V : ℝ)) * Amax ^ 4 * W ^ 7 =
          524880 * (h : ℝ) * (X : ℝ) ^ 4 / (M : ℝ) ^ 7 := by
        dsimp [Amax, W, patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew] at h1
      have hlt : 524880 * (h : ℝ) * (X : ℝ) ^ 4 / (M : ℝ) ^ 7 < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith only [hM_specR, show (0 : ℝ) < (h : ℝ) * (X : ℝ) ^ 4 by positivity]
      linarith only [h1, hlt]
    have hterm3 : 150 * (h : ℝ) * Amax ^ 4 * W ^ 8 < 1 / 4 := by
      have hrew : 150 * (h : ℝ) * Amax ^ 4 * W ^ 8 = 984150 * (h : ℝ) * (X : ℝ) ^ 4 / (M : ℝ) ^ 8 := by
        dsimp [Amax, W, patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      have hM78 : (M : ℝ) ^ 7 ≤ (M : ℝ) ^ 8 := pow_le_pow_right₀ hM1 (by norm_num)
      linarith only [hM_specR, hM78, show (0 : ℝ) < (h : ℝ) * (X : ℝ) ^ 4 by positivity]
    have hterm4 : 120 * (h : ℝ) ^ 2 * Amax ^ 3 * W ^ 6 < 1 / 4 := by
      have hrew : 120 * (h : ℝ) ^ 2 * Amax ^ 3 * W ^ 6 = 87480 * (h : ℝ) ^ 2 * (X : ℝ) ^ 3 / (M : ℝ) ^ 6 := by
        dsimp [Amax, W, patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew]
      have h7 : (87480 * (h : ℝ) ^ 2 * (X : ℝ) ^ 3 / (M : ℝ) ^ 6) ^ 7 < (1 / 4 : ℝ) ^ 7 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        have hM42 : (10000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 6 < ((M : ℝ) ^ 7) ^ 6 :=
          pow_lt_pow_left₀ hM_specR (by positivity) (by norm_num)
        have hh8 : (h : ℝ) ^ 8 ≤ (X : ℝ) ^ 3 := by
          have h1 : h ^ 8 ≤ X := le_trans (Nat.pow_le_pow_right hh1 (by norm_num : 8 ≤ 60000)) hh60000
          have h2 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
          exact_mod_cast le_trans h1 h2
        have hrewL : (87480 * (h : ℝ) ^ 2 * (X : ℝ) ^ 3) ^ 7 =
            (87480 : ℝ) ^ 7 * (h : ℝ) ^ 6 * (h : ℝ) ^ 8 * (X : ℝ) ^ 21 := by ring
        have hrewR : ((M : ℝ) ^ 6) ^ 7 = (M : ℝ) ^ 42 := by rw [← pow_mul]
        have hM42' : (10000000 : ℝ) ^ 6 * (h : ℝ) ^ 6 * (X : ℝ) ^ 24 < (M : ℝ) ^ 42 := by
          have : (10000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 6 = (10000000 : ℝ) ^ 6 * (h : ℝ) ^ 6 * (X : ℝ) ^ 24 := by ring
          rw [this, ← pow_mul] at hM42; exact hM42
        rw [hrewL, hrewR]
        have hcoef : (87480 : ℝ) ^ 7 ≤ (1 / 4 : ℝ) ^ 7 * (10000000 : ℝ) ^ 6 := by norm_num
        calc
          (87480 : ℝ) ^ 7 * (h : ℝ) ^ 6 * (h : ℝ) ^ 8 * (X : ℝ) ^ 21
            ≤ (87480 : ℝ) ^ 7 * (h : ℝ) ^ 6 * (X : ℝ) ^ 3 * (X : ℝ) ^ 21 := by
              have h1 := mul_le_mul_of_nonneg_left hh8 (show 0 ≤ (87480 : ℝ) ^ 7 * (h : ℝ) ^ 6 by positivity)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (87480 : ℝ) ^ 7 * ((h : ℝ) ^ 6 * (X : ℝ) ^ 24) := by ring
          _ ≤ ((1 / 4 : ℝ) ^ 7 * (10000000 : ℝ) ^ 6) * ((h : ℝ) ^ 6 * (X : ℝ) ^ 24) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (1 / 4 : ℝ) ^ 7 * ((10000000 : ℝ) ^ 6 * (h : ℝ) ^ 6 * (X : ℝ) ^ 24) := by ring
          _ < (1 / 4 : ℝ) ^ 7 * (M : ℝ) ^ 42 := mul_lt_mul_of_pos_left hM42' (by norm_num)
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 7 ≠ 0)).mp h7
    linarith only [hbd, hterm1, hterm2, hterm3, hterm4]
  have hdet_abs_lt : |(Matrix.of fun i j => vecOf6 (s i) j).det| < 1 := by exact_mod_cast hdet_lt1
  rcases abs_lt.mp hdet_abs_lt with ⟨h1, h2⟩
  omega


/-! Section 6: Jarnik parallelogram lattice counting and 4x4 cubic/perfect-cube bounds -/

private lemma card_nonparallel_parallelogram {t0 A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (W : Finset (ℤ × ℤ))
    (hne0 : ∀ w ∈ W, w ≠ (0, 0))
    (hnonpar : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → w1.1 * w2.2 ≠ w1.2 * w2.1)
    (hbox : ∀ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ A ∧ |(w.2 : ℝ)| ≤ B) :
    (W.card : ℝ) ≤ 1 + 12 * A * B := by
  classical
  by_cases hW : W.card ≤ 1
  · have h1 : (W.card : ℝ) ≤ 1 := by exact_mod_cast hW
    have hAB : 0 ≤ 12 * A * B := by positivity
    linarith
  · have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w0, hw0⟩ := hne
    have hw0_ne : w0 ≠ (0, 0) := hne0 w0 hw0
    set g : ℕ := Nat.gcd w0.1.natAbs w0.2.natAbs
    have hg_pos : 0 < g := by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hw0_ne) with h1 | h2
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h1)
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h2)
    set e1x : ℤ := w0.1 / (g : ℤ)
    set e1y : ℤ := w0.2 / (g : ℤ)
    have hdvd1 : (g : ℤ) ∣ w0.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdvd2 : (g : ℤ) ∣ w0.2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have he1x_mul : (g : ℤ) * e1x = w0.1 := Int.mul_ediv_cancel' hdvd1
    have he1y_mul : (g : ℤ) * e1y = w0.2 := Int.mul_ediv_cancel' hdvd2
    have hcop : Nat.Coprime e1x.natAbs e1y.natAbs := by
      have h1 : e1x.natAbs = w0.1.natAbs / g := by
        have := congrArg Int.natAbs he1x_mul
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact Nat.eq_div_of_mul_eq_right (by omega) this
      have h2 : e1y.natAbs = w0.2.natAbs / g := by
        have := congrArg Int.natAbs he1y_mul
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact Nat.eq_div_of_mul_eq_right (by omega) this
      rw [h1, h2]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hbez : ∃ e2x e2y : ℤ, e1x * e2y - e1y * e2x = 1 := by
      have hgcd : Int.gcd e1x e1y = 1 := hcop
      have h := Int.gcd_eq_gcd_ab e1x e1y
      rw [hgcd, Nat.cast_one] at h
      exact ⟨-Int.gcdB e1x e1y, Int.gcdA e1x e1y, by linarith⟩
    rcases hbez with ⟨e2x, e2y, hdet⟩
    have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
    have hbox0 := hbox w0 hw0
    have he1_box1 : |(e1x : ℝ) - t0 * (e1y : ℝ)| ≤ A := by
      have hmul : (g : ℝ) * ((e1x : ℝ) - t0 * (e1y : ℝ)) = (w0.1 : ℝ) - t0 * (w0.2 : ℝ) := by
        have h1 : (g : ℝ) * (e1x : ℝ) = (w0.1 : ℝ) := by exact_mod_cast he1x_mul
        have h2 : (g : ℝ) * (e1y : ℝ) = (w0.2 : ℝ) := by exact_mod_cast he1y_mul
        linear_combination h1 - t0 * h2
      have habs : (g : ℝ) * |(e1x : ℝ) - t0 * (e1y : ℝ)| = |(w0.1 : ℝ) - t0 * (w0.2 : ℝ)| := by
        rw [← abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) by linarith), ← abs_mul, hmul]
      nlinarith [abs_nonneg ((e1x : ℝ) - t0 * (e1y : ℝ))]
    have he1_box2 : |(e1y : ℝ)| ≤ B := by
      have h2 : (g : ℝ) * (e1y : ℝ) = (w0.2 : ℝ) := by exact_mod_cast he1y_mul
      have habs : (g : ℝ) * |(e1y : ℝ)| = |(w0.2 : ℝ)| := by
        rw [← abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) by linarith), ← abs_mul, h2]
      nlinarith [abs_nonneg (e1y : ℝ)]
    set ell : ℝ := max (|(e1x : ℝ) - t0 * (e1y : ℝ)| / A) (|(e1y : ℝ)| / B)
    have hell_le1 : ell ≤ 1 := by
      dsimp [ell]
      exact max_le ((div_le_one hA).mpr he1_box1) ((div_le_one hB).mpr he1_box2)
    have hell_pos : 0 < ell := by
      by_contra hle
      push Not at hle
      have h1 : |(e1x : ℝ) - t0 * (e1y : ℝ)| / A ≤ 0 := le_trans (le_max_left _ _) hle
      have h2 : |(e1y : ℝ)| / B ≤ 0 := le_trans (le_max_right _ _) hle
      have h2' : |(e1y : ℝ)| ≤ 0 := (div_nonpos_iff.mp h2).elim (fun h => by linarith) (fun h => h.1)
      have hy0 : e1y = 0 := by
        have : (e1y : ℝ) = 0 := abs_nonpos_iff.mp h2'
        exact_mod_cast this
      have h1' : |(e1x : ℝ) - t0 * (e1y : ℝ)| ≤ 0 :=
        (div_nonpos_iff.mp h1).elim (fun h => by linarith) (fun h => h.1)
      rw [hy0, Int.cast_zero, mul_zero, sub_zero] at h1'
      have hx0 : e1x = 0 := by
        have : (e1x : ℝ) = 0 := abs_nonpos_iff.mp h1'
        exact_mod_cast this
      rw [hx0, hy0] at hdet
      omega
    have he1_a : |(e1x : ℝ) - t0 * (e1y : ℝ)| ≤ ell * A :=
      (div_le_iff₀ hA).mp (le_max_left _ _)
    have he1_b : |(e1y : ℝ)| ≤ ell * B :=
      (div_le_iff₀ hB).mp (le_max_right _ _)
    let W' := W.erase w0
    have hcard_split : W.card = 1 + W'.card := by
      have := Finset.card_erase_add_one hw0
      dsimp [W']; omega
    let kval (w : ℤ × ℤ) : ℤ := e1x * w.2 - e1y * w.1
    let cval (w : ℤ × ℤ) : ℤ := e2y * w.1 - e2x * w.2
    have hdecomp : ∀ w : ℤ × ℤ, w.1 = cval w * e1x + kval w * e2x ∧ w.2 = cval w * e1y + kval w * e2y := by
      intro w
      dsimp [kval, cval]
      constructor
      · linear_combination -w.1 * hdet
      · linear_combination -w.2 * hdet
    have hk_ne : ∀ w ∈ W', kval w ≠ 0 := by
      intro w hw hk0
      have hmem := mem_erase.mp hw
      have hpar : w0.1 * w.2 = w0.2 * w.1 := by
        have h0 : (g : ℤ) * (e1x * w.2 - e1y * w.1) = 0 := by
          rw [show e1x * w.2 - e1y * w.1 = kval w from rfl, hk0, mul_zero]
        linear_combination h0 - w.2 * he1x_mul + w.1 * he1y_mul
      exact hnonpar w0 hw0 w hmem.2 hmem.1.symm hpar
    set K : ℕ := ⌊2 * ell * A * B⌋₊
    have hk_bound : ∀ w ∈ W', |(kval w : ℝ)| ≤ 2 * ell * A * B := by
      intro w hw
      have hbw := hbox w (mem_erase.mp hw).2
      have hrew : (kval w : ℝ) = ((e1x : ℝ) - t0 * (e1y : ℝ)) * (w.2 : ℝ) -
          (e1y : ℝ) * ((w.1 : ℝ) - t0 * (w.2 : ℝ)) := by
        dsimp [kval]; push_cast; ring
      rw [hrew]
      calc
        |((e1x : ℝ) - t0 * (e1y : ℝ)) * (w.2 : ℝ) - (e1y : ℝ) * ((w.1 : ℝ) - t0 * (w.2 : ℝ))|
          ≤ |((e1x : ℝ) - t0 * (e1y : ℝ)) * (w.2 : ℝ)| + |(e1y : ℝ) * ((w.1 : ℝ) - t0 * (w.2 : ℝ))| :=
            abs_sub _ _
        _ = |(e1x : ℝ) - t0 * (e1y : ℝ)| * |(w.2 : ℝ)| + |(e1y : ℝ)| * |(w.1 : ℝ) - t0 * (w.2 : ℝ)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (ell * A) * B + (ell * B) * A :=
            add_le_add (mul_le_mul he1_a hbw.2 (abs_nonneg _) (by positivity))
              (mul_le_mul he1_b hbw.1 (abs_nonneg _) (by positivity))
        _ = 2 * ell * A * B := by ring
    let Kset : Finset ℤ := ((Icc 1 K).image fun n : ℕ => (n : ℤ)) ∪
        ((Icc 1 K).image fun n : ℕ => -(n : ℤ))
    have hKset_card : (Kset.card : ℝ) ≤ 4 * ell * A * B := by
      have h1 : Kset.card ≤ 2 * K := by
        calc
          Kset.card ≤ ((Icc 1 K).image fun n : ℕ => (n : ℤ)).card +
              ((Icc 1 K).image fun n : ℕ => -(n : ℤ)).card := card_union_le _ _
          _ ≤ (Icc 1 K).card + (Icc 1 K).card := Nat.add_le_add card_image_le card_image_le
          _ = 2 * K := by rw [Nat.card_Icc]; omega
      have h2 : (K : ℝ) ≤ 2 * ell * A * B := Nat.floor_le (by positivity)
      have h1R : (Kset.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast h1
      linarith
    have hcov : W' ⊆ Kset.biUnion fun k => W'.filter fun w => kval w = k := by
      intro w hw
      have hne := hk_ne w hw
      have hbd := hk_bound w hw
      have habs_le : (kval w).natAbs ≤ K := by
        apply Nat.le_floor
        have : ((kval w).natAbs : ℝ) = |(kval w : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        linarith
      have hpos : 1 ≤ (kval w).natAbs := Int.natAbs_pos.mpr hne
      have hk_mem : kval w ∈ Kset := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(kval w).natAbs, mem_Icc.mpr ⟨hpos, habs_le⟩, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(kval w).natAbs, mem_Icc.mpr ⟨hpos, habs_le⟩, by omega⟩)
      exact mem_biUnion.mpr ⟨kval w, hk_mem, mem_filter.mpr ⟨hw, rfl⟩⟩
    have hfib : ∀ k ∈ Kset, ((W'.filter fun w => kval w = k).card : ℝ) ≤ 3 / ell := by
      intro k _
      set F := W'.filter fun w => kval w = k
      by_cases hFne : F.Nonempty
      · have hc_inj : Set.InjOn cval F := by
          intro w1 hw1 w2 hw2 hceq
          have hk1 : kval w1 = k := (mem_filter.mp hw1).2
          have hk2 : kval w2 = k := (mem_filter.mp hw2).2
          have hd1 := hdecomp w1
          have hd2 := hdecomp w2
          exact Prod.ext (by rw [hd1.1, hd2.1, hceq, hk1, hk2]) (by rw [hd1.2, hd2.2, hceq, hk1, hk2])
        obtain ⟨wmin, hwmin_mem, hwmin_le⟩ := F.exists_min_image cval hFne
        set c0 := cval wmin
        set D : ℕ := ⌊2 / ell⌋₊
        have hsub_c : F.image cval ⊆ (range (D + 1)).image fun j : ℕ => c0 + (j : ℤ) := by
          intro c hc
          rcases mem_image.mp hc with ⟨w, hw, rfl⟩
          have hge : c0 ≤ cval w := hwmin_le w hw
          have hk_eq : kval w = kval wmin :=
            (mem_filter.mp hw).2.trans (mem_filter.mp hwmin_mem).2.symm
          have hd1 := hdecomp w
          have hd2 := hdecomp wmin
          have hdx : (w.1 : ℝ) - (wmin.1 : ℝ) = ((cval w - c0 : ℤ) : ℝ) * (e1x : ℝ) := by
            have hZ : w.1 - wmin.1 = (cval w - c0) * e1x := by
              rw [hd1.1, hd2.1, hk_eq]; dsimp [c0]; ring
            exact_mod_cast hZ
          have hdy : (w.2 : ℝ) - (wmin.2 : ℝ) = ((cval w - c0 : ℤ) : ℝ) * (e1y : ℝ) := by
            have hZ : w.2 - wmin.2 = (cval w - c0) * e1y := by
              rw [hd1.2, hd2.2, hk_eq]; dsimp [c0]; ring
            exact_mod_cast hZ
          have hbw := hbox w (mem_erase.mp (mem_filter.mp hw).1).2
          have hbw0 := hbox wmin (mem_erase.mp (mem_filter.mp hwmin_mem).1).2
          have hdiff1 : |((cval w - c0 : ℤ) : ℝ) * ((e1x : ℝ) - t0 * (e1y : ℝ))| ≤ 2 * A := by
            have hrew : ((cval w - c0 : ℤ) : ℝ) * ((e1x : ℝ) - t0 * (e1y : ℝ)) =
                ((w.1 : ℝ) - t0 * (w.2 : ℝ)) - ((wmin.1 : ℝ) - t0 * (wmin.2 : ℝ)) := by
              linear_combination -hdx + t0 * hdy
            rw [hrew]
            exact le_trans (abs_sub _ _) (by linarith [hbw.1, hbw0.1])
          have hdiff2 : |((cval w - c0 : ℤ) : ℝ) * (e1y : ℝ)| ≤ 2 * B := by
            rw [← hdy]
            exact le_trans (abs_sub _ _) (by linarith [hbw.2, hbw0.2])
          have hcdiff_nn : (0 : ℝ) ≤ ((cval w - c0 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ cval w - c0 by omega)
          have hbound1 : ((cval w - c0 : ℤ) : ℝ) * (|(e1x : ℝ) - t0 * (e1y : ℝ)| / A) ≤ 2 := by
            rw [← mul_div_assoc, div_le_iff₀ hA]
            rw [abs_mul, abs_of_nonneg hcdiff_nn] at hdiff1
            exact hdiff1
          have hbound2 : ((cval w - c0 : ℤ) : ℝ) * (|(e1y : ℝ)| / B) ≤ 2 := by
            rw [← mul_div_assoc, div_le_iff₀ hB]
            rw [abs_mul, abs_of_nonneg hcdiff_nn] at hdiff2
            exact hdiff2
          have hbound_ell : ((cval w - c0 : ℤ) : ℝ) * ell ≤ 2 := by
            dsimp [ell]
            rcases max_choice (|(e1x : ℝ) - t0 * (e1y : ℝ)| / A) (|(e1y : ℝ)| / B) with hm | hm
            · rw [hm]; exact hbound1
            · rw [hm]; exact hbound2
          have hle_div : ((cval w - c0 : ℤ) : ℝ) ≤ 2 / ell := (le_div_iff₀ hell_pos).mpr hbound_ell
          have hnat_le : (cval w - c0).toNat ≤ D := by
            apply Nat.le_floor
            have : ((cval w - c0).toNat : ℝ) = ((cval w - c0 : ℤ) : ℝ) := by
              have h1 : ((cval w - c0).toNat : ℤ) = cval w - c0 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast h1
            linarith
          exact mem_image.mpr ⟨(cval w - c0).toNat, mem_range.mpr (by omega), by omega⟩
        have hcardF : F.card ≤ D + 1 := by
          calc
            F.card = (F.image cval).card := (card_image_iff.mpr hc_inj).symm
            _ ≤ ((range (D + 1)).image fun j : ℕ => c0 + (j : ℤ)).card := card_le_card hsub_c
            _ ≤ (range (D + 1)).card := card_image_le
            _ = D + 1 := card_range (D + 1)
        have hD_le : (D : ℝ) ≤ 2 / ell := Nat.floor_le (by positivity)
        have h1_le : (1 : ℝ) ≤ 1 / ell := (le_div_iff₀ hell_pos).mpr (by linarith)
        have hcardR : (F.card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hcardF
        linarith [show 2 / ell + 1 / ell = 3 / ell by ring]
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        rw [hFne, card_empty, Nat.cast_zero]
        positivity
    have hW'_card : (W'.card : ℝ) ≤ 12 * A * B := by
      have h1 : (W'.card : ℝ) ≤ ∑ k ∈ Kset, ((W'.filter fun w => kval w = k).card : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      calc
        (W'.card : ℝ) ≤ ∑ _k ∈ Kset, (3 / ell) := h1.trans (sum_le_sum hfib)
        _ = (Kset.card : ℝ) * (3 / ell) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (4 * ell * A * B) * (3 / ell) := mul_le_mul_of_nonneg_right hKset_card (by positivity)
        _ = 12 * A * B := by field_simp [hell_pos.ne']; ring
    have hcardR : (W.card : ℝ) = 1 + (W'.card : ℝ) := by exact_mod_cast hcard_split
    linarith

private lemma card_nonparallel_sum_bound {t0 A0 B0 : ℝ} (hA0 : 0 < A0) (hB0 : 0 < B0)
    (W : Finset (ℤ × ℤ))
    (hne0 : ∀ w ∈ W, w ≠ (0, 0))
    (hnonpar : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → w1.1 * w2.2 ≠ w1.2 * w2.1)
    (hsum1 : ∑ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ A0)
    (hsum2 : ∑ w ∈ W, |(w.2 : ℝ)| ≤ B0) :
    (W.card : ℝ) ≤ 1 + 14 * (A0 * B0) ^ ((1 : ℝ) / 3) := by
  classical
  set T : ℝ := (A0 * B0) ^ (-(1 : ℝ) / 3)
  have hAB_pos : 0 < A0 * B0 := mul_pos hA0 hB0
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hAB_pos _
  set Wsmall := W.filter fun w => |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ T * A0 ∧ |(w.2 : ℝ)| ≤ T * B0
  set Wbig := W.filter fun w => ¬ (|(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ T * A0 ∧ |(w.2 : ℝ)| ≤ T * B0)
  have hsplit : W.card = Wsmall.card + Wbig.card := (card_filter_add_card_filter_not _).symm
  have hsmall : (Wsmall.card : ℝ) ≤ 1 + 12 * (T * A0) * (T * B0) := by
    apply card_nonparallel_parallelogram (mul_pos hT_pos hA0) (mul_pos hT_pos hB0) Wsmall
    · intro w hw; exact hne0 w (mem_filter.mp hw).1
    · intro w1 hw1 w2 hw2 hne; exact hnonpar w1 (mem_filter.mp hw1).1 w2 (mem_filter.mp hw2).1 hne
    · intro w hw; exact (mem_filter.mp hw).2
  have hbig_term : ∀ w ∈ Wbig, T ≤ |(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 + |(w.2 : ℝ)| / B0 := by
    intro w hw
    have hnot := (mem_filter.mp hw).2
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · have h1' : T < |(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 := (lt_div_iff₀ hA0).mpr (lt_of_not_ge h1)
      have h2' : 0 ≤ |(w.2 : ℝ)| / B0 := by positivity
      linarith
    · have h2' : T < |(w.2 : ℝ)| / B0 := (lt_div_iff₀ hB0).mpr (lt_of_not_ge h2)
      have h1' : 0 ≤ |(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 := by positivity
      linarith
  have hbig_sum : (Wbig.card : ℝ) * T ≤ 2 := by
    calc
      (Wbig.card : ℝ) * T = ∑ _w ∈ Wbig, T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Wbig, (|(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 + |(w.2 : ℝ)| / B0) := sum_le_sum hbig_term
      _ ≤ ∑ w ∈ W, (|(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 + |(w.2 : ℝ)| / B0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)|) / A0 + (∑ w ∈ W, |(w.2 : ℝ)|) / B0 := by
          rw [sum_add_distrib, sum_div, sum_div]
      _ ≤ A0 / A0 + B0 / B0 :=
          add_le_add ((div_le_div_iff_of_pos_right hA0).mpr hsum1) ((div_le_div_iff_of_pos_right hB0).mpr hsum2)
      _ = 2 := by field_simp [hA0.ne', hB0.ne']; ring
  have hbig : (Wbig.card : ℝ) ≤ 2 / T := (le_div_iff₀ hT_pos).mpr hbig_sum
  have hT2 : T * T * (A0 * B0) = (A0 * B0) ^ ((1 : ℝ) / 3) := by
    dsimp [T]
    rw [← Real.rpow_add hAB_pos, ← Real.rpow_add_one hAB_pos.ne']
    congr 1; norm_num
  have hTinv : 1 / T = (A0 * B0) ^ ((1 : ℝ) / 3) := by
    dsimp [T]
    rw [one_div, ← Real.rpow_neg hAB_pos.le]
    congr 1; norm_num
  have hsplitR : (W.card : ℝ) = (Wsmall.card : ℝ) + (Wbig.card : ℝ) := by exact_mod_cast hsplit
  have hsmall' : (Wsmall.card : ℝ) ≤ 1 + 12 * (A0 * B0) ^ ((1 : ℝ) / 3) := by
    have : (T * A0) * (T * B0) = T * T * (A0 * B0) := by ring
    linarith [hsmall, this, hT2]
  have hbig' : (Wbig.card : ℝ) ≤ 2 * (A0 * B0) ^ ((1 : ℝ) / 3) := by
    have : 2 / T = 2 * (1 / T) := by ring
    linarith [hbig, this, hTinv]
  linarith

private lemma sum_abs_sub_monotone {n : ℕ} (f : ℕ → ℝ)
    (hmono : (∀ k < n, f k ≤ f (k + 1)) ∨ (∀ k < n, f (k + 1) ≤ f k)) :
    ∑ k : Fin n, |f (k.1 + 1) - f k.1| = |f n - f 0| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec : ∑ k : Fin m, |f (k.1 + 1) - f k.1| = |f m - f 0| := by
      apply ih
      rcases hmono with h | h
      · left; intro k hk; exact h k (by omega)
      · right; intro k hk; exact h k (by omega)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hrec]
    rcases hmono with h | h
    · have h0m : f 0 ≤ f m := by
        clear ih hrec
        induction m with
        | zero => exact le_rfl
        | succ j ihj => exact le_trans (ihj (fun k hk => h k (by omega))) (h j (by omega))
      have hms : f m ≤ f (m + 1) := h m (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr h0m), abs_of_nonneg (sub_nonneg.mpr hms),
        abs_of_nonneg (sub_nonneg.mpr (le_trans h0m hms))]
      ring
    · have h0m : f m ≤ f 0 := by
        clear ih hrec
        induction m with
        | zero => exact le_rfl
        | succ j ihj => exact le_trans (h j (by omega)) (ihj (fun k hk => h k (by omega)))
      have hms : f (m + 1) ≤ f m := h m (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr h0m), abs_of_nonpos (sub_nonpos.mpr hms),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hms h0m))]
      ring

private lemma card_noncube_cubic_bucket {d1 d2 d3 d4 R0 : ℤ} (hR0 : 0 < R0)
    {U V : ℕ} (hV : 1 ≤ V) {t0 A : ℝ} (hA : 0 < A)
    (pPoly p'Poly qPoly r2Poly : Polynomial ℝ)
    (hp_eval : ∀ s : ℝ, pPoly.eval s = (d4 : ℝ) * s ^ 3 + (d3 : ℝ) * s ^ 2 + (d2 : ℝ) * s + (d1 : ℝ))
    (hp'_eval : ∀ s : ℝ, p'Poly.eval s = 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ))
    (hq_eval : ∀ s : ℝ, qPoly.eval s =
      (3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2) * s ^ 2 +
      (9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ)) * s +
      (3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2))
    (hr2_eval : ∀ s : ℝ, r2Poly.eval s = 3 * pPoly.eval s + (t0 - s) * p'Poly.eval s)
    (_hp_ne0 : pPoly ≠ 0) (_hp'_ne0 : p'Poly ≠ 0) (_hq_ne0 : qPoly ≠ 0)
    (Sj : Finset (ℕ × ℕ))
    (hSj : ∀ uv ∈ Sj, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
      |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
      d4 * (uv.1 : ℤ) ^ 3 + d3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) +
      d2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 2 + d1 * (uv.2 : ℤ) ^ 3 = R0)
    (hslope_inj : Set.InjOn (fun uv : ℕ × ℕ => (uv.1 : ℝ) / (uv.2 : ℝ)) Sj)
    (hno_bad_I : ∀ uv1 ∈ Sj, ∀ uv2 ∈ Sj,
      (uv1.1 : ℝ) / (uv1.2 : ℝ) < (uv2.1 : ℝ) / (uv2.2 : ℝ) →
      ∀ s ∈ Set.Icc ((uv1.1 : ℝ) / (uv1.2 : ℝ)) ((uv2.1 : ℝ) / (uv2.2 : ℝ)),
        pPoly.eval s ≠ 0 ∧ p'Poly.eval s ≠ 0 ∧ qPoly.eval s ≠ 0 ∧
        (r2Poly ≠ 0 → r2Poly.eval s ≠ 0)) :
    (Sj.card : ℝ) ≤ 2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  by_cases hSj_small : Sj.card ≤ 1
  · have h1 : (Sj.card : ℝ) ≤ 1 := by exact_mod_cast hSj_small
    have h2 : (0 : ℝ) ≤ 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  · let slopeOf (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ) / (uv.2 : ℝ)
    let sSet : Finset ℝ := Sj.image slopeOf
    have hsSet_card : sSet.card = Sj.card := card_image_iff.mpr hslope_inj
    let ord := sSet.orderEmbOfFin hsSet_card
    have hord_mem : ∀ i : Fin Sj.card, ord i ∈ sSet := fun i => Finset.orderEmbOfFin_mem sSet hsSet_card i
    have hord_mono : StrictMono ord := ord.strictMono
    have hex_uv : ∀ i : Fin Sj.card, ∃ uv ∈ Sj, slopeOf uv = ord i := by
      intro i
      rcases mem_image.mp (hord_mem i) with ⟨uv, huv, heq⟩
      exact ⟨uv, huv, heq⟩
    choose pt hpt_mem hpt_slope using hex_uv
    let i0 : Fin Sj.card := ⟨0, by omega⟩
    let ilast : Fin Sj.card := ⟨Sj.card - 1, by omega⟩
    have hi0_lt : i0 < ilast := by dsimp [i0, ilast]; exact Fin.mk_lt_mk.mpr (by omega)
    have hI_nobad : ∀ s ∈ Set.Icc (ord i0) (ord ilast),
        pPoly.eval s ≠ 0 ∧ p'Poly.eval s ≠ 0 ∧ qPoly.eval s ≠ 0 ∧
        (r2Poly ≠ 0 → r2Poly.eval s ≠ 0) := by
      intro s hs
      have h1 := hno_bad_I (pt i0) (hpt_mem i0) (pt ilast) (hpt_mem ilast)
      rw [show (pt i0).1 / ((pt i0).2 : ℝ) = ord i0 from hpt_slope i0,
          show (pt ilast).1 / ((pt ilast).2 : ℝ) = ord ilast from hpt_slope ilast] at h1
      exact h1 (hord_mono hi0_lt) s hs
    have hp_val_eq : ∀ i : Fin Sj.card, ((pt i).2 : ℝ) ^ 3 * pPoly.eval (ord i) = (R0 : ℝ) := by
      intro i
      rcases hSj (pt i) (hpt_mem i) with ⟨_, _, hvlo, _, _, heq⟩
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by exact_mod_cast (show 0 < (pt i).2 by omega)
      have heqR : (d4 : ℝ) * ((pt i).1 : ℝ) ^ 3 + (d3 : ℝ) * ((pt i).1 : ℝ) ^ 2 * ((pt i).2 : ℝ) +
          (d2 : ℝ) * ((pt i).1 : ℝ) * ((pt i).2 : ℝ) ^ 2 + (d1 : ℝ) * ((pt i).2 : ℝ) ^ 3 = (R0 : ℝ) := by
        exact_mod_cast heq
      rw [← hpt_slope i, hp_eval]
      dsimp [slopeOf]
      field_simp [hvpos.ne']
      linarith
    have hconst_sign : ∀ (P : Polynomial ℝ), (∀ s ∈ Set.Icc (ord i0) (ord ilast), P.eval s ≠ 0) →
        (∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < P.eval s) ∨
        (∀ s ∈ Set.Icc (ord i0) (ord ilast), P.eval s < 0) := by
      intro P hneP
      rcases lt_or_gt_of_ne (hneP (ord i0) ⟨le_rfl, (hord_mono hi0_lt).le⟩) with hneg | hpos
      · right
        intro s hs
        by_contra hge
        push Not at hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hs.1 P.continuous.continuousOn ⟨hneg.le, hge⟩
        exact hneP c ⟨hc.1, le_trans hc.2 hs.2⟩ hce
      · left
        intro s hs
        by_contra hle
        push Not at hle
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hs.1 P.continuous.continuousOn ⟨hle, hpos.le⟩
        exact hneP c ⟨hc.1, le_trans hc.2 hs.2⟩ hce
    have hp_pos_I : ∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < pPoly.eval s := by
      have hp0_pos : 0 < pPoly.eval (ord i0) := by
        have h1 := hp_val_eq i0
        have hvpos : (0 : ℝ) < ((pt i0).2 : ℝ) := by
          have := (hSj (pt i0) (hpt_mem i0)).2.2.1; exact_mod_cast (show 0 < (pt i0).2 by omega)
        nlinarith [pow_pos hvpos 3]
      rcases hconst_sign pPoly (fun s hs => (hI_nobad s hs).1) with hpos | hneg
      · exact hpos
      · linarith [hneg (ord i0) ⟨le_rfl, (hord_mono hi0_lt).le⟩]
    let vFun (s : ℝ) : ℝ := (R0 : ℝ) ^ ((1 : ℝ) / 3) * (pPoly.eval s) ^ (-(1 : ℝ) / 3)
    let uFun (s : ℝ) : ℝ := s * vFun s
    let wFun (s : ℝ) : ℝ := uFun s - t0 * vFun s
    let vDeriv (s : ℝ) : ℝ := -(vFun s / (3 * pPoly.eval s)) * p'Poly.eval s
    let uDeriv (s : ℝ) : ℝ := vFun s / (3 * pPoly.eval s) * (3 * pPoly.eval s - s * p'Poly.eval s)
    let wDeriv (s : ℝ) : ℝ := vFun s / (3 * pPoly.eval s) * r2Poly.eval s
    let mFun (s : ℝ) : ℝ := s - 3 * pPoly.eval s / p'Poly.eval s
    let mDeriv (s : ℝ) : ℝ := 2 * qPoly.eval s / (p'Poly.eval s) ^ 2
    have hp_hasDeriv : ∀ s : ℝ, HasDerivAt (fun t => pPoly.eval t) (p'Poly.eval s) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => (d4 : ℝ) * t ^ 3 + (d3 : ℝ) * t ^ 2 + (d2 : ℝ) * t + (d1 : ℝ))
          (3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ)) s := by
        have ha := ((hasDerivAt_pow 3 s).const_mul (d4 : ℝ))
        have hb := ((hasDerivAt_pow 2 s).const_mul (d3 : ℝ))
        have hc := ((hasDerivAt_id s).const_mul (d2 : ℝ))
        have hd := hasDerivAt_const s (d1 : ℝ)
        exact (((ha.add hb).add hc).add hd).congr_deriv (by ring)
      have hfun : (fun t => pPoly.eval t) = (fun t : ℝ => (d4 : ℝ) * t ^ 3 + (d3 : ℝ) * t ^ 2 + (d2 : ℝ) * t + (d1 : ℝ)) := by
        ext t; exact hp_eval t
      rw [hfun, hp'_eval]; exact h1
    have hp'_hasDeriv : ∀ s : ℝ, HasDerivAt (fun t => p'Poly.eval t) (6 * (d4 : ℝ) * s + 2 * (d3 : ℝ)) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => 3 * (d4 : ℝ) * t ^ 2 + 2 * (d3 : ℝ) * t + (d2 : ℝ))
          (6 * (d4 : ℝ) * s + 2 * (d3 : ℝ)) s := by
        have ha := ((hasDerivAt_pow 2 s).const_mul (3 * (d4 : ℝ)))
        have hb := ((hasDerivAt_id s).const_mul (2 * (d3 : ℝ)))
        have hc := hasDerivAt_const s (d2 : ℝ)
        exact ((ha.add hb).add hc).congr_deriv (by ring)
      have hfun : (fun t => p'Poly.eval t) = (fun t : ℝ => 3 * (d4 : ℝ) * t ^ 2 + 2 * (d3 : ℝ) * t + (d2 : ℝ)) := by
        ext t; exact hp'_eval t
      rw [hfun]; exact h1
    have hv_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt vFun (vDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hpow := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl hp_pos.ne')).comp s (hp_hasDeriv s)
      have hmul := hpow.const_mul ((R0 : ℝ) ^ ((1 : ℝ) / 3))
      refine hmul.congr_deriv ?_
      dsimp [vDeriv, vFun]
      have hrpow : (pPoly.eval s) ^ (-(1 : ℝ) / 3 - 1) = (pPoly.eval s) ^ (-(1 : ℝ) / 3) / pPoly.eval s := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
      rw [hrpow]
      field_simp [hp_pos.ne']
    have hu_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt uFun (uDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hmul := (hasDerivAt_id s).mul (hv_hasDeriv s hs)
      refine hmul.congr_deriv ?_
      dsimp [uDeriv, vDeriv]
      field_simp [hp_pos.ne']
      ring
    have hw_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt wFun (wDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hsub := (hu_hasDeriv s hs).sub ((hv_hasDeriv s hs).const_mul t0)
      refine hsub.congr_deriv ?_
      dsimp [wDeriv, uDeriv, vDeriv]
      rw [hr2_eval]
      field_simp [hp_pos.ne']
      ring
    have hm_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt mFun (mDeriv s) s := by
      intro s hs
      have hp'_ne := (hI_nobad s hs).2.1
      have hq := ((hp_hasDeriv s).const_mul 3).div (hp'_hasDeriv s) hp'_ne
      have hsub := (hasDerivAt_id s).sub hq
      refine hsub.congr_deriv ?_
      dsimp [mDeriv]
      field_simp [hp'_ne]
      rw [hp_eval, hp'_eval, hq_eval]
      ring
    have hpt_v : ∀ i : Fin Sj.card, vFun (ord i) = ((pt i).2 : ℝ) := by
      intro i
      have h1 := hp_val_eq i
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by
        have := (hSj (pt i) (hpt_mem i)).2.2.1; exact_mod_cast (show 0 < (pt i).2 by omega)
      have hpp : 0 < pPoly.eval (ord i) := by nlinarith [pow_pos hvpos 3]
      have h3 : (vFun (ord i)) ^ 3 = ((pt i).2 : ℝ) ^ 3 := by
        dsimp [vFun]
        rw [mul_pow, ← Real.rpow_mul_natCast hR0R.le, ← Real.rpow_mul_natCast hpp.le]
        norm_num
        rw [Real.rpow_neg_one]
        field_simp [hpp.ne']
        linarith
      exact (pow_left_inj₀ (by dsimp [vFun]; positivity) hvpos.le (by norm_num : 3 ≠ 0)).mp h3
    have hpt_u : ∀ i : Fin Sj.card, uFun (ord i) = ((pt i).1 : ℝ) := by
      intro i
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by
        have := (hSj (pt i) (hpt_mem i)).2.2.1; exact_mod_cast (show 0 < (pt i).2 by omega)
      dsimp [uFun]
      rw [hpt_v i, ← hpt_slope i]
      dsimp [slopeOf]
      exact div_mul_cancel₀ _ hvpos.ne'
    have hvFun_pos : ∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < vFun s := by
      intro s hs; dsimp [vFun]; exact mul_pos (Real.rpow_pos_of_pos hR0R _) (Real.rpow_pos_of_pos (hp_pos_I s hs) _)
    have hv_mono : StrictMonoOn vFun (Set.Icc (ord i0) (ord ilast)) ∨
        StrictAntiOn vFun (Set.Icc (ord i0) (ord ilast)) := by
      rcases hconst_sign p'Poly (fun s hs => (hI_nobad s hs).2.1) with hp'pos | hp'neg
      · right
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope vFun vDeriv hab
          (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdneg : vDeriv c < 0 := by
          dsimp [vDeriv]
          have h1 : 0 < vFun c / (3 * pPoly.eval c) := div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])
          nlinarith [hp'pos c hcm]
        rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hdneg
        linarith
      · left
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope vFun vDeriv hab
          (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdpos : 0 < vDeriv c := by
          dsimp [vDeriv]
          have h1 : 0 < vFun c / (3 * pPoly.eval c) := div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])
          nlinarith [hp'neg c hcm]
        rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdpos
        linarith
    have hm_mono : StrictMonoOn mFun (Set.Icc (ord i0) (ord ilast)) ∨
        StrictAntiOn mFun (Set.Icc (ord i0) (ord ilast)) := by
      rcases hconst_sign qPoly (fun s hs => (hI_nobad s hs).2.2.1) with hqpos | hqneg
      · left
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope mFun mDeriv hab
          (fun x hx => (hm_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hm_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdpos : 0 < mDeriv c := by
          dsimp [mDeriv]
          exact div_pos (by linarith [hqpos c hcm]) (sq_pos_of_ne_zero (hI_nobad c hcm).2.1)
        rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdpos
        linarith
      · right
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope mFun mDeriv hab
          (fun x hx => (hm_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hm_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdneg : mDeriv c < 0 := by
          dsimp [mDeriv]
          exact div_neg_of_neg_of_pos (by linarith [hqneg c hcm]) (sq_pos_of_ne_zero (hI_nobad c hcm).2.1)
        rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hdneg
        linarith
    have hw_mono : MonotoneOn wFun (Set.Icc (ord i0) (ord ilast)) ∨
        AntitoneOn wFun (Set.Icc (ord i0) (ord ilast)) := by
      by_cases hr2_0 : r2Poly = 0
      · left
        intro a ha b hb hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
          obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
            (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
            (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
          have h0 : wDeriv c = 0 := by dsimp [wDeriv]; rw [hr2_0]; simp
          rw [h0] at hce
          have : wFun b - wFun a = 0 := (div_eq_zero_iff.mp hce.symm).resolve_right (sub_pos.mpr hlt).ne'
          linarith
      · rcases hconst_sign r2Poly (fun s hs => (hI_nobad s hs).2.2.2 hr2_0) with hrpos | hrneg
        · left
          intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
              (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
            have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
            have hdpos : 0 < wDeriv c := by
              dsimp [wDeriv]
              exact mul_pos (div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])) (hrpos c hcm)
            rw [hce, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hdpos
            linarith
        · right
          intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
              (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
            have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
            have hdneg : wDeriv c < 0 := by
              dsimp [wDeriv]
              exact mul_neg_of_pos_of_neg (div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])) (hrneg c hcm)
            rw [hce, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hdneg
            linarith
    set Mstep : ℕ := Sj.card - 1
    let diffVec (k : Fin Mstep) : ℤ × ℤ :=
      let p1 := pt ⟨k.1, by omega⟩
      let p2 := pt ⟨k.1 + 1, by omega⟩
      ((p2.1 : ℤ) - (p1.1 : ℤ), (p2.2 : ℤ) - (p1.2 : ℤ))
    have hcauchy : ∀ k : Fin Mstep,
        ∃ xi ∈ Set.Ioo (ord ⟨k.1, by omega⟩) (ord ⟨k.1 + 1, by omega⟩),
          ((diffVec k).2 : ℝ) ≠ 0 ∧
          ((diffVec k).1 : ℝ) / ((diffVec k).2 : ℝ) = mFun xi := by
      intro k
      set ia : Fin Sj.card := ⟨k.1, by omega⟩
      set ib : Fin Sj.card := ⟨k.1 + 1, by omega⟩
      have hab : ord ia < ord ib := hord_mono (Fin.mk_lt_mk.mpr (by omega))
      have hsub : Set.Icc (ord ia) (ord ib) ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx =>
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hx.1,
         le_trans hx.2 (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      obtain ⟨xi, hxi, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        vFun vDeriv hab
        (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        uFun uDeriv
        (fun x hx => (hu_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hu_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
      have hdv_ne : vFun (ord ib) - vFun (ord ia) ≠ 0 := by
        rcases hv_mono with hinc | hdec
        · exact (sub_pos.mpr (hinc (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)).ne'
        · exact (sub_neg.mpr (hdec (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)).ne
      have hdv_eq : ((diffVec k).2 : ℝ) = vFun (ord ib) - vFun (ord ia) := by
        dsimp [diffVec]; push_cast; rw [hpt_v ia, hpt_v ib]
      have hdu_eq : ((diffVec k).1 : ℝ) = uFun (ord ib) - uFun (ord ia) := by
        dsimp [diffVec]; push_cast; rw [hpt_u ia, hpt_u ib]
      have hxim : xi ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hxi.1.le, hxi.2.le⟩
      have hvd_ne : vDeriv xi ≠ 0 := by
        dsimp [vDeriv]
        have h1 : vFun xi / (3 * pPoly.eval xi) ≠ 0 :=
          (div_pos (hvFun_pos xi hxim) (by linarith [hp_pos_I xi hxim])).ne'
        exact mul_ne_zero (neg_ne_zero.mpr h1) (hI_nobad xi hxim).2.1
      have hratio_m : uDeriv xi / vDeriv xi = mFun xi := by
        dsimp [uDeriv, vDeriv, mFun]
        have hp_ne : pPoly.eval xi ≠ 0 := (hp_pos_I xi hxim).ne'
        have hv_ne : vFun xi ≠ 0 := (hvFun_pos xi hxim).ne'
        have hp'_ne : p'Poly.eval xi ≠ 0 := (hI_nobad xi hxim).2.1
        field_simp [hp_ne, hv_ne, hp'_ne]
        ring
      refine ⟨xi, hxi, by rwa [hdv_eq], ?_⟩
      rw [hdu_eq, hdv_eq, ← hratio_m, div_eq_div_iff hdv_ne hvd_ne]
      linarith [hrat]
    choose xi hxi_ioo hdv_ne hslope_eq using hcauchy
    have hdiff_nonpar : ∀ k1 k2 : Fin Mstep, k1 ≠ k2 →
        (diffVec k1).1 * (diffVec k2).2 ≠ (diffVec k1).2 * (diffVec k2).1 := by
      intro k1 k2 hne hpar
      have hparR : ((diffVec k1).1 : ℝ) * ((diffVec k2).2 : ℝ) =
          ((diffVec k1).2 : ℝ) * ((diffVec k2).1 : ℝ) := by exact_mod_cast hpar
      have hm_eq : mFun (xi k1) = mFun (xi k2) := by
        rw [← hslope_eq k1, ← hslope_eq k2, div_eq_div_iff (hdv_ne k1) (hdv_ne k2)]
        linarith [hparR]
      have hxi_ne : xi k1 ≠ xi k2 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 : xi k1 < ord ⟨k1.1 + 1, by omega⟩ := (hxi_ioo k1).2
          have h2 : ord ⟨k1.1 + 1, by omega⟩ ≤ ord ⟨k2.1, by omega⟩ :=
            hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h3 : ord ⟨k2.1, by omega⟩ < xi k2 := (hxi_ioo k2).1
          linarith
        · have h1 : xi k2 < ord ⟨k2.1 + 1, by omega⟩ := (hxi_ioo k2).2
          have h2 : ord ⟨k2.1 + 1, by omega⟩ ≤ ord ⟨k1.1, by omega⟩ :=
            hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h3 : ord ⟨k1.1, by omega⟩ < xi k1 := (hxi_ioo k1).1
          linarith
      have hxi1_I : xi k1 ∈ Set.Icc (ord i0) (ord ilast) :=
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (hxi_ioo k1).1.le,
         le_trans (hxi_ioo k1).2.le (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      have hxi2_I : xi k2 ∈ Set.Icc (ord i0) (ord ilast) :=
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (hxi_ioo k2).1.le,
         le_trans (hxi_ioo k2).2.le (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      rcases hm_mono with hinc | hdec
      · exact hxi_ne (hinc.injOn hxi1_I hxi2_I hm_eq)
      · exact hxi_ne (hdec.injOn hxi1_I hxi2_I hm_eq)
    have hdiff_inj : Function.Injective diffVec := by
      intro k1 k2 heq
      by_contra hne
      exact hdiff_nonpar k1 k2 hne (by rw [heq]; ring)
    let W : Finset (ℤ × ℤ) := Finset.univ.image diffVec
    have hW_card : W.card = Mstep := by
      rw [card_image_of_injective _ hdiff_inj, card_univ, Fintype.card_fin]
    let vSeq (k : ℕ) : ℝ := if hk : k < Sj.card then vFun (ord ⟨k, hk⟩) else 0
    let wSeq (k : ℕ) : ℝ := if hk : k < Sj.card then wFun (ord ⟨k, hk⟩) else 0
    have hsum_v : ∑ w ∈ W, |(w.2 : ℝ)| ≤ (V : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => hdiff_inj h)]
      have hterm : ∀ k : Fin Mstep, |((diffVec k).2 : ℝ)| = |vSeq (k.1 + 1) - vSeq k.1| := by
        intro k
        have h1 : k.1 < Sj.card := by omega
        have h2 : k.1 + 1 < Sj.card := by omega
        dsimp [diffVec, vSeq]
        rw [dif_pos h1, dif_pos h2, hpt_v ⟨k.1, h1⟩, hpt_v ⟨k.1 + 1, h2⟩]
        push_cast; rfl
      simp_rw [hterm]
      have htele : ∑ k : Fin Mstep, |vSeq (k.1 + 1) - vSeq k.1| = |vSeq Mstep - vSeq 0| := by
        apply sum_abs_sub_monotone
        rcases hv_mono with hinc | hdec
        · left; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [vSeq]; rw [dif_pos h1, dif_pos h2]
          exact (hinc
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega)))).le
        · right; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [vSeq]; rw [dif_pos h1, dif_pos h2]
          exact (hdec
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega)))).le
      rw [htele]
      have h0 : vSeq 0 = ((pt i0).2 : ℝ) := by dsimp [vSeq, i0]; rw [dif_pos (by omega), hpt_v i0]
      have hL : vSeq Mstep = ((pt ilast).2 : ℝ) := by dsimp [vSeq, ilast, Mstep]; rw [dif_pos (by omega), hpt_v ilast]
      rw [h0, hL]
      have hb0 := hSj (pt i0) (hpt_mem i0)
      have hbL := hSj (pt ilast) (hpt_mem ilast)
      have h0_lo : (V : ℝ) ≤ ((pt i0).2 : ℝ) := by exact_mod_cast hb0.2.2.1
      have h0_hi : ((pt i0).2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hb0.2.2.2.1.le
      have hL_lo : (V : ℝ) ≤ ((pt ilast).2 : ℝ) := by exact_mod_cast hbL.2.2.1
      have hL_hi : ((pt ilast).2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hbL.2.2.2.1.le
      rw [abs_le]; constructor <;> linarith
    have hsum_w : ∑ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ 2 * A := by
      rw [Finset.sum_image (fun a _ b _ h => hdiff_inj h)]
      have hterm : ∀ k : Fin Mstep, |((diffVec k).1 : ℝ) - t0 * ((diffVec k).2 : ℝ)| = |wSeq (k.1 + 1) - wSeq k.1| := by
        intro k
        have h1 : k.1 < Sj.card := by omega
        have h2 : k.1 + 1 < Sj.card := by omega
        dsimp [diffVec, wSeq, wFun]
        rw [dif_pos h1, dif_pos h2, hpt_u ⟨k.1, h1⟩, hpt_u ⟨k.1 + 1, h2⟩, hpt_v ⟨k.1, h1⟩, hpt_v ⟨k.1 + 1, h2⟩]
        push_cast; congr 1; ring
      simp_rw [hterm]
      have htele : ∑ k : Fin Mstep, |wSeq (k.1 + 1) - wSeq k.1| = |wSeq Mstep - wSeq 0| := by
        apply sum_abs_sub_monotone
        rcases hw_mono with hinc | hdec
        · left; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [wSeq]; rw [dif_pos h1, dif_pos h2]
          exact hinc
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega))).le
        · right; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [wSeq]; rw [dif_pos h1, dif_pos h2]
          exact hdec
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega))).le
      rw [htele]
      have h0 : wSeq 0 = ((pt i0).1 : ℝ) - t0 * ((pt i0).2 : ℝ) := by
        dsimp [wSeq, wFun, i0]; rw [dif_pos (by omega), hpt_u i0, hpt_v i0]
      have hL : wSeq Mstep = ((pt ilast).1 : ℝ) - t0 * ((pt ilast).2 : ℝ) := by
        dsimp [wSeq, wFun, ilast, Mstep]; rw [dif_pos (by omega), hpt_u ilast, hpt_v ilast]
      rw [h0, hL]
      have hb0 := (hSj (pt i0) (hpt_mem i0)).2.2.2.2.1
      have hbL := (hSj (pt ilast) (hpt_mem ilast)).2.2.2.2.1
      exact le_trans (abs_sub _ _) (by linarith)
    have hW_bd := card_nonparallel_sum_bound (by linarith : 0 < 2 * A) hVR W
      (by
        intro w hw
        rcases mem_image.mp hw with ⟨k, _, rfl⟩
        intro h0
        have h2 : (diffVec k).2 = 0 := congrArg Prod.snd h0
        exact hdv_ne k (by exact_mod_cast h2))
      (by
        intro w1 hw1 w2 hw2 hne
        rcases mem_image.mp hw1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hw2 with ⟨k2, _, rfl⟩
        exact hdiff_nonpar k1 k2 (fun h => hne (congrArg diffVec h)))
      hsum_w hsum_v
    rw [hW_card] at hW_bd
    have hM_eq : (Sj.card : ℝ) = (Mstep : ℝ) + 1 := by
      have : Sj.card = Mstep + 1 := by omega
      exact_mod_cast this
    linarith

private lemma card_noncube_cubic_sector {c1 c2 c3 c4 R : ℤ}
    (hR : R ≠ 0)
    (hnoncube : 3 * c4 * c2 ≠ c3 ^ 2 ∨ 9 * c4 * c1 ≠ c3 * c2 ∨ 3 * c3 * c1 ≠ c2 ^ 2)
    {U V : ℕ} (_hU : 1 ≤ U) (hV : 1 ≤ V) {t0 A : ℝ} (hA : 0 < A)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ uv ∈ S, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
      |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
      c4 * (uv.1 : ℤ) ^ 3 + c3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) +
      c2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 2 + c1 * (uv.2 : ℤ) ^ 3 = R) :
    (S.card : ℝ) ≤ 29 + 180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  suffices hpos : ∀ {d1 d2 d3 d4 R0 : ℤ}, 0 < R0 →
      (3 * d4 * d2 ≠ d3 ^ 2 ∨ 9 * d4 * d1 ≠ d3 * d2 ∨ 3 * d3 * d1 ≠ d2 ^ 2) →
      (∀ uv ∈ S, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
        |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
        d4 * (uv.1 : ℤ) ^ 3 + d3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) +
        d2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 2 + d1 * (uv.2 : ℤ) ^ 3 = R0) →
      (S.card : ℝ) ≤ 29 + 180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) by
    rcases lt_or_gt_of_ne hR with hlt | hgt
    · apply hpos (d1 := -c1) (d2 := -c2) (d3 := -c3) (d4 := -c4) (R0 := -R) (by omega)
      · rcases hnoncube with h | h | h
        · left; intro heq; exact h (by linarith)
        · right; left; intro heq; exact h (by linarith)
        · right; right; intro heq; exact h (by linarith)
      · intro uv huv
        rcases hS uv huv with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, h5, by linarith⟩
    · exact hpos hgt hnoncube hS
  intro d1 d2 d3 d4 R0 hR0 hnc hS'
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  let pPoly : Polynomial ℝ :=
    Polynomial.C (d4 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (d3 : ℝ) * Polynomial.X ^ 2 +
    Polynomial.C (d2 : ℝ) * Polynomial.X + Polynomial.C (d1 : ℝ)
  let p'Poly : Polynomial ℝ :=
    Polynomial.C (3 * (d4 : ℝ)) * Polynomial.X ^ 2 + Polynomial.C (2 * (d3 : ℝ)) * Polynomial.X +
    Polynomial.C (d2 : ℝ)
  let qPoly : Polynomial ℝ :=
    Polynomial.C (3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ)) * Polynomial.X +
    Polynomial.C (3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2)
  let r2Poly : Polynomial ℝ :=
    Polynomial.C (3 * (d4 : ℝ) * t0 + (d3 : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (d3 : ℝ) * t0 + 2 * (d2 : ℝ)) * Polynomial.X +
    Polynomial.C ((d2 : ℝ) * t0 + 3 * (d1 : ℝ))
  have hp_eval : ∀ s : ℝ, pPoly.eval s = (d4 : ℝ) * s ^ 3 + (d3 : ℝ) * s ^ 2 + (d2 : ℝ) * s + (d1 : ℝ) := by
    intro s; simp [pPoly]
  have hp'_eval : ∀ s : ℝ, p'Poly.eval s = 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ) := by
    intro s; simp [p'Poly]
  have hq_eval : ∀ s : ℝ, qPoly.eval s =
      (3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2) * s ^ 2 +
      (9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ)) * s +
      (3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2) := by
    intro s; simp [qPoly]
  have hr2_eval : ∀ s : ℝ, r2Poly.eval s =
      3 * pPoly.eval s + (t0 - s) * p'Poly.eval s := by
    intro s; simp [r2Poly, pPoly, p'Poly]; ring
  have hp_deg : pPoly.natDegree ≤ 3 := by dsimp [pPoly]; compute_degree!
  have hp'_deg : p'Poly.natDegree ≤ 2 := by dsimp [p'Poly]; compute_degree!
  have hq_deg : qPoly.natDegree ≤ 2 := by dsimp [qPoly]; compute_degree!
  have hr2_deg : r2Poly.natDegree ≤ 2 := by dsimp [r2Poly]; compute_degree!
  have hq_ne0 : qPoly ≠ 0 := by
    intro h0
    have he0 : qPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : qPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : qPoly.eval (-1) = 0 := by rw [h0]; simp
    rw [hq_eval] at he0 he1 hem1
    have h2 : 3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2 = 0 := by linarith
    have h1 : 9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ) = 0 := by linarith
    have h0' : 3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2 = 0 := by linarith
    rcases hnc with h | h | h
    · exact h (by exact_mod_cast (show 3 * (d4 : ℝ) * (d2 : ℝ) = (d3 : ℝ) ^ 2 by linarith))
    · exact h (by exact_mod_cast (show 9 * (d4 : ℝ) * (d1 : ℝ) = (d3 : ℝ) * (d2 : ℝ) by linarith))
    · exact h (by exact_mod_cast (show 3 * (d3 : ℝ) * (d1 : ℝ) = (d2 : ℝ) ^ 2 by linarith))
  have hp'_ne0 : p'Poly ≠ 0 := by
    intro h0
    have he0 : p'Poly.eval 0 = 0 := by rw [h0]; simp
    have he1 : p'Poly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : p'Poly.eval (-1) = 0 := by rw [h0]; simp
    rw [hp'_eval] at he0 he1 hem1
    have hd4 : d4 = 0 := by exact_mod_cast (show (d4 : ℝ) = 0 by linarith)
    have hd3 : d3 = 0 := by exact_mod_cast (show (d3 : ℝ) = 0 by linarith)
    have hd2 : d2 = 0 := by exact_mod_cast (show (d2 : ℝ) = 0 by linarith)
    subst hd4; subst hd3; subst hd2
    rcases hnc with h | h | h <;> simp at h
  have hp_ne0 : pPoly ≠ 0 := by
    intro h0
    have he0 : pPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : pPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : pPoly.eval (-1) = 0 := by rw [h0]; simp
    have he2 : pPoly.eval 2 = 0 := by rw [h0]; simp
    rw [hp_eval] at he0 he1 hem1 he2
    have hd4 : d4 = 0 := by exact_mod_cast (show (d4 : ℝ) = 0 by linarith)
    have hd3 : d3 = 0 := by exact_mod_cast (show (d3 : ℝ) = 0 by linarith)
    have hd2 : d2 = 0 := by exact_mod_cast (show (d2 : ℝ) = 0 by linarith)
    subst hd4; subst hd3; subst hd2
    rcases hnc with h | h | h <;> simp at h
  let badS : Finset ℝ :=
    pPoly.roots.toFinset ∪ p'Poly.roots.toFinset ∪ qPoly.roots.toFinset ∪ r2Poly.roots.toFinset
  have hbad_card : badS.card ≤ 9 := by
    have h1 : pPoly.roots.toFinset.card ≤ 3 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hp_deg)
    have h2 : p'Poly.roots.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hp'_deg)
    have h3 : qPoly.roots.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hq_deg)
    have h4 : r2Poly.roots.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hr2_deg)
    have hu1 := card_union_le (pPoly.roots.toFinset ∪ p'Poly.roots.toFinset ∪ qPoly.roots.toFinset) r2Poly.roots.toFinset
    have hu2 := card_union_le (pPoly.roots.toFinset ∪ p'Poly.roots.toFinset) qPoly.roots.toFinset
    have hu3 := card_union_le pPoly.roots.toFinset p'Poly.roots.toFinset
    dsimp [badS]; omega
  let slopeOf (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ) / (uv.2 : ℝ)
  have hp_val_eq : ∀ uv ∈ S, (uv.2 : ℝ) ^ 3 * pPoly.eval (slopeOf uv) = (R0 : ℝ) := by
    intro uv huv
    rcases hS' uv huv with ⟨_, _, hvlo, _, _, heq⟩
    have hvpos : (0 : ℝ) < (uv.2 : ℝ) := by exact_mod_cast (show 0 < uv.2 by omega)
    have heqR : (d4 : ℝ) * (uv.1 : ℝ) ^ 3 + (d3 : ℝ) * (uv.1 : ℝ) ^ 2 * (uv.2 : ℝ) +
        (d2 : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ) ^ 2 + (d1 : ℝ) * (uv.2 : ℝ) ^ 3 = (R0 : ℝ) := by
      exact_mod_cast heq
    rw [hp_eval]
    dsimp [slopeOf]
    field_simp [hvpos.ne']
    linarith
  have hslope_inj : Set.InjOn slopeOf S := by
    intro uv1 huv1 uv2 huv2 heq
    have h1 := hp_val_eq uv1 huv1
    have h2 := hp_val_eq uv2 huv2
    rw [heq] at h1
    have hp_pos : 0 < pPoly.eval (slopeOf uv2) := by
      have hv2_pos : (0 : ℝ) < (uv2.2 : ℝ) := by
        have := (hS' uv2 huv2).2.2.1; exact_mod_cast (show 0 < uv2.2 by omega)
      nlinarith [pow_pos hv2_pos 3]
    have hv3 : (uv1.2 : ℝ) ^ 3 = (uv2.2 : ℝ) ^ 3 := mul_right_cancel₀ hp_pos.ne' (h1.trans h2.symm)
    have hv_eq : uv1.2 = uv2.2 := by
      have h1' : (uv1.2 : ℝ) = (uv2.2 : ℝ) :=
        (pow_left_inj₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)).mp hv3
      exact_mod_cast h1'
    have hvpos : (0 : ℝ) < (uv1.2 : ℝ) := by
      have := (hS' uv1 huv1).2.2.1; exact_mod_cast (show 0 < uv1.2 by omega)
    dsimp [slopeOf] at heq
    rw [hv_eq] at heq hvpos
    have hu_eq : uv1.1 = uv2.1 := by
      have h1' : (uv1.1 : ℝ) = (uv2.1 : ℝ) := (div_left_inj' hvpos.ne').mp heq
      exact_mod_cast h1'
    exact Prod.ext hu_eq hv_eq
  let Sbad := S.filter fun uv => slopeOf uv ∈ badS
  let Sgood := S.filter fun uv => slopeOf uv ∉ badS
  have hS_split : S.card = Sbad.card + Sgood.card := (card_filter_add_card_filter_not _).symm
  have hSbad_card : Sbad.card ≤ 9 := by
    have hinj : Set.InjOn slopeOf Sbad := hslope_inj.mono (filter_subset _ _)
    have himg : Sbad.image slopeOf ⊆ badS := by
      intro s hs
      rcases mem_image.mp hs with ⟨uv, huv, rfl⟩
      exact (mem_filter.mp huv).2
    calc
      Sbad.card = (Sbad.image slopeOf).card := (card_image_iff.mpr hinj).symm
      _ ≤ badS.card := card_le_card himg
      _ ≤ 9 := hbad_card
  let bucket (s : ℝ) : ℕ := (badS.filter fun b => b < s).card
  have hbucket_lt : ∀ s : ℝ, bucket s < 10 := by
    intro s
    have hle : (badS.filter fun b => b < s).card ≤ badS.card := card_le_card (filter_subset _ _)
    dsimp [bucket]; omega
  have hgood_part : Sgood.card = ∑ j ∈ range 10, (Sgood.filter fun uv => bucket (slopeOf uv) = j).card := by
    rw [← card_biUnion]
    · congr 1; ext uv
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro h; exact ⟨bucket (slopeOf uv), hbucket_lt _, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro uv h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hbucket_bound : ∀ j ∈ range 10,
      ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) ≤
        2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro j _
    set Sj := Sgood.filter fun uv => bucket (slopeOf uv) = j
    apply card_noncube_cubic_bucket (U := U) hR0 hV hA pPoly p'Poly qPoly r2Poly
      hp_eval hp'_eval hq_eval hr2_eval hp_ne0 hp'_ne0 hq_ne0 Sj
      (fun uv huv => hS' uv (mem_filter.mp (mem_filter.mp huv).1).1)
      (hslope_inj.mono (Subset.trans (filter_subset _ _) (filter_subset _ _)))
    intro uv1 huv1 uv2 huv2 hlt s hs
    have hb1 : bucket (slopeOf uv1) = j := (mem_filter.mp huv1).2
    have hb2 : bucket (slopeOf uv2) = j := (mem_filter.mp huv2).2
    have hnot2 : slopeOf uv2 ∉ badS := (mem_filter.mp (mem_filter.mp huv2).1).2
    have hs_not_bad : s ∉ badS := by
      intro hbad
      have hsub : badS.filter (· < slopeOf uv1) ⊆ badS.filter (· < slopeOf uv2) := by
        intro b hb
        rcases mem_filter.mp hb with ⟨hbS, hblt⟩
        exact mem_filter.mpr ⟨hbS, lt_trans hblt hlt⟩
      have heq_fil : badS.filter (· < slopeOf uv1) = badS.filter (· < slopeOf uv2) :=
        Finset.eq_of_subset_of_card_le hsub (by dsimp [bucket] at hb1 hb2; omega)
      have hs_lt2 : s < slopeOf uv2 := lt_of_le_of_ne hs.2 (fun h => hnot2 (h ▸ hbad))
      have hs_in2 : s ∈ badS.filter (· < slopeOf uv2) := mem_filter.mpr ⟨hbad, hs_lt2⟩
      rw [← heq_fil] at hs_in2
      have hs_lt1 : s < slopeOf uv1 := (mem_filter.mp hs_in2).2
      linarith [hs.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_left; apply mem_union_left
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr h0)
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_left; apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp'_ne0).mpr h0)
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne0).mpr h0)
    · intro hr2ne h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr2ne).mpr h0)
  have hSgood_bd : (Sgood.card : ℝ) ≤ 20 + 180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h1 : (Sgood.card : ℝ) = ∑ j ∈ range 10, ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) := by
      exact_mod_cast hgood_part
    rw [h1]
    have h2 : ∑ j ∈ range 10, ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) ≤
        ∑ _j ∈ range 10, (2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3)) := sum_le_sum hbucket_bound
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9 / 7 := by
      have h3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (9 / 7 : ℝ) ^ 3 := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
    have hmul_rpow : (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [hmul_rpow] at h2
    have h140 : 10 * (14 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (A * (V : ℝ)) ^ ((1 : ℝ) / 3))) ≤
        180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
      nlinarith [show (0 : ℝ) ≤ (A * (V : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
    linarith
  have hS_splitR : (S.card : ℝ) = (Sbad.card : ℝ) + (Sgood.card : ℝ) := by exact_mod_cast hS_split
  have hSbadR : (Sbad.card : ℝ) ≤ 9 := by exact_mod_cast hSbad_card
  linarith


/-! Section 7: Jarnik O((UV/M)^(1/3)) bound for non-cube cubics & unified perfect-cube handling -/

private lemma Rval_mem_Mset {X U V h : ℕ} (hh : 1 ≤ h)
    {c1 c2 c3 c4 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    {t : (ℕ × ℕ) × (ℕ × ℕ)} (htd : t ∈ diagSet X U V h)
    (hlin : c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    let Dc : ℤ := c2 * c3 - c1 * c4
    let Ndiv : ℕ := h * Dc.natAbs
    let Rval : ℤ := c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
      c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
    Rval = 0 ∨ Rval.natAbs ∈ Ndiv.divisors := by
  intro Dc Ndiv Rval
  have hNdiv_pos : 1 ≤ Ndiv := Nat.mul_pos hh (Int.natAbs_pos.mpr hdelta_ne)
  rcases mem_filter.mp htd with ⟨hm, hcop, heq_quad⟩
  have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp hm).1).1).1
  have hquadZ : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 - (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 = (h : ℤ) := by
    have : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 = (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 + (h : ℤ) := by
      exact_mod_cast heq_quad
    linarith
  let L1 : ℤ := c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)
  let L2 : ℤ := -(c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ))
  have haR : (t.1.1 : ℤ) * Rval = (h : ℤ) * L1 := by
    dsimp [Rval, L1]
    linear_combination (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) * hquadZ + (t.2.2 : ℤ) ^ 2 * hlin
  have haL : (t.1.1 : ℤ) * L2 = (t.1.2 : ℤ) * L1 := by
    dsimp [L1, L2]; linarith
  by_cases hR0 : Rval = 0
  · exact Or.inl hR0
  · right
    have hL1_ne : L1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at haR
      have : (t.1.1 : ℤ) ≠ 0 := by omega
      exact hR0 ((mul_eq_zero.mp haR).resolve_left this)
    set g : ℕ := Int.gcd L1 L2
    have hg_pos : 1 ≤ g := by
      have : g ≠ 0 := fun h0 => hL1_ne (Int.gcd_eq_zero_iff.mp h0).1
      omega
    have hg_dvd_L1 : (g : ℤ) ∣ L1 := Int.gcd_dvd_left L1 L2
    have hg_dvd_L2 : (g : ℤ) ∣ L2 := Int.gcd_dvd_right L1 L2
    have hg_dvd_Dc : g ∣ Dc.natAbs := by
      have hd1 : (g : ℤ) ∣ Dc * (t.2.1 : ℤ) := by
        have : -(Dc * (t.2.1 : ℤ)) = c3 * L2 + c1 * L1 := by dsimp [Dc, L1, L2]; ring
        have hd : (g : ℤ) ∣ -(Dc * (t.2.1 : ℤ)) := by
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_L2 _) (dvd_mul_of_dvd_right hg_dvd_L1 _)
        exact dvd_neg.mp hd
      have hd2 : (g : ℤ) ∣ Dc * (t.2.2 : ℤ) := by
        have : Dc * (t.2.2 : ℤ) = c4 * L2 + c2 * L1 := by dsimp [Dc, L1, L2]; ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_L2 _) (dvd_mul_of_dvd_right hg_dvd_L1 _)
      have hd1N : g ∣ Dc.natAbs * t.2.1 := by
        have := Int.natCast_dvd.mp hd1; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hd2N : g ∣ Dc.natAbs * t.2.2 := by
        have := Int.natCast_dvd.mp hd2; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hgcd := Nat.dvd_gcd hd1N hd2N
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hgcd
      exact hgcd
    set l1 : ℤ := L1 / (g : ℤ)
    set l2 : ℤ := L2 / (g : ℤ)
    have hl1_mul : (g : ℤ) * l1 = L1 := Int.mul_ediv_cancel' hg_dvd_L1
    have hl2_mul : (g : ℤ) * l2 = L2 := Int.mul_ediv_cancel' hg_dvd_L2
    have hl1_ne : l1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hl1_mul; exact hL1_ne hl1_mul.symm
    have hcop_l : IsCoprime l1 l2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hmul : Int.gcd ((g : ℤ) * l1) ((g : ℤ) * l2) = g * Int.gcd l1 l2 := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      rw [hl1_mul, hl2_mul] at hmul
      have h1 : g * Int.gcd l1 l2 = g * 1 := by rw [← hmul, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hl1_dvd_a : l1 ∣ (t.1.1 : ℤ) := by
      have heq_l : (t.1.1 : ℤ) * l2 = (t.1.2 : ℤ) * l1 := by
        have : (g : ℤ) * ((t.1.1 : ℤ) * l2) = (g : ℤ) * ((t.1.2 : ℤ) * l1) := by
          calc
            (g : ℤ) * ((t.1.1 : ℤ) * l2) = (t.1.1 : ℤ) * ((g : ℤ) * l2) := by ring
            _ = (t.1.1 : ℤ) * L2 := by rw [hl2_mul]
            _ = (t.1.2 : ℤ) * L1 := haL
            _ = (t.1.2 : ℤ) * ((g : ℤ) * l1) := by rw [← hl1_mul]
            _ = (g : ℤ) * ((t.1.2 : ℤ) * l1) := by ring
        exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) this
      exact hcop_l.dvd_of_dvd_mul_right ⟨(t.1.2 : ℤ), by linarith⟩
    rcases hl1_dvd_a with ⟨k, hk⟩
    have hR_dvd_hg : Rval ∣ (h : ℤ) * (g : ℤ) := by
      refine ⟨k, ?_⟩
      have : l1 * (Rval * k) = l1 * ((h : ℤ) * (g : ℤ)) := by
        calc
          l1 * (Rval * k) = (l1 * k) * Rval := by ring
          _ = (t.1.1 : ℤ) * Rval := by rw [← hk]
          _ = (h : ℤ) * L1 := haR
          _ = (h : ℤ) * ((g : ℤ) * l1) := by rw [← hl1_mul]
          _ = l1 * ((h : ℤ) * (g : ℤ)) := by ring
      exact (mul_left_cancel₀ hl1_ne this).symm
    have hR_dvd_N : Rval.natAbs ∣ Ndiv := by
      have h1 : Rval.natAbs ∣ h * g := by
        have := Int.natAbs_dvd_natAbs.mpr hR_dvd_hg
        rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      exact h1.trans (Nat.mul_dvd_mul_left h hg_dvd_Dc)
    exact Nat.mem_divisors.mpr ⟨hR_dvd_N, by omega⟩

private lemma case2_jarnik_bound {X U V h M idx : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub_p : T ⊆ patchSet X U V h M idx)
    {c1 c2 c3 c4 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    (hnoncube : 3 * c4 * c2 ≠ c3 ^ 2 ∨ 9 * c4 * c1 ≠ c3 * c2 ∨ 3 * c3 * c1 ≠ c2 ^ 2)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    (T.card : ℝ) ≤ 300 * (1 + 2 * ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ)) *
      (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
  classical
  set Ndiv : ℕ := h * (c2 * c3 - c1 * c4).natAbs
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hT_sub_p ht)).1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  let Rval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
    c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
  let Mpos : Finset ℤ := (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
  have hMpos_card : (Mpos.card : ℝ) ≤ 2 * (Ndiv.divisors.card : ℝ) := by
    have hnat : Mpos.card ≤ 2 * Ndiv.divisors.card := by
      calc
        Mpos.card ≤ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card +
            (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
        _ ≤ Ndiv.divisors.card + Ndiv.divisors.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * Ndiv.divisors.card := by ring
    exact_mod_cast hnat
  let T0 := T.filter fun t => Rval t = 0
  let T1 := T.filter fun t => Rval t ≠ 0
  have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  -- Bound T0.card <= 3
  have hT0_card : T0.card ≤ 3 := by
    let pPoly : Polynomial ℝ :=
      Polynomial.C (c4 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (c3 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (c2 : ℝ) * Polynomial.X + Polynomial.C (c1 : ℝ)
    have hp_eval : ∀ s : ℝ, pPoly.eval s = (c4 : ℝ) * s ^ 3 + (c3 : ℝ) * s ^ 2 + (c2 : ℝ) * s + (c1 : ℝ) := by
      intro s; simp [pPoly]
    have hp_deg : pPoly.natDegree ≤ 3 := by dsimp [pPoly]; compute_degree!
    have hp_ne0 : pPoly ≠ 0 := by
      intro h0
      have he0 : pPoly.eval 0 = 0 := by rw [h0]; simp
      have he1 : pPoly.eval 1 = 0 := by rw [h0]; simp
      have hem1 : pPoly.eval (-1) = 0 := by rw [h0]; simp
      have he2 : pPoly.eval 2 = 0 := by rw [h0]; simp
      rw [hp_eval] at he0 he1 hem1 he2
      have hc4 : c4 = 0 := by exact_mod_cast (show (c4 : ℝ) = 0 by linarith)
      have hc3 : c3 = 0 := by exact_mod_cast (show (c3 : ℝ) = 0 by linarith)
      have hc2 : c2 = 0 := by exact_mod_cast (show (c2 : ℝ) = 0 by linarith)
      subst hc4; subst hc3; subst hc2
      exact hdelta_ne (by ring)
    let slopeOf (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := (t.2.1 : ℝ) / (t.2.2 : ℝ)
    have hinj : Set.InjOn slopeOf T0 := by
      intro t1 ht1 t2 ht2 hseq
      have hd1 := hT_sub_d (mem_filter.mp ht1).1
      have hd2 := hT_sub_d (mem_filter.mp ht2).1
      have hcop1 := (mem_filter.mp hd1).2.1
      have hcop2 := (mem_filter.mp hd2).2.1
      have hv1_pos : (0 : ℝ) < (t1.2.2 : ℝ) := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).2).1
        exact_mod_cast (show 0 < t1.2.2 by omega)
      have hv2_pos : (0 : ℝ) < (t2.2.2 : ℝ) := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd2).1).2).2).1
        exact_mod_cast (show 0 < t2.2.2 by omega)
      have hcrossR : (t1.2.1 : ℝ) * (t2.2.2 : ℝ) = (t2.2.1 : ℝ) * (t1.2.2 : ℝ) := by
        dsimp [slopeOf] at hseq
        rwa [div_eq_div_iff hv1_pos.ne' hv2_pos.ne'] at hseq
      have hcross : t1.2.1 * t2.2.2 = t2.2.1 * t1.2.2 := by exact_mod_cast hcrossR
      have hu : t1.2.1 = t2.2.1 := Nat.dvd_antisymm
        (hcop1.dvd_of_dvd_mul_right ⟨t2.2.2, by linarith⟩)
        (hcop2.dvd_of_dvd_mul_right ⟨t1.2.2, by linarith⟩)
      have hu_pos : 0 < t1.2.1 := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).1).1; omega
      have hv : t1.2.2 = t2.2.2 := by rw [← hu] at hcross; exact Nat.eq_of_mul_eq_mul_left hu_pos hcross.symm
      exact diagSet_unique_ab hUV2 hd1 hd2 hu hv
    have himg : T0.image slopeOf ⊆ pPoly.roots.toFinset := by
      intro s hs
      rcases mem_image.mp hs with ⟨t, ht, rfl⟩
      have hR0 : Rval t = 0 := (mem_filter.mp ht).2
      have hd := hT_sub_d (mem_filter.mp ht).1
      have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd).1).2).2).1
        exact_mod_cast (show 0 < t.2.2 by omega)
      have heval0 : pPoly.eval (slopeOf t) = 0 := by
        rw [hp_eval]; dsimp [slopeOf]
        have hR0R : (c4 : ℝ) * (t.2.1 : ℝ) ^ 3 + (c3 : ℝ) * (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) +
            (c2 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) ^ 2 + (c1 : ℝ) * (t.2.2 : ℝ) ^ 3 = 0 := by
          exact_mod_cast hR0
        field_simp [hv_pos.ne']
        linarith
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr heval0)
    calc
      T0.card = (T0.image slopeOf).card := (card_image_iff.mpr hinj).symm
      _ ≤ pPoly.roots.toFinset.card := card_le_card himg
      _ ≤ pPoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ pPoly.natDegree := Polynomial.card_roots' _
      _ ≤ 3 := hp_deg
  -- Cover T1 by Mpos
  have hcov : T1 ⊆ Mpos.biUnion fun R => T1.filter fun t => Rval t = R := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hRne := (mem_filter.mp ht).2
    have hmem := Rval_mem_Mset hh1 hdelta_ne (hT_sub_d htT) (heq t htT)
    rcases hmem with h0 | hdvd
    · exact False.elim (hRne h0)
    · have hR_in : Rval t ∈ Mpos := by
        rcases lt_or_gt_of_ne hRne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
      exact mem_biUnion.mpr ⟨Rval t, hR_in, mem_filter.mpr ⟨ht, rfl⟩⟩
  have hfib : ∀ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) ≤
      29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro R _
    set F := T1.filter fun t => Rval t = R
    by_cases hR0 : R = 0
    · have hFempty : F = ∅ := by
        ext t; simp only [F, mem_filter, notMem_empty, iff_false, not_and]
        intro ht1 hReq; exact (mem_filter.mp ht1).2 (hReq.trans hR0)
      rw [hFempty, card_empty, Nat.cast_zero]; positivity
    · have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2) F := by
        intro t1 ht1 t2 ht2 h2eq
        have hd1 := hT_sub_d (mem_filter.mp (mem_filter.mp ht1).1).1
        have hd2 := hT_sub_d (mem_filter.mp (mem_filter.mp ht2).1).1
        exact diagSet_unique_ab hUV2 hd1 hd2 (congrArg Prod.fst h2eq) (congrArg Prod.snd h2eq)
      set S := F.image (fun t => t.2)
      have hcard_eq : F.card = S.card := (card_image_iff.mpr hinj).symm
      have hS_bd : (S.card : ℝ) ≤ 29 + 180 * ((3 * (U : ℝ) / (M : ℝ)) * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
        apply card_noncube_cubic_sector hR0 hnoncube hU1 hV1 (by positivity : 0 < 3 * (U : ℝ) / (M : ℝ)) S
        intro uv huv
        rcases mem_image.mp huv with ⟨t, htF, rfl⟩
        have ht1 := (mem_filter.mp htF).1
        have hReq : Rval t = R := (mem_filter.mp htF).2
        have htp := hT_sub_p (mem_filter.mp ht1).1
        rcases mem_filter.mp htp with ⟨htd, hr_lo, hr_hi⟩
        rcases mem_product.mp (mem_product.mp (mem_filter.mp htd).1).2 with ⟨hu_m, hv_m⟩
        have hu_ico := mem_Ico.mp hu_m
        have hv_ico := mem_Ico.mp hv_m
        have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast (show 0 < t.2.2 by omega)
        have hv_hiR : (t.2.2 : ℝ) < 2 * (V : ℝ) := by exact_mod_cast hv_ico.2
        have hu_err : |(t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ)| ≤ 3 * (U : ℝ) / (M : ℝ) := by
          have h1 : 0 ≤ (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx := by linarith only [hr_lo]
          have h2 : (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx ≤ patchW U V M := by linarith only [hr_hi]
          have h3 : (t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ) =
              ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ) := by field_simp [hv_pos.ne']
          rw [h3, abs_of_nonneg (mul_nonneg h1 hv_pos.le)]
          calc
            ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ)
              ≤ patchW U V M * (2 * (V : ℝ)) := mul_le_mul h2 hv_hiR.le hv_pos.le hWI_pos.le
            _ = 3 * (U : ℝ) / (M : ℝ) := by dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
        exact ⟨hu_ico.1, hu_ico.2, hv_ico.1, hv_ico.2, hu_err, hReq⟩
      have h3pow : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 2 := by
        have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
      have hrew : ((3 * (U : ℝ) / (M : ℝ)) * (V : ℝ)) ^ ((1 : ℝ) / 3) =
          (3 : ℝ) ^ ((1 : ℝ) / 3) * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
        have : (3 * (U : ℝ) / (M : ℝ)) * (V : ℝ) = 3 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) := by ring
        rw [this, Real.mul_rpow (by norm_num) (by positivity)]
      rw [hcard_eq]
      rw [hrew] at hS_bd
      nlinarith [h3pow, hS_bd, show (0 : ℝ) ≤ ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
  have hT1_bd : (T1.card : ℝ) ≤ (2 * (Ndiv.divisors.card : ℝ)) *
      (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
    have h1 : (T1.card : ℝ) ≤ ∑ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    calc
      (T1.card : ℝ) ≤ ∑ _R ∈ Mpos, (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        h1.trans (sum_le_sum hfib)
      _ = (Mpos.card : ℝ) * (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Ndiv.divisors.card : ℝ)) * (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hMpos_card (by positivity)
  have hsplitR : (T.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hsplit
  have hT0R : (T0.card : ℝ) ≤ 3 := by exact_mod_cast hT0_card
  set Z : ℝ := ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)
  have hZnn : 0 ≤ Z := by positivity
  have hτnn : (0 : ℝ) ≤ (Ndiv.divisors.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hsplitR, hT0R, hT1_bd, hZnn, hτnn]

private lemma case3_cube_large_p_bound {X U V h M Q pN qN : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hpN1 : 1 ≤ pN) (hqN1 : 1 ≤ qN) (hcop_qpN : Nat.Coprime qN pN)
    (hQ_lt_p : Q < pN) (hUV2 : X ≤ (U * V) ^ 2)
    (hMUV : 20 * X ≤ M * (U * V))
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub_d : T ⊆ diagSet X U V h)
    {c1 c2 c3 c4 K1 K2 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0) (hK2_ne : K2 ≠ 0)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0)
    (hRval_cube : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
      K1 * (c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
        c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3) =
      K2 * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3)
    (hcase3_eqs : ∀ t ∈ T, (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ≠ 0 →
      let dN := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
      1 ≤ dN ∧ (dN : ℤ) = (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ∧
      t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) ∧
      t.1.2 * dN ^ 3 = h * qN ^ 2 * (2 * pN * t.2.1 - dN) ∧
      dN ≤ pN * t.2.1 ∧ U * pN < 6 * V * qN ∧ V * qN < 6 * U * pN ∧
      dN ∣ 2 * h * pN * qN) :
    (T.card : ℝ) ≤ 300 * (1 + 2 * ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ)) := by
  classical
  set Ndiv : ℕ := h * (c2 * c3 - c1 * c4).natAbs
  let Rval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
    c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
  let T0 := T.filter fun t => (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) = 0
  let T1 := T.filter fun t => (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ≠ 0
  have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  have hT0_le1 : T0.card ≤ 1 := by
    apply card_linear_uv_le_one (p := -(pN : ℤ)) (q := (qN : ℤ)) hUV2 T0 (Subset.trans (filter_subset _ _) hT_sub_d)
    · left; omega
    · intro t ht; linarith only [(mem_filter.mp ht).2]
  let Mpos : Finset ℤ := (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
  have hMpos_card : (Mpos.card : ℝ) ≤ 2 * (Ndiv.divisors.card : ℝ) := by
    have hnat : Mpos.card ≤ 2 * Ndiv.divisors.card := by
      calc
        Mpos.card ≤ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card +
            (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
        _ ≤ Ndiv.divisors.card + Ndiv.divisors.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * Ndiv.divisors.card := by ring
    exact_mod_cast hnat
  have hcov : T1 ⊆ Mpos.biUnion fun R => T1.filter fun t => Rval t = R := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hd_ne := (mem_filter.mp ht).2
    have hRne : Rval t ≠ 0 := by
      intro h0
      have hc := hRval_cube t
      change K1 * Rval t = K2 * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 at hc
      rw [h0, mul_zero] at hc
      have hcube0 : ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 = 0 :=
        (mul_eq_zero.mp hc.symm).resolve_left hK2_ne
      have hmul0 : ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) *
          (((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) *
          ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ))) = 0 := by
        linear_combination hcube0
      rcases mul_eq_zero.mp hmul0 with h1 | h1
      · exact hd_ne h1
      · rcases mul_eq_zero.mp h1 with h2 | h2 <;> exact hd_ne h2
    have hmem := Rval_mem_Mset hh1 hdelta_ne (hT_sub_d htT) (heq t htT)
    rcases hmem with h0 | hdvd
    · exact False.elim (hRne h0)
    · have hR_in : Rval t ∈ Mpos := by
        rcases lt_or_gt_of_ne hRne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
      exact mem_biUnion.mpr ⟨Rval t, hR_in, mem_filter.mpr ⟨ht, rfl⟩⟩
  have h4X_le : 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pN : ℝ) ^ 2) ≤ 2 := by
    have hU2Q2 : 2 * X ≤ U ^ 2 * pN ^ 2 := by
      have h1 : 2 * M * V * U ≤ 12 * Q ^ 2 * U ^ 2 := by
        have := Nat.mul_le_mul_right U (le_of_lt hQ_sq_gt)
        linarith only [this, show 12 * Q ^ 2 * U * U = 12 * Q ^ 2 * U ^ 2 by ring]
      have h2 : Q ^ 2 ≤ pN ^ 2 := Nat.pow_le_pow_left (le_of_lt hQ_lt_p) 2
      have h3 : 12 * Q ^ 2 * U ^ 2 ≤ 12 * pN ^ 2 * U ^ 2 :=
        Nat.mul_le_mul_right (U ^ 2) (Nat.mul_le_mul_left 12 h2)
      have h4 : 40 * X ≤ 12 * (U ^ 2 * pN ^ 2) := by
        linarith only [hMUV, h1, h3, show 2 * M * V * U = 2 * (M * (U * V)) by ring,
          show 12 * pN ^ 2 * U ^ 2 = 12 * (U ^ 2 * pN ^ 2) by ring]
      omega
    have hU2p2_pos : (0 : ℝ) < (U : ℝ) ^ 2 * (pN : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hU2p2_pos]
    have hR : 2 * (X : ℝ) ≤ (U : ℝ) ^ 2 * (pN : ℝ) ^ 2 := by exact_mod_cast hU2Q2
    linarith
  have hfib : ∀ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) ≤ 3 := by
    intro R _
    set F := T1.filter fun t => Rval t = R
    by_cases hFne : F.Nonempty
    · obtain ⟨t0, ht0⟩ := hFne
      have ht0_1 := (mem_filter.mp ht0).1
      have ht0_T := (mem_filter.mp ht0_1).1
      have ht0_dne := (mem_filter.mp ht0_1).2
      have ht0_Req : Rval t0 = R := (mem_filter.mp ht0).2
      rcases hcase3_eqs t0 ht0_T ht0_dne with ⟨hdN1, hdN_eq, _, _, _, hq_lo_N, _, _⟩
      set d0 := ((qN : ℤ) * (t0.2.2 : ℤ) - (pN : ℤ) * (t0.2.1 : ℤ)).toNat
      have hF_bd : (F.card : ℝ) ≤ 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pN : ℝ) ^ 2) := by
        apply case3_fixed_pqd_card hX1 hU1 hV1 hh1 hpN1 hqN1 hdN1 hcop_qpN hUV2 hq_lo_N F
          (fun t ht => hT_sub_d (mem_filter.mp (mem_filter.mp ht).1).1)
        intro t ht
        have ht1 := (mem_filter.mp ht).1
        have htT := (mem_filter.mp ht1).1
        have htdne := (mem_filter.mp ht1).2
        have htReq : Rval t = R := (mem_filter.mp ht).2
        rcases hcase3_eqs t htT htdne with ⟨_, hd_eq', ha', hb', hle', _, _, _⟩
        set d' := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
        have hd_eq_d0 : d' = d0 := by
          have hc1 : K1 * Rval t = K2 * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 := hRval_cube t
          have hc0 : K1 * Rval t0 = K2 * ((qN : ℤ) * (t0.2.2 : ℤ) - (pN : ℤ) * (t0.2.1 : ℤ)) ^ 3 := hRval_cube t0
          rw [htReq] at hc1; rw [ht0_Req] at hc0
          have hcube_eq : ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 =
              ((qN : ℤ) * (t0.2.2 : ℤ) - (pN : ℤ) * (t0.2.1 : ℤ)) ^ 3 :=
            mul_left_cancel₀ hK2_ne (hc1.symm.trans hc0)
          rw [← hd_eq', ← hdN_eq] at hcube_eq
          have hnat : d' ^ 3 = d0 ^ 3 := by exact_mod_cast hcube_eq
          exact (Nat.pow_left_inj (by norm_num : 3 ≠ 0)).mp hnat
        rw [← hd_eq_d0]
        exact ⟨hd_eq', ha', hb', hle'⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      rw [hFne, card_empty, Nat.cast_zero]; norm_num
  have hT1_bd : (T1.card : ℝ) ≤ 6 * (Ndiv.divisors.card : ℝ) := by
    have h1 : (T1.card : ℝ) ≤ ∑ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    calc
      (T1.card : ℝ) ≤ ∑ _R ∈ Mpos, (3 : ℝ) := h1.trans (sum_le_sum hfib)
      _ = (Mpos.card : ℝ) * 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Ndiv.divisors.card : ℝ)) * 3 := mul_le_mul_of_nonneg_right hMpos_card (by norm_num)
      _ = 6 * (Ndiv.divisors.card : ℝ) := by ring
  have hsplitR : (T.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hsplit
  have hT0R : (T0.card : ℝ) ≤ 1 := by exact_mod_cast hT0_le1
  have hτnn : (0 : ℝ) ≤ (Ndiv.divisors.card : ℝ) := Nat.cast_nonneg _
  linarith

private lemma case3_cube_patch_bound {X U V h M Q : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hUV2 : X ≤ (U * V) ^ 2) (hU8h : 8 * h ≤ U ^ 2)
    (hMUV : 20 * X ≤ M * (U * V))
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT_other : ∀ t ∈ T, t ∈ diagSet X U V h ∧ ¬ isCase3 U V h Q t)
    {c1 c2 c3 c4 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    (hcube1 : 3 * c4 * c2 = c3 ^ 2) (hcube2 : 9 * c4 * c1 = c3 * c2) (hcube3 : 3 * c3 * c1 = c2 ^ 2)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    (T.card : ℝ) ≤ 300 * (1 + 2 * ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ)) := by
  classical
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (hT_other t ht).1
  have hc4_ne : c4 ≠ 0 := by
    intro h0; rw [h0] at hcube1 hcube2
    have hc3 : c3 = 0 := by nlinarith
    rw [hc3] at hcube3
    have hc2 : c2 = 0 := by nlinarith
    exact hdelta_ne (by rw [h0, hc3, hc2]; ring)
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0] at hcube2
    have hc1 : c1 = 0 := (mul_eq_zero.mp (show (9 * c4) * c1 = 0 by linarith)).resolve_left (by omega)
    exact hdelta_ne (by rw [h0, hc1]; ring)
  by_cases hsamesign : 0 < (3 * c4) * c3
  · -- Same sign: all c1, c2, c3, c4 have the same strict sign, so T = empty
    have hTempty : T = ∅ := by
      ext t; simp only [notMem_empty, iff_false]
      intro ht
      have hlin := heq t ht
      have htd := hT_sub_d ht
      rcases mem_product.mp (mem_filter.mp htd).1 with ⟨hab, huv⟩
      have ha : (0 : ℤ) < (t.1.1 : ℤ) := by have := (mem_Icc.mp (mem_product.mp hab).1).1; omega
      have hb : (0 : ℤ) < (t.1.2 : ℤ) := by have := (mem_Icc.mp (mem_product.mp hab).2).1; omega
      have hu : (0 : ℤ) < (t.2.1 : ℤ) := by have := (mem_Ico.mp (mem_product.mp huv).1).1; omega
      have hv : (0 : ℤ) < (t.2.2 : ℤ) := by have := (mem_Ico.mp (mem_product.mp huv).2).1; omega
      have hc2_ne : c2 ≠ 0 := by intro h0; rw [h0] at hcube1; exact hc3_ne (by nlinarith)
      rcases lt_or_gt_of_ne hc4_ne with hc4neg | hc4pos
      · have hc3neg : c3 < 0 := by nlinarith only [hsamesign, hc4neg]
        have hc2neg : c2 < 0 := by nlinarith only [hcube1, hc4neg, sq_pos_of_ne_zero hc3_ne]
        have hc1neg : c1 < 0 := by nlinarith only [hcube3, hc3neg, sq_pos_of_ne_zero hc2_ne]
        have h1 : c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc1neg (mul_pos ha hv)
        have h2 : c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc2neg (mul_pos ha hu)
        have h3 : c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc3neg (mul_pos hb hv)
        have h4 : c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc4neg (mul_pos hb hu)
        linarith only [hlin, h1, h2, h3, h4]
      · have hc3pos : 0 < c3 := by nlinarith only [hsamesign, hc4pos]
        have hc2pos : 0 < c2 := by nlinarith only [hcube1, hc4pos, sq_pos_of_ne_zero hc3_ne]
        have hc1pos : 0 < c1 := by nlinarith only [hcube3, hc3pos, sq_pos_of_ne_zero hc2_ne]
        have h1 : 0 < c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) := mul_pos hc1pos (mul_pos ha hv)
        have h2 : 0 < c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) := mul_pos hc2pos (mul_pos ha hu)
        have h3 : 0 < c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) := mul_pos hc3pos (mul_pos hb hv)
        have h4 : 0 < c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) := mul_pos hc4pos (mul_pos hb hu)
        linarith only [hlin, h1, h2, h3, h4]
    rw [hTempty, card_empty, Nat.cast_zero]; positivity
  · have hoppsign : (3 * c4) * c3 < 0 := by
      have hne : (3 * c4) * c3 ≠ 0 := mul_ne_zero (by omega) hc3_ne
      omega
    set g : ℕ := Nat.gcd (3 * c4).natAbs c3.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hc3_ne)
    set pN : ℕ := (3 * c4).natAbs / g
    set qN : ℕ := c3.natAbs / g
    have hpN1 : 1 ≤ pN := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) (Nat.gcd_dvd_left _ _)) hg_pos
    have hqN1 : 1 ≤ qN := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hc3_ne) (Nat.gcd_dvd_right _ _)) hg_pos
    have hcop_qpN : Nat.Coprime qN pN := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hgp : g * pN = (3 * c4).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgq : g * qN = c3.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    let s4 : ℤ := if 0 < c4 then 1 else -1
    have hs4_sq : s4 ^ 2 = 1 := by dsimp [s4]; split_ifs <;> norm_num
    have hs4_ne : s4 ≠ 0 := by dsimp [s4]; split_ifs <;> norm_num
    have h3c4_eq : 3 * c4 = s4 * (g : ℤ) * (pN : ℤ) := by
      have h1 : (g : ℤ) * (pN : ℤ) = ((3 * c4).natAbs : ℤ) := by exact_mod_cast hgp
      dsimp [s4]; split_ifs with hc
      · rw [one_mul, h1]; omega
      · rw [neg_one_mul, neg_mul, h1]; omega
    have hc3_eq : c3 = -s4 * (g : ℤ) * (qN : ℤ) := by
      have h1 : (g : ℤ) * (qN : ℤ) = (c3.natAbs : ℤ) := by exact_mod_cast hgq
      dsimp [s4]; split_ifs with hc
      · have : c3 < 0 := by nlinarith only [hoppsign, hc]
        rw [neg_one_mul, neg_mul, h1]; omega
      · have : 0 < c3 := by nlinarith only [hoppsign, hc, hc4_ne]
        rw [neg_neg, one_mul, h1]; omega
    have hcoeff4 : 27 * c4 ^ 2 * c4 = s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 3 := by
      calc 27 * c4 ^ 2 * c4 = (3 * c4) ^ 3 := by ring
        _ = (s4 * (g : ℤ) * (pN : ℤ)) ^ 3 := by rw [h3c4_eq]
        _ = s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 3 := by ring
        _ = s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 3 := by rw [hs4_sq]; ring
    have hcoeff3 : 27 * c4 ^ 2 * c3 = -3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 2 * (qN : ℤ) := by
      calc 27 * c4 ^ 2 * c3 = 3 * (3 * c4) ^ 2 * c3 := by ring
        _ = 3 * (s4 * (g : ℤ) * (pN : ℤ)) ^ 2 * (-s4 * (g : ℤ) * (qN : ℤ)) := by rw [h3c4_eq, hc3_eq]
        _ = -3 * s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 2 * (qN : ℤ) := by ring
        _ = -3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 2 * (qN : ℤ) := by rw [hs4_sq]; ring
    have hcoeff2 : 27 * c4 ^ 2 * c2 = 3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) * (qN : ℤ) ^ 2 := by
      calc 27 * c4 ^ 2 * c2 = 3 * (3 * c4) * (3 * c4 * c2) := by ring
        _ = 3 * (3 * c4) * c3 ^ 2 := by rw [hcube1]
        _ = 3 * (s4 * (g : ℤ) * (pN : ℤ)) * (-s4 * (g : ℤ) * (qN : ℤ)) ^ 2 := by rw [h3c4_eq, hc3_eq]
        _ = 3 * s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) * (qN : ℤ) ^ 2 := by ring
        _ = 3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) * (qN : ℤ) ^ 2 := by rw [hs4_sq]; ring
    have hcoeff1 : 27 * c4 ^ 2 * c1 = -s4 * (g : ℤ) ^ 3 * (qN : ℤ) ^ 3 := by
      calc 27 * c4 ^ 2 * c1 = 3 * c4 * (9 * c4 * c1) := by ring
        _ = 3 * c4 * (c3 * c2) := by rw [hcube2]
        _ = c3 * (3 * c4 * c2) := by ring
        _ = c3 * c3 ^ 2 := by rw [hcube1]
        _ = (-s4 * (g : ℤ) * (qN : ℤ)) ^ 3 := by rw [hc3_eq]; ring
        _ = -s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (qN : ℤ) ^ 3 := by ring
        _ = -s4 * (g : ℤ) ^ 3 * (qN : ℤ) ^ 3 := by rw [hs4_sq]; ring
    have hlin0_all : ∀ t ∈ T, (qN : ℤ) ^ 3 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) -
        3 * (pN : ℤ) * (qN : ℤ) ^ 2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
        3 * (pN : ℤ) ^ 2 * (qN : ℤ) * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) -
        (pN : ℤ) ^ 3 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0 := by
      intro t ht
      have h0 := heq t ht
      have hfac : (-s4 * (g : ℤ) ^ 3) * ((qN : ℤ) ^ 3 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) -
          3 * (pN : ℤ) * (qN : ℤ) ^ 2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
          3 * (pN : ℤ) ^ 2 * (qN : ℤ) * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) -
          (pN : ℤ) ^ 3 * ((t.1.2 : ℤ) * (t.2.1 : ℤ))) = 0 := by
        linear_combination 27 * c4 ^ 2 * h0 - ((t.1.1 : ℤ) * (t.2.2 : ℤ)) * hcoeff1
          - ((t.1.1 : ℤ) * (t.2.1 : ℤ)) * hcoeff2 - ((t.1.2 : ℤ) * (t.2.2 : ℤ)) * hcoeff3
          - ((t.1.2 : ℤ) * (t.2.1 : ℤ)) * hcoeff4
      have hne_fac : -s4 * (g : ℤ) ^ 3 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs4_ne) (pow_ne_zero 3 (by omega))
      exact (mul_eq_zero.mp hfac).resolve_left hne_fac
    -- Helper: for any t in T with qN * v - pN * u != 0, extract case3 equations
    have hcase3_eqs : ∀ t ∈ T, (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ≠ 0 →
        let dN := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
        1 ≤ dN ∧ (dN : ℤ) = (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ∧
        t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) ∧
        t.1.2 * dN ^ 3 = h * qN ^ 2 * (2 * pN * t.2.1 - dN) ∧
        dN ≤ pN * t.2.1 ∧ U * pN < 6 * V * qN ∧ V * qN < 6 * U * pN ∧
        dN ∣ 2 * h * pN * qN := by
      intro t ht hd_ne
      have htd := hT_sub_d ht
      rcases mem_filter.mp htd with ⟨hm, hcop_uv, heq_quad⟩
      rcases mem_product.mp hm with ⟨hab, huv⟩
      have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp hab).1).1
      have hb_pos : 1 ≤ t.1.2 := (mem_Icc.mp (mem_product.mp hab).2).1
      have hu_lo : U ≤ t.2.1 := (mem_Ico.mp (mem_product.mp huv).1).1
      have hu_hi : t.2.1 < 2 * U := (mem_Ico.mp (mem_product.mp huv).1).2
      have hv_lo : V ≤ t.2.2 := (mem_Ico.mp (mem_product.mp huv).2).1
      have hv_hi : t.2.2 < 2 * V := (mem_Ico.mp (mem_product.mp huv).2).2
      have hquadZ : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 - (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 = (h : ℤ) := by
        have : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 = (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast heq_quad
        linarith only [this]
      have hlin0 := hlin0_all t ht
      have heq_a : (t.1.1 : ℤ) * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 =
          (h : ℤ) * (pN : ℤ) ^ 2 * (3 * (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) := by
        linear_combination ((pN : ℤ) ^ 2 * (3 * (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ))) * hquadZ
          + (t.2.2 : ℤ) ^ 2 * hlin0
      have heq_b : (t.1.2 : ℤ) * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 =
          (h : ℤ) * (qN : ℤ) ^ 2 * (3 * (pN : ℤ) * (t.2.1 : ℤ) - (qN : ℤ) * (t.2.2 : ℤ)) := by
        linear_combination ((qN : ℤ) ^ 2 * (3 * (pN : ℤ) * (t.2.1 : ℤ) - (qN : ℤ) * (t.2.2 : ℤ))) * hquadZ
          + (t.2.1 : ℤ) ^ 2 * hlin0
      have h8hu : 8 * h ≤ t.2.1 ^ 2 := le_trans hU8h (Nat.pow_le_pow_left hu_lo 2)
      obtain ⟨_, hd_pos, hlow, hhigh, hd_le_pu⟩ :=
        case3_pos_and_bounds ha_pos hb_pos (by omega) (by omega) hh1 (by exact_mod_cast hpN1) h8hu hd_ne heq_a heq_b
      set dN : ℕ := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
      have hdN_eq : (dN : ℤ) = (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) := Int.toNat_of_nonneg (by omega)
      have hdN1 : 1 ≤ dN := by omega
      have heq_aN : t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) := by
        have hZ : (t.1.1 : ℤ) * (dN : ℤ) ^ 3 = (h : ℤ) * (pN : ℤ) ^ 2 * (2 * (qN : ℤ) * (t.2.2 : ℤ) + (dN : ℤ)) := by
          rw [hdN_eq]; linarith only [heq_a]
        exact_mod_cast hZ
      have hdN_le : dN ≤ pN * t.2.1 := by
        have : (dN : ℤ) ≤ (pN : ℤ) * (t.2.1 : ℤ) := by rw [hdN_eq]; exact hd_le_pu
        exact_mod_cast this
      have hle2 : dN ≤ 2 * pN * t.2.1 :=
        calc dN ≤ pN * t.2.1 := hdN_le
        _ ≤ 2 * (pN * t.2.1) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * pN * t.2.1 := by ring
      have heq_bN : t.1.2 * dN ^ 3 = h * qN ^ 2 * (2 * pN * t.2.1 - dN) := by
        have hZ : (t.1.2 : ℤ) * (dN : ℤ) ^ 3 =
            (h : ℤ) * (qN : ℤ) ^ 2 * ((2 * pN * t.2.1 - dN : ℕ) : ℤ) := by
          have hsub : ((2 * pN * t.2.1 - dN : ℕ) : ℤ) = 2 * (pN : ℤ) * (t.2.1 : ℤ) - (dN : ℤ) := by
            rw [Nat.cast_sub hle2]; push_cast; ring
          rw [hsub, hdN_eq]; linarith only [heq_b]
        exact_mod_cast hZ
      have hd_dvd := case3_dvd_2hpq ha_pos hb_pos hh1 hpN1 hqN1 hdN1 hcop_uv hcop_qpN hdN_eq heq_aN heq_bN hle2
      have hq_lo_N : U * pN < 6 * V * qN := by
        have h1 : (pN : ℤ) * (U : ℤ) ≤ (pN : ℤ) * (t.2.1 : ℤ) := by exact_mod_cast Nat.mul_le_mul_left pN hu_lo
        have h2 : (qN : ℤ) * (t.2.2 : ℤ) ≤ (qN : ℤ) * (2 * (V : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left qN (le_of_lt hv_hi)
        have h4 : (U : ℤ) * (pN : ℤ) < 6 * (V : ℤ) * (qN : ℤ) := by
          linarith only [h1, h2, hlow, show (U : ℤ) * (pN : ℤ) = (pN : ℤ) * (U : ℤ) by ring,
            show 3 * ((qN : ℤ) * (2 * (V : ℤ))) = 6 * (V : ℤ) * (qN : ℤ) by ring]
        exact_mod_cast h4
      have hq_hi_N : V * qN < 6 * U * pN := by
        have h1 : (qN : ℤ) * (V : ℤ) ≤ (qN : ℤ) * (t.2.2 : ℤ) := by exact_mod_cast Nat.mul_le_mul_left qN hv_lo
        have h2 : (pN : ℤ) * (t.2.1 : ℤ) ≤ (pN : ℤ) * (2 * (U : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left pN (le_of_lt hu_hi)
        have h4 : (V : ℤ) * (qN : ℤ) < 6 * (U : ℤ) * (pN : ℤ) := by
          linarith only [h1, h2, hhigh, show (V : ℤ) * (qN : ℤ) = (qN : ℤ) * (V : ℤ) by ring,
            show 3 * ((pN : ℤ) * (2 * (U : ℤ))) = 6 * (U : ℤ) * (pN : ℤ) by ring]
        exact_mod_cast h4
      exact ⟨hdN1, hdN_eq, heq_aN, heq_bN, hdN_le, hq_lo_N, hq_hi_N, hd_dvd⟩
    by_cases hpQ : pN ≤ Q
    · -- Subcase 3a: pN <= Q -> contradicts ¬ isCase3 unless qN*v - pN*u = 0
      have hd0_all : ∀ t ∈ T, (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) = 0 := by
        intro t ht
        by_contra hd_ne
        rcases hcase3_eqs t ht hd_ne with ⟨hdN1, hdN_eq, heq_aN, heq_bN, hdN_le, hq_lo_N, hq_hi_N, hd_dvd⟩
        apply (hT_other t ht).2
        have hq_le_box : qN ≤ 6 * U * Q / V + 1 := by
          have hmul : 6 * U * pN ≤ 6 * U * Q := Nat.mul_le_mul_left (6 * U) hpQ
          have hltQ : V * qN < 6 * U * Q := lt_of_lt_of_le hq_hi_N hmul
          have hdiv_le : qN ≤ (6 * U * Q) / V :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hltQ, show qN * V = V * qN by ring])
          omega
        have hpq_mem : (pN, qN) ∈ PQset U V Q := by
          dsimp [PQset]
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hpN1, hpQ⟩, mem_Icc.mpr ⟨hqN1, hq_le_box⟩⟩,
            hcop_qpN, hq_lo_N, hq_hi_N⟩
        have h2ne : 2 * h * pN * qN ≠ 0 := Nat.ne_of_gt (by positivity)
        exact ⟨(pN, qN), hpq_mem, _, Nat.mem_divisors.mpr ⟨hd_dvd, h2ne⟩, hdN_eq, heq_aN, heq_bN, hdN_le⟩
      have hT_le1 : T.card ≤ 1 := by
        apply card_linear_uv_le_one (p := -(pN : ℤ)) (q := (qN : ℤ)) hUV2 T hT_sub_d
        · left; omega
        · intro t ht; linarith only [hd0_all t ht]
      have h1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT_le1
      have hnn : (0 : ℝ) ≤ ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ) := Nat.cast_nonneg _
      linarith
    · have hQ_lt_p : Q < pN := Nat.lt_of_not_ge hpQ
      have hK2_ne : -s4 * (g : ℤ) ^ 3 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs4_ne) (pow_ne_zero 3 (by omega))
      have hRval_cube : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
          (27 * c4 ^ 2) * (c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
            c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3) =
          (-s4 * (g : ℤ) ^ 3) * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 := by
        intro t
        linear_combination (t.2.1 : ℤ) ^ 3 * hcoeff4 + ((t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ)) * hcoeff3
          + ((t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2) * hcoeff2 + (t.2.2 : ℤ) ^ 3 * hcoeff1
      exact case3_cube_large_p_bound hX1 hU1 hV1 hh1 hpN1 hqN1 hcop_qpN hQ_lt_p hUV2
        hMUV hQ_sq_gt T hT_sub_d hdelta_ne hK2_ne heq hRval_cube hcase3_eqs


/-! Section 7: Quartic Jarnik O((UV/M)^(1/3)) bound for non-fourth-power binary quartics -/

private lemma card_non4th_quartic_bucket {d1 d2 d3 d4 d5 R0 : ℤ} (hR0 : 0 < R0)
    {U V : ℕ} (hV : 1 ≤ V) {t0 A : ℝ} (hA : 0 < A)
    (pPoly p'Poly qPoly r2Poly : Polynomial ℝ)
    (hp_eval : ∀ s : ℝ, pPoly.eval s =
      (d5 : ℝ) * s ^ 4 + (d4 : ℝ) * s ^ 3 + (d3 : ℝ) * s ^ 2 + (d2 : ℝ) * s + (d1 : ℝ))
    (hp'_eval : ∀ s : ℝ, p'Poly.eval s =
      4 * (d5 : ℝ) * s ^ 3 + 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ))
    (hq_eval : ∀ s : ℝ, qPoly.eval s =
      (8 * (d3 : ℝ) * (d5 : ℝ) - 3 * (d4 : ℝ) ^ 2) * s ^ 4 +
      4 * (6 * (d2 : ℝ) * (d5 : ℝ) - (d3 : ℝ) * (d4 : ℝ)) * s ^ 3 +
      2 * (24 * (d1 : ℝ) * (d5 : ℝ) + 3 * (d2 : ℝ) * (d4 : ℝ) - 2 * (d3 : ℝ) ^ 2) * s ^ 2 +
      4 * (6 * (d1 : ℝ) * (d4 : ℝ) - (d2 : ℝ) * (d3 : ℝ)) * s +
      (8 * (d1 : ℝ) * (d3 : ℝ) - 3 * (d2 : ℝ) ^ 2))
    (hr2_eval : ∀ s : ℝ, r2Poly.eval s = 4 * pPoly.eval s + (t0 - s) * p'Poly.eval s)
    (_hp_ne0 : pPoly ≠ 0) (_hp'_ne0 : p'Poly ≠ 0) (_hq_ne0 : qPoly ≠ 0)
    (Sj : Finset (ℕ × ℕ))
    (hSj : ∀ uv ∈ Sj, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
      |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
      d5 * (uv.1 : ℤ) ^ 4 + d4 * (uv.1 : ℤ) ^ 3 * (uv.2 : ℤ) +
      d3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) ^ 2 + d2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 3 +
      d1 * (uv.2 : ℤ) ^ 4 = R0)
    (hslope_inj : Set.InjOn (fun uv : ℕ × ℕ => (uv.1 : ℝ) / (uv.2 : ℝ)) Sj)
    (hno_bad_I : ∀ uv1 ∈ Sj, ∀ uv2 ∈ Sj,
      (uv1.1 : ℝ) / (uv1.2 : ℝ) < (uv2.1 : ℝ) / (uv2.2 : ℝ) →
      ∀ s ∈ Set.Icc ((uv1.1 : ℝ) / (uv1.2 : ℝ)) ((uv2.1 : ℝ) / (uv2.2 : ℝ)),
        pPoly.eval s ≠ 0 ∧ p'Poly.eval s ≠ 0 ∧ qPoly.eval s ≠ 0 ∧
        (r2Poly ≠ 0 → r2Poly.eval s ≠ 0)) :
    (Sj.card : ℝ) ≤ 2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  by_cases hSj_small : Sj.card ≤ 1
  · have h1 : (Sj.card : ℝ) ≤ 1 := by exact_mod_cast hSj_small
    have h2 : (0 : ℝ) ≤ 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  · let slopeOf (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ) / (uv.2 : ℝ)
    let sSet : Finset ℝ := Sj.image slopeOf
    have hsSet_card : sSet.card = Sj.card := card_image_iff.mpr hslope_inj
    let ord := sSet.orderEmbOfFin hsSet_card
    have hord_mem : ∀ i : Fin Sj.card, ord i ∈ sSet := fun i => Finset.orderEmbOfFin_mem sSet hsSet_card i
    have hord_mono : StrictMono ord := ord.strictMono
    have hex_uv : ∀ i : Fin Sj.card, ∃ uv ∈ Sj, slopeOf uv = ord i := by
      intro i
      rcases mem_image.mp (hord_mem i) with ⟨uv, huv, heq⟩
      exact ⟨uv, huv, heq⟩
    choose pt hpt_mem hpt_slope using hex_uv
    let i0 : Fin Sj.card := ⟨0, by omega⟩
    let ilast : Fin Sj.card := ⟨Sj.card - 1, by omega⟩
    have hi0_lt : i0 < ilast := by dsimp [i0, ilast]; exact Fin.mk_lt_mk.mpr (by omega)
    have hI_nobad : ∀ s ∈ Set.Icc (ord i0) (ord ilast),
        pPoly.eval s ≠ 0 ∧ p'Poly.eval s ≠ 0 ∧ qPoly.eval s ≠ 0 ∧
        (r2Poly ≠ 0 → r2Poly.eval s ≠ 0) := by
      intro s hs
      have h1 := hno_bad_I (pt i0) (hpt_mem i0) (pt ilast) (hpt_mem ilast)
      rw [show (pt i0).1 / ((pt i0).2 : ℝ) = ord i0 from hpt_slope i0,
          show (pt ilast).1 / ((pt ilast).2 : ℝ) = ord ilast from hpt_slope ilast] at h1
      exact h1 (hord_mono hi0_lt) s hs
    have hp_val_eq : ∀ i : Fin Sj.card, ((pt i).2 : ℝ) ^ 4 * pPoly.eval (ord i) = (R0 : ℝ) := by
      intro i
      rcases hSj (pt i) (hpt_mem i) with ⟨_, _, hvlo, _, _, heq⟩
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by exact_mod_cast (show 0 < (pt i).2 by omega)
      have heqR : (d5 : ℝ) * ((pt i).1 : ℝ) ^ 4 + (d4 : ℝ) * ((pt i).1 : ℝ) ^ 3 * ((pt i).2 : ℝ) +
          (d3 : ℝ) * ((pt i).1 : ℝ) ^ 2 * ((pt i).2 : ℝ) ^ 2 +
          (d2 : ℝ) * ((pt i).1 : ℝ) * ((pt i).2 : ℝ) ^ 3 +
          (d1 : ℝ) * ((pt i).2 : ℝ) ^ 4 = (R0 : ℝ) := by
        exact_mod_cast heq
      rw [← hpt_slope i, hp_eval]
      dsimp [slopeOf]
      field_simp [hvpos.ne']
      linarith
    have hconst_sign : ∀ (P : Polynomial ℝ), (∀ s ∈ Set.Icc (ord i0) (ord ilast), P.eval s ≠ 0) →
        (∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < P.eval s) ∨
        (∀ s ∈ Set.Icc (ord i0) (ord ilast), P.eval s < 0) := by
      intro P hneP
      rcases lt_or_gt_of_ne (hneP (ord i0) ⟨le_rfl, (hord_mono hi0_lt).le⟩) with hneg | hpos
      · right; intro s hs; by_contra hge; push Not at hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hs.1 P.continuous.continuousOn ⟨hneg.le, hge⟩
        exact hneP c ⟨hc.1, le_trans hc.2 hs.2⟩ hce
      · left; intro s hs; by_contra hle; push Not at hle
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hs.1 P.continuous.continuousOn ⟨hle, hpos.le⟩
        exact hneP c ⟨hc.1, le_trans hc.2 hs.2⟩ hce
    have hp_pos_I : ∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < pPoly.eval s := by
      have hp0_pos : 0 < pPoly.eval (ord i0) := by
        have h1 := hp_val_eq i0
        have hvpos : (0 : ℝ) < ((pt i0).2 : ℝ) := by
          have := (hSj (pt i0) (hpt_mem i0)).2.2.1; exact_mod_cast (show 0 < (pt i0).2 by omega)
        nlinarith [pow_pos hvpos 4]
      rcases hconst_sign pPoly (fun s hs => (hI_nobad s hs).1) with hpos | hneg
      · exact hpos
      · linarith [hneg (ord i0) ⟨le_rfl, (hord_mono hi0_lt).le⟩]
    let vFun (s : ℝ) : ℝ := (R0 : ℝ) ^ ((1 : ℝ) / 4) * (pPoly.eval s) ^ (-(1 : ℝ) / 4)
    let uFun (s : ℝ) : ℝ := s * vFun s
    let wFun (s : ℝ) : ℝ := uFun s - t0 * vFun s
    let vDeriv (s : ℝ) : ℝ := -(vFun s / (4 * pPoly.eval s)) * p'Poly.eval s
    let uDeriv (s : ℝ) : ℝ := vFun s / (4 * pPoly.eval s) * (4 * pPoly.eval s - s * p'Poly.eval s)
    let wDeriv (s : ℝ) : ℝ := vFun s / (4 * pPoly.eval s) * r2Poly.eval s
    let mFun (s : ℝ) : ℝ := s - 4 * pPoly.eval s / p'Poly.eval s
    let mDeriv (s : ℝ) : ℝ := qPoly.eval s / (p'Poly.eval s) ^ 2
    have hp_hasDeriv : ∀ s : ℝ, HasDerivAt (fun t => pPoly.eval t) (p'Poly.eval s) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => (d5 : ℝ) * t ^ 4 + (d4 : ℝ) * t ^ 3 + (d3 : ℝ) * t ^ 2 + (d2 : ℝ) * t + (d1 : ℝ))
          (4 * (d5 : ℝ) * s ^ 3 + 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ)) s := by
        have ha := ((hasDerivAt_pow 4 s).const_mul (d5 : ℝ))
        have hb := ((hasDerivAt_pow 3 s).const_mul (d4 : ℝ))
        have hc := ((hasDerivAt_pow 2 s).const_mul (d3 : ℝ))
        have hd := ((hasDerivAt_id s).const_mul (d2 : ℝ))
        have he := hasDerivAt_const s (d1 : ℝ)
        exact ((((ha.add hb).add hc).add hd).add he).congr_deriv (by ring)
      have hfun : (fun t => pPoly.eval t) =
          (fun t : ℝ => (d5 : ℝ) * t ^ 4 + (d4 : ℝ) * t ^ 3 + (d3 : ℝ) * t ^ 2 + (d2 : ℝ) * t + (d1 : ℝ)) := by
        ext t; exact hp_eval t
      rw [hfun, hp'_eval]; exact h1
    have hp'_hasDeriv : ∀ s : ℝ, HasDerivAt (fun t => p'Poly.eval t)
        (12 * (d5 : ℝ) * s ^ 2 + 6 * (d4 : ℝ) * s + 2 * (d3 : ℝ)) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => 4 * (d5 : ℝ) * t ^ 3 + 3 * (d4 : ℝ) * t ^ 2 + 2 * (d3 : ℝ) * t + (d2 : ℝ))
          (12 * (d5 : ℝ) * s ^ 2 + 6 * (d4 : ℝ) * s + 2 * (d3 : ℝ)) s := by
        have ha := ((hasDerivAt_pow 3 s).const_mul (4 * (d5 : ℝ)))
        have hb := ((hasDerivAt_pow 2 s).const_mul (3 * (d4 : ℝ)))
        have hc := ((hasDerivAt_id s).const_mul (2 * (d3 : ℝ)))
        have hd := hasDerivAt_const s (d2 : ℝ)
        exact (((ha.add hb).add hc).add hd).congr_deriv (by ring)
      have hfun : (fun t => p'Poly.eval t) =
          (fun t : ℝ => 4 * (d5 : ℝ) * t ^ 3 + 3 * (d4 : ℝ) * t ^ 2 + 2 * (d3 : ℝ) * t + (d2 : ℝ)) := by
        ext t; exact hp'_eval t
      rw [hfun]; exact h1
    have hv_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt vFun (vDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hpow := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (Or.inl hp_pos.ne')).comp s (hp_hasDeriv s)
      have hmul := hpow.const_mul ((R0 : ℝ) ^ ((1 : ℝ) / 4))
      refine hmul.congr_deriv ?_
      dsimp [vDeriv, vFun]
      have hrpow : (pPoly.eval s) ^ (-(1 : ℝ) / 4 - 1) = (pPoly.eval s) ^ (-(1 : ℝ) / 4) / pPoly.eval s := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
      rw [hrpow]
      field_simp [hp_pos.ne']
    have hu_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt uFun (uDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hmul := (hasDerivAt_id s).mul (hv_hasDeriv s hs)
      refine hmul.congr_deriv ?_
      dsimp [uDeriv, vDeriv]
      field_simp [hp_pos.ne']; ring
    have hw_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt wFun (wDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hsub := (hu_hasDeriv s hs).sub ((hv_hasDeriv s hs).const_mul t0)
      refine hsub.congr_deriv ?_
      dsimp [wDeriv, uDeriv, vDeriv]
      rw [hr2_eval]; field_simp [hp_pos.ne']; ring
    have hm_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt mFun (mDeriv s) s := by
      intro s hs
      have hp'_ne := (hI_nobad s hs).2.1
      have hq := ((hp_hasDeriv s).const_mul 4).div (hp'_hasDeriv s) hp'_ne
      have hsub := (hasDerivAt_id s).sub hq
      refine hsub.congr_deriv ?_
      dsimp [mDeriv]
      field_simp [hp'_ne]
      rw [hp_eval, hp'_eval, hq_eval]
      ring
    have hpt_v : ∀ i : Fin Sj.card, vFun (ord i) = ((pt i).2 : ℝ) := by
      intro i
      have h1 := hp_val_eq i
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by
        have := (hSj (pt i) (hpt_mem i)).2.2.1; exact_mod_cast (show 0 < (pt i).2 by omega)
      have hpp : 0 < pPoly.eval (ord i) := by nlinarith [pow_pos hvpos 4]
      have h4 : (vFun (ord i)) ^ 4 = ((pt i).2 : ℝ) ^ 4 := by
        dsimp [vFun]
        rw [mul_pow, ← Real.rpow_mul_natCast hR0R.le, ← Real.rpow_mul_natCast hpp.le]
        norm_num
        rw [Real.rpow_neg_one]
        field_simp [hpp.ne']; linarith
      exact (pow_left_inj₀ (by dsimp [vFun]; positivity) hvpos.le (by norm_num : 4 ≠ 0)).mp h4
    have hpt_u : ∀ i : Fin Sj.card, uFun (ord i) = ((pt i).1 : ℝ) := by
      intro i
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by
        have := (hSj (pt i) (hpt_mem i)).2.2.1; exact_mod_cast (show 0 < (pt i).2 by omega)
      dsimp [uFun]; rw [hpt_v i, ← hpt_slope i]; dsimp [slopeOf]; exact div_mul_cancel₀ _ hvpos.ne'
    have hvFun_pos : ∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < vFun s := by
      intro s hs; dsimp [vFun]; exact mul_pos (Real.rpow_pos_of_pos hR0R _) (Real.rpow_pos_of_pos (hp_pos_I s hs) _)
    have hv_mono : StrictMonoOn vFun (Set.Icc (ord i0) (ord ilast)) ∨
        StrictAntiOn vFun (Set.Icc (ord i0) (ord ilast)) := by
      rcases hconst_sign p'Poly (fun s hs => (hI_nobad s hs).2.1) with hp'pos | hp'neg
      · right; intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope vFun vDeriv hab
          (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdneg : vDeriv c < 0 := by
          dsimp [vDeriv]
          have h1 : 0 < vFun c / (4 * pPoly.eval c) := div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])
          nlinarith [hp'pos c hcm]
        rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hdneg; linarith
      · left; intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope vFun vDeriv hab
          (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdpos : 0 < vDeriv c := by
          dsimp [vDeriv]
          have h1 : 0 < vFun c / (4 * pPoly.eval c) := div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])
          nlinarith [hp'neg c hcm]
        rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdpos; linarith
    have hm_mono : StrictMonoOn mFun (Set.Icc (ord i0) (ord ilast)) ∨
        StrictAntiOn mFun (Set.Icc (ord i0) (ord ilast)) := by
      rcases hconst_sign qPoly (fun s hs => (hI_nobad s hs).2.2.1) with hqpos | hqneg
      · left; intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope mFun mDeriv hab
          (fun x hx => (hm_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hm_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdpos : 0 < mDeriv c := by
          dsimp [mDeriv]; exact div_pos (hqpos c hcm) (sq_pos_of_ne_zero (hI_nobad c hcm).2.1)
        rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdpos; linarith
      · right; intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope mFun mDeriv hab
          (fun x hx => (hm_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hm_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdneg : mDeriv c < 0 := by
          dsimp [mDeriv]; exact div_neg_of_neg_of_pos (hqneg c hcm) (sq_pos_of_ne_zero (hI_nobad c hcm).2.1)
        rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hdneg; linarith
    have hw_mono : MonotoneOn wFun (Set.Icc (ord i0) (ord ilast)) ∨
        AntitoneOn wFun (Set.Icc (ord i0) (ord ilast)) := by
      by_cases hr2_0 : r2Poly = 0
      · left; intro a ha b hb hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
          obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
            (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
            (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
          have h0 : wDeriv c = 0 := by dsimp [wDeriv]; rw [hr2_0]; simp
          rw [h0] at hce
          have : wFun b - wFun a = 0 := (div_eq_zero_iff.mp hce.symm).resolve_right (sub_pos.mpr hlt).ne'
          linarith
      · rcases hconst_sign r2Poly (fun s hs => (hI_nobad s hs).2.2.2 hr2_0) with hrpos | hrneg
        · left; intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
              (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
            have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
            have hdpos : 0 < wDeriv c := by
              dsimp [wDeriv]
              exact mul_pos (div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])) (hrpos c hcm)
            rw [hce, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hdpos; linarith
        · right; intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
              (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
            have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
            have hdneg : wDeriv c < 0 := by
              dsimp [wDeriv]
              exact mul_neg_of_pos_of_neg (div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])) (hrneg c hcm)
            rw [hce, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hdneg; linarith
    set Mstep : ℕ := Sj.card - 1
    let diffVec (k : Fin Mstep) : ℤ × ℤ :=
      let p1 := pt ⟨k.1, by omega⟩
      let p2 := pt ⟨k.1 + 1, by omega⟩
      ((p2.1 : ℤ) - (p1.1 : ℤ), (p2.2 : ℤ) - (p1.2 : ℤ))
    have hcauchy : ∀ k : Fin Mstep,
        ∃ xi ∈ Set.Ioo (ord ⟨k.1, by omega⟩) (ord ⟨k.1 + 1, by omega⟩),
          ((diffVec k).2 : ℝ) ≠ 0 ∧
          ((diffVec k).1 : ℝ) / ((diffVec k).2 : ℝ) = mFun xi := by
      intro k
      set ia : Fin Sj.card := ⟨k.1, by omega⟩
      set ib : Fin Sj.card := ⟨k.1 + 1, by omega⟩
      have hab : ord ia < ord ib := hord_mono (Fin.mk_lt_mk.mpr (by omega))
      have hsub : Set.Icc (ord ia) (ord ib) ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx =>
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hx.1,
         le_trans hx.2 (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      obtain ⟨xi, hxi, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        vFun vDeriv hab
        (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        uFun uDeriv
        (fun x hx => (hu_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hu_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
      have hdv_ne : vFun (ord ib) - vFun (ord ia) ≠ 0 := by
        rcases hv_mono with hinc | hdec
        · exact (sub_pos.mpr (hinc (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)).ne'
        · exact (sub_neg.mpr (hdec (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)).ne
      have hdv_eq : ((diffVec k).2 : ℝ) = vFun (ord ib) - vFun (ord ia) := by
        dsimp [diffVec]; push_cast; rw [hpt_v ia, hpt_v ib]
      have hdu_eq : ((diffVec k).1 : ℝ) = uFun (ord ib) - uFun (ord ia) := by
        dsimp [diffVec]; push_cast; rw [hpt_u ia, hpt_u ib]
      have hxim : xi ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hxi.1.le, hxi.2.le⟩
      have hvd_ne : vDeriv xi ≠ 0 := by
        dsimp [vDeriv]
        have h1 : vFun xi / (4 * pPoly.eval xi) ≠ 0 :=
          (div_pos (hvFun_pos xi hxim) (by linarith [hp_pos_I xi hxim])).ne'
        exact mul_ne_zero (neg_ne_zero.mpr h1) (hI_nobad xi hxim).2.1
      have hratio_m : uDeriv xi / vDeriv xi = mFun xi := by
        dsimp [uDeriv, vDeriv, mFun]
        have hp_ne : pPoly.eval xi ≠ 0 := (hp_pos_I xi hxim).ne'
        have hv_ne : vFun xi ≠ 0 := (hvFun_pos xi hxim).ne'
        have hp'_ne : p'Poly.eval xi ≠ 0 := (hI_nobad xi hxim).2.1
        field_simp [hp_ne, hv_ne, hp'_ne]; ring
      refine ⟨xi, hxi, by rwa [hdv_eq], ?_⟩
      rw [hdu_eq, hdv_eq, ← hratio_m, div_eq_div_iff hdv_ne hvd_ne]; linarith [hrat]
    choose xi hxi_ioo hdv_ne hslope_eq using hcauchy
    have hdiff_nonpar : ∀ k1 k2 : Fin Mstep, k1 ≠ k2 →
        (diffVec k1).1 * (diffVec k2).2 ≠ (diffVec k1).2 * (diffVec k2).1 := by
      intro k1 k2 hne hpar
      have hparR : ((diffVec k1).1 : ℝ) * ((diffVec k2).2 : ℝ) =
          ((diffVec k1).2 : ℝ) * ((diffVec k2).1 : ℝ) := by exact_mod_cast hpar
      have hm_eq : mFun (xi k1) = mFun (xi k2) := by
        rw [← hslope_eq k1, ← hslope_eq k2, div_eq_div_iff (hdv_ne k1) (hdv_ne k2)]; linarith [hparR]
      have hxi_ne : xi k1 ≠ xi k2 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 : xi k1 < ord ⟨k1.1 + 1, by omega⟩ := (hxi_ioo k1).2
          have h2 : ord ⟨k1.1 + 1, by omega⟩ ≤ ord ⟨k2.1, by omega⟩ :=
            hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h3 : ord ⟨k2.1, by omega⟩ < xi k2 := (hxi_ioo k2).1
          linarith
        · have h1 : xi k2 < ord ⟨k2.1 + 1, by omega⟩ := (hxi_ioo k2).2
          have h2 : ord ⟨k2.1 + 1, by omega⟩ ≤ ord ⟨k1.1, by omega⟩ :=
            hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h3 : ord ⟨k1.1, by omega⟩ < xi k1 := (hxi_ioo k1).1
          linarith
      have hxi1_I : xi k1 ∈ Set.Icc (ord i0) (ord ilast) :=
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (hxi_ioo k1).1.le,
         le_trans (hxi_ioo k1).2.le (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      have hxi2_I : xi k2 ∈ Set.Icc (ord i0) (ord ilast) :=
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (hxi_ioo k2).1.le,
         le_trans (hxi_ioo k2).2.le (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      rcases hm_mono with hinc | hdec
      · exact hxi_ne (hinc.injOn hxi1_I hxi2_I hm_eq)
      · exact hxi_ne (hdec.injOn hxi1_I hxi2_I hm_eq)
    have hdiff_inj : Function.Injective diffVec := by
      intro k1 k2 heq; by_contra hne; exact hdiff_nonpar k1 k2 hne (by rw [heq]; ring)
    let Wset : Finset (ℤ × ℤ) := Finset.univ.image diffVec
    have hW_card : Wset.card = Mstep := by
      rw [card_image_of_injective _ hdiff_inj, card_univ, Fintype.card_fin]
    let vSeq (k : ℕ) : ℝ := if hk : k < Sj.card then vFun (ord ⟨k, hk⟩) else 0
    let wSeq (k : ℕ) : ℝ := if hk : k < Sj.card then wFun (ord ⟨k, hk⟩) else 0
    have hsum_v : ∑ w ∈ Wset, |(w.2 : ℝ)| ≤ (V : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => hdiff_inj h)]
      have hterm : ∀ k : Fin Mstep, |((diffVec k).2 : ℝ)| = |vSeq (k.1 + 1) - vSeq k.1| := by
        intro k
        have h1 : k.1 < Sj.card := by omega
        have h2 : k.1 + 1 < Sj.card := by omega
        dsimp [diffVec, vSeq]; rw [dif_pos h1, dif_pos h2, hpt_v ⟨k.1, h1⟩, hpt_v ⟨k.1 + 1, h2⟩]; push_cast; rfl
      simp_rw [hterm]
      have htele : ∑ k : Fin Mstep, |vSeq (k.1 + 1) - vSeq k.1| = |vSeq Mstep - vSeq 0| := by
        apply sum_abs_sub_monotone
        rcases hv_mono with hinc | hdec
        · left; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [vSeq]; rw [dif_pos h1, dif_pos h2]
          exact (hinc
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega)))).le
        · right; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [vSeq]; rw [dif_pos h1, dif_pos h2]
          exact (hdec
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega)))).le
      rw [htele]
      have h0 : vSeq 0 = ((pt i0).2 : ℝ) := by dsimp [vSeq, i0]; rw [dif_pos (by omega), hpt_v i0]
      have hL : vSeq Mstep = ((pt ilast).2 : ℝ) := by dsimp [vSeq, ilast, Mstep]; rw [dif_pos (by omega), hpt_v ilast]
      rw [h0, hL]
      have hb0 := hSj (pt i0) (hpt_mem i0)
      have hbL := hSj (pt ilast) (hpt_mem ilast)
      have h0_lo : (V : ℝ) ≤ ((pt i0).2 : ℝ) := by exact_mod_cast hb0.2.2.1
      have h0_hi : ((pt i0).2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hb0.2.2.2.1.le
      have hL_lo : (V : ℝ) ≤ ((pt ilast).2 : ℝ) := by exact_mod_cast hbL.2.2.1
      have hL_hi : ((pt ilast).2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hbL.2.2.2.1.le
      rw [abs_le]; constructor <;> linarith
    have hsum_w : ∑ w ∈ Wset, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ 2 * A := by
      rw [Finset.sum_image (fun a _ b _ h => hdiff_inj h)]
      have hterm : ∀ k : Fin Mstep, |((diffVec k).1 : ℝ) - t0 * ((diffVec k).2 : ℝ)| = |wSeq (k.1 + 1) - wSeq k.1| := by
        intro k
        have h1 : k.1 < Sj.card := by omega
        have h2 : k.1 + 1 < Sj.card := by omega
        dsimp [diffVec, wSeq, wFun]
        rw [dif_pos h1, dif_pos h2, hpt_u ⟨k.1, h1⟩, hpt_u ⟨k.1 + 1, h2⟩, hpt_v ⟨k.1, h1⟩, hpt_v ⟨k.1 + 1, h2⟩]
        push_cast; congr 1; ring
      simp_rw [hterm]
      have htele : ∑ k : Fin Mstep, |wSeq (k.1 + 1) - wSeq k.1| = |wSeq Mstep - wSeq 0| := by
        apply sum_abs_sub_monotone
        rcases hw_mono with hinc | hdec
        · left; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [wSeq]; rw [dif_pos h1, dif_pos h2]
          exact hinc
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega))).le
        · right; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [wSeq]; rw [dif_pos h1, dif_pos h2]
          exact hdec
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega))).le
      rw [htele]
      have h0 : wSeq 0 = ((pt i0).1 : ℝ) - t0 * ((pt i0).2 : ℝ) := by
        dsimp [wSeq, wFun, i0]; rw [dif_pos (by omega), hpt_u i0, hpt_v i0]
      have hL : wSeq Mstep = ((pt ilast).1 : ℝ) - t0 * ((pt ilast).2 : ℝ) := by
        dsimp [wSeq, wFun, ilast, Mstep]; rw [dif_pos (by omega), hpt_u ilast, hpt_v ilast]
      rw [h0, hL]
      have hb0 := (hSj (pt i0) (hpt_mem i0)).2.2.2.2.1
      have hbL := (hSj (pt ilast) (hpt_mem ilast)).2.2.2.2.1
      exact le_trans (abs_sub _ _) (by linarith)
    have hW_bd := card_nonparallel_sum_bound (by linarith : 0 < 2 * A) hVR Wset
      (by
        intro w hw
        rcases mem_image.mp hw with ⟨k, _, rfl⟩
        intro h0
        have h2 : (diffVec k).2 = 0 := congrArg Prod.snd h0
        exact hdv_ne k (by exact_mod_cast h2))
      (by
        intro w1 hw1 w2 hw2 hne
        rcases mem_image.mp hw1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hw2 with ⟨k2, _, rfl⟩
        exact hdiff_nonpar k1 k2 (fun h => hne (congrArg diffVec h)))
      hsum_w hsum_v
    rw [hW_card] at hW_bd
    have hM_eq : (Sj.card : ℝ) = (Mstep : ℝ) + 1 := by
      have : Sj.card = Mstep + 1 := by omega
      exact_mod_cast this
    linarith

private lemma card_non4th_quartic_sector {c1 c2 c3 c4 c5 R : ℤ}
    (hR : R ≠ 0)
    (hnon4th : 8 * c3 * c5 ≠ 3 * c4 ^ 2 ∨ 6 * c2 * c5 ≠ c3 * c4 ∨
      24 * c1 * c5 + 3 * c2 * c4 ≠ 2 * c3 ^ 2 ∨ 6 * c1 * c4 ≠ c2 * c3 ∨ 8 * c1 * c3 ≠ 3 * c2 ^ 2)
    {U V : ℕ} (_hU : 1 ≤ U) (hV : 1 ≤ V) {t0 A : ℝ} (hA : 0 < A)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ uv ∈ S, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
      |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
      c5 * (uv.1 : ℤ) ^ 4 + c4 * (uv.1 : ℤ) ^ 3 * (uv.2 : ℤ) +
      c3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) ^ 2 + c2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 3 +
      c1 * (uv.2 : ℤ) ^ 4 = R) :
    (S.card : ℝ) ≤ 44 + 270 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  suffices hpos : ∀ {d1 d2 d3 d4 d5 R0 : ℤ}, 0 < R0 →
      (8 * d3 * d5 ≠ 3 * d4 ^ 2 ∨ 6 * d2 * d5 ≠ d3 * d4 ∨
        24 * d1 * d5 + 3 * d2 * d4 ≠ 2 * d3 ^ 2 ∨ 6 * d1 * d4 ≠ d2 * d3 ∨ 8 * d1 * d3 ≠ 3 * d2 ^ 2) →
      (∀ uv ∈ S, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
        |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
        d5 * (uv.1 : ℤ) ^ 4 + d4 * (uv.1 : ℤ) ^ 3 * (uv.2 : ℤ) +
        d3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) ^ 2 + d2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 3 +
        d1 * (uv.2 : ℤ) ^ 4 = R0) →
      (S.card : ℝ) ≤ 44 + 270 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) by
    rcases lt_or_gt_of_ne hR with hlt | hgt
    · apply hpos (d1 := -c1) (d2 := -c2) (d3 := -c3) (d4 := -c4) (d5 := -c5) (R0 := -R) (by omega)
      · rcases hnon4th with h | h | h | h | h
        · left; intro heq; exact h (by linarith)
        · right; left; intro heq; exact h (by linarith)
        · right; right; left; intro heq; exact h (by linarith)
        · right; right; right; left; intro heq; exact h (by linarith)
        · right; right; right; right; intro heq; exact h (by linarith)
      · intro uv huv
        rcases hS uv huv with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, h5, by linarith⟩
    · exact hpos hgt hnon4th hS
  intro d1 d2 d3 d4 d5 R0 hR0 hnc hS'
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  let pPoly : Polynomial ℝ :=
    Polynomial.C (d5 : ℝ) * Polynomial.X ^ 4 + Polynomial.C (d4 : ℝ) * Polynomial.X ^ 3 +
    Polynomial.C (d3 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (d2 : ℝ) * Polynomial.X + Polynomial.C (d1 : ℝ)
  let p'Poly : Polynomial ℝ :=
    Polynomial.C (4 * (d5 : ℝ)) * Polynomial.X ^ 3 + Polynomial.C (3 * (d4 : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (d3 : ℝ)) * Polynomial.X + Polynomial.C (d2 : ℝ)
  let qPoly : Polynomial ℝ :=
    Polynomial.C (8 * (d3 : ℝ) * (d5 : ℝ) - 3 * (d4 : ℝ) ^ 2) * Polynomial.X ^ 4 +
    Polynomial.C (4 * (6 * (d2 : ℝ) * (d5 : ℝ) - (d3 : ℝ) * (d4 : ℝ))) * Polynomial.X ^ 3 +
    Polynomial.C (2 * (24 * (d1 : ℝ) * (d5 : ℝ) + 3 * (d2 : ℝ) * (d4 : ℝ) - 2 * (d3 : ℝ) ^ 2)) * Polynomial.X ^ 2 +
    Polynomial.C (4 * (6 * (d1 : ℝ) * (d4 : ℝ) - (d2 : ℝ) * (d3 : ℝ))) * Polynomial.X +
    Polynomial.C (8 * (d1 : ℝ) * (d3 : ℝ) - 3 * (d2 : ℝ) ^ 2)
  let r2Poly : Polynomial ℝ :=
    Polynomial.C (4 * (d5 : ℝ) * t0 + (d4 : ℝ)) * Polynomial.X ^ 3 +
    Polynomial.C (3 * (d4 : ℝ) * t0 + 2 * (d3 : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (d3 : ℝ) * t0 + 3 * (d2 : ℝ)) * Polynomial.X +
    Polynomial.C ((d2 : ℝ) * t0 + 4 * (d1 : ℝ))
  have hp_eval : ∀ s : ℝ, pPoly.eval s =
      (d5 : ℝ) * s ^ 4 + (d4 : ℝ) * s ^ 3 + (d3 : ℝ) * s ^ 2 + (d2 : ℝ) * s + (d1 : ℝ) := by
    intro s; simp [pPoly]
  have hp'_eval : ∀ s : ℝ, p'Poly.eval s =
      4 * (d5 : ℝ) * s ^ 3 + 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ) := by
    intro s; simp [p'Poly]
  have hq_eval : ∀ s : ℝ, qPoly.eval s =
      (8 * (d3 : ℝ) * (d5 : ℝ) - 3 * (d4 : ℝ) ^ 2) * s ^ 4 +
      4 * (6 * (d2 : ℝ) * (d5 : ℝ) - (d3 : ℝ) * (d4 : ℝ)) * s ^ 3 +
      2 * (24 * (d1 : ℝ) * (d5 : ℝ) + 3 * (d2 : ℝ) * (d4 : ℝ) - 2 * (d3 : ℝ) ^ 2) * s ^ 2 +
      4 * (6 * (d1 : ℝ) * (d4 : ℝ) - (d2 : ℝ) * (d3 : ℝ)) * s +
      (8 * (d1 : ℝ) * (d3 : ℝ) - 3 * (d2 : ℝ) ^ 2) := by
    intro s; simp [qPoly]
  have hr2_eval : ∀ s : ℝ, r2Poly.eval s = 4 * pPoly.eval s + (t0 - s) * p'Poly.eval s := by
    intro s; simp [r2Poly, pPoly, p'Poly]; ring
  have hp_deg : pPoly.natDegree ≤ 4 := by dsimp [pPoly]; compute_degree!
  have hp'_deg : p'Poly.natDegree ≤ 3 := by dsimp [p'Poly]; compute_degree!
  have hq_deg : qPoly.natDegree ≤ 4 := by dsimp [qPoly]; compute_degree!
  have hr2_deg : r2Poly.natDegree ≤ 3 := by dsimp [r2Poly]; compute_degree!
  have hq_ne0 : qPoly ≠ 0 := by
    intro h0
    have he0 : qPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : qPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : qPoly.eval (-1) = 0 := by rw [h0]; simp
    have he2 : qPoly.eval 2 = 0 := by rw [h0]; simp
    have hem2 : qPoly.eval (-2) = 0 := by rw [h0]; simp
    rw [hq_eval] at he0 he1 hem1 he2 hem2
    rcases hnc with h | h | h | h | h
    · exact h (by exact_mod_cast (show 8 * (d3 : ℝ) * (d5 : ℝ) = 3 * (d4 : ℝ) ^ 2 by linarith))
    · exact h (by exact_mod_cast (show 6 * (d2 : ℝ) * (d5 : ℝ) = (d3 : ℝ) * (d4 : ℝ) by linarith))
    · exact h (by exact_mod_cast (show 24 * (d1 : ℝ) * (d5 : ℝ) + 3 * (d2 : ℝ) * (d4 : ℝ) = 2 * (d3 : ℝ) ^ 2 by linarith))
    · exact h (by exact_mod_cast (show 6 * (d1 : ℝ) * (d4 : ℝ) = (d2 : ℝ) * (d3 : ℝ) by linarith))
    · exact h (by exact_mod_cast (show 8 * (d1 : ℝ) * (d3 : ℝ) = 3 * (d2 : ℝ) ^ 2 by linarith))
  have hp'_ne0 : p'Poly ≠ 0 := by
    intro h0
    have he0 : p'Poly.eval 0 = 0 := by rw [h0]; simp
    have he1 : p'Poly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : p'Poly.eval (-1) = 0 := by rw [h0]; simp
    have he2 : p'Poly.eval 2 = 0 := by rw [h0]; simp
    rw [hp'_eval] at he0 he1 hem1 he2
    have hd5 : d5 = 0 := by exact_mod_cast (show (d5 : ℝ) = 0 by linarith)
    have hd4 : d4 = 0 := by exact_mod_cast (show (d4 : ℝ) = 0 by linarith)
    have hd3 : d3 = 0 := by exact_mod_cast (show (d3 : ℝ) = 0 by linarith)
    have hd2 : d2 = 0 := by exact_mod_cast (show (d2 : ℝ) = 0 by linarith)
    subst hd5; subst hd4; subst hd3; subst hd2
    rcases hnc with h | h | h | h | h <;> simp at h
  have hp_ne0 : pPoly ≠ 0 := by
    intro h0
    have he0 : pPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : pPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : pPoly.eval (-1) = 0 := by rw [h0]; simp
    have he2 : pPoly.eval 2 = 0 := by rw [h0]; simp
    have hem2 : pPoly.eval (-2) = 0 := by rw [h0]; simp
    rw [hp_eval] at he0 he1 hem1 he2 hem2
    have hd5 : d5 = 0 := by exact_mod_cast (show (d5 : ℝ) = 0 by linarith)
    have hd4 : d4 = 0 := by exact_mod_cast (show (d4 : ℝ) = 0 by linarith)
    have hd3 : d3 = 0 := by exact_mod_cast (show (d3 : ℝ) = 0 by linarith)
    have hd2 : d2 = 0 := by exact_mod_cast (show (d2 : ℝ) = 0 by linarith)
    subst hd5; subst hd4; subst hd3; subst hd2
    rcases hnc with h | h | h | h | h <;> simp at h
  let badS : Finset ℝ :=
    pPoly.roots.toFinset ∪ p'Poly.roots.toFinset ∪ qPoly.roots.toFinset ∪ r2Poly.roots.toFinset
  have hbad_card : badS.card ≤ 14 := by
    have h1 : pPoly.roots.toFinset.card ≤ 4 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hp_deg)
    have h2 : p'Poly.roots.toFinset.card ≤ 3 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hp'_deg)
    have h3 : qPoly.roots.toFinset.card ≤ 4 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hq_deg)
    have h4 : r2Poly.roots.toFinset.card ≤ 3 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hr2_deg)
    have hu1 := card_union_le (pPoly.roots.toFinset ∪ p'Poly.roots.toFinset ∪ qPoly.roots.toFinset) r2Poly.roots.toFinset
    have hu2 := card_union_le (pPoly.roots.toFinset ∪ p'Poly.roots.toFinset) qPoly.roots.toFinset
    have hu3 := card_union_le pPoly.roots.toFinset p'Poly.roots.toFinset
    dsimp [badS]; omega
  let slopeOf (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ) / (uv.2 : ℝ)
  have hp_val_eq : ∀ uv ∈ S, (uv.2 : ℝ) ^ 4 * pPoly.eval (slopeOf uv) = (R0 : ℝ) := by
    intro uv huv
    rcases hS' uv huv with ⟨_, _, hvlo, _, _, heq⟩
    have hvpos : (0 : ℝ) < (uv.2 : ℝ) := by exact_mod_cast (show 0 < uv.2 by omega)
    have heqR : (d5 : ℝ) * (uv.1 : ℝ) ^ 4 + (d4 : ℝ) * (uv.1 : ℝ) ^ 3 * (uv.2 : ℝ) +
        (d3 : ℝ) * (uv.1 : ℝ) ^ 2 * (uv.2 : ℝ) ^ 2 + (d2 : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ) ^ 3 +
        (d1 : ℝ) * (uv.2 : ℝ) ^ 4 = (R0 : ℝ) := by exact_mod_cast heq
    rw [hp_eval]; dsimp [slopeOf]; field_simp [hvpos.ne']; linarith
  have hslope_inj : Set.InjOn slopeOf S := by
    intro uv1 huv1 uv2 huv2 heq
    have h1 := hp_val_eq uv1 huv1
    have h2 := hp_val_eq uv2 huv2
    rw [heq] at h1
    have hp_pos : 0 < pPoly.eval (slopeOf uv2) := by
      have hv2_pos : (0 : ℝ) < (uv2.2 : ℝ) := by
        have := (hS' uv2 huv2).2.2.1; exact_mod_cast (show 0 < uv2.2 by omega)
      nlinarith [pow_pos hv2_pos 4]
    have hv4 : (uv1.2 : ℝ) ^ 4 = (uv2.2 : ℝ) ^ 4 := mul_right_cancel₀ hp_pos.ne' (h1.trans h2.symm)
    have hv_eq : uv1.2 = uv2.2 := by
      have h1' : (uv1.2 : ℝ) = (uv2.2 : ℝ) :=
        (pow_left_inj₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num : 4 ≠ 0)).mp hv4
      exact_mod_cast h1'
    have hvpos : (0 : ℝ) < (uv1.2 : ℝ) := by
      have := (hS' uv1 huv1).2.2.1; exact_mod_cast (show 0 < uv1.2 by omega)
    dsimp [slopeOf] at heq; rw [hv_eq] at heq hvpos
    have hu_eq : uv1.1 = uv2.1 := by
      have h1' : (uv1.1 : ℝ) = (uv2.1 : ℝ) := (div_left_inj' hvpos.ne').mp heq
      exact_mod_cast h1'
    exact Prod.ext hu_eq hv_eq
  let Sbad := S.filter fun uv => slopeOf uv ∈ badS
  let Sgood := S.filter fun uv => slopeOf uv ∉ badS
  have hS_split : S.card = Sbad.card + Sgood.card := (card_filter_add_card_filter_not _).symm
  have hSbad_card : Sbad.card ≤ 14 := by
    have hinj : Set.InjOn slopeOf Sbad := hslope_inj.mono (filter_subset _ _)
    have himg : Sbad.image slopeOf ⊆ badS := by
      intro s hs; rcases mem_image.mp hs with ⟨uv, huv, rfl⟩; exact (mem_filter.mp huv).2
    calc Sbad.card = (Sbad.image slopeOf).card := (card_image_iff.mpr hinj).symm
      _ ≤ badS.card := card_le_card himg
      _ ≤ 14 := hbad_card
  let bucket (s : ℝ) : ℕ := (badS.filter fun b => b < s).card
  have hbucket_lt : ∀ s : ℝ, bucket s < 15 := by
    intro s
    have hle : (badS.filter fun b => b < s).card ≤ badS.card := card_le_card (filter_subset _ _)
    dsimp [bucket]; omega
  have hgood_part : Sgood.card = ∑ j ∈ range 15, (Sgood.filter fun uv => bucket (slopeOf uv) = j).card := by
    rw [← card_biUnion]
    · congr 1; ext uv; simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨fun h => ⟨bucket (slopeOf uv), hbucket_lt _, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro uv h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hbucket_bound : ∀ j ∈ range 15,
      ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) ≤
        2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro j _
    set Sj := Sgood.filter fun uv => bucket (slopeOf uv) = j
    apply card_non4th_quartic_bucket (U := U) hR0 hV hA pPoly p'Poly qPoly r2Poly
      hp_eval hp'_eval hq_eval hr2_eval hp_ne0 hp'_ne0 hq_ne0 Sj
      (fun uv huv => hS' uv (mem_filter.mp (mem_filter.mp huv).1).1)
      (hslope_inj.mono (Subset.trans (filter_subset _ _) (filter_subset _ _)))
    intro uv1 huv1 uv2 huv2 hlt s hs
    have hb1 : bucket (slopeOf uv1) = j := (mem_filter.mp huv1).2
    have hb2 : bucket (slopeOf uv2) = j := (mem_filter.mp huv2).2
    have hnot2 : slopeOf uv2 ∉ badS := (mem_filter.mp (mem_filter.mp huv2).1).2
    have hs_not_bad : s ∉ badS := by
      intro hbad
      have hsub : badS.filter (· < slopeOf uv1) ⊆ badS.filter (· < slopeOf uv2) := by
        intro b hb; rcases mem_filter.mp hb with ⟨hbS, hblt⟩; exact mem_filter.mpr ⟨hbS, lt_trans hblt hlt⟩
      have heq_fil : badS.filter (· < slopeOf uv1) = badS.filter (· < slopeOf uv2) :=
        Finset.eq_of_subset_of_card_le hsub (by dsimp [bucket] at hb1 hb2; omega)
      have hs_lt2 : s < slopeOf uv2 := lt_of_le_of_ne hs.2 (fun h => hnot2 (h ▸ hbad))
      have hs_in2 : s ∈ badS.filter (· < slopeOf uv2) := mem_filter.mpr ⟨hbad, hs_lt2⟩
      rw [← heq_fil] at hs_in2
      linarith [(mem_filter.mp hs_in2).2, hs.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_left; apply mem_union_left
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr h0)
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_left; apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp'_ne0).mpr h0)
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne0).mpr h0)
    · intro hr2ne h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr2ne).mpr h0)
  have hSgood_bd : (Sgood.card : ℝ) ≤ 30 + 270 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h1 : (Sgood.card : ℝ) = ∑ j ∈ range 15, ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) := by
      exact_mod_cast hgood_part
    rw [h1]
    have h2 : ∑ j ∈ range 15, ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) ≤
        ∑ _j ∈ range 15, (2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3)) := sum_le_sum hbucket_bound
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9 / 7 := by
      have h3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (9 / 7 : ℝ) ^ 3 := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
    have hmul_rpow : (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [hmul_rpow] at h2
    have h210 : 15 * (14 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (A * (V : ℝ)) ^ ((1 : ℝ) / 3))) ≤
        270 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
      nlinarith only [h2pow, show (0 : ℝ) ≤ (A * (V : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
    linarith
  have hS_splitR : (S.card : ℝ) = (Sbad.card : ℝ) + (Sgood.card : ℝ) := by exact_mod_cast hS_split
  have hSbadR : (Sbad.card : ℝ) ≤ 14 := by exact_mod_cast hSbad_card
  linarith

/-! Section 8A: 6x6 algebraic decomposition, resultant, and perfect-fourth-power bounds -/

private lemma quartic_Rval_mem_Mset {X U V h : ℕ}
    {c1 c2 c3 c4 c5 c6 : ℤ}
    {t : (ℕ × ℕ) × (ℕ × ℕ)} (htd : t ∈ diagSet X U V h)
    (hrel : c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c5 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) + c6 = 0) :
    let u : ℤ := (t.2.1 : ℤ)
    let v : ℤ := (t.2.2 : ℤ)
    let Fval : ℤ := c5 * u ^ 4 + c4 * u ^ 3 * v + c3 * u ^ 2 * v ^ 2 + c2 * u * v ^ 3 + c1 * v ^ 4
    let a1 : ℤ := (h : ℤ) * c5
    let b1 : ℤ := (h : ℤ) * c4
    let g1 : ℤ := (h : ℤ) * c3 - c6
    let a2 : ℤ := -c6
    let b2 : ℤ := -(h : ℤ) * c2
    let g2 : ℤ := -(h : ℤ) * c1
    let Q1 : ℤ := a1 * u ^ 2 + b1 * u * v + g1 * v ^ 2
    let Q2 : ℤ := a2 * u ^ 2 + b2 * u * v + g2 * v ^ 2
    let m12 : ℤ := a1 * b2 - a2 * b1
    let m13 : ℤ := a1 * g2 - a2 * g1
    let m23 : ℤ := b1 * g2 - b2 * g1
    let Res : ℤ := m13 ^ 2 - m12 * m23
    (t.1.1 : ℤ) * Fval = Q1 ∧ (t.1.2 : ℤ) * Fval = Q2 ∧
      (Res ≠ 0 → Fval = 0 ∨ Fval.natAbs ∈ Res.natAbs.divisors) := by
  intro u v Fval a1 b1 g1 a2 b2 g2 Q1 Q2 m12 m13 m23 Res
  rcases mem_filter.mp htd with ⟨_, hcop, heq_quad⟩
  have hquadZ : (t.1.1 : ℤ) * u ^ 2 - (t.1.2 : ℤ) * v ^ 2 = (h : ℤ) := by
    have : (t.1.1 : ℤ) * u ^ 2 = (t.1.2 : ℤ) * v ^ 2 + (h : ℤ) := by dsimp [u, v]; exact_mod_cast heq_quad
    linarith
  have haF : (t.1.1 : ℤ) * Fval = Q1 := by
    dsimp [Fval, Q1, a1, b1, g1, u, v]
    linear_combination (c5 * (t.2.1 : ℤ) ^ 2 + c4 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + c3 * (t.2.2 : ℤ) ^ 2) * hquadZ +
      (t.2.2 : ℤ) ^ 2 * hrel
  have hbF : (t.1.2 : ℤ) * Fval = Q2 := by
    dsimp [Fval, Q2, a2, b2, g2, u, v]
    linear_combination -(c1 * (t.2.2 : ℤ) ^ 2 + c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ)) * hquadZ +
      (t.2.1 : ℤ) ^ 2 * hrel
  refine ⟨haF, hbF, ?_⟩
  intro hRes_ne
  by_cases hF0 : Fval = 0
  · exact Or.inl hF0
  · right
    have hF_Q1 : Fval ∣ Q1 := ⟨(t.1.1 : ℤ), by linarith only [haF]⟩
    have hF_Q2 : Fval ∣ Q2 := ⟨(t.1.2 : ℤ), by linarith only [hbF]⟩
    let R1 : ℤ := g2 * Q1 - g1 * Q2
    let R2 : ℤ := a2 * Q1 - a1 * Q2
    let R3 : ℤ := b2 * Q1 - b1 * Q2
    have hF_R1 : Fval ∣ R1 := dvd_sub (dvd_mul_of_dvd_right hF_Q1 _) (dvd_mul_of_dvd_right hF_Q2 _)
    have hF_R2 : Fval ∣ R2 := dvd_sub (dvd_mul_of_dvd_right hF_Q1 _) (dvd_mul_of_dvd_right hF_Q2 _)
    have hF_R3 : Fval ∣ R3 := dvd_sub (dvd_mul_of_dvd_right hF_Q1 _) (dvd_mul_of_dvd_right hF_Q2 _)
    have hRu : Res * u ^ 3 = (m13 * u - m23 * v) * R1 - m23 * u * R3 := by
      dsimp [Res, m12, m13, m23, R1, R3, Q1, Q2]; ring
    have hRv : Res * v ^ 3 = (-m13 * v + m12 * u) * R2 + m12 * v * R3 := by
      dsimp [Res, m12, m13, m23, R2, R3, Q1, Q2]; ring
    have hd1 : Fval ∣ Res * u ^ 3 := by
      rw [hRu]; exact dvd_sub (dvd_mul_of_dvd_right hF_R1 _) (dvd_mul_of_dvd_right hF_R3 _)
    have hd2 : Fval ∣ Res * v ^ 3 := by
      rw [hRv]; exact dvd_add (dvd_mul_of_dvd_right hF_R2 _) (dvd_mul_of_dvd_right hF_R3 _)
    have hd1N : Fval.natAbs ∣ Res.natAbs * t.2.1 ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr hd1
      simpa [u, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hd2N : Fval.natAbs ∣ Res.natAbs * t.2.2 ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr hd2
      simpa [v, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hcop3 : Nat.Coprime (t.2.1 ^ 3) (t.2.2 ^ 3) := hcop.pow 3 3
    have hdRes : Fval.natAbs ∣ Res.natAbs := by
      have hgcd := Nat.dvd_gcd hd1N hd2N
      rw [Nat.gcd_mul_left, hcop3.gcd_eq_one, mul_one] at hgcd
      exact hgcd
    exact Nat.mem_divisors.mpr ⟨hdRes, Int.natAbs_ne_zero.mpr hRes_ne⟩

private lemma card_quartic_zero_le_four {X U V h : ℕ} (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hUV2 : X ≤ (U * V) ^ 2)
    {c1 c2 c3 c4 c5 : ℤ} (hne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub : T ⊆ diagSet X U V h)
    (hzero : ∀ t ∈ T, c5 * (t.2.1 : ℤ) ^ 4 + c4 * (t.2.1 : ℤ) ^ 3 * (t.2.2 : ℤ) +
      c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) ^ 2 + c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 3 +
      c1 * (t.2.2 : ℤ) ^ 4 = 0) :
    T.card ≤ 4 := by
  classical
  let pPoly : Polynomial ℝ :=
    Polynomial.C (c5 : ℝ) * Polynomial.X ^ 4 + Polynomial.C (c4 : ℝ) * Polynomial.X ^ 3 +
    Polynomial.C (c3 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (c2 : ℝ) * Polynomial.X + Polynomial.C (c1 : ℝ)
  have hp_eval : ∀ s : ℝ, pPoly.eval s =
      (c5 : ℝ) * s ^ 4 + (c4 : ℝ) * s ^ 3 + (c3 : ℝ) * s ^ 2 + (c2 : ℝ) * s + (c1 : ℝ) := by
    intro s; simp [pPoly]
  have hp_deg : pPoly.natDegree ≤ 4 := by dsimp [pPoly]; compute_degree!
  have hp_ne0 : pPoly ≠ 0 := by
    intro h0
    have he0 : pPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : pPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : pPoly.eval (-1) = 0 := by rw [h0]; simp
    have he2 : pPoly.eval 2 = 0 := by rw [h0]; simp
    have hem2 : pPoly.eval (-2) = 0 := by rw [h0]; simp
    rw [hp_eval] at he0 he1 hem1 he2 hem2
    rcases hne with h | h | h | h | h
    · exact h (by exact_mod_cast (show (c1 : ℝ) = 0 by linarith))
    · exact h (by exact_mod_cast (show (c2 : ℝ) = 0 by linarith))
    · exact h (by exact_mod_cast (show (c3 : ℝ) = 0 by linarith))
    · exact h (by exact_mod_cast (show (c4 : ℝ) = 0 by linarith))
    · exact h (by exact_mod_cast (show (c5 : ℝ) = 0 by linarith))
  let slopeOf (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := (t.2.1 : ℝ) / (t.2.2 : ℝ)
  have hinj : Set.InjOn slopeOf T := by
    intro t1 ht1 t2 ht2 hseq
    have hd1 := hT_sub ht1
    have hd2 := hT_sub ht2
    have hcop1 := (mem_filter.mp hd1).2.1
    have hcop2 := (mem_filter.mp hd2).2.1
    have hv1_pos : (0 : ℝ) < (t1.2.2 : ℝ) := by
      have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).2).1
      exact_mod_cast (show 0 < t1.2.2 by omega)
    have hv2_pos : (0 : ℝ) < (t2.2.2 : ℝ) := by
      have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd2).1).2).2).1
      exact_mod_cast (show 0 < t2.2.2 by omega)
    have hcrossR : (t1.2.1 : ℝ) * (t2.2.2 : ℝ) = (t2.2.1 : ℝ) * (t1.2.2 : ℝ) := by
      dsimp [slopeOf] at hseq; rwa [div_eq_div_iff hv1_pos.ne' hv2_pos.ne'] at hseq
    have hcross : t1.2.1 * t2.2.2 = t2.2.1 * t1.2.2 := by exact_mod_cast hcrossR
    have hu : t1.2.1 = t2.2.1 := Nat.dvd_antisymm
      (hcop1.dvd_of_dvd_mul_right ⟨t2.2.2, by linarith⟩)
      (hcop2.dvd_of_dvd_mul_right ⟨t1.2.2, by linarith⟩)
    have hu_pos : 0 < t1.2.1 := by
      have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).1).1; omega
    have hv : t1.2.2 = t2.2.2 := by rw [← hu] at hcross; exact Nat.eq_of_mul_eq_mul_left hu_pos hcross.symm
    exact diagSet_unique_ab hUV2 hd1 hd2 hu hv
  have himg : T.image slopeOf ⊆ pPoly.roots.toFinset := by
    intro s hs
    rcases mem_image.mp hs with ⟨t, ht, rfl⟩
    have hd := hT_sub ht
    have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by
      have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd).1).2).2).1
      exact_mod_cast (show 0 < t.2.2 by omega)
    have heval0 : pPoly.eval (slopeOf t) = 0 := by
      rw [hp_eval]; dsimp [slopeOf]
      have h0R : (c5 : ℝ) * (t.2.1 : ℝ) ^ 4 + (c4 : ℝ) * (t.2.1 : ℝ) ^ 3 * (t.2.2 : ℝ) +
          (c3 : ℝ) * (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 2 + (c2 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) ^ 3 +
          (c1 : ℝ) * (t.2.2 : ℝ) ^ 4 = 0 := by exact_mod_cast hzero t ht
      field_simp [hv_pos.ne']; linarith
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr heval0)
  calc
    T.card = (T.image slopeOf).card := (card_image_iff.mpr hinj).symm
    _ ≤ pPoly.roots.toFinset.card := card_le_card himg
    _ ≤ pPoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ pPoly.natDegree := Polynomial.card_roots' _
    _ ≤ 4 := hp_deg

private lemma res_zero_finish_4x4 {X U V h M Q idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hUV2 : X ≤ (U * V) ^ 2) (hU8h : 8 * h ≤ U ^ 2)
    (hMUV : 20 * X ≤ M * (U * V))
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (T4 : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT4_p : T4 ⊆ patchSet X U V h M idx)
    (hT4_not3 : ∀ t ∈ T4, ¬ isCase3 U V h Q t)
    (d1 d2 d3 d4 : ℤ)
    (hdne : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 ∨ d4 ≠ 0)
    (hd_bd : |d1| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d2| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧
     |d3| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d4| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30)
    (hd_rel : ∀ t ∈ T4, d1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + d2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      d3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + d4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    ∃ Nd : ℕ, 1 ≤ Nd ∧ Nd ≤ 10 ^ 40 * h ^ 8 * X ^ 60 ∧
      (T4.card : ℝ) ≤ max (1 + (h : ℝ) ^ 3)
        (300 * (1 + 2 * (Nd.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) := by
  classical
  have h1big : 1 ≤ 10 ^ 40 * h ^ 8 * X ^ 60 := by
    have : 0 < 10 ^ 40 * h ^ 8 * X ^ 60 := by positivity
    omega
  have hT4_d : T4 ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hT4_p ht)).1
  by_cases hdelta0 : d2 * d3 = d1 * d4
  · have hle := case1_bound hh1 hUV2 T4 hT4_d hdne hdelta0 hd_rel
    have hleR : (T4.card : ℝ) ≤ 1 + (h : ℝ) ^ 3 := by exact_mod_cast hle
    exact ⟨1, le_rfl, h1big, le_trans hleR (le_max_left _ _)⟩
  · have hdelta_ne : d2 * d3 - d1 * d4 ≠ 0 := sub_ne_zero.mpr hdelta0
    set Nd := h * (d2 * d3 - d1 * d4).natAbs
    have hNd_pos : 1 ≤ Nd := Nat.mul_pos hh1 (Int.natAbs_pos.mpr hdelta_ne)
    have hNd_hi : Nd ≤ 10 ^ 40 * h ^ 8 * X ^ 60 := by
      set B4 : ℤ := 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30
      have hB4_nn : 0 ≤ B4 := by positivity
      have h1 : |d2 * d3| ≤ B4 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hd_bd.2.1 hd_bd.2.2.1 (abs_nonneg _) hB4_nn
      have h2 : |d1 * d4| ≤ B4 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hd_bd.1 hd_bd.2.2.2 (abs_nonneg _) hB4_nn
      have h3 : |d2 * d3 - d1 * d4| ≤ 2 * B4 ^ 2 := le_trans (abs_sub _ _) (by linarith only [h1, h2])
      have h4 : 2 * B4 ^ 2 ≤ 10 ^ 40 * (h : ℤ) ^ 7 * (X : ℤ) ^ 60 := by
        have hh6 : (h : ℤ) ^ 6 ≤ (h : ℤ) ^ 7 := pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num)
        have heqB : 2 * B4 ^ 2 = (2 * 10 ^ 36) * (h : ℤ) ^ 6 * (X : ℤ) ^ 60 := by dsimp [B4]; ring
        rw [heqB]
        have hm := mul_le_mul (show (2 * 10 ^ 36 : ℤ) ≤ 10 ^ 40 by norm_num) hh6 (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      have hnat : (d2 * d3 - d1 * d4).natAbs ≤ 10 ^ 40 * h ^ 7 * X ^ 60 := by
        have : ((d2 * d3 - d1 * d4).natAbs : ℤ) ≤ 10 ^ 40 * (h : ℤ) ^ 7 * (X : ℤ) ^ 60 := by
          rw [← Int.abs_eq_natAbs]; exact le_trans h3 h4
        exact_mod_cast this
      dsimp [Nd]
      calc h * (d2 * d3 - d1 * d4).natAbs ≤ h * (10 ^ 40 * h ^ 7 * X ^ 60) := Nat.mul_le_mul_left h hnat
        _ = 10 ^ 40 * h ^ 8 * X ^ 60 := by ring
    by_cases hnoncube : 3 * d4 * d2 ≠ d3 ^ 2 ∨ 9 * d4 * d1 ≠ d3 * d2 ∨ 3 * d3 * d1 ≠ d2 ^ 2
    · have hle := case2_jarnik_bound hU1 hV1 hh1 hMpos hUV2 T4 hT4_p hdelta_ne hnoncube hd_rel
      exact ⟨Nd, hNd_pos, hNd_hi, le_trans hle (le_max_right _ _)⟩
    · push Not at hnoncube
      have hle := case3_cube_patch_bound hX1 hU1 hV1 hh1 hUV2 hU8h hMUV hQ_sq_gt T4
        (fun t ht => ⟨hT4_d ht, hT4_not3 t ht⟩)
        hdelta_ne hnoncube.1 hnoncube.2.1 hnoncube.2.2 hd_rel
      have h1 : 300 * (1 + 2 * (Nd.divisors.card : ℝ)) ≤
          300 * (1 + 2 * (Nd.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        le_mul_of_one_le_right (by positivity)
          (by linarith only [show (0 : ℝ) ≤ ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity])
      exact ⟨Nd, hNd_pos, hNd_hi, le_trans (hle.trans h1) (le_max_right _ _)⟩

private lemma res_zero_patch_bound {X U V h M Q idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hUV2 : X ≤ (U * V) ^ 2) (hU8h : 8 * h ≤ U ^ 2)
    (hMUV : 20 * X ≤ M * (U * V))
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT_sub_p : T ⊆ patchSet X U V h M idx)
    (hT_not3 : ∀ t ∈ T, ¬ isCase3 U V h Q t)
    {c1 c2 c3 c4 c5 c6 : ℤ}
    (hcne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0 ∨ c6 ≠ 0)
    (hc_bd : |c1| ≤ 122880 * (X : ℤ) ^ 10 ∧ |c2| ≤ 122880 * (X : ℤ) ^ 10 ∧
      |c3| ≤ 122880 * (X : ℤ) ^ 10 ∧ |c4| ≤ 122880 * (X : ℤ) ^ 10 ∧
      |c5| ≤ 122880 * (X : ℤ) ^ 10 ∧ |c6| ≤ 122880 * (X : ℤ) ^ 10)
    (hrel : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c5 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) + c6 = 0)
    (hRes0 : let a1 : ℤ := (h : ℤ) * c5; let b1 : ℤ := (h : ℤ) * c4; let g1 : ℤ := (h : ℤ) * c3 - c6
      let a2 : ℤ := -c6; let b2 : ℤ := -(h : ℤ) * c2; let g2 : ℤ := -(h : ℤ) * c1
      (a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1) = 0) :
    ∃ Nd : ℕ, 1 ≤ Nd ∧ Nd ≤ 10 ^ 40 * h ^ 8 * X ^ 60 ∧
      (T.card : ℝ) ≤ 5 + max (1 + (h : ℝ) ^ 3)
        (300 * (1 + 2 * (Nd.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) := by
  classical
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hT_sub_p ht)).1
  have h1big : 1 ≤ 10 ^ 40 * h ^ 8 * X ^ 60 := by
    have : 0 < 10 ^ 40 * h ^ 8 * X ^ 60 := by positivity
    omega
  by_cases hT0 : T = ∅
  · refine ⟨1, le_rfl, h1big, ?_⟩
    rw [hT0, card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ 1 + (h : ℝ) ^ 3 := by positivity
    linarith [le_max_left (1 + (h : ℝ) ^ 3)
      (300 * (1 + 2 * ((1 : ℕ).divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)))]
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
    have hc15_ne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0 := by
      rcases hcne with h | h | h | h | h | h6
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · by_contra hall
        push Not at hall
        have hr := hrel t0 ht0
        rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2] at hr
        simp at hr
        exact h6 hr
    let Fval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
      c5 * (t.2.1 : ℤ) ^ 4 + c4 * (t.2.1 : ℤ) ^ 3 * (t.2.2 : ℤ) +
      c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) ^ 2 + c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 3 + c1 * (t.2.2 : ℤ) ^ 4
    set a1 : ℤ := (h : ℤ) * c5
    set b1 : ℤ := (h : ℤ) * c4
    set g1 : ℤ := (h : ℤ) * c3 - c6
    set a2 : ℤ := -c6
    set b2 : ℤ := -(h : ℤ) * c2
    set g2 : ℤ := -(h : ℤ) * c1
    set m12 : ℤ := a1 * b2 - a2 * b1
    set m13 : ℤ := a1 * g2 - a2 * g1
    set m23 : ℤ := b1 * g2 - b2 * g1
    have hm_eq : m13 ^ 2 = m12 * m23 := by linarith only [hRes0]
    let TF0 := T.filter fun t => Fval t = 0
    let TFne := T.filter fun t => Fval t ≠ 0
    have hsplitF : T.card = TF0.card + TFne.card := (card_filter_add_card_filter_not _).symm
    have hTF0_le4 : TF0.card ≤ 4 :=
      card_quartic_zero_le_four hU1 hV1 hUV2 hc15_ne TF0
        (Subset.trans (filter_subset _ _) hT_sub_d) (fun t ht => (mem_filter.mp ht).2)
    have haQ2_eq : ∀ t ∈ TFne,
        (t.1.1 : ℤ) * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) =
        (t.1.2 : ℤ) * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) := by
      intro t ht
      have htT := (mem_filter.mp ht).1
      have hFne := (mem_filter.mp ht).2
      have hq := quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)
      have hq1 : (t.1.1 : ℤ) * Fval t = a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2 := hq.1
      have hq2 : (t.1.2 : ℤ) * Fval t = a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2 := hq.2.1
      have hmul : Fval t * ((t.1.1 : ℤ) * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) -
          (t.1.2 : ℤ) * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2)) = 0 := by
        linear_combination (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) * hq1 -
          (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) * hq2
      linarith only [(mul_eq_zero.mp hmul).resolve_left hFne]
    -- Coefficient bounds for a1..g2 and m12, m13, m23
    have hcoeff_le : |a1| ≤ 300000 * (h : ℤ) * (X : ℤ) ^ 10 ∧ |b1| ≤ 300000 * (h : ℤ) * (X : ℤ) ^ 10 ∧
        |g1| ≤ 300000 * (h : ℤ) * (X : ℤ) ^ 10 ∧ |a2| ≤ 300000 * (h : ℤ) * (X : ℤ) ^ 10 ∧
        |b2| ≤ 300000 * (h : ℤ) * (X : ℤ) ^ 10 ∧ |g2| ≤ 300000 * (h : ℤ) * (X : ℤ) ^ 10 := by
      have hhZ : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh1
      have hX10 : (0 : ℤ) ≤ (X : ℤ) ^ 10 := by positivity
      have hhX10 : (0 : ℤ) ≤ (h : ℤ) * (X : ℤ) ^ 10 := mul_nonneg (by omega) hX10
      have h122 : ∀ z : ℤ, |z| ≤ 122880 * (X : ℤ) ^ 10 → |(h : ℤ) * z| ≤ 122880 * (h : ℤ) * (X : ℤ) ^ 10 := by
        intro z hz
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (h : ℤ))]
        have := mul_le_mul_of_nonneg_left hz (by omega : (0 : ℤ) ≤ (h : ℤ))
        linarith only [this, show (h : ℤ) * (122880 * (X : ℤ) ^ 10) = 122880 * (h : ℤ) * (X : ℤ) ^ 10 by ring]
      have h122_plain : ∀ z : ℤ, |z| ≤ 122880 * (X : ℤ) ^ 10 → |z| ≤ 122880 * (h : ℤ) * (X : ℤ) ^ 10 := by
        intro z hz
        have := mul_le_mul_of_nonneg_right hhZ (show (0 : ℤ) ≤ 122880 * (X : ℤ) ^ 10 by positivity)
        linarith only [hz, this, show (h : ℤ) * (122880 * (X : ℤ) ^ 10) = 122880 * (h : ℤ) * (X : ℤ) ^ 10 by ring]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h' := h122 c5 hc_bd.2.2.2.2.1; dsimp [a1]; linarith only [h', hhX10]
      · have h' := h122 c4 hc_bd.2.2.2.1; dsimp [b1]; linarith only [h', hhX10]
      · have h1 := h122 c3 hc_bd.2.2.1
        have h2 := h122_plain c6 hc_bd.2.2.2.2.2
        have h3 := abs_sub ((h : ℤ) * c3) c6
        dsimp [g1]; linarith only [h1, h2, h3, hhX10]
      · have h' := h122_plain c6 hc_bd.2.2.2.2.2; dsimp [a2]; rw [abs_neg]; linarith only [h', hhX10]
      · have h' := h122 c2 hc_bd.2.1; dsimp [b2]; rw [neg_mul, abs_neg]; linarith only [h', hhX10]
      · have h' := h122 c1 hc_bd.1; dsimp [g2]; rw [neg_mul, abs_neg]; linarith only [h', hhX10]
    have finish_4x4 : ∀ (T4 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (_hT4_sub : T4 ⊆ TFne)
        (d1 d2 d3 d4 : ℤ),
        (d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 ∨ d4 ≠ 0) →
        (|d1| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d2| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧
         |d3| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d4| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30) →
        (∀ t ∈ T4, d1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + d2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
          d3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + d4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) →
        ∃ Nd : ℕ, 1 ≤ Nd ∧ Nd ≤ 10 ^ 40 * h ^ 8 * X ^ 60 ∧
          (T4.card : ℝ) ≤ max (1 + (h : ℝ) ^ 3)
            (300 * (1 + 2 * (Nd.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) :=
      fun T4 hT4_sub d1 d2 d3 d4 hdne hd_bd hd_rel =>
        res_zero_finish_4x4 hX1 hU1 hV1 hh1 hMpos hUV2 hU8h hMUV hQ_sq_gt T4
          (Subset.trans hT4_sub (Subset.trans (filter_subset _ _) hT_sub_p))
          (fun t ht => hT_not3 t (mem_filter.mp (hT4_sub ht)).1) d1 d2 d3 d4 hdne hd_bd hd_rel
    -- Now split by whether m12 ≠ 0, m23 ≠ 0, or all m_ij = 0!
    set C0 : ℤ := 300000 * (h : ℤ) * (X : ℤ) ^ 10
    have hC0_nn : 0 ≤ C0 := by positivity
    have hm12_bd : |m12| ≤ 2 * C0 ^ 2 := by
      have h1 : |a1 * b2| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hcoeff_le.1 hcoeff_le.2.2.2.2.1 (abs_nonneg _) hC0_nn
      have h2 : |a2 * b1| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hcoeff_le.2.2.2.1 hcoeff_le.2.1 (abs_nonneg _) hC0_nn
      exact le_trans (abs_sub _ _) (by linarith)
    have hm13_bd : |m13| ≤ 2 * C0 ^ 2 := by
      have h1 : |a1 * g2| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hcoeff_le.1 hcoeff_le.2.2.2.2.2 (abs_nonneg _) hC0_nn
      have h2 : |a2 * g1| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hcoeff_le.2.2.2.1 hcoeff_le.2.2.1 (abs_nonneg _) hC0_nn
      exact le_trans (abs_sub _ _) (by linarith)
    have hm23_bd : |m23| ≤ 2 * C0 ^ 2 := by
      have h1 : |b1 * g2| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hcoeff_le.2.1 hcoeff_le.2.2.2.2.2 (abs_nonneg _) hC0_nn
      have h2 : |b2 * g1| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hcoeff_le.2.2.2.2.1 hcoeff_le.2.2.1 (abs_nonneg _) hC0_nn
      exact le_trans (abs_sub _ _) (by linarith)
    have h4C3 : 4 * C0 ^ 3 ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 := by
      dsimp [C0]
      have : 4 * (300000 * (h : ℤ) * (X : ℤ) ^ 10) ^ 3 = (4 * 300000 ^ 3) * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    by_cases hm12_ne : m12 ≠ 0
    · let TL0 := TFne.filter fun t => m12 * (t.2.1 : ℤ) + m13 * (t.2.2 : ℤ) = 0
      let TLne := TFne.filter fun t => m12 * (t.2.1 : ℤ) + m13 * (t.2.2 : ℤ) ≠ 0
      have hsplitL : TFne.card = TL0.card + TLne.card := (card_filter_add_card_filter_not _).symm
      have hTL0_le1 : TL0.card ≤ 1 :=
        card_linear_uv_le_one hUV2 TL0 (Subset.trans (filter_subset _ _) (Subset.trans (filter_subset _ _) hT_sub_d))
          (Or.inl hm12_ne) (fun t ht => (mem_filter.mp ht).2)
      set d1 : ℤ := b2 * m12 - a2 * m13
      set d2 : ℤ := a2 * m12
      set d3 : ℤ := -(b1 * m12 - a1 * m13)
      set d4 : ℤ := -a1 * m12
      have hdne : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 ∨ d4 ≠ 0 := by
        by_contra hall; push Not at hall
        have ha2_0 : a2 = 0 := (mul_eq_zero.mp hall.2.1).resolve_right hm12_ne
        have ha1_0 : a1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hall.2.2.2).resolve_right hm12_ne)
        exact hm12_ne (by dsimp [m12]; rw [ha1_0, ha2_0]; ring)
      have hd_bd : |d1| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d2| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧
          |d3| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d4| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 := by
        have hmul_bd : ∀ x y : ℤ, |x| ≤ C0 → |y| ≤ 2 * C0 ^ 2 → |x * y| ≤ 2 * C0 ^ 3 := by
          intro x y hx hy
          rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) hC0_nn).trans_eq (by ring)
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 := hmul_bd b2 m12 hcoeff_le.2.2.2.2.1 hm12_bd
          have h2 := hmul_bd a2 m13 hcoeff_le.2.2.2.1 hm13_bd
          exact le_trans (abs_sub _ _) (by linarith)
        · exact le_trans (hmul_bd a2 m12 hcoeff_le.2.2.2.1 hm12_bd) (by linarith)
        · rw [abs_neg]
          have h1 := hmul_bd b1 m12 hcoeff_le.2.1 hm12_bd
          have h2 := hmul_bd a1 m13 hcoeff_le.1 hm13_bd
          exact le_trans (abs_sub _ _) (by linarith)
        · dsimp [d4]; rw [neg_mul, abs_neg]
          exact le_trans (hmul_bd a1 m12 hcoeff_le.1 hm12_bd) (by linarith)
      have hd_rel : ∀ t ∈ TLne, d1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + d2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
          d3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + d4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0 := by
        intro t ht
        have htf := (mem_filter.mp ht).1
        have hLne := (mem_filter.mp ht).2
        have hQ := haQ2_eq t htf
        have hfac : (m12 * (t.2.1 : ℤ) + m13 * (t.2.2 : ℤ)) *
            (d1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + d2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
             d3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + d4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ))) = 0 := by
          dsimp [d1, d2, d3, d4]
          have hm_id0 : m12 * m23 - m13 ^ 2 = 0 := by linarith only [hm_eq]
          have hm_id1 : m12 * (b2 * m13 - a2 * m23 - g2 * m12) = 0 := by dsimp [m12, m13, m23]; ring
          have hm_id2 : m12 * (b1 * m13 - a1 * m23 - g1 * m12) = 0 := by dsimp [m12, m13, m23]; ring
          linear_combination m12 ^ 2 * hQ + ((t.1.1 : ℤ) * a2 - (t.1.2 : ℤ) * a1) * (t.2.2 : ℤ) ^ 2 * hm_id0 +
            ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) * hm_id1 - ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) * hm_id2
        exact (mul_eq_zero.mp hfac).resolve_left hLne
      obtain ⟨Nd, hNd1, hNd_hi, hTL_bd⟩ := finish_4x4 TLne (filter_subset _ _) d1 d2 d3 d4 hdne hd_bd hd_rel
      refine ⟨Nd, hNd1, hNd_hi, ?_⟩
      have hcardR : (T.card : ℝ) = (TF0.card : ℝ) + (TL0.card : ℝ) + (TLne.card : ℝ) := by
        have : T.card = TF0.card + TL0.card + TLne.card := by omega
        exact_mod_cast this
      have h4R : (TF0.card : ℝ) ≤ 4 := by exact_mod_cast hTF0_le4
      have h1R : (TL0.card : ℝ) ≤ 1 := by exact_mod_cast hTL0_le1
      linarith
    · by_cases hm23_ne : m23 ≠ 0
      · let TL0 := TFne.filter fun t => m13 * (t.2.1 : ℤ) + m23 * (t.2.2 : ℤ) = 0
        let TLne := TFne.filter fun t => m13 * (t.2.1 : ℤ) + m23 * (t.2.2 : ℤ) ≠ 0
        have hsplitL : TFne.card = TL0.card + TLne.card := (card_filter_add_card_filter_not _).symm
        have hTL0_le1 : TL0.card ≤ 1 :=
          card_linear_uv_le_one hUV2 TL0 (Subset.trans (filter_subset _ _) (Subset.trans (filter_subset _ _) hT_sub_d))
            (Or.inr hm23_ne) (fun t ht => (mem_filter.mp ht).2)
        set d1 : ℤ := g2 * m23
        set d2 : ℤ := b2 * m23 - g2 * m13
        set d3 : ℤ := -g1 * m23
        set d4 : ℤ := -(b1 * m23 - g1 * m13)
        have hdne : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 ∨ d4 ≠ 0 := by
          by_contra hall; push Not at hall
          have hg2_0 : g2 = 0 := (mul_eq_zero.mp hall.1).resolve_right hm23_ne
          have hg1_0 : g1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hall.2.2.1).resolve_right hm23_ne)
          exact hm23_ne (by dsimp [m23]; rw [hg1_0, hg2_0]; ring)
        have hd_bd : |d1| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d2| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧
            |d3| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 ∧ |d4| ≤ 10 ^ 18 * (h : ℤ) ^ 3 * (X : ℤ) ^ 30 := by
          have hmul_bd : ∀ x y : ℤ, |x| ≤ C0 → |y| ≤ 2 * C0 ^ 2 → |x * y| ≤ 2 * C0 ^ 3 := by
            intro x y hx hy
            rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) hC0_nn).trans_eq (by ring)
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact le_trans (hmul_bd g2 m23 hcoeff_le.2.2.2.2.2 hm23_bd) (by linarith)
          · have h1 := hmul_bd b2 m23 hcoeff_le.2.2.2.2.1 hm23_bd
            have h2 := hmul_bd g2 m13 hcoeff_le.2.2.2.2.2 hm13_bd
            exact le_trans (abs_sub _ _) (by linarith)
          · dsimp [d3]; rw [neg_mul, abs_neg]
            exact le_trans (hmul_bd g1 m23 hcoeff_le.2.2.1 hm23_bd) (by linarith)
          · rw [abs_neg]
            have h1 := hmul_bd b1 m23 hcoeff_le.2.1 hm23_bd
            have h2 := hmul_bd g1 m13 hcoeff_le.2.2.1 hm13_bd
            exact le_trans (abs_sub _ _) (by linarith)
        have hd_rel : ∀ t ∈ TLne, d1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + d2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
            d3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + d4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0 := by
          intro t ht
          have htf := (mem_filter.mp ht).1
          have hLne := (mem_filter.mp ht).2
          have hQ := haQ2_eq t htf
          have hfac : (m13 * (t.2.1 : ℤ) + m23 * (t.2.2 : ℤ)) *
              (d1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + d2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
               d3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + d4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ))) = 0 := by
            dsimp [d1, d2, d3, d4]
            have hm_id0 : m12 * m23 - m13 ^ 2 = 0 := by linarith only [hm_eq]
            have hm_id1 : m23 * (b2 * m13 - g2 * m12 - a2 * m23) = 0 := by dsimp [m12, m13, m23]; ring
            have hm_id2 : m23 * (b1 * m13 - g1 * m12 - a1 * m23) = 0 := by dsimp [m12, m13, m23]; ring
            linear_combination m23 ^ 2 * hQ + ((t.1.1 : ℤ) * g2 - (t.1.2 : ℤ) * g1) * (t.2.1 : ℤ) ^ 2 * hm_id0 +
              ((t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2) * hm_id1 - ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) * hm_id2
          exact (mul_eq_zero.mp hfac).resolve_left hLne
        obtain ⟨Nd, hNd1, hNd_hi, hTL_bd⟩ := finish_4x4 TLne (filter_subset _ _) d1 d2 d3 d4 hdne hd_bd hd_rel
        refine ⟨Nd, hNd1, hNd_hi, ?_⟩
        have hcardR : (T.card : ℝ) = (TF0.card : ℝ) + (TL0.card : ℝ) + (TLne.card : ℝ) := by
          have : T.card = TF0.card + TL0.card + TLne.card := by omega
          exact_mod_cast this
        have h4R : (TF0.card : ℝ) ≤ 4 := by exact_mod_cast hTF0_le4
        have h1R : (TL0.card : ℝ) ≤ 1 := by exact_mod_cast hTL0_le1
        linarith
      · -- m12 = 0 ∧ m23 = 0 => m13 = 0, so Q1 and Q2 are proportional!
        push Not at hm12_ne hm23_ne
        have hm13_0 : m13 = 0 := by
          rw [hm12_ne, zero_mul] at hm_eq; exact sq_eq_zero_iff.mp hm_eq
        by_cases hQ1_0 : a1 = 0 ∧ b1 = 0 ∧ g1 = 0
        · have hTFne_empty : TFne = ∅ := by
            ext t; simp only [TFne, mem_filter, notMem_empty, iff_false, not_and]
            intro htT hFne
            have hq := (quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)).1
            have ha_pos : (t.1.1 : ℤ) ≠ 0 := by
              have := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hT_sub_d htT)).1).1).1).1; omega
            have hQ1z : a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2 = 0 := by
              rw [hQ1_0.1, hQ1_0.2.1, hQ1_0.2.2]; ring
            change (t.1.1 : ℤ) * Fval t = _ at hq
            rw [hQ1z] at hq
            exact hFne ((mul_eq_zero.mp hq).resolve_left ha_pos)
          refine ⟨1, le_rfl, h1big, ?_⟩
          rw [hTFne_empty, card_empty, add_zero] at hsplitF
          have hTle4 : (T.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : T.card ≤ 4)
          have h0 : (0 : ℝ) ≤ max (1 + (h : ℝ) ^ 3)
              (300 * (1 + 2 * ((1 : ℕ).divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) :=
            le_trans (by positivity : (0 : ℝ) ≤ 1 + (h : ℝ) ^ 3) (le_max_left _ _)
          linarith
        · -- Some coeff of Q1 is nonzero; get l1 * b = l2 * a with l1 ≠ 0!
          have hex_prop : ∃ l1 l2 : ℤ, l1 ≠ 0 ∧ ∀ t ∈ TFne, l2 * (t.1.1 : ℤ) - l1 * (t.1.2 : ℤ) = 0 := by
            by_cases ha1_ne : a1 ≠ 0
            · refine ⟨a1, a2, ha1_ne, fun t ht => ?_⟩
              have htT := (mem_filter.mp ht).1
              have hFne := (mem_filter.mp ht).2
              have hq := quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)
              have hmul : (a2 * (t.1.1 : ℤ) - a1 * (t.1.2 : ℤ)) * Fval t = 0 := by
                have h1 : a2 * ((t.1.1 : ℤ) * Fval t) - a1 * ((t.1.2 : ℤ) * Fval t) =
                    a2 * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) -
                    a1 * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) := by
                  linear_combination a2 * hq.1 - a1 * hq.2.1
                have h2 : a2 * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) -
                    a1 * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) =
                    -(m12 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + m13 * (t.2.2 : ℤ) ^ 2) := by dsimp [m12, m13]; ring
                rw [h2, hm12_ne, hm13_0] at h1; linarith
              exact (mul_eq_zero.mp hmul).resolve_right hFne
            · by_cases hb1_ne : b1 ≠ 0
              · refine ⟨b1, b2, hb1_ne, fun t ht => ?_⟩
                have htT := (mem_filter.mp ht).1
                have hFne := (mem_filter.mp ht).2
                have hq := quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)
                have hmul : (b2 * (t.1.1 : ℤ) - b1 * (t.1.2 : ℤ)) * Fval t = 0 := by
                  have h1 : b2 * ((t.1.1 : ℤ) * Fval t) - b1 * ((t.1.2 : ℤ) * Fval t) =
                      b2 * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) -
                      b1 * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) := by
                    linear_combination b2 * hq.1 - b1 * hq.2.1
                  have h2 : b2 * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) -
                      b1 * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) =
                      m12 * (t.2.1 : ℤ) ^ 2 - m23 * (t.2.2 : ℤ) ^ 2 := by dsimp [m12, m23]; ring
                  rw [h2, hm12_ne, hm23_ne] at h1; linarith
                exact (mul_eq_zero.mp hmul).resolve_right hFne
              · have hg1_ne : g1 ≠ 0 := by push Not at ha1_ne hb1_ne; intro h0; exact hQ1_0 ⟨ha1_ne, hb1_ne, h0⟩
                refine ⟨g1, g2, hg1_ne, fun t ht => ?_⟩
                have htT := (mem_filter.mp ht).1
                have hFne := (mem_filter.mp ht).2
                have hq := quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)
                have hmul : (g2 * (t.1.1 : ℤ) - g1 * (t.1.2 : ℤ)) * Fval t = 0 := by
                  have h1 : g2 * ((t.1.1 : ℤ) * Fval t) - g1 * ((t.1.2 : ℤ) * Fval t) =
                      g2 * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) -
                      g1 * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) := by
                    linear_combination g2 * hq.1 - g1 * hq.2.1
                  have h2 : g2 * (a1 * (t.2.1 : ℤ) ^ 2 + b1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g1 * (t.2.2 : ℤ) ^ 2) -
                      g1 * (a2 * (t.2.1 : ℤ) ^ 2 + b2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) + g2 * (t.2.2 : ℤ) ^ 2) =
                      m13 * (t.2.1 : ℤ) ^ 2 + m23 * (t.2.1 : ℤ) * (t.2.2 : ℤ) := by dsimp [m13, m23]; ring
                  rw [h2, hm13_0, hm23_ne] at h1; linarith
                exact (mul_eq_zero.mp hmul).resolve_right hFne
          obtain ⟨l1, l2, hl1_ne, hprop⟩ := hex_prop
          have hle := case1_bound (c1 := l2) (c2 := 0) (c3 := -l1) (c4 := 0) hh1 hUV2 TFne
            (Subset.trans (filter_subset _ _) hT_sub_d)
            (Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr hl1_ne)))) (by ring)
            (fun t ht => by
              have hp := hprop t ht
              linear_combination (t.2.2 : ℤ) * hp)
          refine ⟨1, le_rfl, h1big, ?_⟩
          have hcardR : (T.card : ℝ) = (TF0.card : ℝ) + (TFne.card : ℝ) := by exact_mod_cast hsplitF
          have h4R : (TF0.card : ℝ) ≤ 4 := by exact_mod_cast hTF0_le4
          have hneR : (TFne.card : ℝ) ≤ 1 + (h : ℝ) ^ 3 := by exact_mod_cast hle
          have hmax := le_max_left (1 + (h : ℝ) ^ 3)
            (300 * (1 + 2 * ((1 : ℕ).divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)))
          linarith

private lemma case2_quartic_jarnik_bound {X U V h M idx : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hMpos : 0 < M)
    (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub_p : T ⊆ patchSet X U V h M idx)
    {c1 c2 c3 c4 c5 c6 : ℤ}
    (hRes_ne : let a1 : ℤ := (h : ℤ) * c5; let b1 : ℤ := (h : ℤ) * c4; let g1 : ℤ := (h : ℤ) * c3 - c6
      let a2 : ℤ := -c6; let b2 : ℤ := -(h : ℤ) * c2; let g2 : ℤ := -(h : ℤ) * c1
      (a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1) ≠ 0)
    (hnon4th : 8 * c3 * c5 ≠ 3 * c4 ^ 2 ∨ 6 * c2 * c5 ≠ c3 * c4 ∨
      24 * c1 * c5 + 3 * c2 * c4 ≠ 2 * c3 ^ 2 ∨ 6 * c1 * c4 ≠ c2 * c3 ∨ 8 * c1 * c3 ≠ 3 * c2 ^ 2)
    (hrel : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c5 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) + c6 = 0) :
    let a1 : ℤ := (h : ℤ) * c5; let b1 : ℤ := (h : ℤ) * c4; let g1 : ℤ := (h : ℤ) * c3 - c6
    let a2 : ℤ := -c6; let b2 : ℤ := -(h : ℤ) * c2; let g2 : ℤ := -(h : ℤ) * c1
    let Ndiv : ℕ := ((a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1)).natAbs
    (T.card : ℝ) ≤ 450 * (1 + 2 * (Ndiv.divisors.card : ℝ)) *
      (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
  classical
  intro a1 b1 g1 a2 b2 g2 Ndiv
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hT_sub_p ht)).1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  have hc15_ne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0 := by
    by_contra hall; push Not at hall
    rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2] at hnon4th
    rcases hnon4th with h | h | h | h | h <;> simp at h
  let Fval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    c5 * (t.2.1 : ℤ) ^ 4 + c4 * (t.2.1 : ℤ) ^ 3 * (t.2.2 : ℤ) +
    c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) ^ 2 + c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 3 + c1 * (t.2.2 : ℤ) ^ 4
  let Mpos : Finset ℤ := (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
  have hMpos_card : (Mpos.card : ℝ) ≤ 2 * (Ndiv.divisors.card : ℝ) := by
    have hnat : Mpos.card ≤ 2 * Ndiv.divisors.card := by
      calc Mpos.card ≤ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card +
            (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
        _ ≤ Ndiv.divisors.card + Ndiv.divisors.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * Ndiv.divisors.card := by ring
    exact_mod_cast hnat
  let T0 := T.filter fun t => Fval t = 0
  let T1 := T.filter fun t => Fval t ≠ 0
  have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  have hT0_card : T0.card ≤ 4 :=
    card_quartic_zero_le_four hU1 hV1 hUV2 hc15_ne T0 (Subset.trans (filter_subset _ _) hT_sub_d)
      (fun t ht => (mem_filter.mp ht).2)
  have hcov : T1 ⊆ Mpos.biUnion fun R => T1.filter fun t => Fval t = R := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hFne := (mem_filter.mp ht).2
    have hmem := (quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)).2.2 hRes_ne
    rcases hmem with h0 | hdvd
    · exact False.elim (hFne h0)
    · have hR_in : Fval t ∈ Mpos := by
        rcases lt_or_gt_of_ne hFne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(Fval t).natAbs, hdvd, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(Fval t).natAbs, hdvd, by omega⟩)
      exact mem_biUnion.mpr ⟨Fval t, hR_in, mem_filter.mpr ⟨ht, rfl⟩⟩
  have hfib : ∀ R ∈ Mpos, ((T1.filter fun t => Fval t = R).card : ℝ) ≤
      44 + 405 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro R _
    set F := T1.filter fun t => Fval t = R
    by_cases hR0 : R = 0
    · have hFempty : F = ∅ := by
        ext t; simp only [F, mem_filter, notMem_empty, iff_false, not_and]
        intro ht1 hReq; exact (mem_filter.mp ht1).2 (hReq.trans hR0)
      rw [hFempty, card_empty, Nat.cast_zero]; positivity
    · have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2) F := by
        intro t1 ht1 t2 ht2 h2eq
        have hd1 := hT_sub_d (mem_filter.mp (mem_filter.mp ht1).1).1
        have hd2 := hT_sub_d (mem_filter.mp (mem_filter.mp ht2).1).1
        exact diagSet_unique_ab hUV2 hd1 hd2 (congrArg Prod.fst h2eq) (congrArg Prod.snd h2eq)
      set S := F.image (fun t => t.2)
      have hcard_eq : F.card = S.card := (card_image_iff.mpr hinj).symm
      have hS_bd : (S.card : ℝ) ≤ 44 + 270 * ((3 * (U : ℝ) / (M : ℝ)) * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
        apply card_non4th_quartic_sector hR0 hnon4th hU1 hV1 (by positivity : 0 < 3 * (U : ℝ) / (M : ℝ)) S
        intro uv huv
        rcases mem_image.mp huv with ⟨t, htF, rfl⟩
        have ht1 := (mem_filter.mp htF).1
        have hReq : Fval t = R := (mem_filter.mp htF).2
        have htp := hT_sub_p (mem_filter.mp ht1).1
        rcases mem_filter.mp htp with ⟨htd, hr_lo, hr_hi⟩
        rcases mem_product.mp (mem_product.mp (mem_filter.mp htd).1).2 with ⟨hu_m, hv_m⟩
        have hu_ico := mem_Ico.mp hu_m
        have hv_ico := mem_Ico.mp hv_m
        have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast (show 0 < t.2.2 by omega)
        have hv_hiR : (t.2.2 : ℝ) < 2 * (V : ℝ) := by exact_mod_cast hv_ico.2
        have hu_err : |(t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ)| ≤ 3 * (U : ℝ) / (M : ℝ) := by
          have h1 : 0 ≤ (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx := by linarith only [hr_lo]
          have h2 : (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx ≤ patchW U V M := by linarith only [hr_hi]
          have h3 : (t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ) =
              ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ) := by field_simp [hv_pos.ne']
          rw [h3, abs_of_nonneg (mul_nonneg h1 hv_pos.le)]
          calc
            ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ)
              ≤ patchW U V M * (2 * (V : ℝ)) := mul_le_mul h2 hv_hiR.le hv_pos.le hWI_pos.le
            _ = 3 * (U : ℝ) / (M : ℝ) := by dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
        exact ⟨hu_ico.1, hu_ico.2, hv_ico.1, hv_ico.2, hu_err, hReq⟩
      have h3pow : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 2 := by
        have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
      have hrew : ((3 * (U : ℝ) / (M : ℝ)) * (V : ℝ)) ^ ((1 : ℝ) / 3) =
          (3 : ℝ) ^ ((1 : ℝ) / 3) * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
        have : (3 * (U : ℝ) / (M : ℝ)) * (V : ℝ) = 3 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) := by ring
        rw [this, Real.mul_rpow (by norm_num) (by positivity)]
      rw [hcard_eq]; rw [hrew] at hS_bd
      nlinarith [h3pow, hS_bd, show (0 : ℝ) ≤ ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
  have hT1_bd : (T1.card : ℝ) ≤ (2 * (Ndiv.divisors.card : ℝ)) *
      (44 + 405 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
    have h1 : (T1.card : ℝ) ≤ ∑ R ∈ Mpos, ((T1.filter fun t => Fval t = R).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    calc
      (T1.card : ℝ) ≤ ∑ _R ∈ Mpos, (44 + 405 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        h1.trans (sum_le_sum hfib)
      _ = (Mpos.card : ℝ) * (44 + 405 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Ndiv.divisors.card : ℝ)) * (44 + 405 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hMpos_card (by positivity)
  have hsplitR : (T.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hsplit
  have hT0R : (T0.card : ℝ) ≤ 4 := by exact_mod_cast hT0_card
  set Z : ℝ := ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)
  have hZnn : 0 ≤ Z := by positivity
  have hτnn : (0 : ℝ) ≤ (Ndiv.divisors.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hsplitR, hT0R, hT1_bd, hZnn, hτnn]

private lemma quartic_perfect_4th_extract {c1 c2 c3 c4 c5 : ℤ}
    (hc5 : c5 ≠ 0) (hc1 : c1 ≠ 0)
    (h1 : 8 * c3 * c5 = 3 * c4 ^ 2)
    (h2 : 6 * c2 * c5 = c3 * c4)
    (h3 : 24 * c1 * c5 + 3 * c2 * c4 = 2 * c3 ^ 2) :
    ∃ (p q : ℕ) (σ lam : ℤ), 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ (σ = 1 ∨ σ = -1) ∧ lam ≠ 0 ∧
      c5 = lam * (p : ℤ) ^ 4 ∧ c4 = 4 * σ * lam * (p : ℤ) ^ 3 * (q : ℤ) ∧
      c3 = 6 * lam * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 ∧ c2 = 4 * σ * lam * (p : ℤ) * (q : ℤ) ^ 3 ∧
      c1 = lam * (q : ℤ) ^ 4 := by
  have hc4 : c4 ≠ 0 := by
    intro h0; rw [h0] at h1
    have hc3 : c3 = 0 := (mul_eq_zero.mp (show (8 * c5) * c3 = 0 by linarith)).resolve_left (by omega)
    rw [h0, hc3] at h3
    exact hc1 ((mul_eq_zero.mp (show (24 * c5) * c1 = 0 by linarith)).resolve_left (by omega))
  have h2_id : 16 * c5 ^ 2 * c2 = c4 ^ 3 := by
    have hmul : 3 * (16 * c5 ^ 2 * c2) = 3 * c4 ^ 3 := by
      linear_combination 8 * c5 * h2 + c4 * h1
    omega
  have h3_id : 256 * c5 ^ 3 * c1 = c4 ^ 4 := by
    have hmul : 3 * (256 * c5 ^ 3 * c1) = 3 * c4 ^ 4 := by
      linear_combination 32 * c5 ^ 2 * h3 - 6 * c4 * h2_id + (8 * c3 * c5 + 3 * c4 ^ 2) * h1
    omega
  set g : ℕ := Int.gcd (4 * c5) c4
  have hg_pos : 1 ≤ g := by
    have : g ≠ 0 := fun h0 => hc4 (Int.gcd_eq_zero_iff.mp h0).2
    omega
  have hg_dvd5 : (g : ℤ) ∣ 4 * c5 := Int.gcd_dvd_left (4 * c5) c4
  have hg_dvd4 : (g : ℤ) ∣ c4 := Int.gcd_dvd_right (4 * c5) c4
  set p : ℕ := (4 * c5).natAbs / g
  set q : ℕ := c4.natAbs / g
  have hgp : g * p = (4 * c5).natAbs := Nat.mul_div_cancel' (Int.natCast_dvd.mp hg_dvd5)
  have hgq : g * q = c4.natAbs := Nat.mul_div_cancel' (Int.natCast_dvd.mp hg_dvd4)
  have hp1 : 1 ≤ p := by
    have hne5 : (4 * c5).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · rw [hp0, mul_zero] at hgp; exact absurd hgp.symm hne5
    · exact hp_pos
  have hq1 : 1 ≤ q := by
    have hne4 : c4.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc4
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · rw [hq0, mul_zero] at hgq; exact absurd hgq.symm hne4
    · exact hq_pos
  have hcop : Nat.Coprime p q := by
    have hg_eq : Nat.gcd (g * p) (g * q) = g := by rw [hgp, hgq]; rfl
    rw [Nat.gcd_mul_left] at hg_eq
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  set s5 : ℤ := if 0 < 4 * c5 then 1 else -1
  set s4 : ℤ := if 0 < c4 then 1 else -1
  set σ : ℤ := s5 * s4
  have hs5_sq : s5 ^ 2 = 1 := by dsimp [s5]; split_ifs <;> norm_num
  have hs4_sq : s4 ^ 2 = 1 := by dsimp [s4]; split_ifs <;> norm_num
  have hσ_or : σ = 1 ∨ σ = -1 := by dsimp [σ, s5, s4]; split_ifs <;> norm_num
  have h4c5_eq : 4 * c5 = s5 * (g : ℤ) * (p : ℤ) := by
    have hgpZ : (g : ℤ) * (p : ℤ) = ((4 * c5).natAbs : ℤ) := by exact_mod_cast hgp
    dsimp [s5]; split_ifs with hpos
    · rw [one_mul, hgpZ, Int.natAbs_of_nonneg (by omega)]
    · rw [show (-1 : ℤ) * (g : ℤ) * (p : ℤ) = -((g : ℤ) * (p : ℤ)) by ring, hgpZ,
        ← Int.abs_eq_natAbs, abs_of_neg (by omega), neg_neg]
  have hc4_eq : c4 = s4 * (g : ℤ) * (q : ℤ) := by
    have hgqZ : (g : ℤ) * (q : ℤ) = (c4.natAbs : ℤ) := by exact_mod_cast hgq
    dsimp [s4]; split_ifs with hpos
    · rw [one_mul, hgqZ, Int.natAbs_of_nonneg (by omega)]
    · rw [show (-1 : ℤ) * (g : ℤ) * (q : ℤ) = -((g : ℤ) * (q : ℤ)) by ring, hgqZ,
        ← Int.abs_eq_natAbs, abs_of_neg (by omega), neg_neg]
  have hp4_c1 : (p : ℤ) ^ 4 * c1 = c5 * (q : ℤ) ^ 4 := by
    have hmul : (g : ℤ) ^ 4 * ((p : ℤ) ^ 4 * c1) = (g : ℤ) ^ 4 * (c5 * (q : ℤ) ^ 4) := by
      have h4_4 : (4 * c5) ^ 4 = (s5 * (g : ℤ) * (p : ℤ)) ^ 4 := by rw [h4c5_eq]
      have hc4_4 : c4 ^ 4 = (s4 * (g : ℤ) * (q : ℤ)) ^ 4 := by rw [hc4_eq]
      have hs5_4 : s5 ^ 4 = 1 := by linear_combination (s5 ^ 2 + 1) * hs5_sq
      have hs4_4 : s4 ^ 4 = 1 := by linear_combination (s4 ^ 2 + 1) * hs4_sq
      linear_combination c5 * h3_id - c1 * h4_4 - c1 * (g : ℤ) ^ 4 * (p : ℤ) ^ 4 * hs5_4 +
        c5 * hc4_4 + c5 * (g : ℤ) ^ 4 * (q : ℤ) ^ 4 * hs4_4
    exact mul_left_cancel₀ (by positivity : (g : ℤ) ^ 4 ≠ 0) hmul
  have hp4_dvd_c5 : (p : ℤ) ^ 4 ∣ c5 := by
    have hcop4 : IsCoprime ((p : ℤ) ^ 4) ((q : ℤ) ^ 4) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := hcop.pow 4 4
      simpa [Int.gcd, Int.natAbs_pow, Int.natAbs_natCast] using this.gcd_eq_one
    exact hcop4.dvd_of_dvd_mul_right ⟨c1, by linarith only [hp4_c1]⟩
  rcases hp4_dvd_c5 with ⟨lam, hlam⟩
  have hlam_ne : lam ≠ 0 := by intro h0; rw [h0, mul_zero] at hlam; exact hc5 hlam
  have hpZ_ne : (p : ℤ) ≠ 0 := by omega
  have hc5_eq : c5 = lam * (p : ℤ) ^ 4 := by linarith only [hlam]
  have hc1_eq : c1 = lam * (q : ℤ) ^ 4 := by
    have : (p : ℤ) ^ 4 * c1 = (p : ℤ) ^ 4 * (lam * (q : ℤ) ^ 4) := by rw [hp4_c1, hc5_eq]; ring
    exact mul_left_cancel₀ (pow_ne_zero 4 hpZ_ne) this
  have hc4_final : c4 = 4 * σ * lam * (p : ℤ) ^ 3 * (q : ℤ) := by
    have h1' : (p : ℤ) * c4 = (p : ℤ) * (4 * σ * lam * (p : ℤ) ^ 3 * (q : ℤ)) := by
      have : (p : ℤ) * c4 = s4 * (g : ℤ) * (p : ℤ) * (q : ℤ) := by rw [hc4_eq]; ring
      rw [this]
      have hs5s4 : s4 = s5 * σ := by dsimp [σ]; linear_combination -s4 * hs5_sq
      rw [hs5s4]
      linear_combination (σ * (q : ℤ)) * h4c5_eq.symm + 4 * σ * (q : ℤ) * hc5_eq
    exact mul_left_cancel₀ hpZ_ne h1'
  have hc3_final : c3 = 6 * lam * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
    have hσ2 : σ ^ 2 = 1 := by rcases hσ_or with h | h <;> rw [h] <;> norm_num
    have : (8 * c5) * c3 = (8 * c5) * (6 * lam * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) := by
      have h1' : 8 * c5 * c3 = 3 * c4 ^ 2 := by linarith only [h1]
      rw [h1', hc4_final, hc5_eq]
      linear_combination 48 * lam ^ 2 * (p : ℤ) ^ 6 * (q : ℤ) ^ 2 * hσ2
    exact mul_left_cancel₀ (by omega : 8 * c5 ≠ 0) this
  have hc2_final : c2 = 4 * σ * lam * (p : ℤ) * (q : ℤ) ^ 3 := by
    have : (6 * c5) * c2 = (6 * c5) * (4 * σ * lam * (p : ℤ) * (q : ℤ) ^ 3) := by
      have h2' : 6 * c5 * c2 = c3 * c4 := by linarith only [h2]
      rw [h2', hc3_final, hc4_final, hc5_eq]; ring
    exact mul_left_cancel₀ (by omega : 6 * c5 ≠ 0) this
  exact ⟨p, q, σ, lam, hp1, hq1, hcop, hσ_or, hlam_ne, hc5_eq, hc4_final, hc3_final, hc2_final, hc1_eq⟩

private lemma quadratic_second_diff_card {A_hi p : ℕ} (hp : 1 ≤ p)
    {d K0 B0 C0 : ℤ} (hK0 : K0 ≠ 0)
    (S : Finset (ℕ × ℕ))
    (hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)))
    (hA_bd : ∀ av ∈ S, 1 ≤ av.1 ∧ av.1 ≤ A_hi)
    (hstep : ∀ av1 ∈ S, ∀ av2 ∈ S, av1.2 ≤ av2.2 → p ∣ av2.2 - av1.2)
    (hquad : ∀ av ∈ S, (av.1 : ℤ) * d ^ 4 = K0 * (av.2 : ℤ) ^ 2 + B0 * (av.2 : ℤ) + C0) :
    (S.card : ℝ) ≤ 2 + 2 * Real.sqrt (A_hi : ℝ) * (d : ℝ) ^ 2 / (p : ℝ) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  by_cases hsmall : S.card ≤ 2
  · have h1 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hsmall
    have h2 : (0 : ℝ) ≤ 2 * Real.sqrt (A_hi : ℝ) * (d : ℝ) ^ 2 / (p : ℝ) := by positivity
    linarith
  · set Vset := S.image Prod.snd
    have hVcard : Vset.card = S.card := card_image_iff.mpr hinj
    let ord := Vset.orderEmbOfFin hVcard
    have hord_mem : ∀ i : Fin S.card, ord i ∈ Vset := fun i => Finset.orderEmbOfFin_mem Vset hVcard i
    have hord_mono : StrictMono ord := ord.strictMono
    have hex_av : ∀ i : Fin S.card, ∃ av ∈ S, av.2 = ord i := by
      intro i; rcases mem_image.mp (hord_mem i) with ⟨av, hav, heq⟩; exact ⟨av, hav, heq⟩
    choose pt hpt_mem hpt_v using hex_av
    have hgap : ∀ (i j : ℕ) (hi : i < S.card) (hj : j < S.card), i ≤ j →
        (j - i) * p ≤ ord ⟨j, hj⟩ - ord ⟨i, hi⟩ := by
      intro i j hi hj hij
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; simp
      | succ k ih =>
        by_cases hik : i = k + 1
        · subst hik; simp
        · have hik' : i ≤ k := by omega
          have hk : k < S.card := by omega
          have h1 := ih hk hik'
          have hlt : ord ⟨k, hk⟩ < ord ⟨k + 1, hj⟩ := hord_mono (Fin.mk_lt_mk.mpr (by omega))
          have hdvd : p ∣ ord ⟨k + 1, hj⟩ - ord ⟨k, hk⟩ := by
            rw [← hpt_v ⟨k + 1, hj⟩, ← hpt_v ⟨k, hk⟩]
            exact hstep _ (hpt_mem _) _ (hpt_mem _) (by rw [hpt_v, hpt_v]; exact le_of_lt hlt)
          have hpos : 0 < ord ⟨k + 1, hj⟩ - ord ⟨k, hk⟩ := by omega
          have hgep : p ≤ ord ⟨k + 1, hj⟩ - ord ⟨k, hk⟩ := Nat.le_of_dvd hpos hdvd
          have hle_ik : ord ⟨i, hi⟩ ≤ ord ⟨k, hk⟩ := hord_mono.monotone (Fin.mk_le_mk.mpr hik')
          have hsub : (k + 1 - i) * p = (k - i) * p + p := by
            have : k + 1 - i = (k - i) + 1 := by omega
            rw [this, Nat.add_mul, one_mul]
          omega
    let m := S.card
    let r := (m - 1) / 2
    have hm3 : 3 ≤ m := by dsimp [m]; omega
    have hr1 : 1 ≤ r := by dsimp [r, m]; omega
    have h1_lt : r < S.card := by dsimp [r, m]; omega
    have h2_lt : m - 1 < S.card := by dsimp [m]; omega
    set v1 := ord ⟨0, by omega⟩
    set v2 := ord ⟨r, h1_lt⟩
    set v3 := ord ⟨m - 1, h2_lt⟩
    set a1 := (pt ⟨0, by omega⟩).1
    set a2 := (pt ⟨r, h1_lt⟩).1
    set a3 := (pt ⟨m - 1, h2_lt⟩).1
    have hgap1 : r * p ≤ v2 - v1 := by simpa [v1, v2] using hgap 0 r (by omega) h1_lt (by omega)
    have hgap2 : r * p ≤ v3 - v2 := by
      have := hgap r (m - 1) h1_lt h2_lt (by omega)
      have hle : r ≤ m - 1 - r := by omega
      exact le_trans (Nat.mul_le_mul_right p hle) this
    have hv12 : v1 < v2 := hord_mono (Fin.mk_lt_mk.mpr (by omega))
    have hv23 : v2 < v3 := hord_mono (Fin.mk_lt_mk.mpr (by omega))
    have hq1 := hquad _ (hpt_mem ⟨0, by omega⟩)
    have hq2 := hquad _ (hpt_mem ⟨r, h1_lt⟩)
    have hq3 := hquad _ (hpt_mem ⟨m - 1, h2_lt⟩)
    rw [hpt_v] at hq1 hq2 hq3
    have hid : K0 * (((v3 : ℤ) - (v2 : ℤ)) * ((v2 : ℤ) - (v1 : ℤ)) * ((v3 : ℤ) - (v1 : ℤ))) =
        d ^ 4 * (((v3 : ℤ) - (v2 : ℤ)) * ((a1 : ℤ) - (a2 : ℤ)) +
          ((v2 : ℤ) - (v1 : ℤ)) * ((a3 : ℤ) - (a2 : ℤ))) := by
      linear_combination -((v3 : ℤ) - (v2 : ℤ)) * (hq1 - hq2) - ((v2 : ℤ) - (v1 : ℤ)) * (hq3 - hq2)
    have ha1_bd := hA_bd _ (hpt_mem ⟨0, by omega⟩)
    have ha2_bd := hA_bd _ (hpt_mem ⟨r, h1_lt⟩)
    have ha3_bd := hA_bd _ (hpt_mem ⟨m - 1, h2_lt⟩)
    have hdiff12 : |(a1 : ℤ) - (a2 : ℤ)| ≤ (A_hi : ℤ) := by rw [abs_le]; constructor <;> omega
    have hdiff32 : |(a3 : ℤ) - (a2 : ℤ)| ≤ (A_hi : ℤ) := by rw [abs_le]; constructor <;> omega
    have hK0_ge1 : (1 : ℤ) ≤ |K0| := Int.one_le_abs hK0
    have hprod_pos : (0 : ℤ) < ((v3 : ℤ) - (v2 : ℤ)) * ((v2 : ℤ) - (v1 : ℤ)) * ((v3 : ℤ) - (v1 : ℤ)) := by
      have : (0 : ℤ) < (v3 : ℤ) - (v2 : ℤ) := by omega
      have : (0 : ℤ) < (v2 : ℤ) - (v1 : ℤ) := by omega
      have : (0 : ℤ) < (v3 : ℤ) - (v1 : ℤ) := by omega
      positivity
    have hLHS : ((v3 : ℤ) - (v2 : ℤ)) * ((v2 : ℤ) - (v1 : ℤ)) * ((v3 : ℤ) - (v1 : ℤ)) ≤
        |K0 * (((v3 : ℤ) - (v2 : ℤ)) * ((v2 : ℤ) - (v1 : ℤ)) * ((v3 : ℤ) - (v1 : ℤ)))| := by
      rw [abs_mul, abs_of_pos hprod_pos]
      exact le_mul_of_one_le_left hprod_pos.le hK0_ge1
    have hRHS : |d ^ 4 * (((v3 : ℤ) - (v2 : ℤ)) * ((a1 : ℤ) - (a2 : ℤ)) +
          ((v2 : ℤ) - (v1 : ℤ)) * ((a3 : ℤ) - (a2 : ℤ)))| ≤
        d ^ 4 * ((A_hi : ℤ) * ((v3 : ℤ) - (v1 : ℤ))) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ d ^ 4 by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : |((v3 : ℤ) - (v2 : ℤ)) * ((a1 : ℤ) - (a2 : ℤ))| ≤ ((v3 : ℤ) - (v2 : ℤ)) * (A_hi : ℤ) := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (v3 : ℤ) - (v2 : ℤ))]
        exact mul_le_mul_of_nonneg_left hdiff12 (by omega)
      have h2 : |((v2 : ℤ) - (v1 : ℤ)) * ((a3 : ℤ) - (a2 : ℤ))| ≤ ((v2 : ℤ) - (v1 : ℤ)) * (A_hi : ℤ) := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (v2 : ℤ) - (v1 : ℤ))]
        exact mul_le_mul_of_nonneg_left hdiff32 (by omega)
      exact le_trans (abs_add_le _ _) (by linarith)
    have hcomb : ((v3 : ℤ) - (v2 : ℤ)) * ((v2 : ℤ) - (v1 : ℤ)) * ((v3 : ℤ) - (v1 : ℤ)) ≤
        (d ^ 4 * (A_hi : ℤ)) * ((v3 : ℤ) - (v1 : ℤ)) := by
      rw [hid] at hLHS; linarith
    have hcancel : ((v3 : ℤ) - (v2 : ℤ)) * ((v2 : ℤ) - (v1 : ℤ)) ≤ d ^ 4 * (A_hi : ℤ) :=
      le_of_mul_le_mul_right hcomb (by omega : (0 : ℤ) < (v3 : ℤ) - (v1 : ℤ))
    have hrp_sq : ((r : ℤ) * (p : ℤ)) ^ 2 ≤ d ^ 4 * (A_hi : ℤ) := by
      have hg1Z : (r : ℤ) * (p : ℤ) ≤ (v2 : ℤ) - (v1 : ℤ) := by
        have : ((r * p : ℕ) : ℤ) ≤ ((v2 - v1 : ℕ) : ℤ) := by exact_mod_cast hgap1
        push_cast at this; omega
      have hg2Z : (r : ℤ) * (p : ℤ) ≤ (v3 : ℤ) - (v2 : ℤ) := by
        have : ((r * p : ℕ) : ℤ) ≤ ((v3 - v2 : ℕ) : ℤ) := by exact_mod_cast hgap2
        push_cast at this; omega
      rw [sq]
      exact le_trans (mul_le_mul hg2Z hg1Z (by positivity) (by omega)) hcancel
    have hm2_le : ((m : ℝ) - 2) * (p : ℝ) ≤ 2 * Real.sqrt (A_hi : ℝ) * (d : ℝ) ^ 2 := by
      have hsq : (((m : ℝ) - 2) * (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt (A_hi : ℝ) * (d : ℝ) ^ 2) ^ 2 := by
        have hm2_r : (m : ℝ) - 2 ≤ 2 * (r : ℝ) := by
          have : m - 2 ≤ 2 * r := by omega
          have hR : ((m - 2 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast this
          have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
          rw [hsub] at hR; push_cast at hR; linarith
        have hrpR : ((r : ℝ) * (p : ℝ)) ^ 2 ≤ (d : ℝ) ^ 4 * (A_hi : ℝ) := by exact_mod_cast hrp_sq
        have hsqrt : (Real.sqrt (A_hi : ℝ)) ^ 2 = (A_hi : ℝ) := Real.sq_sqrt (Nat.cast_nonneg A_hi)
        have h1 : (((m : ℝ) - 2) * (p : ℝ)) ^ 2 ≤ (2 * (r : ℝ) * (p : ℝ)) ^ 2 := by
          have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          apply pow_le_pow_left₀ (mul_nonneg (by linarith only [h2m]) hpR.le)
          exact mul_le_mul_of_nonneg_right hm2_r hpR.le
        have h2 : (2 * Real.sqrt (A_hi : ℝ) * (d : ℝ) ^ 2) ^ 2 = 4 * ((d : ℝ) ^ 4 * (A_hi : ℝ)) := by
          calc
            (2 * Real.sqrt (A_hi : ℝ) * (d : ℝ) ^ 2) ^ 2 = 4 * (Real.sqrt (A_hi : ℝ)) ^ 2 * (d : ℝ) ^ 4 := by ring
            _ = 4 * (A_hi : ℝ) * (d : ℝ) ^ 4 := by rw [hsqrt]
            _ = 4 * ((d : ℝ) ^ 4 * (A_hi : ℝ)) := by ring
        rw [h2]; linarith [h1, show (2 * (r : ℝ) * (p : ℝ)) ^ 2 = 4 * ((r : ℝ) * (p : ℝ)) ^ 2 by ring, hrpR]
      have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      exact (pow_le_pow_iff_left₀ (mul_nonneg (by linarith only [h2m]) hpR.le)
        (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    have hdiv := (le_div_iff₀ hpR).mpr hm2_le
    linarith

private lemma patch_width_line_card {X U V h M idx p q : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hMpos : 0 < M) (hp1 : 1 ≤ p) (hcop : Nat.Coprime p q)
    (hUV2 : X ≤ (U * V) ^ 2)
    {σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : d ≠ 0)
    (F : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hF_sub : F ⊆ patchSet X U V h M idx)
    (hline : ∀ t ∈ F, (q : ℤ) * (t.2.2 : ℤ) + σ * (p : ℤ) * (t.2.1 : ℤ) = d) :
    (F.card : ℝ) ≤ 1 + 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * |(d : ℝ)|) := by
  classical
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hdR_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  by_cases hF1 : F.card ≤ 1
  · have h1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF1
    have h2 : (0 : ℝ) ≤ 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * |(d : ℝ)|) := by positivity
    linarith
  · have hF_d : F ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hF_sub ht)).1
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hinj_v : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2.2) F := by
      intro t1 ht1 t2 ht2 hv
      have hl1 := hline t1 ht1
      have hl2 := hline t2 ht2
      dsimp at hv; rw [hv] at hl1
      have huZ : (t1.2.1 : ℤ) = (t2.2.1 : ℤ) := by
        have : (σ * (p : ℤ)) * ((t1.2.1 : ℤ) - (t2.2.1 : ℤ)) = 0 := by linarith
        have hne : σ * (p : ℤ) ≠ 0 := mul_ne_zero hσ_ne (by omega)
        linarith only [(mul_eq_zero.mp this).resolve_left hne]
      exact diagSet_unique_ab hUV2 (hF_d ht1) (hF_d ht2) (by exact_mod_cast huZ) hv
    set Vset := F.image (fun t => t.2.2)
    have hVcard : Vset.card = F.card := card_image_iff.mpr hinj_v
    have hVne : Vset.Nonempty := Finset.card_pos.mp (by omega)
    set vmin := Vset.min' hVne
    set vmax := Vset.max' hVne
    rcases mem_image.mp (Finset.min'_mem Vset hVne) with ⟨t1, ht1, hv1_eq⟩
    rcases mem_image.mp (Finset.max'_mem Vset hVne) with ⟨t2, ht2, hv2_eq⟩
    have hv_step : ∀ v ∈ Vset, p ∣ v - vmin := by
      intro v hv
      rcases mem_image.mp hv with ⟨t, ht, rfl⟩
      have hle : t1.2.2 ≤ t.2.2 := by rw [hv1_eq]; exact Finset.min'_le Vset t.2.2 hv
      have h1 := hline t1 ht1
      have h2 := hline t ht
      have hdiff : (q : ℤ) * ((t.2.2 - t1.2.2 : ℕ) : ℤ) = (p : ℤ) * (σ * ((t1.2.1 : ℤ) - (t.2.1 : ℤ))) := by
        have : ((t.2.2 - t1.2.2 : ℕ) : ℤ) = (t.2.2 : ℤ) - (t1.2.2 : ℤ) := by omega
        rw [this]; linear_combination h2 - h1
      have hp_dvd : (p : ℤ) ∣ (q : ℤ) * ((t.2.2 - t1.2.2 : ℕ) : ℤ) := ⟨σ * ((t1.2.1 : ℤ) - (t.2.1 : ℤ)), hdiff⟩
      have hp_dvdN : p ∣ q * (t.2.2 - t1.2.2) := by exact_mod_cast hp_dvd
      dsimp [vmin]; rw [← hv1_eq]
      exact hcop.dvd_of_dvd_mul_left hp_dvdN
    have hcard_le : (F.card - 1) * p ≤ vmax - vmin := by
      let g (v : ℕ) : ℕ := (v - vmin) / p
      have hginj : Set.InjOn g Vset := by
        intro a ha b hb heq
        have hda := hv_step a ha
        have hdb := hv_step b hb
        have hla : vmin ≤ a := Finset.min'_le Vset a ha
        have hlb : vmin ≤ b := Finset.min'_le Vset b hb
        have h1 : a - vmin = p * g a := (Nat.mul_div_cancel' hda).symm
        have h2 : b - vmin = p * g b := (Nat.mul_div_cancel' hdb).symm
        rw [heq] at h1; omega
      have himg : Vset.image g ⊆ Icc 0 ((vmax - vmin) / p) := by
        intro y hy
        rcases mem_image.mp hy with ⟨v, hv, rfl⟩
        have hle : v ≤ vmax := Finset.le_max' Vset v hv
        exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
      have hle_div : F.card ≤ (vmax - vmin) / p + 1 := by
        calc F.card = Vset.card := hVcard.symm
          _ = (Vset.image g).card := (card_image_iff.mpr hginj).symm
          _ ≤ (Icc 0 ((vmax - vmin) / p)).card := card_le_card himg
          _ = (vmax - vmin) / p + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
      have hle' : F.card - 1 ≤ (vmax - vmin) / p := by omega
      exact le_trans (Nat.mul_le_mul_right p hle') (Nat.div_mul_le_self (vmax - vmin) p)
    have hcross : σ * (p : ℤ) * ((t2.2.1 : ℤ) * (t1.2.2 : ℤ) - (t1.2.1 : ℤ) * (t2.2.2 : ℤ)) =
        d * ((t1.2.2 : ℤ) - (t2.2.2 : ℤ)) := by
      linear_combination (t1.2.2 : ℤ) * hline t2 ht2 - (t2.2.2 : ℤ) * hline t1 ht1
    have hcrossR : (p : ℝ) * |((t2.2.1 : ℝ) * (t1.2.2 : ℝ) - (t1.2.1 : ℝ) * (t2.2.2 : ℝ))| =
        |(d : ℝ)| * ((vmax : ℝ) - (vmin : ℝ)) := by
      have h1 : (σ : ℝ) * (p : ℝ) * ((t2.2.1 : ℝ) * (t1.2.2 : ℝ) - (t1.2.1 : ℝ) * (t2.2.2 : ℝ)) =
          (d : ℝ) * ((t1.2.2 : ℝ) - (t2.2.2 : ℝ)) := by exact_mod_cast hcross
      have h2 := congrArg abs h1
      rw [abs_mul, abs_mul, abs_mul, show |(σ : ℝ)| = 1 by rcases hσ with rfl | rfl <;> norm_num,
        one_mul, abs_of_pos (by exact_mod_cast (show 0 < p by omega) : (0 : ℝ) < (p : ℝ))] at h2
      have hle : (vmin : ℝ) ≤ (vmax : ℝ) := by exact_mod_cast Finset.min'_le Vset vmax (Finset.max'_mem Vset hVne)
      have hrhs : |(t1.2.2 : ℝ) - (t2.2.2 : ℝ)| = (vmax : ℝ) - (vmin : ℝ) := by
        dsimp [vmin, vmax]; rw [hv1_eq, hv2_eq, abs_sub_comm, abs_of_nonneg (by dsimp [vmin, vmax] at hle; linarith)]
      rw [hrhs] at h2
      exact h2
    rcases mem_filter.mp (hF_sub ht1) with ⟨hd1, hlo1, hhi1⟩
    rcases mem_filter.mp (hF_sub ht2) with ⟨hd2, hlo2, hhi2⟩
    have hv1_ico := mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).2
    have hv2_ico := mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd2).1).2).2
    have hv1_pos : (0 : ℝ) < (t1.2.2 : ℝ) := by exact_mod_cast (show 0 < t1.2.2 by omega)
    have hv2_pos : (0 : ℝ) < (t2.2.2 : ℝ) := by exact_mod_cast (show 0 < t2.2.2 by omega)
    have hv12_hi : (t1.2.2 : ℝ) * (t2.2.2 : ℝ) ≤ 4 * (V : ℝ) ^ 2 := by
      have h1 : (t1.2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hv1_ico.2.le
      have h2 : (t2.2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hv2_ico.2.le
      nlinarith
    have hslope_diff : |(t2.2.1 : ℝ) / (t2.2.2 : ℝ) - (t1.2.1 : ℝ) / (t1.2.2 : ℝ)| ≤ patchW U V M := by
      rw [abs_le]; constructor <;> linarith only [hlo1, hhi1, hlo2, hhi2]
    have hdiff_eq : (t2.2.1 : ℝ) / (t2.2.2 : ℝ) - (t1.2.1 : ℝ) / (t1.2.2 : ℝ) =
        ((t2.2.1 : ℝ) * (t1.2.2 : ℝ) - (t1.2.1 : ℝ) * (t2.2.2 : ℝ)) / ((t1.2.2 : ℝ) * (t2.2.2 : ℝ)) := by
      field_simp [hv1_pos.ne', hv2_pos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hv1_pos hv2_pos), div_le_iff₀ (mul_pos hv1_pos hv2_pos)] at hslope_diff
    have hnum_le : |(t2.2.1 : ℝ) * (t1.2.2 : ℝ) - (t1.2.1 : ℝ) * (t2.2.2 : ℝ)| ≤ 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by
      calc
        _ ≤ patchW U V M * ((t1.2.2 : ℝ) * (t2.2.2 : ℝ)) := hslope_diff
        _ ≤ patchW U V M * (4 * (V : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hv12_hi (by dsimp [patchW]; positivity)
        _ = 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by dsimp [patchW]; field_simp [hMR.ne', hVR.ne']; ring
    have hvspan : ((F.card : ℝ) - 1) * (p : ℝ) ≤ (vmax : ℝ) - (vmin : ℝ) := by
      have h1 : (((F.card - 1) * p : ℕ) : ℝ) ≤ ((vmax - vmin : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have hle : vmin ≤ vmax := Finset.min'_le Vset vmax (Finset.max'_mem Vset hVne)
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ F.card), Nat.cast_sub hle] at h1
      simpa using h1
    have hmul_d : ((F.card : ℝ) - 1) * (p : ℝ) * |(d : ℝ)| ≤ (p : ℝ) * (6 * (U : ℝ) * (V : ℝ) / (M : ℝ)) := by
      calc
        ((F.card : ℝ) - 1) * (p : ℝ) * |(d : ℝ)| ≤ ((vmax : ℝ) - (vmin : ℝ)) * |(d : ℝ)| :=
          mul_le_mul_of_nonneg_right hvspan hdR_pos.le
        _ = (p : ℝ) * |(t2.2.1 : ℝ) * (t1.2.2 : ℝ) - (t1.2.1 : ℝ) * (t2.2.2 : ℝ)| := by linarith only [hcrossR]
        _ ≤ (p : ℝ) * (6 * (U : ℝ) * (V : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hnum_le (by positivity)
    have hcancel_p : ((F.card : ℝ) - 1) * |(d : ℝ)| ≤ 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by
      have hrew : ((F.card : ℝ) - 1) * (p : ℝ) * |(d : ℝ)| = (p : ℝ) * (((F.card : ℝ) - 1) * |(d : ℝ)|) := by ring
      rw [hrew] at hmul_d
      exact le_of_mul_le_mul_left hmul_d (by exact_mod_cast (show 0 < p by omega) : (0 : ℝ) < (p : ℝ))
    have hdiv_d : (F.card : ℝ) - 1 ≤ 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * |(d : ℝ)|) := by
      rw [le_div_iff₀ (mul_pos hMR hdR_pos)]
      have := (le_div_iff₀ hMR).mp hcancel_p
      linarith only [this,
        show ((F.card : ℝ) - 1) * ((M : ℝ) * |(d : ℝ)|) = ((F.card : ℝ) - 1) * |(d : ℝ)| * (M : ℝ) by ring]
    linarith

private def isCase4Small (U V Pcut Dcut : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ p * q < Pcut ∧
    U * p < 6 * V * q ∧ V * q < 6 * U * p ∧
    1 ≤ |(q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ)| ∧
    |(q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ)| ≤ (Dcut : ℤ)

/-! Section 8B: Perfect-fourth-power patch bound, global sums, and main theorem -/

private lemma perfect_4th_half_bound {X U V h M Pcut Dcut idx p q : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hMpos : 0 < M)
    (hPcut1 : 1 ≤ Pcut) (hDcut1 : 1 ≤ Dcut)
    (hUV2 : X ≤ (U * V) ^ 2) (h6UV_le_M : 36 * (U * V) ≤ M ^ 2)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hcop : Nat.Coprime p q)
    {c1 c2 c3 c4 c5 c6 σ lam c6_0 d0 : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hlam_ne : lam ≠ 0) (hd0 : d0 ≠ 0)
    (hc5_e : c5 = lam * (p : ℤ) ^ 4) (hc4_e : c4 = 4 * σ * lam * (p : ℤ) ^ 3 * (q : ℤ))
    (hc3_e : c3 = 6 * lam * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) (hc2_e : c2 = 4 * σ * lam * (p : ℤ) * (q : ℤ) ^ 3)
    (hc1_e : c1 = lam * (q : ℤ) ^ 4) (hc6_e : c6 = lam * c6_0)
    (hK0_ne : 3 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 - c6_0 ≠ 0)
    (H : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hH_p : H ⊆ patchSet X U V h M idx)
    (hH_not4 : ∀ t ∈ H, ¬ isCase4Small U V Pcut Dcut t)
    (hrel : ∀ t ∈ H, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c5 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) + c6 = 0)
    (hL_eq : ∀ t ∈ H, (q : ℤ) * (t.2.2 : ℤ) + σ * (p : ℤ) * (t.2.1 : ℤ) = d0) :
    (H.card : ℝ) ≤ 2 + 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
      2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) := by
  classical
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hPR : (0 : ℝ) < (Pcut : ℝ) := by exact_mod_cast (show 0 < Pcut by omega)
  have hDR : (0 : ℝ) < (Dcut : ℝ) := by exact_mod_cast (show 0 < Dcut by omega)
  set K0 : ℤ := 3 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 - c6_0
  by_cases hH_emp : H = ∅
  · rw [hH_emp, card_empty, Nat.cast_zero]; positivity
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hH_emp
    have hH_d : H ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hH_p ht)).1
    by_cases hgood : σ = -1 ∧ U * p < 6 * V * q ∧ V * q < 6 * U * p
    · by_cases hd_big : (Dcut : ℤ) < |d0|
      · have hpw := patch_width_line_card hU1 hV1 hMpos hp1 hcop hUV2 hσ hd0 H hH_p hL_eq
        have hdR_ge : (Dcut : ℝ) ≤ |(d0 : ℝ)| := by exact_mod_cast (show (Dcut : ℤ) ≤ |d0| by omega)
        have hdiv : 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * |(d0 : ℝ)|) ≤
            6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hdR_ge hMR.le)
        linarith only [hpw, hdiv, show (0 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 /
          Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) by positivity]
      · have hd_le : |d0| ≤ (Dcut : ℤ) := by omega
        have hPcut_le : Pcut ≤ p * q := by
          by_contra hlt
          apply hH_not4 t0 ht0
          refine ⟨p, q, hp1, hq1, hcop, by omega, hgood.2.1, hgood.2.2, ?_, ?_⟩
          · have h0 := hL_eq t0 ht0
            rw [hgood.1] at h0
            have : (q : ℤ) * (t0.2.2 : ℤ) - (p : ℤ) * (t0.2.1 : ℤ) = d0 := by linarith only [h0]
            rw [this]; exact Int.one_le_abs hd0
          · have h0 := hL_eq t0 ht0
            rw [hgood.1] at h0
            have : (q : ℤ) * (t0.2.2 : ℤ) - (p : ℤ) * (t0.2.1 : ℤ) = d0 := by linarith only [h0]
            rw [this]; exact hd_le
        have hF_eq_d4 : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
            c5 * (t.2.1 : ℤ) ^ 4 + c4 * (t.2.1 : ℤ) ^ 3 * (t.2.2 : ℤ) +
            c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) ^ 2 + c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 3 +
            c1 * (t.2.2 : ℤ) ^ 4 = lam * ((q : ℤ) * (t.2.2 : ℤ) + σ * (p : ℤ) * (t.2.1 : ℤ)) ^ 4 := by
          intro t; rw [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e]; rcases hσ with rfl | rfl <;> ring
        have ha_quad : ∀ t ∈ H, (t.1.1 : ℤ) * d0 ^ 4 =
            K0 * (t.2.2 : ℤ) ^ 2 + (2 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) * d0) * (t.2.2 : ℤ) +
            (h : ℤ) * (p : ℤ) ^ 2 * d0 ^ 2 := by
          intro t ht
          have hq := (quartic_Rval_mem_Mset (hH_d ht) (hrel t ht)).1
          have hlt := hL_eq t ht
          have hmul : lam * ((t.1.1 : ℤ) * d0 ^ 4) =
              lam * (K0 * (t.2.2 : ℤ) ^ 2 + (2 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) * d0) * (t.2.2 : ℤ) +
                (h : ℤ) * (p : ℤ) ^ 2 * d0 ^ 2) := by
            have hq' : (t.1.1 : ℤ) * (lam * d0 ^ 4) =
                (h : ℤ) * c5 * (t.2.1 : ℤ) ^ 2 + (h : ℤ) * c4 * (t.2.1 : ℤ) * (t.2.2 : ℤ) +
                  ((h : ℤ) * c3 - c6) * (t.2.2 : ℤ) ^ 2 := by
              have hF := hF_eq_d4 t
              rw [hlt] at hF
              change (t.1.1 : ℤ) * _ = _ at hq
              rw [hF] at hq; exact hq
            dsimp [K0]
            rw [hc3_e, hc4_e, hc5_e, hc6_e] at hq'
            rcases hσ with rfl | rfl
            · have hl0 : (q : ℤ) * (t.2.2 : ℤ) + (p : ℤ) * (t.2.1 : ℤ) - d0 = 0 := by linarith only [hlt]
              linear_combination hq' + (h : ℤ) * lam * (p : ℤ) ^ 2 * (d0 + (p : ℤ) * (t.2.1 : ℤ) + 3 * (q : ℤ) * (t.2.2 : ℤ)) * hl0
            · have hl0 : (q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ) - d0 = 0 := by linarith only [hlt]
              linear_combination hq' - (h : ℤ) * lam * (p : ℤ) ^ 2 * (-d0 + (p : ℤ) * (t.2.1 : ℤ) - 3 * (q : ℤ) * (t.2.2 : ℤ)) * hl0
          exact mul_left_cancel₀ hlam_ne hmul
        have hb_quad : ∀ t ∈ H, (t.1.2 : ℤ) * d0 ^ 4 =
            K0 * (t.2.1 : ℤ) ^ 2 + (-2 * σ * (h : ℤ) * (p : ℤ) * (q : ℤ) ^ 2 * d0) * (t.2.1 : ℤ) +
            (-(h : ℤ) * (q : ℤ) ^ 2 * d0 ^ 2) := by
          intro t ht
          have hq := (quartic_Rval_mem_Mset (hH_d ht) (hrel t ht)).2.1
          have hlt := hL_eq t ht
          have hmul : lam * ((t.1.2 : ℤ) * d0 ^ 4) =
              lam * (K0 * (t.2.1 : ℤ) ^ 2 + (-2 * σ * (h : ℤ) * (p : ℤ) * (q : ℤ) ^ 2 * d0) * (t.2.1 : ℤ) +
                (-(h : ℤ) * (q : ℤ) ^ 2 * d0 ^ 2)) := by
            have hq' : (t.1.2 : ℤ) * (lam * d0 ^ 4) =
                (-c6) * (t.2.1 : ℤ) ^ 2 + (-(h : ℤ) * c2) * (t.2.1 : ℤ) * (t.2.2 : ℤ) +
                  (-(h : ℤ) * c1) * (t.2.2 : ℤ) ^ 2 := by
              have hF := hF_eq_d4 t
              rw [hlt] at hF
              change (t.1.2 : ℤ) * _ = _ at hq
              rw [hF] at hq; exact hq
            dsimp [K0]
            rw [hc1_e, hc2_e, hc6_e] at hq'
            rcases hσ with rfl | rfl
            · have hl0 : (q : ℤ) * (t.2.2 : ℤ) + (p : ℤ) * (t.2.1 : ℤ) - d0 = 0 := by linarith only [hlt]
              linear_combination hq' - (h : ℤ) * lam * (q : ℤ) ^ 2 * (d0 + 3 * (p : ℤ) * (t.2.1 : ℤ) + (q : ℤ) * (t.2.2 : ℤ)) * hl0
            · have hl0 : (q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ) - d0 = 0 := by linarith only [hlt]
              linear_combination hq' + (h : ℤ) * lam * (q : ℤ) ^ 2 * (-d0 + 3 * (p : ℤ) * (t.2.1 : ℤ) - (q : ℤ) * (t.2.2 : ℤ)) * hl0
          exact mul_left_cancel₀ hlam_ne hmul
        have hinj_av : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => (t.1.1, t.2.2)) H := by
          intro t1 ht1 t2 ht2 heq
          have hv : t1.2.2 = t2.2.2 := (Prod.mk.inj heq).2
          have h1 := hL_eq t1 ht1; have h2 := hL_eq t2 ht2
          rw [hgood.1, hv] at h1; rw [hgood.1] at h2
          have hu : t1.2.1 = t2.2.1 := by
            have : (p : ℤ) * ((t1.2.1 : ℤ) - (t2.2.1 : ℤ)) = 0 := by linarith only [h1, h2]
            have := (mul_eq_zero.mp this).resolve_left (by omega : (p : ℤ) ≠ 0)
            omega
          exact diagSet_unique_ab hUV2 (hH_d ht1) (hH_d ht2) hu hv
        have hinj_bu : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => (t.1.2, t.2.1)) H := by
          intro t1 ht1 t2 ht2 heq
          have hu : t1.2.1 = t2.2.1 := (Prod.mk.inj heq).2
          have h1 := hL_eq t1 ht1; have h2 := hL_eq t2 ht2
          rw [hgood.1, hu] at h1; rw [hgood.1] at h2
          have hv : t1.2.2 = t2.2.2 := by
            have : (q : ℤ) * ((t1.2.2 : ℤ) - (t2.2.2 : ℤ)) = 0 := by linarith only [h1, h2]
            have := (mul_eq_zero.mp this).resolve_left (by omega : (q : ℤ) ≠ 0)
            omega
          exact diagSet_unique_ab hUV2 (hH_d ht1) (hH_d ht2) hu hv
        have hbd_a : (H.card : ℝ) ≤ 2 + 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((U : ℝ) * (p : ℝ)) := by
          set Sa := H.image (fun t => (t.1.1, t.2.2))
          have hcard : H.card = Sa.card := (card_image_iff.mpr hinj_av).symm
          have hq_bd := quadratic_second_diff_card (A_hi := X / U ^ 2) (p := p) hp1 hK0_ne Sa
            (by
              intro x hx y hy hv
              rcases mem_image.mp hx with ⟨t1, ht1, rfl⟩
              rcases mem_image.mp hy with ⟨t2, ht2, rfl⟩
              have h1 := hL_eq t1 ht1; have h2 := hL_eq t2 ht2
              rw [hgood.1, hv] at h1; rw [hgood.1] at h2
              have hu : t1.2.1 = t2.2.1 := by
                have : (p : ℤ) * ((t1.2.1 : ℤ) - (t2.2.1 : ℤ)) = 0 := by linarith only [h1, h2]
                have := (mul_eq_zero.mp this).resolve_left (by omega : (p : ℤ) ≠ 0)
                omega
              have ht := diagSet_unique_ab hUV2 (hH_d ht1) (hH_d ht2) hu hv
              rw [ht])
            (by
              intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
              exact mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hH_d ht)).1).1).1)
            (by
              intro x hx y hy hle
              rcases mem_image.mp hx with ⟨t1, ht1, rfl⟩
              rcases mem_image.mp hy with ⟨t2, ht2, rfl⟩
              have h1 := hL_eq t1 ht1; have h2 := hL_eq t2 ht2
              rw [hgood.1] at h1 h2
              have hdiff : (q : ℤ) * ((t2.2.2 - t1.2.2 : ℕ) : ℤ) = (p : ℤ) * ((t2.2.1 : ℤ) - (t1.2.1 : ℤ)) := by
                have : ((t2.2.2 - t1.2.2 : ℕ) : ℤ) = (t2.2.2 : ℤ) - (t1.2.2 : ℤ) := by omega
                rw [this]; linarith only [h1, h2]
              have hdvd : p ∣ q * (t2.2.2 - t1.2.2) := by
                exact_mod_cast (show (p : ℤ) ∣ (q : ℤ) * ((t2.2.2 - t1.2.2 : ℕ) : ℤ) from ⟨_, hdiff⟩)
              exact hcop.dvd_of_dvd_mul_left hdvd)
            (by intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩; exact ha_quad t ht)
          rw [hcard]
          have hsqrt_le : Real.sqrt ((X / U ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / (U : ℝ) := by
            have h1 : ((X / U ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (U : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self X (U ^ 2)
            calc Real.sqrt ((X / U ^ 2 : ℕ) : ℝ) ≤ Real.sqrt ((X : ℝ) / (U : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
              _ = Real.sqrt (X : ℝ) / Real.sqrt ((U : ℝ) ^ 2) := Real.sqrt_div (Nat.cast_nonneg X) _
              _ = Real.sqrt (X : ℝ) / (U : ℝ) := by rw [Real.sqrt_sq hUR.le]
          have hd_sq : (d0 : ℝ) ^ 2 ≤ (Dcut : ℝ) ^ 2 := by
            have h' : |(d0 : ℝ)| ≤ (Dcut : ℝ) := by exact_mod_cast hd_le
            nlinarith only [h', sq_abs (d0 : ℝ), abs_nonneg (d0 : ℝ)]
          have hnum : Real.sqrt ((X / U ^ 2 : ℕ) : ℝ) * (d0 : ℝ) ^ 2 ≤ Real.sqrt (X : ℝ) / (U : ℝ) * (Dcut : ℝ) ^ 2 :=
            mul_le_mul hsqrt_le hd_sq (by positivity) (by positivity)
          have hdiv : 2 * Real.sqrt ((X / U ^ 2 : ℕ) : ℝ) * (d0 : ℝ) ^ 2 / (p : ℝ) ≤
              2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((U : ℝ) * (p : ℝ)) := by
            have hrew : 2 * (Real.sqrt (X : ℝ) / (U : ℝ) * (Dcut : ℝ) ^ 2) / (p : ℝ) =
                2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((U : ℝ) * (p : ℝ)) := by ring
            rw [← hrew]
            exact div_le_div_of_nonneg_right (by linarith only [hnum]) (by positivity)
          linarith only [hq_bd, hdiv]
        have hbd_b : (H.card : ℝ) ≤ 2 + 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((V : ℝ) * (q : ℝ)) := by
          set Sb := H.image (fun t => (t.1.2, t.2.1))
          have hcard : H.card = Sb.card := (card_image_iff.mpr hinj_bu).symm
          have hq_bd := quadratic_second_diff_card (A_hi := X / V ^ 2) (p := q) hq1 hK0_ne Sb
            (by
              intro x hx y hy hu
              rcases mem_image.mp hx with ⟨t1, ht1, rfl⟩
              rcases mem_image.mp hy with ⟨t2, ht2, rfl⟩
              dsimp only at hu
              have h1 := hL_eq t1 ht1; have h2 := hL_eq t2 ht2
              rw [hgood.1, hu] at h1; rw [hgood.1] at h2
              have hv : t1.2.2 = t2.2.2 := by
                have : (q : ℤ) * ((t1.2.2 : ℤ) - (t2.2.2 : ℤ)) = 0 := by linarith only [h1, h2]
                have := (mul_eq_zero.mp this).resolve_left (by omega : (q : ℤ) ≠ 0)
                omega
              have ht := diagSet_unique_ab hUV2 (hH_d ht1) (hH_d ht2) hu hv
              rw [ht])
            (by
              intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
              exact mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hH_d ht)).1).1).2)
            (by
              intro x hx y hy hle
              rcases mem_image.mp hx with ⟨t1, ht1, rfl⟩
              rcases mem_image.mp hy with ⟨t2, ht2, rfl⟩
              have h1 := hL_eq t1 ht1; have h2 := hL_eq t2 ht2
              rw [hgood.1] at h1 h2
              have hdiff : (p : ℤ) * ((t2.2.1 - t1.2.1 : ℕ) : ℤ) = (q : ℤ) * ((t2.2.2 : ℤ) - (t1.2.2 : ℤ)) := by
                have : ((t2.2.1 - t1.2.1 : ℕ) : ℤ) = (t2.2.1 : ℤ) - (t1.2.1 : ℤ) := by omega
                rw [this]; linarith only [h1, h2]
              have hdvd : q ∣ p * (t2.2.1 - t1.2.1) := by
                exact_mod_cast (show (q : ℤ) ∣ (p : ℤ) * ((t2.2.1 - t1.2.1 : ℕ) : ℤ) from ⟨_, hdiff⟩)
              exact hcop.symm.dvd_of_dvd_mul_left hdvd)
            (by intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩; exact hb_quad t ht)
          rw [hcard]
          have hsqrt_le : Real.sqrt ((X / V ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / (V : ℝ) := by
            have h1 : ((X / V ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (V : ℝ) ^ 2 := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self X (V ^ 2)
            calc Real.sqrt ((X / V ^ 2 : ℕ) : ℝ) ≤ Real.sqrt ((X : ℝ) / (V : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
              _ = Real.sqrt (X : ℝ) / Real.sqrt ((V : ℝ) ^ 2) := Real.sqrt_div (Nat.cast_nonneg X) _
              _ = Real.sqrt (X : ℝ) / (V : ℝ) := by rw [Real.sqrt_sq hVR.le]
          have hd_sq : (d0 : ℝ) ^ 2 ≤ (Dcut : ℝ) ^ 2 := by
            have h' : |(d0 : ℝ)| ≤ (Dcut : ℝ) := by exact_mod_cast hd_le
            nlinarith only [h', sq_abs (d0 : ℝ), abs_nonneg (d0 : ℝ)]
          have hnum : Real.sqrt ((X / V ^ 2 : ℕ) : ℝ) * (d0 : ℝ) ^ 2 ≤ Real.sqrt (X : ℝ) / (V : ℝ) * (Dcut : ℝ) ^ 2 :=
            mul_le_mul hsqrt_le hd_sq (by positivity) (by positivity)
          have hdiv : 2 * Real.sqrt ((X / V ^ 2 : ℕ) : ℝ) * (d0 : ℝ) ^ 2 / (q : ℝ) ≤
              2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((V : ℝ) * (q : ℝ)) := by
            have hrew : 2 * (Real.sqrt (X : ℝ) / (V : ℝ) * (Dcut : ℝ) ^ 2) / (q : ℝ) =
                2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((V : ℝ) * (q : ℝ)) := by ring
            rw [← hrew]
            exact div_le_div_of_nonneg_right (by linarith only [hnum]) (by positivity)
          linarith only [hq_bd, hdiv]
        have hgm : (H.card : ℝ) - 2 ≤ 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 /
            Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) := by
          by_cases hH2 : (H.card : ℝ) ≤ 2
          · linarith only [hH2, show (0 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 /
              Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) by positivity]
          · have hpos_diff : 0 ≤ (H.card : ℝ) - 2 := by linarith only [hH2]
            have hsq : ((H.card : ℝ) - 2) ^ 2 ≤
                (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) ^ 2 := by
              have ha' : (H.card : ℝ) - 2 ≤ 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((U : ℝ) * (p : ℝ)) := by linarith only [hbd_a]
              have hb' : (H.card : ℝ) - 2 ≤ 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((V : ℝ) * (q : ℝ)) := by linarith only [hbd_b]
              have hprod := mul_le_mul ha' hb' hpos_diff (by positivity)
              have hP_leR : (Pcut : ℝ) ≤ (p : ℝ) * (q : ℝ) := by exact_mod_cast hPcut_le
              have hUVP : (U : ℝ) * (V : ℝ) * (Pcut : ℝ) ≤ ((U : ℝ) * (p : ℝ)) * ((V : ℝ) * (q : ℝ)) := by
                have := mul_le_mul_of_nonneg_left hP_leR (by positivity : (0 : ℝ) ≤ (U : ℝ) * (V : ℝ))
                linarith only [this, show (U : ℝ) * (V : ℝ) * ((p : ℝ) * (q : ℝ)) = ((U : ℝ) * (p : ℝ)) * ((V : ℝ) * (q : ℝ)) by ring]
              have hRHS_eq : (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) ^ 2 =
                  (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2) ^ 2 / ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) := by
                rw [div_pow, Real.sq_sqrt (by positivity)]
              rw [hRHS_eq]
              have hL_eq' : (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((U : ℝ) * (p : ℝ))) *
                  (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / ((V : ℝ) * (q : ℝ))) =
                  (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2) ^ 2 / (((U : ℝ) * (p : ℝ)) * ((V : ℝ) * (q : ℝ))) := by
                ring
              rw [hL_eq'] at hprod
              exact le_trans (by simpa [sq] using hprod)
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hUVP)
            exact (pow_le_pow_iff_left₀ hpos_diff (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
        linarith only [hgm, show (0 : ℝ) ≤ 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) by positivity]
    · have hd0_sq : (U : ℝ) * (V : ℝ) ≤ (d0 : ℝ) ^ 2 := by
        have h0 := hL_eq t0 ht0
        have hm0 := mem_product.mp (mem_product.mp (mem_filter.mp (hH_d ht0)).1).2
        have hu_lo : U ≤ t0.2.1 := (mem_Ico.mp hm0.1).1
        have hu_hi : t0.2.1 < 2 * U := (mem_Ico.mp hm0.1).2
        have hv_lo : V ≤ t0.2.2 := (mem_Ico.mp hm0.2).1
        have hv_hi : t0.2.2 < 2 * V := (mem_Ico.mp hm0.2).2
        have hnat_sq : (U : ℤ) * (V : ℤ) ≤ d0 ^ 2 := by
          have hpZ : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp1
          have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
          have hu_loZ : (U : ℤ) ≤ (t0.2.1 : ℤ) := by exact_mod_cast hu_lo
          have hu_hiZ : (t0.2.1 : ℤ) ≤ 2 * (U : ℤ) := by exact_mod_cast hu_hi.le
          have hv_loZ : (V : ℤ) ≤ (t0.2.2 : ℤ) := by exact_mod_cast hv_lo
          have hv_hiZ : (t0.2.2 : ℤ) ≤ 2 * (V : ℤ) := by exact_mod_cast hv_hi.le
          have hUZ : (1 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU1
          have hVZ : (1 : ℤ) ≤ (V : ℤ) := by exact_mod_cast hV1
          rcases hσ with rfl | rfl
          · have hsum : (U : ℤ) + (V : ℤ) ≤ d0 := by nlinarith only [h0, hpZ, hqZ, hu_loZ, hv_loZ, hUZ, hVZ]
            nlinarith only [hsum, hUZ, hVZ]
          · have hnot_in : ¬ (U * p < 6 * V * q ∧ V * q < 6 * U * p) := fun h => hgood ⟨rfl, h⟩
            rcases not_and_or.mp hnot_in with h1 | h2
            · have hgeZ : 6 * (V : ℤ) * (q : ℤ) ≤ (U : ℤ) * (p : ℤ) := by exact_mod_cast (show 6 * V * q ≤ U * p by omega)
              have hbig : (2 : ℤ) * (p : ℤ) * (U : ℤ) ≤ -3 * d0 := by nlinarith only [h0, hgeZ, hpZ, hqZ, hu_loZ, hv_hiZ, hUZ, hVZ]
              have hsq1 : (2 * (p : ℤ) * (U : ℤ)) ^ 2 ≤ (-3 * d0) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hbig 2
              have hpq1 : (1 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by nlinarith only [hpZ, hqZ]
              have h6UV : 6 * (U : ℤ) * (V : ℤ) ≤ ((p : ℤ) * (U : ℤ)) ^ 2 := by
                have h1 := mul_le_mul_of_nonneg_left hgeZ (mul_nonneg (by omega : (0 : ℤ) ≤ (U : ℤ)) (by omega : (0 : ℤ) ≤ (p : ℤ)))
                have h2 : 6 * (U : ℤ) * (V : ℤ) * 1 ≤ 6 * (U : ℤ) * (V : ℤ) * ((p : ℤ) * (q : ℤ)) :=
                  mul_le_mul_of_nonneg_left hpq1 (by positivity)
                linarith only [h1, h2,
                  show (U : ℤ) * (p : ℤ) * (6 * (V : ℤ) * (q : ℤ)) = 6 * (U : ℤ) * (V : ℤ) * ((p : ℤ) * (q : ℤ)) by ring,
                  show (U : ℤ) * (p : ℤ) * ((U : ℤ) * (p : ℤ)) = ((p : ℤ) * (U : ℤ)) ^ 2 by ring]
              linarith only [hsq1, h6UV,
                show (2 * (p : ℤ) * (U : ℤ)) ^ 2 = 4 * ((p : ℤ) * (U : ℤ)) ^ 2 by ring,
                show (-3 * d0) ^ 2 = 9 * d0 ^ 2 by ring,
                mul_nonneg (by omega : (0 : ℤ) ≤ (U : ℤ)) (by omega : (0 : ℤ) ≤ (V : ℤ))]
            · have hgeZ : 6 * (U : ℤ) * (p : ℤ) ≤ (V : ℤ) * (q : ℤ) := by exact_mod_cast (show 6 * U * p ≤ V * q by omega)
              have hbig : (2 : ℤ) * (q : ℤ) * (V : ℤ) ≤ 3 * d0 := by nlinarith only [h0, hgeZ, hpZ, hqZ, hu_hiZ, hv_loZ, hUZ, hVZ]
              have hsq1 : (2 * (q : ℤ) * (V : ℤ)) ^ 2 ≤ (3 * d0) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hbig 2
              have hpq1 : (1 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by nlinarith only [hpZ, hqZ]
              have h6UV : 6 * (U : ℤ) * (V : ℤ) ≤ ((q : ℤ) * (V : ℤ)) ^ 2 := by
                have h1 := mul_le_mul_of_nonneg_left hgeZ (mul_nonneg (by omega : (0 : ℤ) ≤ (V : ℤ)) (by omega : (0 : ℤ) ≤ (q : ℤ)))
                have h2 : 6 * (U : ℤ) * (V : ℤ) * 1 ≤ 6 * (U : ℤ) * (V : ℤ) * ((p : ℤ) * (q : ℤ)) :=
                  mul_le_mul_of_nonneg_left hpq1 (by positivity)
                linarith only [h1, h2,
                  show (V : ℤ) * (q : ℤ) * (6 * (U : ℤ) * (p : ℤ)) = 6 * (U : ℤ) * (V : ℤ) * ((p : ℤ) * (q : ℤ)) by ring,
                  show (V : ℤ) * (q : ℤ) * ((V : ℤ) * (q : ℤ)) = ((q : ℤ) * (V : ℤ)) ^ 2 by ring]
              linarith only [hsq1, h6UV,
                show (2 * (q : ℤ) * (V : ℤ)) ^ 2 = 4 * ((q : ℤ) * (V : ℤ)) ^ 2 by ring,
                show (3 * d0) ^ 2 = 9 * d0 ^ 2 by ring,
                mul_nonneg (by omega : (0 : ℤ) ≤ (U : ℤ)) (by omega : (0 : ℤ) ≤ (V : ℤ))]
        exact_mod_cast hnat_sq
      have hpw := patch_width_line_card hU1 hV1 hMpos hp1 hcop hUV2 hσ hd0 H hH_p hL_eq
      have hle1 : 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * |(d0 : ℝ)|) ≤ 1 := by
        rw [div_le_one (mul_pos hMR (abs_pos.mpr (by exact_mod_cast hd0)))]
        have hsq : (6 * (U : ℝ) * (V : ℝ)) ^ 2 ≤ ((M : ℝ) * |(d0 : ℝ)|) ^ 2 := by
          have h36 : 36 * ((U : ℝ) * (V : ℝ)) ≤ (M : ℝ) ^ 2 := by exact_mod_cast h6UV_le_M
          rw [mul_pow (M : ℝ), sq_abs]
          have h1 := mul_le_mul h36 hd0_sq (by positivity) (by positivity)
          linarith only [h1, show (6 * (U : ℝ) * (V : ℝ)) ^ 2 = 36 * ((U : ℝ) * (V : ℝ)) * ((U : ℝ) * (V : ℝ)) by ring]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
      linarith only [hpw, hle1,
        show (0 : ℝ) ≤ 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) by positivity,
        show (0 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) by positivity]

private lemma perfect_4th_patch_bound {X U V h M Pcut Dcut idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hPcut1 : 1 ≤ Pcut) (hDcut1 : 1 ≤ Dcut)
    (hUV2 : X ≤ (U * V) ^ 2)
    (h3U_lt_M : 3 * U < M) (h6V_lt_M : 6 * V < M) (h6UV_le_M : 36 * (U * V) ≤ M ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub_p : T ⊆ patchSet X U V h M idx)
    (hT_not4 : ∀ t ∈ T, ¬ isCase4Small U V Pcut Dcut t)
    {c1 c2 c3 c4 c5 c6 : ℤ}
    (hRes_ne : let a1 : ℤ := (h : ℤ) * c5; let b1 : ℤ := (h : ℤ) * c4; let g1 : ℤ := (h : ℤ) * c3 - c6
      let a2 : ℤ := -c6; let b2 : ℤ := -(h : ℤ) * c2; let g2 : ℤ := -(h : ℤ) * c1
      (a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1) ≠ 0)
    (h4th1 : 8 * c3 * c5 = 3 * c4 ^ 2) (h4th2 : 6 * c2 * c5 = c3 * c4)
    (h4th3 : 24 * c1 * c5 + 3 * c2 * c4 = 2 * c3 ^ 2) (h4th4 : 6 * c1 * c4 = c2 * c3)
    (h4th5 : 8 * c1 * c3 = 3 * c2 ^ 2)
    (hrel : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c5 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) + c6 = 0) :
    let a1 : ℤ := (h : ℤ) * c5; let b1 : ℤ := (h : ℤ) * c4; let g1 : ℤ := (h : ℤ) * c3 - c6
    let a2 : ℤ := -c6; let b2 : ℤ := -(h : ℤ) * c2; let g2 : ℤ := -(h : ℤ) * c1
    let Ndiv : ℕ := ((a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1)).natAbs
    (T.card : ℝ) ≤ 4 + 2 * (Ndiv.divisors.card : ℝ) *
      (4 + 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
        4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) := by
  classical
  intro a1 b1 g1 a2 b2 g2 Ndiv
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hT_sub_p ht)).1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hPR : (0 : ℝ) < (Pcut : ℝ) := by exact_mod_cast (show 0 < Pcut by omega)
  have hDR : (0 : ℝ) < (Dcut : ℝ) := by exact_mod_cast (show 0 < Dcut by omega)
  by_cases hT_empty : T = ∅
  · rw [hT_empty, card_empty, Nat.cast_zero]; positivity
  · obtain ⟨tw, htw⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
    have hc15_ne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0 := by
      by_contra hall; push Not at hall
      have hr := hrel tw htw
      rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2] at hr
      simp at hr
      have : (a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1) = 0 := by
        dsimp [a1, b1, g1, a2, b2, g2]; rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2, hr]; ring
      exact hRes_ne this
    let Fval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
      c5 * (t.2.1 : ℤ) ^ 4 + c4 * (t.2.1 : ℤ) ^ 3 * (t.2.2 : ℤ) +
      c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) ^ 2 + c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 3 + c1 * (t.2.2 : ℤ) ^ 4
    let Mpos : Finset ℤ := (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
      (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
    have hMpos_card : (Mpos.card : ℝ) ≤ 2 * (Ndiv.divisors.card : ℝ) := by
      have hnat : Mpos.card ≤ 2 * Ndiv.divisors.card := by
        calc Mpos.card ≤ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card +
              (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
          _ ≤ Ndiv.divisors.card + Ndiv.divisors.card := Nat.add_le_add card_image_le card_image_le
          _ = 2 * Ndiv.divisors.card := by ring
      exact_mod_cast hnat
    let T0 := T.filter fun t => Fval t = 0
    let T1 := T.filter fun t => Fval t ≠ 0
    have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
    have hT0_card : T0.card ≤ 4 :=
      card_quartic_zero_le_four hU1 hV1 hUV2 hc15_ne T0 (Subset.trans (filter_subset _ _) hT_sub_d)
        (fun t ht => (mem_filter.mp ht).2)
    have hcov : T1 ⊆ Mpos.biUnion fun R => T1.filter fun t => Fval t = R := by
      intro t ht
      have htT := (mem_filter.mp ht).1
      have hFne := (mem_filter.mp ht).2
      have hmem := (quartic_Rval_mem_Mset (hT_sub_d htT) (hrel t htT)).2.2 hRes_ne
      rcases hmem with h0 | hdvd
      · exact False.elim (hFne h0)
      · have hR_in : Fval t ∈ Mpos := by
          rcases lt_or_gt_of_ne hFne with hlt | hgt
          · exact mem_union_right _ (mem_image.mpr ⟨(Fval t).natAbs, hdvd, by omega⟩)
          · exact mem_union_left _ (mem_image.mpr ⟨(Fval t).natAbs, hdvd, by omega⟩)
        exact mem_biUnion.mpr ⟨Fval t, hR_in, mem_filter.mpr ⟨ht, rfl⟩⟩
    set B_fib : ℝ := 4 + 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
      4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))
    have hB_fib_ge4 : 4 ≤ B_fib := by
      have h01 : (0 : ℝ) ≤ 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) := by positivity
      have h02 : (0 : ℝ) ≤ 4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) := by positivity
      dsimp [B_fib]; linarith only [h01, h02]
    have hfib : ∀ R ∈ Mpos, ((T1.filter fun t => Fval t = R).card : ℝ) ≤ B_fib := by
      intro R _
      set F := T1.filter fun t => Fval t = R
      by_cases hF_empty : F = ∅
      · rw [hF_empty, card_empty, Nat.cast_zero]; linarith
      · by_cases hc5_0 : c5 = 0
        · -- c5 = 0 => c4 = c3 = c2 = 0, c1 ≠ 0, Fval = c1 * v^4 fixes v uniquely!
          rw [hc5_0] at h4th1 h4th3
          have hc4_0 : c4 = 0 := by nlinarith only [h4th1]
          rw [hc4_0] at h4th3
          have hc3_0 : c3 = 0 := by nlinarith only [h4th3]
          rw [hc3_0] at h4th5
          have hc2_0 : c2 = 0 := by nlinarith only [h4th5]
          have hc1_ne : c1 ≠ 0 := by
            rcases hc15_ne with h | h | h | h | h
            · exact h
            · exact absurd hc2_0 h
            · exact absurd hc3_0 h
            · exact absurd hc4_0 h
            · exact absurd hc5_0 h
          have hF_le1 : F.card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro t1 ht1 t2 ht2
            have he1 : Fval t1 = R := (mem_filter.mp ht1).2
            have he2 : Fval t2 = R := (mem_filter.mp ht2).2
            have hv4 : (t1.2.2 : ℤ) ^ 4 = (t2.2.2 : ℤ) ^ 4 := by
              have : c1 * (t1.2.2 : ℤ) ^ 4 = c1 * (t2.2.2 : ℤ) ^ 4 := by
                have h1' : Fval t1 = c1 * (t1.2.2 : ℤ) ^ 4 := by dsimp [Fval]; rw [hc5_0, hc4_0, hc3_0, hc2_0]; ring
                have h2' : Fval t2 = c1 * (t2.2.2 : ℤ) ^ 4 := by dsimp [Fval]; rw [hc5_0, hc4_0, hc3_0, hc2_0]; ring
                linarith only [he1, he2, h1', h2']
              exact mul_left_cancel₀ hc1_ne this
            have hv_eq : t1.2.2 = t2.2.2 := by
              have hnat : t1.2.2 ^ 4 = t2.2.2 ^ 4 := by exact_mod_cast hv4
              exact (Nat.pow_left_inj (by norm_num : 4 ≠ 0)).mp hnat
            have hp1 := mem_filter.mp (hT_sub_p (mem_filter.mp (mem_filter.mp ht1).1).1)
            have hp2 := mem_filter.mp (hT_sub_p (mem_filter.mp (mem_filter.mp ht2).1).1)
            have hv_ico := mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp1.1).1).2).2
            have hv_pos : (0 : ℝ) < (t1.2.2 : ℝ) := by exact_mod_cast (show 0 < t1.2.2 by omega)
            have hv_hi : (t1.2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hv_ico.2.le
            have hdiff_r : |(t1.2.1 : ℝ) / (t1.2.2 : ℝ) - (t2.2.1 : ℝ) / (t1.2.2 : ℝ)| ≤ patchW U V M := by
              rw [← hv_eq] at hp2; rw [abs_le]; constructor <;> linarith only [hp1.2.1, hp1.2.2, hp2.2.1, hp2.2.2]
            have hdu : |(t1.2.1 : ℝ) - (t2.2.1 : ℝ)| < 1 := by
              have h1 : |(t1.2.1 : ℝ) - (t2.2.1 : ℝ)| = |(t1.2.1 : ℝ) / (t1.2.2 : ℝ) - (t2.2.1 : ℝ) / (t1.2.2 : ℝ)| * (t1.2.2 : ℝ) := by
                rw [← sub_div, abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']
              rw [h1]
              have h2 : patchW U V M * (2 * (V : ℝ)) = 3 * (U : ℝ) / (M : ℝ) := by
                dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
              have h3 : 3 * (U : ℝ) / (M : ℝ) < 1 := by
                rw [div_lt_one hMR]; exact_mod_cast h3U_lt_M
              have h4 : |(t1.2.1 : ℝ) / (t1.2.2 : ℝ) - (t2.2.1 : ℝ) / (t1.2.2 : ℝ)| * (t1.2.2 : ℝ) ≤ patchW U V M * (2 * (V : ℝ)) :=
                mul_le_mul hdiff_r hv_hi hv_pos.le (by dsimp [patchW]; positivity)
              linarith
            have hu_eq : t1.2.1 = t2.2.1 := by
              have hZ : |(t1.2.1 : ℤ) - (t2.2.1 : ℤ)| < 1 := by exact_mod_cast hdu
              rcases abs_lt.mp hZ with ⟨_, _⟩; omega
            exact diagSet_unique_ab hUV2 hp1.1 hp2.1 hu_eq hv_eq
          have h1R : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF_le1
          linarith
        · by_cases hc1_0 : c1 = 0
          · -- c1 = 0 => c2 = c3 = c4 = 0, c5 ≠ 0, Fval = c5 * u^4 fixes u uniquely!
            rw [hc1_0] at h4th5 h4th3
            have hc2_0 : c2 = 0 := by nlinarith only [h4th5]
            rw [hc2_0] at h4th3
            have hc3_0 : c3 = 0 := by nlinarith only [h4th3]
            rw [hc3_0] at h4th1
            have hc4_0 : c4 = 0 := by nlinarith only [h4th1]
            have hF_le1 : F.card ≤ 1 := by
              refine Finset.card_le_one.mpr ?_
              intro t1 ht1 t2 ht2
              have he1 : Fval t1 = R := (mem_filter.mp ht1).2
              have he2 : Fval t2 = R := (mem_filter.mp ht2).2
              have hu4 : (t1.2.1 : ℤ) ^ 4 = (t2.2.1 : ℤ) ^ 4 := by
                have : c5 * (t1.2.1 : ℤ) ^ 4 = c5 * (t2.2.1 : ℤ) ^ 4 := by
                  have h1' : Fval t1 = c5 * (t1.2.1 : ℤ) ^ 4 := by dsimp [Fval]; rw [hc1_0, hc2_0, hc3_0, hc4_0]; ring
                  have h2' : Fval t2 = c5 * (t2.2.1 : ℤ) ^ 4 := by dsimp [Fval]; rw [hc1_0, hc2_0, hc3_0, hc4_0]; ring
                  linarith only [he1, he2, h1', h2']
                exact mul_left_cancel₀ hc5_0 this
              have hu_eq : t1.2.1 = t2.2.1 := by
                have hnat : t1.2.1 ^ 4 = t2.2.1 ^ 4 := by exact_mod_cast hu4
                exact (Nat.pow_left_inj (by norm_num : 4 ≠ 0)).mp hnat
              have hp1 := mem_filter.mp (hT_sub_p (mem_filter.mp (mem_filter.mp ht1).1).1)
              have hp2 := mem_filter.mp (hT_sub_p (mem_filter.mp (mem_filter.mp ht2).1).1)
              have hu_ico := mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp1.1).1).2).1
              have hv1_ico := mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp1.1).1).2).2
              have hv2_ico := mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp2.1).1).2).2
              have hu_pos : (0 : ℝ) < (t1.2.1 : ℝ) := by exact_mod_cast (show 0 < t1.2.1 by omega)
              have hv1_pos : (0 : ℝ) < (t1.2.2 : ℝ) := by exact_mod_cast (show 0 < t1.2.2 by omega)
              have hv2_pos : (0 : ℝ) < (t2.2.2 : ℝ) := by exact_mod_cast (show 0 < t2.2.2 by omega)
              have hdiff_r : |(t1.2.1 : ℝ) / (t1.2.2 : ℝ) - (t1.2.1 : ℝ) / (t2.2.2 : ℝ)| ≤ patchW U V M := by
                rw [← hu_eq] at hp2; rw [abs_le]; constructor <;> linarith only [hp1.2.1, hp1.2.2, hp2.2.1, hp2.2.2]
              have hdv : |(t2.2.2 : ℝ) - (t1.2.2 : ℝ)| < 1 := by
                have h1 : (t1.2.1 : ℝ) / (t1.2.2 : ℝ) - (t1.2.1 : ℝ) / (t2.2.2 : ℝ) =
                    (t1.2.1 : ℝ) * ((t2.2.2 : ℝ) - (t1.2.2 : ℝ)) / ((t1.2.2 : ℝ) * (t2.2.2 : ℝ)) := by
                  field_simp [hv1_pos.ne', hv2_pos.ne']
                rw [h1, abs_div, abs_mul, abs_of_pos hu_pos, abs_of_pos (mul_pos hv1_pos hv2_pos),
                  div_le_iff₀ (mul_pos hv1_pos hv2_pos)] at hdiff_r
                have hv12 : (t1.2.2 : ℝ) * (t2.2.2 : ℝ) ≤ 4 * (V : ℝ) ^ 2 := by
                  have ha : (t1.2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hv1_ico.2.le
                  have hb : (t2.2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hv2_ico.2.le
                  nlinarith
                have hu_lo : (U : ℝ) ≤ (t1.2.1 : ℝ) := by exact_mod_cast hu_ico.1
                have h2 : (U : ℝ) * |(t2.2.2 : ℝ) - (t1.2.2 : ℝ)| ≤ 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by
                  calc
                    (U : ℝ) * |(t2.2.2 : ℝ) - (t1.2.2 : ℝ)| ≤ (t1.2.1 : ℝ) * |(t2.2.2 : ℝ) - (t1.2.2 : ℝ)| :=
                      mul_le_mul_of_nonneg_right hu_lo (abs_nonneg _)
                    _ ≤ patchW U V M * ((t1.2.2 : ℝ) * (t2.2.2 : ℝ)) := hdiff_r
                    _ ≤ patchW U V M * (4 * (V : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hv12 (by dsimp [patchW]; positivity)
                    _ = 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by dsimp [patchW]; field_simp [hMR.ne', hVR.ne']; ring
                have h3 : |(t2.2.2 : ℝ) - (t1.2.2 : ℝ)| ≤ 6 * (V : ℝ) / (M : ℝ) := by
                  have hrew : 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) = (U : ℝ) * (6 * (V : ℝ) / (M : ℝ)) := by ring
                  rw [hrew] at h2; exact le_of_mul_le_mul_left h2 hUR
                have h4 : 6 * (V : ℝ) / (M : ℝ) < 1 := by rw [div_lt_one hMR]; exact_mod_cast h6V_lt_M
                linarith
              have hv_eq : t1.2.2 = t2.2.2 := by
                have hZ : |(t2.2.2 : ℤ) - (t1.2.2 : ℤ)| < 1 := by exact_mod_cast hdv
                rcases abs_lt.mp hZ with ⟨_, _⟩; omega
              exact diagSet_unique_ab hUV2 hp1.1 hp2.1 hu_eq hv_eq
            have h1R : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF_le1
            linarith
          · -- Main perfect 4th power case: c5 ≠ 0 ∧ c1 ≠ 0!
            obtain ⟨p, q, σ, lam, hp1, hq1, hcop, hσ, hlam_ne, hc5_e, hc4_e, hc3_e, hc2_e, hc1_e⟩ :=
              quartic_perfect_4th_extract hc5_0 hc1_0 h4th1 h4th2 h4th3
            have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
            -- Since T is nonempty (tw ∈ T), lam divides c6!
            have hlam_dvd_c6 : lam ∣ c6 := by
              have hr := hrel tw htw
              refine ⟨-((tw.1.1 : ℤ) * (tw.2.2 : ℤ) ^ 2 * (q : ℤ) ^ 4 +
                4 * σ * (tw.1.1 : ℤ) * (tw.2.1 : ℤ) * (tw.2.2 : ℤ) * (p : ℤ) * (q : ℤ) ^ 3 +
                6 * (tw.1.2 : ℤ) * (tw.2.2 : ℤ) ^ 2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 +
                4 * σ * (tw.1.2 : ℤ) * (tw.2.1 : ℤ) * (tw.2.2 : ℤ) * (p : ℤ) ^ 3 * (q : ℤ) +
                (tw.1.2 : ℤ) * (tw.2.1 : ℤ) ^ 2 * (p : ℤ) ^ 4), ?_⟩
              rw [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e] at hr
              linarith only [hr]
            rcases hlam_dvd_c6 with ⟨c6_0, hc6_e⟩
            set K0 : ℤ := 3 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 - c6_0
            have hK0_ne : K0 ≠ 0 := by
              intro h0
              have hres_eq : (a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1) =
                  lam ^ 4 * K0 ^ 4 := by
                dsimp [a1, b1, g1, a2, b2, g2, K0]
                rw [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e, hc6_e]
                rcases hσ with rfl | rfl <;> ring
              rw [h0, zero_pow (by norm_num), mul_zero] at hres_eq
              exact hRes_ne hres_eq
            have hF_eq_d4 : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
                Fval t = lam * ((q : ℤ) * (t.2.2 : ℤ) + σ * (p : ℤ) * (t.2.1 : ℤ)) ^ 4 := by
              intro t
              dsimp [Fval]; rw [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e]
              rcases hσ with rfl | rfl <;> ring
            -- Split F into positive d and negative d (note d ≠ 0 since Fval t = R ≠ 0 on F!)
            let L (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := (q : ℤ) * (t.2.2 : ℤ) + σ * (p : ℤ) * (t.2.1 : ℤ)
            have hL_ne0 : ∀ t ∈ F, L t ≠ 0 := by
              intro t ht h0
              have hFne : Fval t ≠ 0 := (mem_filter.mp (mem_filter.mp ht).1).2
              rw [hF_eq_d4 t] at hFne
              change lam * (L t) ^ 4 ≠ 0 at hFne
              rw [h0] at hFne; simp at hFne
            let Fpos := F.filter fun t => 0 < L t
            let Fneg := F.filter fun t => L t < 0
            have hF_split : F.card ≤ Fpos.card + Fneg.card := by
              have hsub : F ⊆ Fpos ∪ Fneg := by
                intro t ht
                rcases lt_or_gt_of_ne (hL_ne0 t ht) with hlt | hgt
                · exact mem_union_right _ (mem_filter.mpr ⟨ht, hlt⟩)
                · exact mem_union_left _ (mem_filter.mpr ⟨ht, hgt⟩)
              exact (card_le_card hsub).trans (card_union_le _ _)
            have hhalf_bd : ∀ (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (_hH : H ⊆ F)
                (d0 : ℤ) (hd0 : d0 ≠ 0) (hL_eq : ∀ t ∈ H, L t = d0),
                (H.card : ℝ) ≤ 2 + 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
                  2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) :=
              fun H hH d0 hd0 hL_eq =>
                perfect_4th_half_bound hU1 hV1 hMpos hPcut1 hDcut1 hUV2 h6UV_le_M hp1 hq1 hcop
                  hσ hlam_ne hd0 hc5_e hc4_e hc3_e hc2_e hc1_e hc6_e hK0_ne H
                  (fun t ht => hT_sub_p (mem_filter.mp (mem_filter.mp (hH ht)).1).1)
                  (fun t ht => hT_not4 t (mem_filter.mp (mem_filter.mp (hH ht)).1).1)
                  (fun t ht => hrel t (mem_filter.mp (mem_filter.mp (hH ht)).1).1)
                  hL_eq
            have hFpos_bd : (Fpos.card : ℝ) ≤ 2 + 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
                2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) := by
              by_cases hemp : Fpos = ∅
              · rw [hemp, card_empty, Nat.cast_zero]; positivity
              · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
                have hd0_pos : 0 < L t0 := (mem_filter.mp ht0).2
                apply hhalf_bd Fpos (filter_subset _ _) (L t0) (by omega)
                intro t ht
                have hdt_pos : 0 < L t := (mem_filter.mp ht).2
                have he1 : Fval t = R := (mem_filter.mp (mem_filter.mp ht).1).2
                have he0 : Fval t0 = R := (mem_filter.mp (mem_filter.mp ht0).1).2
                have h4 : (L t) ^ 4 = (L t0) ^ 4 := by
                  have : lam * (L t) ^ 4 = lam * (L t0) ^ 4 := by
                    rw [← hF_eq_d4 t, ← hF_eq_d4 t0, he1, he0]
                  exact mul_left_cancel₀ hlam_ne this
                have h4N : (L t).toNat ^ 4 = (L t0).toNat ^ 4 := by
                  have h1 : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (by omega)
                  have h0 : ((L t0).toNat : ℤ) = L t0 := Int.toNat_of_nonneg (by omega)
                  exact_mod_cast (by rw [h1, h0]; exact h4 : ((L t).toNat : ℤ) ^ 4 = ((L t0).toNat : ℤ) ^ 4)
                have hN := (Nat.pow_left_inj (by norm_num : 4 ≠ 0)).mp h4N
                omega
            have hFneg_bd : (Fneg.card : ℝ) ≤ 2 + 6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
                2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) := by
              by_cases hemp : Fneg = ∅
              · rw [hemp, card_empty, Nat.cast_zero]; positivity
              · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
                have hd0_neg : L t0 < 0 := (mem_filter.mp ht0).2
                apply hhalf_bd Fneg (filter_subset _ _) (L t0) (by omega)
                intro t ht
                have hdt_neg : L t < 0 := (mem_filter.mp ht).2
                have he1 : Fval t = R := (mem_filter.mp (mem_filter.mp ht).1).2
                have he0 : Fval t0 = R := (mem_filter.mp (mem_filter.mp ht0).1).2
                have h4 : (-L t) ^ 4 = (-L t0) ^ 4 := by
                  have : lam * (L t) ^ 4 = lam * (L t0) ^ 4 := by
                    rw [← hF_eq_d4 t, ← hF_eq_d4 t0, he1, he0]
                  have := mul_left_cancel₀ hlam_ne this
                  linarith [show (-L t) ^ 4 = (L t) ^ 4 by ring, show (-L t0) ^ 4 = (L t0) ^ 4 by ring]
                have h4N : (-L t).toNat ^ 4 = (-L t0).toNat ^ 4 := by
                  have h1 : ((-L t).toNat : ℤ) = -L t := Int.toNat_of_nonneg (by omega)
                  have h0 : ((-L t0).toNat : ℤ) = -L t0 := Int.toNat_of_nonneg (by omega)
                  exact_mod_cast (by rw [h1, h0]; exact h4 : ((-L t).toNat : ℤ) ^ 4 = ((-L t0).toNat : ℤ) ^ 4)
                have hN := (Nat.pow_left_inj (by norm_num : 4 ≠ 0)).mp h4N
                omega
            have hF_le : (F.card : ℝ) ≤ (Fpos.card : ℝ) + (Fneg.card : ℝ) := by exact_mod_cast hF_split
            dsimp [B_fib]
            have hrew1 : 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) =
                2 * (6 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ))) := by ring
            have hrew2 : 4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) =
                2 * (2 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) := by ring
            linarith only [hF_le, hFpos_bd, hFneg_bd, hrew1, hrew2]
    have hT1_bd : (T1.card : ℝ) ≤ (2 * (Ndiv.divisors.card : ℝ)) * B_fib := by
      have h1 : (T1.card : ℝ) ≤ ∑ R ∈ Mpos, ((T1.filter fun t => Fval t = R).card : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      calc
        (T1.card : ℝ) ≤ ∑ _R ∈ Mpos, B_fib := h1.trans (sum_le_sum hfib)
        _ = (Mpos.card : ℝ) * B_fib := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (Ndiv.divisors.card : ℝ)) * B_fib := mul_le_mul_of_nonneg_right hMpos_card (by linarith)
    have hsplitR : (T.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hsplit
    have hT0R : (T0.card : ℝ) ≤ 4 := by exact_mod_cast hT0_card
    dsimp [B_fib] at hT1_bd; linarith

/-! Section 8C: Unified patch bound, global S_other / S_case3 / S_case4 bounds, and main_large_X_6x6 -/

private lemma patch_other_6x6_bound {X U V h M Q Pcut Dcut idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hPcut1 : 1 ≤ Pcut) (hDcut1 : 1 ≤ Dcut)
    (hh60000 : h ^ 60000 ≤ X) (hUV2 : X ≤ (U * V) ^ 2) (hUV_le_X : U * V ≤ X) (hU8h : 8 * h ≤ U ^ 2)
    (hU_hi : U ^ 100 ≤ X ^ 40) (hV_hi : V ^ 100 ≤ X ^ 40)
    (hM_spec : 10000000 * h * X ^ 4 < M ^ 7)
    (hMUV : 20 * X ≤ M * (U * V)) (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (h3U_lt_M : 3 * U < M) (h6V_lt_M : 6 * V < M) (h6UV_le_M : 36 * (U * V) ≤ M ^ 2)
    (S_other : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_other : ∀ t ∈ S_other, t ∈ diagSet X U V h ∧ ¬ isCase3 U V h Q t ∧ ¬ isCase4Small U V Pcut Dcut t) :
    ∃ N_idx : ℕ, 1 ≤ N_idx ∧ N_idx ≤ 10 ^ 40 * h ^ 8 * X ^ 60 ∧
      ((S_other ∩ patchSet X U V h M idx).card : ℝ) ≤
        5 + max (1 + (h : ℝ) ^ 3)
          (450 * (1 + 2 * (N_idx.divisors.card : ℝ)) *
            (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
              12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
              4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)))) := by
  classical
  have h1big : 1 ≤ 10 ^ 40 * h ^ 8 * X ^ 60 := by
    have : 0 < 10 ^ 40 * h ^ 8 * X ^ 60 := by positivity
    omega
  set T := S_other ∩ patchSet X U V h M idx
  have hT_sub_p : T ⊆ patchSet X U V h M idx := inter_subset_right
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (hS_other t (mem_inter.mp ht).1).1
  have hT_not3 : ∀ t ∈ T, ¬ isCase3 U V h Q t := fun t ht => (hS_other t (mem_inter.mp ht).1).2.1
  have hT_not4 : ∀ t ∈ T, ¬ isCase4Small U V Pcut Dcut t := fun t ht => (hS_other t (mem_inter.mp ht).1).2.2
  have hB1 : (1 : ℤ) ≤ 4 * (X : ℤ) ^ 2 := by
    have h1 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X (by omega)
    have h2 : (1 : ℤ) ≤ (X : ℤ) ^ 2 := by exact_mod_cast h1
    omega
  obtain ⟨c, ⟨j0, hj0⟩, hc_bd, hcortho⟩ :=
    exists_ortho_vec_of_det6_zero T vecOf6 hB1
      (fun s hs j => vecOf6_bound hX1 hU1 hV1 hU_hi hV_hi hUV_le_X s (hT_sub_d hs) j)
      (fun s hs => det6_zero_on_patch hX1 hU1 hV1 hh1 hMpos hh60000 hM_spec s (fun i => hT_sub_p (hs i)))
  set c1 := c 0; set c2 := c 1; set c3 := c 2; set c4 := c 3; set c5 := c 4; set c6 := c 5
  have hcne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0 ∨ c6 ≠ 0 := by
    fin_cases j0
    · exact Or.inl hj0
    · exact Or.inr (Or.inl hj0)
    · exact Or.inr (Or.inr (Or.inl hj0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hj0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hj0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hj0))))
  have hc122 : ∀ j : Fin 6, |c j| ≤ 122880 * (X : ℤ) ^ 10 := by
    intro j
    have h := hc_bd j
    have hring : 120 * (4 * (X : ℤ) ^ 2) ^ 5 = 122880 * (X : ℤ) ^ 10 := by ring
    linarith only [h, hring]
  have hrel : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ) ^ 2) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) * (t.2.2 : ℤ)) +
      c5 * ((t.1.2 : ℤ) * (t.2.1 : ℤ) ^ 2) + c6 = 0 := by
    intro t ht
    have h := hcortho t ht
    simp only [Fin.sum_univ_six, vecOf6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, mul_one] at h
    exact h
  set a1 : ℤ := (h : ℤ) * c5; set b1 : ℤ := (h : ℤ) * c4; set g1 : ℤ := (h : ℤ) * c3 - c6
  set a2 : ℤ := -c6; set b2 : ℤ := -(h : ℤ) * c2; set g2 : ℤ := -(h : ℤ) * c1
  set Res : ℤ := (a1 * g2 - a2 * g1) ^ 2 - (a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1)
  set Zbig : ℝ := 4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
    12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
    4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))
  by_cases hRes0 : Res = 0
  · obtain ⟨Nd, hNd1, hNd_hi, hT_bd⟩ :=
      res_zero_patch_bound hX1 hU1 hV1 hh1 hMpos hUV2 hU8h hMUV hQ_sq_gt T hT_sub_p hT_not3
        hcne ⟨hc122 0, hc122 1, hc122 2, hc122 3, hc122 4, hc122 5⟩ hrel hRes0
    refine ⟨Nd, hNd1, hNd_hi, ?_⟩
    have hmono : 300 * (1 + 2 * (Nd.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) ≤
        450 * (1 + 2 * (Nd.divisors.card : ℝ)) * Zbig := by
      have hZ : 1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) ≤ Zbig := by
        dsimp [Zbig]
        linarith [show (0 : ℝ) ≤ 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) by positivity,
          show (0 : ℝ) ≤ 4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) by positivity]
      have h1 : 300 * (1 + 2 * (Nd.divisors.card : ℝ)) ≤ 450 * (1 + 2 * (Nd.divisors.card : ℝ)) := by
        have : (0 : ℝ) ≤ 1 + 2 * (Nd.divisors.card : ℝ) := by positivity
        linarith
      exact mul_le_mul h1 hZ (by positivity) (by positivity)
    have hmax_le : max (1 + (h : ℝ) ^ 3)
        (300 * (1 + 2 * (Nd.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) ≤
        max (1 + (h : ℝ) ^ 3) (450 * (1 + 2 * (Nd.divisors.card : ℝ)) * Zbig) :=
      max_le_max_left _ hmono
    linarith
  · set Ndiv : ℕ := Res.natAbs
    have hNdiv_pos : 1 ≤ Ndiv := Int.natAbs_pos.mpr hRes0
    have hNdiv_hi : Ndiv ≤ 10 ^ 40 * h ^ 8 * X ^ 60 := by
      set C0 : ℤ := 300000 * (h : ℤ) * (X : ℤ) ^ 10
      have hC0_nn : 0 ≤ C0 := by positivity
      have hhZ : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh1
      have hX10 : (0 : ℤ) ≤ (X : ℤ) ^ 10 := by positivity
      have h122 : ∀ z : ℤ, |z| ≤ 122880 * (X : ℤ) ^ 10 → |(h : ℤ) * z| ≤ 122880 * (h : ℤ) * (X : ℤ) ^ 10 := by
        intro z hz; rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (h : ℤ))]
        have := mul_le_mul_of_nonneg_left hz (by omega : (0 : ℤ) ≤ (h : ℤ))
        linarith only [this, show (h : ℤ) * (122880 * (X : ℤ) ^ 10) = 122880 * (h : ℤ) * (X : ℤ) ^ 10 by ring]
      have h122p : ∀ z : ℤ, |z| ≤ 122880 * (X : ℤ) ^ 10 → |z| ≤ 122880 * (h : ℤ) * (X : ℤ) ^ 10 := by
        intro z hz
        have := mul_le_mul_of_nonneg_right hhZ (show (0 : ℤ) ≤ 122880 * (X : ℤ) ^ 10 by positivity)
        linarith only [hz, this, show (h : ℤ) * (122880 * (X : ℤ) ^ 10) = 122880 * (h : ℤ) * (X : ℤ) ^ 10 by ring]
      have hhX10 : (0 : ℤ) ≤ (h : ℤ) * (X : ℤ) ^ 10 := mul_nonneg (by omega) hX10
      have ha1 : |a1| ≤ C0 := by have h' := h122 c5 (hc122 4); dsimp [a1, C0]; linarith only [h', hhX10]
      have hb1 : |b1| ≤ C0 := by have h' := h122 c4 (hc122 3); dsimp [b1, C0]; linarith only [h', hhX10]
      have hg1 : |g1| ≤ C0 := by
        have h1 := h122 c3 (hc122 2); have h2 := h122p c6 (hc122 5); have h3 := abs_sub ((h : ℤ) * c3) c6
        dsimp [g1, C0]; linarith only [h1, h2, h3, hhX10]
      have ha2 : |a2| ≤ C0 := by have h' := h122p c6 (hc122 5); dsimp [a2, C0]; rw [abs_neg]; linarith only [h', hhX10]
      have hb2 : |b2| ≤ C0 := by have h' := h122 c2 (hc122 1); dsimp [b2, C0]; rw [neg_mul, abs_neg]; linarith only [h', hhX10]
      have hg2 : |g2| ≤ C0 := by have h' := h122 c1 (hc122 0); dsimp [g2, C0]; rw [neg_mul, abs_neg]; linarith only [h', hhX10]
      have hm12 : |a1 * b2 - a2 * b1| ≤ 2 * C0 ^ 2 := by
        have h1 : |a1 * b2| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha1 hb2 (abs_nonneg _) hC0_nn
        have h2 : |a2 * b1| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha2 hb1 (abs_nonneg _) hC0_nn
        exact le_trans (abs_sub _ _) (by linarith)
      have hm13 : |a1 * g2 - a2 * g1| ≤ 2 * C0 ^ 2 := by
        have h1 : |a1 * g2| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha1 hg2 (abs_nonneg _) hC0_nn
        have h2 : |a2 * g1| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha2 hg1 (abs_nonneg _) hC0_nn
        exact le_trans (abs_sub _ _) (by linarith)
      have hm23 : |b1 * g2 - b2 * g1| ≤ 2 * C0 ^ 2 := by
        have h1 : |b1 * g2| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hb1 hg2 (abs_nonneg _) hC0_nn
        have h2 : |b2 * g1| ≤ C0 ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hb2 hg1 (abs_nonneg _) hC0_nn
        exact le_trans (abs_sub _ _) (by linarith)
      have hRes_bd : |Res| ≤ 8 * C0 ^ 4 := by
        have h1 : |(a1 * g2 - a2 * g1) ^ 2| ≤ (2 * C0 ^ 2) ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm13 2
        have h2 : |(a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1)| ≤ (2 * C0 ^ 2) ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hm12 hm23 (abs_nonneg _) (by positivity)
        have h3 := abs_sub ((a1 * g2 - a2 * g1) ^ 2) ((a1 * b2 - a2 * b1) * (b1 * g2 - b2 * g1))
        dsimp [Res]; linarith [h1, h2, h3, show (2 * C0 ^ 2) ^ 2 + (2 * C0 ^ 2) ^ 2 = 8 * C0 ^ 4 by ring]
      have h8C4 : 8 * C0 ^ 4 ≤ 10 ^ 40 * (h : ℤ) ^ 8 * (X : ℤ) ^ 60 := by
        dsimp [C0]
        have hh48 : (h : ℤ) ^ 4 ≤ (h : ℤ) ^ 8 := pow_le_pow_right₀ hhZ (by norm_num)
        have hX4060 : (X : ℤ) ^ 40 ≤ (X : ℤ) ^ 60 := pow_le_pow_right₀ (by exact_mod_cast hX1) (by norm_num)
        have : 8 * (300000 * (h : ℤ) * (X : ℤ) ^ 10) ^ 4 = (8 * 300000 ^ 4) * (h : ℤ) ^ 4 * (X : ℤ) ^ 40 := by ring
        rw [this]
        have hm1 := mul_le_mul (show (8 * 300000 ^ 4 : ℤ) ≤ 10 ^ 40 by norm_num) hh48 (by positivity) (by norm_num)
        exact mul_le_mul hm1 hX4060 (by positivity) (by positivity)
      have hZ : (Ndiv : ℤ) ≤ 10 ^ 40 * (h : ℤ) ^ 8 * (X : ℤ) ^ 60 := by
        dsimp [Ndiv]; rw [← Int.abs_eq_natAbs]; exact le_trans hRes_bd h8C4
      exact_mod_cast hZ
    by_cases hnon4th : 8 * c3 * c5 ≠ 3 * c4 ^ 2 ∨ 6 * c2 * c5 ≠ c3 * c4 ∨
        24 * c1 * c5 + 3 * c2 * c4 ≠ 2 * c3 ^ 2 ∨ 6 * c1 * c4 ≠ c2 * c3 ∨ 8 * c1 * c3 ≠ 3 * c2 ^ 2
    · have hle := case2_quartic_jarnik_bound hU1 hV1 hMpos hUV2 T hT_sub_p hRes0 hnon4th hrel
      refine ⟨Ndiv, hNdiv_pos, hNdiv_hi, ?_⟩
      have hZ : 1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) ≤ Zbig := by
        dsimp [Zbig]
        linarith [show (0 : ℝ) ≤ 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) by positivity,
          show (0 : ℝ) ≤ 4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) by positivity]
      have h1 : 450 * (1 + 2 * (Ndiv.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) ≤
          450 * (1 + 2 * (Ndiv.divisors.card : ℝ)) * Zbig :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
      have hmax := le_max_right (1 + (h : ℝ) ^ 3) (450 * (1 + 2 * (Ndiv.divisors.card : ℝ)) * Zbig)
      linarith
    · push Not at hnon4th
      have hle := perfect_4th_patch_bound hX1 hU1 hV1 hh1 hMpos hPcut1 hDcut1 hUV2
        h3U_lt_M h6V_lt_M h6UV_le_M T hT_sub_p hT_not4 hRes0
        hnon4th.1 hnon4th.2.1 hnon4th.2.2.1 hnon4th.2.2.2.1 hnon4th.2.2.2.2 hrel
      refine ⟨Ndiv, hNdiv_pos, hNdiv_hi, ?_⟩
      have hZ : 4 + 12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
          4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)) ≤ Zbig := by
        dsimp [Zbig]; linarith [show (0 : ℝ) ≤ ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
      have h1 : 2 * (Ndiv.divisors.card : ℝ) ≤ 450 * (1 + 2 * (Ndiv.divisors.card : ℝ)) := by
        have : (0 : ℝ) ≤ (Ndiv.divisors.card : ℝ) := Nat.cast_nonneg _; linarith
      have h2 := mul_le_mul h1 hZ (by positivity) (by positivity)
      have hmax := le_max_right (1 + (h : ℝ) ^ 3) (450 * (1 + 2 * (Ndiv.divisors.card : ℝ)) * Zbig)
      linarith

private lemma S_other_6x6_bound {Cdiv X0 X U V h M Pcut Dcut : ℕ}
    (hCdiv1 : 1 ≤ Cdiv) (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 60000 ≤ Cdiv * N)
    (hX0_1 : 1 ≤ X0) (hX0_pow : ∀ k ≤ 7000000, 2 ^ k ≤ X0)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hPcut1 : 1 ≤ Pcut) (hDcut1 : 1 ≤ Dcut)
    (hh60000 : h ^ 60000 ≤ X)
    (hUV_lo : X ^ 299 ≤ (U * V) ^ 500) (hUV_hi : (U * V) ^ 1000 ≤ X ^ 630)
    (hM_hi : M ^ 7 ≤ 1280000000 * h * X ^ 4)
    (hPcut_lo : X ^ 489 ≤ Pcut ^ 1000) (hDcut_lo : X ^ 34 ≤ Dcut ^ 1000)
    (hDcut_hi : Dcut ^ 1000 ≤ 2 ^ 1000 * X ^ 34)
    (S_other : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_sub : S_other ⊆ diagSet X U V h)
    (hpatch_other : ∀ idx ∈ range M,
      ∃ N_idx : ℕ, 1 ≤ N_idx ∧ N_idx ≤ 10 ^ 40 * h ^ 8 * X ^ 60 ∧
        ((S_other ∩ patchSet X U V h M idx).card : ℝ) ≤
          5 + max (1 + (h : ℝ) ^ 3)
            (450 * (1 + 2 * (N_idx.divisors.card : ℝ)) *
              (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
                12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
                4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))))) :
    (S_other.card : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := by
  classical
  have hX1 : 1 ≤ X := le_trans hX0_1 hXbig
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hCdiv7 : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hCdiv1)
  have hh60000R : (h : ℝ) ^ 60000 ≤ (X : ℝ) := by exact_mod_cast hh60000
  have hM_hiR : (M : ℝ) ^ 7 ≤ 1280000000 * (h : ℝ) * (X : ℝ) ^ 4 := by exact_mod_cast hM_hi
  have hUV_loR : (X : ℝ) ^ 299 ≤ ((U : ℝ) * (V : ℝ)) ^ 500 := by exact_mod_cast hUV_lo
  have hUV_hiR : ((U : ℝ) * (V : ℝ)) ^ 1000 ≤ (X : ℝ) ^ 630 := by exact_mod_cast hUV_hi
  have hPcut_loR : (X : ℝ) ^ 489 ≤ (Pcut : ℝ) ^ 1000 := by exact_mod_cast hPcut_lo
  have hDcut_loR : (X : ℝ) ^ 34 ≤ (Dcut : ℝ) ^ 1000 := by exact_mod_cast hDcut_lo
  have hDcut_hiR : (Dcut : ℝ) ^ 1000 ≤ (2 : ℝ) ^ 1000 * (X : ℝ) ^ 34 := by exact_mod_cast hDcut_hi
  have hcover := patch_cover (X := X) (U := U) (V := V) (h := h) hU1 hV1 hMpos
  have hcov_other : S_other ⊆ (range M).biUnion fun idx => S_other ∩ patchSet X U V h M idx := by
    intro t ht; rcases mem_biUnion.mp (hcover (hS_sub ht)) with ⟨idx, hidx, htp⟩
    exact mem_biUnion.mpr ⟨idx, hidx, mem_inter.mpr ⟨ht, htp⟩⟩
  have hsum_other : (S_other.card : ℝ) ≤ ∑ idx ∈ range M, ((S_other ∩ patchSet X U V h M idx).card : ℝ) := by
    exact_mod_cast (card_le_card hcov_other).trans card_biUnion_le
  have hM_ne : (range M).Nonempty := ⟨0, mem_range.mpr hMpos⟩
  obtain ⟨idx0, hidx0, hmax_idx⟩ :=
    (range M).exists_max_image (fun idx => ((S_other ∩ patchSet X U V h M idx).card : ℝ)) hM_ne
  have hS_le_M : (S_other.card : ℝ) ≤ (M : ℝ) * ((S_other ∩ patchSet X U V h M idx0).card : ℝ) := by
    calc (S_other.card : ℝ) ≤ ∑ idx ∈ range M, ((S_other ∩ patchSet X U V h M idx).card : ℝ) := hsum_other
      _ ≤ ∑ _idx ∈ range M, ((S_other ∩ patchSet X U V h M idx0).card : ℝ) := sum_le_sum fun i hi => hmax_idx i hi
      _ = (M : ℝ) * ((S_other ∩ patchSet X U V h M idx0).card : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]
  obtain ⟨N0, hN0_pos, hN0_hi, hcard0⟩ := hpatch_other idx0 hidx0
  set τ0 := N0.divisors.card
  have hτ0_ge1 : 1 ≤ τ0 := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hτ0_1 : (1 : ℝ) ≤ (τ0 : ℝ) := by exact_mod_cast hτ0_ge1
  have hτ0_420000 : (τ0 : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 422 := by
    have h1 : (τ0 : ℝ) ^ 60000 ≤ (Cdiv : ℝ) * (10 : ℝ) ^ 40 * (h : ℝ) ^ 8 * (X : ℝ) ^ 60 := by
      have ha : τ0 ^ 60000 ≤ Cdiv * (10 ^ 40 * h ^ 8 * X ^ 60) :=
        le_trans (hdiv N0 hN0_pos) (Nat.mul_le_mul_left Cdiv hN0_hi)
      have hR : (τ0 : ℝ) ^ 60000 ≤ ((Cdiv * (10 ^ 40 * h ^ 8 * X ^ 60) : ℕ) : ℝ) := by exact_mod_cast ha
      push_cast at hR; linarith only [hR]
    have hconst : ((10 : ℝ) ^ 40) ^ 7 ≤ (X : ℝ) := by
      have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      have h2X : (2 : ℝ) ^ 1120 ≤ (X : ℝ) := by
        have hnat : 2 ^ 1120 ≤ X := le_trans (hX0_pow 1120 (by norm_num)) hXbig
        exact_mod_cast hnat
      calc ((10 : ℝ) ^ 40) ^ 7 = (10 : ℝ) ^ 280 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ 4) ^ 280 := pow_le_pow_left₀ (by norm_num) h10 280
        _ = (2 : ℝ) ^ 1120 := by rw [← pow_mul]
        _ ≤ (X : ℝ) := h2X
    have hh56 : (h : ℝ) ^ 56 ≤ (X : ℝ) := by
      have : h ^ 56 ≤ h ^ 60000 := Nat.pow_le_pow_right hh1 (by norm_num)
      exact_mod_cast le_trans this hh60000
    calc (τ0 : ℝ) ^ 420000 = ((τ0 : ℝ) ^ 60000) ^ 7 := by rw [← pow_mul]
      _ ≤ ((Cdiv : ℝ) * (10 : ℝ) ^ 40 * (h : ℝ) ^ 8 * (X : ℝ) ^ 60) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
      _ = (Cdiv : ℝ) ^ 7 * (((10 : ℝ) ^ 40) ^ 7) * (h : ℝ) ^ 56 * (X : ℝ) ^ 420 := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul (h : ℝ) 8 7, ← pow_mul (X : ℝ) 60 7]
      _ ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 420 := by
          have hm1 := mul_le_mul_of_nonneg_left hconst (show 0 ≤ (Cdiv : ℝ) ^ 7 by positivity)
          have hm2 := mul_le_mul hm1 hh56 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 422 := by
          rw [mul_assoc ((Cdiv : ℝ) ^ 7), mul_assoc ((Cdiv : ℝ) ^ 7), mul_assoc (X : ℝ), ← pow_succ', ← pow_succ']
  -- Bound M^420000, B_jarnik^420000, B_width^420000, B_quad^420000!
  have h128_le : (1280000000 : ℝ) ^ 60000 ≤ (X : ℝ) := by
    have h1 : (1280000000 : ℝ) ≤ (2 : ℝ) ^ 31 := by norm_num
    have h2X : (2 : ℝ) ^ 1860000 ≤ (X : ℝ) := by
      have hnat : 2 ^ 1860000 ≤ X := le_trans (hX0_pow 1860000 (by norm_num)) hXbig
      exact_mod_cast hnat
    calc (1280000000 : ℝ) ^ 60000 ≤ ((2 : ℝ) ^ 31) ^ 60000 := pow_le_pow_left₀ (by norm_num) h1 60000
      _ = (2 : ℝ) ^ 1860000 := by rw [← pow_mul]
      _ ≤ (X : ℝ) := h2X
  have hM420 : (M : ℝ) ^ 420000 ≤ (X : ℝ) ^ 240002 := by
    calc (M : ℝ) ^ 420000 = ((M : ℝ) ^ 7) ^ 60000 := by rw [← pow_mul]
      _ ≤ (1280000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 60000 := pow_le_pow_left₀ (by positivity) hM_hiR 60000
      _ = (1280000000 : ℝ) ^ 60000 * (h : ℝ) ^ 60000 * (X : ℝ) ^ 240000 := by rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 240000 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h128_le hh60000R (by positivity) (by positivity)) (by positivity)
      _ = (X : ℝ) ^ 240002 := by rw [mul_assoc, ← pow_succ', ← pow_succ']
  set B1 : ℝ := (M : ℝ) * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)
  set B2 : ℝ := (U : ℝ) * (V : ℝ) / (Dcut : ℝ)
  set B3 : ℝ := (M : ℝ) * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))
  have hB1_420 : B1 ^ 420000 ≤ (X : ℝ) ^ 248202 := by
    have hrew : B1 ^ 420000 = ((M : ℝ) ^ 7) ^ 40000 * (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 140 := by
      dsimp [B1]; rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      have hexp : (1 : ℝ) / 3 * ((420000 : ℕ) : ℝ) = ((140000 : ℕ) : ℝ) := by push_cast; norm_num
      rw [hexp, Real.rpow_natCast, div_pow]
      have hMsplit : (M : ℝ) ^ 420000 = (M : ℝ) ^ 280000 * (M : ℝ) ^ 140000 := by rw [← pow_add]
      rw [hMsplit, mul_div_assoc', mul_comm ((M : ℝ) ^ 280000), mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero 140000 hMR.ne'),
        ← pow_mul (M : ℝ) 7 40000, ← pow_mul ((U : ℝ) * (V : ℝ)) 1000 140]
    rw [hrew]
    have hM40 : ((M : ℝ) ^ 7) ^ 40000 ≤ (X : ℝ) ^ 160002 := by
      have hc : (1280000000 : ℝ) ^ 40000 ≤ (X : ℝ) :=
        le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 40000 ≤ 60000)) h128_le
      have hh : (h : ℝ) ^ 40000 ≤ (X : ℝ) :=
        le_trans (pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num : 40000 ≤ 60000)) hh60000R
      calc ((M : ℝ) ^ 7) ^ 40000 ≤ (1280000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 40000 :=
            pow_le_pow_left₀ (by positivity) hM_hiR 40000
        _ = (1280000000 : ℝ) ^ 40000 * (h : ℝ) ^ 40000 * (X : ℝ) ^ 160000 := by rw [mul_pow, mul_pow, ← pow_mul]
        _ ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 160000 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hc hh (by positivity) (by positivity)) (by positivity)
        _ = (X : ℝ) ^ 160002 := by rw [mul_assoc, ← pow_succ', ← pow_succ']
    have hUV140 : (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 140 ≤ (X : ℝ) ^ 88200 := by
      calc (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 140 ≤ ((X : ℝ) ^ 630) ^ 140 := pow_le_pow_left₀ (by positivity) hUV_hiR 140
        _ = (X : ℝ) ^ 88200 := by rw [← pow_mul]
    calc ((M : ℝ) ^ 7) ^ 40000 * (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 140
        ≤ (X : ℝ) ^ 160002 * (X : ℝ) ^ 88200 := mul_le_mul hM40 hUV140 (by positivity) (by positivity)
      _ = (X : ℝ) ^ 248202 := by rw [← pow_add]
  have hB2_420 : B2 ^ 420000 ≤ (X : ℝ) ^ 250320 := by
    dsimp [B2]; rw [div_pow, div_le_iff₀ (by positivity)]
    have hL : ((U : ℝ) * (V : ℝ)) ^ 420000 ≤ (X : ℝ) ^ 264600 := by
      calc ((U : ℝ) * (V : ℝ)) ^ 420000 = (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 420 := by rw [← pow_mul]
        _ ≤ ((X : ℝ) ^ 630) ^ 420 := pow_le_pow_left₀ (by positivity) hUV_hiR 420
        _ = (X : ℝ) ^ 264600 := by rw [← pow_mul]
    have hD : (X : ℝ) ^ 14280 ≤ (Dcut : ℝ) ^ 420000 := by
      calc (X : ℝ) ^ 14280 = ((X : ℝ) ^ 34) ^ 420 := by rw [← pow_mul]
        _ ≤ ((Dcut : ℝ) ^ 1000) ^ 420 := pow_le_pow_left₀ (by positivity) hDcut_loR 420
        _ = (Dcut : ℝ) ^ 420000 := by rw [← pow_mul]
    calc ((U : ℝ) * (V : ℝ)) ^ 420000 ≤ (X : ℝ) ^ 264600 := hL
      _ = (X : ℝ) ^ 250320 * (X : ℝ) ^ 14280 := by rw [← pow_add]
      _ ≤ (X : ℝ) ^ 250320 * (Dcut : ℝ) ^ 420000 := mul_le_mul_of_nonneg_left hD (by positivity)
  have hB3_420 : B3 ^ 420000 ≤ (X : ℝ) ^ 250293 := by
    have hrew : B3 ^ 420000 = (M : ℝ) ^ 420000 * (X : ℝ) ^ 210000 * (Dcut : ℝ) ^ 840000 /
        (((U : ℝ) * (V : ℝ)) ^ 210000 * (Pcut : ℝ) ^ 210000) := by
      dsimp [B3]
      rw [div_pow, mul_pow, mul_pow, ← pow_mul (Dcut : ℝ) 2 420000]
      have hsX : (Real.sqrt (X : ℝ)) ^ 420000 = (X : ℝ) ^ 210000 := by
        rw [show 420000 = 2 * 210000 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg X)]
      have hsUVP : (Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) ^ 420000 =
          ((U : ℝ) * (V : ℝ)) ^ 210000 * (Pcut : ℝ) ^ 210000 := by
        rw [show 420000 = 2 * 210000 by norm_num, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
      rw [hsX, hsUVP]
    rw [hrew, div_le_iff₀ (by positivity)]
    have hD840 : (Dcut : ℝ) ^ 840000 ≤ (X : ℝ) ^ 28561 := by
      have h2X : (2 : ℝ) ^ 840000 ≤ (X : ℝ) := by
        have hnat : 2 ^ 840000 ≤ X := le_trans (hX0_pow 840000 (by norm_num)) hXbig
        exact_mod_cast hnat
      calc (Dcut : ℝ) ^ 840000 = ((Dcut : ℝ) ^ 1000) ^ 840 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ 1000 * (X : ℝ) ^ 34) ^ 840 := pow_le_pow_left₀ (by positivity) hDcut_hiR 840
        _ = (2 : ℝ) ^ 840000 * (X : ℝ) ^ 28560 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (X : ℝ) * (X : ℝ) ^ 28560 := mul_le_mul_of_nonneg_right h2X (by positivity)
        _ = (X : ℝ) ^ 28561 := by rw [← pow_succ']
    have hUV210 : (X : ℝ) ^ 125580 ≤ ((U : ℝ) * (V : ℝ)) ^ 210000 := by
      calc (X : ℝ) ^ 125580 = ((X : ℝ) ^ 299) ^ 420 := by rw [← pow_mul]
        _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 420 := pow_le_pow_left₀ (by positivity) hUV_loR 420
        _ = ((U : ℝ) * (V : ℝ)) ^ 210000 := by rw [← pow_mul]
    have hP210 : (X : ℝ) ^ 102690 ≤ (Pcut : ℝ) ^ 210000 := by
      calc (X : ℝ) ^ 102690 = ((X : ℝ) ^ 489) ^ 210 := by rw [← pow_mul]
        _ ≤ ((Pcut : ℝ) ^ 1000) ^ 210 := pow_le_pow_left₀ (by positivity) hPcut_loR 210
        _ = (Pcut : ℝ) ^ 210000 := by rw [← pow_mul]
    have hden : (X : ℝ) ^ 228270 ≤ ((U : ℝ) * (V : ℝ)) ^ 210000 * (Pcut : ℝ) ^ 210000 := by
      calc (X : ℝ) ^ 228270 = (X : ℝ) ^ 125580 * (X : ℝ) ^ 102690 := by rw [← pow_add]
        _ ≤ ((U : ℝ) * (V : ℝ)) ^ 210000 * (Pcut : ℝ) ^ 210000 := mul_le_mul hUV210 hP210 (by positivity) (by positivity)
    calc (M : ℝ) ^ 420000 * (X : ℝ) ^ 210000 * (Dcut : ℝ) ^ 840000
        ≤ (X : ℝ) ^ 240002 * (X : ℝ) ^ 210000 * (X : ℝ) ^ 28561 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hM420 (by positivity)) hD840 (by positivity) (by positivity)
      _ = (X : ℝ) ^ 250293 * (X : ℝ) ^ 228270 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (X : ℝ) ^ 250293 * (((U : ℝ) * (V : ℝ)) ^ 210000 * (Pcut : ℝ) ^ 210000) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  -- Now split hcard0 by max!
  have hcase_max : ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤ 5 + (1 + (h : ℝ) ^ 3) ∨
      ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤
        5 + 450 * (1 + 2 * (τ0 : ℝ)) *
          (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
            12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
            4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) := by
    rcases max_choice (1 + (h : ℝ) ^ 3)
      (450 * (1 + 2 * (τ0 : ℝ)) *
        (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
          12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
          4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)))) with hm | hm
    · left; rw [hm] at hcard0; exact hcard0
    · right; rw [hm] at hcard0; exact hcard0
  rcases hcase_max with hc1 | hc2
  · have hS1 : (S_other.card : ℝ) ≤ 7 * (M : ℝ) * (h : ℝ) ^ 3 := by
      have hh1R : (1 : ℝ) ≤ (h : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hh1)
      have h1 : ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤ 7 * (h : ℝ) ^ 3 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hMR.le
      linarith only [hS_le_M, h2]
    have h7X : (7 : ℝ) ^ 420000 ≤ (X : ℝ) := by
      have h7 : (7 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
      have h2X : (2 : ℝ) ^ 1260000 ≤ (X : ℝ) := by
        have hnat : 2 ^ 1260000 ≤ X := le_trans (hX0_pow 1260000 (by norm_num)) hXbig
        exact_mod_cast hnat
      calc (7 : ℝ) ^ 420000 ≤ ((2 : ℝ) ^ 3) ^ 420000 := pow_le_pow_left₀ (by norm_num) h7 420000
        _ = (2 : ℝ) ^ 1260000 := by rw [← pow_mul]
        _ ≤ (X : ℝ) := h2X
    have hh126 : (h : ℝ) ^ 1260000 ≤ (X : ℝ) ^ 21 := by
      calc (h : ℝ) ^ 1260000 = ((h : ℝ) ^ 60000) ^ 21 := by rw [← pow_mul]
        _ ≤ (X : ℝ) ^ 21 := pow_le_pow_left₀ (by positivity) hh60000R 21
    calc (S_other.card : ℝ) ^ 420000 ≤ (7 * (M : ℝ) * (h : ℝ) ^ 3) ^ 420000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS1 420000
      _ = (7 : ℝ) ^ 420000 * (M : ℝ) ^ 420000 * (h : ℝ) ^ 1260000 := by rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ (X : ℝ) * (X : ℝ) ^ 240002 * (X : ℝ) ^ 21 :=
          mul_le_mul (mul_le_mul h7X hM420 (by positivity) (by positivity)) hh126 (by positivity) (by positivity)
      _ = (X : ℝ) ^ 240024 := by rw [← pow_succ', ← pow_add]
      _ ≤ (X : ℝ) ^ 251160 := pow_le_pow_right₀ hXR (by norm_num)
      _ ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := le_mul_of_one_le_left (by positivity) hCdiv7
  · set Bmax : ℝ := max (max (M : ℝ) B1) (max B2 B3)
    have hBmax_nn : 0 ≤ Bmax := le_trans (by positivity : (0 : ℝ) ≤ (M : ℝ))
      (le_trans (le_max_left _ _) (le_max_left _ _))
    have hS2 : (S_other.card : ℝ) ≤ 30000 * (τ0 : ℝ) * Bmax := by
      have h1 : 1 + 2 * (τ0 : ℝ) ≤ 3 * (τ0 : ℝ) := by linarith
      have hM_le : (M : ℝ) ≤ Bmax := le_trans (le_max_left _ _) (le_max_left _ _)
      have hB1_le : B1 ≤ Bmax := le_trans (le_max_right _ _) (le_max_left _ _)
      have hB2_le : B2 ≤ Bmax := le_trans (le_max_left _ _) (le_max_right _ _)
      have hB3_le : B3 ≤ Bmax := le_trans (le_max_right _ _) (le_max_right _ _)
      have hmul_M : (M : ℝ) * (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
          12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
          4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ))) =
          4 * (M : ℝ) + B1 + 12 * B2 + 4 * B3 := by
        dsimp [B1, B2, B3]; field_simp [hMR.ne']
      have hsumB : 4 * (M : ℝ) + B1 + 12 * B2 + 4 * B3 ≤ 21 * Bmax := by linarith
      have h5 : 5 * (M : ℝ) ≤ 5 * (τ0 : ℝ) * Bmax := by
        have : 5 * (M : ℝ) ≤ 5 * Bmax := by linarith only [hM_le]
        exact this.trans (by nlinarith only [hτ0_1, hBmax_nn])
      have hpart := mul_le_mul_of_nonneg_left hc2 hMR.le
      have hpart2 : (M : ℝ) * (450 * (1 + 2 * (τ0 : ℝ)) *
          (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
            12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
            4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)))) ≤
          28350 * (τ0 : ℝ) * Bmax := by
        have hrew : (M : ℝ) * (450 * (1 + 2 * (τ0 : ℝ)) *
            (4 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) +
              12 * (U : ℝ) * (V : ℝ) / ((M : ℝ) * (Dcut : ℝ)) +
              4 * Real.sqrt (X : ℝ) * (Dcut : ℝ) ^ 2 / Real.sqrt ((U : ℝ) * (V : ℝ) * (Pcut : ℝ)))) =
            450 * (1 + 2 * (τ0 : ℝ)) * (4 * (M : ℝ) + B1 + 12 * B2 + 4 * B3) := by
          rw [← hmul_M]; ring
        rw [hrew]
        have ha : 450 * (1 + 2 * (τ0 : ℝ)) ≤ 1350 * (τ0 : ℝ) := by linarith
        have hb := mul_le_mul ha hsumB (by positivity) (by positivity)
        linarith only [hb, show 1350 * (τ0 : ℝ) * (21 * Bmax) = 28350 * (τ0 : ℝ) * Bmax by ring]
      linarith only [hS_le_M, hpart, hpart2, h5, show (0 : ℝ) ≤ (τ0 : ℝ) * Bmax by positivity]
    have hBmax420 : Bmax ^ 420000 ≤ (X : ℝ) ^ 250320 := by
      rcases max_choice (max (M : ℝ) B1) (max B2 B3) with h1 | h1
      · dsimp [Bmax]; rw [h1]
        rcases max_choice (M : ℝ) B1 with h2 | h2
        · rw [h2]; exact hM420.trans (pow_le_pow_right₀ hXR (by norm_num))
        · rw [h2]; exact hB1_420.trans (pow_le_pow_right₀ hXR (by norm_num))
      · dsimp [Bmax]; rw [h1]
        rcases max_choice B2 B3 with h2 | h2
        · rw [h2]; exact hB2_420
        · rw [h2]; exact hB3_420.trans (pow_le_pow_right₀ hXR (by norm_num))
    have h30000 : (30000 : ℝ) ^ 420000 ≤ (X : ℝ) := by
      have h1 : (30000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
      have h2X : (2 : ℝ) ^ 6300000 ≤ (X : ℝ) := by
        have hnat : 2 ^ 6300000 ≤ X := le_trans (hX0_pow 6300000 (by norm_num)) hXbig
        exact_mod_cast hnat
      calc (30000 : ℝ) ^ 420000 ≤ ((2 : ℝ) ^ 15) ^ 420000 := pow_le_pow_left₀ (by norm_num) h1 420000
        _ = (2 : ℝ) ^ 6300000 := by rw [← pow_mul]
        _ ≤ (X : ℝ) := h2X
    calc (S_other.card : ℝ) ^ 420000 ≤ (30000 * (τ0 : ℝ) * Bmax) ^ 420000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS2 420000
      _ = (30000 : ℝ) ^ 420000 * (τ0 : ℝ) ^ 420000 * Bmax ^ 420000 := by rw [mul_pow, mul_pow]
      _ ≤ (X : ℝ) * ((Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 422) * (X : ℝ) ^ 250320 :=
          mul_le_mul (mul_le_mul h30000 hτ0_420000 (by positivity) (by positivity)) hBmax420 (by positivity) (by positivity)
      _ = (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 250743 := by
          have hX_add : (X : ℝ) * (X : ℝ) ^ 422 * (X : ℝ) ^ 250320 = (X : ℝ) ^ 250743 := by
            rw [← pow_succ', ← pow_add]
          calc (X : ℝ) * ((Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 422) * (X : ℝ) ^ 250320
              = (Cdiv : ℝ) ^ 7 * ((X : ℝ) * (X : ℝ) ^ 422 * (X : ℝ) ^ 250320) := by ac_rfl
            _ = _ := by rw [hX_add]
      _ ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hXR (by norm_num)) (by positivity)

private lemma S_case3_6x6_bound {Cdiv X0 X U V h M Q : ℕ}
    (hCdiv1 : 1 ≤ Cdiv) (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 60000 ≤ Cdiv * N)
    (hX0_1 : 1 ≤ X0) (hX0_pow : ∀ k ≤ 7000000, 2 ^ k ≤ X0)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hQ10 : 10 ≤ Q) (hQ_le_X : Q ≤ X) (hQ_sq_le : Q ^ 2 * (3 * U) ≤ 2 * M * V)
    (hlog60000 : (Nat.log 2 X + 1) ^ 60000 ≤ X) (hh60000 : h ^ 60000 ≤ X)
    (hUV2 : X ≤ (U * V) ^ 2) (hUV_lo : X ^ 299 ≤ (U * V) ^ 500)
    (hM_spec : 10000000 * h * X ^ 4 < M ^ 7)
    (hM_hi : M ^ 7 ≤ 1280000000 * h * X ^ 4)
    (S_case3 : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_case3 : ∀ t ∈ S_case3, t ∈ diagSet X U V h ∧ isCase3 U V h Q t) :
    (S_case3.card : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := by
  classical
  have hX1 : 1 ≤ X := le_trans hX0_1 hXbig
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  let fiber (pq : ℕ × ℕ) (d : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (diagSet X U V h).filter fun t =>
      (d : ℤ) = (pq.2 : ℤ) * (t.2.2 : ℤ) - (pq.1 : ℤ) * (t.2.1 : ℤ) ∧
      t.1.1 * d ^ 3 = h * pq.1 ^ 2 * (2 * pq.2 * t.2.2 + d) ∧
      t.1.2 * d ^ 3 = h * pq.2 ^ 2 * (2 * pq.1 * t.2.1 - d) ∧
      d ≤ pq.1 * t.2.1
  have hcov3 : S_case3 ⊆ (PQset U V Q).biUnion fun pq => (2 * h * pq.1 * pq.2).divisors.biUnion (fiber pq) := by
    intro t ht; rcases hS_case3 t ht with ⟨htd, pq, hpq, d, hd, hcond⟩
    exact mem_biUnion.mpr ⟨pq, hpq, mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨htd, hcond⟩⟩⟩
  have hsum3 : (S_case3.card : ℝ) ≤
      ∑ pq ∈ PQset U V Q, ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ) := by
    exact_mod_cast ((card_le_card hcov3).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_biUnion_le)
  have hPQ_term : ∀ pq ∈ PQset U V Q,
      ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ) ≤
        ((2 * h * pq.1 * pq.2).divisors.card : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by
    intro pq hpq
    dsimp [PQset] at hpq
    rcases mem_filter.mp hpq with ⟨hmem, hcop_pq, hq_lo, _⟩
    rcases mem_product.mp hmem with ⟨hp_icc, hq_icc⟩
    have hp1 : 1 ≤ pq.1 := (mem_Icc.mp hp_icc).1
    have hq1 : 1 ≤ pq.2 := (mem_Icc.mp hq_icc).1
    calc
      ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ)
        ≤ ∑ _d ∈ (2 * h * pq.1 * pq.2).divisors, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) :=
          sum_le_sum fun d hd => case3_fixed_pqd_card hX1 hU1 hV1 hh1 hp1 hq1 (Nat.pos_of_mem_divisors hd)
            hcop_pq hUV2 hq_lo (fiber pq d) (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2)
      _ = ((2 * h * pq.1 * pq.2).divisors.card : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
  by_cases hPQ_empty : PQset U V Q = ∅
  · rw [hPQ_empty, sum_empty] at hsum3
    have hS0 : (S_case3.card : ℝ) = 0 := le_antisymm hsum3 (Nat.cast_nonneg _)
    rw [hS0, zero_pow (by norm_num)]; positivity
  · obtain ⟨pq0, hpq0, hmax_pq⟩ :=
      (PQset U V Q).exists_max_image (fun pq => ((2 * h * pq.1 * pq.2).divisors.card : ℝ))
        (Finset.nonempty_iff_ne_empty.mpr hPQ_empty)
    set τ3 := (2 * h * pq0.1 * pq0.2).divisors.card
    have hpq0_mem := mem_product.mp (mem_filter.mp hpq0).1
    have hp0_hi : pq0.1 ≤ Q := (mem_Icc.mp hpq0_mem.1).2
    have hq0_hi : V * pq0.2 < 6 * U * pq0.1 := (mem_filter.mp hpq0).2.2.2
    have h2hpq0_le : 2 * h * pq0.1 * pq0.2 ≤ 8 * h * M := by
      have h1 : V * (pq0.1 * pq0.2) ≤ 6 * U * Q ^ 2 := by
        have hqle : V * pq0.2 ≤ 6 * U * Q := le_trans (le_of_lt hq0_hi) (Nat.mul_le_mul_left (6 * U) hp0_hi)
        calc V * (pq0.1 * pq0.2) = pq0.1 * (V * pq0.2) := by ring
          _ ≤ Q * (6 * U * Q) := Nat.mul_le_mul hp0_hi hqle
          _ = 6 * U * Q ^ 2 := by ring
      have h2 : 6 * U * Q ^ 2 ≤ 4 * M * V := by
        have := Nat.mul_le_mul_left 2 hQ_sq_le
        linarith only [this, show 2 * (Q ^ 2 * (3 * U)) = 6 * U * Q ^ 2 by ring, show 2 * (2 * M * V) = 4 * M * V by ring]
      have h3 : pq0.1 * pq0.2 ≤ 4 * M :=
        Nat.le_of_mul_le_mul_left (a := pq0.1 * pq0.2) (b := 4 * M) (c := V)
          (by linarith only [h1, h2, show 4 * M * V = V * (4 * M) by ring]) (by omega)
      have := Nat.mul_le_mul_left (2 * h) h3
      linarith only [this, show 2 * h * (pq0.1 * pq0.2) = 2 * h * pq0.1 * pq0.2 by ring, show 2 * h * (4 * M) = 8 * h * M by ring]
    have hτ3_60000 : (τ3 : ℝ) ^ 60000 ≤ (Cdiv : ℝ) * 8 * (h : ℝ) * (M : ℝ) := by
      have hp0_1 : 1 ≤ pq0.1 := (mem_Icc.mp hpq0_mem.1).1
      have hq0_1 : 1 ≤ pq0.2 := (mem_Icc.mp hpq0_mem.2).1
      have hpos : 1 ≤ 2 * h * pq0.1 * pq0.2 := Nat.succ_le_of_lt (by positivity)
      have h1 := le_trans (hdiv _ hpos) (Nat.mul_le_mul_left Cdiv h2hpq0_le)
      have hR : (τ3 : ℝ) ^ 60000 ≤ ((Cdiv * (8 * h * M) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hR; linarith only [hR]
    have hsum_pq : ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) ≤
        5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by
      have hsub_PQ : PQset U V Q ⊆ (Icc 1 Q).biUnion fun p => (Icc 1 (6 * U * p / V)).image fun q => (p, q) := by
        intro pq hpq; dsimp [PQset] at hpq
        rcases mem_filter.mp hpq with ⟨hm, _, _, hqhi⟩
        rcases mem_product.mp hm with ⟨hp_icc, hq_icc⟩
        have hq_le : pq.2 ≤ 6 * U * pq.1 / V := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hqhi])
        exact mem_biUnion.mpr ⟨pq.1, hp_icc, mem_image.mpr ⟨pq.2, mem_Icc.mpr ⟨(mem_Icc.mp hq_icc).1, hq_le⟩, rfl⟩⟩
      have hdisj_PQ : (Icc 1 Q : Set ℕ).PairwiseDisjoint (fun p => (Icc 1 (6 * U * p / V)).image fun q => (p, q)) := by
        intro p1 _ p2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro pq h1 h2
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
      have hle_sum : ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) ≤
          ∑ p ∈ Icc 1 Q, ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun pq => 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) hsub_PQ (fun _ _ _ => by positivity)
        rw [Finset.sum_biUnion hdisj_PQ] at h1
        refine le_trans h1 (sum_le_sum fun p _ => ?_)
        calc ∑ pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)), (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2))
            = ∑ _pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)), (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) :=
              sum_congr rfl fun pq hpq => by rcases mem_image.mp hpq with ⟨q, _, rfl⟩; rfl
          _ = (((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcard : ((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card ≤ 6 * U * p / V :=
                card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
              exact_mod_cast hcard
      have hterm_le : ∀ p ∈ Icc 1 Q, ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) ≤
          6 * (U : ℝ) / (V : ℝ) * (p : ℝ) + 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by have := (mem_Icc.mp hp).1; omega)
        have hdiv_le : ((6 * U * p / V : ℕ) : ℝ) ≤ 6 * (U : ℝ) * (p : ℝ) / (V : ℝ) := by
          rw [le_div_iff₀ hVR]; exact_mod_cast Nat.div_mul_le_self (6 * U * p) V
        have hmul := mul_le_mul_of_nonneg_right hdiv_le (show 0 ≤ 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) by positivity)
        have hring : (6 * (U : ℝ) * (p : ℝ) / (V : ℝ)) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) =
            6 * (U : ℝ) / (V : ℝ) * (p : ℝ) + 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
          field_simp [hUR.ne', hVR.ne', hp_pos.ne']; ring
        linarith only [hmul, hring]
      have hsum_lin : ∑ p ∈ Icc 1 Q, (p : ℝ) ≤ (Q : ℝ) ^ 2 := by
        calc ∑ p ∈ Icc 1 Q, (p : ℝ) ≤ ∑ _p ∈ Icc 1 Q, (Q : ℝ) := sum_le_sum fun p hp => by exact_mod_cast (mem_Icc.mp hp).2
          _ = (Q : ℝ) ^ 2 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [sq]
      have hpart1 : 6 * (U : ℝ) / (V : ℝ) * (∑ p ∈ Icc 1 Q, (p : ℝ)) ≤ 5 * (M : ℝ) := by
        have hQsqR : (Q : ℝ) ^ 2 * (3 * (U : ℝ)) ≤ 2 * (M : ℝ) * (V : ℝ) := by exact_mod_cast hQ_sq_le
        have h1 := mul_le_mul_of_nonneg_left hsum_lin (show 0 ≤ 6 * (U : ℝ) / (V : ℝ) by positivity)
        have h2 : 6 * (U : ℝ) / (V : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hVR]; linarith only [hQsqR]
        linarith only [h1, h2, hMR]
      have hpart2 : 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * (∑ p ∈ Icc 1 Q, (1 : ℝ) / (p : ℝ)) ≤
          28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by
        have hh := harmonic_sum_le Q (by omega)
        have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) by positivity)
        have h2 : 0 ≤ 4 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by positivity
        linarith only [h1, h2,
          show 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) +
               4 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) =
               28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) by ring]
      calc ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2))
          ≤ ∑ p ∈ Icc 1 Q, (6 * (U : ℝ) / (V : ℝ) * (p : ℝ) + 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((1 : ℝ) / (p : ℝ))) :=
            hle_sum.trans (sum_le_sum hterm_le)
        _ = 6 * (U : ℝ) / (V : ℝ) * (∑ p ∈ Icc 1 Q, (p : ℝ)) + 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * (∑ p ∈ Icc 1 Q, (1 : ℝ) / (p : ℝ)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by linarith only [hpart1, hpart2]
    have hS3_le : (S_case3.card : ℝ) ≤ (τ3 : ℝ) * (5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2)) := by
      calc (S_case3.card : ℝ) ≤ ∑ pq ∈ PQset U V Q, ((2 * h * pq.1 * pq.2).divisors.card : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) :=
            hsum3.trans (sum_le_sum hPQ_term)
        _ ≤ ∑ pq ∈ PQset U V Q, (τ3 : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) :=
            sum_le_sum fun pq hpq => mul_le_mul_of_nonneg_right (hmax_pq pq hpq) (by positivity)
        _ = (τ3 : ℝ) * ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by rw [← mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_pq (Nat.cast_nonneg _)
    have hXUV_le_M : 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) ≤ 56 * (M : ℝ) := by
      have hlogQ : (Nat.log 2 Q : ℝ) + 2 ≤ 2 * ((Nat.log 2 X : ℝ) + 1) := by
        have : (Nat.log 2 Q : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast Nat.log_mono_right hQ_le_X
        linarith
      have h1 : (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 X : ℝ) + 1) ≤ (M : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h3500 : ((X : ℝ) * ((Nat.log 2 X : ℝ) + 1)) ^ 3500 ≤ ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3500 := by
          have hM7 : (X : ℝ) ^ 4 ≤ (M : ℝ) ^ 7 := by
            have h1' : X ^ 4 ≤ 10000000 * h * X ^ 4 :=
              le_mul_of_one_le_left (Nat.zero_le _) (by omega)
            exact_mod_cast le_trans h1' (le_of_lt hM_spec)
          have hUV : (X : ℝ) ^ 299 ≤ ((U : ℝ) * (V : ℝ)) ^ 500 := by exact_mod_cast hUV_lo
          have hlog : ((Nat.log 2 X : ℝ) + 1) ^ 3500 ≤ (X : ℝ) := by
            have : (Nat.log 2 X + 1) ^ 3500 ≤ (Nat.log 2 X + 1) ^ 60000 := Nat.pow_le_pow_right (by omega) (by norm_num)
            exact_mod_cast le_trans this hlog60000
          calc ((X : ℝ) * ((Nat.log 2 X : ℝ) + 1)) ^ 3500 = (X : ℝ) ^ 3500 * ((Nat.log 2 X : ℝ) + 1) ^ 3500 := by rw [mul_pow]
            _ ≤ (X : ℝ) ^ 3500 * (X : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
            _ = (X : ℝ) ^ 3501 := by rw [← pow_succ]
            _ ≤ (X : ℝ) ^ 4093 := pow_le_pow_right₀ hXR (by norm_num)
            _ = ((X : ℝ) ^ 4) ^ 500 * ((X : ℝ) ^ 299) ^ 7 := by rw [← pow_mul, ← pow_mul, ← pow_add]
            _ ≤ ((M : ℝ) ^ 7) ^ 500 * (((U : ℝ) * (V : ℝ)) ^ 500) ^ 7 :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hM7 500) (pow_le_pow_left₀ (by positivity) hUV 7) (by positivity) (by positivity)
            _ = ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3500 := by
                rw [← pow_mul (M : ℝ) 7 500, ← pow_mul ((U : ℝ) * (V : ℝ)) 500 7, ← mul_pow]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3500 ≠ 0)).mp h3500
      have h2 := mul_le_mul_of_nonneg_left hlogQ (show 0 ≤ 28 * ((X : ℝ) / ((U : ℝ) * (V : ℝ))) by positivity)
      linarith only [h1, h2,
        show 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) = 28 * ((X : ℝ) / ((U : ℝ) * (V : ℝ))) * ((Nat.log 2 Q : ℝ) + 2) by ring]
    have hS3_simple : (S_case3.card : ℝ) ≤ 61 * (τ3 : ℝ) * (M : ℝ) := by
      have h1 : 5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) ≤ 61 * (M : ℝ) := by linarith only [hXUV_le_M]
      exact hS3_le.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg τ3)) |>.trans_eq (by ring)
    have h128_le : (1280000000 : ℝ) ^ 60000 ≤ (X : ℝ) := by
      have h1 : (1280000000 : ℝ) ≤ (2 : ℝ) ^ 31 := by norm_num
      have h2X : (2 : ℝ) ^ 1860000 ≤ (X : ℝ) := by
        have hnat : 2 ^ 1860000 ≤ X := le_trans (hX0_pow 1860000 (by norm_num)) hXbig
        exact_mod_cast hnat
      calc (1280000000 : ℝ) ^ 60000 ≤ ((2 : ℝ) ^ 31) ^ 60000 := pow_le_pow_left₀ (by norm_num) h1 60000
        _ = (2 : ℝ) ^ 1860000 := by rw [← pow_mul]
        _ ≤ (X : ℝ) := h2X
    have hh60000R : (h : ℝ) ^ 60000 ≤ (X : ℝ) := by exact_mod_cast hh60000
    have hM420 : (M : ℝ) ^ 420000 ≤ (X : ℝ) ^ 240002 := by
      have hM_hiR : (M : ℝ) ^ 7 ≤ 1280000000 * (h : ℝ) * (X : ℝ) ^ 4 := by exact_mod_cast hM_hi
      calc (M : ℝ) ^ 420000 = ((M : ℝ) ^ 7) ^ 60000 := by rw [← pow_mul]
        _ ≤ (1280000000 * (h : ℝ) * (X : ℝ) ^ 4) ^ 60000 := pow_le_pow_left₀ (by positivity) hM_hiR 60000
        _ = (1280000000 : ℝ) ^ 60000 * (h : ℝ) ^ 60000 * (X : ℝ) ^ 240000 := by rw [mul_pow, mul_pow, ← pow_mul]
        _ ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) ^ 240000 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h128_le hh60000R (by positivity) (by positivity)) (by positivity)
        _ = (X : ℝ) ^ 240002 := by rw [mul_assoc, ← pow_succ', ← pow_succ']
    have hM_le_X : (M : ℝ) ≤ (X : ℝ) := by
      have h1 : (M : ℝ) ^ 420000 ≤ (X : ℝ) ^ 420000 := hM420.trans (pow_le_pow_right₀ hXR (by norm_num))
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 420000 ≠ 0)).mp h1
    have h61_le : (61 : ℝ) ^ 420000 * (8 : ℝ) ^ 7 ≤ (X : ℝ) := by
      have h1 : (61 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      have h2X : (2 : ℝ) ^ 2520021 ≤ (X : ℝ) := by
        have hnat : 2 ^ 2520021 ≤ X := le_trans (hX0_pow 2520021 (by norm_num)) hXbig
        exact_mod_cast hnat
      calc (61 : ℝ) ^ 420000 * (8 : ℝ) ^ 7 ≤ ((2 : ℝ) ^ 6) ^ 420000 * ((2 : ℝ) ^ 3) ^ 7 :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 420000) (by norm_num) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 2520021 := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ (X : ℝ) := h2X
    have hh7 : (h : ℝ) ^ 7 ≤ (X : ℝ) := by
      have : h ^ 7 ≤ h ^ 60000 := Nat.pow_le_pow_right hh1 (by norm_num)
      exact_mod_cast le_trans this hh60000
    have hτ3_420 : (τ3 : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (8 : ℝ) ^ 7 * (X : ℝ) ^ 8 := by
      calc (τ3 : ℝ) ^ 420000 = ((τ3 : ℝ) ^ 60000) ^ 7 := by rw [← pow_mul]
        _ ≤ ((Cdiv : ℝ) * 8 * (h : ℝ) * (M : ℝ)) ^ 7 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg τ3) 60000) hτ3_60000 7
        _ = (Cdiv : ℝ) ^ 7 * (8 : ℝ) ^ 7 * (h : ℝ) ^ 7 * (M : ℝ) ^ 7 := by ring
        _ ≤ (Cdiv : ℝ) ^ 7 * (8 : ℝ) ^ 7 * (X : ℝ) * (X : ℝ) ^ 7 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh7 (by positivity)) (pow_le_pow_left₀ (by positivity) hM_le_X 7) (by positivity) (by positivity)
        _ = (Cdiv : ℝ) ^ 7 * (8 : ℝ) ^ 7 * (X : ℝ) ^ 8 := by ring
    calc (S_case3.card : ℝ) ^ 420000 ≤ (61 * (τ3 : ℝ) * (M : ℝ)) ^ 420000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS3_simple 420000
      _ = (61 : ℝ) ^ 420000 * (τ3 : ℝ) ^ 420000 * (M : ℝ) ^ 420000 := by rw [mul_pow, mul_pow]
      _ ≤ (61 : ℝ) ^ 420000 * ((Cdiv : ℝ) ^ 7 * (8 : ℝ) ^ 7 * (X : ℝ) ^ 8) * (X : ℝ) ^ 240002 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ3_420 (by positivity)) hM420 (by positivity) (by positivity)
      _ = ((61 : ℝ) ^ 420000 * (8 : ℝ) ^ 7) * (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 240010 := by
          have hX_add : (X : ℝ) ^ 8 * (X : ℝ) ^ 240002 = (X : ℝ) ^ 240010 := by rw [← pow_add]
          calc (61 : ℝ) ^ 420000 * ((Cdiv : ℝ) ^ 7 * (8 : ℝ) ^ 7 * (X : ℝ) ^ 8) * (X : ℝ) ^ 240002
              = ((61 : ℝ) ^ 420000 * (8 : ℝ) ^ 7) * (Cdiv : ℝ) ^ 7 * ((X : ℝ) ^ 8 * (X : ℝ) ^ 240002) := by ac_rfl
            _ = _ := by rw [hX_add]
      _ ≤ (X : ℝ) * (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 240010 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h61_le (by positivity)) (by positivity)
      _ = (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 240011 := by
          have hX_add : (X : ℝ) * (X : ℝ) ^ 240010 = (X : ℝ) ^ 240011 := by rw [← pow_succ']
          calc (X : ℝ) * (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 240010
              = (Cdiv : ℝ) ^ 7 * ((X : ℝ) * (X : ℝ) ^ 240010) := by ac_rfl
            _ = _ := by rw [hX_add]
      _ ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hXR (by norm_num)) (by positivity)

private lemma S_case4_6x6_bound {Cdiv X0 X U V h Pcut Dcut : ℕ}
    (hCdiv1 : 1 ≤ Cdiv)
    (hX0_1 : 1 ≤ X0) (hX0_pow : ∀ k ≤ 7000000, 2 ^ k ≤ X0)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hPcut1 : 1 ≤ Pcut) (hDcut1 : 1 ≤ Dcut)
    (hUV2 : X ≤ (U * V) ^ 2) (hUV_hi : (U * V) ^ 1000 ≤ X ^ 630)
    (hPcut_hi : Pcut ^ 1000 ≤ 2 ^ 1000 * X ^ 489) (hDcut_hi : Dcut ^ 1000 ≤ 2 ^ 1000 * X ^ 34)
    (h6P_le_UV : 6 * Pcut ≤ U * V)
    (S_case4 : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_case4 : ∀ t ∈ S_case4, t ∈ diagSet X U V h ∧ isCase4Small U V Pcut Dcut t) :
    (S_case4.card : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := by
  classical
  have hX1 : 1 ≤ X := le_trans hX0_1 hXbig
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hCdiv7 : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hCdiv1)
  set Pmax : ℕ := Nat.sqrt (6 * V * Pcut / U)
  have hPmax_le_V : Pmax ≤ V := by
    have h1 : 6 * V * Pcut / U ≤ V ^ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hmul := Nat.mul_le_mul_left V h6P_le_UV
      have hle : 6 * V * Pcut ≤ U * V ^ 2 := by
        linarith only [hmul, show V * (6 * Pcut) = 6 * V * Pcut by ring, show V * (U * V) = U * V ^ 2 by ring]
      exact le_trans hle (Nat.le_add_right _ _)
    have h2 : Pmax ^ 2 ≤ V ^ 2 := le_trans (by simpa [sq] using Nat.sqrt_le (6 * V * Pcut / U)) h1
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp h2
  let Dset : Finset ℤ := ((Icc 1 Dcut).image fun d : ℕ => (d : ℤ)) ∪ ((Icc 1 Dcut).image fun d : ℕ => -(d : ℤ))
  have hDset_card : Dset.card ≤ 2 * Dcut := by
    calc Dset.card ≤ ((Icc 1 Dcut).image fun d : ℕ => (d : ℤ)).card + ((Icc 1 Dcut).image fun d : ℕ => -(d : ℤ)).card :=
          card_union_le _ _
      _ ≤ (Icc 1 Dcut).card + (Icc 1 Dcut).card := Nat.add_le_add card_image_le card_image_le
      _ = 2 * Dcut := by rw [Nat.card_Icc]; omega
  let fiber (p q : ℕ) (d : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (diagSet X U V h).filter fun t => (q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ) = d
  let PQ4 : Finset (ℕ × ℕ) := ((Icc 1 Pmax) ×ˢ (Icc 1 (6 * U * Pmax / V + 1))).filter fun pq =>
    Nat.Coprime pq.1 pq.2 ∧ pq.1 * pq.2 < Pcut ∧ U * pq.1 < 6 * V * pq.2 ∧ V * pq.2 < 6 * U * pq.1
  have hcov4 : S_case4 ⊆ PQ4.biUnion fun pq => Dset.biUnion (fiber pq.1 pq.2) := by
    intro t ht
    rcases hS_case4 t ht with ⟨htd, p, q, hp1, hq1, hcop, hpq_lt, hq_lo, hq_hi, hd_lo, hd_hi⟩
    have hp_le : p ≤ Pmax := by
      have hp2 : p ^ 2 ≤ 6 * V * Pcut / U := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have h1 : p * (U * p) ≤ p * (6 * V * q) := Nat.mul_le_mul_left p (le_of_lt hq_lo)
        have h2 : p * (6 * V * q) ≤ 6 * V * Pcut := by
          have := Nat.mul_le_mul_left (6 * V) (le_of_lt hpq_lt)
          linarith only [this, show p * (6 * V * q) = 6 * V * (p * q) by ring]
        linarith only [h1, h2, show p * (U * p) = p ^ 2 * U by ring]
      exact Nat.le_sqrt.mpr (by simpa [sq] using hp2)
    have hq_le : q ≤ 6 * U * Pmax / V + 1 := by
      have h1 : V * q ≤ 6 * U * Pmax := le_trans (le_of_lt hq_hi) (Nat.mul_le_mul_left (6 * U) hp_le)
      have h2 : q ≤ 6 * U * Pmax / V := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [h1])
      omega
    have hpq_mem : (p, q) ∈ PQ4 := mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp1, hp_le⟩, mem_Icc.mpr ⟨hq1, hq_le⟩⟩,
      hcop, hpq_lt, hq_lo, hq_hi⟩
    set d := (q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ)
    have hd_mem : d ∈ Dset := by
      have hnat_lo : 1 ≤ d.natAbs := by
        have : (1 : ℤ) ≤ (d.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact hd_lo
        exact_mod_cast this
      have hnat_hi : d.natAbs ≤ Dcut := by
        have : (d.natAbs : ℤ) ≤ (Dcut : ℤ) := by rw [← Int.abs_eq_natAbs]; exact hd_hi
        exact_mod_cast this
      rcases lt_or_gt_of_ne (show d ≠ 0 by omega) with hlt | hgt
      · exact mem_union_right _ (mem_image.mpr ⟨d.natAbs, mem_Icc.mpr ⟨hnat_lo, hnat_hi⟩, by omega⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨d.natAbs, mem_Icc.mpr ⟨hnat_lo, hnat_hi⟩, by omega⟩)
    exact mem_biUnion.mpr ⟨(p, q), hpq_mem, mem_biUnion.mpr ⟨d, hd_mem, mem_filter.mpr ⟨htd, rfl⟩⟩⟩
  have hfib_le : ∀ pq ∈ PQ4, ∀ d ∈ Dset, (fiber pq.1 pq.2 d).card ≤ 2 * (V / pq.1) := by
    intro pq hpq d _
    dsimp [PQ4] at hpq
    rcases mem_filter.mp hpq with ⟨hmem, hcop, _, _, _⟩
    have hp1 : 1 ≤ pq.1 := (mem_Icc.mp (mem_product.mp hmem).1).1
    have hp_le_V : pq.1 ≤ V := le_trans (mem_Icc.mp (mem_product.mp hmem).1).2 hPmax_le_V
    set F := fiber pq.1 pq.2 d
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2.2) F := by
      intro t1 ht1 t2 ht2 hv
      have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2
      dsimp at hv; rw [hv] at h1
      have hu : t1.2.1 = t2.2.1 := by
        have : (pq.1 : ℤ) * ((t1.2.1 : ℤ) - (t2.2.1 : ℤ)) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left (by omega : (pq.1 : ℤ) ≠ 0)
        omega
      exact diagSet_unique_ab hUV2 (mem_filter.mp ht1).1 (mem_filter.mp ht2).1 hu hv
    set Vset := F.image (fun t => t.2.2)
    have hVcard : Vset.card = F.card := card_image_iff.mpr hinj
    by_cases hVne : Vset.Nonempty
    · set vmin := Vset.min' hVne
      rcases mem_image.mp (Finset.min'_mem Vset hVne) with ⟨t0, ht0, hv0_eq⟩
      let g (v : ℕ) : ℕ := (v - vmin) / pq.1
      have hstep : ∀ v ∈ Vset, pq.1 ∣ v - vmin := by
        intro v hv; rcases mem_image.mp hv with ⟨t, ht, rfl⟩
        have hle : t0.2.2 ≤ t.2.2 := by rw [hv0_eq]; exact Finset.min'_le Vset t.2.2 hv
        have h1 := (mem_filter.mp ht0).2; have h2 := (mem_filter.mp ht).2
        have hdiff : (pq.2 : ℤ) * ((t.2.2 - t0.2.2 : ℕ) : ℤ) = (pq.1 : ℤ) * ((t.2.1 : ℤ) - (t0.2.1 : ℤ)) := by
          have : ((t.2.2 - t0.2.2 : ℕ) : ℤ) = (t.2.2 : ℤ) - (t0.2.2 : ℤ) := by omega
          rw [this]; linarith
        have hdvd : pq.1 ∣ pq.2 * (t.2.2 - t0.2.2) := by exact_mod_cast (show (pq.1 : ℤ) ∣ _ from ⟨_, hdiff⟩)
        dsimp [vmin]; rw [← hv0_eq]; exact hcop.dvd_of_dvd_mul_left hdvd
      have hginj : Set.InjOn g Vset := by
        intro a ha b hb heq
        have hda := hstep a ha; have hdb := hstep b hb
        have hla := Finset.min'_le Vset a ha; have hlb := Finset.min'_le Vset b hb
        have h1 : a - vmin = pq.1 * g a := (Nat.mul_div_cancel' hda).symm
        have h2 : b - vmin = pq.1 * g b := (Nat.mul_div_cancel' hdb).symm
        rw [heq] at h1; omega
      have himg : Vset.image g ⊆ Icc 0 (V / pq.1) := by
        intro y hy; rcases mem_image.mp hy with ⟨v, hv, rfl⟩
        rcases mem_image.mp hv with ⟨t, ht, rfl⟩
        have hv_hi : t.2.2 < 2 * V := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1).2).2).2
        have hv0_lo : V ≤ vmin := by
          dsimp [vmin]; rw [← hv0_eq]; exact (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp ht0).1).1).2).2).1
        exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
      have hle : F.card ≤ V / pq.1 + 1 := by
        calc F.card = Vset.card := hVcard.symm
          _ = (Vset.image g).card := (card_image_iff.mpr hginj).symm
          _ ≤ (Icc 0 (V / pq.1)).card := card_le_card himg
          _ = V / pq.1 + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
      have hVp1 : 1 ≤ V / pq.1 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hVne
      rw [hVne, card_empty] at hVcard; omega
  have hS4_le : (S_case4.card : ℝ) ≤ 60 * (Dcut : ℝ) * Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ))) := by
    have hsum1 : S_case4.card ≤ ∑ pq ∈ PQ4, 2 * Dcut * (2 * (V / pq.1)) := by
      calc S_case4.card ≤ (PQ4.biUnion fun pq => Dset.biUnion (fiber pq.1 pq.2)).card := card_le_card hcov4
        _ ≤ ∑ pq ∈ PQ4, (Dset.biUnion (fiber pq.1 pq.2)).card := card_biUnion_le
        _ ≤ ∑ pq ∈ PQ4, ∑ d ∈ Dset, (fiber pq.1 pq.2 d).card := sum_le_sum fun _ _ => card_biUnion_le
        _ ≤ ∑ pq ∈ PQ4, ∑ _d ∈ Dset, (2 * (V / pq.1)) := sum_le_sum fun pq hpq => sum_le_sum fun d hd => hfib_le pq hpq d hd
        _ = ∑ pq ∈ PQ4, Dset.card * (2 * (V / pq.1)) := sum_congr rfl fun _ _ => by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ pq ∈ PQ4, 2 * Dcut * (2 * (V / pq.1)) := sum_le_sum fun _ _ => Nat.mul_le_mul_right _ hDset_card
    have hsub_PQ4 : PQ4 ⊆ (Icc 1 Pmax).biUnion fun p => (Icc 1 (6 * U * p / V)).image fun q => (p, q) := by
      intro pq hpq; dsimp [PQ4] at hpq
      rcases mem_filter.mp hpq with ⟨hmem, _, _, _, hqhi⟩
      have hq_le : pq.2 ≤ 6 * U * pq.1 / V := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hqhi])
      exact mem_biUnion.mpr ⟨pq.1, (mem_product.mp hmem).1, mem_image.mpr ⟨pq.2, mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp hmem).2).1, hq_le⟩, rfl⟩⟩
    have hdisj4 : (Icc 1 Pmax : Set ℕ).PairwiseDisjoint (fun p => (Icc 1 (6 * U * p / V)).image fun q => (p, q)) := by
      intro p1 _ p2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro pq h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
    have hsumR : (S_case4.card : ℝ) ≤ 24 * (Dcut : ℝ) * (U : ℝ) * (Pmax : ℝ) := by
      have h1 : (S_case4.card : ℝ) ≤ ∑ pq ∈ PQ4, 4 * (Dcut : ℝ) * ((V / pq.1 : ℕ) : ℝ) := by
        have hR : (S_case4.card : ℝ) ≤ ((∑ pq ∈ PQ4, 2 * Dcut * (2 * (V / pq.1)) : ℕ) : ℝ) := by exact_mod_cast hsum1
        push_cast at hR
        exact hR.trans_eq (sum_congr rfl fun _ _ => by ring)
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun pq : ℕ × ℕ => 4 * (Dcut : ℝ) * ((V / pq.1 : ℕ) : ℝ)) hsub_PQ4 (fun _ _ _ => by positivity)
      rw [Finset.sum_biUnion hdisj4] at h2
      have h3 : ∑ p ∈ Icc 1 Pmax, ∑ pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)), 4 * (Dcut : ℝ) * ((V / pq.1 : ℕ) : ℝ) ≤
          ∑ _p ∈ Icc 1 Pmax, 24 * (Dcut : ℝ) * (U : ℝ) := by
        apply sum_le_sum; intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by have := (mem_Icc.mp hp).1; omega)
        have hcard_q : (((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card : ℝ) ≤ 6 * (U : ℝ) * (p : ℝ) / (V : ℝ) := by
          have hc : ((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card ≤ 6 * U * p / V :=
            card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          have hR : (((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card : ℝ) ≤ ((6 * U * p / V : ℕ) : ℝ) := by exact_mod_cast hc
          have hd : ((6 * U * p / V : ℕ) : ℝ) ≤ 6 * (U : ℝ) * (p : ℝ) / (V : ℝ) := by
            rw [le_div_iff₀ hVR]; exact_mod_cast Nat.div_mul_le_self (6 * U * p) V
          exact hR.trans hd
        have hdiv_V : ((V / p : ℕ) : ℝ) ≤ (V : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self V p
        calc ∑ pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)), 4 * (Dcut : ℝ) * ((V / pq.1 : ℕ) : ℝ)
            = ∑ _pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)), 4 * (Dcut : ℝ) * ((V / p : ℕ) : ℝ) :=
              sum_congr rfl fun pq hpq => by rcases mem_image.mp hpq with ⟨q, _, rfl⟩; rfl
          _ = (((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card : ℝ) * (4 * (Dcut : ℝ) * ((V / p : ℕ) : ℝ)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (6 * (U : ℝ) * (p : ℝ) / (V : ℝ)) * (4 * (Dcut : ℝ) * ((V : ℝ) / (p : ℝ))) :=
              mul_le_mul hcard_q (mul_le_mul_of_nonneg_left hdiv_V (by positivity)) (by positivity) (by positivity)
          _ = 24 * (Dcut : ℝ) * (U : ℝ) := by field_simp [hVR.ne', hp_pos.ne']; ring
      have h4 : ∑ _p ∈ Icc 1 Pmax, 24 * (Dcut : ℝ) * (U : ℝ) = 24 * (Dcut : ℝ) * (U : ℝ) * (Pmax : ℝ) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring
      linarith [h1, h2, h3, h4]
    have hPmax_le : 24 * (U : ℝ) * (Pmax : ℝ) ≤ 60 * Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ))) := by
      have hsq : (24 * (U : ℝ) * (Pmax : ℝ)) ^ 2 ≤ (60 * Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ)))) ^ 2 := by
        have hPsq : (Pmax : ℝ) ^ 2 * (U : ℝ) ≤ 6 * (V : ℝ) * (Pcut : ℝ) := by
          have h1 : Pmax ^ 2 ≤ 6 * V * Pcut / U := by simpa [sq] using Nat.sqrt_le (6 * V * Pcut / U)
          exact_mod_cast le_trans (Nat.mul_le_mul_right U h1) (Nat.div_mul_le_self (6 * V * Pcut) U)
        rw [mul_pow (60 : ℝ), Real.sq_sqrt (by positivity)]
        have h1 : (24 * (U : ℝ) * (Pmax : ℝ)) ^ 2 = 576 * (U : ℝ) * ((Pmax : ℝ) ^ 2 * (U : ℝ)) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hPsq (show 0 ≤ 576 * (U : ℝ) by positivity)
        have h3 : 576 * (U : ℝ) * (6 * (V : ℝ) * (Pcut : ℝ)) = 3456 * ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ))) := by ring
        have h4 : 60 ^ 2 * ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ))) = 3600 * ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ))) := by ring
        linarith [h2, h3, h4, show (0 : ℝ) ≤ (Pcut : ℝ) * ((U : ℝ) * (V : ℝ)) by positivity]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    calc (S_case4.card : ℝ) ≤ (Dcut : ℝ) * (24 * (U : ℝ) * (Pmax : ℝ)) := by linarith only [hsumR]
      _ ≤ (Dcut : ℝ) * (60 * Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ)))) := mul_le_mul_of_nonneg_left hPmax_le (by positivity)
      _ = 60 * (Dcut : ℝ) * Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ))) := by ring
  have hDcut_hiR : (Dcut : ℝ) ^ 1000 ≤ (2 : ℝ) ^ 1000 * (X : ℝ) ^ 34 := by exact_mod_cast hDcut_hi
  have hPcut_hiR : (Pcut : ℝ) ^ 1000 ≤ (2 : ℝ) ^ 1000 * (X : ℝ) ^ 489 := by exact_mod_cast hPcut_hi
  have hUV_hiR : ((U : ℝ) * (V : ℝ)) ^ 1000 ≤ (X : ℝ) ^ 630 := by exact_mod_cast hUV_hi
  have h60_2 : (60 : ℝ) ^ 420000 * (2 : ℝ) ^ 630000 ≤ (X : ℝ) := by
    have h60 : (60 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
    have h2X : (2 : ℝ) ^ 3150000 ≤ (X : ℝ) := by
      have hnat : 2 ^ 3150000 ≤ X := le_trans (hX0_pow 3150000 (by norm_num)) hXbig
      exact_mod_cast hnat
    calc (60 : ℝ) ^ 420000 * (2 : ℝ) ^ 630000 ≤ ((2 : ℝ) ^ 6) ^ 420000 * (2 : ℝ) ^ 630000 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h60 420000) (by positivity)
      _ = (2 : ℝ) ^ 3150000 := by rw [← pow_mul, ← pow_add]
      _ ≤ (X : ℝ) := h2X
  have hsqrt420 : (Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ)))) ^ 420000 =
      ((Pcut : ℝ) ^ 1000) ^ 210 * (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 210 := by
    rw [show 420000 = 2 * 210000 by norm_num, pow_mul, Real.sq_sqrt (by positivity), mul_pow,
      ← pow_mul (Pcut : ℝ) 1000 210, ← pow_mul ((U : ℝ) * (V : ℝ)) 1000 210]
  calc (S_case4.card : ℝ) ^ 420000
      ≤ (60 * (Dcut : ℝ) * Real.sqrt ((Pcut : ℝ) * ((U : ℝ) * (V : ℝ)))) ^ 420000 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hS4_le 420000
    _ = (60 : ℝ) ^ 420000 * ((Dcut : ℝ) ^ 1000) ^ 420 * (((Pcut : ℝ) ^ 1000) ^ 210 * (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 210) := by
        rw [mul_pow, mul_pow, hsqrt420, ← pow_mul (Dcut : ℝ) 1000 420]
    _ ≤ (60 : ℝ) ^ 420000 * ((2 : ℝ) ^ 1000 * (X : ℝ) ^ 34) ^ 420 *
        (((2 : ℝ) ^ 1000 * (X : ℝ) ^ 489) ^ 210 * ((X : ℝ) ^ 630) ^ 210) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDcut_hiR 420) (by positivity))
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hPcut_hiR 210) (pow_le_pow_left₀ (by positivity) hUV_hiR 210) (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = ((60 : ℝ) ^ 420000 * (2 : ℝ) ^ 630000) * (X : ℝ) ^ 249270 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have h1 : (2 : ℝ) ^ 420000 * (2 : ℝ) ^ 210000 = (2 : ℝ) ^ 630000 := by rw [← pow_add]
        have h2 : (X : ℝ) ^ 14280 * (X : ℝ) ^ 102690 * (X : ℝ) ^ 132300 = (X : ℝ) ^ 249270 := by rw [← pow_add, ← pow_add]
        calc (60 : ℝ) ^ 420000 * ((2 : ℝ) ^ 420000 * (X : ℝ) ^ 14280) * ((2 : ℝ) ^ 210000 * (X : ℝ) ^ 102690 * (X : ℝ) ^ 132300)
            = ((60 : ℝ) ^ 420000 * ((2 : ℝ) ^ 420000 * (2 : ℝ) ^ 210000)) * ((X : ℝ) ^ 14280 * (X : ℝ) ^ 102690 * (X : ℝ) ^ 132300) := by ac_rfl
          _ = _ := by rw [h1, h2]
    _ ≤ (X : ℝ) * (X : ℝ) ^ 249270 := mul_le_mul_of_nonneg_right h60_2 (by positivity)
    _ = (X : ℝ) ^ 249271 := by rw [← pow_succ']
    _ ≤ (X : ℝ) ^ 251160 := pow_le_pow_right₀ hXR (by norm_num)
    _ ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := le_mul_of_one_le_left (by positivity) hCdiv7

private lemma main_large_X_6x6 {Cdiv X0 : ℕ} (hCdiv1 : 1 ≤ Cdiv)
    (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 60000 ≤ Cdiv * N)
    (hX0_1 : 1 ≤ X0) (hX0_pow : ∀ k ≤ 7000000, 2 ^ k ≤ X0)
    {X U V h : ℕ} (hXbig : X0 ≤ X)
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hU_lo : X ^ 29 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 40)
    (hV_lo : X ^ 29 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 40)
    (hUV_lo : X ^ 299 ≤ (U * V) ^ 500) (hUV_hi : (U * V) ^ 1000 ≤ X ^ 630)
    (hh_log : h ≤ Nat.log 2 X) :
    ((diagSet X U V h).card : ℝ) ^ 420000 ≤
      ((3 : ℝ) ^ 420000 * (Cdiv : ℝ) ^ 7) * (X : ℝ) ^ 251160 := by
  classical
  have hX1 : 1 ≤ X := le_trans hX0_1 hXbig
  have hlog60000 : (Nat.log 2 X + 1) ^ 60000 ≤ X := log2_pow60000_le hX0_1 hX0_pow X hXbig
  have hh60000 : h ^ 60000 ≤ X := le_trans (Nat.pow_le_pow_left (by omega) 60000) hlog60000
  have hUV2 : X ≤ (U * V) ^ 2 := by
    have h1 : X ^ 500 ≤ ((U * V) ^ 2) ^ 500 := by
      calc X ^ 500 ≤ X ^ 598 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 299) ^ 2 := by rw [← pow_mul]
        _ ≤ ((U * V) ^ 500) ^ 2 := Nat.pow_le_pow_left hUV_lo 2
        _ = ((U * V) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 500 ≠ 0)).mp h1
  have hUV_le_X : U * V ≤ X := by
    have h1 : (U * V) ^ 1000 ≤ X ^ 1000 := le_trans hUV_hi (Nat.pow_le_pow_right hX1 (by norm_num))
    exact (Nat.pow_le_pow_iff_left (by norm_num : 1000 ≠ 0)).mp h1
  have hU8h : 8 * h ≤ U ^ 2 := by
    have h1 : (8 * h) ^ 100 ≤ (U ^ 2) ^ 100 := by
      have h8 : 8 ^ 100 ≤ X := by
        calc 8 ^ 100 = (2 ^ 3) ^ 100 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          _ = 2 ^ 300 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow _ (by norm_num)
          _ ≤ X := hXbig
      have hh100 : h ^ 100 ≤ X := le_trans (Nat.pow_le_pow_right hh1 (by norm_num : 100 ≤ 60000)) hh60000
      calc (8 * h) ^ 100 = 8 ^ 100 * h ^ 100 := by rw [mul_pow]
        _ ≤ X * X := Nat.mul_le_mul h8 hh100
        _ = X ^ 2 := by ring
        _ ≤ X ^ 58 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 29) ^ 2 := by rw [← pow_mul]
        _ ≤ (U ^ 100) ^ 2 := Nat.pow_le_pow_left hU_lo 2
        _ = (U ^ 2) ^ 100 := by rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h1
  -- Define M minimal with 10^7 * h * X^4 < M^7
  have hexM : ∃ m : ℕ, 10000000 * h * X ^ 4 < m ^ 7 := by
    refine ⟨10000000 * h * X + 1, ?_⟩
    have h1 : 10000000 * h * X ^ 4 ≤ (10000000 * h * X) ^ 7 := by
      have h10 : 1 ≤ 10000000 * h := by omega
      calc 10000000 * h * X ^ 4 ≤ (10000000 * h) ^ 7 * X ^ 7 :=
            Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) (Nat.pow_le_pow_right hX1 (by norm_num))
        _ = (10000000 * h * X) ^ 7 := by ring
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_left (by omega) (by norm_num))
  let M : ℕ := Nat.find hexM
  have hM_spec : 10000000 * h * X ^ 4 < M ^ 7 := Nat.find_spec hexM
  have hM_ge20 : 20 ≤ M := by
    by_contra hlt
    have hM19 : M ≤ 19 := by omega
    have h1 : M ^ 7 ≤ 19 ^ 7 := Nat.pow_le_pow_left hM19 7
    have h19 : 19 ^ 7 ≤ 10000000 * h * X ^ 4 := by
      have hX4 : 10000000 ≤ X ^ 4 := by
        have h24 : 10000000 ≤ 2 ^ 24 := by norm_num
        have hX24 : 2 ^ 24 ≤ X := le_trans (hX0_pow 24 (by norm_num)) hXbig
        exact le_trans (le_trans h24 hX24) (Nat.le_self_pow (by norm_num) X)
      have h19_le : 19 ^ 7 ≤ 10000000 * 10000000 := by norm_num
      have h10h : 10000000 ≤ 10000000 * h := Nat.le_mul_of_pos_right 10000000 (by omega)
      exact le_trans h19_le (Nat.mul_le_mul h10h hX4)
    exact not_le_of_gt hM_spec (le_trans h1 h19)
  have hM_min : (M - 1) ^ 7 ≤ 10000000 * h * X ^ 4 := le_of_not_gt (Nat.find_min hexM (by omega))
  have hM_hi : M ^ 7 ≤ 1280000000 * h * X ^ 4 := by
    have h2m : M ≤ 2 * (M - 1) := by omega
    calc M ^ 7 ≤ (2 * (M - 1)) ^ 7 := Nat.pow_le_pow_left h2m 7
      _ = 128 * (M - 1) ^ 7 := by ring
      _ ≤ 128 * (10000000 * h * X ^ 4) := Nat.mul_le_mul_left 128 hM_min
      _ = 1280000000 * h * X ^ 4 := by ring
  have hMpos : 0 < M := by omega
  have hX4_le_M7 : X ^ 4 ≤ M ^ 7 := by
    have : 1 * X ^ 4 ≤ (10000000 * h) * X ^ 4 := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Verify hMUV, hMVU, h3U_lt_M, h6V_lt_M, h6UV_le_M
  have hMUV : 20 * X ≤ M * (U * V) := by
    have h3500 : (20 * X) ^ 3500 ≤ (M * (U * V)) ^ 3500 := by
      have h20 : 20 ^ 3500 ≤ X := by
        have h1 : 20 ≤ 2 ^ 5 := by norm_num
        calc 20 ^ 3500 ≤ (2 ^ 5) ^ 3500 := Nat.pow_le_pow_left h1 3500
          _ = 2 ^ 17500 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow 17500 (by norm_num)
          _ ≤ X := hXbig
      calc (20 * X) ^ 3500 = 20 ^ 3500 * X ^ 3500 := by rw [mul_pow]
        _ ≤ X * X ^ 3500 := Nat.mul_le_mul_right _ h20
        _ = X ^ 3501 := by rw [← pow_succ']
        _ ≤ X ^ 4093 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 4) ^ 500 * (X ^ 299) ^ 7 := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ (M ^ 7) ^ 500 * ((U * V) ^ 500) ^ 7 := Nat.mul_le_mul (Nat.pow_le_pow_left hX4_le_M7 500) (Nat.pow_le_pow_left hUV_lo 7)
        _ = (M * (U * V)) ^ 3500 := by rw [← pow_mul M 7 500, ← pow_mul (U * V) 500 7, ← mul_pow]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 3500 ≠ 0)).mp h3500
  have hMVU : 300 * U ≤ 2 * M * V := by
    have h700 : (300 * U) ^ 700 ≤ (2 * M * V) ^ 700 := by
      have h300 : 300 ^ 700 ≤ X := by
        have h1 : 300 ≤ 2 ^ 9 := by norm_num
        calc 300 ^ 700 ≤ (2 ^ 9) ^ 700 := Nat.pow_le_pow_left h1 700
          _ = 2 ^ 6300 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow 6300 (by norm_num)
          _ ≤ X := hXbig
      have hM100 : X ^ 400 ≤ M ^ 700 := by
        calc X ^ 400 = (X ^ 4) ^ 100 := by rw [← pow_mul]
          _ ≤ (M ^ 7) ^ 100 := Nat.pow_le_pow_left hX4_le_M7 100
          _ = M ^ 700 := by rw [← pow_mul]
      have hV7 : X ^ 203 ≤ V ^ 700 := by
        calc X ^ 203 = (X ^ 29) ^ 7 := by rw [← pow_mul]
          _ ≤ (V ^ 100) ^ 7 := Nat.pow_le_pow_left hV_lo 7
          _ = V ^ 700 := by rw [← pow_mul]
      have hU7 : U ^ 700 ≤ X ^ 280 := by
        calc U ^ 700 = (U ^ 100) ^ 7 := by rw [← pow_mul]
          _ ≤ (X ^ 40) ^ 7 := Nat.pow_le_pow_left hU_hi 7
          _ = X ^ 280 := by rw [← pow_mul]
      calc (300 * U) ^ 700 = 300 ^ 700 * U ^ 700 := by rw [mul_pow]
        _ ≤ X * X ^ 280 := Nat.mul_le_mul h300 hU7
        _ = X ^ 281 := by rw [← pow_succ']
        _ ≤ X ^ 603 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = X ^ 400 * X ^ 203 := by rw [← pow_add]
        _ ≤ M ^ 700 * V ^ 700 := Nat.mul_le_mul hM100 hV7
        _ ≤ (2 ^ 700 * M ^ 700) * V ^ 700 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
        _ = (2 * M * V) ^ 700 := by rw [← mul_pow, ← mul_pow]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 700 ≠ 0)).mp h700
  have h3U_lt_M : 3 * U < M := by
    have h700 : (3 * U) ^ 700 < M ^ 700 := by
      have h3 : 3 ^ 700 ≤ X := by
        have : 3 ≤ 2 ^ 2 := by norm_num
        calc 3 ^ 700 ≤ (2 ^ 2) ^ 700 := Nat.pow_le_pow_left this 700
          _ = 2 ^ 1400 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow 1400 (by norm_num)
          _ ≤ X := hXbig
      have hU7 : U ^ 700 ≤ X ^ 280 := by
        calc U ^ 700 = (U ^ 100) ^ 7 := by rw [← pow_mul]
          _ ≤ (X ^ 40) ^ 7 := Nat.pow_le_pow_left hU_hi 7
          _ = X ^ 280 := by rw [← pow_mul]
      have hX2 : 2 ≤ X := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ X0 := hX0_pow 1 (by norm_num)
          _ ≤ X := hXbig
      have hlt : X ^ 281 < X ^ 400 := Nat.pow_lt_pow_right hX2 (by norm_num)
      calc (3 * U) ^ 700 = 3 ^ 700 * U ^ 700 := by rw [mul_pow]
        _ ≤ X * X ^ 280 := Nat.mul_le_mul h3 hU7
        _ = X ^ 281 := by rw [← pow_succ']
        _ < X ^ 400 := hlt
        _ = (X ^ 4) ^ 100 := by rw [← pow_mul]
        _ ≤ (M ^ 7) ^ 100 := Nat.pow_le_pow_left hX4_le_M7 100
        _ = M ^ 700 := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 700 ≠ 0)).mp h700
  have h6V_lt_M : 6 * V < M := by
    have h700 : (6 * V) ^ 700 < M ^ 700 := by
      have h6 : 6 ^ 700 ≤ X := by
        have : 6 ≤ 2 ^ 3 := by norm_num
        calc 6 ^ 700 ≤ (2 ^ 3) ^ 700 := Nat.pow_le_pow_left this 700
          _ = 2 ^ 2100 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow 2100 (by norm_num)
          _ ≤ X := hXbig
      have hV7 : V ^ 700 ≤ X ^ 280 := by
        calc V ^ 700 = (V ^ 100) ^ 7 := by rw [← pow_mul]
          _ ≤ (X ^ 40) ^ 7 := Nat.pow_le_pow_left hV_hi 7
          _ = X ^ 280 := by rw [← pow_mul]
      have hX2 : 2 ≤ X := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ X0 := hX0_pow 1 (by norm_num)
          _ ≤ X := hXbig
      have hlt : X ^ 281 < X ^ 400 := Nat.pow_lt_pow_right hX2 (by norm_num)
      calc (6 * V) ^ 700 = 6 ^ 700 * V ^ 700 := by rw [mul_pow]
        _ ≤ X * X ^ 280 := Nat.mul_le_mul h6 hV7
        _ = X ^ 281 := by rw [← pow_succ']
        _ < X ^ 400 := hlt
        _ = (X ^ 4) ^ 100 := by rw [← pow_mul]
        _ ≤ (M ^ 7) ^ 100 := Nat.pow_le_pow_left hX4_le_M7 100
        _ = M ^ 700 := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 700 ≠ 0)).mp h700
  have h6UV_le_M : 36 * (U * V) ≤ M ^ 2 := by
    have h7000 : (36 * (U * V)) ^ 7000 ≤ (M ^ 2) ^ 7000 := by
      have h36 : 36 ^ 7000 ≤ X := by
        have : 36 ≤ 2 ^ 6 := by norm_num
        calc 36 ^ 7000 ≤ (2 ^ 6) ^ 7000 := Nat.pow_le_pow_left this 7000
          _ = 2 ^ 42000 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow 42000 (by norm_num)
          _ ≤ X := hXbig
      have hUV7 : (U * V) ^ 7000 ≤ X ^ 4410 := by
        calc (U * V) ^ 7000 = ((U * V) ^ 1000) ^ 7 := by rw [← pow_mul]
          _ ≤ (X ^ 630) ^ 7 := Nat.pow_le_pow_left hUV_hi 7
          _ = X ^ 4410 := by rw [← pow_mul]
      calc (36 * (U * V)) ^ 7000 = 36 ^ 7000 * (U * V) ^ 7000 := by rw [mul_pow]
        _ ≤ X * X ^ 4410 := Nat.mul_le_mul h36 hUV7
        _ = X ^ 4411 := by rw [← pow_succ']
        _ ≤ X ^ 8000 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 4) ^ 2000 := by rw [← pow_mul]
        _ ≤ (M ^ 7) ^ 2000 := Nat.pow_le_pow_left hX4_le_M7 2000
        _ = (M ^ 2) ^ 7000 := by rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 7000 ≠ 0)).mp h7000
  -- Define Q for S_case3
  let Q : ℕ := Nat.sqrt ((2 * M * V) / (3 * U))
  have hQ_ge10 : 10 ≤ Q := by
    have h1 : 100 ≤ (2 * M * V) / (3 * U) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hMVU])
    exact Nat.le_sqrt.mpr (by omega)
  have hQ_sq_le : Q ^ 2 * (3 * U) ≤ 2 * M * V := by
    have h1 : Q ^ 2 ≤ (2 * M * V) / (3 * U) := by simpa [sq] using Nat.sqrt_le ((2 * M * V) / (3 * U))
    exact (Nat.le_div_iff_mul_le (by omega)).mp h1
  have hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U := by
    have h1 : (2 * M * V) / (3 * U) < (Q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt ((2 * M * V) / (3 * U))
    have h2 : 2 * M * V < (Q + 1) ^ 2 * (3 * U) := by
      have hdm := Nat.div_add_mod (2 * M * V) (3 * U)
      have hmod := Nat.mod_lt (2 * M * V) (show 0 < 3 * U by omega)
      have hmul : (3 * U) * ((2 * M * V) / (3 * U) + 1) ≤ (3 * U) * (Q + 1) ^ 2 := Nat.mul_le_mul_left (3 * U) h1
      linarith only [hdm, hmod, hmul, show (3 * U) * (Q + 1) ^ 2 = (Q + 1) ^ 2 * (3 * U) by ring]
    have h3 : (Q + 1) ^ 2 ≤ 4 * Q ^ 2 := by nlinarith only [hQ_ge10]
    have h4 := Nat.mul_le_mul_right (3 * U) h3
    linarith only [h2, h4, show 4 * Q ^ 2 * (3 * U) = 12 * Q ^ 2 * U by ring]
  have hM_le_X : M ≤ X := by
    have h7 : M ^ 7 ≤ X ^ 7 := by
      have h128 : 1280000000 * h ≤ X ^ 3 := by
        have ha : 1280000000 ≤ X := le_trans (show 1280000000 ≤ 2 ^ 31 by norm_num) (le_trans (hX0_pow 31 (by norm_num)) hXbig)
        have hb : h ≤ X := le_trans (Nat.le_self_pow (by norm_num : 60000 ≠ 0) h) hh60000
        have hX2 : X * X ≤ X ^ 3 := by
          have : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
          linarith only [this, show X * X = X ^ 2 by ring]
        exact le_trans (Nat.mul_le_mul ha hb) hX2
      calc M ^ 7 ≤ 1280000000 * h * X ^ 4 := hM_hi
        _ ≤ X ^ 3 * X ^ 4 := Nat.mul_le_mul_right (X ^ 4) h128
        _ = X ^ 7 := by rw [← pow_add]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 7 ≠ 0)).mp h7
  have hQ_le_X : Q ≤ X := by
    have hV_le_X : V ≤ X := (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp (le_trans hV_hi (Nat.pow_le_pow_right hX1 (by norm_num)))
    have h2MV : 2 * M * V ≤ 2 * X ^ 2 := by
      have := Nat.mul_le_mul hM_le_X hV_le_X; linarith only [this, show X * X = X ^ 2 by ring]
    have hQ2 : Q ^ 2 ≤ X ^ 2 := by
      have h3Q : 3 * Q ^ 2 ≤ Q ^ 2 * (3 * U) := by
        have := Nat.mul_le_mul_left (Q ^ 2) (Nat.mul_le_mul_left 3 hU1)
        linarith only [this, show Q ^ 2 * (3 * 1) = 3 * Q ^ 2 by ring]
      omega
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hQ2
  -- Define Pcut minimal with X^489 ≤ Pcut^1000 and Dcut minimal with X^34 ≤ Dcut^1000
  have hexP : ∃ p : ℕ, X ^ 489 ≤ p ^ 1000 := ⟨X, Nat.pow_le_pow_right hX1 (by norm_num)⟩
  let Pcut : ℕ := Nat.find hexP
  have hPcut_lo : X ^ 489 ≤ Pcut ^ 1000 := Nat.find_spec hexP
  have hPcut_ge10 : 10 ≤ Pcut := by
    by_contra hlt
    have h9 : Pcut ^ 1000 ≤ 9 ^ 1000 := Nat.pow_le_pow_left (by omega) 1000
    have h9X : 9 ^ 1000 < X ^ 489 := by
      have h1 : 9 ≤ 2 ^ 4 := by norm_num
      have h2 : 2 ^ 4000 < X := by
        have hX2 : 2 ^ 4001 ≤ X := le_trans (hX0_pow 4001 (by norm_num)) hXbig
        have : 2 ^ 4000 < 2 ^ 4001 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        exact lt_of_lt_of_le this hX2
      calc 9 ^ 1000 ≤ (2 ^ 4) ^ 1000 := Nat.pow_le_pow_left h1 1000
        _ = 2 ^ 4000 := by rw [← pow_mul]
        _ < X := h2
        _ ≤ X ^ 489 := Nat.le_self_pow (by norm_num) X
    exact not_le_of_gt (lt_of_le_of_lt h9 h9X) hPcut_lo
  have hPcut_hi : Pcut ^ 1000 ≤ 2 ^ 1000 * X ^ 489 := by
    have hmin : (Pcut - 1) ^ 1000 < X ^ 489 := lt_of_not_ge (Nat.find_min hexP (by omega))
    have h2p : Pcut ≤ 2 * (Pcut - 1) := by omega
    calc Pcut ^ 1000 ≤ (2 * (Pcut - 1)) ^ 1000 := Nat.pow_le_pow_left h2p 1000
      _ = 2 ^ 1000 * (Pcut - 1) ^ 1000 := by rw [mul_pow]
      _ ≤ 2 ^ 1000 * X ^ 489 := Nat.mul_le_mul_left _ (le_of_lt hmin)
  have hexD : ∃ d : ℕ, X ^ 34 ≤ d ^ 1000 := ⟨X, Nat.pow_le_pow_right hX1 (by norm_num)⟩
  let Dcut : ℕ := Nat.find hexD
  have hDcut_lo : X ^ 34 ≤ Dcut ^ 1000 := Nat.find_spec hexD
  have hDcut_ge10 : 10 ≤ Dcut := by
    by_contra hlt
    have h9 : Dcut ^ 1000 ≤ 9 ^ 1000 := Nat.pow_le_pow_left (by omega) 1000
    have h9X : 9 ^ 1000 < X ^ 34 := by
      have h1 : 9 ≤ 2 ^ 4 := by norm_num
      have h2 : 2 ^ 4000 < X := by
        have hX2 : 2 ^ 4001 ≤ X := le_trans (hX0_pow 4001 (by norm_num)) hXbig
        have : 2 ^ 4000 < 2 ^ 4001 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        exact lt_of_lt_of_le this hX2
      calc 9 ^ 1000 ≤ (2 ^ 4) ^ 1000 := Nat.pow_le_pow_left h1 1000
        _ = 2 ^ 4000 := by rw [← pow_mul]
        _ < X := h2
        _ ≤ X ^ 34 := Nat.le_self_pow (by norm_num) X
    exact not_le_of_gt (lt_of_le_of_lt h9 h9X) hDcut_lo
  have hDcut_hi : Dcut ^ 1000 ≤ 2 ^ 1000 * X ^ 34 := by
    have hmin : (Dcut - 1) ^ 1000 < X ^ 34 := lt_of_not_ge (Nat.find_min hexD (by omega))
    have h2d : Dcut ≤ 2 * (Dcut - 1) := by omega
    calc Dcut ^ 1000 ≤ (2 * (Dcut - 1)) ^ 1000 := Nat.pow_le_pow_left h2d 1000
      _ = 2 ^ 1000 * (Dcut - 1) ^ 1000 := by rw [mul_pow]
      _ ≤ 2 ^ 1000 * X ^ 34 := Nat.mul_le_mul_left _ (le_of_lt hmin)
  have h6P_le_UV : 6 * Pcut ≤ U * V := by
    have h1000 : (6 * Pcut) ^ 1000 ≤ (U * V) ^ 1000 := by
      have h12 : 12 ^ 1000 ≤ X := by
        have : 12 ≤ 2 ^ 4 := by norm_num
        calc 12 ^ 1000 ≤ (2 ^ 4) ^ 1000 := Nat.pow_le_pow_left this 1000
          _ = 2 ^ 4000 := by rw [← pow_mul]
          _ ≤ X0 := hX0_pow 4000 (by norm_num)
          _ ≤ X := hXbig
      calc (6 * Pcut) ^ 1000 = 6 ^ 1000 * Pcut ^ 1000 := by rw [mul_pow]
        _ ≤ 6 ^ 1000 * (2 ^ 1000 * X ^ 489) := Nat.mul_le_mul_left _ hPcut_hi
        _ = 12 ^ 1000 * X ^ 489 := by rw [← mul_assoc, ← mul_pow, show 6 * 2 = 12 by norm_num]
        _ ≤ X * X ^ 489 := Nat.mul_le_mul_right _ h12
        _ = X ^ 490 := by rw [← pow_succ']
        _ ≤ X ^ 598 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 299) ^ 2 := by rw [← pow_mul]
        _ ≤ ((U * V) ^ 500) ^ 2 := Nat.pow_le_pow_left hUV_lo 2
        _ = (U * V) ^ 1000 := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 1000 ≠ 0)).mp h1000
  -- Partition diagSet into S_case3, S_case4, S_other!
  let S_case3 := (diagSet X U V h).filter (isCase3 U V h Q)
  let S_case4 := (diagSet X U V h).filter (isCase4Small U V Pcut Dcut)
  let S_other := (diagSet X U V h).filter fun t => ¬ isCase3 U V h Q t ∧ ¬ isCase4Small U V Pcut Dcut t
  have hS_cov : (diagSet X U V h).card ≤ S_case3.card + S_case4.card + S_other.card := by
    have hsub : diagSet X U V h ⊆ S_case3 ∪ S_case4 ∪ S_other := by
      intro t ht
      by_cases h3 : isCase3 U V h Q t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, h3⟩))
      · by_cases h4 : isCase4Small U V Pcut Dcut t
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, h4⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, h3, h4⟩)
    calc (diagSet X U V h).card ≤ (S_case3 ∪ S_case4 ∪ S_other).card := card_le_card hsub
      _ ≤ (S_case3 ∪ S_case4).card + S_other.card := card_union_le _ _
      _ ≤ S_case3.card + S_case4.card + S_other.card := Nat.add_le_add_right (card_union_le _ _) _
  have hS_other_bd : (S_other.card : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 :=
    S_other_6x6_bound hCdiv1 hdiv hX0_1 hX0_pow hXbig hU1 hV1 hh1 hMpos (by omega) (by omega) hh60000
      hUV_lo hUV_hi hM_hi hPcut_lo hDcut_lo hDcut_hi S_other (filter_subset _ _) fun idx _ =>
        patch_other_6x6_bound hX1 hU1 hV1 hh1 hMpos (by omega) (by omega) hh60000 hUV2 hUV_le_X hU8h
          hU_hi hV_hi hM_spec hMUV hQ_sq_gt h3U_lt_M h6V_lt_M h6UV_le_M S_other
          (fun t ht => by rcases mem_filter.mp ht with ⟨hd, h3, h4⟩; exact ⟨hd, h3, h4⟩)
  have hS_case3_bd : (S_case3.card : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 :=
    S_case3_6x6_bound hCdiv1 hdiv hX0_1 hX0_pow hXbig hU1 hV1 hh1 hMpos hQ_ge10 hQ_le_X hQ_sq_le
      hlog60000 hh60000 hUV2 hUV_lo hM_spec hM_hi S_case3 (fun t ht => mem_filter.mp ht)
  have hS_case4_bd : (S_case4.card : ℝ) ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 :=
    S_case4_6x6_bound hCdiv1 hX0_1 hX0_pow hXbig hU1 hV1 (by omega) (by omega) hUV2 hUV_hi hPcut_hi hDcut_hi
      h6P_le_UV S_case4 (fun t ht => mem_filter.mp ht)
  set m := max (S_case3.card : ℝ) (max (S_case4.card : ℝ) (S_other.card : ℝ))
  have hle3m : ((diagSet X U V h).card : ℝ) ≤ 3 * m := by
    have hcovR : ((diagSet X U V h).card : ℝ) ≤ (S_case3.card : ℝ) + (S_case4.card : ℝ) + (S_other.card : ℝ) := by
      exact_mod_cast hS_cov
    have h1 : (S_case3.card : ℝ) ≤ m := le_max_left _ _
    have h2 : (S_case4.card : ℝ) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : (S_other.card : ℝ) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hm420 : m ^ 420000 ≤ (Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160 := by
    rcases max_choice (S_case3.card : ℝ) (max (S_case4.card : ℝ) (S_other.card : ℝ)) with h1 | h1
    · dsimp [m]; rw [h1]; exact hS_case3_bd
    · dsimp [m]; rw [h1]
      rcases max_choice (S_case4.card : ℝ) (S_other.card : ℝ) with h2 | h2
      · rw [h2]; exact hS_case4_bd
      · rw [h2]; exact hS_other_bd
  calc ((diagSet X U V h).card : ℝ) ^ 420000
      ≤ (3 * m) ^ 420000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle3m 420000
    _ = (3 : ℝ) ^ 420000 * m ^ 420000 := by rw [mul_pow]
    _ ≤ (3 : ℝ) ^ 420000 * ((Cdiv : ℝ) ^ 7 * (X : ℝ) ^ 251160) := mul_le_mul_of_nonneg_left hm420 (by positivity)
    _ = ((3 : ℝ) ^ 420000 * (Cdiv : ℝ) ^ 7) * (X : ℝ) ^ 251160 := by simp only [mul_assoc]

private lemma diagSet_card_trivial (X U V h : ℕ) : (diagSet X U V h).card ≤ X ^ 4 := by
  have hsub : diagSet X U V h ⊆
      ((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V))) :=
    filter_subset _ _
  by_cases hU : U ≤ X
  · by_cases hV : V ≤ X
    · have h1 : (Icc 1 (X / U ^ 2)).card ≤ X := by rw [Nat.card_Icc]; have := Nat.div_le_self X (U ^ 2); omega
      have h2 : (Icc 1 (X / V ^ 2)).card ≤ X := by rw [Nat.card_Icc]; have := Nat.div_le_self X (V ^ 2); omega
      have h3 : (Ico U (2 * U)).card ≤ X := by rw [Nat.card_Ico]; omega
      have h4 : (Ico V (2 * V)).card ≤ X := by rw [Nat.card_Ico]; omega
      calc
        (diagSet X U V h).card
          ≤ (((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).card :=
            card_le_card hsub
        _ = ((Icc 1 (X / U ^ 2)).card * (Icc 1 (X / V ^ 2)).card) *
            ((Ico U (2 * U)).card * (Ico V (2 * V)).card) := by rw [card_product, card_product, card_product]
        _ ≤ (X * X) * (X * X) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4)
        _ = X ^ 4 := by ring
    · have hU2 : X < V ^ 2 := by nlinarith
      have hdiv0 : X / V ^ 2 = 0 := Nat.div_eq_of_lt hU2
      have hemp : Icc 1 (X / V ^ 2) = ∅ := by rw [hdiv0]; simp
      have hcard0 : (diagSet X U V h).card = 0 := by
        have := card_le_card hsub; rw [hemp, product_empty, empty_product, card_empty] at this; omega
      omega
  · have hU2 : X < U ^ 2 := by nlinarith
    have hdiv0 : X / U ^ 2 = 0 := Nat.div_eq_of_lt hU2
    have hemp : Icc 1 (X / U ^ 2) = ∅ := by rw [hdiv0]; simp
    have hcard0 : (diagSet X U V h).card = 0 := by
      have := card_le_card hsub; rw [hemp, empty_product, empty_product, card_empty] at this; omega
    omega


end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  obtain ⟨Cdiv, hCdiv1, hdiv⟩ := OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.divisor_pow60000_le
  obtain ⟨X0, hX0_1, hX0_pow⟩ := OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.exists_big_X0 7000000
  set K : ℝ := max ((3 : ℝ) ^ 420000 * (Cdiv : ℝ) ^ 7) ((X0 : ℝ) ^ 2000)
  have hK1 : (1 : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ 420000 * (Cdiv : ℝ) ^ 7 := by
      have hC : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hCdiv1)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ 420000 := one_le_pow₀ (by norm_num)
      exact h3.trans (le_mul_of_one_le_right (pow_nonneg (by norm_num) 420000) hC)
    exact le_trans h1 (le_max_left _ _)
  refine ⟨K, by linarith only [hK1], ?_⟩
  intro X U V h hX100 hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hUV_lo hUV_hi hh_log
  change ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500 ≤ K * (X : ℝ) ^ 299
  by_cases hbig : X0 ≤ X
  · have h420000 := OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.main_large_X_6x6 hCdiv1 hdiv hX0_1 hX0_pow hbig hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hUV_lo hUV_hi hh_log
    have h840 : (((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500) ^ 840 ≤ (K * (X : ℝ) ^ 299) ^ 840 := by
      have hK_ge : (3 : ℝ) ^ 420000 * (Cdiv : ℝ) ^ 7 ≤ K := le_max_left _ _
      have hK_pow : K ≤ K ^ 840 := le_self_pow₀ hK1 (by norm_num)
      calc
        (((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500) ^ 840
          = ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 420000 := by rw [← pow_mul]
        _ ≤ ((3 : ℝ) ^ 420000 * (Cdiv : ℝ) ^ 7) * (X : ℝ) ^ 251160 := h420000
        _ ≤ K ^ 840 * (X : ℝ) ^ 251160 := mul_le_mul_of_nonneg_right (hK_ge.trans hK_pow) (pow_nonneg (Nat.cast_nonneg _) 251160)
        _ = (K * (X : ℝ) ^ 299) ^ 840 := by rw [mul_pow, ← pow_mul]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (Nat.cast_nonneg _) 500)
      (mul_nonneg (by linarith only [hK1]) (pow_nonneg (Nat.cast_nonneg _) 299))
      (by norm_num : 840 ≠ 0)).mp h840
  · have hXlt : X ≤ X0 := le_of_not_ge hbig
    have htriv : ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ≤ (X : ℝ) ^ 4 := by
      exact_mod_cast OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet_card_trivial X U V h
    have hXle : (X : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hXlt
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hX299 : (1 : ℝ) ≤ (X : ℝ) ^ 299 := one_le_pow₀ hX1
    calc
      ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500
        ≤ ((X : ℝ) ^ 4) ^ 500 := pow_le_pow_left₀ (Nat.cast_nonneg _) htriv 500
      _ = (X : ℝ) ^ 2000 := by rw [← pow_mul]
      _ ≤ (X0 : ℝ) ^ 2000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXle 2000
      _ ≤ K := le_max_right _ _
      _ ≤ K * (X : ℝ) ^ 299 := le_mul_of_one_le_right (by linarith only [hK1]) hX299


import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R2

-- Proof of step Goormaghtigh.goormaghtigh_conjecture.R2.H1:
-- Monotonicity and canonical ordering of Goormaghtigh representations, geometric-series
-- Diophantine identities, sharp lower bound 31 ≤ N, parity obstructions, and base congruences.

open Goormaghtigh

private lemma repunit_zero (b : ℕ) : repunit b 0 = 0 := by
  simp [repunit]

private lemma repunit_succ (b d : ℕ) : repunit b (d + 1) = repunit b d + b ^ d := by
  unfold repunit
  exact Finset.sum_range_succ (fun i => b ^ i) d

private lemma repunit_two (b : ℕ) : repunit b 2 = 1 + b := by
  show repunit b (1 + 1) = 1 + b
  rw [repunit_succ b 1, repunit_succ b 0, repunit_zero, zero_add, pow_zero, pow_one]

private lemma repunit_geom {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    (b - 1) * repunit b d + 1 = b ^ d := by
  induction d with
  | zero =>
    rw [repunit_zero, mul_zero, zero_add, pow_zero]
  | succ d ih =>
    rw [repunit_succ b d, mul_add, add_right_comm, ih, pow_succ]
    have hsub : (b - 1) + 1 = b := by omega
    calc b ^ d + (b - 1) * b ^ d
        = b ^ d * 1 + b ^ d * (b - 1) := by ring
      _ = b ^ d * (1 + (b - 1)) := (mul_add (b ^ d) 1 (b - 1)).symm
      _ = b ^ d * b := by rw [add_comm 1 (b - 1), hsub]

private lemma repunit_mono_digits (b : ℕ) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → repunit b d₁ ≤ repunit b d₂
  | d₁, 0, h => by
    have : d₁ = 0 := by omega
    subst this
    exact le_rfl
  | d₁, d₂ + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [repunit_succ b d₂]
      exact le_trans (repunit_mono_digits b (by omega)) (Nat.le_add_right _ _)

private lemma repunit_mono_base {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) (d : ℕ) :
    repunit b₁ d ≤ repunit b₂ d := by
  induction d with
  | zero =>
    simp only [repunit_zero, le_rfl]
  | succ d ih =>
    rw [repunit_succ b₁ d, repunit_succ b₂ d]
    exact Nat.add_le_add ih (Nat.pow_le_pow_left h d)

private lemma repunit_strict_base {b₁ b₂ : ℕ} (h : b₁ < b₂) :
    ∀ {d : ℕ}, 2 ≤ d → repunit b₁ d < repunit b₂ d
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by
    rw [repunit_two b₁, repunit_two b₂]
    omega
  | d + 3, _ => by
    rw [repunit_succ b₁ (d + 2), repunit_succ b₂ (d + 2)]
    have ih := repunit_strict_base h (d := d + 2) (by omega)
    have hpow := Nat.pow_le_pow_left (Nat.le_of_lt h) (d + 2)
    omega

private lemma repunit_mod_two_of_even {b : ℕ} (hb : Even b) :
    ∀ {d : ℕ}, 1 ≤ d → repunit b d % 2 = 1
  | 0, hd => by omega
  | 1, _ => by
    simp [repunit]
  | d + 2, _ => by
    rw [repunit_succ b (d + 1)]
    have ih := repunit_mod_two_of_even hb (d := d + 1) (by omega)
    have hpow : b ^ (d + 1) % 2 = 0 := by
      rcases hb with ⟨k, rfl⟩
      rw [pow_succ, Nat.mul_mod]
      have hk : (k + k) % 2 = 0 := by omega
      simp only [hk, mul_zero, Nat.zero_mod]
    omega

private lemma repunit_mod_two_of_odd {b : ℕ} (hb : Odd b) (d : ℕ) :
    repunit b d % 2 = d % 2 := by
  induction d with
  | zero =>
    rw [repunit_zero]
  | succ d ih =>
    rw [repunit_succ b d]
    have hpow_odd : Odd (b ^ d) := by
      clear ih
      induction d with
      | zero =>
        rw [pow_zero]
        exact ⟨0, rfl⟩
      | succ m ihm =>
        rw [pow_succ]
        exact Nat.odd_mul.mpr ⟨ihm, hb⟩
    have hpow : b ^ d % 2 = 1 := Nat.odd_iff.mp hpow_odd
    omega

private lemma repunit_modEq_digits {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    repunit b d ≡ d [MOD (b - 1)] := by
  have hb1 : b ≡ 1 [MOD (b - 1)] := by
    show b % (b - 1) = 1 % (b - 1)
    conv_lhs => arg 1; rw [show b = 1 + (b - 1) by omega]
    exact Nat.add_mod_right 1 (b - 1)
  induction d with
  | zero =>
    simp only [repunit_zero, Nat.ModEq.rfl]
  | succ d ih =>
    rw [repunit_succ b d]
    have hpow : b ^ d ≡ 1 [MOD (b - 1)] := by
      simpa only [one_pow] using hb1.pow d
    exact ih.add hpow

private lemma canonical_goormaghtigh {N b₁ b₂ d₁ d₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₁₂ : b₁ < b₂) (hd₁ : 3 ≤ d₁) (hd₂ : 3 ≤ d₂)
    (e₁ : repunit b₁ d₁ = N) (e₂ : repunit b₂ d₂ = N) :
    3 ≤ d₂ ∧ d₂ < d₁ ∧ 31 ≤ N ∧
    (b₁ - 1) * N + 1 = b₁ ^ d₁ ∧
    (b₂ - 1) * N + 1 = b₂ ^ d₂ ∧
    (Even N → Odd b₁ ∧ Odd b₂ ∧ Even d₁ ∧ Even d₂) ∧
    (Odd N → (Odd b₁ → Odd d₁) ∧ (Odd b₂ → Odd d₂)) ∧
    N ≡ d₁ [MOD (b₁ - 1)] ∧
    N ≡ d₂ [MOD (b₂ - 1)] := by
  have hd₂₁ : d₂ < d₁ := by
    by_contra hle
    have h1 : repunit b₁ d₁ ≤ repunit b₁ d₂ := repunit_mono_digits b₁ (by omega)
    have h2 : repunit b₁ d₂ < repunit b₂ d₂ := repunit_strict_base hb₁₂ (by omega)
    omega
  have h31 : 31 ≤ N := by
    by_cases hb1_ge3 : 3 ≤ b₁
    · have h1 : repunit 3 4 ≤ repunit b₁ 4 := repunit_mono_base hb1_ge3 4
      have h2 : repunit b₁ 4 ≤ repunit b₁ d₁ := repunit_mono_digits b₁ (by omega)
      have h34 : repunit 3 4 = 40 := by norm_num [repunit]
      omega
    · have hb1_eq2 : b₁ = 2 := by omega
      subst hb1_eq2
      by_cases hd1_ge5 : 5 ≤ d₁
      · have h1 : repunit 2 5 ≤ repunit 2 d₁ := repunit_mono_digits 2 hd1_ge5
        have h25 : repunit 2 5 = 31 := by norm_num [repunit]
        omega
      · have hd1_eq4 : d₁ = 4 := by omega
        have hd2_eq3 : d₂ = 3 := by omega
        subst hd1_eq4
        subst hd2_eq3
        have h24 : repunit 2 4 = 15 := by norm_num [repunit]
        by_cases hb2_ge4 : 4 ≤ b₂
        · have h1 : repunit 4 3 ≤ repunit b₂ 3 := repunit_mono_base hb2_ge4 3
          have h43 : repunit 4 3 = 21 := by norm_num [repunit]
          omega
        · have hb2_eq3 : b₂ = 3 := by omega
          subst hb2_eq3
          have h33 : repunit 3 3 = 13 := by norm_num [repunit]
          omega
  have hgeom₁ : (b₁ - 1) * N + 1 = b₁ ^ d₁ := by
    rw [← e₁]
    exact repunit_geom (by omega) d₁
  have hgeom₂ : (b₂ - 1) * N + 1 = b₂ ^ d₂ := by
    rw [← e₂]
    exact repunit_geom (by omega) d₂
  have heven : Even N → Odd b₁ ∧ Odd b₂ ∧ Even d₁ ∧ Even d₂ := by
    intro hNe
    have hN0 : N % 2 = 0 := by rcases hNe with ⟨k, rfl⟩; omega
    have hb1o : Odd b₁ := by
      rcases Nat.even_or_odd b₁ with hbe | hbo
      · have hm := repunit_mod_two_of_even hbe (d := d₁) (by omega)
        rw [e₁] at hm
        omega
      · exact hbo
    have hb2o : Odd b₂ := by
      rcases Nat.even_or_odd b₂ with hbe | hbo
      · have hm := repunit_mod_two_of_even hbe (d := d₂) (by omega)
        rw [e₂] at hm
        omega
      · exact hbo
    have hd1e : Even d₁ := by
      have hm := repunit_mod_two_of_odd hb1o d₁
      rw [e₁] at hm
      exact ⟨d₁ / 2, by omega⟩
    have hd2e : Even d₂ := by
      have hm := repunit_mod_two_of_odd hb2o d₂
      rw [e₂] at hm
      exact ⟨d₂ / 2, by omega⟩
    exact ⟨hb1o, hb2o, hd1e, hd2e⟩
  have hodd : Odd N → (Odd b₁ → Odd d₁) ∧ (Odd b₂ → Odd d₂) := by
    intro hNo
    have hN1 : N % 2 = 1 := Nat.odd_iff.mp hNo
    refine ⟨fun hb1o => ?_, fun hb2o => ?_⟩
    · have hm := repunit_mod_two_of_odd hb1o d₁
      rw [e₁] at hm
      exact Nat.odd_iff.mpr (by omega)
    · have hm := repunit_mod_two_of_odd hb2o d₂
      rw [e₂] at hm
      exact Nat.odd_iff.mpr (by omega)
  have hmod₁ : N ≡ d₁ [MOD (b₁ - 1)] := by
    rw [← e₁]
    exact repunit_modEq_digits (by omega) d₁
  have hmod₂ : N ≡ d₂ [MOD (b₂ - 1)] := by
    rw [← e₂]
    exact repunit_modEq_digits (by omega) d₂
  exact ⟨hd₂, hd₂₁, h31, hgeom₁, hgeom₂, heven, hodd, hmod₁, hmod₂⟩

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R2.H1 := by
  intro N hN
  obtain ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, e₁, e₂⟩ := hN
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨b₁, b₂, d₁, d₂, hb₁, hlt,
      canonical_goormaghtigh hb₁ hlt hd₁ hd₂ e₁ e₂⟩
  · exact ⟨b₂, b₁, d₂, d₁, hb₂, hgt,
      canonical_goormaghtigh hb₂ hgt hd₂ hd₁ e₂ e₁⟩

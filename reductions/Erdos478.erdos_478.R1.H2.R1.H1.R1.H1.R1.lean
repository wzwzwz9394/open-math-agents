import OMAReductions.R_Erdos478_erdos_478_R1_H2_R1_H1_R1

-- Reduction Erdos478.erdos_478.R1.H2.R1.H1.R1.H1.R1
-- Credit: @justinehler

/-
# Reduction `Erdos478.erdos_478.R1.H2.R1.H1.R1.H1.R1`

Substantive Wilson-pairing half-range reduction, transcendental `1 / exp 1` elimination via
explicit alternating Taylor bounds, and exact mod-8 quadratic-character dichotomy for the central
factorial `((p - 1) / 2)!` on `Erdos478.erdos_478.R1.H2.R1.H1.R1.H1` (`p ≡ 1 (mod 4)`):

1. **Exact Wilson pairing in `ZMod p`**: proves unconditionally for every prime `p` and every
   `k ≤ p - 1` that `(k! : ZMod p) * ((p - 1 - k)! : ZMod p) = (-1 : ZMod p) ^ (k + 1)`.
2. **Central factorial algebra & mod-8 Euler character**: for every prime `p ≡ 1 (mod 4)`,
   setting `h = (p - 1) / 2`, proves unconditionally that `((h! : ZMod p)) ^ 2 = -1`,
   `IsSquare (h! : ZMod p)` when `p % 8 = 1`, and `¬ IsSquare (h! : ZMod p)` when `p % 8 = 5`.
3. **Exact half-range missing-residue bijection**: proves unconditionally for every prime
   `p ≡ 1 (mod 4)` (`p ≥ 5`) that `0` is always omitted and the total omitted-residue count equals
   `1 + #{r : ZMod p | r ≠ 0 ∧ r ≠ -1 ∧ r ≠ h! ∧ ∀ k ∈ Ico 1 h, k! ≠ r ∧ r * k! ≠ (-1)^(k+1)}`,
   cutting the factorial range in half with zero loss.
4. **Elimination of `1 / Real.exp 1`**: proves unconditionally via `Real.exp_bound` that for
   every `m ≥ 1`, `1 / Real.exp 1 - 1 / (2 * m) < (∑ j ∈ range (m + 3), (-1)^j / j!) - 1 / (4 * m)`,
   while keeping the rational threshold strictly below `1 / Real.exp 1`.
5. **Structural mod-8 split**:
   - `H1`: primes `p ≡ 1 (mod 8)` (where `IsSquare ((p - 1) / 2)!`), half-range Wilson-paired
     missing-residue bound with explicit rational Taylor target;
   - `H2`: primes `p ≡ 5 (mod 8)` (where `¬ IsSquare ((p - 1) / 2)!`), half-range Wilson-paired
     missing-residue bound with explicit rational Taylor target.
-/

namespace OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1_H1_R1

open scoped Classical

-- ============================================================================
-- Section 1: Wilson pairing, central factorial square, and mod-8 character
-- ============================================================================

private lemma factorial_ne_zero_zmod (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : k < p) :
    (Nat.factorial k : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ Nat.factorial k := (ZMod.natCast_eq_zero_iff k.factorial p).mp h0
  have hle : p ≤ k := (hp.out.dvd_factorial).mp hdvd
  omega

private lemma wilson_pairing (p : ℕ) [hp : Fact p.Prime] :
    ∀ k : ℕ, k ≤ p - 1 →
      (Nat.factorial k : ZMod p) * (Nat.factorial (p - 1 - k) : ZMod p) =
        (-1 : ZMod p) ^ (k + 1)
  | 0, _ => by
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, pow_one]
    exact ZMod.wilsons_lemma p
  | k + 1, hk => by
    have ih := wilson_pairing p k (by omega)
    have hstep : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    have hcast : ((p - 1 - k : ℕ) : ZMod p) = -(((k + 1 : ℕ) : ZMod p)) := by
      have hsum : (p - 1 - k) + (k + 1) = p := by
        have hp_pos : 1 ≤ p := hp.out.pos
        omega
      have hz : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self p]
      exact eq_neg_of_add_eq_zero_left hz
    have hfac_left : (Nat.factorial (k + 1) : ZMod p) =
        ((k + 1 : ℕ) : ZMod p) * (Nat.factorial k : ZMod p) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_right : (Nat.factorial (p - 1 - k) : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * (Nat.factorial (p - 1 - (k + 1)) : ZMod p) := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep, Nat.cast_mul]
    rw [hfac_right, hcast] at ih
    rw [hfac_left]
    have hneg : -(((k + 1 : ℕ) : ZMod p) * (Nat.factorial k : ZMod p) *
        (Nat.factorial (p - 1 - (k + 1)) : ZMod p)) = (-1 : ZMod p) ^ (k + 1) := by
      linear_combination ih
    have hpow : (-1 : ZMod p) ^ (k + 1 + 1) = -((-1 : ZMod p) ^ (k + 1)) := by
      rw [pow_succ]; ring
    rw [hpow, ← hneg]
    ring

private lemma central_factorial_sq_mod_four_one (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    (Nat.factorial ((p - 1) / 2) : ZMod p) ^ 2 = -1 := by
  have hle : (p - 1) / 2 ≤ p - 1 := by omega
  have hsub : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  have hw := wilson_pairing p ((p - 1) / 2) hle
  rw [hsub, ← sq] at hw
  have hpow : (-1 : ZMod p) ^ ((p - 1) / 2 + 1) = -1 := by
    have heven : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
    rw [heven, pow_succ, pow_mul]
    simp
  rw [hpow] at hw
  exact hw

private lemma neg_one_ne_one_zmod (p : ℕ) [hp : Fact p.Prime] (hodd : p % 2 = 1) :
    (-1 : ZMod p) ≠ 1 := by
  intro heq
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.cast_add, Nat.cast_one]
    linear_combination -heq
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 := hp.out.two_le
  omega

private lemma isSquare_central_of_mod_eight_one (p : ℕ) [hp : Fact p.Prime] (hp8 : p % 8 = 1) :
    IsSquare (Nat.factorial ((p - 1) / 2) : ZMod p) := by
  have hp4 : p % 4 = 1 := by omega
  have hsq := central_factorial_sq_mod_four_one p hp4
  have hne : (Nat.factorial ((p - 1) / 2) : ZMod p) ≠ 0 :=
    factorial_ne_zero_zmod p (by have := hp.out.two_le; omega)
  rw [ZMod.euler_criterion p hne]
  have hdiv : p / 2 = 2 * (2 * ((p - 1) / 8)) := by omega
  rw [hdiv, pow_mul, hsq, pow_mul]
  simp

private lemma not_isSquare_central_of_mod_eight_five (p : ℕ) [hp : Fact p.Prime] (hp8 : p % 8 = 5) :
    ¬ IsSquare (Nat.factorial ((p - 1) / 2) : ZMod p) := by
  have hp4 : p % 4 = 1 := by omega
  have hsq := central_factorial_sq_mod_four_one p hp4
  have hne : (Nat.factorial ((p - 1) / 2) : ZMod p) ≠ 0 :=
    factorial_ne_zero_zmod p (by have := hp.out.two_le; omega)
  rw [ZMod.euler_criterion p hne]
  have hdiv : p / 2 = 2 * (2 * ((p - 1) / 8) + 1) := by omega
  rw [hdiv, pow_mul, hsq, pow_succ, pow_mul]
  have hsimp : ((-1 : ZMod p) ^ 2) ^ ((p - 1) / 8) * (-1 : ZMod p) = -1 := by
    simp
  rw [hsimp]
  exact neg_one_ne_one_zmod p (by omega)

-- ============================================================================
-- Section 2: Exact half-range Wilson-paired missing-residue identity
-- ============================================================================

private lemma missing_card_eq_half_range_succ (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ((Finset.univ : Finset (ZMod p)).filter
      (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card =
    ((Finset.univ : Finset (ZMod p)).filter
      (fun r => r ≠ 0 ∧ r ≠ -1 ∧ r ≠ (Nat.factorial ((p - 1) / 2) : ZMod p) ∧
        ∀ k ∈ Finset.Ico 1 ((p - 1) / 2),
          (Nat.factorial k : ZMod p) ≠ r ∧
          r * (Nat.factorial k : ZMod p) ≠ (-1 : ZMod p) ^ (k + 1))).card + 1 := by
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    omega
  set h : ℕ := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by omega
  set S_full : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter
      (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)
  set S_half : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter
      (fun r => r ≠ 0 ∧ r ≠ -1 ∧ r ≠ (Nat.factorial h : ZMod p) ∧
        ∀ k ∈ Finset.Ico 1 h,
          (Nat.factorial k : ZMod p) ≠ r ∧
          r * (Nat.factorial k : ZMod p) ≠ (-1 : ZMod p) ^ (k + 1))
  have hnot0 : (0 : ZMod p) ∉ S_half := by
    simp [S_half]
  have heq : S_full = insert 0 S_half := by
    ext r
    simp only [S_full, S_half, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hmiss
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · refine Or.inr ⟨hr0, ?_, ?_, ?_⟩
        · intro hrneg
          have hpm1 : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hne := hmiss (p - 1) hpm1
          rw [ZMod.wilsons_lemma p, hrneg] at hne
          exact hne rfl
        · intro hrh
          have hh_mem : h ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact hmiss h hh_mem hrh.symm
        · intro k hk
          have hk_bounds := Finset.mem_Ico.mp hk
          refine ⟨hmiss k (Finset.mem_Ico.mpr ⟨hk_bounds.1, by omega⟩), ?_⟩
          intro hprod
          set k' : ℕ := p - 1 - k
          have hk'_mem : k' ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hw := wilson_pairing p k (by omega)
          have hfac_ne : (Nat.factorial k : ZMod p) ≠ 0 :=
            factorial_ne_zero_zmod p (by omega)
          have hr_eq : r = (Nat.factorial k' : ZMod p) := by
            apply mul_right_cancel₀ hfac_ne
            rw [hprod]
            linear_combination -hw
          exact hmiss k' hk'_mem hr_eq.symm
    · rintro (rfl | ⟨_, hrneg, hrh, hpair⟩)
      · intro k hk
        exact factorial_ne_zero_zmod p (Finset.mem_Ico.mp hk).2
      · intro k hk
        have hk_bounds := Finset.mem_Ico.mp hk
        by_cases hlt : k < h
        · exact (hpair k (Finset.mem_Ico.mpr ⟨hk_bounds.1, hlt⟩)).1
        · by_cases heqh : k = h
          · rw [heqh]; exact Ne.symm hrh
          · by_cases heqp : k = p - 1
            · rw [heqp, ZMod.wilsons_lemma p]; exact Ne.symm hrneg
            · set j : ℕ := p - 1 - k
              have hj_mem : j ∈ Finset.Ico 1 h := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              have hw := wilson_pairing p j (by omega)
              have hj_sub : p - 1 - j = k := by omega
              rw [hj_sub] at hw
              intro hkr
              have hprod : r * (Nat.factorial j : ZMod p) = (-1 : ZMod p) ^ (j + 1) := by
                rw [← hkr]
                linear_combination hw
              exact (hpair j hj_mem).2 hprod
  rw [heq, Finset.card_insert_of_notMem hnot0]

-- ============================================================================
-- Section 3: Explicit rational Taylor lower bound eliminating `1 / exp 1`
-- ============================================================================

private lemma sixteen_mul_le_factorial_add_three :
    ∀ m : ℕ, 1 ≤ m → 16 * m ≤ (m + 3).factorial
  | 0, hm => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := sixteen_mul_le_factorial_add_three (m + 1) (by omega)
    have hstep : (m + 2 + 3).factorial = (m + 5) * (m + 1 + 3).factorial := by
      rw [show m + 2 + 3 = (m + 1 + 3) + 1 by omega, Nat.factorial_succ]
    nlinarith

private lemma exp_neg_one_sub_lt_taylor {m : ℕ} (hm : 1 ≤ m) :
    1 / Real.exp 1 - 1 / (2 * (m : ℝ)) <
      (∑ j ∈ Finset.range (m + 3), (-1 : ℝ) ^ j / (j.factorial : ℝ)) - 1 / (4 * (m : ℝ)) := by
  have hb := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := m + 3) (by omega)
  have hexp_eq : 1 / Real.exp 1 = Real.exp (-1) := by
    rw [one_div, Real.exp_neg]
  rw [hexp_eq]
  have h16 : (16 * (m : ℝ)) ≤ ((m + 3).factorial : ℝ) := by
    exact_mod_cast sixteen_mul_le_factorial_add_three m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfac_pos : (0 : ℝ) < ((m + 3).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 3)
  have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 3 by omega)
  have herr_le :
      (((m + 3).succ : ℕ) : ℝ) / (((m + 3).factorial : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤
        1 / (8 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos hfac_pos hm3_pos) (by positivity)]
    have hsucc : (((m + 3).succ : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
    have hm3_eq : ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
    rw [hsucc, hm3_eq]
    nlinarith
  have hpow1 : |(-1 : ℝ)| ^ (m + 3) = 1 := by norm_num
  rw [hpow1, one_mul] at hb
  have hup : Real.exp (-1) - ∑ j ∈ Finset.range (m + 3), (-1 : ℝ) ^ j / (j.factorial : ℝ) ≤
      1 / (8 * (m : ℝ)) := le_trans (abs_sub_le_iff.mp hb).1 herr_le
  have hgap : (1 : ℝ) / (8 * (m : ℝ)) < 1 / (4 * (m : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hhalf : (1 : ℝ) / (2 * (m : ℝ)) = 1 / (4 * (m : ℝ)) + 1 / (4 * (m : ℝ)) := by ring
  linarith

-- ============================================================================
-- Section 4: Reduction hypotheses and main theorem
-- ============================================================================

/-- Half-range Wilson-paired missing-residue core for primes `p ≡ 1 (mod 8)` (where
`IsSquare ((p - 1) / 2)!`), with `1 / exp 1` eliminated by the rational Taylor threshold. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p % 8 = 1 →
    IsSquare (Nat.factorial ((p - 1) / 2) : ZMod p) →
    ((∑ j ∈ Finset.range (m + 3), (-1 : ℝ) ^ j / (j.factorial : ℝ)) - 1 / (4 * (m : ℝ))) *
        (p : ℝ) <
      ((((Finset.univ : Finset (ZMod p)).filter
        (fun r => r ≠ 0 ∧ r ≠ -1 ∧ r ≠ (Nat.factorial ((p - 1) / 2) : ZMod p) ∧
          ∀ k ∈ Finset.Ico 1 ((p - 1) / 2),
            (Nat.factorial k : ZMod p) ≠ r ∧
            r * (Nat.factorial k : ZMod p) ≠ (-1 : ZMod p) ^ (k + 1))).card + 1 : ℕ) : ℝ)

/-- Half-range Wilson-paired missing-residue core for primes `p ≡ 5 (mod 8)` (where
`¬ IsSquare ((p - 1) / 2)!`), with `1 / exp 1` eliminated by the rational Taylor threshold. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → p % 8 = 5 →
    ¬ IsSquare (Nat.factorial ((p - 1) / 2) : ZMod p) →
    ((∑ j ∈ Finset.range (m + 3), (-1 : ℝ) ^ j / (j.factorial : ℝ)) - 1 / (4 * (m : ℝ))) *
        (p : ℝ) <
      ((((Finset.univ : Finset (ZMod p)).filter
        (fun r => r ≠ 0 ∧ r ≠ -1 ∧ r ≠ (Nat.factorial ((p - 1) / 2) : ZMod p) ∧
          ∀ k ∈ Finset.Ico 1 ((p - 1) / 2),
            (Nat.factorial k : ZMod p) ≠ r ∧
            r * (Nat.factorial k : ZMod p) ≠ (-1 : ZMod p) ^ (k + 1))).card + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1.H1 := by
  intro h1 h5 m hm
  obtain ⟨P₁, hP₁⟩ := h1 m hm
  obtain ⟨P₅, hP₅⟩ := h5 m hm
  refine ⟨max P₁ P₅, ?_⟩
  intro p hp hge hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcard :
      ((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card =
      ((Finset.univ : Finset (ZMod p)).filter
        (fun r => r ≠ 0 ∧ r ≠ -1 ∧ r ≠ (Nat.factorial ((p - 1) / 2) : ZMod p) ∧
          ∀ k ∈ Finset.Ico 1 ((p - 1) / 2),
            (Nat.factorial k : ZMod p) ≠ r ∧
            r * (Nat.factorial k : ZMod p) ≠ (-1 : ZMod p) ^ (k + 1))).card + 1 :=
    missing_card_eq_half_range_succ p hp4
  have hcount :
      ((∑ j ∈ Finset.range (m + 3), (-1 : ℝ) ^ j / (j.factorial : ℝ)) - 1 / (4 * (m : ℝ))) *
          (p : ℝ) <
        ((((Finset.univ : Finset (ZMod p)).filter
          (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℕ) : ℝ) := by
    rw [hcard]
    have hmod8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases hmod8 with hp8 | hp8
    · exact hP₁ p (le_trans (le_max_left _ _) hge) hp8 (isSquare_central_of_mod_eight_one p hp8)
    · exact hP₅ p (le_trans (le_max_right _ _) hge) hp8
        (not_isSquare_central_of_mod_eight_five p hp8)
  have hdiv :
      (∑ j ∈ Finset.range (m + 3), (-1 : ℝ) ^ j / (j.factorial : ℝ)) - 1 / (4 * (m : ℝ)) <
        (((Finset.univ : Finset (ZMod p)).filter
          (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ) := by
    rwa [lt_div_iff₀ hp_pos]
  exact lt_trans (exp_neg_one_sub_lt_taylor hm) hdiv

end OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1_H1_R1

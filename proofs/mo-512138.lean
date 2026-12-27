import OMAStatements.S_mo_512138
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.GroupTheory.FreeGroup.Reduce

open OMA.S_mo_512138
open scoped Polynomial
open Polynomial Set Filter Topology MeasureTheory

private def mkSL2 (a b c d : ℝ) (h : a * d - b * c = 1) : SL2R :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

private def transSL (t : ℝ) : SL2R :=
  mkSL2 1 t 0 1 (by ring)

private lemma transSL_add (s t : ℝ) : transSL (s + t) = transSL s * transSL t := by
  apply Subtype.ext
  change !![(1 : ℝ), s + t; 0, 1] = !![(1 : ℝ), s; 0, 1] * !![(1 : ℝ), t; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma transSL_zero : transSL 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transSL, mkSL2]

private lemma transSL_pow (t : ℝ) (k : ℕ) : transSL t ^ k = transSL ((k : ℝ) * t) := by
  induction k with
  | zero => simp [transSL_zero]
  | succ n ih =>
    rw [pow_succ, ih]; push_cast
    rw [show ((n : ℝ) + 1) * t = (n : ℝ) * t + t by ring, transSL_add]

private lemma transSL_zpow (t : ℝ) (m : ℤ) : transSL t ^ m = transSL ((m : ℝ) * t) := by
  cases m with
  | ofNat k => simpa using transSL_pow t k
  | negSucc k =>
    rw [zpow_negSucc, transSL_pow]
    apply mul_left_cancel (a := transSL (((k + 1 : ℕ) : ℝ) * t))
    rw [mul_inv_cancel, ← transSL_add]
    have hz : ((k + 1 : ℕ) : ℝ) * t + ((Int.negSucc k : ℤ) : ℝ) * t = 0 := by push_cast; ring
    rw [hz, transSL_zero]

private lemma sl2_det (A : SL2R) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.2

private lemma mem_center_sl2_iff (A : SL2R) :
    A ∈ Subgroup.center SL2R ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    rw [Subgroup.mem_center_iff] at hA
    have h1 := hA (transSL 1)
    have h2 := hA (mkSL2 1 0 1 1 (by ring))
    have hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      have := congr_fun (congr_fun (congr_arg Subtype.val h1) 1) 1
      change (!![(1 : ℝ), 1; 0, 1] * (A : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 =
        ((A : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), 1; 0, 1]) 1 1 at this
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have had : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      have := congr_fun (congr_fun (congr_arg Subtype.val h1) 0) 1
      change (!![(1 : ℝ), 1; 0, 1] * (A : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
        ((A : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), 1; 0, 1]) 0 1 at this
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have hb : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      have := congr_fun (congr_fun (congr_arg Subtype.val h2) 0) 0
      change (!![(1 : ℝ), 0; 1, 1] * (A : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 =
        ((A : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), 0; 1, 1]) 0 0 at this
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have hdet := sl2_det A
    rw [hc, hb, ← had] at hdet
    have hsq : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with ha | ha
    · left
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, ← had]
    · right
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, ← had]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro g; ext i j; simp

private lemma mkPSL_eq_iff (A B : SL2R) :
    mkPSL A = mkPSL B ↔ A = B ∨ A = -B := by
  change QuotientGroup.mk A = QuotientGroup.mk B ↔ _
  rw [QuotientGroup.eq, mem_center_sl2_iff]
  constructor
  · rintro (h | h)
    · left; exact inv_mul_eq_one.mp h
    · right
      have hB : B = A * (-1) := by
        calc B = A * (A⁻¹ * B) := by group
          _ = A * (-1) := by rw [h]
      rw [hB]; ext i j; simp
  · rintro (rfl | rfl)
    · left; group
    · right
      apply mul_left_cancel (a := -B)
      rw [mul_inv_cancel_left]; ext i j; simp

private lemma mkPSL_eq_one_iff (A : SL2R) :
    mkPSL A = 1 ↔ A = 1 ∨ A = -1 := by
  simpa using mkPSL_eq_iff A 1

private lemma sl2ActBoundary_neg (A : SL2R) (p : Option ℝ) :
    sl2ActBoundary (-A) p = sl2ActBoundary A p := by
  cases p with
  | none =>
    simp only [sl2ActBoundary, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero]
    split_ifs with h
    · rfl
    · congr 1; exact neg_div_neg_eq _ _
  | some x =>
    dsimp only [sl2ActBoundary]
    have hden : ((-A : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
        ((-A : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        -((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) := by
      simp; ring
    have hnum : ((-A : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
        ((-A : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        -((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) := by
      simp; ring
    rw [hden, hnum]
    by_cases h : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0
    · simp [h]
    · rw [if_neg (neg_ne_zero.mpr h), if_neg h, neg_div_neg_eq]

private lemma sl2ActBoundary_eq_of_mkPSL {A B : SL2R} (h : mkPSL A = mkPSL B) (p : Option ℝ) :
    sl2ActBoundary A p = sl2ActBoundary B p := by
  rcases (mkPSL_eq_iff A B).mp h with rfl | rfl
  · rfl
  · exact sl2ActBoundary_neg B p

private lemma sl2ActBoundary_one (p : Option ℝ) : sl2ActBoundary 1 p = p := by
  cases p <;> simp [sl2ActBoundary]

private lemma sl2_row1_ne_zero (A : SL2R) {x : ℝ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ≠ 0 := by
  intro h0
  have hdet := sl2_det A
  have hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul, zero_add] at h
    rw [hc0, h] at hdet
    norm_num at hdet
  have : ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) := by ring
  rw [h, h0] at this
  linarith

private lemma sl2ActBoundary_mul (A B : SL2R) (p : Option ℝ) :
    sl2ActBoundary (A * B) p = sl2ActBoundary A (sl2ActBoundary B p) := by
  have entry : ∀ i j, ((A * B : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (A : Matrix (Fin 2) (Fin 2) ℝ) i 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
      (A : Matrix (Fin 2) (Fin 2) ℝ) i 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 j := by
    intro i j; simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  cases p with
  | none =>
    simp only [sl2ActBoundary, entry]
    by_cases hB : (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    · have hb00 : (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := by
        intro h0; have := sl2_det B; rw [hB, h0] at this; norm_num at this
      rw [if_pos hB, hB, mul_zero, add_zero, mul_zero, add_zero]
      dsimp only [sl2ActBoundary]
      by_cases hA : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
      · simp [hA]
      · rw [if_neg (mul_ne_zero hA hb00), if_neg hA, mul_div_mul_right _ _ hb00]
    · rw [if_neg hB]; dsimp only [sl2ActBoundary]
      have hden : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
          ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
           (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) /
          (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by field_simp
      by_cases hAB : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
      · have hd0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
            ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by rw [hden, hAB, zero_div]
        simp [hAB, hd0]
      · have hd0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
            ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
          exact hden ▸ div_ne_zero hAB hB
        simp only [hAB, hd0, ↓reduceIte]; congr 1; field_simp
  | some x =>
    simp only [sl2ActBoundary, entry]
    set u := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    set v := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    have hL1 : ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * x +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * u + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * v := by
      simp only [u, v]; ring
    have hL0 : ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * x +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
        (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * u + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * v := by
      simp only [u, v]; ring
    rw [hL1, hL0]
    by_cases hv : v = 0
    · have hu : u ≠ 0 := sl2_row1_ne_zero B hv
      rw [if_pos hv, hv, mul_zero, add_zero, mul_zero, add_zero]
      dsimp only [sl2ActBoundary]
      by_cases hA : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
      · simp [hA]
      · rw [if_neg (mul_ne_zero hA hu), if_neg hA, mul_div_mul_right _ _ hu]
    · rw [if_neg hv]; dsimp only [sl2ActBoundary]
      have hden : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (u / v) +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * u +
           (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * v) / v := by field_simp
      by_cases hAB : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * u +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * v = 0
      · have hd0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (u / v) +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by rw [hden, hAB, zero_div]
        simp [hAB, hd0]
      · have hd0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (u / v) +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
          exact hden ▸ div_ne_zero hAB hv
        simp only [hAB, hd0, ↓reduceIte]; congr 1; field_simp

private lemma isParabolic_conj {g : PSL2R} (hg : IsParabolic g) (h : PSL2R) :
    IsParabolic (h * g * h⁻¹) := by
  rcases hg with ⟨hne, A, rfl, htr⟩
  obtain ⟨B, hB⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) h
  change mkPSL B = h at hB; subst hB
  refine ⟨?_, B * A * B⁻¹, by simp [map_mul, map_inv], ?_⟩
  · intro h1
    apply hne
    calc mkPSL A = (mkPSL B)⁻¹ * (mkPSL B * mkPSL A * (mkPSL B)⁻¹) * mkPSL B := by group
      _ = 1 := by rw [h1]; group
  · have htr1 : Matrix.trace (((B * A * B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)) =
        Matrix.trace ((A : Matrix (Fin 2) (Fin 2) ℝ) *
          (((B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ))) := by
      change Matrix.trace ((B : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) *
        ((B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)) = _
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hinv : ((B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      by
      exact congr_arg Subtype.val (inv_mul_cancel B)
    rw [htr1, hinv, Matrix.mul_one]; exact htr

private lemma isParabolic_transSL {t : ℝ} (ht : t ≠ 0) :
    IsParabolic (mkPSL (transSL t)) := by
  refine ⟨?_, transSL t, rfl, ?_⟩
  · intro h1; rw [mkPSL_eq_one_iff] at h1; rcases h1 with h | h
    · have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1
      simp [transSL, mkSL2] at this
      exact ht this
    · have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
      simp [transSL, mkSL2] at this
      linarith
  · rw [Matrix.trace_fin_two]; change |(1 : ℝ) + 1| = 2; norm_num

private lemma parabolic_fix_none_eq_transSL {g : PSL2R} (hg : IsParabolic g)
    {A : SL2R} (hA : mkPSL A = g) (hfix : sl2ActBoundary A none = none) :
    ∃ t : ℝ, t ≠ 0 ∧ g = mkPSL (transSL (-t)) := by
  rcases hg with ⟨hne, A₀, hA₀, htr⟩
  have htrA : |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| = 2 := by
    rcases (mkPSL_eq_iff A A₀).mp (hA.trans hA₀.symm) with rfl | rfl
    · exact htr
    · simpa [Matrix.trace_neg] using htr
  have hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    simp only [sl2ActBoundary] at hfix
    split_ifs at hfix with h
    exact h
  have hdet := sl2_det A
  rw [hc, mul_zero, sub_zero] at hdet
  rw [Matrix.trace_fin_two] at htrA
  rcases abs_cases ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
    with ⟨ht1, _⟩ | ⟨ht1, _⟩
  · have ha : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by nlinarith
    have hd : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by nlinarith
    refine ⟨-(A : Matrix (Fin 2) (Fin 2) ℝ) 0 1, ?_, ?_⟩
    · intro hb
      apply hne
      rw [← hA, mkPSL_eq_one_iff]
      left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hd, hc]; linarith
    · rw [← hA, neg_neg]
      congr 1
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [transSL, mkSL2, ha, hd, hc]
  · have ha : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by nlinarith
    have hd : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := by nlinarith
    refine ⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 1, ?_, ?_⟩
    · intro hb
      apply hne
      rw [← hA, mkPSL_eq_one_iff]
      right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hd, hc, hb]
    · rw [← hA, mkPSL_eq_iff]
      right
      apply Subtype.ext; ext i j; rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp [transSL, mkSL2, ha, hd, hc]

private lemma parabolicFixedPoints_act_mem {Γ : Subgroup PSL2R} {A : SL2R}
    (hA : mkPSL A ∈ Γ) {x : Option ℝ} (hx : x ∈ parabolicFixedPoints Γ) :
    sl2ActBoundary A x ∈ parabolicFixedPoints Γ := by
  rcases hx with ⟨g, hgΓ, hgP, B, hB, hfix⟩
  refine ⟨mkPSL A * g * (mkPSL A)⁻¹, Γ.mul_mem (Γ.mul_mem hA hgΓ) (Γ.inv_mem hA),
    isParabolic_conj hgP (mkPSL A), A * B * A⁻¹, by simp [hB, map_mul, map_inv], ?_⟩
  rw [mul_assoc, sl2ActBoundary_mul, sl2ActBoundary_mul, ← sl2ActBoundary_mul A⁻¹ A,
    inv_mul_cancel, sl2ActBoundary_one, hfix]

private lemma parabolicFixedPoints_conj (Γ : Subgroup PSL2R) (C : SL2R) :
    sl2ActBoundary C '' parabolicFixedPoints Γ =
      parabolicFixedPoints (Γ.map (MulAut.conj (mkPSL C)).toMonoidHom) := by
  ext y
  constructor
  · rintro ⟨x, ⟨g, hgΓ, hgP, B, hB, hfix⟩, rfl⟩
    refine ⟨mkPSL C * g * (mkPSL C)⁻¹, ⟨g, hgΓ, rfl⟩, isParabolic_conj hgP (mkPSL C),
      C * B * C⁻¹, by simp [hB, map_mul, map_inv], ?_⟩
    rw [mul_assoc, sl2ActBoundary_mul, sl2ActBoundary_mul, ← sl2ActBoundary_mul C⁻¹ C,
      inv_mul_cancel, sl2ActBoundary_one, hfix]
  · rintro ⟨_, ⟨g, hgΓ, rfl⟩, hgP, D, hD, hfix⟩
    refine ⟨sl2ActBoundary C⁻¹ y, ?_, by
      rw [← sl2ActBoundary_mul, mul_inv_cancel, sl2ActBoundary_one]⟩
    have hgP0 : IsParabolic g := by
      simpa [mul_assoc] using isParabolic_conj hgP (mkPSL C)⁻¹
    obtain ⟨B, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) g
    refine ⟨mkPSL B, hgΓ, hgP0, B, rfl, ?_⟩
    have hD' : mkPSL D = mkPSL (C * B * C⁻¹) := by rw [map_mul, map_mul, map_inv]; exact hD
    have hfix' : sl2ActBoundary (C * B * C⁻¹) y = y := by
      rw [← sl2ActBoundary_eq_of_mkPSL hD']; exact hfix
    calc sl2ActBoundary B (sl2ActBoundary C⁻¹ y)
        = sl2ActBoundary C⁻¹ (sl2ActBoundary (C * B * C⁻¹) y) := by
            simp [← sl2ActBoundary_mul, mul_assoc]
      _ = sl2ActBoundary C⁻¹ y := by rw [hfix']

/-! ### Section 2: Polynomial cusps over `ℚ[X]` and translation rigidity -/

private noncomputable def actP : Fin 3 → ℚ[X] × ℚ[X] → ℚ[X] × ℚ[X]
  | 0, (p, q) => (-X * q, p)
  | 1, (p, q) => (p - 2 * q, p - q)
  | 2, (p, q) => (2 * p - (X + 4) * q, p - 2 * q)

private noncomputable def wordActP : List (Fin 3) → ℚ[X] × ℚ[X] → ℚ[X] × ℚ[X]
  | [], pq => pq
  | i :: ws, pq => actP i (wordActP ws pq)

private def IsRedFin3 : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | i :: j :: ws => i ≠ j ∧ IsRedFin3 (j :: ws)

private noncomputable def epsP : ℚ[X] := X + 2

private lemma epsP_dvd_iff_eval (p : ℚ[X]) : epsP ∣ p ↔ p.eval (-2) = 0 := by
  have heps : epsP = X - C (-2 : ℚ) := by unfold epsP; rw [map_neg, map_ofNat, sub_neg_eq_add]
  rw [heps, dvd_iff_isRoot, IsRoot]

/-- Four-state congruence invariant modulo `(X + 2)²`. -/
private def ModInv (pq : ℚ[X] × ℚ[X]) : Prop :=
  (¬ epsP ∣ pq.1 ∧ ∃ m : ℤ, epsP ^ 2 ∣ 2 * pq.2 - (m : ℚ[X]) * epsP * pq.1) ∨
  (¬ epsP ∣ pq.2 ∧ ∃ m : ℤ, epsP ^ 2 ∣ pq.1 - (m : ℚ[X]) * epsP * pq.2) ∨
  (¬ epsP ∣ pq.2 ∧ ∃ m : ℤ, epsP ^ 2 ∣ 2 * (pq.1 - pq.2) - (m : ℚ[X]) * epsP * pq.2) ∨
  (¬ epsP ∣ pq.2 ∧ ∃ m : ℤ, epsP ^ 2 ∣ pq.1 - 2 * pq.2 - (m : ℚ[X]) * epsP * pq.2)

private lemma eval_zero_of_epsP_sq {p : ℚ[X]} (h : epsP ^ 2 ∣ p) : p.eval (-2) = 0 :=
  (epsP_dvd_iff_eval p).mp (dvd_trans (dvd_pow_self epsP (by norm_num)) h)

private lemma epsP_sq_of_two_mul {p : ℚ[X]} (h : epsP ^ 2 ∣ 2 * p) : epsP ^ 2 ∣ p := by
  rcases h with ⟨k, hk⟩
  refine ⟨C (1 / 2 : ℚ) * k, ?_⟩
  have h2 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
    rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, ← map_mul]; norm_num
  calc p = C (1 / 2 : ℚ) * (2 * p) := by rw [← mul_assoc, h2, one_mul]
    _ = epsP ^ 2 * (C (1 / 2 : ℚ) * k) := by rw [hk]; ring

private lemma modInv_actP (i : Fin 3) {pq : ℚ[X] × ℚ[X]} (h : ModInv pq) :
    ModInv (actP i pq) := by
  rcases pq with ⟨p, q⟩
  dsimp only [ModInv] at h
  have hX : -X = (2 : ℚ[X]) - epsP := by unfold epsP; ring
  have hX4 : X + (4 : ℚ[X]) = 2 + epsP := by unfold epsP; ring
  fin_cases i
  · rcases h with ⟨hnp, m, k, hk⟩ | ⟨hnq, m, k, hk⟩ | ⟨hnq, m, k, hk⟩ | ⟨hnq, m, k, hk⟩
    · right; left; dsimp [actP]; refine ⟨hnp, m, epsP_sq_of_two_mul ?_⟩
      refine ⟨(2 - epsP) * k - (m : ℚ[X]) * p, ?_⟩; rw [hX]; linear_combination (2 - epsP) * hk
    · left; dsimp [actP]
      refine ⟨by rw [epsP_dvd_iff_eval] at hnq ⊢; simp [hnq], m, 2 * k + (m : ℚ[X]) * q, ?_⟩
      rw [hX]; linear_combination 2 * hk
    · right; right; right; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev; intro h0; apply hnq; linarith,
        -(m + 1), epsP_sq_of_two_mul ?_⟩
      refine ⟨-2 * k + ((m : ℚ[X]) + 1) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      rw [hX]; push_cast; linear_combination (-2 + ((m : ℚ[X]) + 1) * epsP) * hk
    · right; right; left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev; intro h0; apply hnq; linarith,
        -(m + 1), -2 * k + ((m : ℚ[X]) + 1) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      rw [hX]; push_cast; linear_combination (-2 + ((m : ℚ[X]) + 1) * epsP) * hk
  · rcases h with ⟨hnp, m, k, hk⟩ | ⟨hnq, m, k, hk⟩ | ⟨hnq, m, k, hk⟩ | ⟨hnq, m, k, hk⟩
    · right; right; left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnp ⊢; simp [epsP] at hev ⊢; intro h0; apply hnp; linarith,
        -m, epsP_sq_of_two_mul ?_⟩
      refine ⟨-2 * k - (m : ℚ[X]) * ((m : ℚ[X]) * p + epsP * k), ?_⟩
      push_cast; linear_combination (-2 - (m : ℚ[X]) * epsP) * hk
    · right; right; right; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev ⊢; intro h0; apply hnq; linarith,
        m, -k - (m : ℚ[X]) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      linear_combination (-1 - (m : ℚ[X]) * epsP) * hk
    · left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev ⊢; intro h0; apply hnq; linarith,
        -m, epsP_sq_of_two_mul ?_⟩
      refine ⟨2 * k + (m : ℚ[X]) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      push_cast; linear_combination (2 + (m : ℚ[X]) * epsP) * hk
    · right; left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev ⊢; intro h0; apply hnq; linarith,
        m, k - (m : ℚ[X]) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      linear_combination (1 - (m : ℚ[X]) * epsP) * hk
  · rcases h with ⟨hnp, m, k, hk⟩ | ⟨hnq, m, k, hk⟩ | ⟨hnq, m, k, hk⟩ | ⟨hnq, m, k, hk⟩
    · right; right; right; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnp ⊢; simp [epsP] at hev ⊢; intro h0; apply hnp; linarith,
        m, epsP_sq_of_two_mul ?_⟩
      refine ⟨2 * k + (2 * (m : ℚ[X]) - 1) * ((m : ℚ[X]) * p + epsP * k), ?_⟩
      rw [hX4]; linear_combination (2 + (2 * (m : ℚ[X]) - 1) * epsP) * hk
    · right; right; left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev ⊢; intro h0; apply hnq; linarith,
        1 - m, 2 * k - (1 - (m : ℚ[X])) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      rw [hX4]; push_cast; linear_combination (2 - (1 - (m : ℚ[X])) * epsP) * hk
    · right; left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev ⊢; intro h0; apply hnq; linarith,
        1 - m, epsP_sq_of_two_mul ?_⟩
      refine ⟨2 * k - (1 - (m : ℚ[X])) * ((m : ℚ[X]) * q + epsP * k), ?_⟩
      rw [hX4]; push_cast; linear_combination (2 - (1 - (m : ℚ[X])) * epsP) * hk
    · left; dsimp [actP]
      have hev := eval_zero_of_epsP_sq ⟨k, hk⟩
      refine ⟨by
          rw [epsP_dvd_iff_eval] at hnq ⊢; simp [epsP] at hev ⊢; intro h0; apply hnq; linarith,
        m, 2 * k - (m : ℚ[X]) * ((2 * (m : ℚ[X]) - 1) * q + 2 * epsP * k), ?_⟩
      rw [hX4]; linear_combination (2 - 2 * (m : ℚ[X]) * epsP) * hk

private lemma modInv_wordActP (w : List (Fin 3)) : ModInv (wordActP w (1, 0)) := by
  induction w with
  | nil =>
    left; dsimp [wordActP]
    exact ⟨by rw [epsP_dvd_iff_eval]; norm_num, 0, 0, by simp⟩
  | cons i ws ih => exact modInv_actP i ih

private def InTrap : Fin 3 → ℚ[X] × ℚ[X] → Prop
  | 0, (p, q) =>
      p ≠ 0 ∧ q ≠ 0 ∧
      ((p.natDegree = q.natDegree ∧ p.leadingCoeff / q.leadingCoeff < 0) ∨
       (p.natDegree = q.natDegree + 1 ∧ p.leadingCoeff / q.leadingCoeff < 0))
  | 1, (p, q) =>
      p ≠ 0 ∧ q ≠ 0 ∧ p.natDegree = q.natDegree ∧
      (p.leadingCoeff / q.leadingCoeff = 1 ∨
       (0 < p.leadingCoeff / q.leadingCoeff ∧ p.leadingCoeff / q.leadingCoeff < 2))
  | 2, (p, q) =>
      p ≠ 0 ∧ q ≠ 0 ∧
      ((p.natDegree = q.natDegree ∧ 2 < p.leadingCoeff / q.leadingCoeff) ∨
       (p.natDegree = q.natDegree + 1 ∧ 0 < p.leadingCoeff / q.leadingCoeff ∧
         p.leadingCoeff / q.leadingCoeff ≠ 1 / 2))

private lemma deg_lc_sub_same {p q : ℚ[X]} (_hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p.natDegree = q.natDegree) (c : ℚ) (hlc : p.leadingCoeff ≠ c * q.leadingCoeff) :
    p - C c * q ≠ 0 ∧ (p - C c * q).natDegree = q.natDegree ∧
      (p - C c * q).leadingCoeff = p.leadingCoeff - c * q.leadingCoeff := by
  have hcoeff : (p - C c * q).coeff q.natDegree = p.leadingCoeff - c * q.leadingCoeff := by
    rw [coeff_sub, coeff_C_mul, coeff_natDegree, ← hd, coeff_natDegree]
  have hne_c : (p - C c * q).coeff q.natDegree ≠ 0 := hcoeff ▸ sub_ne_zero.mpr hlc
  have hdeg : (p - C c * q).natDegree = q.natDegree := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hne_c)
    refine le_trans (natDegree_sub_le p (C c * q)) ?_
    simp [hd, natDegree_C_mul_le]
  have _ := hq
  exact ⟨fun h0 => hne_c (by simp [h0]), hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

private lemma deg_lc_sub_gt {p q : ℚ[X]} (hp : p ≠ 0) (_hq : q ≠ 0)
    (hd : q.natDegree < p.natDegree) (c : ℚ) :
    p - C c * q ≠ 0 ∧ (p - C c * q).natDegree = p.natDegree ∧
      (p - C c * q).leadingCoeff = p.leadingCoeff := by
  have hlt : (C c * q).natDegree < p.natDegree := lt_of_le_of_lt (natDegree_C_mul_le c q) hd
  have hdeg : (p - C c * q).natDegree = p.natDegree := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt)]
  have hlc : (p - C c * q).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff, hdeg, coeff_sub, coeff_eq_zero_of_natDegree_lt hlt, sub_zero,
      coeff_natDegree]
  exact ⟨fun h0 => leadingCoeff_ne_zero.mpr hp (by simpa [h0] using hlc.symm), hdeg, hlc⟩

private lemma deg_lc_neg_X_mul {q : ℚ[X]} (hq : q ≠ 0) :
    -X * q ≠ 0 ∧ (-X * q).natDegree = q.natDegree + 1 ∧
      (-X * q).leadingCoeff = -q.leadingCoeff := by
  have hX : (-X : ℚ[X]) ≠ 0 := neg_ne_zero.mpr X_ne_zero
  refine ⟨mul_ne_zero hX hq, ?_, ?_⟩
  · rw [natDegree_mul hX hq, natDegree_neg, natDegree_X, add_comm]
  · rw [leadingCoeff_mul, leadingCoeff_neg, leadingCoeff_X, neg_one_mul]

private lemma deg_X4 : (X + 4 : ℚ[X]) ≠ 0 ∧ (X + 4 : ℚ[X]).natDegree = 1 ∧
    (X + 4 : ℚ[X]).leadingCoeff = 1 := by
  have hd : (X + 4 : ℚ[X]).natDegree = 1 := by
    rw [show (4 : ℚ[X]) = C 4 from map_ofNat C 4]; rw [natDegree_X_add_C]
  exact ⟨fun h => by simp [h] at hd, hd, by rw [leadingCoeff, hd,
    show (4 : ℚ[X]) = C 4 from map_ofNat C 4, coeff_add, coeff_X_one, coeff_C_succ, add_zero]⟩

private lemma deg_lc_X4_mul {q : ℚ[X]} (hq : q ≠ 0) :
    (X + 4) * q ≠ 0 ∧ ((X + 4) * q).natDegree = q.natDegree + 1 ∧
      ((X + 4) * q).leadingCoeff = q.leadingCoeff := by
  obtain ⟨hX4, hd, hl⟩ := deg_X4
  exact ⟨mul_ne_zero hX4 hq, by rw [natDegree_mul hX4 hq, hd, add_comm],
    by rw [leadingCoeff_mul, hl, one_mul]⟩

private lemma deg_lc_act2_num_deg0 {p q : ℚ[X]} (_hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p.natDegree = q.natDegree) :
    2 * p - (X + 4) * q ≠ 0 ∧ (2 * p - (X + 4) * q).natDegree = q.natDegree + 1 ∧
      (2 * p - (X + 4) * q).leadingCoeff = -q.leadingCoeff := by
  obtain ⟨_, hd1, hl1⟩ := deg_lc_X4_mul hq
  have c2 : (2 : ℚ[X]) = C 2 := map_ofNat C 2
  have hlt : (2 * p).natDegree < ((X + 4) * q).natDegree := by
    rw [c2, natDegree_C_mul (by norm_num), hd, hd1]; omega
  have hdeg : (2 * p - (X + 4) * q).natDegree = q.natDegree + 1 := by
    rw [show 2 * p - (X + 4) * q = -((X + 4) * q) + 2 * p by ring,
      natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt), natDegree_neg, hd1]
  have hlc : (2 * p - (X + 4) * q).leadingCoeff = -q.leadingCoeff := by
    rw [leadingCoeff, hdeg, coeff_sub, coeff_eq_zero_of_natDegree_lt (hd1 ▸ hlt), zero_sub,
      ← hd1, coeff_natDegree, hl1]
  exact ⟨fun h0 => leadingCoeff_ne_zero.mpr hq (neg_eq_zero.mp (by simpa [h0] using hlc.symm)),
    hdeg, hlc⟩

private lemma deg_lc_act2_num_deg1 {p q : ℚ[X]} (_hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p.natDegree = q.natDegree + 1) (hne : p.leadingCoeff / q.leadingCoeff ≠ 1 / 2) :
    2 * p - (X + 4) * q ≠ 0 ∧ (2 * p - (X + 4) * q).natDegree = q.natDegree + 1 ∧
      (2 * p - (X + 4) * q).leadingCoeff = 2 * p.leadingCoeff - q.leadingCoeff := by
  have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hdiff : 2 * p.leadingCoeff - q.leadingCoeff ≠ 0 := by
    intro h0; apply hne; rw [div_eq_div_iff hql (by norm_num)]; linarith
  obtain ⟨_, hd1, hl1⟩ := deg_lc_X4_mul hq
  have c2 : (2 : ℚ[X]) = C 2 := map_ofNat C 2
  have h2d : (2 * p).natDegree = q.natDegree + 1 := by
    rw [c2, natDegree_C_mul (by norm_num), hd]
  have hcoeff : (2 * p - (X + 4) * q).coeff (q.natDegree + 1) =
      2 * p.leadingCoeff - q.leadingCoeff := by
    rw [coeff_sub, c2, coeff_C_mul, ← hd, coeff_natDegree, hd, ← hd1, coeff_natDegree, hl1]
  have hdeg : (2 * p - (X + 4) * q).natDegree = q.natDegree + 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (hcoeff ▸ hdiff))
    refine le_trans (natDegree_sub_le _ _) ?_; rw [h2d, hd1, max_self]
  exact ⟨fun h0 => hdiff (by simpa [h0] using hcoeff.symm), hdeg, by rw [leadingCoeff, hdeg,
    hcoeff]⟩

private lemma inTrap_step {i j : Fin 3} (hij : i ≠ j) {pq : ℚ[X] × ℚ[X]}
    (h : InTrap j pq) : InTrap i (actP i pq) := by
  rcases pq with ⟨p, q⟩
  have c2 : (2 : ℚ[X]) = C 2 := map_ofNat C 2
  have step1_deg0 : ∀ (hp : p ≠ 0) (hq : q ≠ 0) (hd : p.natDegree = q.natDegree),
      p.leadingCoeff / q.leadingCoeff ≠ 1 → p.leadingCoeff / q.leadingCoeff ≠ 2 →
      (p.leadingCoeff / q.leadingCoeff < 0 ∨ 2 < p.leadingCoeff / q.leadingCoeff) →
      InTrap 1 (actP 1 (p, q)) := by
    intro hp hq hd hne1 hne2 hout
    have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have h1 : p.leadingCoeff ≠ 1 * q.leadingCoeff := by
      intro he; apply hne1; rw [div_eq_iff hql]; linarith
    have h2 : p.leadingCoeff ≠ 2 * q.leadingCoeff := by
      intro he; apply hne2; rw [div_eq_iff hql]; linarith
    obtain ⟨hn, hdn, hln⟩ := deg_lc_sub_same hp hq hd 2 h2
    obtain ⟨hm, hdm, hlm⟩ := deg_lc_sub_same hp hq hd 1 h1
    rw [← c2] at hn hdn hln
    simp only [map_one, one_mul] at hm hdm hlm
    refine ⟨hn, hm, hdn.trans hdm.symm, Or.inr ?_⟩
    rw [hln, hlm]
    set r := p.leadingCoeff / q.leadingCoeff
    have hp_eq : p.leadingCoeff = r * q.leadingCoeff := (div_mul_cancel₀ _ hql).symm
    have hrat : (p.leadingCoeff - 2 * q.leadingCoeff) / (p.leadingCoeff - q.leadingCoeff) =
        (r - 2) / (r - 1) := by
      rw [hp_eq]
      have : r * q.leadingCoeff - 2 * q.leadingCoeff = (r - 2) * q.leadingCoeff := by ring
      have h' : r * q.leadingCoeff - q.leadingCoeff = (r - 1) * q.leadingCoeff := by ring
      rw [this, h', mul_div_mul_right _ _ hql]
    rw [hrat]
    rcases hout with hr | hr
    · have hr1 : r - 1 < 0 := by linarith
      constructor
      · rw [show (r - 2) / (r - 1) = (2 - r) / (1 - r) by rw [← neg_div_neg_eq]; ring];
        exact div_pos (by linarith) (by linarith)
      · rw [show (r - 2) / (r - 1) = (2 - r) / (1 - r) by (rw [← neg_div_neg_eq]; ring),
          div_lt_iff₀ (by linarith)]; linarith
    · have hr1 : 0 < r - 1 := by linarith
      constructor
      · exact div_pos (by linarith) hr1
      · rw [div_lt_iff₀ hr1]; linarith
  have step1_deg1 : ∀ (hp : p ≠ 0) (hq : q ≠ 0) (hd : p.natDegree = q.natDegree + 1),
      InTrap 1 (actP 1 (p, q)) := by
    intro hp hq hd
    have hlt : q.natDegree < p.natDegree := by omega
    obtain ⟨hn, hdn, hln⟩ := deg_lc_sub_gt hp hq hlt 2
    obtain ⟨hm, hdm, hlm⟩ := deg_lc_sub_gt hp hq hlt 1
    rw [← c2] at hn hdn hln; simp only [map_one, one_mul] at hm hdm hlm
    refine ⟨hn, hm, hdn.trans hdm.symm, Or.inl ?_⟩
    rw [hln, hlm, div_self (leadingCoeff_ne_zero.mpr hp)]
  fin_cases j <;> fin_cases i
  · exact (hij rfl).elim
  · -- 0 -> 1
    rcases h with ⟨hp, hq, ⟨hd, hr⟩ | ⟨hd, _⟩⟩
    · exact step1_deg0 hp hq hd (by linarith) (by linarith) (Or.inl hr)
    · exact step1_deg1 hp hq hd
  · -- 0 -> 2
    rcases h with ⟨hp, hq, ⟨hd, hr⟩ | ⟨hd, hr⟩⟩
    · have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
      have h2 : p.leadingCoeff ≠ 2 * q.leadingCoeff := by
        intro he;
          have : p.leadingCoeff / q.leadingCoeff = 2 := by rw [he, mul_div_cancel_right₀ _ hql]
        linarith
      obtain ⟨hn, hdn, hln⟩ := deg_lc_act2_num_deg0 hp hq hd
      obtain ⟨hm, hdm, hlm⟩ := deg_lc_sub_same hp hq hd 2 h2
      rw [← c2] at hm hdm hlm
      refine ⟨hn, hm, Or.inr ⟨by omega, ?_, ?_⟩⟩
      · rw [hln, hlm]
        set r := p.leadingCoeff / q.leadingCoeff
        have hp_eq : p.leadingCoeff = r * q.leadingCoeff := (div_mul_cancel₀ _ hql).symm

        have h2r : 0 < 2 - r := by linarith
        have heq : -q.leadingCoeff / (p.leadingCoeff - 2 * q.leadingCoeff) = 1 / (2 - r) := by
          have hsub : r * q.leadingCoeff - 2 * q.leadingCoeff ≠ 0 := hp_eq ▸ sub_ne_zero.mpr h2
          rw [hp_eq, div_eq_div_iff hsub (by linarith)]; ring
        rw [heq]; exact div_pos one_pos h2r
      · rw [hln, hlm]
        set r := p.leadingCoeff / q.leadingCoeff
        have hp_eq : p.leadingCoeff = r * q.leadingCoeff := (div_mul_cancel₀ _ hql).symm
        have h2r : 2 - r ≠ 0 := by linarith
        have heq : -q.leadingCoeff / (p.leadingCoeff - 2 * q.leadingCoeff) = 1 / (2 - r) := by
          have hsub : r * q.leadingCoeff - 2 * q.leadingCoeff ≠ 0 := hp_eq ▸ sub_ne_zero.mpr h2
          rw [hp_eq, div_eq_div_iff hsub (by linarith)]; ring
        rw [heq]; intro hhalf
        rw [div_eq_div_iff h2r (by norm_num)] at hhalf; linarith
    · obtain ⟨hn, hdn, hln⟩ := deg_lc_act2_num_deg1 hp hq hd (by linarith)
      obtain ⟨hm, hdm, hlm⟩ := deg_lc_sub_gt hp hq (by omega) 2
      rw [← c2] at hm hdm hlm
      refine ⟨hn, hm, Or.inl ⟨by omega, ?_⟩⟩
      rw [hln, hlm]
      have hpl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
      have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
      have heq : (2 * p.leadingCoeff - q.leadingCoeff) / p.leadingCoeff =
          2 - (p.leadingCoeff / q.leadingCoeff)⁻¹ := by
        rw [inv_div, sub_div, mul_div_cancel_right₀ _ hpl]
      rw [heq]
      have hinv : (p.leadingCoeff / q.leadingCoeff)⁻¹ < 0 := inv_lt_zero.mpr hr
      linarith
  · -- 1 -> 0
    rcases h with ⟨hp, hq, hd, h1 | ⟨h0, _⟩⟩
    · have hpos : 0 < p.leadingCoeff / q.leadingCoeff := by linarith
      obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
      refine ⟨hn, hp, Or.inr ⟨by omega, ?_⟩⟩
      rw [hln, neg_div, neg_lt_zero]
      simpa [inv_div] using inv_pos.mpr hpos
    · obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
      refine ⟨hn, hp, Or.inr ⟨by omega, ?_⟩⟩
      rw [hln, neg_div, neg_lt_zero]
      simpa [inv_div] using inv_pos.mpr h0
  · exact (hij rfl).elim
  · -- 1 -> 2
    rcases h with ⟨hp, hq, hd, hr_cases⟩
    have hr_bounds : 0 < p.leadingCoeff / q.leadingCoeff ∧ p.leadingCoeff / q.leadingCoeff < 2 :=
      by
      rcases hr_cases with h1 | hb
      · exact ⟨by linarith, by linarith⟩
      · exact hb
    rcases hr_bounds with ⟨hr0, hr2⟩
    have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have h2 : p.leadingCoeff ≠ 2 * q.leadingCoeff := by
      intro he;
        have : p.leadingCoeff / q.leadingCoeff = 2 := by rw [he, mul_div_cancel_right₀ _ hql]
      linarith
    obtain ⟨hn, hdn, hln⟩ := deg_lc_act2_num_deg0 hp hq hd
    obtain ⟨hm, hdm, hlm⟩ := deg_lc_sub_same hp hq hd 2 h2
    rw [← c2] at hm hdm hlm
    set r := p.leadingCoeff / q.leadingCoeff
    have hp_eq : p.leadingCoeff = r * q.leadingCoeff := (div_mul_cancel₀ _ hql).symm
    have h2r : 0 < 2 - r := by linarith
    have heq : -q.leadingCoeff / (p.leadingCoeff - 2 * q.leadingCoeff) = 1 / (2 - r) := by
      have hsub : r * q.leadingCoeff - 2 * q.leadingCoeff ≠ 0 := hp_eq ▸ sub_ne_zero.mpr h2
      rw [hp_eq, div_eq_div_iff hsub (ne_of_gt h2r)]; ring
    refine ⟨hn, hm, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · rw [hln, hlm, heq]; exact div_pos one_pos h2r
    · rw [hln, hlm, heq]; intro hh
      rw [div_eq_div_iff (ne_of_gt h2r) (by norm_num)] at hh; linarith
  · -- 2 -> 0
    rcases h with ⟨hp, hq, ⟨hd, hr⟩ | ⟨hd, hr, _⟩⟩
    · obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
      refine ⟨hn, hp, Or.inr ⟨by omega, ?_⟩⟩
      rw [hln, neg_div, neg_lt_zero]
      simpa [inv_div] using inv_pos.mpr (by linarith : 0 < p.leadingCoeff / q.leadingCoeff)
    · obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
      refine ⟨hn, hp, Or.inl ⟨by omega, ?_⟩⟩
      rw [hln, neg_div, neg_lt_zero]
      simpa [inv_div] using inv_pos.mpr hr
  · -- 2 -> 1
    rcases h with ⟨hp, hq, ⟨hd, hr⟩ | ⟨hd, _, _⟩⟩
    · exact step1_deg0 hp hq hd (by linarith) (by linarith) (Or.inr hr)
    · exact step1_deg1 hp hq hd
  · exact (hij rfl).elim

/-- Full automaton state of `wordActP w (1, 0)` for every reduced word `w`. -/
private def IsPWord : List (Fin 3) → Prop :=
  fun w => (∃ k : ℕ, w = ((List.replicate k ([0, 1, 2] : List (Fin 3))).flatten)) ∨
           (∃ k : ℕ, w = ((List.replicate k ([2, 1, 0] : List (Fin 3))).flatten))

private lemma projEq_refl (pq : ℚ[X] × ℚ[X]) : pq.1 * pq.2 = pq.1 * pq.2 := rfl

private def ProjEq (a b : ℚ[X] × ℚ[X]) : Prop := a.1 * b.2 = b.1 * a.2

private lemma actP_projEq (i : Fin 3) {a b : ℚ[X] × ℚ[X]} (ha : a.1 ≠ 0 ∨ a.2 ≠ 0)
    (hb : b.1 ≠ 0 ∨ b.2 ≠ 0) (h : ProjEq a b) : ProjEq (actP i a) (actP i b) := by
  have _ := ha; have _ := hb
  rcases a with ⟨p₁, q₁⟩; rcases b with ⟨p₂, q₂⟩
  dsimp [ProjEq] at h
  fin_cases i <;> dsimp [actP, ProjEq]
  · linear_combination X * h
  · linear_combination h
  · linear_combination X * h

private lemma actP_ne_zero (i : Fin 3) {pq : ℚ[X] × ℚ[X]} (h : pq.1 ≠ 0 ∨ pq.2 ≠ 0) :
    (actP i pq).1 ≠ 0 ∨ (actP i pq).2 ≠ 0 := by
  rcases pq with ⟨p, q⟩
  fin_cases i <;> dsimp [actP]
  · rcases h with hp | hq
    · exact Or.inr hp
    · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr X_ne_zero) hq)
  · by_cases h1 : p - q = 0
    · left
      intro h2
      have hq0 : q = 0 := by
        have : (p - q) - (p - 2 * q) = q := by ring
        rw [h1, h2, sub_zero] at this; exact this.symm
      have hp0 : p = 0 := by rw [hq0, sub_zero] at h1; exact h1
      exact h.elim (fun f => f hp0) (fun f => f hq0)
    · exact Or.inr h1
  · by_cases h1 : p - 2 * q = 0
    · left
      have hp : p = 2 * q := sub_eq_zero.mp h1
      have hq : q ≠ 0 := by
        intro hq0; rw [hq0, mul_zero] at hp
        exact h.elim (fun f => f hp) (fun f => f hq0)
      have : 2 * p - (X + 4) * q = -X * q := by rw [hp]; ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr X_ne_zero) hq
    · exact Or.inr h1

/-- Exact state classification for all reduced words acting on `(1, 0)`. -/
private lemma wordActP_classify : ∀ (w : List (Fin 3)), IsRedFin3 w →
    let pq := wordActP w (1, 0)
    (pq.1 ≠ 0 ∧ pq.2 = 0 ∧ IsPWord w) ∨
    (pq.1 = 0 ∧ pq.2 ≠ 0 ∧ (w.head? = some 0 ∨ w.head? = some 1) ∧
      ((w.head? = some 0 ∧ ∃ u, w = 0 :: u ∧ IsPWord u) ∨
       (w.head? = some 1 ∧ ∃ u, w = 1 :: 2 :: u ∧ IsPWord u))) ∨
    (pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 = 2 * pq.2 ∧
      ((w.head? = some 2 ∧ ∃ u, w = 2 :: u ∧ IsPWord u) ∨
       (w.head? = some 1 ∧ ∃ u, w = 1 :: 0 :: u ∧ IsPWord u))) ∨
    (pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ 2 * pq.1 = (X + 4) * pq.2 ∧ w.head? = some 2) ∨
    (∃ j : Fin 3, w.head? = some j ∧ InTrap j pq)
  | [], _ => Or.inl ⟨one_ne_zero, rfl, Or.inl ⟨0, rfl⟩⟩
  | i :: ws, hred => by
    have hred_ws : IsRedFin3 ws := by
      cases ws with
      | nil => trivial
      | cons j rest => exact hred.2
    have hne_head : ∀ j, ws.head? = some j → i ≠ j := by
      intro j hj
      cases ws with
      | nil => simp at hj
      | cons k rest => simp at hj; subst hj; exact hred.1
    have ih := wordActP_classify ws hred_ws
    dsimp only at ih ⊢
    rcases h_pq : wordActP ws (1, 0) with ⟨p, q⟩
    rw [h_pq] at ih; dsimp only at ih
    have hact : ∀ k, wordActP (k :: ws) (1, 0) = actP k (p, q) := fun k => by simp [wordActP, h_pq]
    obtain ⟨hX4_ne, hX4d, hX4_lc⟩ := deg_X4
    rcases ih with ⟨hp, hq, hpw⟩ | ⟨hp, hq, _, h0 | h1⟩ | ⟨hp, hq, hp2, h2 | h1⟩ |
        ⟨hp, hq, hph, hh⟩ | ⟨j, hj, htr⟩
    · -- S_inf: q = 0, p ≠ 0
      simp only [hact]; fin_cases i <;> dsimp only [actP]
      · right; left
        exact ⟨by rw [hq, mul_zero], hp, Or.inl rfl, Or.inl ⟨rfl, ws, rfl, hpw⟩⟩
      · right; right; right; right
        refine ⟨1, rfl, ?_⟩
        simp only [hq, mul_zero, sub_zero]
        exact ⟨hp, hp, rfl, Or.inl (div_self (leadingCoeff_ne_zero.mpr hp))⟩
      · right; right; left
        refine ⟨?_, by rw [hq, mul_zero, sub_zero]; exact hp, by (rw [hq]; ring),
          Or.inl ⟨rfl, ws, rfl, hpw⟩⟩
        rw [hq, mul_zero, sub_zero]; exact mul_ne_zero two_ne_zero hp
    · -- S_0 with head 0
      have hi0 : i ≠ 0 := hne_head 0 h0.1
      rcases h0.2 with ⟨u, rfl, hpu⟩
      simp only [hact]; fin_cases i <;> dsimp only [actP]
      · exact (hi0 rfl).elim
      · right; right; left
        have hq' : -q ≠ 0 := neg_ne_zero.mpr hq
        refine ⟨?_, by rw [hp, zero_sub]; exact hq', ?_, Or.inr ⟨rfl, u, rfl, hpu⟩⟩
        · rw [hp, zero_sub, neg_ne_zero]; exact mul_ne_zero two_ne_zero hq
        · rw [hp]; ring
      · right; right; right; left
        have h2q : -(2 * q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hq)
        refine ⟨?_, ?_, ?_, rfl⟩
        · rw [hp, mul_zero, zero_sub, neg_ne_zero]; exact mul_ne_zero hX4_ne hq
        · rw [hp, zero_sub]; exact h2q
        · rw [hp]; ring
    · -- S_0 with head 1 (ws = 1 :: 2 :: u)
      have hi1 : i ≠ 1 := hne_head 1 h1.1
      rcases h1.2 with ⟨u, rfl, hpu⟩
      simp only [hact]; fin_cases i <;> dsimp only [actP]
      · left
        refine ⟨mul_ne_zero (neg_ne_zero.mpr X_ne_zero) hq, hp, ?_⟩
        rcases hpu with ⟨k, rfl⟩ | ⟨k, hk⟩
        · exact Or.inl ⟨k + 1, by simp [List.replicate_succ]⟩
        · cases k with
          | zero => simp at hk; subst hk; exact Or.inl ⟨1, rfl⟩
          | succ m =>
            exfalso
            simp [List.replicate_succ] at hk
            subst hk
            exact hred_ws.2.1 rfl
      · exact (hi1 rfl).elim
      · right; right; right; left
        refine ⟨?_, ?_, ?_, rfl⟩
        · rw [hp, mul_zero, zero_sub, neg_ne_zero]; exact mul_ne_zero hX4_ne hq
        · rw [hp, zero_sub, neg_ne_zero]; exact mul_ne_zero two_ne_zero hq
        · rw [hp]; ring
    · -- S_2 with head 2 (ws = 2 :: u)
      have hi2 : i ≠ 2 := hne_head 2 h2.1
      rcases h2.2 with ⟨u, rfl, hpu⟩
      simp only [hact]; fin_cases i <;> dsimp only [actP]
      · right; right; right; right
        refine ⟨0, rfl, ?_⟩
        obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
        have hpd : p.natDegree = q.natDegree := by
          rw [hp2]; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2];
            exact natDegree_C_mul (by norm_num)
        have hpl : p.leadingCoeff = 2 * q.leadingCoeff := by
          rw [hp2]; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, leadingCoeff_mul, leadingCoeff_C]
        refine ⟨by exact hn, by exact hp, Or.inr ⟨by omega, ?_⟩⟩
        rw [hln, hpl]
        have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
        have : -q.leadingCoeff / (2 * q.leadingCoeff) = -(1 / 2 : ℚ) := by
          rw [div_eq_iff (mul_ne_zero two_ne_zero hql)]; ring
        rw [this]; norm_num
      · right; left
        exact ⟨by rw [hp2, sub_self],
          by rw [hp2, show 2 * q - q = q by ring]; exact hq,
          Or.inr rfl, Or.inr ⟨rfl, u, rfl, hpu⟩⟩
      · exact (hi2 rfl).elim
    · -- S_2 with head 1 (ws = 1 :: 0 :: u)
      have hi1 : i ≠ 1 := hne_head 1 h1.1
      rcases h1.2 with ⟨u, rfl, hpu⟩
      simp only [hact]; fin_cases i <;> dsimp only [actP]
      · right; right; right; right
        refine ⟨0, rfl, ?_⟩
        obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
        have hpd : p.natDegree = q.natDegree := by
          rw [hp2]; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2];
            exact natDegree_C_mul (by norm_num)
        have hpl : p.leadingCoeff = 2 * q.leadingCoeff := by
          rw [hp2]; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, leadingCoeff_mul, leadingCoeff_C]
        refine ⟨by exact hn, by exact hp, Or.inr ⟨by omega, ?_⟩⟩
        rw [hln, hpl]
        have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
        have : -q.leadingCoeff / (2 * q.leadingCoeff) = -(1 / 2 : ℚ) := by
          rw [div_eq_iff (mul_ne_zero two_ne_zero hql)]; ring
        rw [this]; norm_num
      · exact (hi1 rfl).elim
      · left
        refine ⟨?_, by rw [hp2, sub_self], ?_⟩
        · rw [hp2]
          have : 2 * (2 * q) - (X + 4) * q = -X * q := by ring
          rw [this]; exact mul_ne_zero (neg_ne_zero.mpr X_ne_zero) hq
        · rcases hpu with ⟨k, hk⟩ | ⟨k, rfl⟩
          · cases k with
            | zero => simp at hk; subst hk; exact Or.inr ⟨1, rfl⟩
            | succ m =>
              exfalso; simp [List.replicate_succ] at hk; subst hk
              exact hred_ws.2.1 rfl
          · exact Or.inr ⟨k + 1, by simp [List.replicate_succ]⟩
    · -- S_half: 2 * p = (X + 4) * q, head = 2
      have hi2 : i ≠ 2 := hne_head 2 hh
      have hp_eq : p = C (1 / 2 : ℚ) * ((X + 4) * q) := by
        calc p = C (1 / 2 : ℚ) * (2 * p) := by
              rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, ← mul_assoc, ← map_mul,
                show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, one_mul]
          _ = C (1 / 2 : ℚ) * ((X + 4) * q) := by rw [hph]
      have hpd : p.natDegree = q.natDegree + 1 := by
        rw [hp_eq, natDegree_C_mul (by norm_num), natDegree_mul hX4_ne hq, hX4d, add_comm]
      have hpl : p.leadingCoeff = (1 / 2 : ℚ) * q.leadingCoeff := by
        rw [hp_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, hX4_lc, one_mul]
      have hql : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
      simp only [hact]; fin_cases i <;> dsimp only [actP]
      · right; right; right; right
        refine ⟨0, rfl, ?_⟩
        obtain ⟨hn, hdn, hln⟩ := deg_lc_neg_X_mul hq
        refine ⟨by exact hn, by exact hp, Or.inl ⟨by omega, ?_⟩⟩
        rw [hln, hpl]
        have : -q.leadingCoeff / (1 / 2 * q.leadingCoeff) = (-2 : ℚ) := by
          rw [div_eq_iff (mul_ne_zero (by norm_num) hql)]; ring
        rw [this]; norm_num
      · right; right; right; right
        refine ⟨1, rfl, ?_⟩
        obtain ⟨hn, hdn, hln⟩ := deg_lc_sub_gt hp hq (by omega) 2
        obtain ⟨hm, hdm, hlm⟩ := deg_lc_sub_gt hp hq (by omega) 1
        have c2 : (2 : ℚ[X]) = C 2 := map_ofNat C 2
        rw [← c2] at hn hdn hln; simp only [map_one, one_mul] at hm hdm hlm
        refine ⟨hn, hm, hdn.trans hdm.symm, Or.inl ?_⟩
        rw [hln, hlm, div_self (leadingCoeff_ne_zero.mpr hp)]
      · exact (hi2 rfl).elim
    · -- InTrap j pq
      right; right; right; right
      rw [hact]; exact ⟨i, rfl, inTrap_step (hne_head j hj) htr⟩

private lemma wordActP_deg_zero_or_one (w : List (Fin 3)) (hw : IsRedFin3 w) :
    let pq := wordActP w (1, 0)
    (pq.1 ≠ 0 ∨ pq.2 ≠ 0) ∧
    (pq.1 ≠ 0 → pq.2 ≠ 0 →
      pq.1.natDegree = pq.2.natDegree ∨ pq.1.natDegree = pq.2.natDegree + 1) := by
  have h := wordActP_classify w hw
  dsimp only at h ⊢
  set pq := wordActP w (1, 0)
  rcases h with ⟨hp, hq, _⟩ | ⟨hp, hq, _⟩ | ⟨hp, hq, hp2, _⟩ | ⟨hp, hq, hph, _⟩ | ⟨j, _, htr⟩
  · exact ⟨Or.inl hp, fun _ h => (h hq).elim⟩
  · exact ⟨Or.inr hq, fun h _ => (h hp).elim⟩
  · refine ⟨Or.inl hp, fun _ _ => Or.inl ?_⟩
    rw [hp2]; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2]; exact natDegree_C_mul (by norm_num)
  · refine ⟨Or.inl hp, fun _ _ => Or.inr ?_⟩
    have hX4d : (X + 4 : ℚ[X]).natDegree = 1 := by
      exact deg_X4.2.1
    have hX4_ne : (X + 4 : ℚ[X]) ≠ 0 := fun h => by simp [h] at hX4d
    have h2d : (2 * pq.1).natDegree = pq.1.natDegree := by
      rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2]; exact natDegree_C_mul (by norm_num)
    rw [← h2d, hph, natDegree_mul hX4_ne hq, hX4d, add_comm]
  · fin_cases j
    · rcases htr with ⟨hp, _, ⟨hd, _⟩ | ⟨hd, _⟩⟩
      · exact ⟨Or.inl hp, fun _ _ => Or.inl hd⟩
      · exact ⟨Or.inl hp, fun _ _ => Or.inr hd⟩
    · rcases htr with ⟨hp, _, hd, _⟩
      exact ⟨Or.inl hp, fun _ _ => Or.inl hd⟩
    · rcases htr with ⟨hp, _, ⟨hd, _⟩ | ⟨hd, _, _⟩⟩
      · exact ⟨Or.inl hp, fun _ _ => Or.inl hd⟩
      · exact ⟨Or.inl hp, fun _ _ => Or.inr hd⟩

private lemma wordActP_fix_inf {w : List (Fin 3)} (hw : IsRedFin3 w)
    (hq : (wordActP w (1, 0)).2 = 0) : IsPWord w := by
  have h := wordActP_classify w hw
  dsimp only at h
  rcases h with ⟨_, _, hpw⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨j, _, htr⟩
  · exact hpw
  · exact (hne hq).elim
  · exact (hne hq).elim
  · exact (hne hq).elim
  · fin_cases j <;> exact (htr.2.1 hq).elim

private def semiStrip (c : ℝ) : Set ℂ :=
  {z : ℂ | c < z.re ∧ z.re < c + 1 ∧ 0 < z.im ∧
    (1 / 4 : ℝ) < (z.re - (c + 1 / 2)) ^ 2 + z.im ^ 2}

private lemma isOpen_semiStrip (c : ℝ) : IsOpen (semiStrip c) := by
  refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
  refine (isOpen_lt Complex.continuous_re continuous_const).inter ?_
  refine (isOpen_lt continuous_const Complex.continuous_im).inter ?_
  exact isOpen_lt continuous_const
    (((Complex.continuous_re.sub continuous_const).pow 2).add (Complex.continuous_im.pow 2))

/-- Exact vertical improper integral `∫_{r}^∞ y⁻² dy = r⁻¹` for `r > 0`. -/
private lemma lintegral_Ioi_inv_sq {r : ℝ} (hr : 0 < r) :
    (∫⁻ y : ℝ in Ioi r, ENNReal.ofReal ((y ^ 2)⁻¹)) = ENNReal.ofReal r⁻¹ := by
  have hderiv : ∀ x ∈ Ici r, HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hx)
    have h : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    rwa [neg_neg] at h
  have htend : Tendsto (fun y : ℝ => -y⁻¹) atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hint : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) htend
  have hval : (∫ y : ℝ in Ioi r, (y ^ 2)⁻¹) = r⁻¹ := by
    have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x _ => by positivity) htend
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity), hval]

/-- Exact unit-semicircle integral `∫_0^1 (√(x(1 - x)))⁻¹ dx = π`. -/
private lemma lintegral_Ioo_inv_sqrt :
    (∫⁻ x : ℝ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.sqrt (x * (1 - x)))⁻¹)) =
      ENNReal.ofReal Real.pi := by
  have hcont : ContinuousOn (fun x : ℝ => Real.arcsin (2 * x - 1)) (Icc 0 1) :=
    Real.continuous_arcsin.comp_continuousOn (by fun_prop)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.arcsin (2 * t - 1)) ((Real.sqrt (x * (1 - x)))⁻¹) x := by
    intro x ⟨hx0, hx1⟩
    have h1 : 2 * x - 1 ≠ -1 := by linarith
    have h2 : 2 * x - 1 ≠ 1 := by linarith
    have hd := (Real.hasDerivAt_arcsin h1 h2).comp x
      ((hasDerivAt_id x).const_mul 2 |>.sub_const 1)
    have hsq : 1 - (2 * x - 1) ^ 2 = 4 * (x * (1 - x)) := by ring
    have hnn : 0 ≤ x * (1 - x) := mul_nonneg hx0.le (by linarith)
    have hpos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr (mul_pos hx0 (by linarith))
    have hsimp : (Real.sqrt (1 - (2 * x - 1) ^ 2))⁻¹ * (2 * 1) =
        (Real.sqrt (x * (1 - x)))⁻¹ := by
      rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = (2 : ℝ) by
          (rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))]
      field_simp
    rw [one_div] at hd; exact hsimp ▸ hd
  have _ := hcont
  let a : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n => 1 - (1 : ℝ) / ((n : ℝ) + 3)
  let f : ℝ → ENNReal := fun x => ENNReal.ofReal ((Real.sqrt (x * (1 - x)))⁻¹)
  have hab : ∀ n, 0 < a n ∧ a n < b n ∧ b n < 1 := by
    intro n
    have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 3) := by positivity
    have hlt : (1 : ℝ) / ((n : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact ⟨hpos, by dsimp [a, b]; linarith, by dsimp [b]; linarith⟩
  have hsub : ∀ n, Icc (a n) (b n) ⊆ Ioo (0 : ℝ) 1 := fun n x hx =>
    ⟨lt_of_lt_of_le (hab n).1 hx.1, lt_of_le_of_lt hx.2 (hab n).2.2⟩
  have hstep : ∀ n, (∫⁻ x in Ioo (a n) (b n), f x) =
      ENNReal.ofReal (Real.arcsin (2 * b n - 1) - Real.arcsin (2 * a n - 1)) := by
    intro n
    have hcontg : ContinuousOn (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) (Icc (a n) (b n)) := by
      intro x hx
      rcases hsub n hx with ⟨hx0, hx1⟩
      have hne : Real.sqrt (x * (1 - x)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (mul_pos hx0 (by linarith)))
      exact ContinuousAt.continuousWithinAt
        (((Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub
          continuous_id))).continuousAt).inv₀ hne)
    have hint : IntegrableOn (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) (Ioo (a n) (b n)) :=
      hcontg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity),
      MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le (hab n).2.1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hderiv x (hsub n (by rwa [Set.uIcc_of_le (hab n).2.1.le] at hx)))
        (hcontg.intervalIntegrable_of_Icc (hab n).2.1.le)]
  have hmono : Monotone (fun n => Ioo (a n) (b n)) := by
    intro m n hmn x hx
    have hle : a n ≤ a m := by
      dsimp [a]; gcongr
    exact ⟨lt_of_le_of_lt hle hx.1, lt_of_lt_of_le hx.2 (by dsimp [b, a] at hle ⊢; linarith)⟩
  have hunion : (⋃ n : ℕ, Ioo (a n) (b n)) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (hab n).1 h1, lt_trans h2 (hab n).2.2⟩
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((min x (1 - x))⁻¹)
      have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
      have han : a n < min x (1 - x) := by
        dsimp [a]
        rw [div_lt_iff₀ (by positivity)]
        have := (inv_lt_iff_one_lt_mul₀ hm).mp (lt_trans hn (by linarith : (n : ℝ) < (n : ℝ) + 3))
        linarith
      exact ⟨n, lt_of_lt_of_le han (min_le_left _ _),
        by have := lt_of_lt_of_le han (min_le_right _ _); dsimp [b]; dsimp [a] at this; linarith⟩
  rw [← hunion, MeasureTheory.setLIntegral_iUnion_of_directed f hmono.directed_le]
  have ha0 : Tendsto a atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2) |> fun h => by
      convert h using 1; ext n; dsimp [a]; push_cast; ring
  have hb1 : Tendsto b atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ha0; rw [sub_zero] at h; exact h
  have hlim : Tendsto (fun n => ENNReal.ofReal
      (Real.arcsin (2 * b n - 1) - Real.arcsin (2 * a n - 1))) atTop
      (nhds (ENNReal.ofReal Real.pi)) := by
    have hr : Tendsto (fun n => Real.arcsin (2 * b n - 1) - Real.arcsin (2 * a n - 1)) atTop
        (nhds (Real.arcsin (2 * 1 - 1) - Real.arcsin (2 * 0 - 1))) :=
      ((Real.continuous_arcsin.tendsto _).comp ((hb1.const_mul 2).sub_const 1)).sub
        ((Real.continuous_arcsin.tendsto _).comp ((ha0.const_mul 2).sub_const 1))
    have hpi : Real.arcsin (2 * 1 - 1) - Real.arcsin (2 * 0 - 1) = Real.pi := by
      norm_num [Real.arcsin_one, Real.arcsin_neg]
    rw [hpi] at hr
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  have hsup : Tendsto (fun n => ∫⁻ x in Ioo (a n) (b n), f x) atTop
      (nhds (⨆ n, ∫⁻ x in Ioo (a n) (b n), f x)) :=
    tendsto_atTop_iSup (fun m n hmn => lintegral_mono_set (hmono hmn))
  have hsup' : Tendsto (fun n => ENNReal.ofReal (Real.arcsin (2 * b n - 1) -
    Real.arcsin (2 * a n - 1))) atTop (nhds (⨆ n, ∫⁻ x in Ioo (a n) (b n), f x)) := by
    simpa only [← hstep] using hsup
  exact tendsto_nhds_unique hsup' hlim

/-- Exact Poincaré hyperbolic area of `semiStrip c` is `π`. -/
private lemma lintegral_semiStrip (c : ℝ) :
    (∫⁻ z : ℂ in semiStrip c, ENNReal.ofReal ((z.im ^ 2)⁻¹)) = ENNReal.ofReal Real.pi := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  let S : Set (ℝ × ℝ) := {p | c < p.1 ∧ p.1 < c + 1 ∧ 0 < p.2 ∧
    (1 / 4 : ℝ) < (p.1 - (c + 1 / 2)) ^ 2 + p.2 ^ 2}
  have hpre : Complex.measurableEquivRealProd ⁻¹' S = semiStrip c := by
    ext z; simp [S, semiStrip, Complex.measurableEquivRealProd_apply]
  have hmeasS : MeasurableSet S := by
    have ho : IsOpen S := by
      refine (isOpen_lt continuous_const continuous_fst).inter ?_
      refine (isOpen_lt continuous_fst continuous_const).inter ?_
      refine (isOpen_lt continuous_const continuous_snd).inter ?_
      exact isOpen_lt continuous_const
        (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))
    exact ho.measurableSet
  have h1 : (∫⁻ z : ℂ in semiStrip c, ENNReal.ofReal ((z.im ^ 2)⁻¹)) =
      ∫⁻ p : ℝ × ℝ in S, ENNReal.ofReal ((p.2 ^ 2)⁻¹) := by
    rw [← hpre]
    have := hmp.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) S
    exact this
  rw [h1, ← lintegral_indicator hmeasS]
  have hf : Measurable (S.indicator fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)).indicator hmeasS
  rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
  have hslice : ∀ x : ℝ,
      (∫⁻ y : ℝ, S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x, y)) =
      (Ioo c (c + 1)).indicator
        (fun t : ℝ => ENNReal.ofReal ((Real.sqrt ((t - c) * (c + 1 - t)))⁻¹)) x := by
    intro x
    by_cases hx : x ∈ Ioo c (c + 1)
    · rcases hx with ⟨hx1, hx2⟩
      set r := Real.sqrt ((x - c) * (c + 1 - x))
      have hprod : 0 < (x - c) * (c + 1 - x) := mul_pos (by linarith) (by linarith)
      have hr : 0 < r := Real.sqrt_pos.mpr hprod
      have hrsq : r ^ 2 = 1 / 4 - (x - (c + 1 / 2)) ^ 2 := by
        rw [Real.sq_sqrt hprod.le]; ring
      have hset : {y : ℝ | (x, y) ∈ S} = Ioi r := by
        ext y; simp only [S, mem_ofPred_eq, mem_Ioi, hx1, hx2, true_and]
        constructor
        · rintro ⟨hy0, hq⟩
          have : r ^ 2 < y ^ 2 := by linarith
          nlinarith
        · intro hy
          refine ⟨lt_trans hr hy, ?_⟩
          have : r ^ 2 < y ^ 2 := sq_lt_sq' (by linarith) hy
          linarith
      have hind : (fun y : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x,
        y)) =
          (Ioi r).indicator (fun y : ℝ => ENNReal.ofReal ((y ^ 2)⁻¹)) := by
        ext y; by_cases hy : y ∈ Ioi r
        · have hyS : (x, y) ∈ S := by rwa [← hset] at hy
          simp [hy, hyS]
        · have hyS : (x, y) ∉ S := by rwa [← hset] at hy
          simp [hy, hyS]
      rw [hind, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_inv_sq hr,
        indicator_of_mem (show x ∈ Ioo c (c + 1) from ⟨hx1, hx2⟩)]
    · have hind : (fun y : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (x,
      y)) =
          0 := by
        ext y
        have hyS : (x, y) ∉ S := fun h : (x, y) ∈ S => hx (And.intro h.1 h.2.1)
        exact indicator_of_notMem hyS (fun p : ℝ × ℝ => ENNReal.ofReal ((p.2 ^ 2)⁻¹))
      rw [hind, indicator_of_notMem hx]; exact lintegral_zero
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo]
  have hshift : MeasurePreserving (fun t : ℝ => t + c) volume volume :=
    measurePreserving_add_right volume c
  have hpreI : (fun t : ℝ => t + c) ⁻¹' Ioo c (c + 1) = Ioo 0 1 := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hemb : MeasurableEmbedding (fun t : ℝ => t + c) := measurableEmbedding_addRight c
  rw [← hshift.setLIntegral_comp_preimage_emb hemb _ (Ioo c (c + 1)), hpreI]
  have hfun : ∀ t : ℝ, (t + c - c) * (c + 1 - (t + c)) = t * (1 - t) := fun t => by ring
  simp_rw [hfun]
  exact lintegral_Ioo_inv_sqrt

/-- Null Lebesgue measure on vertical lines, horizontal lines, and circles in `ℂ`. -/
private lemma volume_re_eq_zero (c : ℝ) : volume ({z : ℂ | z.re = c} : Set ℂ) = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (({c} : Set ℝ) ×ˢ (univ : Set ℝ)) =
    {z : ℂ | z.re = c} := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_im_eq_zero (c : ℝ) : volume ({z : ℂ | z.im = c} : Set ℂ) = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ ({c} : Set ℝ)) =
    {z : ℂ | z.im = c} := by
    ext z; simp [Complex.measurableEquivRealProd_apply]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma volume_circle_zero (cx cy r : ℝ) :
    volume ({z : ℂ | (z.re - cx) ^ 2 + (z.im - cy) ^ 2 = r ^ 2} : Set ℂ) = 0 := by
  let S : Set (ℝ × ℝ) := {p | (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 = r ^ 2}
  have hpre : Complex.measurableEquivRealProd ⁻¹' S =
      {z : ℂ | (z.re - cx) ^ 2 + (z.im - cy) ^ 2 = r ^ 2} := by
    ext z; simp [S, Complex.measurableEquivRealProd_apply]
  have hmeas : MeasurableSet S :=
    (isClosed_eq (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const).measurableSet
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := by
    intro x
    set s := Real.sqrt (r ^ 2 - (x - cx) ^ 2)
    have hsub : Prod.mk x ⁻¹' S ⊆ ({cy + s, cy - s} : Set ℝ) := by
      intro y hy
      simp only [S, mem_preimage, mem_ofPred_eq] at hy
      have hnn : 0 ≤ r ^ 2 - (x - cx) ^ 2 := by nlinarith
      have hsq : (y - cy) ^ 2 = s ^ 2 := by rw [Real.sq_sqrt hnn]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))
    refine measure_mono_null hsub ?_
    rw [Set.insert_eq]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  simp [hslice]

private lemma exists_transcendental_param :
    ∃ a : ℝ, (3 / 2 : ℝ) < a ∧ a < 2 ∧ Transcendental ℚ a := by
  by_contra hall
  push Not at hall
  have hsub : Set.Ioo (3 / 2 : ℝ) 2 ⊆ {x : ℝ | IsAlgebraic ℚ x} :=
    fun x hx => by_contra fun hna => hall x hx.1 hx.2 hna
  have halg_cnt : ({x : ℝ | IsAlgebraic ℚ x} : Set ℝ).Countable := by
    have hsub2 : ({x : ℝ | IsAlgebraic ℚ x} : Set ℝ) ⊆
        ⋃ p : {q : ℚ[X] // q ≠ 0},
          (((p.1.map (algebraMap ℚ ℝ)).roots.toFinset : Finset ℝ) : Set ℝ) := by
      intro x hx
      rcases hx with ⟨p, hp0, hpx⟩
      refine Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, ?_⟩
      have hmap0 : p.map (algebraMap ℚ ℝ) ≠ 0 :=
        Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective |>.mpr hp0
      have hev : (p.map (algebraMap ℚ ℝ)).eval x = 0 := by
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hpx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap0).mpr hev)
    have hcntQ : Countable ℚ[X] := by
      have huniv : (Set.univ : Set ℚ[X]) = ⋃ d : ℕ, {q : ℚ[X] | q.natDegree = d} := by
        ext q; simp
      have hcd : ∀ d : ℕ, ({q : ℚ[X] | q.natDegree = d} : Set ℚ[X]).Countable := by
        intro d
        have hinj : Function.Injective
            (fun q : {q : ℚ[X] | q.natDegree = d} => fun i : Fin (d + 1) => q.1.coeff i.1) := by
          intro q1 q2 h; ext k
          by_cases hk : k < d + 1
          · exact congr_fun h ⟨k, hk⟩
          · rw [coeff_eq_zero_of_natDegree_lt (by
                have := q1.2; change q1.1.natDegree = d at this; omega),
              coeff_eq_zero_of_natDegree_lt (by
                have := q2.2; change q2.1.natDegree = d at this;
                omega)]
        exact Set.countable_coe_iff.mp hinj.countable
      exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion hcd)
    exact (Set.countable_iUnion fun p => Finset.countable_toSet _).mono hsub2
  have hcnt : (Set.Ioo (3 / 2 : ℝ) 2).Countable := halg_cnt.mono hsub
  let f : Set.Ioo (0 : ℝ) 1 → Set.Ioo (3 / 2 : ℝ) 2 := fun t =>
    ⟨3 / 2 + (t : ℝ) / 2, by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩
  have hfinj : Function.Injective f := fun s t h => by
    ext; have := congr_arg Subtype.val h; dsimp [f] at this; linarith
  have : Countable (Set.Ioo (3 / 2 : ℝ) 2) := hcnt.to_subtype
  have : Countable (Set.Ioo (0 : ℝ) 1) := hfinj.countable
  let g : ℝ → Set.Ioo (0 : ℝ) 1 := fun x =>
    ⟨(1 + x / (1 + |x|)) / 2, by
      have hd : 0 < 1 + |x| := by positivity
      have : -1 < x / (1 + |x|) := by rw [lt_div_iff₀ hd]; linarith [neg_abs_le x]
      linarith, by
      have hd : 0 < 1 + |x| := by positivity
      have : x / (1 + |x|) < 1 := by rw [div_lt_iff₀ hd]; linarith [le_abs_self x]
      linarith⟩
  have hginj : Function.Injective g := fun x y h => by
    have hxy : x / (1 + |x|) = y / (1 + |y|) := by
      have := congr_arg Subtype.val h; dsimp [g] at this; linarith
    have hx : 0 < 1 + |x| := by positivity
    have hy : 0 < 1 + |y| := by positivity
    have hmul : x * (1 + |y|) = y * (1 + |x|) := by rwa [div_eq_div_iff hx.ne' hy.ne'] at hxy
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hmul; linarith
    · rcases eq_or_lt_of_le hy0 with rfl | hyl
      · simp at hmul; exact hmul
      · nlinarith
    · rcases eq_or_lt_of_le hx0 with rfl | hxl
      · simp at hmul; exact hmul
      · nlinarith
    · rw [abs_of_nonpos hx0, abs_of_nonpos hy0] at hmul; linarith
  have : Countable ℝ := hginj.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- Sign of a permutation on a finite type equals `(-1) ^ (|α| - |orbits σ|)`. -/
private def permOrbitRel {α : Type*} (σ : Equiv.Perm α) : Setoid α where
  r x y := ∃ n : ℤ, (σ ^ n) x = y
  iseqv := ⟨fun _ => ⟨0, rfl⟩,
    fun ⟨n, hn⟩ => ⟨-n, by rw [← hn, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
      zpow_zero, Equiv.Perm.one_apply]⟩,
    fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨n + m, by rw [zpow_add, Equiv.Perm.mul_apply, hm, hn]⟩⟩

private noncomputable def numOrbits {α : Type*} [Fintype α] (σ : Equiv.Perm α) : ℕ :=
  haveI : DecidableRel (permOrbitRel σ).r := Classical.decRel _
  Fintype.card (Quotient (permOrbitRel σ))

private lemma swap_mul_orbits_succ {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {x : α} (hx : σ x ≠ x) :
    numOrbits (Equiv.swap x (σ x) * σ) = numOrbits σ + 1 := by
  classical
  let τ : Equiv.Perm α := Equiv.swap x (σ x) * σ
  have hτx : τ x = x := by simp [τ]
  have hτ_inv_x : ∀ y, τ y = x → y = x := fun y hy => τ.injective (hy.trans hτx.symm)
  have hτ_pow_x : ∀ n : ℤ, (τ ^ n) x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hτx, ih]
    | pred k ih =>
      have : τ ((τ ^ (-(k : ℤ) - 1)) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
          show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih]
      exact hτ_inv_x _ this
  have hτ_sub_σ : ∀ a b, (permOrbitRel τ).r a b → (permOrbitRel σ).r a b := by
    have h1 : ∀ a, (permOrbitRel σ).r a (τ a) := by
      intro a; dsimp [τ]
      by_cases h1 : σ a = x
      · exact ⟨2, by rw [h1, Equiv.swap_apply_left, show (2 : ℤ) = 1 + 1 by norm_num,
          zpow_add, Equiv.Perm.mul_apply, zpow_one, h1]⟩
      · by_cases h2 : σ a = σ x
        · have hax : a = x := σ.injective h2; subst hax; exact ⟨0, by simp⟩
        · exact ⟨1, by rw [zpow_one, Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
    intro a b ⟨n, hn⟩
    subst hn
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      refine (permOrbitRel σ).trans ih ?_
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact h1 _
    | pred k ih =>
      refine (permOrbitRel σ).trans ih ((permOrbitRel σ).symm ?_)
      have := h1 ((τ ^ (-(k : ℤ) - 1)) a)
      rwa [← Equiv.Perm.mul_apply, ← zpow_one_add,
        show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at this
  -- Clean exact statement: for all a ≠ x, b ≠ x with (permOrbitRel σ).r a b, (permOrbitRel τ).r
  -- a b!
  have hσ_sub_τ : ∀ a b, a ≠ x → b ≠ x → (permOrbitRel σ).r a b → (permOrbitRel τ).r a b := by
    have hstep : ∀ u, u ≠ x →
        (σ u ≠ x → τ u = σ u) ∧ (σ u = x → τ u = σ x) := by
      intro u hux
      have hsu : σ u ≠ σ x := fun h => hux (σ.injective h)
      refine ⟨fun h1 => by simp [τ, Equiv.swap_apply_of_ne_of_ne h1 hsu],
        fun h1 => by simp [τ, h1]⟩
    have hnat : ∀ (k : ℕ) (u : α), u ≠ x → (σ ^ k) u ≠ x →
        (permOrbitRel τ).r u ((σ ^ k) u) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro u hux hk
        cases k with
        | zero => exact ⟨0, rfl⟩
        | succ m =>
          by_cases h1 : σ u = x
          · cases m with
            | zero => simp [h1] at hk
            | succ r =>
              have hτu : τ u = σ x := (hstep u hux).2 h1
              have hgoal : (σ ^ (r + 2)) u = (σ ^ r) (σ x) := by
                rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1]
              rw [hgoal] at hk ⊢
              exact (permOrbitRel τ).trans ⟨1, hτu⟩ (ih r (by omega) (σ x) hx hk)
          · have hτu : τ u = σ u := (hstep u hux).1 h1
            have hgoal : (σ ^ (m + 1)) u = (σ ^ m) (σ u) := by rw [pow_succ, Equiv.Perm.mul_apply]
            rw [hgoal] at hk ⊢
            exact (permOrbitRel τ).trans ⟨1, hτu⟩ (ih m (by omega) (σ u) h1 hk)
    intro a b hax hbx ⟨n, hn⟩
    cases n with
    | ofNat k => exact hn ▸ hnat k a hax (hn.symm ▸ hbx)
    | negSucc k =>
      apply (permOrbitRel τ).symm
      have hb : (σ ^ (k + 1)) b = a := by
        rw [← hn, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
          show ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
      exact hb ▸ hnat (k + 1) b hbx (hb.symm ▸ hax)
  -- Bijection `Quotient (permOrbitRel τ) ≃ Option (Quotient (permOrbitRel σ))`!
  let _ : DecidableRel (permOrbitRel τ).r := Classical.decRel _
  let _ : DecidableRel (permOrbitRel σ).r := Classical.decRel _
  let qx : Quotient (permOrbitRel τ) := Quotient.mk (permOrbitRel τ) x
  have hqx_iff : ∀ a, (permOrbitRel τ).r a x ↔ a = x := by
    intro a; constructor
    · rintro ⟨n, hn⟩
      have h1 : (τ ^ (-n)) x = x := hτ_pow_x (-n)
      have h2 : (τ ^ (-n)) ((τ ^ n) a) = a := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
      rw [← h2, hn, h1]
    · rintro rfl; exact ⟨0, rfl⟩
  let toFun : Quotient (permOrbitRel τ) → Option (Quotient (permOrbitRel σ)) :=
    Quotient.lift (fun a => if a = x then none else some (Quotient.mk (permOrbitRel σ) a))
      (fun a b hab => by
        by_cases ha : a = x
        · have hb : b = x := (hqx_iff b).mp ((permOrbitRel τ).symm (ha ▸ hab))
          simp [ha, hb]
        · have hb : b ≠ x := fun h => ha ((hqx_iff a).mp (h ▸ hab))
          simp only [ha, hb, ↓reduceIte, Option.some.injEq]
          exact Quotient.sound (hτ_sub_σ a b hab))
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro q1 q2 h
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨b, rfl⟩ := Quotient.exists_rep q2
      dsimp [toFun] at h
      by_cases ha : a = x <;> by_cases hb : b = x
      · subst ha; subst hb; rfl
      · simp [ha, hb] at h
      · simp [ha, hb] at h
      · simp only [ha, hb, ↓reduceIte, Option.some.injEq] at h
        exact Quotient.sound (hσ_sub_τ a b ha hb (Quotient.exact h))
    · rintro (_ | q)
      · exact ⟨qx, by simp [toFun, qx]⟩
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        by_cases ha : a = x
        · subst ha
          refine ⟨Quotient.mk (permOrbitRel τ) (σ a), ?_⟩
          simp only [toFun, Quotient.lift_mk, hx, ↓reduceIte, Option.some.injEq]
          exact Quotient.sound ⟨-1, by simp⟩
        · exact ⟨Quotient.mk (permOrbitRel τ) a, by simp [toFun, ha]⟩
  have hcard := Fintype.card_of_bijective hbij
  simpa [numOrbits, Fintype.card_option, τ] using hcard

private lemma perm_sign_eq_pow_orbits {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (Fintype.card α - numOrbits σ) := by
  have hbound : ∀ ρ : Equiv.Perm α, numOrbits ρ ≤ Fintype.card α := by
    intro ρ; classical
    let _ : DecidableRel (permOrbitRel ρ).r := Classical.decRel _
    exact Fintype.card_le_of_surjective (Quotient.mk (permOrbitRel ρ)) Quotient.mk_surjective
  suffices ∀ k (ρ : Equiv.Perm α), ρ.support.card = k →
      (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ (Fintype.card α - numOrbits ρ) from
    this σ.support.card σ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ρ hk
    by_cases h1 : ρ = 1
    · subst h1
      have horb : numOrbits (1 : Equiv.Perm α) = Fintype.card α := by
        classical
        let _ : DecidableRel (permOrbitRel (1 : Equiv.Perm α)).r := Classical.decRel _
        refine le_antisymm (hbound 1) (Fintype.card_le_of_injective (Quotient.mk _) ?_)
        intro a b h; rcases Quotient.exact h with ⟨n, hn⟩; simpa using hn
      simp [horb]
    · have hne : ρ.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp [h1])
      obtain ⟨x, hx⟩ := hne
      have hρx : ρ x ≠ x := Equiv.Perm.mem_support.mp hx
      let τ : Equiv.Perm α := Equiv.swap x (ρ x) * ρ
      have hsub : τ.support ⊂ ρ.support := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_, ?_⟩
        · rw [Equiv.Perm.mem_support] at hy ⊢
          intro hρy
          apply hy; change (Equiv.swap x (ρ x)) (ρ y) = y; rw [hρy]
          have hy1 : y ≠ x := fun h => hρx (h ▸ hρy)
          have hy2 : y ≠ ρ x := fun h => hρx (ρ.injective (h ▸ hρy))
          exact Equiv.swap_apply_of_ne_of_ne hy1 hy2
        · intro heq
          have : x ∈ τ.support := heq ▸ hx
          rw [Equiv.Perm.mem_support] at this
          exact this (by simp [τ])
      have hlt : τ.support.card < k := hk ▸ Finset.card_lt_card hsub
      have ihτ := ih τ.support.card hlt τ rfl
      have horb : numOrbits τ = numOrbits ρ + 1 := swap_mul_orbits_succ ρ hρx
      have hle : numOrbits τ ≤ Fintype.card α := hbound τ
      have hsig : Equiv.Perm.sign τ = -Equiv.Perm.sign ρ := by
        simp [τ, map_mul, Equiv.Perm.sign_swap hρx.symm]
      have hcast : (Equiv.Perm.sign τ : ℤ) = -(Equiv.Perm.sign ρ : ℤ) := by
        rw [hsig]; exact Units.val_neg _
      have hexp : Fintype.card α - numOrbits ρ = (Fintype.card α - numOrbits τ) + 1 := by omega
      rw [hexp, pow_succ, ← ihτ, hcast]; ring

/-- No quadruple of permutations on a finite type with product `1` can have `5` total orbits. -/
private lemma no_four_perms_five_orbits {α : Type*} [Fintype α]
    (σ : Fin 4 → Equiv.Perm α) (hprod : σ 0 * σ 1 * σ 2 * σ 3 = 1)
    (hsum : (∑ i : Fin 4, numOrbits (σ i)) = 5) : False := by
  classical
  have hle : ∀ i : Fin 4, numOrbits (σ i) ≤ Fintype.card α := by
    intro i
    let _ : DecidableRel (permOrbitRel (σ i)).r := Classical.decRel _
    exact Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective
  have h1 : (1 : ℤ) = ∏ i : Fin 4, (Equiv.Perm.sign (σ i) : ℤ) := by
    have hs := congr_arg (fun ρ : Equiv.Perm α => (Equiv.Perm.sign ρ : ℤ)) hprod
    simp only [Equiv.Perm.sign_one, Units.val_one, map_mul, Units.val_mul,
      Fin.prod_univ_four] at hs ⊢
    exact hs.symm
  have h2 : (∏ i : Fin 4, (Equiv.Perm.sign (σ i) : ℤ)) =
      (-1 : ℤ) ^ (∑ i : Fin 4, (Fintype.card α - numOrbits (σ i))) := by
    simp_rw [perm_sign_eq_pow_orbits, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_four] at hsum h2
  have h0 := hle 0; have h1' := hle 1; have h2' := hle 2; have h3 := hle 3
  have hexp : (Fintype.card α - numOrbits (σ 0)) + (Fintype.card α - numOrbits (σ 1)) +
      (Fintype.card α - numOrbits (σ 2)) + (Fintype.card α - numOrbits (σ 3)) =
      4 * Fintype.card α - 5 := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 4 * Fintype.card α - 5 = 2 * k + 1 :=
    ⟨(4 * Fintype.card α - 6) / 2, by omega⟩
  rw [h2, hexp, hk, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow,
    one_mul, pow_one] at h1
  norm_num at h1

private noncomputable def posStep (pq : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] :=
  ((X + 4) * pq.1 + 2 * X * pq.2, 2 * pq.1 + X * pq.2)

private lemma actP_20_eq_neg_posStep (p q : ℚ[X]) :
    actP 2 (actP 0 (p, q)) = (-(posStep (p, q)).1, -(posStep (p, q)).2) := by
  ext <;> dsimp [actP, posStep] <;> ring

private lemma isCoprime_posStep {p q : ℚ[X]} (hcop : IsCoprime p q) (hp0 : p.eval 0 ≠ 0) :
    IsCoprime (posStep (p, q)).1 (posStep (p, q)).2 ∧ ((posStep (p, q)).1).eval 0 ≠ 0 := by
  have hp0' : ((posStep (p, q)).1).eval 0 ≠ 0 := by
    dsimp [posStep]; simp [hp0]
  have hX_cop : IsCoprime (X : ℚ[X]) (posStep (p, q)).1 := by
    rw [show (X : ℚ[X]) = X - C 0 by simp]
    exact (Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C 0)).mpr
      (fun hd => hp0' ((dvd_iff_isRoot.mp hd)))
  have hX2_cop : IsCoprime (X ^ 2 : ℚ[X]) (posStep (p, q)).1 := hX_cop.pow_left
  rcases hcop with ⟨u, v, huv⟩
  -- Solve for X^2 * p and X^2 * q in terms of A = (X+4)p + 2Xq, B = 2p + Xq:
  -- det = (X+4)*X - 4*X = X^2.
  have hXp : X ^ 2 * p = X * (posStep (p, q)).1 - 2 * X * (posStep (p, q)).2 := by
    dsimp [posStep]; ring
  have hXq : X ^ 2 * q = -2 * (posStep (p, q)).1 + (X + 4) * (posStep (p, q)).2 := by
    dsimp [posStep]; ring
  have hX2 : X ^ 2 = (u * X - 2 * v) * (posStep (p, q)).1 +
      (-2 * u * X + v * (X + 4)) * (posStep (p, q)).2 := by
    calc (X ^ 2 : ℚ[X]) = X ^ 2 * (u * p + v * q) := by rw [huv, mul_one]
      _ = u * (X ^ 2 * p) + v * (X ^ 2 * q) := by ring
      _ = _ := by rw [hXp, hXq]; ring
  rcases hX2_cop with ⟨s, t, hst⟩
  refine ⟨⟨s * (u * X - 2 * v) + t, s * (-2 * u * X + v * (X + 4)), ?_⟩, hp0'⟩
  calc (s * (u * X - 2 * v) + t) * (posStep (p, q)).1 +
        (s * (-2 * u * X + v * (X + 4))) * (posStep (p, q)).2
      = s * ((u * X - 2 * v) * (posStep (p, q)).1 +
          (-2 * u * X + v * (X + 4)) * (posStep (p, q)).2) + t * (posStep (p, q)).1 := by ring
    _ = s * X ^ 2 + t * (posStep (p, q)).1 := by rw [← hX2]
    _ = 1 := hst

private lemma deg_lc_posStep {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p.natDegree = q.natDegree) (k : ℕ) (hk : 1 ≤ k)
    (hlc : p.leadingCoeff = (k : ℚ) * q.leadingCoeff) (hqm : q.leadingCoeff = 1) :
    let ab := posStep (p, q)
    ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1.natDegree = q.natDegree + 1 ∧
      ab.2.natDegree = q.natDegree + 1 ∧ ab.2.leadingCoeff = 1 ∧
      ab.1.leadingCoeff = ((k + 2 : ℕ) : ℚ) * ab.2.leadingCoeff := by
  dsimp only
  have hpl : p.leadingCoeff = (k : ℚ) := by rw [hlc, hqm, mul_one]
  have hk0 : (k : ℚ) + 2 ≠ 0 := by positivity
  have hca : (posStep (p, q)).1.coeff (q.natDegree + 1) = (k : ℚ) + 2 := by
    dsimp [posStep]
    have h1 : ((X + 4) * p).coeff (q.natDegree + 1) = p.leadingCoeff := by
      rw [show (X + 4) * p = p * X + C 4 * p by rw [map_ofNat]; ring, coeff_add,
        ← hd, coeff_mul_X, coeff_natDegree,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_C_mul_le 4 p) (Nat.lt_succ_self
          _)),
        add_zero]
    have h2 : (2 * X * q).coeff (q.natDegree + 1) = 2 * q.leadingCoeff := by
      rw [show 2 * X * q = C 2 * (q * X) by rw [map_ofNat]; ring, coeff_C_mul,
        coeff_mul_X, coeff_natDegree]
    rw [coeff_add, h1, h2, hpl, hqm, mul_one]
  have hcb : (posStep (p, q)).2.coeff (q.natDegree + 1) = 1 := by
    dsimp [posStep]
    have h1 : (2 * p).coeff (q.natDegree + 1) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2]
      exact lt_of_le_of_lt (natDegree_C_mul_le 2 p) (by omega)
    have h2 : (X * q).coeff (q.natDegree + 1) = q.leadingCoeff := by
      rw [mul_comm, coeff_mul_X, coeff_natDegree]
    rw [coeff_add, h1, h2, zero_add, hqm]
  have hda : (posStep (p, q)).1.natDegree = q.natDegree + 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (hca ▸ hk0))
    dsimp [posStep]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [natDegree_mul (fun h => by
          have := congr_arg (fun p : ℚ[X] => p.coeff 1) h
          rw [show (4 : ℚ[X]) = C 4 from map_ofNat C 4] at this; simp at this) hp,
        show (4 : ℚ[X]) = C 4 from map_ofNat C 4, natDegree_X_add_C, hd]; omega
    · rw [mul_assoc, show (2 : ℚ[X]) = C 2 from map_ofNat C 2]
      refine le_trans (natDegree_C_mul_le 2 (X * q)) ?_
      rw [natDegree_mul X_ne_zero hq, natDegree_X]; omega
  have hdb : (posStep (p, q)).2.natDegree = q.natDegree + 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (hcb ▸ one_ne_zero))
    dsimp [posStep]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2]
      exact le_trans (natDegree_C_mul_le 2 p) (by omega)
    · rw [natDegree_mul X_ne_zero hq, natDegree_X]; omega
  have hla : (posStep (p, q)).1.leadingCoeff = (k : ℚ) + 2 := by rw [leadingCoeff, hda, hca]
  have hlb : (posStep (p, q)).2.leadingCoeff = 1 := by rw [leadingCoeff, hdb, hcb]
  have _ := hk
  exact ⟨fun h0 => hk0 (by simpa [h0] using hca.symm),
    fun h0 => (one_ne_zero (α := ℚ)) (by simpa [h0] using hcb.symm),
    hda, hdb, hlb, by rw [hla, hlb]; push_cast; ring⟩

private lemma exists_pos_int_lc_cusp (t : ℕ) (even_base : Bool) :
    let k0 : ℕ := if even_base then 2 else 1
    ∃ (w : List (Fin 3)) (A B : ℚ[X]),
      (∃ s : ℚ, s ≠ 0 ∧ wordActP w (1, 0) = (C s * A, C s * B)) ∧
      A ≠ 0 ∧ B ≠ 0 ∧ IsCoprime A B ∧ A.eval 0 ≠ 0 ∧
      A.natDegree = t ∧ B.natDegree = t ∧ B.leadingCoeff = 1 ∧
      A.leadingCoeff = ((k0 + 2 * t : ℕ) : ℚ) := by
  induction t with
  | zero =>
    cases even_base
    · refine ⟨[1], 1, 1, ⟨1, one_ne_zero, by simp [wordActP, actP]⟩,
        one_ne_zero, one_ne_zero, isCoprime_one_left, by simp,
        natDegree_one, natDegree_one, leadingCoeff_one, by simp⟩
    · refine ⟨[2], 2, 1, ⟨1, one_ne_zero, by simp [wordActP, actP]⟩,
        two_ne_zero, one_ne_zero, isCoprime_one_right, by simp,
        by rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, natDegree_C],
        natDegree_one, leadingCoeff_one,
        by rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, leadingCoeff_C]; norm_num⟩
  | succ n ih =>
    dsimp only at ih ⊢
    set k0 : ℕ := if even_base then 2 else 1
    have hk0 : 1 ≤ k0 := by cases even_base <;> simp [k0]
    rcases ih with ⟨w, A, B, ⟨s, hs, hw⟩, hA, hB, hcop, hA0, hdA, hdB, hlB, hlA⟩
    obtain ⟨hcop', hA0'⟩ := isCoprime_posStep hcop hA0
    obtain ⟨hA', hB', hdA', hdB', hlB', hlA'⟩ := deg_lc_posStep hA hB (hdA.trans hdB.symm)
      (k0 + 2 * n) (by omega) (by rw [hlA, hlB, mul_one]) hlB
    refine ⟨2 :: 0 :: w, (posStep (A, B)).1, (posStep (A, B)).2,
      ⟨-s, neg_ne_zero.mpr hs, ?_⟩, hA', hB', hcop', hA0',
      by omega, by omega, hlB', ?_⟩
    · simp only [wordActP, hw]
      ext <;> (dsimp [actP, posStep]; rw [map_neg]; ring)
    · rw [hlA', hlB', mul_one, show k0 + 2 * (n + 1) = k0 + 2 * n + 2 by omega]

/-- For every positive natural `N`, there is a cusp `(A, B)` with `IsCoprime A B`, `B` monic of
degree `≥ 1`, `A.natDegree = B.natDegree`, and `A.leadingCoeff = N`, giving arbitrarily large
degree along odd/even multiples of `N`. -/
private lemma exists_cusp_for_pos_nat (u : ℕ) (hu : 1 ≤ u) :
    ∃ (w : List (Fin 3)) (A B : ℚ[X]),
      (∃ s : ℚ, s ≠ 0 ∧ wordActP w (1, 0) = (C s * A, C s * B)) ∧
      A ≠ 0 ∧ B ≠ 0 ∧ IsCoprime A B ∧
      A.natDegree = B.natDegree ∧ B.natDegree = (u - 1) / 2 ∧
      B.leadingCoeff = 1 ∧ A.leadingCoeff = (u : ℚ) := by
  by_cases hpar : u % 2 = 1
  · obtain ⟨w, A, B, hsc, hA, hB, hcop, _, hdA, hdB, hlB, hlA⟩ :=
      exists_pos_int_lc_cusp ((u - 1) / 2) false
    have hu_eq : 1 + 2 * ((u - 1) / 2) = u := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hu_eq] at hlA
    exact ⟨w, A, B, hsc, hA, hB, hcop, hdA.trans hdB.symm, hdB, hlB, hlA⟩
  · obtain ⟨w, A, B, hsc, hA, hB, hcop, _, hdA, hdB, hlB, hlA⟩ :=
      exists_pos_int_lc_cusp ((u - 1) / 2) true
    have hu_eq : 2 + 2 * ((u - 1) / 2) = u := by omega
    simp only [↓reduceIte, hu_eq] at hlA
    exact ⟨w, A, B, hsc, hA, hB, hcop, hdA.trans hdB.symm, hdB, hlB, hlA⟩

/-- Abstract translation rigidity in `ℚ(X)`: if `f, g ∈ ℚ[X]` are coprime with `g` monic and
shifting any `wordActP w (1, 0)` by `k * (f / g)` (`k ∈ ℤ`) stays in the orbit of `(1, 0)`
(which satisfies the degree `{0, 1}` and mod-`(X + 2)²` invariants), then `g = 1` and
`∃ m : ℤ, f = (m : ℚ[X]) * (X + 2)`. -/
private def InOrbitQ (p q : ℚ[X]) : Prop :=
  ∃ w : List (Fin 3), p * (wordActP w (1, 0)).2 = (wordActP w (1, 0)).1 * q

private lemma translation_rigidity_poly
    (hdeg_inv : ∀ p q : ℚ[X], p ≠ 0 → q ≠ 0 → InOrbitQ p q →
      p.natDegree = q.natDegree ∨ p.natDegree = q.natDegree + 1)
    (hmod_inv : ∀ f : ℚ[X], InOrbitQ f 1 →
      (∃ m : ℤ, epsP ^ 2 ∣ f - (m : ℚ[X]) * epsP) ∨
      (∃ m : ℤ, epsP ^ 2 ∣ 2 * (f - 1) - (m : ℚ[X]) * epsP) ∨
      (∃ m : ℤ, epsP ^ 2 ∣ f - 2 - (m : ℚ[X]) * epsP))
    (f g : ℚ[X]) (hg_monic : g.Monic) (hcop : IsCoprime f g)
    (hshift : ∀ (p q : ℚ[X]), (p ≠ 0 ∨ q ≠ 0) → InOrbitQ p q →
      ∀ (k l : ℤ), InOrbitQ (p * g + (k : ℚ[X]) * f * q + (l : ℚ[X]) * epsP * g * q) (g * q)) :
    g = 1 ∧ ∃ m : ℤ, f = (m : ℚ[X]) * epsP := by
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  by_cases hf0 : f = 0
  · subst hf0
    rcases hcop with ⟨u, v, huv⟩
    simp only [mul_zero, zero_add] at huv
    have hgd : g.natDegree = 0 :=
      Nat.eq_zero_of_le_zero (by
        have hv0 : v ≠ 0 := fun h => one_ne_zero (by rw [h, zero_mul] at huv; exact huv.symm)
        have := natDegree_mul hv0 hg0; rw [huv, natDegree_one] at this; omega)
    exact ⟨Polynomial.eq_one_of_monic_natDegree_zero hg_monic hgd, 0, by simp⟩
  have hin0 : InOrbitQ 0 1 := ⟨[0], by simp [wordActP, actP]⟩
  have hfg_orb : InOrbitQ f g := by
    have := hshift 0 1 (Or.inr one_ne_zero) hin0 1 0
    simpa using this
  have hdg0 : g.natDegree = 0 := by
    by_contra hdg_pos
    have hdg1 : 1 ≤ g.natDegree := Nat.pos_of_ne_zero hdg_pos
    -- Construct `r ≠ 0` with `r.natDegree = g.natDegree`, `IsCoprime r g`, and
    -- `∀ p q ∈ Orbit, ∀ k : ℤ, (p*g + k*r*q, g*q) ∈ Orbit`.
    have hex_r : ∃ r : ℚ[X], r ≠ 0 ∧ r.natDegree = g.natDegree ∧ IsCoprime r g ∧
        ∀ (p q : ℚ[X]), (p ≠ 0 ∨ q ≠ 0) → InOrbitQ p q →
          ∀ k : ℤ, InOrbitQ (p * g + (k : ℚ[X]) * r * q) (g * q) := by
      rcases hdeg_inv f g hf0 hg0 hfg_orb with hdf | hdf
      · refine ⟨f, hf0, hdf, hcop, fun p q hpq horb k => ?_⟩
        simpa using hshift p q hpq horb k 0
      · set c : ℚ := f.leadingCoeff
        set a : ℤ := c.num
        set b : ℕ := c.den
        have hb_pos : 0 < b := c.den_pos
        have hbc : (b : ℚ) * c = (a : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num c
        let r : ℚ[X] := ((b : ℤ) : ℚ[X]) * f - (a : ℚ[X]) * epsP * g
        have hcop_r : IsCoprime r g := by
          rcases hcop with ⟨u, v, huv⟩
          have hbinv : C ((b : ℚ)⁻¹) * ((b : ℤ) : ℚ[X]) = 1 := by
            have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
            rw [show ((b : ℤ) : ℚ[X]) = C (b : ℚ) by simp, ← map_mul, inv_mul_cancel₀ hb0, map_one]
          refine ⟨C ((b : ℚ)⁻¹) * u, C ((b : ℚ)⁻¹) * u * (a : ℚ[X]) * epsP + v, ?_⟩
          dsimp [r]
          calc C ((b : ℚ)⁻¹) * u * (((b : ℤ) : ℚ[X]) * f - (a : ℚ[X]) * epsP * g) +
                (C ((b : ℚ)⁻¹) * u * (a : ℚ[X]) * epsP + v) * g
              = u * (C ((b : ℚ)⁻¹) * ((b : ℤ) : ℚ[X])) * f + v * g := by ring
            _ = u * f + v * g := by rw [hbinv, mul_one]
            _ = 1 := huv
        have hr0 : r ≠ 0 := by
          intro h0
          rcases hcop_r with ⟨u, v, huv⟩
          rw [h0, mul_zero, zero_add] at huv
          have hv0 : v ≠ 0 := fun h => one_ne_zero (by rw [h, zero_mul] at huv; exact huv.symm)
          have := natDegree_mul hv0 hg0; rw [huv, natDegree_one] at this; omega
        have hr_le : r.natDegree ≤ g.natDegree := by
          by_contra hgt; push Not at hgt
          have hle1 : r.natDegree ≤ g.natDegree + 1 := by
            dsimp [r]
            refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
            · rw [show ((b : ℤ) : ℚ[X]) = C (b : ℚ) by simp]
              exact le_trans (natDegree_C_mul_le _ f) (by omega)
            · by_cases ha0 : a = 0
              · simp [ha0]
              · rw [show (a : ℚ[X]) = C (a : ℚ) by simp, mul_assoc]
                refine le_trans (natDegree_C_mul_le _ (epsP * g)) ?_
                have heps_d : epsP.natDegree = 1 := by
                  unfold epsP; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2];
                    exact natDegree_X_add_C 2
                have heps0 : epsP ≠ 0 := fun h => by simp [h] at heps_d
                rw [natDegree_mul heps0 hg0, heps_d]; omega
          have hrd : r.natDegree = g.natDegree + 1 := by omega
          have hrc : r.coeff (g.natDegree + 1) = 0 := by
            dsimp [r]
            rw [coeff_sub, show ((b : ℤ) : ℚ[X]) = C (b : ℚ) by simp, coeff_C_mul,
              ← hdf, coeff_natDegree, hdf, show (a : ℚ[X]) = C (a : ℚ) by simp,
              mul_assoc, coeff_C_mul]
            have heg : (epsP * g).coeff (g.natDegree + 1) = g.leadingCoeff := by
              unfold epsP
              rw [add_mul, mul_comm X g, coeff_add, coeff_mul_X, coeff_natDegree,
                show (2 : ℚ[X]) = C 2 from map_ofNat C 2,
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_C_mul_le 2 g) (by omega)),
                add_zero]
            rw [heg, hg_monic.leadingCoeff, mul_one, hbc, sub_self]
          exact leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, hrd, hrc])
        have hr_shift : ∀ (p q : ℚ[X]), (p ≠ 0 ∨ q ≠ 0) → InOrbitQ p q →
            ∀ k : ℤ, InOrbitQ (p * g + (k : ℚ[X]) * r * q) (g * q) := by
          intro p q hpq horb k
          have h := hshift p q hpq horb (k * (b : ℤ)) (-(k * a))
          have heq : p * g + ((k * (b : ℤ) : ℤ) : ℚ[X]) * f * q +
              ((-(k * a) : ℤ) : ℚ[X]) * epsP * g * q = p * g + (k : ℚ[X]) * r * q := by
            dsimp [r]; push_cast; ring
          rwa [heq] at h
        have hr_orb : InOrbitQ r g := by
          simpa using hr_shift 0 1 (Or.inr one_ne_zero) hin0 1
        have hrd : r.natDegree = g.natDegree := by
          rcases hdeg_inv r g hr0 hg0 hr_orb with h | h
          · exact h
          · omega
        exact ⟨r, hr0, hrd, hcop_r, hr_shift⟩
    rcases hex_r with ⟨r, hr0, hrd, _, hr_shift⟩
    -- Write r.leadingCoeff = num / den with den > 0, num ≠ 0; choose sign so k₀ * r has lc = u >
    -- 0.
    set c : ℚ := r.leadingCoeff
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hr0
    have hex_ku : ∃ (k₀ : ℤ) (u : ℕ), k₀ ≠ 0 ∧ 1 ≤ u ∧ (k₀ : ℚ) * c = -(u : ℚ) := by
      by_cases hpos : 0 < c.num
      · have hdp := c.den_pos; refine ⟨-(c.den : ℤ), c.num.natAbs, by omega, ?_, ?_⟩
        · omega
        · push_cast
          have h1 : (c.num.natAbs : ℚ) = (c.num : ℚ) := by
            have : ((c.num.natAbs : ℤ) : ℚ) = (c.num : ℚ) :=
            congr_arg Int.cast (Int.natAbs_of_nonneg hpos.le); simpa using this
          rw [h1, neg_mul, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
      · have hneg : c.num < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (Rat.num_ne_zero.mpr hc0)
        have hdp := c.den_pos; refine ⟨(c.den : ℤ), c.num.natAbs, by omega, by omega, ?_⟩
        push_cast
        have h1 : (c.num.natAbs : ℚ) = -(c.num : ℚ) := by
          have : ((c.num.natAbs : ℤ) : ℚ) = ((-c.num : ℤ) : ℚ) :=
            congr_arg Int.cast (Int.ofNat_natAbs_of_nonpos hneg.le)
          simpa using this
        rw [h1, neg_neg, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
    rcases hex_ku with ⟨k₀, u, _, hu1, hk₀c⟩
    let m : ℕ := 2 * g.natDegree + 4
    have hm_pos : 1 ≤ m := by omega
    have hmu1 : 1 ≤ m * u := Nat.mul_pos (by omega) (by omega)
    obtain ⟨w, A, B, ⟨s, hs, hw⟩, hA, hB, hcopAB, hdAB, hdB, hlB, hlA⟩ :=
      exists_cusp_for_pos_nat (m * u) hmu1
    have hB_gt : g.natDegree < B.natDegree := by
      have : m ≤ m * u := Nat.le_mul_of_pos_right m (by omega)
      omega
    have hAB_orb : InOrbitQ A B := ⟨w, by rw [hw]; dsimp; ring⟩
    have hcancel_orb := hr_shift A B (Or.inl hA) hAB_orb ((m : ℤ) * k₀)
    set num := A * g + (((m : ℤ) * k₀ : ℤ) : ℚ[X]) * r * B
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hAg : A * g = (-(((m : ℤ) * k₀ : ℤ) : ℚ[X]) * r) * B := by
        dsimp [num] at h0; linear_combination h0
      have hdvd : B ∣ g := by
        refine IsCoprime.dvd_of_dvd_mul_left hcopAB.symm ?_
        exact ⟨-(((m : ℤ) * k₀ : ℤ) : ℚ[X]) * r, by rw [hAg]; ring⟩
      exact absurd (Polynomial.natDegree_le_of_dvd hdvd hg0) (by omega)
    have hnum_lt : num.natDegree < (g * B).natDegree := by
      have hd_gB : (g * B).natDegree = g.natDegree + B.natDegree := natDegree_mul hg0 hB
      have hle : num.natDegree ≤ g.natDegree + B.natDegree := by
        dsimp [num]
        refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · rw [natDegree_mul hA hg0, hdAB, add_comm]
        · rw [mul_assoc, show (((m : ℤ) * k₀ : ℤ) : ℚ[X]) = C (((m : ℤ) * k₀ : ℤ) : ℚ) by simp]
          refine le_trans (natDegree_C_mul_le _ (r * B)) ?_
          rw [natDegree_mul hr0 hB, hrd]
      have htop : num.coeff (g.natDegree + B.natDegree) = 0 := by
        dsimp [num]
        have hd1 : (A * g).natDegree = g.natDegree + B.natDegree := by
          rw [natDegree_mul hA hg0, hdAB, add_comm]
        have hd2 : (r * B).natDegree = g.natDegree + B.natDegree := by
          rw [natDegree_mul hr0 hB, hrd]
        rw [coeff_add, ← hd1, coeff_natDegree, leadingCoeff_mul, hlA, hg_monic.leadingCoeff,
          hd1, mul_assoc, show (((m : ℤ) * k₀ : ℤ) : ℚ[X]) = C (((m : ℤ) * k₀ : ℤ) : ℚ) by simp,
          coeff_C_mul, ← hd2, coeff_natDegree, leadingCoeff_mul, hlB]
        push_cast
        have : (m : ℚ) * ((k₀ : ℚ) * c) = -((m : ℚ) * (u : ℚ)) := by rw [hk₀c]; ring
        change (m : ℚ) * (u : ℚ) * 1 + (m : ℚ) * (k₀ : ℚ) * (c * 1) = 0
        linarith
      rw [hd_gB]
      refine lt_of_le_of_ne hle fun heq => leadingCoeff_ne_zero.mpr hnum_ne ?_
      rw [leadingCoeff, heq, htop]
    rcases hdeg_inv num (g * B) hnum_ne (mul_ne_zero hg0 hB) hcancel_orb with h | h <;> omega
  -- Hence `g = 1`!
  have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hdg0
  subst hg1
  have hdf_le : f.natDegree ≤ 1 := by
    rcases hdeg_inv f 1 hf0 one_ne_zero hfg_orb with h | h <;> simp [natDegree_one] at h <;> omega
  -- Evaluate `k * f` at `X = -2` for `k = 1, 3`: both lie in `{0, 1, 2}`, forcing `f.eval (-2) =
  -- 0`.
  have hev_in : ∀ k : ℤ, ((k : ℚ) * f.eval (-2) = 0) ∨
      ((k : ℚ) * f.eval (-2) = 1) ∨ ((k : ℚ) * f.eval (-2) = 2) := by
    intro k
    have hk_orb : InOrbitQ ((k : ℚ[X]) * f) 1 := by
      simpa using hshift 0 1 (Or.inr one_ne_zero) hin0 k 0
    have hdvd_ev : ∀ p : ℚ[X], epsP ^ 2 ∣ p → p.eval (-2) = 0 := by
      intro p ⟨q, hq⟩; rw [hq]; simp [epsP]
    rcases hmod_inv ((k : ℚ[X]) * f) hk_orb with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · have := hdvd_ev _ hm; rw [eval_sub, eval_mul, eval_intCast] at this; simp [epsP] at this;
      exact Or.inl (by rcases this with rfl | h0 <;> simp [*])
    · have := hdvd_ev _ hm; simp [epsP] at this; exact Or.inr (Or.inl (by linarith))
    · have := hdvd_ev _ hm; simp [epsP] at this; exact Or.inr (Or.inr (by linarith))
  have hfev0 : f.eval (-2) = 0 := by
    rcases hev_in 1 with h1 | h1 | h1 <;> rcases hev_in 3 with h3 | h3 | h3 <;>
      norm_num at h1 h3 <;> linarith
  -- Since `deg f ≤ 1` and `f(-2) = 0`, `f = C r * epsP` for some `r : ℚ`.
  have hdvd_f : epsP ∣ f := by
    rw [show epsP = X - C (-2 : ℚ) by unfold epsP; rw [map_neg, map_ofNat, sub_neg_eq_add],
      dvd_iff_isRoot]
    exact hfev0
  rcases hdvd_f with ⟨q, hfq⟩
  have hq0 : q ≠ 0 := fun h => hf0 (by simp [hfq, h])
  have heps_d : epsP.natDegree = 1 := by
    unfold epsP; rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2]; exact natDegree_X_add_C 2
  have heps0 : epsP ≠ 0 := fun h => by simp [h] at heps_d
  have hqd : q.natDegree = 0 := by
    have := natDegree_mul heps0 hq0; rw [← hfq, heps_d] at this; omega
  have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqd
  set r : ℚ := q.coeff 0
  have hf_eq : f = C r * epsP := by rw [hfq, hqC, mul_comm]
  -- Apply `hmod_inv f`: only the first branch `epsP² ∣ f - m * epsP` holds, giving `r = m`!
  refine ⟨rfl, ?_⟩
  rcases hmod_inv f hfg_orb with ⟨m, k, hk⟩ | ⟨m, k, hk⟩ | ⟨m, k, hk⟩
  · refine ⟨m, ?_⟩
    have hsub : C (r - (m : ℚ)) * epsP = epsP ^ 2 * k := by
      rw [map_sub, sub_mul, ← hf_eq, map_intCast]; exact hk
    have hrm : C (r - (m : ℚ)) = epsP * k :=
      mul_right_cancel₀ heps0 (by rw [hsub]; ring)
    have hrm0 : r - (m : ℚ) = 0 := by
      by_contra hne
      have hk0 : k ≠ 0 := fun h => hne (by
        have := congr_arg (fun p : ℚ[X] => p.coeff 0) hrm; simp [h] at this; exact this)
      have := congr_arg natDegree hrm
      rw [natDegree_C, natDegree_mul heps0 hk0, heps_d] at this; omega
    have hr_eq : r = (m : ℚ) := sub_eq_zero.mp hrm0
    rw [hf_eq, hr_eq, map_intCast]
  · exfalso
    have := congr_arg (eval (-2)) hk; simp [epsP, hfev0] at this
  · exfalso
    have := congr_arg (eval (-2)) hk; simp [epsP, hfev0] at this

private lemma isKQuasiconformalH_refl :
    IsKQuasiconformalH 1 (Homeomorph.refl UpperHalfPlane) := by
  refine ⟨le_rfl, id, fun _ => rfl, ?_, Filter.Eventually.of_forall fun z => ?_⟩
  · intro x₁ x₂ y₁ y₂ _ _ _
    refine ⟨Filter.Eventually.of_forall fun y ε hε => ⟨ε, hε, fun m a b hab _ hsum => ?_⟩,
      Filter.Eventually.of_forall fun x ε hε => ⟨ε, hε, fun m a b hab _ hsum => ?_⟩⟩
    · have hterm : ∀ k, ‖((b k : ℂ) + (y : ℂ) * Complex.I) -
          ((a k : ℂ) + (y : ℂ) * Complex.I)‖ = b k - a k := by
        intro k
        have : ((b k : ℂ) + (y : ℂ) * Complex.I) - ((a k : ℂ) + (y : ℂ) * Complex.I) =
            ((b k - a k : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hab k).2.1)]
      have : (∑ k,
        ‖((b k : ℂ) + (y : ℂ) * Complex.I) - ((a k : ℂ) + (y : ℂ) * Complex.I)‖) = ∑ k,
        (b k - a k) := Finset.sum_congr rfl fun k _ => hterm k
      dsimp only [id]; rwa [this]
    · have hterm : ∀ k, ‖((x : ℂ) + (b k : ℂ) * Complex.I) -
          ((x : ℂ) + (a k : ℂ) * Complex.I)‖ = b k - a k := by
        intro k
        have : ((x : ℂ) + (b k : ℂ) * Complex.I) - ((x : ℂ) + (a k : ℂ) * Complex.I) =
            ((b k - a k : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (hab k).2.1)]
      have : (∑ k,
        ‖((x : ℂ) + (b k : ℂ) * Complex.I) - ((x : ℂ) + (a k : ℂ) * Complex.I)‖) = ∑ k,
        (b k - a k) := Finset.sum_congr rfl fun k _ => hterm k
      dsimp only [id]; rwa [this]
  · refine ⟨ContinuousLinearMap.id ℝ ℂ, hasFDerivAt_id z, ?_, ?_⟩
    · simp [LinearMap.det_id]
    · simp [ContinuousLinearMap.norm_id, LinearMap.det_id]

/-! ### 2. `SL(2, ℝ)` action on `ℍ`: exact real/imaginary formulas, discreteness, Shimizu -/

private lemma sl2_smul_coe (A : SL2R) (z : UpperHalfPlane) :
    ((A • z : UpperHalfPlane) : ℂ) =
      (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
      (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]; rfl

private lemma sl2_denom_normSq (A : SL2R) (z : UpperHalfPlane) :
    let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    0 < (c * (z : ℂ).re + d) ^ 2 + (c * (z : ℂ).im) ^ 2 := by
  intro c d
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by intro hd0; have := sl2_det A; simp [c, d, hc, hd0] at this
    simp [hc, sq_pos_of_ne_zero hd]
  · have : 0 < (c * (z : ℂ).im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne')
    positivity

private lemma sl2_smul_re_im (A : SL2R) (z : UpperHalfPlane) :
    let a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let x := (z : ℂ).re
    let y := (z : ℂ).im
    let D := (c * x + d) ^ 2 + (c * y) ^ 2
    ((A • z : UpperHalfPlane) : ℂ).re = ((a * x + b) * (c * x + d) + a * c * y ^ 2) / D ∧
    ((A • z : UpperHalfPlane) : ℂ).im = y / D := by
  intro a b c d x y D
  have hD : 0 < D := sl2_denom_normSq A z
  have hdet : a * d - b * c = 1 := sl2_det A
  have hcoe := sl2_smul_coe A z
  set w : ℂ := (c : ℂ) * (z : ℂ) + (d : ℂ)
  have hw_re : w.re = c * x + d := by simp [w, x]
  have hw_im : w.im = c * y := by simp [w, y]
  have hw_ns : Complex.normSq w = D := by
    rw [Complex.normSq_apply, hw_re, hw_im]; dsimp [D]; ring
  set u : ℂ := (a : ℂ) * (z : ℂ) + (b : ℂ)
  have hu_re : u.re = a * x + b := by simp [u, x]
  have hu_im : u.im = a * y := by simp [u, y]
  rw [hcoe]
  change (u / w).re = _ ∧ (u / w).im = _
  rw [Complex.div_re, Complex.div_im, hw_ns, hu_re, hu_im, hw_re, hw_im]
  constructor
  · ring
  · have : a * y * (c * x + d) / D - (a * x + b) * (c * y) / D =
        ((a * d - b * c) * y) / D := by ring
    rw [this, hdet, one_mul]

private lemma sl2_neg_smul (A : SL2R) (z : UpperHalfPlane) : (-A) • z = A • z := by
  ext
  rw [sl2_smul_coe, sl2_smul_coe]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg]
  have h1 : (-(((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ)) * (z : ℂ) +
      -(((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ))) =
      -((((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ))) := by ring
  have h2 : (-(((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ)) * (z : ℂ) +
      -(((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ))) =
      -((((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ))) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Discreteness criterion: if an open set `D ⊆ ℍ` is nonempty and disjoint from all nontrivial
`Γ`-translates of itself, then `Γ` is Fuchsian (discrete in `SL(2, ℝ) ⊆ M₂(ℝ)`). -/
private lemma isFuchsian_of_disjoint_open {Γ : Subgroup PSL2R} {D : Set UpperHalfPlane}
    (hD_open : IsOpen D) {z₀ : UpperHalfPlane} (hz₀ : z₀ ∈ D)
    (hdisj : ∀ γ ∈ Γ, γ ≠ 1 → Disjoint (pslImageH γ D) D)
    (hmk1 : ∀ A : SL2R, mkPSL A = 1 → A = 1 ∨ A = -1) :
    IsFuchsian Γ := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {M | ∃ A : SL2R, (A : Matrix (Fin 2) (Fin 2) ℝ) = M ∧ mkPSL A ∈ Γ}
  rw [IsFuchsian, discreteTopology_iff_isOpen_singleton]
  rintro ⟨M₀, A₀, rfl, hA₀⟩
  -- Define continuous map `Φ : M₂(ℝ) → ℂ`, `M ↦ (M₀₀ z₀ + M₀₁) / (M₁₀ z₀ + M₁₁)`.
  let numF : Matrix (Fin 2) (Fin 2) ℝ → ℂ := fun M =>
    ((M 0 0 : ℂ) * (z₀ : ℂ) + (M 0 1 : ℂ))
  let denF : Matrix (Fin 2) (Fin 2) ℝ → ℂ := fun M =>
    ((M 1 0 : ℂ) * (z₀ : ℂ) + (M 1 1 : ℂ))
  have hnum_cont : Continuous numF := by
    refine ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_apply 0))).mul
      continuous_const).add
      (Complex.continuous_ofReal.comp ((continuous_apply 1).comp (continuous_apply 0)))
  have hden_cont : Continuous denF := by
    refine ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp (continuous_apply 1))).mul
      continuous_const).add
      (Complex.continuous_ofReal.comp ((continuous_apply 1).comp (continuous_apply 1)))
  -- Open set `DC ⊆ ℂ` corresponding to `D`.
  have hH_open : IsOpen ({w : ℂ | 0 < w.im} : Set ℂ) :=
    isOpen_lt continuous_const Complex.continuous_im
  have hDC_open : IsOpen (toComplexSet D) := by
    rw [isOpen_induced_iff] at hD_open
    rcases hD_open with ⟨V, hV, rfl⟩
    have hsub : toComplexSet ((fun z : UpperHalfPlane => (z : ℂ)) ⁻¹' V) =
        V ∩ {w : ℂ | 0 < w.im} := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.im_pos⟩
      · rintro ⟨hwV, hwim⟩; exact ⟨⟨w, hwim⟩, hwV, rfl⟩
    rw [hsub]; exact hV.inter hH_open
  -- Open neighborhood of `I₂` in `M₂(ℝ)` separating `I₂` from `-I₂` and mapping `z₀` into `D`.
  let U₁ : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {M | denF M ≠ 0 ∧ numF M / denF M ∈ toComplexSet D} ∩ {M | (0 : ℝ) < M 0 0}
  have hU₁_open : IsOpen U₁ := by
    refine IsOpen.inter ?_ (isOpen_lt continuous_const
      ((continuous_apply 0).comp (continuous_apply 0)))
    have hne_open : IsOpen {M : Matrix (Fin 2) (Fin 2) ℝ | denF M ≠ 0} :=
      isOpen_ne_fun hden_cont continuous_const
    rw [isOpen_iff_mem_nhds]
    intro M ⟨hden, hmem⟩
    have hcontAt : ContinuousAt (fun N => numF N / denF N) M :=
      hnum_cont.continuousAt.div hden_cont.continuousAt hden
    filter_upwards [hne_open.mem_nhds hden, hcontAt.preimage_mem_nhds (hDC_open.mem_nhds hmem)]
      with N hN1 hN2 using ⟨hN1, hN2⟩
  -- Pull back `U₁` by left multiplication `M ↦ ↑(A₀⁻¹) * M`.
  let L : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun M => ((A₀⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * M
  have hL_cont : Continuous L := Continuous.matrix_mul continuous_const continuous_id
  rw [isOpen_induced_iff]
  refine ⟨L ⁻¹' U₁, hU₁_open.preimage hL_cont, ?_⟩
  ext ⟨M, A, rfl, hA⟩
  simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · rintro ⟨⟨_, hmem⟩, hpos⟩
    set B : SL2R := A₀⁻¹ * A
    have hLB : L (A : Matrix (Fin 2) (Fin 2) ℝ) = (B : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    rw [hLB] at hmem hpos
    have hBz : B • z₀ ∈ D := by
      rcases hmem with ⟨w, hwD, hw_eq⟩
      have : w = B • z₀ := UpperHalfPlane.ext (hw_eq.trans (sl2_smul_coe B z₀).symm)
      exact this ▸ hwD
    have hBΓ : mkPSL B ∈ Γ := by
      simp only [B, map_mul, map_inv]; exact Γ.mul_mem (Γ.inv_mem hA₀) hA
    have hB1 : mkPSL B = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (mkPSL B) hBΓ hne) ⟨B, rfl, z₀, hz₀, rfl⟩ hBz
    rcases hmk1 B hB1 with hBeq | hBeq
    · have : A = A₀ := by
        calc A = A₀ * B := by simp [B]
          _ = A₀ := by rw [hBeq, mul_one]
      rw [this]
    · exfalso; rw [hBeq] at hpos; simp at hpos; linarith
  · intro h
    have hL1 : L (A : Matrix (Fin 2) (Fin 2) ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [h]; exact congr_arg Subtype.val (inv_mul_cancel A₀)
    simp only [U₁, mem_inter_iff, mem_ofPred_eq, hL1]
    refine ⟨⟨by simp [denF], ?_⟩, by simp⟩
    exact ⟨z₀, hz₀, by simp [numF, denF]⟩

/-- Shimizu's lemma: if `Γ` is Fuchsian and contains `mkPSL [[1, -L], [0, 1]]` with `L > 0`,
then every `A ∈ SL(2, ℝ)` with `mkPSL A ∈ Γ` and `A₁₀ ≠ 0` satisfies `1 / L ≤ |A₁₀|`. -/
private lemma shimizu_bound {Γ : Subgroup PSL2R} (hF : IsFuchsian Γ) {L : ℝ} (hL : 0 < L)
    (hT : mkPSL (mkSL2 1 (-L) 0 1 (by ring)) ∈ Γ)
    {A : SL2R} (hA : mkPSL A ∈ Γ) (hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    1 / L ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0| := by
  by_contra hlt
  push Not at hlt
  let T : SL2R := mkSL2 1 (-L) 0 1 (by ring)
  -- Sequence `B_{k+1} = B_k * T * B_k⁻¹` in `Γ` converging to `I₂` with `(B_k)₁₀ ≠ 0`!
  let seq : ℕ → SL2R := fun k => Nat.rec A (fun _ B => B * T * B⁻¹) k
  have hseq_mem : ∀ k, mkPSL (seq k) ∈ Γ := by
    intro k; induction k with
    | zero => exact hA
    | succ n ih =>
      change mkPSL (seq n * T * (seq n)⁻¹) ∈ Γ
      rw [map_mul, map_mul, map_inv]
      exact Γ.mul_mem (Γ.mul_mem ih hT) (Γ.inv_mem ih)
  -- Explicit formula for `B * T * B⁻¹`: since `det B = 1`, `B⁻¹ = [[d, -b], [-c, a]]`,
  -- so `B * T * B⁻¹ = [[1 + L a c, -L a²], [L c², 1 - L a c]]`!
  have hstep_entries : ∀ B : SL2R,
      let a := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let c := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      ((B * T * B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 + L * a * c ∧
      ((B * T * B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -L * a ^ 2 ∧
      ((B * T * B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = L * c ^ 2 ∧
      ((B * T * B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 - L * a * c := by
    intro B a c
    set b := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    set d := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    have hdet : a * d - b * c = 1 := sl2_det B
    have hBinv : B⁻¹ = mkSL2 d (-b) (-c) a (by linarith) := by
      apply mul_left_cancel (a := B)
      rw [mul_inv_cancel]
      apply Subtype.ext; ext i j
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
        ((B : Matrix (Fin 2) (Fin 2) ℝ) * !![d, -b; -c, a]) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] <;> linarith
    have hmat : ((B * T * B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) =
        (B : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), -L; 0, 1] * !![d, -b; -c, a] := by
      rw [hBinv]; rfl
    rw [hmat]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [a, b, c, d] at hdet; linarith
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [a, b, c, d] at hdet; linarith
  set r : ℝ := L * |(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0|
  have hr0 : 0 < r := mul_pos hL (abs_pos.mpr hc)
  have hr1 : r < 1 := by
    have h' : |(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0| * L < 1 := by
      have := mul_lt_mul_of_pos_right hlt hL
      rwa [one_div, inv_mul_cancel₀ hL.ne'] at this
    dsimp [r]; linarith
  have hc_pow : ∀ k, L * |(seq k).1 1 0| = r ^ (2 ^ k) := by
    intro k; induction k with
    | zero => change L * |(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0| = r ^ 1; rw [pow_one]
    | succ n ih =>
      have hc1 := (hstep_entries (seq n)).2.2.1
      change L * |(seq n * T * (seq n)⁻¹).1 1 0| = _
      rw [hc1, abs_mul, abs_of_pos hL, abs_sq]
      calc L * (L * (seq n).1 1 0 ^ 2)
          = (L * |(seq n).1 1 0|) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
        _ = (r ^ (2 ^ n)) ^ 2 := by rw [ih]
        _ = r ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]
  -- Bound `|a_k| ≤ 2` for all `k ≥ 1` (since `|a_{k+1}| ≤ 1 + |a_k| * r^{2^k} ≤ 2` once `r^{2^k}
  -- ≤ 1/2`)!
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hr1
  have hr_half : ∀ k ≥ k₀, r ^ (2 ^ k) ≤ 1 / 2 := by
    intro k hk
    have hkn : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact le_trans (pow_le_pow_of_le_one hr0.le hr1.le (le_trans hk hkn)) hk₀.le
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (|(seq k₀).1 0 0|)
  let M : ℝ := max 2 (k₁ : ℝ)
  have ha_le : ∀ n, |(seq (k₀ + n)).1 0 0| ≤ M := by
    intro n; induction n with
    | zero => simp only [add_zero]; exact le_trans hk₁.le (le_max_right _ _)
    | succ m ih =>
      have ha1 := (hstep_entries (seq (k₀ + m))).1
      rw [Nat.add_succ]
      change |(seq (k₀ + m) * T * (seq (k₀ + m))⁻¹).1 0 0| ≤ M
      rw [ha1]
      have hterm : |L * (seq (k₀ + m)).1 0 0 *
          (seq (k₀ + m)).1 1 0| ≤ M / 2 := by
        rw [mul_right_comm, abs_mul, abs_mul, abs_of_pos hL, hc_pow]
        have hh := hr_half (k₀ + m) (Nat.le_add_right _ _)
        have hrnn : 0 ≤ r ^ (2 ^ (k₀ + m)) := pow_nonneg hr0.le _
        have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left 2 _)
        nlinarith
      have htri : |1 + L * (seq (k₀ + m)).1 0 0 *
          (seq (k₀ + m)).1 1 0| ≤ 1 + M / 2 := by
        have h1 := abs_add_le (1 : ℝ) (L * (seq (k₀ + m)).1 0 0 * (seq (k₀ + m)).1 1 0)
        rw [abs_of_pos one_pos] at h1; linarith
      have hM2 : (2 : ℝ) ≤ M := le_max_left 2 _
      linarith
  have h2pow : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) tendsto_id
  have hrtend : Tendsto (fun n : ℕ => r ^ (2 ^ (k₀ + n))) atTop (nhds 0) := by
    have hadd : Tendsto (fun n : ℕ => k₀ + n) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat k₀
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (h2pow.comp hadd)
  have hatend : Tendsto (fun n : ℕ => (seq (k₀ + n + 1)).1 0 0)
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => (seq (k₀ + n + 1)).1 0 0 - 1) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using hrtend.const_mul M)
      have ha1 := (hstep_entries (seq (k₀ + n))).1
      change ‖(seq (k₀ + n) * T * (seq (k₀ + n))⁻¹).1 0 0 - 1‖ ≤ _
      rw [ha1, add_sub_cancel_left, Real.norm_eq_abs,
        show L * (seq (k₀ + n)).1 0 0 * (seq (k₀ + n)).1 1 0 =
          (seq (k₀ + n)).1 0 0 * (L * (seq (k₀ + n)).1 1 0) by ring,
        abs_mul, abs_mul, abs_of_pos hL, hc_pow]
      exact mul_le_mul_of_nonneg_right (ha_le n) (by positivity)
    simpa using h0.const_add 1
  have hdtend : Tendsto (fun n : ℕ => (seq (k₀ + n + 1)).1 1 1)
      atTop (nhds 1) := by
    have : (fun n : ℕ => (seq (k₀ + n + 1)).1 1 1) =
        fun n => 2 - (seq (k₀ + n + 1)).1 0 0 := by
      ext n
      have h1 := (hstep_entries (seq (k₀ + n))).1
      have h4 := (hstep_entries (seq (k₀ + n))).2.2.2
      change (seq (k₀ + n) * T * (seq (k₀ + n))⁻¹).1 1 1 =
        2 - (seq (k₀ + n) * T * (seq (k₀ + n))⁻¹).1 0 0
      rw [h1, h4]; ring
    rw [this]
    have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub hatend
    norm_num at hsub; exact hsub
  have hbtend : Tendsto (fun n : ℕ => (seq (k₀ + n + 2)).1 0 1)
      atTop (nhds (-L)) := by
    have : (fun n : ℕ => (seq (k₀ + n + 2)).1 0 1) =
        fun n => -L * (seq (k₀ + n + 1)).1 0 0 ^ 2 := by
      ext n; exact (hstep_entries (seq (k₀ + n + 1))).2.1
    rw [this]; simpa using (hatend.pow 2).const_mul (-L)
  have hctend : Tendsto (fun n : ℕ => (seq (k₀ + n + 2)).1 1 0)
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have : (fun n : ℕ => ‖(seq (k₀ + n + 2)).1 1 0‖) =
        fun n => L⁻¹ * r ^ (2 ^ (k₀ + n + 2)) := by
      ext n; rw [Real.norm_eq_abs, ← hc_pow, inv_mul_cancel_left₀ hL.ne']
    rw [this]
    have hr2 : Tendsto (fun n : ℕ => r ^ (2 ^ (k₀ + (n + 2)))) atTop (nhds 0) :=
      hrtend.comp (tendsto_add_atTop_nat 2)
    simpa [add_assoc] using hr2.const_mul L⁻¹
  have hMtend : Tendsto (fun n : ℕ => (seq (k₀ + n + 2)).1)
      atTop (nhds (T : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · change Tendsto (fun n : ℕ => (seq (k₀ + n + 2)).1 0 0) atTop (nhds (T.1 0 0))
      have heq : (fun n : ℕ => (seq (k₀ + n + 2)).1 0 0) =
          (fun n : ℕ => (seq (k₀ + (n + 1) + 1)).1 0 0) :=
        funext fun n => congr_arg (fun t => (seq t).1 0 0)
          (show k₀ + n + 2 = k₀ + (n + 1) + 1 by omega)
      rw [heq]; simpa [Function.comp_def, T, mkSL2] using hatend.comp (tendsto_add_atTop_nat 1)
    · simpa [T, mkSL2] using hbtend
    · simpa [T, mkSL2] using hctend
    · change Tendsto (fun n : ℕ => (seq (k₀ + n + 2)).1 1 1) atTop (nhds (T.1 1 1))
      have heq : (fun n : ℕ => (seq (k₀ + n + 2)).1 1 1) =
          (fun n : ℕ => (seq (k₀ + (n + 1) + 1)).1 1 1) :=
        funext fun n => congr_arg (fun t => (seq t).1 1 1)
          (show k₀ + n + 2 = k₀ + (n + 1) + 1 by omega)
      rw [heq]; simpa [Function.comp_def, T, mkSL2] using hdtend.comp (tendsto_add_atTop_nat 1)
  -- Contradicts discreteness of `Γ` at `T`!
  rw [IsFuchsian, discreteTopology_iff_isOpen_singleton] at hF
  have hopen := hF ⟨(T : Matrix (Fin 2) (Fin 2) ℝ), T, rfl, hT⟩
  rw [isOpen_induced_iff] at hopen
  rcases hopen with ⟨U, hU, hUeq⟩
  have hTU : (T : Matrix (Fin 2) (Fin 2) ℝ) ∈ U := by
    have : (⟨(T : Matrix (Fin 2) (Fin 2) ℝ), T, rfl, hT⟩ :
        {M : Matrix (Fin 2) (Fin 2) ℝ | ∃ B : SL2R, (B : Matrix (Fin 2) (Fin 2) ℝ) = M ∧
          mkPSL B ∈ Γ}) ∈
        Subtype.val ⁻¹' U := by rw [hUeq]; rfl
    exact this
  obtain ⟨n, hn⟩ := (hMtend.eventually (hU.mem_nhds hTU)).exists
  have hmem : (⟨(seq (k₀ + n + 2)).1,
      seq (k₀ + n + 2), rfl, hseq_mem (k₀ + n + 2)⟩ :
      {M : Matrix (Fin 2) (Fin 2) ℝ | ∃ B : SL2R, (B : Matrix (Fin 2) (Fin 2) ℝ) = M ∧
        mkPSL B ∈ Γ}) ∈
      Subtype.val ⁻¹' U := hn
  rw [hUeq, mem_singleton_iff, Subtype.mk.injEq] at hmem
  have hc0 : (seq (k₀ + n + 2)).1 1 0 = 0 := by
    rw [hmem]; simp [T, mkSL2]
  have hpos := pow_pos hr0 (2 ^ (k₀ + n + 2))
  rw [← hc_pow, hc0, abs_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Max-`Im` Ford lemma: if `Γ ≤ PSL(2, ℝ)` is Fuchsian, contains `T_L : z ↦ z + L` (`L > 0`),
and every `A` with `mkPSL A ∈ Γ` and `A₁₀ ≠ 0` satisfies `c₀ ≤ |A₁₀|` (`c₀ > 0`), then for
every `z ∈ ℍ` and `x₀ : ℝ` there exists `A ∈ SL(2, ℝ)` with `mkPSL A ∈ Γ`,
`x₀ ≤ (A • z).re ≤ x₀ + L`, and `∀ B, mkPSL B ∈ Γ → (B • z).im ≤ (A • z).im`! -/
private lemma exists_sl2_const_subseq {Γ : Subgroup PSL2R} (hF : IsFuchsian Γ)
    (Aseq : ℕ → SL2R) (hAΓ : ∀ n, mkPSL (Aseq n) ∈ Γ) (R : ℝ)
    (hbound : ∀ (n : ℕ) (i j : Fin 2), |(Aseq n : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ R) :
    ∃ (φ : ℕ → ℕ) (N : ℕ), StrictMono φ ∧ ∀ k, Aseq (φ (N + k)) = Aseq (φ N) := by
  -- Compactness of closed box `∀ i j, M i j ∈ Icc (-R) R` gives a convergent subsequence!
  -- Extract convergent subsequence via `(ℝ × ℝ) × (ℝ × ℝ)` (a `MetricSpace`)!
  let toTup : Matrix (Fin 2) (Fin 2) ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun M => ((M 0 0, M 0 1), (M 1 0, M 1 1))
  let Kbox : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Icc (-R) R ×ˢ Icc (-R) R) ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
  have hKcomp : IsCompact Kbox :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hmemK : ∀ n, toTup ((Aseq n : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Kbox := fun n =>
    ⟨⟨abs_le.mp (hbound n 0 0), abs_le.mp (hbound n 0 1)⟩,
     ⟨abs_le.mp (hbound n 1 0), abs_le.mp (hbound n 1 1)⟩⟩
  obtain ⟨t₀, _, φ, hφ_mono, hφ_tup⟩ := hKcomp.tendsto_subseq hmemK
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![t₀.1.1, t₀.1.2; t₀.2.1, t₀.2.2]
  have hφ_tend : Tendsto (fun n => ((Aseq (φ n) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ))
      atTop (nhds M₀) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h1 : Tendsto (fun n => (toTup ((Aseq (φ n) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)).1) atTop
      (nhds t₀.1) := (continuous_fst.tendsto t₀).comp hφ_tup
    have h2 : Tendsto (fun n => (toTup ((Aseq (φ n) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)).2) atTop
      (nhds t₀.2) := (continuous_snd.tendsto t₀).comp hφ_tup
    fin_cases i <;> fin_cases j
    · exact (continuous_fst.tendsto t₀.1).comp h1
    · exact (continuous_snd.tendsto t₀.1).comp h1
    · exact (continuous_fst.tendsto t₀.2).comp h2
    · exact (continuous_snd.tendsto t₀.2).comp h2
  have hdet0 : M₀.det = 1 := by
    have hcont : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) :=
      Continuous.matrix_det continuous_id
    have ht := (hcont.tendsto M₀).comp hφ_tend
    have hconst : (Matrix.det ∘ fun n => ((Aseq (φ n) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun _ => (1 : ℝ) := by ext n; exact (Aseq (φ n)).2
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  -- Wait: is `mkPSL ⟨M₀, hdet0⟩ ∈ Γ`? YES because every discrete subgroup of a topological group
 -- is CLOSED.
  -- Prove `mkPSL ⟨M₀, hdet0⟩ ∈ Γ` in 6 lines from `hF` at `1` using `(Aseq (φ n))⁻¹ * Aseq (φ
 -- (n+1)) → M₀⁻¹ * M₀ = 1`.
  let A₀ : SL2R := ⟨M₀, hdet0⟩
  have hinv_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => !![M 1 1, -M 0 1;
    -M 1 0, M 0 0]) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      dsimp <;> fun_prop
  have hsl2_inv : ∀ B : SL2R, ((B⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(B : Matrix (Fin 2) (Fin 2) ℝ) 1 1, -(B : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
         -(B : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0] := by
    intro B
    have hdet := sl2_det B
    suffices B⁻¹ = mkSL2 ((B : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
        (-(B : Matrix (Fin 2) (Fin 2) ℝ) 0 1) (-(B : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
        ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0) (by linarith) by rw [this]; rfl
    apply mul_left_cancel (a := B); rw [mul_inv_cancel]
    apply Subtype.ext; ext i j
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((B : Matrix (Fin 2) (Fin 2) ℝ) * !![(B : Matrix (Fin 2) (Fin 2) ℝ) 1 1,
      -(B : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
      -(B : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0]) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hdiff_tend : Tendsto (fun n =>
      (((Aseq (φ n))⁻¹ * Aseq (φ (n + 1)) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ))
      atTop (nhds (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have h1 : Tendsto (fun n => (((Aseq (φ n))⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ))
        atTop (nhds (((A₀⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ))) := by
      simp_rw [hsl2_inv]
      exact (hinv_cont.tendsto M₀).comp hφ_tend
    have h2 : Tendsto (fun n => (((Aseq (φ n))⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * ((Aseq (φ
      (n + 1)) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)) atTop (nhds (((A₀⁻¹ : SL2R) : Matrix (Fin 2)
      (Fin 2) ℝ) * M₀)) :=
      (continuous_mul.tendsto _).comp (h1.prodMk_nhds (hφ_tend.comp (tendsto_add_atTop_nat 1)))
    have hA0_mul : ((A₀⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * M₀ = 1 :=
      congr_arg Subtype.val (inv_mul_cancel A₀)
    rw [hA0_mul] at h2; exact h2
  rw [IsFuchsian, discreteTopology_iff_isOpen_singleton] at hF
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp (hF ⟨1, 1, rfl, Γ.one_mem⟩)
  have h1U : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ U := by
    have : (⟨1, 1, rfl, Γ.one_mem⟩ :
        {M : Matrix (Fin 2) (Fin 2) ℝ |
          ∃ D : SL2R, (D : Matrix (Fin 2) (Fin 2) ℝ) = M ∧ mkPSL D ∈ Γ}) ∈
        Subtype.val ⁻¹' U := by rw [hUeq]; rfl
    exact this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiff_tend.eventually (hU.mem_nhds h1U))
  have hconst_seq : ∀ k, Aseq (φ (N + k)) = Aseq (φ N) := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      have hmem : (⟨(((Aseq (φ (N + m)))⁻¹ * Aseq (φ (N + m + 1)) : SL2R) :
          Matrix (Fin 2) (Fin 2) ℝ), _, rfl,
          by rw [map_mul, map_inv]; exact Γ.mul_mem (Γ.inv_mem (hAΓ _)) (hAΓ _)⟩ :
          {M : Matrix (Fin 2) (Fin 2) ℝ |
            ∃ D : SL2R, (D : Matrix (Fin 2) (Fin 2) ℝ) = M ∧ mkPSL D ∈ Γ}) ∈
          Subtype.val ⁻¹' U := hN (N + m) (Nat.le_add_right _ _)
      rw [hUeq, mem_singleton_iff, Subtype.mk.injEq] at hmem
      have h1 : (Aseq (φ (N + m)))⁻¹ * Aseq (φ (N + m + 1)) = 1 := Subtype.ext hmem
      have heq : Aseq (φ (N + m + 1)) = Aseq (φ (N + m)) := (inv_mul_eq_one.mp h1).symm
      rw [Nat.add_succ, heq, ih]
  exact ⟨φ, N, hφ_mono, hconst_seq⟩

private lemma exists_ford_max {Γ : Subgroup PSL2R} (hF : IsFuchsian Γ)
    {L c₀ : ℝ} (hL : 0 < L) (hc₀ : 0 < c₀)
    (hT : mkPSL (mkSL2 1 L 0 1 (by ring)) ∈ Γ)
    (hcb : ∀ A : SL2R, mkPSL A ∈ Γ → (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 →
      c₀ ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0|)
    (z : UpperHalfPlane) (x₀ : ℝ) :
    ∃ A : SL2R, mkPSL A ∈ Γ ∧ x₀ ≤ ((A • z : UpperHalfPlane) : ℂ).re ∧
      ((A • z : UpperHalfPlane) : ℂ).re ≤ x₀ + L ∧
      ∀ B : SL2R, mkPSL B ∈ Γ →
        ((B • z : UpperHalfPlane) : ℂ).im ≤ ((A • z : UpperHalfPlane) : ℂ).im := by
  let S : Set ℝ := {y | ∃ B : SL2R, mkPSL B ∈ Γ ∧ ((B • z : UpperHalfPlane) : ℂ).im = y}
  have hy0 : (z : ℂ).im ∈ S := ⟨1, Γ.one_mem, by simp⟩
  have hpos_y : 0 < (z : ℂ).im := z.im_pos
  have hbdd : BddAbove S := by
    refine ⟨max (z : ℂ).im (1 / (c₀ ^ 2 * (z : ℂ).im)), ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    rw [(sl2_smul_re_im B z).2]
    set c := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    set d := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    by_cases hc : c = 0
    · have hdet := sl2_det B; simp only [c, hc, mul_zero, sub_zero] at hdet
      -- `a * d = 1` doesn't force `|d| = 1`, wait: if `c = 0` and `|d| < 1`, then `B` is
      -- hyperbolic
      -- fixing `∞`! For a Fuchsian group with `T_L ∈ Γ`, Shimizu forces `|d| = 1`!
      have hd1 : d ^ 2 = 1 := by
        by_contra hne
        -- Conjugate `T_L` by `B` or `B⁻¹`: `[[a,b],[0,d]] [[1,L],[0,1]] [[d,-b],[0,a]] = [[1, a²
        -- L],[0,1]]`!
        have ha0 : (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 :=
          fun h => by rw [h, zero_mul] at hdet; norm_num at hdet
        have hd0 : d ≠ 0 := fun h => by dsimp [d] at h; rw [h, mul_zero] at hdet; norm_num at hdet
        have hlt1 : d ^ 2 < 1 ∨ (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 < 1 := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl h
          · right
            have : (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 * d ^ 2 = 1 := by nlinarith
            nlinarith [sq_nonneg ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
        have hkill : ∀ E : SL2R, mkPSL E ∈ Γ → (E : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 →
            (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 < 1 → False := by
          intro E hE hEc hEa
          set r := (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2
          have hr0 : 0 < r := by
            have hdE := sl2_det E; rw [hEc, mul_zero, sub_zero] at hdE
            exact sq_pos_of_ne_zero (fun h => by rw [h, zero_mul] at hdE; norm_num at hdE)
          let TL : SL2R := mkSL2 1 L 0 1 (by ring)
          let g : ℕ → SL2R := fun n => E ^ n * TL * (E ^ n)⁻¹
          have hg_up : ∀ n, ((E ^ n : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
              ((E ^ n : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
                (E : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ n := by
            intro n; induction n with
            | zero => simp
            | succ k ih =>
              rw [pow_succ]
              change (((E ^ k : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * (E : Matrix (Fin 2) (Fin 2)
                ℝ)) 1 0 = 0 ∧
                (((E ^ k : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) * (E : Matrix (Fin 2) (Fin 2) ℝ)) 0
                  0 = _
              rcases ih with ⟨ih1, ih2⟩
              simp only [Matrix.mul_apply, Fin.sum_univ_two]
              rw [ih1, ih2, hEc]; exact ⟨by ring, by rw [pow_succ]; ring⟩
          have hg_eq : ∀ n, g n = mkSL2 1 (r ^ n * L) 0 1 (by ring) := by
            intro n
            obtain ⟨hc_n, ha_n⟩ := hg_up n
            set En := E ^ n
            set an := (En : Matrix (Fin 2) (Fin 2) ℝ) 0 0
            set bn := (En : Matrix (Fin 2) (Fin 2) ℝ) 0 1
            set dn := (En : Matrix (Fin 2) (Fin 2) ℝ) 1 1
            have hdn : an * dn = 1 := by have := sl2_det En; rw [hc_n] at this; linarith
            have hinv : En⁻¹ = mkSL2 dn (-bn) 0 an (by linarith) := by
              apply mul_left_cancel (a := En); rw [mul_inv_cancel]
              apply Subtype.ext; ext i j
              change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
                ((En : Matrix (Fin 2) (Fin 2) ℝ) * !![dn, -bn; 0, an]) i j
              fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, an, bn, dn, hc_n] <;> linarith
            apply Subtype.ext; ext i j
            change ((En : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), L; 0, 1] *
              ((En⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ)) i j = !![(1 : ℝ), r ^ n * L; 0, 1] i j
            rw [hinv]
            have hrn : an ^ 2 = r ^ n := by rw [ha_n]; dsimp [r]; ring
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, mkSL2, an, bn, dn, hc_n]
            · exact hdn
            · dsimp [an] at hrn; linear_combination L * hrn
            · linarith [hdn]
          have htend : Tendsto (fun n => ((g n : SL2R) : Matrix (Fin 2) (Fin 2) ℝ))
              atTop (nhds (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
            refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
            have hr_z := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hEa).mul_const L
            fin_cases i <;> fin_cases j <;> simp [hg_eq, mkSL2]
            simpa using hr_z
          rw [IsFuchsian, discreteTopology_iff_isOpen_singleton] at hF
          have hopen := hF ⟨1, 1, rfl, Γ.one_mem⟩
          rw [isOpen_induced_iff] at hopen
          rcases hopen with ⟨U, hU, hUeq⟩
          have h1U : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ U := by
            have : (⟨1, 1, rfl, Γ.one_mem⟩ :
                {M : Matrix (Fin 2) (Fin 2) ℝ |
                  ∃ D : SL2R, (D : Matrix (Fin 2) (Fin 2) ℝ) = M ∧ mkPSL D ∈ Γ}) ∈
                Subtype.val ⁻¹' U := by rw [hUeq]; rfl
            exact this
          obtain ⟨n, hn⟩ := (htend.eventually (hU.mem_nhds h1U)).exists
          have hgΓ : mkPSL (g n) ∈ Γ := by
            simp only [g, map_mul, map_inv, map_pow]
            exact Γ.mul_mem (Γ.mul_mem (Γ.pow_mem hE n) hT) (Γ.inv_mem (Γ.pow_mem hE n))
          have hm : (⟨((g n : SL2R) : Matrix (Fin 2) (Fin 2) ℝ), g n, rfl, hgΓ⟩ :
              {M : Matrix (Fin 2) (Fin 2) ℝ |
                ∃ D : SL2R, (D : Matrix (Fin 2) (Fin 2) ℝ) = M ∧ mkPSL D ∈ Γ}) ∈
              Subtype.val ⁻¹' U := hn
          rw [hUeq, mem_singleton_iff, Subtype.mk.injEq] at hm
          have := congr_fun (congr_fun hm 0) 1
          simp [hg_eq, mkSL2] at this
          rcases this with ⟨h0, _⟩ | h0; · linarith
          · linarith
        rcases hlt1 with hdlt | halt
        · have hBinv : B⁻¹ = mkSL2 d (-(B : Matrix (Fin 2) (Fin 2) ℝ) 0 1) 0
              ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0) (by linarith) := by
            apply mul_left_cancel (a := B); rw [mul_inv_cancel]
            apply Subtype.ext; ext i j
            change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = ((B : Matrix (Fin 2) (Fin 2) ℝ) *
              !![d, -(B : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
                0, (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0]) i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, hc] <;> linarith
          exact hkill B⁻¹ (by rw [map_inv]; exact Γ.inv_mem hB)
            (by rw [hBinv]; rfl) (by rw [hBinv]; exact hdlt)
        · exact hkill B hB hc halt
      simp [hc, hd1]
    · refine le_trans ?_ (le_max_right _ _)
      have hcc : c₀ ^ 2 ≤ c ^ 2 := by
        have := hcb B hB hc
        calc c₀ ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ hc₀.le this 2
          _ = c ^ 2 := sq_abs c
      have hden : c₀ ^ 2 * (z : ℂ).im ^ 2 ≤ (c * (z : ℂ).re + d) ^ 2 + (c * (z : ℂ).im) ^ 2 := by
        calc c₀ ^ 2 * (z : ℂ).im ^ 2 ≤ c ^ 2 * (z : ℂ).im ^ 2 := by gcongr
          _ = (c * (z : ℂ).im) ^ 2 := by ring
          _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
      calc (z : ℂ).im / ((c * (z : ℂ).re + d) ^ 2 + (c * (z : ℂ).im) ^ 2)
          ≤ (z : ℂ).im / (c₀ ^ 2 * (z : ℂ).im ^ 2) :=
            div_le_div_of_nonneg_left hpos_y.le (by positivity) hden
        _ = 1 / (c₀ ^ 2 * (z : ℂ).im) := by field_simp
  -- Show `sSup S ∈ S` by compactness: if `B_n` has `Im(B_n • z) ≥ (z.im)/2`, shift `B_n` by
  -- `T_L^{m_n}`
  -- so `|Re(B_n' • z)| ≤ L`, then all 4 entries of `B_n'` are uniformly bounded, so by
  -- Bolzano-Weierstrass
  -- + discreteness of `Γ`, `S ∩ [z.im, ∞)` is FINITE (or has an attained maximum).
  let TL : SL2R := mkSL2 1 L 0 1 (by ring)
  have hTL_pow : ∀ m : ℤ, TL ^ m = mkSL2 1 ((m : ℝ) * L) 0 1 (by ring) := by
    have hmul : ∀ s t : ℝ, mkSL2 1 (s + t) 0 1 (by ring) =
        mkSL2 1 s 0 1 (by ring) * mkSL2 1 t 0 1 (by ring) := by
      intro s t; apply Subtype.ext; ext i j
      change !![(1 : ℝ), s + t; 0, 1] i j = (!![(1 : ℝ), s; 0, 1] * !![(1 : ℝ), t; 0, 1]) i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have hnat : ∀ k : ℕ, TL ^ k = mkSL2 1 ((k : ℝ) * L) 0 1 (by ring) := by
      intro k; induction k with
      | zero => apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkSL2]
      | succ n ih =>
        rw [pow_succ, ih, ← hmul]
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkSL2]; ring
    intro m; cases m with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      rw [zpow_negSucc, hnat]
      apply mul_left_cancel (a := mkSL2 1 (((k + 1 : ℕ) : ℝ) * L) 0 1 (by ring))
      rw [mul_inv_cancel, ← hmul]
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mkSL2]; ring
  have hshift_x : ∀ (B : SL2R), mkPSL B ∈ Γ →
      ∃ A : SL2R, mkPSL A ∈ Γ ∧
        x₀ ≤ ((A • z : UpperHalfPlane) : ℂ).re ∧ ((A • z : UpperHalfPlane) : ℂ).re ≤ x₀ + L ∧
        ((A • z : UpperHalfPlane) : ℂ).im = ((B • z : UpperHalfPlane) : ℂ).im := by
    intro B hB
    set w := B • z
    let m : ℤ := -Int.floor ((((w : ℂ).re - x₀) / L))
    refine ⟨TL ^ m * B, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, map_zpow]; exact Γ.mul_mem (Γ.zpow_mem hT m) hB
    · have hre : (((TL ^ m • w : UpperHalfPlane) : ℂ)).re = (w : ℂ).re + (m : ℝ) * L := by
        rw [hTL_pow, (sl2_smul_re_im _ w).1]; simp [mkSL2]
      rw [mul_smul, hre]
      have hf := Int.floor_le (((w : ℂ).re - x₀) / L)
      have : (Int.floor (((w : ℂ).re - x₀) / L) : ℝ) * L ≤ (w : ℂ).re - x₀ :=
        (le_div_iff₀ hL).mp hf
      have hm : (m : ℝ) = -(Int.floor (((w : ℂ).re - x₀) / L) : ℝ) := by simp [m]
      rw [hm]; linarith
    · have hre : (((TL ^ m • w : UpperHalfPlane) : ℂ)).re = (w : ℂ).re + (m : ℝ) * L := by
        rw [hTL_pow, (sl2_smul_re_im _ w).1]; simp [mkSL2]
      rw [mul_smul, hre]
      have hf := Int.sub_one_lt_floor (((w : ℂ).re - x₀) / L)
      have : (w : ℂ).re - x₀ - L < (Int.floor (((w : ℂ).re - x₀) / L) : ℝ) * L := by
        have := mul_lt_mul_of_pos_right hf hL
        rw [sub_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this; exact this
      have hm : (m : ℝ) = -(Int.floor (((w : ℂ).re - x₀) / L) : ℝ) := by simp [m]
      rw [hm]; linarith
    · rw [mul_smul, hTL_pow, (sl2_smul_re_im _ w).2]; simp [mkSL2]
  -- Extract a maximizing sequence `A_n` in the compact box of `M₂(ℝ)`!
  set Y := sSup S
  have hY_ge : (z : ℂ).im ≤ Y := le_csSup hbdd hy0
  have hY_pos : 0 < Y := lt_of_lt_of_le hpos_y hY_ge
  have hseq_ex : ∀ n : ℕ, ∃ A : SL2R, mkPSL A ∈ Γ ∧
      x₀ ≤ ((A • z : UpperHalfPlane) : ℂ).re ∧ ((A • z : UpperHalfPlane) : ℂ).re ≤ x₀ + L ∧
      max ((z : ℂ).im / 2) (Y - 1 / ((n : ℝ) + 1)) < ((A • z : UpperHalfPlane) : ℂ).im := by
    intro n
    have hlt : max ((z : ℂ).im / 2) (Y - 1 / ((n : ℝ) + 1)) < Y :=
      max_lt (by linarith) (sub_lt_self Y (by positivity))
    obtain ⟨y, ⟨B, hB, rfl⟩, hy⟩ := exists_lt_of_lt_csSup ⟨_, hy0⟩ hlt
    obtain ⟨A, hAΓ, h1, h2, him⟩ := hshift_x B hB
    exact ⟨A, hAΓ, h1, h2, him.symm ▸ hy⟩
  choose Aseq hAΓ hAre1 hAre2 hAim using hseq_ex
  -- Uniform norm bound on all 4 entries of `Aseq n`!
  let R1 : ℝ := Real.sqrt 2
  let R0 : ℝ := (max |x₀| |x₀ + L| + Y) * R1 + R1 / (z : ℂ).im
  let R : ℝ := (1 + |(z : ℂ).re| + (z : ℂ).im) * (R0 + R1) / (z : ℂ).im + R0 + R1
  have hbound : ∀ n (i j : Fin 2), |((Aseq n : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ R := by
    intro n i j
    set A := Aseq n
    set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    set x := (z : ℂ).re
    set y := (z : ℂ).im
    have hD_le : (c * x + d) ^ 2 + (c * y) ^ 2 ≤ 2 := by
      have him : y / 2 < y / ((c * x + d) ^ 2 + (c * y) ^ 2) := by
        rw [← (sl2_smul_re_im A z).2]
        exact lt_of_le_of_lt (le_max_left _ _) (hAim n)
      have hDp : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := sl2_denom_normSq A z
      have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hDp).mp him
      nlinarith
    have hcy : |c * y| ≤ R1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hcxd : |c * x + d| ≤ R1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hR1_nn : 0 ≤ R1 := Real.sqrt_nonneg 2
    have hR0_nn : 0 ≤ R0 := by
      dsimp [R0]; positivity
    -- Bound `|a * z + b| = |A • z| * |c * z + d|`:
    have hw_re : |((A • z : UpperHalfPlane) : ℂ).re| ≤ max |x₀| |x₀ + L| := by
      have h1 := hAre1 n; have h2 := hAre2 n
      rw [abs_le]; constructor
      · have := neg_abs_le x₀; linarith [le_max_left |x₀| |x₀ + L|]
      · have := le_abs_self (x₀ + L); linarith [le_max_right |x₀| |x₀ + L|]
    have hw_im : ((A • z : UpperHalfPlane) : ℂ).im ≤ Y :=
      le_csSup hbdd ⟨A, hAΓ n, rfl⟩
    have huz_norm : ‖((a : ℂ) * (z : ℂ) + (b : ℂ))‖ ≤ (max |x₀| |x₀ + L| + Y) * R1 := by
      set cz : ℂ := (c : ℂ) * (z : ℂ) + (d : ℂ)
      have hcz_norm : ‖cz‖ ≤ R1 := by
        rw [Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        have hre : cz.re = c * x + d := by simp [cz, x]
        have him : cz.im = c * y := by simp [cz, y]
        rw [Complex.normSq_apply, hre, him]; linarith
      have hcz0 : cz ≠ 0 := by
        intro h0
        have hDp : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := sl2_denom_normSq A z
        have : Complex.normSq cz = (c * x + d) ^ 2 + (c * y) ^ 2 := by
          simp [Complex.normSq_apply, cz, x, y]; ring
        rw [h0, map_zero] at this; linarith
      have heq : (a : ℂ) * (z : ℂ) + (b : ℂ) = ((A • z : UpperHalfPlane) : ℂ) * cz := by
        rw [sl2_smul_coe]; exact (div_mul_cancel₀ _ hcz0).symm
      have hw_norm : ‖((A • z : UpperHalfPlane) : ℂ)‖ ≤ max |x₀| |x₀ + L| + Y := by
        calc ‖((A • z : UpperHalfPlane) : ℂ)‖
            ≤ |((A • z : UpperHalfPlane) : ℂ).re| + |((A • z : UpperHalfPlane) : ℂ).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ max |x₀| |x₀ + L| + Y := by
              have hp : 0 < ((A • z : UpperHalfPlane) : ℂ).im := (A • z).im_pos;
                rw [abs_of_pos hp]; linarith
      rw [heq, norm_mul]
      exact mul_le_mul hw_norm hcz_norm (norm_nonneg _) (by positivity)
    have hay : |a * y| ≤ R0 := by
      have : |a * y| ≤ ‖(a : ℂ) * (z : ℂ) + (b : ℂ)‖ := by
        have him : ((a : ℂ) * (z : ℂ) + (b : ℂ)).im = a * y := by simp [y]
        rw [← him]; exact Complex.abs_im_le_norm _
      refine le_trans this (le_trans huz_norm ?_)
      dsimp [R0]
      have : 0 ≤ R1 / (z : ℂ).im := div_nonneg hR1_nn hpos_y.le
      change _ ≤ (max |x₀| |x₀ + L| + Y) * R1 + R1 / (z : ℂ).im; linarith
    have haxb : |a * x + b| ≤ R0 := by
      have : |a * x + b| ≤ ‖(a : ℂ) * (z : ℂ) + (b : ℂ)‖ := by
        have hre : ((a : ℂ) * (z : ℂ) + (b : ℂ)).re = a * x + b := by simp [x]
        rw [← hre]; exact Complex.abs_re_le_norm _
      refine le_trans this (le_trans huz_norm ?_)
      dsimp [R0]
      have : 0 ≤ R1 / (z : ℂ).im := div_nonneg hR1_nn hpos_y.le
      change _ ≤ (max |x₀| |x₀ + L| + Y) * R1 + R1 / (z : ℂ).im; linarith
    have ha_b : |a| ≤ (R0 + R1) / y := by
      rw [le_div_iff₀ hpos_y, ← abs_of_pos hpos_y, ← abs_mul]; linarith
    have hc_b : |c| ≤ (R0 + R1) / y := by
      rw [le_div_iff₀ hpos_y, ← abs_of_pos hpos_y, ← abs_mul]; linarith
    have hb_b : |b| ≤ R0 + |x| * ((R0 + R1) / y) := by
      calc |b| = |(a * x + b) - a * x| := by ring_nf
        _ ≤ |a * x + b| + |a * x| := abs_sub _ _
        _ = |a * x + b| + |x| * |a| := by rw [abs_mul, mul_comm |a|]
        _ ≤ R0 + |x| * ((R0 + R1) / y) := by gcongr
    have hd_b : |d| ≤ R1 + |x| * ((R0 + R1) / y) := by
      calc |d| = |(c * x + d) - c * x| := by ring_nf
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |x| * |c| := by rw [abs_mul, mul_comm |c|]
        _ ≤ R1 + |x| * ((R0 + R1) / y) := by gcongr
    have h1 : (R0 + R1) / y ≤ (1 + |x| + y) * (R0 + R1) / y := by
      rw [div_le_div_iff_of_pos_right hpos_y]
      nlinarith [abs_nonneg x]
    have h2 : |x| * ((R0 + R1) / y) ≤ (1 + |x| + y) * (R0 + R1) / y := by
      rw [mul_div_assoc];
        exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) (div_nonneg (by linarith)
        hpos_y.le)
    have hR : R = (1 + |x| + y) * (R0 + R1) / y + R0 + R1 := rfl
    fin_cases i <;> fin_cases j
    · change |a| ≤ R; linarith
    · change |b| ≤ R; linarith
    · change |c| ≤ R; linarith
    · change |d| ≤ R; linarith
  obtain ⟨φ, N, hφ_mono, hconst_seq⟩ :=
    exists_sl2_const_subseq hF Aseq hAΓ R hbound
  refine ⟨Aseq (φ N), hAΓ _, hAre1 _, hAre2 _, fun B hB => ?_⟩
  have hle : ((B • z : UpperHalfPlane) : ℂ).im ≤ Y := le_csSup hbdd ⟨B, hB, rfl⟩
  suffices Y ≤ ((Aseq (φ N) • z : UpperHalfPlane) : ℂ).im from le_trans hle this
  by_contra hlt; push Not at hlt
  set gap := Y - ((Aseq (φ N) • z : UpperHalfPlane) : ℂ).im
  have hgap : 0 < gap := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / gap)
  have hge : (k : ℝ) < (φ (N + k) : ℝ) + 1 := by
    have : N + k ≤ φ (N + k) := hφ_mono.id_le (N + k)
    have : (k : ℝ) ≤ (φ (N + k) : ℝ) := by exact_mod_cast le_trans (Nat.le_add_left k N) this
    linarith
  have hinv_lt : 1 / ((φ (N + k) : ℝ) + 1) < gap := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hgap).mp hk
    nlinarith
  have him := lt_of_le_of_lt (le_max_right _ _) (hAim (φ (N + k)))
  rw [hconst_seq k] at him
  have : gap = Y - ((Aseq (φ N) • z : UpperHalfPlane) : ℂ).im := rfl; rw [this] at hinv_lt;
    linarith

private lemma trace_abs_ne_two_of_strict_Icc (A : SL2R) {u v : ℝ} (huv : u < v)
    (hden : ∀ x ∈ Icc u v, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0)
    (hmap : ∀ x ∈ Icc u v,
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ∈ Ioo u v) :
    |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| ≠ 2 := by
  set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := sl2_det A
  let g : ℝ → ℝ := fun x => (a * x + b) / (c * x + d)
  have hg_cont : ContinuousOn (fun x => g x - x) (Icc u v) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => hden x hx)
  have hgu : 0 ≤ g u - u := by linarith [(hmap u (left_mem_Icc.mpr huv.le)).1]
  have hgv : g v - v ≤ 0 := by linarith [(hmap v (right_mem_Icc.mpr huv.le)).2]
  obtain ⟨x₀, hx₀, hfix0⟩ := intermediate_value_Icc' huv.le hg_cont ⟨hgv, hgu⟩
  have hfix : g x₀ = x₀ := sub_eq_zero.mp hfix0
  have hx₀_oo : x₀ ∈ Ioo u v := hfix ▸ hmap x₀ hx₀
  set r := c * x₀ + d
  have hr0 : r ≠ 0 := hden x₀ hx₀
  have hax : a * x₀ + b = r * x₀ := mul_comm x₀ r ▸ (div_eq_iff hr0).mp hfix
  -- Identity: `r * (a + d) = r² + 1`!
  have htr_id : r * (a + d) = r ^ 2 + 1 := by
    have : r * (a + d) - (r ^ 2 + 1) = c * (a * x₀ + b - r * x₀) + (a * d - b * c - 1) := by
      dsimp [r]; ring
    rw [hax, hdet] at this; linarith
  -- Difference identity: `g x - x₀ = (x - x₀) / (r * (c * x + d))`!
  have hdiff : ∀ x ∈ Icc u v, g x - x₀ = (x - x₀) / (r * (c * x + d)) := by
    intro x hx
    have hdx : c * x + d ≠ 0 := hden x hx
    dsimp [g]
    rw [div_sub' hdx, div_eq_div_iff hdx (mul_ne_zero hr0 hdx)]
    have : ((a * x + b - (c * x + d) * x₀) * (r * (c * x + d))) - ((x - x₀) * (c * x + d)) =
        (c * x + d) * ((a * d - b * c - 1) * (x - x₀) + (a * x₀ + b - r * x₀) * (c * (x - x₀) +
          r)) := by
      dsimp [r]; ring
    rw [hax, hdet] at this; linarith
  intro htr
  rw [Matrix.trace_fin_two] at htr
  have hrsq : r ^ 2 = 1 := by
    rcases abs_cases (a + d) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : (r - 1) ^ 2 = 0 := by nlinarith
      nlinarith
    · have : (r + 1) ^ 2 = 0 := by nlinarith
      nlinarith
  have hden_eq : ∀ x, r * (c * x + d) = 1 + r * c * (x - x₀) := by
    intro x
    calc r * (c * x + d) = r * (r + c * (x - x₀)) := by dsimp [r]; ring
      _ = r ^ 2 + r * c * (x - x₀) := by ring
      _ = 1 + r * c * (x - x₀) := by rw [hrsq]
  -- At `x = u < x₀`: `1 + r * c * (u - x₀) > 1`, so `r * c < 0`.
  have hu_mem : u ∈ Icc u v := left_mem_Icc.mpr huv.le
  have hdu : g u - x₀ = (u - x₀) / (1 + r * c * (u - x₀)) := by
    rw [hdiff u hu_mem, hden_eq]
  have hgu_gt : u < g u := (hmap u hu_mem).1
  have hrc_neg : r * c < 0 := by
    have hpos_d : 0 < 1 + r * c * (u - x₀) := by
      by_contra hle; push Not at hle
      have hne : 1 + r * c * (u - x₀) ≠ 0 := hden_eq u ▸ mul_ne_zero hr0 (hden u hu_mem)
      have hneg : 1 + r * c * (u - x₀) < 0 := lt_of_le_of_ne hle hne
      have hpos_q : 0 < (u - x₀) / (1 + r * c * (u - x₀)) := by
        rw [← neg_div_neg_eq]; exact div_pos (by linarith [hx₀_oo.1]) (by linarith)
      have hpos_d0 : 0 < r * (c * x₀ + d) := by dsimp [r]; linarith
      -- By IVT, `r * (c * x + d)` vanishes between `u` and `x₀`, contradicting `hden`!
      have hcont_d : ContinuousOn (fun x => r * (c * x + d)) (Icc u x₀) := by fun_prop
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hx₀_oo.1.le hcont_d
        ⟨by rw [hden_eq u]; linarith, hpos_d0.le⟩
      exact mul_ne_zero hr0 (hden t ⟨ht.1, le_trans ht.2 hx₀.2⟩) ht0
    have hmul := (lt_div_iff₀ hpos_d).mp (by linarith : u - x₀ < (u - x₀) / (1 + r * c * (u - x₀)))
    have : r * c * (u - x₀) ^ 2 < 0 := by linarith
    have hsq : 0 < (u - x₀) ^ 2 := sq_pos_of_ne_zero (by linarith [hx₀_oo.1])
    nlinarith
  -- At `x = v > x₀`: `1 + r * c * (v - x₀) > 1`, so `r * c > 0`.
  have hv_mem : v ∈ Icc u v := right_mem_Icc.mpr huv.le
  have hdv : g v - x₀ = (v - x₀) / (1 + r * c * (v - x₀)) := by
    rw [hdiff v hv_mem, hden_eq]
  have hgv_lt : g v < v := (hmap v hv_mem).2
  have hpos_dv : 0 < 1 + r * c * (v - x₀) := by
    by_contra hle; push Not at hle
    have hne : 1 + r * c * (v - x₀) ≠ 0 := hden_eq v ▸ mul_ne_zero hr0 (hden v hv_mem)
    have hneg : 1 + r * c * (v - x₀) < 0 := lt_of_le_of_ne hle hne
    have hcont_d : ContinuousOn (fun x => r * (c * x + d)) (Icc x₀ v) := by fun_prop
    have hpos_d0 : 0 < r * (c * x₀ + d) := by dsimp [r]; linarith
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hx₀_oo.2.le hcont_d
      ⟨by rw [hden_eq v]; linarith, hpos_d0.le⟩
    exact mul_ne_zero hr0 (hden t ⟨le_trans hx₀.1 ht.1, ht.2⟩) ht0
  have hmul := (div_lt_iff₀ hpos_dv).mp (by linarith : (v - x₀) / (1 + r * c * (v - x₀)) < v - x₀)
  have : 0 < r * c * (v - x₀) ^ 2 := by linarith
  have hsq : 0 < (v - x₀) ^ 2 := sq_pos_of_ne_zero (by linarith [hx₀_oo.2])
  nlinarith

/-- General compact subinterval bridge from `Option ℝ` Möbius maps: if `A : SL2R` maps
`Icc u v` into `Icc u' v'` (as `some x ↦ some y` with `u < u' ≤ v' < v`), then `|tr A| ≠ 2`! -/
private lemma trace_abs_ne_two_of_sub_Icc (A : SL2R) {u v u' v' : ℝ}
    (hu : u < u') (huv' : u' ≤ v') (hv : v' < v)
    (h : ∀ x ∈ Icc u v, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 ∧
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ∈ Icc u' v') :
    |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| ≠ 2 :=
  trace_abs_ne_two_of_strict_Icc A (by linarith) (fun x hx => (h x hx).1)
    (fun x hx => ⟨lt_of_lt_of_le hu (h x hx).2.1, lt_of_le_of_lt (h x hx).2.2 hv⟩)

private def invLit {α : Type*} (l : α × Bool) : α × Bool := (l.1, !l.2)

private lemma invLit_invol {α : Type*} (l : α × Bool) : invLit (invLit l) = l := by
  cases l; simp [invLit]

private def IsRedWord {α : Type*} : List (α × Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≠ invLit y ∧ IsRedWord (y :: rest)

private lemma toWord_isRedWord {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    IsRedWord w.toWord := by
  have hns : ∀ s, ¬ FreeGroup.Red.Step w.toWord s :=
    FreeGroup.isReduced_iff_not_step.mp (FreeGroup.isReduced_toWord (x := w))
  have haux : ∀ (pre suf : List (α × Bool)),
      (∀ s, ¬ FreeGroup.Red.Step (pre ++ suf) s) → IsRedWord suf := by
    intro pre suf; induction suf generalizing pre with
    | nil => intro _; trivial
    | cons u rs ih =>
      intro h
      cases rs with
      | nil => trivial
      | cons v ts =>
        refine ⟨?_, ih (pre ++ [u]) (by simpa [List.append_assoc] using h)⟩
        rintro rfl
        apply h (pre ++ ts)
        have : pre ++ (invLit v :: v :: ts) = pre ++ (v.1, !v.2) :: (v.1, !(!v.2)) :: ts := by
          simp [invLit]
        rw [this]; exact FreeGroup.Red.Step.not
  exact haux [] w.toWord hns

private def litSL {α : Type*} (gen : α → SL2R) (l : α × Bool) : SL2R :=
  if l.2 then gen l.1 else (gen l.1)⁻¹

private def wordSL {α : Type*} (gen : α → SL2R) : List (α × Bool) → SL2R
  | [] => 1
  | l :: ls => litSL gen l * wordSL gen ls

private lemma lift_eq_wordSL {α : Type*} [DecidableEq α] (gen : α → SL2R) (w : FreeGroup α) :
    FreeGroup.lift gen w = wordSL gen w.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  induction w.toWord with
  | nil => rfl
  | cons l ls ih =>
    have hcons : FreeGroup.mk (l :: ls) = FreeGroup.mk [l] * FreeGroup.mk ls := rfl
    rw [hcons, map_mul, ih, wordSL]
    rcases l with ⟨a, (_ | _)⟩
    · have : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
      rw [this, map_inv, FreeGroup.lift_apply_of]; rfl
    · have : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl
      rw [this, FreeGroup.lift_apply_of]; rfl

/-- Ping-pong on `ℍ`: given disjoint open sets `U l` (`l : α × Bool`) all disjoint from a
nonempty set `D ⊆ ℍ`, such that `litSL gen l` maps `D` and every `U l'` (`l' ≠ invLit l`) into
`U l`, the homomorphism `mkPSL ∘ FreeGroup.lift gen : FreeGroup α →* PSL2R` is injective and
maps `D` disjointly from `D` for every `w ≠ 1`! -/
private lemma pingpong_word {α : Type*} (gen : α → SL2R)
    (D : Set UpperHalfPlane) (U : α × Bool → Set UpperHalfPlane)
    (hDU : ∀ l z, z ∈ D → litSL gen l • z ∈ U l)
    (hUU : ∀ l l' z, l ≠ invLit l' → z ∈ U l' → litSL gen l • z ∈ U l) :
    ∀ (L : List (α × Bool)), IsRedWord L →
      ∀ l₀, L.head? = some l₀ → ∀ z ∈ D, wordSL gen L • z ∈ U l₀
  | [], _, _, hh, _, _ => by simp at hh
  | [l], _, l₀, hh, z, hz => by
    simp at hh; subst hh; simpa [wordSL] using hDU l z hz
  | l :: l' :: rest, hred, l₀, hh, z, hz => by
    simp at hh; subst hh
    rw [wordSL, mul_smul]
    exact hUU l l' _ hred.1 (pingpong_word gen D U hDU hUU (l' :: rest) hred.2 l' rfl z hz)

/-- Every nontrivial element `w : FreeGroup α` is conjugate to a nonempty cyclically reduced
word `L : List (α × Bool)` (`IsRedWord (L ++ L)`). -/
private def IsCycRed {α : Type*} (L : List (α × Bool)) : Prop :=
  L ≠ [] ∧ IsRedWord L ∧ ∀ a b, L.head? = some a → L.getLast? = some b → b ≠ invLit a

private lemma isRedWord_append {α : Type*} :
    ∀ (L₁ L₂ : List (α × Bool)), IsRedWord L₁ → IsRedWord L₂ →
      (∀ b a, L₁.getLast? = some b → L₂.head? = some a → b ≠ invLit a) →
      IsRedWord (L₁ ++ L₂)
  | [], L₂, _, h2, _ => h2
  | [x], [], _, _, _ => trivial
  | [x], a :: rest, _, h2, hbd => ⟨hbd x a rfl rfl, h2⟩
  | x :: y :: xs, L₂, h1, h2, hbd => by
    refine ⟨h1.1, isRedWord_append (y :: xs) L₂ h1.2 h2 fun b a hb ha => hbd b a ?_ ha⟩
    simpa using hb

private lemma exists_cycRed_conj {α : Type*} [DecidableEq α] {w : FreeGroup α} (hw : w ≠ 1) :
    ∃ (L : List (α × Bool)) (h : FreeGroup α),
      IsCycRed L ∧ h * w * h⁻¹ = FreeGroup.mk L := by
  suffices ∀ n (u : FreeGroup α), u ≠ 1 → u.toWord.length = n →
      ∃ (L : List (α × Bool)) (h : FreeGroup α), IsCycRed L ∧ h * u * h⁻¹ = FreeGroup.mk L from
    this w.toWord.length w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu hlen
    set L := u.toWord
    have hLne : L ≠ [] := fun h0 => hu (by
      rw [← FreeGroup.mk_toWord (x := u)]; change FreeGroup.mk L = 1; rw [h0]; rfl)
    have hLred : IsRedWord L := toWord_isRedWord u
    by_cases hcyc : ∀ a b, L.head? = some a → L.getLast? = some b → b ≠ invLit a
    · exact ⟨L, 1, ⟨hLne, hLred, hcyc⟩, by simp [L, FreeGroup.mk_toWord]⟩
    · push Not at hcyc
      rcases hcyc with ⟨a, b, hhead, hlast, rfl⟩
      cases hL : L with
      | nil => exact (hLne hL).elim
      | cons a' tail =>
        rw [hL] at hhead hlast
        simp at hhead; subst hhead
        cases tail using List.reverseRecOn with
        | nil =>
          simp at hlast
          have : a'.2 = !a'.2 := congr_arg Prod.snd hlast
          cases a'.2 <;> simp at this
        | append_singleton mid last =>
          have hl : (a' :: (mid ++ [last])).getLast? = some last := by
            rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          rw [hl, Option.some.injEq] at hlast
          have hlast' : last = invLit a' := hlast; clear hlast; subst hlast'
          set g : FreeGroup α := FreeGroup.mk [invLit a']
          let u' : FreeGroup α := g * u * g⁻¹
          have hu' : u' = FreeGroup.mk mid := by
            have hu_eq : u = FreeGroup.mk ([a'] ++ mid ++ [invLit a']) := by
              rw [← FreeGroup.mk_toWord (x := u)]; change FreeGroup.mk L = _; rw [hL]; simp
            have hmul : ∀ X Y : List (α × Bool), FreeGroup.mk (X ++ Y) =
                FreeGroup.mk X * FreeGroup.mk Y := fun _ _ => FreeGroup.mul_mk.symm
            have hcan1 : g * FreeGroup.mk [a'] = 1 := by
              dsimp [g]; rcases a' with ⟨x, (_ | _)⟩
              · exact mul_inv_cancel (FreeGroup.of x)
              · exact inv_mul_cancel (FreeGroup.of x)
            calc u' = g * (FreeGroup.mk [a'] * (FreeGroup.mk mid * g)) * g⁻¹ := by
                  dsimp [u']; rw [hu_eq, List.append_assoc, hmul, hmul]
              _ = (g * FreeGroup.mk [a']) * FreeGroup.mk mid * (g * g⁻¹) := by group
              _ = FreeGroup.mk mid := by rw [hcan1, mul_inv_cancel, one_mul, mul_one]
          have hu'_ne : u' ≠ 1 := fun h1 => hu (by
            calc u = g⁻¹ * u' * g := by simp [u', mul_assoc]
              _ = 1 := by rw [h1]; group)
          have hlen' : u'.toWord.length < n := by
            have hle : ∀ l : List (α × Bool), (FreeGroup.reduce l).length ≤ l.length := by
              intro l; induction l with
              | nil => simp
              | cons c cs ihc =>
                simp only [FreeGroup.reduce.cons]
                cases hrc : FreeGroup.reduce cs with
                | nil => simp
                | cons d ds =>
                  rw [hrc] at ihc
                  dsimp; split_ifs <;> (simp only [List.length_cons] at ihc ⊢; omega)
            have hLn : n = mid.length + 2 := by
              rw [← hlen, hL]; simp
            have h1 : u'.toWord.length ≤ mid.length := by
              rw [hu', FreeGroup.toWord_mk]; exact hle mid
            omega
          obtain ⟨L₀, h₀, hcyc₀, heq₀⟩ := ih u'.toWord.length hlen' u' hu'_ne rfl
          refine ⟨L₀, h₀ * g, hcyc₀, ?_⟩
          rw [← heq₀]; simp [u', mul_assoc]

private def free2ToSurf11 : FreeGroup (Fin 2) →* SurfaceGroup 1 1 :=
  FreeGroup.lift fun i : Fin 2 =>
    if i = 0 then PresentedGroup.of (Sum.inl (0, false))
    else PresentedGroup.of (Sum.inl (0, true))

private def surf11ToFree2 : SurfaceGroup 1 1 →* FreeGroup (Fin 2) :=
  PresentedGroup.toGroup (f := fun s : SurfaceGen 1 1 =>
    match s with
    | Sum.inl (_, false) => FreeGroup.of 0
    | Sum.inl (_, true) => FreeGroup.of 1
    | Sum.inr _ => FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)
    (by
      rintro _ rfl
      simp only [surfaceRelator, List.finRange_succ, List.finRange_zero, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul, map_inv,
        FreeGroup.lift_apply_of]
      group)

private lemma surf11_free2_leftInv : Function.LeftInverse surf11ToFree2 free2ToSurf11 := by
  intro w
  change surf11ToFree2.comp free2ToSurf11 w = MonoidHom.id _ w
  congr 1; apply FreeGroup.ext_hom; intro i
  fin_cases i <;> simp [free2ToSurf11, surf11ToFree2]

private lemma surf11_free2_rightInv : Function.RightInverse surf11ToFree2 free2ToSurf11 := by
  have hrel : PresentedGroup.of (rels := {surfaceRelator 1 1}) (Sum.inl (0, false)) *
      PresentedGroup.of (Sum.inl (0, true)) *
      (PresentedGroup.of (Sum.inl (0, false)))⁻¹ *
      (PresentedGroup.of (Sum.inl (0, true)))⁻¹ *
      PresentedGroup.of (Sum.inr 0) = (1 : SurfaceGroup 1 1) := by
    have h1 : QuotientGroup.mk (s := Subgroup.normalClosure ({surfaceRelator 1 1} : Set _))
        (surfaceRelator 1 1) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    simp only [surfaceRelator, List.finRange_succ, List.finRange_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    exact h1
  have hc : (PresentedGroup.of (Sum.inr 0) : SurfaceGroup 1 1) =
      PresentedGroup.of (Sum.inl (0, true)) * PresentedGroup.of (Sum.inl (0, false)) *
      (PresentedGroup.of (Sum.inl (0, true)))⁻¹ * (PresentedGroup.of (Sum.inl (0, false)))⁻¹ := by
    calc (PresentedGroup.of (Sum.inr 0) : SurfaceGroup 1 1)
        = (PresentedGroup.of (Sum.inl (0, true)) * PresentedGroup.of (Sum.inl (0, false)) *
            (PresentedGroup.of (Sum.inl (0, true)))⁻¹ *
            (PresentedGroup.of (Sum.inl (0, false)))⁻¹) *
          (PresentedGroup.of (Sum.inl (0, false)) * PresentedGroup.of (Sum.inl (0, true)) *
            (PresentedGroup.of (Sum.inl (0, false)))⁻¹ *
            (PresentedGroup.of (Sum.inl (0, true)))⁻¹ * PresentedGroup.of (Sum.inr 0)) := by group
      _ = _ := by rw [hrel, mul_one]
  intro s
  change free2ToSurf11.comp surf11ToFree2 s = MonoidHom.id _ s
  congr 1; apply PresentedGroup.ext; intro g
  rcases g with ⟨i, (_ | _)⟩ | j
  · rw [Subsingleton.elim i 0]; simp [surf11ToFree2, free2ToSurf11]
  · rw [Subsingleton.elim i 0]; simp [surf11ToFree2, free2ToSurf11]
  · rw [Subsingleton.elim j 0]; simp [surf11ToFree2, free2ToSurf11, hc]

/-- `SurfaceGroup 0 5` is isomorphic to `FreeGroup (Fin 4)`. -/
private def free4ToSurf05 : FreeGroup (Fin 4) →* SurfaceGroup 0 5 :=
  FreeGroup.lift fun i : Fin 4 => PresentedGroup.of (Sum.inr i.castSucc)

private def surf05ToFree4 : SurfaceGroup 0 5 →* FreeGroup (Fin 4) :=
  PresentedGroup.toGroup (f := fun s : SurfaceGen 0 5 =>
    match s with
    | Sum.inl p => Fin.elim0 p.1
    | Sum.inr j =>
        if h : j.1 < 4 then FreeGroup.of ⟨j.1, h⟩
        else (FreeGroup.of 3)⁻¹ * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)
    (by
      rintro _ rfl
      have hfr : List.finRange 5 = ([0, 1, 2, 3, 4] : List (Fin 5)) := by
        simp [List.finRange_succ, List.finRange_zero]
      simp only [surfaceRelator, List.finRange_zero, List.map_nil, List.prod_nil, one_mul,
        hfr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        map_mul, FreeGroup.lift_apply_of]
      norm_num
      change FreeGroup.of 0 * (FreeGroup.of 1 * (FreeGroup.of 2 * (FreeGroup.of 3 *
        ((FreeGroup.of 3)⁻¹ * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)))) = 1
      group)

private lemma surf05_free4_leftInv : Function.LeftInverse surf05ToFree4 free4ToSurf05 := by
  intro w; change surf05ToFree4.comp free4ToSurf05 w = MonoidHom.id _ w
  congr 1; apply FreeGroup.ext_hom; intro i
  fin_cases i <;> simp [free4ToSurf05, surf05ToFree4]

private lemma surf05_free4_rightInv : Function.RightInverse surf05ToFree4 free4ToSurf05 := by
  have hrel : (PresentedGroup.of (Sum.inr 0) : SurfaceGroup 0 5) *
      PresentedGroup.of (Sum.inr 1) * PresentedGroup.of (Sum.inr 2) *
      PresentedGroup.of (Sum.inr 3) * PresentedGroup.of (Sum.inr 4) = 1 := by
    have h1 : QuotientGroup.mk (s := Subgroup.normalClosure ({surfaceRelator 0 5} : Set _))
        (surfaceRelator 0 5) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    have hfr : List.finRange 5 = ([0, 1, 2, 3, 4] : List (Fin 5)) := by
      simp [List.finRange_succ, List.finRange_zero]
    simp only [surfaceRelator, List.finRange_zero, List.map_nil, List.prod_nil, one_mul,
      hfr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    have h1' : (PresentedGroup.of (Sum.inr 0) : SurfaceGroup 0 5) * (PresentedGroup.of (Sum.inr
      1) * (PresentedGroup.of (Sum.inr 2) * (PresentedGroup.of (Sum.inr 3) * PresentedGroup.of
      (Sum.inr 4)))) = 1 := h1
    simpa only [mul_assoc] using h1'
  have hc4 : (PresentedGroup.of (Sum.inr 4) : SurfaceGroup 0 5) =
      (PresentedGroup.of (Sum.inr 3))⁻¹ * (PresentedGroup.of (Sum.inr 2))⁻¹ *
      (PresentedGroup.of (Sum.inr 1))⁻¹ * (PresentedGroup.of (Sum.inr 0))⁻¹ := by
    calc (PresentedGroup.of (Sum.inr 4) : SurfaceGroup 0 5)
        = ((PresentedGroup.of (Sum.inr 3))⁻¹ * (PresentedGroup.of (Sum.inr 2))⁻¹ *
            (PresentedGroup.of (Sum.inr 1))⁻¹ * (PresentedGroup.of (Sum.inr 0))⁻¹) *
          (PresentedGroup.of (Sum.inr 0) * PresentedGroup.of (Sum.inr 1) *
            PresentedGroup.of (Sum.inr 2) * PresentedGroup.of (Sum.inr 3) *
            PresentedGroup.of (Sum.inr 4)) := by group
      _ = _ := by rw [hrel, mul_one]
  intro s
  change free4ToSurf05.comp surf05ToFree4 s = MonoidHom.id _ s
  congr 1; apply PresentedGroup.ext; intro g
  rcases g with ⟨i, _⟩ | j
  · exact Fin.elim0 i
  · fin_cases j <;> simp [surf05ToFree4, free4ToSurf05, hc4]

/-- Abelianization of `SurfaceGroup 0 5` separates all nonzero powers of distinct peripheral
generators `inr j` and `inr j'` (`j ≠ j'`), even up to conjugacy! -/
private lemma surf05_cusp_noncommensurable {j j' : Fin 5} {m m' : ℤ}
    (_hm : m ≠ 0) (hm' : m' ≠ 0) {h : SurfaceGroup 0 5}
    (heq : h * (PresentedGroup.of (Sum.inr j)) ^ m * h⁻¹ =
      (PresentedGroup.of (Sum.inr j')) ^ m') : j = j' := by
  let ab : SurfaceGroup 0 5 →* Multiplicative (Fin 4 → ℤ) :=
    (FreeGroup.lift fun i : Fin 4 =>
      Multiplicative.ofAdd (fun k : Fin 4 => if k = i then (1 : ℤ) else 0)).comp surf05ToFree4
  have hab_pow : ∀ (s : SurfaceGroup 0 5) (r : ℤ) (k : Fin 4),
      Multiplicative.toAdd (ab (s ^ r)) k = r * Multiplicative.toAdd (ab s) k := by
    intro s r k; rw [map_zpow, toAdd_zpow]; simp
  have hab_conj : ∀ (s t : SurfaceGroup 0 5), ab (t * s * t⁻¹) = ab s := by
    intro s t; rw [map_mul, map_mul, map_inv, mul_comm (ab t) (ab s), mul_assoc,
      mul_inv_cancel, mul_one]
  have hvec : ∀ k : Fin 4,
      m * Multiplicative.toAdd (ab (PresentedGroup.of (Sum.inr j))) k =
      m' * Multiplicative.toAdd (ab (PresentedGroup.of (Sum.inr j'))) k := by
    intro k
    have := congr_fun (congr_arg Multiplicative.toAdd (congr_arg ab heq)) k
    rwa [hab_conj, hab_pow, hab_pow] at this
  have hval : ∀ (l : Fin 5) (k : Fin 4),
      Multiplicative.toAdd (ab (PresentedGroup.of (Sum.inr l))) k =
        if l.1 < 4 then (if k.1 = l.1 then 1 else 0) else -1 := by
    intro l k
    fin_cases l <;> fin_cases k <;> simp [ab, surf05ToFree4, toAdd_mul, toAdd_inv]
  simp_rw [hval] at hvec
  by_contra hne
  fin_cases j <;> fin_cases j' <;> try exact hne rfl
  all_goals
    have h0 := hvec 0; have h1 := hvec 1; have h2 := hvec 2; have h3 := hvec 3
    dsimp at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    omega

private inductive ExtIv where
  | fin (u v : ℝ)
  | toInf (u : ℝ)
  | fromInf (v : ℝ)

private def ExtIv.set : ExtIv → Set (Option ℝ)
  | .fin u v => {p | ∃ x, p = some x ∧ u ≤ x ∧ x ≤ v}
  | .toInf u => {p | p = none ∨ ∃ x, p = some x ∧ u ≤ x}
  | .fromInf v => {p | p = none ∨ ∃ x, p = some x ∧ x ≤ v}

private def ExtIv.LStrict : ExtIv → Set (Option ℝ) → Prop
  | .fin u v, S => ∃ u', u < u' ∧ u' ≤ v ∧ S ⊆ ExtIv.set (.fin u' v)
  | .toInf u, S => ∃ u', u < u' ∧ S ⊆ ExtIv.set (.toInf u')
  | .fromInf v, S => ∃ u', u' ≤ v ∧ S ⊆ ExtIv.set (.fin u' v)

private def ExtIv.RStrict : ExtIv → Set (Option ℝ) → Prop
  | .fin u v, S => ∃ v', u ≤ v' ∧ v' < v ∧ S ⊆ ExtIv.set (.fin u v')
  | .toInf u, S => ∃ v', u ≤ v' ∧ S ⊆ ExtIv.set (.fin u v')
  | .fromInf v, S => ∃ v', v' < v ∧ S ⊆ ExtIv.set (.fromInf v')

private lemma extIv_both_strict_sub_Icc (iv : ExtIv) (hfin : match iv with
    | .fin u v => u < v | _ => True) {A : SL2R}
    (hL : iv.LStrict (sl2ActBoundary A '' iv.set))
    (hR : iv.RStrict (sl2ActBoundary A '' iv.set)) :
    ∃ u v u' v' : ℝ, u < u' ∧ u' ≤ v' ∧ v' < v ∧
      ∀ x ∈ Icc u v, some (x : ℝ) ∈ iv.set ∧
        ∃ y ∈ Icc u' v', sl2ActBoundary A (some x) = some y := by
  cases iv with
  | fin u v =>
    rcases hL with ⟨u₁, hu₁, _, hS₁⟩
    rcases hR with ⟨v₁, _, hv₁, hS₂⟩
    have hx_in : some ((u + v) / 2) ∈ (ExtIv.fin u v).set :=
      ⟨(u + v) / 2, rfl, by linarith, by linarith⟩
    rcases hS₁ ⟨_, hx_in, rfl⟩ with ⟨y₀, hy₀, h1, _⟩
    rcases hS₂ ⟨_, hx_in, rfl⟩ with ⟨y₀', hy₀', _, h2⟩
    have hyy : y₀ = y₀' := Option.some.inj (hy₀.symm.trans hy₀')
    refine ⟨u, v, u₁, v₁, hu₁, by linarith, hv₁, fun x hx => ⟨⟨x, rfl, hx.1, hx.2⟩, ?_⟩⟩
    rcases hS₁ ⟨_, ⟨x, rfl, hx.1, hx.2⟩, rfl⟩ with ⟨y, hy, hy1, _⟩
    rcases hS₂ ⟨_, ⟨x, rfl, hx.1, hx.2⟩, rfl⟩ with ⟨y', hy', _, hy2⟩
    have : y = y' := Option.some.inj (hy.symm.trans hy')
    exact ⟨y, ⟨hy1, this ▸ hy2⟩, hy⟩
  | toInf u =>
    rcases hL with ⟨u₁, hu₁, hS₁⟩
    rcases hR with ⟨v₁, _, hS₂⟩
    have hx_in : some u ∈ (ExtIv.toInf u).set := Or.inr ⟨u, rfl, le_rfl⟩
    rcases hS₂ ⟨_, hx_in, rfl⟩ with ⟨y₀, hy₀, _, hy2⟩
    have hy1 : u₁ ≤ y₀ := by
      rcases hS₁ ⟨_, hx_in, rfl⟩ with h | ⟨y', hy', h1⟩
      · rw [hy₀] at h; cases h
      · exact (Option.some.inj (hy₀.symm.trans hy')) ▸ h1
    refine ⟨u, v₁ + 1, u₁, v₁, hu₁, by linarith, by linarith, fun x hx =>
      ⟨Or.inr ⟨x, rfl, hx.1⟩, ?_⟩⟩
    rcases hS₂ ⟨_, Or.inr ⟨x, rfl, hx.1⟩, rfl⟩ with ⟨y, hy, _, h2⟩
    have h1 : u₁ ≤ y := by
      rcases hS₁ ⟨_, Or.inr ⟨x, rfl, hx.1⟩, rfl⟩ with h | ⟨y', hy', h1'⟩
      · rw [hy] at h; cases h
      · exact (Option.some.inj (hy.symm.trans hy')) ▸ h1'
    exact ⟨y, ⟨h1, h2⟩, hy⟩
  | fromInf v =>
    rcases hL with ⟨u₁, _, hS₁⟩
    rcases hR with ⟨v₁, hv₁, hS₂⟩
    have hx_in : some v ∈ (ExtIv.fromInf v).set := Or.inr ⟨v, rfl, le_rfl⟩
    rcases hS₁ ⟨_, hx_in, rfl⟩ with ⟨y₀, hy₀, hy1, _⟩
    have hy2 : y₀ ≤ v₁ := by
      rcases hS₂ ⟨_, hx_in, rfl⟩ with h | ⟨y', hy', h2⟩
      · rw [hy₀] at h; cases h
      · exact (Option.some.inj (hy₀.symm.trans hy')) ▸ h2
    refine ⟨u₁ - 1, v, u₁, v₁, by linarith, by linarith, hv₁, fun x hx =>
      ⟨Or.inr ⟨x, rfl, hx.2⟩, ?_⟩⟩
    rcases hS₁ ⟨_, Or.inr ⟨x, rfl, hx.2⟩, rfl⟩ with ⟨y, hy, h1, _⟩
    have h2 : y ≤ v₁ := by
      rcases hS₂ ⟨_, Or.inr ⟨x, rfl, hx.2⟩, rfl⟩ with h | ⟨y', hy', h2'⟩
      · rw [hy] at h; cases h
      · exact (Option.some.inj (hy.symm.trans hy')) ▸ h2'
    exact ⟨y, ⟨h1, h2⟩, hy⟩

private lemma extIv_lstrict_mono {iv : ExtIv} {S T : Set (Option ℝ)} (hST : S ⊆ T)
    (h : iv.LStrict T) : iv.LStrict S := by
  cases iv with
  | fin u v => rcases h with ⟨u', h1, h2, h3⟩; exact ⟨u', h1, h2, hST.trans h3⟩
  | toInf u => rcases h with ⟨u', h1, h2⟩; exact ⟨u', h1, hST.trans h2⟩
  | fromInf v => rcases h with ⟨u', h1, h2⟩; exact ⟨u', h1, hST.trans h2⟩

private lemma extIv_rstrict_mono {iv : ExtIv} {S T : Set (Option ℝ)} (hST : S ⊆ T)
    (h : iv.RStrict T) : iv.RStrict S := by
  cases iv with
  | fin u v => rcases h with ⟨v', h1, h2, h3⟩; exact ⟨v', h1, h2, hST.trans h3⟩
  | toInf u => rcases h with ⟨v', h1, h2⟩; exact ⟨v', h1, hST.trans h2⟩
  | fromInf v => rcases h with ⟨v', h1, h2⟩; exact ⟨v', h1, hST.trans h2⟩

private lemma extIv_lstrict_sub {iv : ExtIv} {S : Set (Option ℝ)} (h : iv.LStrict S) :
    S ⊆ iv.set := by
  cases iv with
  | fin u v =>
    rcases h with ⟨u', h1, _, h3⟩
    exact h3.trans fun _ ⟨x, hx, hux, hxv⟩ => ⟨x, hx, le_trans h1.le hux, hxv⟩
  | toInf u =>
    rcases h with ⟨u', h1, h2⟩
    exact h2.trans fun _ hp => hp.imp id fun ⟨x, hx, hux⟩ => ⟨x, hx, le_trans h1.le hux⟩
  | fromInf v =>
    rcases h with ⟨_, _, h2⟩
    exact h2.trans fun _ ⟨x, hx, _, hxv⟩ => Or.inr ⟨x, hx, hxv⟩

private lemma extIv_rstrict_sub {iv : ExtIv} {S : Set (Option ℝ)} (h : iv.RStrict S) :
    S ⊆ iv.set := by
  cases iv with
  | fin u v =>
    rcases h with ⟨v', _, h2, h3⟩
    exact h3.trans fun _ ⟨x, hx, hux, hxv⟩ => ⟨x, hx, hux, le_trans hxv h2.le⟩
  | toInf u =>
    rcases h with ⟨_, _, h2⟩
    exact h2.trans fun _ ⟨x, hx, hux, _⟩ => Or.inr ⟨x, hx, hux⟩
  | fromInf v =>
    rcases h with ⟨v', h1, h2⟩
    exact h2.trans fun _ hp => hp.imp id fun ⟨x, hx, hxv⟩ => ⟨x, hx, le_trans hxv h1.le⟩

private def IsRedChain {α : Type*} : List (α × Bool) → (α × Bool) → Prop
  | [], _ => True
  | [x], last => x ≠ invLit last
  | x :: y :: ys, last => x ≠ invLit y ∧ IsRedChain (y :: ys) last

private def AllStep {α : Type*} (prev : α × Bool → α × Bool) :
    List (α × Bool) → (α × Bool) → Prop
  | [], _ => True
  | [x], last => last = prev x
  | x :: y :: ys, last => y = prev x ∧ AllStep prev (y :: ys) last

private lemma allStep_eq_iterate {α : Type*} (prev : α × Bool → α × Bool) :
    ∀ (L : List (α × Bool)) (x last : α × Bool),
      AllStep prev (x :: L) last →
      (x :: L) = (List.range (L.length + 1)).map (fun k => prev^[k] x) ∧
        last = prev^[L.length + 1] x
  | [], x, last, h => by simpa [AllStep, List.range_succ] using h
  | y :: ys, x, last, ⟨hy, hrest⟩ => by
    obtain ⟨hlist, hlast⟩ := allStep_eq_iterate prev ys y last hrest
    refine ⟨?_, ?_⟩
    · have hlen : (x :: y :: ys).length = (ys.length + 1) + 1 := rfl
      change x :: (y :: ys) = (List.range (x :: y :: ys).length).map (fun k => prev^[k] x)
      rw [hlen, List.range_succ_eq_map, List.map_cons, Function.iterate_zero_apply,
        List.map_map, hlist, hy]
      exact congr_arg (x :: ·)
        (List.map_congr_left fun k _ => (Function.iterate_succ_apply prev k x).symm)
    · rw [hlast, hy, ← Function.iterate_succ_apply]; rfl

/-- Generic chain contraction for boundary intervals: if a nonempty reduced chain `L` ending at
`last` fails `AllStep prevL`, its image of `(iv last).set` is `LStrict` in `iv (head L)`
(and symmetrically for `prevR` / `RStrict`). -/
private lemma extIv_chain_map {α : Type*} [DecidableEq α] (gen : α → SL2R)
    (hact1 : ∀ p, sl2ActBoundary 1 p = p)
    (hactMul : ∀ A B p, sl2ActBoundary (A * B) p = sl2ActBoundary A (sl2ActBoundary B p))
    (iv : α × Bool → ExtIv) (prevL : α × Bool → α × Bool)
    (hmap : ∀ l l', l ≠ invLit l' → sl2ActBoundary (litSL gen l) '' (iv l').set ⊆ (iv l).set)
    (hnew : ∀ l l', l ≠ invLit l' → l' ≠ prevL l →
      (iv l).LStrict (sl2ActBoundary (litSL gen l) '' (iv l').set))
    (hpres : ∀ l, l ≠ invLit (prevL l) → ∀ S, (iv (prevL l)).LStrict S →
      (iv l).LStrict (sl2ActBoundary (litSL gen l) '' S)) :
    ∀ (x : α × Bool) (ys : List (α × Bool)) (last : α × Bool),
      IsRedChain (x :: ys) last →
      sl2ActBoundary (wordSL gen (x :: ys)) '' (iv last).set ⊆ (iv x).set ∧
        (¬ AllStep prevL (x :: ys) last →
          (iv x).LStrict (sl2ActBoundary (wordSL gen (x :: ys)) '' (iv last).set))
  | x, [], last, hred => by
    have himg : sl2ActBoundary (wordSL gen [x]) '' (iv last).set =
        sl2ActBoundary (litSL gen x) '' (iv last).set := by
      simp [wordSL]
    rw [himg]
    exact ⟨hmap x last hred, fun hnot => hnew x last hred hnot⟩
  | x, y :: ys, last, ⟨hxy, hrest⟩ => by
    obtain ⟨hsub, hstr⟩ :=
      extIv_chain_map gen hact1 hactMul iv prevL hmap hnew hpres y ys last hrest
    have himg : sl2ActBoundary (wordSL gen (x :: y :: ys)) '' (iv last).set =
        sl2ActBoundary (litSL gen x) ''
          (sl2ActBoundary (wordSL gen (y :: ys)) '' (iv last).set) := by
      ext q; simp only [wordSL, mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩; rw [hactMul]; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, hactMul _ _ _⟩
    rw [himg]
    refine ⟨(image_mono hsub).trans (hmap x y hxy), fun hnot => ?_⟩
    by_cases hy : y = prevL x
    · have hnot' : ¬ AllStep prevL (y :: ys) last := fun h => hnot ⟨hy, h⟩
      subst hy
      exact hpres x hxy _ (hstr hnot')
    · exact extIv_lstrict_mono (image_mono hsub) (hnew x y hxy hy)

private lemma extIv_chain_map_R {α : Type*} [DecidableEq α] (gen : α → SL2R)
    (hact1 : ∀ p, sl2ActBoundary 1 p = p)
    (hactMul : ∀ A B p, sl2ActBoundary (A * B) p = sl2ActBoundary A (sl2ActBoundary B p))
    (iv : α × Bool → ExtIv) (prevR : α × Bool → α × Bool)
    (hmap : ∀ l l', l ≠ invLit l' → sl2ActBoundary (litSL gen l) '' (iv l').set ⊆ (iv l).set)
    (hnew : ∀ l l', l ≠ invLit l' → l' ≠ prevR l →
      (iv l).RStrict (sl2ActBoundary (litSL gen l) '' (iv l').set))
    (hpres : ∀ l, l ≠ invLit (prevR l) → ∀ S, (iv (prevR l)).RStrict S →
      (iv l).RStrict (sl2ActBoundary (litSL gen l) '' S)) :
    ∀ (x : α × Bool) (ys : List (α × Bool)) (last : α × Bool),
      IsRedChain (x :: ys) last →
      sl2ActBoundary (wordSL gen (x :: ys)) '' (iv last).set ⊆ (iv x).set ∧
        (¬ AllStep prevR (x :: ys) last →
          (iv x).RStrict (sl2ActBoundary (wordSL gen (x :: ys)) '' (iv last).set))
  | x, [], last, hred => by
    simp only [wordSL, mul_one]
    exact ⟨hmap x last hred, fun hnot => hnew x last hred hnot⟩
  | x, y :: ys, last, ⟨hxy, hrest⟩ => by
    obtain ⟨hsub, hstr⟩ :=
      extIv_chain_map_R gen hact1 hactMul iv prevR hmap hnew hpres y ys last hrest
    have himg : sl2ActBoundary (wordSL gen (x :: y :: ys)) '' (iv last).set =
        sl2ActBoundary (litSL gen x) ''
          (sl2ActBoundary (wordSL gen (y :: ys)) '' (iv last).set) := by
      ext q; simp only [wordSL, mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩; rw [hactMul]; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, hactMul _ _ _⟩
    rw [himg]
    refine ⟨(image_mono hsub).trans (hmap x y hxy), fun hnot => ?_⟩
    by_cases hy : y = prevR x
    · have hnot' : ¬ AllStep prevR (y :: ys) last := fun h => hnot ⟨hy, h⟩
      subst hy
      exact hpres x hxy _ (hstr hnot')
    · exact extIv_rstrict_mono (image_mono hsub) (hnew x y hxy hy)

private lemma isParabolic_exists_fix {g : PSL2R} (hg : IsParabolic g) :
    ∃ x : Option ℝ, ∃ A : SL2R, mkPSL A = g ∧ sl2ActBoundary A x = x := by
  rcases hg with ⟨_, A, rfl, htr⟩
  set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  by_cases hc : c = 0
  · exact ⟨none, A, rfl, by dsimp [sl2ActBoundary]; rw [if_pos hc]⟩
  · have hdet : a * d - b * c = 1 := by rw [← Matrix.det_fin_two]; exact A.2
    have hsq : (a + d) ^ 2 = 4 := by
      rw [Matrix.trace_fin_two] at htr; rw [← sq_abs, htr]; norm_num
    let x : ℝ := (a - d) / (2 * c)
    have hden : c * x + d = (a + d) / 2 := by dsimp [x]; field_simp; ring
    have hden0 : c * x + d ≠ 0 := by rw [hden]; intro h; nlinarith
    refine ⟨some x, A, rfl, ?_⟩
    change (if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))) = some x
    rw [if_neg hden0, Option.some.injEq, div_eq_iff hden0]
    have : a * x + b - x * (c * x + d) = (4 * (a * d - b * c) - (a + d) ^ 2) / (-4 * c) := by
      dsimp [x]; field_simp; ring
    have h0 : a * x + b - x * (c * x + d) = 0 := by rw [this, hdet, hsq]; norm_num
    linarith

/-- Boundary action of `PSL(2, ℝ)`. -/
private noncomputable def pslActB
    (sl2ActBoundary_eq_of_mkPSL : ∀ {A B : SL2R}, mkPSL A = mkPSL B →
      ∀ x, sl2ActBoundary A x = sl2ActBoundary B x)
    (g : PSL2R) (x : Option ℝ) : Option ℝ :=
  Quotient.liftOn' g (fun A => sl2ActBoundary A x)
    (fun _ _ h => sl2ActBoundary_eq_of_mkPSL (Quotient.sound h) x)

/-- The three generating involution lifts `E₀, E₁, E₂ ∈ SL(2, ℝ)` at parameter `a > 0`. -/
private noncomputable def invE (a : ℝ) (ha : 0 < a) (i : Fin 3) : SL2R :=
  let s := Real.sqrt a
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : s * s = a := Real.mul_self_sqrt ha.le
  match i with
  | 0 => mkSL2 0 (-s) (1 / s) 0 (by field_simp; ring)
  | 1 => mkSL2 1 (-2) 1 (-1) (by ring)
  | 2 => mkSL2 (2 / s) (-(a + 4) / s) (1 / s) (-2 / s) (by
      field_simp; linear_combination -hs2)

private noncomputable def wordE (a : ℝ) (ha : 0 < a) : List (Fin 3) → SL2R
  | [] => 1
  | i :: ws => invE a ha i * wordE a ha ws

private lemma invE_sq (a : ℝ) (ha : 0 < a) (i : Fin 3) :
    invE a ha i * invE a ha i = -1 := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  apply Subtype.ext; ext r c
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [invE, mkSL2] <;> field_simp <;> linarith

private lemma mkPSL_invE_sq (a : ℝ) (ha : 0 < a) (i : Fin 3)
    (mkPSL_eq_iff : ∀ A B : SL2R, mkPSL A = mkPSL B ↔ A = B ∨ A = -B) :
    mkPSL (invE a ha i) * mkPSL (invE a ha i) = 1 := by
  rw [← map_mul, invE_sq, ← map_one mkPSL, mkPSL_eq_iff]; right; rfl

private lemma invE_012 (a : ℝ) (ha : 0 < a) :
    invE a ha 0 * (invE a ha 1 * invE a ha 2) = -transSL (-(a + 2)) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  apply Subtype.ext; ext r c
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
  fin_cases r <;> fin_cases c <;>
    simp [invE, transSL, mkSL2] <;> field_simp <;> first | linarith | simp

private lemma invE_210 (a : ℝ) (ha : 0 < a) :
    invE a ha 2 * (invE a ha 1 * invE a ha 0) = transSL (a + 2) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  apply Subtype.ext; ext r c
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;>
    simp [invE, transSL, mkSL2] <;> field_simp <;> linarith

private def orbitS (a : ℝ) (ha : 0 < a) : Set (Option ℝ) :=
  {x | ∃ w : List (Fin 3), sl2ActBoundary (wordE a ha w) none = x}

private noncomputable def evalPQ (a : ℝ) (pq : ℚ[X] × ℚ[X]) : Option ℝ :=
  if pq.2 = 0 then none else some (Polynomial.aeval a pq.1 / Polynomial.aeval a pq.2)

private lemma aeval_eq_zero_iff {a : ℝ} (htr : Transcendental ℚ a) (p : ℚ[X]) :
    Polynomial.aeval a p = 0 ↔ p = 0 :=
  ⟨fun h => by_contra fun hp => htr ⟨p, hp, h⟩, fun h => by simp [h]⟩

private lemma evalPQ_intertwine {a : ℝ} (ha : 0 < a) (htr : Transcendental ℚ a)
    (i : Fin 3) {pq : ℚ[X] × ℚ[X]} (hpq : pq.1 ≠ 0 ∨ pq.2 ≠ 0) :
    sl2ActBoundary (invE a ha i) (evalPQ a pq) = evalPQ a (actP i pq) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  rcases pq with ⟨p, q⟩
  have hae : ∀ r : ℚ[X], Polynomial.aeval a r = 0 ↔ r = 0 := aeval_eq_zero_iff htr
  by_cases hq : q = 0
  · have hp : p ≠ 0 := hpq.resolve_right (not_not.mpr hq)
    have hpa : Polynomial.aeval a p ≠ 0 := mt (hae p).mp hp
    subst hq
    fin_cases i <;> simp [evalPQ, actP, sl2ActBoundary, invE, mkSL2, hp, hs, div_self hpa,
      map_ofNat]
    field_simp
  · have hqa : Polynomial.aeval a q ≠ 0 := mt (hae q).mp hq
    have hact_some : ∀ (A : SL2R) (x : ℝ), (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 →
        sl2ActBoundary A (some x) =
          some (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
            ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)) :=
      fun A x h => by dsimp [sl2ActBoundary]; rw [if_neg h]
    have hact_none : ∀ (A : SL2R) (x : ℝ), (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 → sl2ActBoundary A (some x) = none :=
      fun A x h => by dsimp [sl2ActBoundary]; rw [if_pos h]
    set x : ℝ := Polynomial.aeval a p / Polynomial.aeval a q
    fin_cases i
    · change sl2ActBoundary (invE a ha 0) (evalPQ a (p, q)) = evalPQ a (actP 0 (p, q))
      by_cases hp : p = 0
      · subst hp; simp [evalPQ, actP, sl2ActBoundary, invE, mkSL2, hq]
      · have hpa : Polynomial.aeval a p ≠ 0 := mt (hae p).mp hp
        have hden : (invE a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
            (invE a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
          simp [invE, mkSL2, x, hs, hpa, hqa]
        simp only [evalPQ, actP, hq, hp, ↓reduceIte]
        rw [hact_some (invE a ha 0) x hden, Option.some.injEq]
        change ((0 : ℝ) * x + -Real.sqrt a) / ((1 / Real.sqrt a) * x + 0) = _
        simp only [x, map_mul, map_neg, aeval_X]
        field_simp; simp only [zero_mul, zero_add, add_zero];
          rw [mul_assoc (Polynomial.aeval a p), mul_div_cancel_left₀ _ hpa];
          linear_combination -(Polynomial.aeval a q) * hs2
    · change sl2ActBoundary (invE a ha 1) (evalPQ a (p, q)) = evalPQ a (actP 1 (p, q))
      by_cases h1 : p - q = 0
      · have hpq_eq : Polynomial.aeval a p = Polynomial.aeval a q := by
          have := congr_arg (Polynomial.aeval a) h1; rw [map_sub, map_zero] at this; linarith
        have hden : (invE a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
            (invE a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
          change (1 : ℝ) * x + (-1) = 0; dsimp [x]; rw [hpq_eq, one_mul, div_self hqa]; ring
        simp only [evalPQ, actP, hq, h1, ↓reduceIte]; exact hact_none (invE a ha 1) x hden
      · have h1a : Polynomial.aeval a p - Polynomial.aeval a q ≠ 0 := by
          rw [← map_sub]; exact mt (hae _).mp h1
        have hden : (invE a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
            (invE a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
          change (1 : ℝ) * x + (-1) ≠ 0; dsimp [x]; intro h; apply h1a; field_simp at h; linarith
        simp only [evalPQ, actP, hq, h1, ↓reduceIte]
        rw [hact_some (invE a ha 1) x hden, Option.some.injEq]
        change ((1 : ℝ) * x + (-2)) / ((1 : ℝ) * x + (-1)) = _
        have hdx : (1 : ℝ) * x + (-1) ≠ 0 := hden
        simp only [map_sub, map_mul, map_ofNat]; rw [div_eq_div_iff hdx h1a]; dsimp only [x];
          field_simp; ring
    · change sl2ActBoundary (invE a ha 2) (evalPQ a (p, q)) = evalPQ a (actP 2 (p, q))
      by_cases h2 : p - 2 * q = 0
      · have hpq_eq : Polynomial.aeval a p = 2 * Polynomial.aeval a q := by
          have := congr_arg (Polynomial.aeval a) h2
          simp only [map_sub, map_mul, map_ofNat, map_zero] at this; linarith
        have hden : (invE a ha 2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
            (invE a ha 2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
          change (1 / Real.sqrt a) * x + (-2 / Real.sqrt a) = 0
          dsimp [x]; rw [hpq_eq]; field_simp; ring
        simp only [evalPQ, actP, hq, h2, ↓reduceIte]; exact hact_none (invE a ha 2) x hden
      · have h2a : Polynomial.aeval a p - 2 * Polynomial.aeval a q ≠ 0 := by
          have : Polynomial.aeval a (p - 2 * q) ≠ 0 := mt (hae _).mp h2
          simpa [map_sub, map_mul, map_ofNat] using this
        have hden : (invE a ha 2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
            (invE a ha 2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
          change (1 / Real.sqrt a) * x + (-2 / Real.sqrt a) ≠ 0
          dsimp [x]; intro h; apply h2a; field_simp at h; linarith
        simp only [evalPQ, actP, hq, h2, ↓reduceIte]
        rw [hact_some (invE a ha 2) x hden, Option.some.injEq]
        change ((2 / Real.sqrt a) * x + (-(a + 4) / Real.sqrt a)) /
          ((1 / Real.sqrt a) * x + (-2 / Real.sqrt a)) = _
        have hdx : (1 / Real.sqrt a) * x + (-2 / Real.sqrt a) ≠ 0 := hden
        simp only [map_sub, map_add, map_mul, map_ofNat, aeval_X]; rw [div_eq_div_iff hdx h2a];
          dsimp only [x]; field_simp; ring

private lemma wordActP_ne_zero
    (actP_ne_zero : ∀ (i : Fin 3) {pq : ℚ[X] × ℚ[X]}, pq.1 ≠ 0 ∨ pq.2 ≠ 0 →
      (actP i pq).1 ≠ 0 ∨ (actP i pq).2 ≠ 0) :
    ∀ w : List (Fin 3), (wordActP w (1, 0)).1 ≠ 0 ∨ (wordActP w (1, 0)).2 ≠ 0
  | [] => Or.inl one_ne_zero
  | i :: ws => actP_ne_zero i (wordActP_ne_zero actP_ne_zero ws)

private lemma wordE_act_none {a : ℝ} (ha : 0 < a) (htr : Transcendental ℚ a)
    (sl2ActBoundary_one : ∀ x, sl2ActBoundary 1 x = x)
    (sl2ActBoundary_mul : ∀ A B x,
      sl2ActBoundary (A * B) x = sl2ActBoundary A (sl2ActBoundary B x))
    (actP_ne_zero : ∀ (i : Fin 3) {pq : ℚ[X] × ℚ[X]}, pq.1 ≠ 0 ∨ pq.2 ≠ 0 →
      (actP i pq).1 ≠ 0 ∨ (actP i pq).2 ≠ 0) :
    ∀ w : List (Fin 3), sl2ActBoundary (wordE a ha w) none = evalPQ a (wordActP w (1, 0))
  | [] => by simp [wordE, wordActP, evalPQ, sl2ActBoundary_one]
  | i :: ws => by
    rw [wordE, sl2ActBoundary_mul,
      wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero ws,
      evalPQ_intertwine ha htr i (wordActP_ne_zero actP_ne_zero ws), wordActP]

private lemma evalPQ_eq_iff {a : ℝ} (htr : Transcendental ℚ a)
    {p₁ q₁ p₂ q₂ : ℚ[X]} (h1 : p₁ ≠ 0 ∨ q₁ ≠ 0) (h2 : p₂ ≠ 0 ∨ q₂ ≠ 0) :
    evalPQ a (p₁, q₁) = evalPQ a (p₂, q₂) ↔ p₁ * q₂ = p₂ * q₁ := by
  have hae := aeval_eq_zero_iff htr
  by_cases hq1 : q₁ = 0 <;> by_cases hq2 : q₂ = 0
  · simp [evalPQ, hq1, hq2]
  · have hp1 : p₁ ≠ 0 := h1.resolve_right (not_not.mpr hq1)
    simp [evalPQ, hq1, hq2, mul_ne_zero hp1 hq2]
  · have hp2 : p₂ ≠ 0 := h2.resolve_right (not_not.mpr hq2)
    simp [evalPQ, hq1, hq2, (mul_ne_zero hp2 hq1).symm]
  · have hqa1 : Polynomial.aeval a q₁ ≠ 0 := mt (hae q₁).mp hq1
    have hqa2 : Polynomial.aeval a q₂ ≠ 0 := mt (hae q₂).mp hq2
    simp only [evalPQ, hq1, hq2, ↓reduceIte, Option.some.injEq, div_eq_div_iff hqa1 hqa2]
    constructor
    · intro h
      have : Polynomial.aeval a (p₁ * q₂ - p₂ * q₁) = 0 := by
        simp only [map_sub, map_mul]; linarith
      exact sub_eq_zero.mp ((hae _).mp this)
    · intro h
      have := congr_arg (Polynomial.aeval a) h
      simpa only [map_mul] using this

/-- Reduced-word normalization in `Fin 3 * Fin 3 * Fin 3`. -/
private def redCons (i : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [i]
  | j :: js => if i = j then js else i :: j :: js

private def redW : List (Fin 3) → List (Fin 3)
  | [] => []
  | i :: ws => redCons i (redW ws)

private lemma redW_isReduced : ∀ w : List (Fin 3), IsRedFin3 (redW w)
  | [] => trivial
  | i :: ws => by
    have ih := redW_isReduced ws
    cases hr : redW ws with
    | nil => dsimp [redW]; rw [hr]; trivial
    | cons j js =>
      rw [hr] at ih
      dsimp [redW]; rw [hr]; dsimp [redCons]
      split_ifs with hij
      · cases js with
        | nil => trivial
        | cons k ks => exact ih.2
      · exact ⟨hij, ih⟩

private lemma mkPSL_wordE_redW (a : ℝ) (ha : 0 < a)
    (mkPSL_eq_iff : ∀ A B : SL2R, mkPSL A = mkPSL B ↔ A = B ∨ A = -B) :
    ∀ w : List (Fin 3), mkPSL (wordE a ha (redW w)) = mkPSL (wordE a ha w)
  | [] => rfl
  | i :: ws => by
    have ih := mkPSL_wordE_redW a ha mkPSL_eq_iff ws
    dsimp [redW, wordE]; rw [map_mul, ← ih]
    cases redW ws with
    | nil => rfl
    | cons j js =>
      dsimp [redCons]
      split_ifs with hij
      · subst hij; dsimp [wordE]
        rw [map_mul, ← mul_assoc, mkPSL_invE_sq a ha i mkPSL_eq_iff, one_mul]
      · simp [wordE, map_mul]

private lemma mkPSL_wordE_append (a : ℝ) (ha : 0 < a) :
    ∀ w₁ w₂ : List (Fin 3),
      mkPSL (wordE a ha (w₁ ++ w₂)) = mkPSL (wordE a ha w₁) * mkPSL (wordE a ha w₂)
  | [], w₂ => by simp [wordE]
  | i :: ws, w₂ => by
    simp [wordE, map_mul, mkPSL_wordE_append a ha ws w₂, mul_assoc]

private lemma mkPSL_wordE_reverse (a : ℝ) (ha : 0 < a)
    (mkPSL_eq_iff : ∀ A B : SL2R, mkPSL A = mkPSL B ↔ A = B ∨ A = -B) :
    ∀ w : List (Fin 3), mkPSL (wordE a ha w.reverse) = (mkPSL (wordE a ha w))⁻¹
  | [] => by simp [wordE]
  | i :: ws => by
    rw [List.reverse_cons, mkPSL_wordE_append, mkPSL_wordE_reverse a ha mkPSL_eq_iff ws]
    have hinv : mkPSL (wordE a ha [i]) = (mkPSL (invE a ha i))⁻¹ := by
      simp only [wordE, mul_one]
      exact eq_inv_of_mul_eq_one_left (mkPSL_invE_sq a ha i mkPSL_eq_iff)
    rw [hinv, wordE, map_mul, mul_inv_rev]

/-- Parity map `List (Fin 3) → Bool × Bool` sending `0 ↦ (T, F)`, `1 ↦ (F, T)`, `2 ↦ (T, T)`. -/
private def xor2 (u v : Bool × Bool) : Bool × Bool := (xor u.1 v.1, xor u.2 v.2)

private def genPar : Fin 3 → Bool × Bool
  | 0 => (true, false)
  | 1 => (false, true)
  | 2 => (true, true)

private def wordPar : List (Fin 3) → Bool × Bool
  | [] => (false, false)
  | i :: ws => xor2 (genPar i) (wordPar ws)

private lemma xor2_assoc (u v w : Bool × Bool) : xor2 (xor2 u v) w = xor2 u (xor2 v w) := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; rcases w with ⟨e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private lemma xor2_self (u : Bool × Bool) : xor2 u u = (false, false) := by
  rcases u with ⟨a, b⟩; cases a <;> cases b <;> rfl

private lemma xor2_comm (u v : Bool × Bool) : xor2 u v = xor2 v u := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma xor2_false (u : Bool × Bool) : xor2 u (false, false) = u := by
  rcases u with ⟨a, b⟩; cases a <;> cases b <;> rfl

private lemma wordPar_append : ∀ w₁ w₂ : List (Fin 3),
    wordPar (w₁ ++ w₂) = xor2 (wordPar w₁) (wordPar w₂)
  | [], _ => by simp [wordPar, xor2]
  | i :: ws, w₂ => by simp [wordPar, wordPar_append ws w₂, xor2_assoc]

private lemma wordPar_reverse : ∀ u : List (Fin 3), wordPar u.reverse = wordPar u
  | [] => rfl
  | i :: us => by
    rw [List.reverse_cons, wordPar_append, wordPar_reverse us, xor2_comm]
    simp [wordPar, xor2_false]

private lemma wordPar_redW : ∀ w : List (Fin 3), wordPar (redW w) = wordPar w
  | [] => rfl
  | i :: ws => by
    dsimp [redW, wordPar]; rw [← wordPar_redW ws]
    cases redW ws with
    | nil => rfl
    | cons j js =>
      dsimp [redCons]
      split_ifs with hij
      · subst hij; dsimp [wordPar]; rw [← xor2_assoc, xor2_self]; simp [xor2]
      · rfl

private lemma wordPar_isPWord {w : List (Fin 3)} (h : IsPWord w) : wordPar w = (false, false) := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, wordPar_append, ih]; rfl
  · induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, wordPar_append, ih]; rfl

private lemma mkPSL_wordE_isPWord (a : ℝ) (ha : 0 < a)
    (mkPSL_eq_iff : ∀ A B : SL2R, mkPSL A = mkPSL B ↔ A = B ∨ A = -B)
    (transSL_zpow : ∀ (t : ℝ) (n : ℤ), (transSL t) ^ n = transSL ((n : ℝ) * t))
    {w : List (Fin 3)} (hw : IsPWord w) :
    ∃ m : ℤ, mkPSL (wordE a ha w) = (mkPSL (transSL (-(a + 2)))) ^ m := by
  have h012 : mkPSL (wordE a ha [0, 1, 2]) = mkPSL (transSL (-(a + 2))) := by
    simp only [wordE, mul_one, invE_012, mkPSL_eq_iff]; right; trivial
  have h210 : mkPSL (wordE a ha [2, 1, 0]) = (mkPSL (transSL (-(a + 2))))⁻¹ := by
    have h1 : mkPSL (wordE a ha [2, 1, 0]) = mkPSL (transSL (a + 2)) := by
      simp only [wordE, mul_one, invE_210]
    rw [h1, ← map_inv, ← zpow_neg_one, transSL_zpow]; congr 2; ring
  rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    induction k with
    | zero => simp [wordE]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, mkPSL_wordE_append, h012, ih, pow_succ']
  · refine ⟨-(k : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    induction k with
    | zero => simp [wordE]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, mkPSL_wordE_append, h210, ih, pow_succ']

private lemma orbitS_trans_rigid {a : ℝ} (ha : 0 < a) (htr : Transcendental ℚ a) (t : ℝ)
    (ht : ∀ k : ℤ, ∀ x ∈ orbitS a ha, sl2ActBoundary (transSL ((k : ℝ) * t)) x ∈ orbitS a ha) :
    ∃ m : ℤ, t = (m : ℝ) * (a + 2) := by
  -- Step 2: `InOrbitQ` ↔ `evalPQ ∈ orbitS`, plus `hdeg_inv`, `hmod_inv`, and ℝ-translation
  -- rigidity!
  have horb_iff : ∀ p q : ℚ[X], (p ≠ 0 ∨ q ≠ 0) →
      (InOrbitQ p q ↔ evalPQ a (p, q) ∈ orbitS a ha) := by
    intro p q hpq; constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, (wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero w).trans
        ((evalPQ_eq_iff htr hpq (wordActP_ne_zero actP_ne_zero w)).mpr hw).symm⟩
    · rintro ⟨w, hw⟩
      rw [wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero w] at hw
      exact ⟨w, (evalPQ_eq_iff htr hpq (wordActP_ne_zero actP_ne_zero w)).mp hw.symm⟩
  have horb_red : ∀ p q : ℚ[X], (p ≠ 0 ∨ q ≠ 0) → InOrbitQ p q →
      ∃ u : List (Fin 3), IsRedFin3 u ∧
        p * (wordActP u (1, 0)).2 = (wordActP u (1, 0)).1 * q := by
    intro p q hpq h
    rcases (horb_iff p q hpq).mp h with ⟨w, hw⟩
    refine ⟨redW w, redW_isReduced w, ?_⟩
    have heq : sl2ActBoundary (wordE a ha (redW w)) none = evalPQ a (p, q) :=
      (sl2ActBoundary_eq_of_mkPSL (mkPSL_wordE_redW a ha mkPSL_eq_iff w) none).trans hw
    rw [wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero] at heq
    exact (evalPQ_eq_iff htr hpq (wordActP_ne_zero actP_ne_zero _)).mp heq.symm
  have hdeg_inv : ∀ p q : ℚ[X], p ≠ 0 → q ≠ 0 → InOrbitQ p q →
      p.natDegree = q.natDegree ∨ p.natDegree = q.natDegree + 1 := by
    intro p q hp hq h
    obtain ⟨u, hu, heq⟩ := horb_red p q (Or.inl hp) h
    have hdu := (wordActP_deg_zero_or_one u hu).2
    have hne := (wordActP_deg_zero_or_one u hu).1
    set A := (wordActP u (1, 0)).1
    set B := (wordActP u (1, 0)).2
    have hB : B ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at heq
      exact hne.elim (fun hA => hA ((mul_eq_zero.mp heq.symm).resolve_right hq)) (fun f => f h0)
    have hA : A ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at heq
      exact (mul_eq_zero.mp heq).elim hp hB
    have hmul := congr_arg Polynomial.natDegree heq
    rw [Polynomial.natDegree_mul hp hB, Polynomial.natDegree_mul hA hq] at hmul
    rcases hdu hA hB with hd | hd <;> omega
  have hmod_inv : ∀ f : ℚ[X], InOrbitQ f 1 →
      (∃ m : ℤ, epsP ^ 2 ∣ f - (m : ℚ[X]) * epsP) ∨
      (∃ m : ℤ, epsP ^ 2 ∣ 2 * (f - 1) - (m : ℚ[X]) * epsP) ∨
      (∃ m : ℤ, epsP ^ 2 ∣ f - 2 - (m : ℚ[X]) * epsP) := by
    intro f hf
    rcases hf with ⟨w, hw⟩
    rw [mul_one] at hw
    set A := (wordActP w (1, 0)).1
    set B := (wordActP w (1, 0)).2
    -- Note `A = f * B`!
    have hcop_cancel : ∀ R : ℚ[X], IsCoprime epsP B → epsP ^ 2 ∣ R * B → epsP ^ 2 ∣ R := by
      intro R hc hd
      have hc2 : IsCoprime (epsP ^ 2) B := hc.pow_left
      rcases hc2 with ⟨u, v, huv⟩
      rcases hd with ⟨k, hk⟩
      refine ⟨u * R + v * k, ?_⟩
      calc R = R * (u * epsP ^ 2 + v * B) := by rw [huv, mul_one]
        _ = u * R * epsP ^ 2 + v * (R * B) := by ring
        _ = epsP ^ 2 * (u * R + v * k) := by rw [hk]; ring
    have hcop_nd : ∀ {Q : ℚ[X]}, ¬ epsP ∣ Q → IsCoprime epsP Q := fun {Q} hnd => by
      have hne : Q.eval (-2) ≠ 0 := fun h0 => hnd ((epsP_dvd_iff_eval Q).mpr h0)
      have hdvd : epsP ∣ Q - C (Q.eval (-2)) := by
        rw [epsP_dvd_iff_eval]; simp
      rcases hdvd with ⟨q₀, hq₀⟩
      refine ⟨-C (Q.eval (-2))⁻¹ * q₀, C (Q.eval (-2))⁻¹, ?_⟩
      have hQ : Q = epsP * q₀ + C (Q.eval (-2)) := by linear_combination hq₀
      have hc1 : C (Q.eval (-2))⁻¹ * C (Q.eval (-2)) = (1 : ℚ[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      linear_combination C (Q.eval (-2))⁻¹ * hQ + hc1
    rcases modInv_wordActP w with ⟨hnA, m, hd⟩ | ⟨hnB, m, hd⟩ | ⟨hnB, m, hd⟩ | ⟨hnB, m, hd⟩
    · exfalso
      have h1 : epsP ∣ 2 * B - (m : ℚ[X]) * epsP * A :=
        (dvd_pow_self epsP (by norm_num)).trans hd
      have h2B : epsP ∣ 2 * B := by
        have : 2 * B = (2 * B - (m : ℚ[X]) * epsP * A) + epsP * ((m : ℚ[X]) * A) := by ring
        rw [this]; exact dvd_add h1 (dvd_mul_right _ _)
      rcases h2B with ⟨r, hr⟩
      have hB : epsP ∣ B := ⟨C (1 / 2 : ℚ) * r, by
        have h2 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
          rw [show (2 : ℚ[X]) = C 2 from map_ofNat C 2, ← map_mul]; norm_num
        calc B = C (1 / 2 : ℚ) * (2 * B) := by rw [← mul_assoc, h2, one_mul]
          _ = epsP * (C (1 / 2 : ℚ) * r) := by rw [hr]; ring⟩
      have hA : epsP ∣ A := hw ▸ dvd_mul_of_dvd_right hB f
      exact hnA hA
    · left; refine ⟨m, hcop_cancel _ (hcop_nd hnB) ?_⟩
      convert hd using 1; change (f - (m : ℚ[X]) * epsP) * B = A - (m : ℚ[X]) * epsP * B
      rw [← hw]; ring
    · right; left; refine ⟨m, hcop_cancel _ (hcop_nd hnB) ?_⟩
      convert hd using 1;
        change (2 * (f - 1) - (m : ℚ[X]) * epsP) * B = 2 * (A - B) - (m : ℚ[X]) * epsP * B
      rw [← hw]; ring
    · right; right; refine ⟨m, hcop_cancel _ (hcop_nd hnB) ?_⟩
      convert hd using 1;
        change (f - 2 - (m : ℚ[X]) * epsP) * B = A - 2 * B - (m : ℚ[X]) * epsP * B
      rw [← hw]; ring
  have hP_shift : ∀ l : ℤ, ∀ x ∈ orbitS a ha,
      sl2ActBoundary (transSL ((l : ℝ) * (a + 2))) x ∈ orbitS a ha := by
    have hstep_pos : ∀ x ∈ orbitS a ha, sl2ActBoundary (transSL (a + 2)) x ∈ orbitS a ha := by
      rintro _ ⟨w, rfl⟩
      refine ⟨2 :: 1 :: 0 :: w, ?_⟩
      have h1 : mkPSL (wordE a ha (2 :: 1 :: 0 :: w)) = mkPSL (transSL (a + 2) * wordE a ha w) :=
        by
        change mkPSL (invE a ha 2 * (invE a ha 1 * (invE a ha 0 * wordE a ha w))) = _
        rw [← mul_assoc (invE a ha 1), ← mul_assoc (invE a ha 2), invE_210]
      rw [sl2ActBoundary_eq_of_mkPSL h1, sl2ActBoundary_mul]
    have hstep_neg : ∀ x ∈ orbitS a ha, sl2ActBoundary (transSL (-(a + 2))) x ∈ orbitS a ha := by
      rintro _ ⟨w, rfl⟩
      refine ⟨0 :: 1 :: 2 :: w, ?_⟩
      have h1 : mkPSL (wordE a ha (0 :: 1 :: 2 :: w)) =
        mkPSL (transSL (-(a + 2)) * wordE a ha w) := by
        change mkPSL (invE a ha 0 * (invE a ha 1 * (invE a ha 2 * wordE a ha w))) = _
        rw [← mul_assoc (invE a ha 1), ← mul_assoc (invE a ha 0), invE_012, mkPSL_eq_iff]
        right; simp
      rw [sl2ActBoundary_eq_of_mkPSL h1, sl2ActBoundary_mul]
    have hnat : ∀ (n : ℕ) (s : ℝ), (∀ x ∈ orbitS a ha,
      sl2ActBoundary (transSL s) x ∈ orbitS a ha) →
        ∀ x ∈ orbitS a ha, sl2ActBoundary (transSL ((n : ℝ) * s)) x ∈ orbitS a ha := by
      intro n s hs; induction n with
      | zero =>
        intro x hx
        have ht0 : transSL (0 : ℝ) = 1 := transSL_zero
        simpa [ht0, sl2ActBoundary_one] using hx
      | succ k ih =>
        intro x hx
        have hmul : transSL (((k + 1 : ℕ) : ℝ) * s) = transSL s * transSL ((k : ℝ) * s) := by
          apply Subtype.ext; ext r c
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases r <;> fin_cases c <;> simp [transSL, mkSL2]; ring
        rw [hmul, sl2ActBoundary_mul]; exact hs _ (ih x hx)
    intro l x hx
    cases l with
    | ofNat n => simpa using hnat n (a + 2) hstep_pos x hx
    | negSucc n =>
      have := hnat (n + 1) (-(a + 2)) hstep_neg x hx
      convert this using 3; push_cast; ring
  have htrans_add : ∀ s x : ℝ, sl2ActBoundary (transSL s) (some x) = some (x + s) := by
    intro s x; simp [sl2ActBoundary, transSL, mkSL2, add_comm]
  have htrans_rigid : ∀ t : ℝ,
      (∀ k : ℤ, ∀ x ∈ orbitS a ha, sl2ActBoundary (transSL ((k : ℝ) * t)) x ∈ orbitS a ha) →
      ∃ m : ℤ, t = (m : ℝ) * (a + 2) := by
    intro t ht
    have h0_mem : some (0 : ℝ) ∈ orbitS a ha := ⟨[0], by
      rw [wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero]
      dsimp [wordActP, actP, evalPQ]; rw [if_neg one_ne_zero]; simp⟩
    have ht_mem : some t ∈ orbitS a ha := by
      have := ht 1 (some 0) h0_mem; rwa [Int.cast_one, one_mul, htrans_add, zero_add] at this
    rcases ht_mem with ⟨w₀, hw₀⟩
    rw [wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero] at hw₀
    set f₀ := (wordActP w₀ (1, 0)).1
    set g₀ := (wordActP w₀ (1, 0)).2
    have hg₀ : g₀ ≠ 0 := fun h => by
      change (if g₀ = 0 then none else _) = some t at hw₀; rw [if_pos h] at hw₀; cases hw₀
    have hteq0 : t = Polynomial.aeval a f₀ / Polynomial.aeval a g₀ := by
      change (if g₀ = 0 then none else some (Polynomial.aeval a f₀ / Polynomial.aeval a g₀)) =
        some t at hw₀
      rw [if_neg hg₀, Option.some.injEq] at hw₀; exact hw₀.symm
    -- Normalize `f₀ / g₀` to `f / g` with `g.Monic` and `IsCoprime f g`.
    let d : ℚ[X] := EuclideanDomain.gcd f₀ g₀
    have hd_f : d ∣ f₀ := EuclideanDomain.gcd_dvd_left f₀ g₀
    have hd_g : d ∣ g₀ := EuclideanDomain.gcd_dvd_right f₀ g₀
    rcases hd_f with ⟨f₁, hf₁⟩
    rcases hd_g with ⟨g₁, hg₁⟩
    have hd0 : d ≠ 0 := fun h => hg₀ (by rw [hg₁, h, zero_mul])
    have hg₁0 : g₁ ≠ 0 := fun h => hg₀ (by rw [hg₁, h, mul_zero])
    have hcop1 : IsCoprime f₁ g₁ := by
      refine ⟨EuclideanDomain.gcdA f₀ g₀, EuclideanDomain.gcdB f₀ g₀, ?_⟩
      have hbez : d = f₀ * EuclideanDomain.gcdA f₀ g₀ + g₀ * EuclideanDomain.gcdB f₀ g₀ :=
        EuclideanDomain.gcd_eq_gcd_ab f₀ g₀
      apply mul_left_cancel₀ hd0
      rw [mul_one]; conv_lhs => rw [mul_add]
      calc d * (EuclideanDomain.gcdA f₀ g₀ * f₁) + d * (EuclideanDomain.gcdB f₀ g₀ * g₁)
          = (d * f₁) * EuclideanDomain.gcdA f₀ g₀ + (d * g₁) * EuclideanDomain.gcdB f₀ g₀ := by
            ring
        _ = d := by rw [← hf₁, ← hg₁, ← hbez]
    set c : ℚ := (g₁.leadingCoeff)⁻¹
    have hc0 : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg₁0)
    let f : ℚ[X] := C c * f₁
    let g : ℚ[X] := C c * g₁
    have hg_mon : g.Monic := by
      dsimp [g, Monic]
      rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg₁0)]
    have hcop : IsCoprime f g := by
      rcases hcop1 with ⟨u, v, huv⟩
      refine ⟨C c⁻¹ * u, C c⁻¹ * v, ?_⟩
      dsimp [f, g]
      calc C c⁻¹ * u * (C c * f₁) + C c⁻¹ * v * (C c * g₁)
          = (C c⁻¹ * C c) * (u * f₁ + v * g₁) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one, huv, one_mul]
    have hda : Polynomial.aeval a d ≠ 0 := mt (aeval_eq_zero_iff htr d).mp hd0
    have hga : Polynomial.aeval a g ≠ 0 := mt (aeval_eq_zero_iff htr g).mp hg_mon.ne_zero
    have hca : Polynomial.aeval a (C c) ≠ 0 := mt (aeval_eq_zero_iff htr _).mp (C_ne_zero.mpr hc0)
    have hteq : t = Polynomial.aeval a f / Polynomial.aeval a g := by
      have hg₁a : Polynomial.aeval a g₁ ≠ 0 := mt (aeval_eq_zero_iff htr g₁).mp hg₁0
      rw [hteq0, hf₁, hg₁]
      simp only [f, g, map_mul]
      field_simp
    have hshift : ∀ (p q : ℚ[X]), (p ≠ 0 ∨ q ≠ 0) → InOrbitQ p q →
        ∀ (k l : ℤ),
          InOrbitQ (p * g + (k : ℚ[X]) * f * q + (l : ℚ[X]) * epsP * g * q) (g * q) := by
      intro p q hpq horb k l
      have hne_out : p * g + (k : ℚ[X]) * f * q + (l : ℚ[X]) * epsP * g * q ≠ 0 ∨ g * q ≠ 0 := by
        by_cases hq : q = 0
        · left; subst hq; simp [hpq.resolve_right (not_not.mpr rfl), hg_mon.ne_zero]
        · exact Or.inr (mul_ne_zero hg_mon.ne_zero hq)
      rw [horb_iff _ _ hne_out]
      have hin : evalPQ a (p, q) ∈ orbitS a ha := (horb_iff p q hpq).mp horb
      have hout := hP_shift l _ (ht k _ hin)
      convert hout using 1
      by_cases hq : q = 0
      · subst hq; simp [evalPQ, sl2ActBoundary, transSL, mkSL2]
      · have hqa : Polynomial.aeval a q ≠ 0 := mt (aeval_eq_zero_iff htr q).mp hq
        have hgqa : Polynomial.aeval a (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hga hqa
        simp only [evalPQ, hq, mul_ne_zero hg_mon.ne_zero hq, ↓reduceIte, htrans_add,
          Option.some.injEq, hteq]
        simp only [epsP, map_add, map_mul, map_intCast, map_ofNat, aeval_X]
        field_simp
    obtain ⟨hg1, m, hm⟩ := translation_rigidity_poly hdeg_inv hmod_inv f g hg_mon hcop hshift
    refine ⟨m, ?_⟩
    rw [hteq, hg1, hm]; simp [epsP, map_mul, map_add, map_intCast, map_ofNat, aeval_X]
  exact htrans_rigid t ht

private lemma four_perms_five_orbits_false {Ω : Type*}
    (mkσ : Fin 4 → Equiv.Perm Ω)
    (hσ_prod : mkσ 3 * mkσ 2 * mkσ 1 * mkσ 0 = 1)
    (eSig : (Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))) ≃ Fin 5)
    (hper : ∀ ω : Ω, ∃ n : ℕ, 0 < n ∧ ((mkσ 0) ^ (n : ℤ)) ω = ω) : False := by
  have : Finite (Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))) := Finite.of_equiv (Fin 5) eSig.symm
  have : Finite (Quotient (permOrbitRel (mkσ 0))) :=
    Finite.of_injective (fun q => (⟨0, q⟩ : Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have : Finite Ω := by
    let rep : Quotient (permOrbitRel (mkσ 0)) → Ω := fun qo => Classical.choose qo.exists_rep
    have hrep : ∀ qo, Quotient.mk (permOrbitRel (mkσ 0)) (rep qo) = qo :=
      fun qo => Classical.choose_spec qo.exists_rep
    let per : Quotient (permOrbitRel (mkσ 0)) → ℕ := fun qo => Classical.choose (hper (rep qo))
    have hper_pos : ∀ qo, 0 < per qo := fun qo => (Classical.choose_spec (hper (rep qo))).1
    have hper_eq : ∀ qo, ((mkσ 0) ^ (per qo : ℤ)) (rep qo) = rep qo :=
      fun qo => (Classical.choose_spec (hper (rep qo))).2
    have hper_mul : ∀ qo (q : ℤ), ((mkσ 0) ^ ((per qo : ℤ) * q)) (rep qo) = rep qo := by
      intro qo q
      have hnat : ∀ l : ℕ, ((mkσ 0) ^ ((per qo : ℤ) * (l : ℤ))) (rep qo) = rep qo := fun l => by
        induction l with
        | zero => simp
        | succ d ih =>
          rw [Nat.cast_succ, mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hper_eq, ih]
      cases q with
      | ofNat l => exact hnat l
      | negSucc l =>
        have h1 := hnat (l + 1)
        apply ((mkσ 0) ^ ((per qo : ℤ) * ((l + 1 : ℕ) : ℤ))).injective
        rw [← Equiv.Perm.mul_apply, ← zpow_add, h1]
        have : (per qo : ℤ) * ((l + 1 : ℕ) : ℤ) + (per qo : ℤ) * Int.negSucc l = 0 := by
          have : Int.negSucc l = -((l + 1 : ℕ) : ℤ) := rfl; rw [this]; ring
        rw [this, zpow_zero, Equiv.Perm.one_apply]
    refine Finite.of_surjective
      (fun p : Σ qo : Quotient (permOrbitRel (mkσ 0)), Fin (per qo) =>
        ((mkσ 0) ^ (p.2.1 : ℤ)) (rep p.1)) ?_
    intro ω
    set qo := Quotient.mk (permOrbitRel (mkσ 0)) ω
    have hrel : (permOrbitRel (mkσ 0)).r (rep qo) ω := Quotient.exact (hrep qo)
    rcases hrel with ⟨m, hm⟩
    have hp0 : (0 : ℤ) < (per qo : ℤ) := Int.natCast_pos.mpr (hper_pos qo)
    let r : ℤ := m % (per qo : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg m hp0.ne'
    have hr1 : r < (per qo : ℤ) := Int.emod_lt_of_pos m hp0
    refine ⟨⟨qo, ⟨r.toNat, by omega⟩⟩, ?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg hr0, ← hm]
    have hdiv : m = r + (per qo : ℤ) * (m / (per qo : ℤ)) := by
      linarith [Int.mul_ediv_add_emod m (per qo : ℤ)]
    conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hper_mul]
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hsum5 : numOrbits (mkσ 0) + numOrbits (mkσ 1) + numOrbits (mkσ 2) + numOrbits (mkσ 3) =
    5 := by
    classical
    let _ : ∀ i : Fin 4, DecidableRel (permOrbitRel (mkσ i)).r := fun _ => Classical.decRel _
    have hcard : Fintype.card (Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))) = 5 := by
      simpa using Fintype.card_congr eSig
    rw [Fintype.card_sigma, Fin.sum_univ_four] at hcard
    simpa [numOrbits, add_assoc] using hcard
  exact no_four_perms_five_orbits ![mkσ 3, mkσ 2, mkσ 1, mkσ 0] hσ_prod
    (by simp [Fin.sum_univ_four]; linarith)

/-- No marked Fuchsian group of type `(0, 5)` has parabolic fixed-point set in the
`PSL(2, ℝ)`-class of `orbitS a` when `a > 0` is transcendental over `ℚ`! -/
private lemma no_marked05_same_fxp {a : ℝ} (ha : 0 < a) (htr : Transcendental ℚ a)
    (ρ : SurfaceGroup 0 5 →* PSL2R)
    (hinj : Function.Injective ρ)
    (hcusp : ∀ j : Fin 5, IsParabolic (ρ (cuspGen 0 5 j)))
    (honly : ∀ γ ∈ ρ.range, IsParabolic γ →
      ∃ j : Fin 5, ∃ m : ℤ, m ≠ 0 ∧ ∃ h ∈ ρ.range, h * γ * h⁻¹ = ρ (cuspGen 0 5 j) ^ m)
    (hsame : ∃ B : SL2R, sl2ActBoundary B '' orbitS a ha = parabolicFixedPoints ρ.range) :
    False := by
  -- Step 1: Conjugate `ρ` by `B⁻¹` so that `parabolicFixedPoints Γ₂ = orbitS a ha`.
  rcases hsame with ⟨B, hB⟩
  let conjHom : PSL2R →* PSL2R := MulEquiv.toMonoidHom (MulAut.conj (mkPSL B⁻¹))
  let ρ' : SurfaceGroup 0 5 →* PSL2R := conjHom.comp ρ
  have hconj_inj : Function.Injective conjHom := (MulAut.conj (mkPSL B⁻¹)).injective
  have hinj' : Function.Injective ρ' := hconj_inj.comp hinj
  let Γ₂ : Subgroup PSL2R := ρ'.range
  have hfxp : parabolicFixedPoints Γ₂ = orbitS a ha := by
    have hrange : Γ₂ = ρ.range.map conjHom := by
      ext x; simp [Γ₂, ρ', MonoidHom.mem_range, Subgroup.mem_map]
    rw [hrange, ← parabolicFixedPoints_conj ρ.range B⁻¹, ← hB]
    ext x; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [← sl2ActBoundary_mul, inv_mul_cancel, sl2ActBoundary_one]
    · intro hx
      exact ⟨sl2ActBoundary B x, ⟨x, hx, rfl⟩, by
        rw [← sl2ActBoundary_mul, inv_mul_cancel, sl2ActBoundary_one]⟩
  have hcusp' : ∀ j : Fin 5, IsParabolic (ρ' (cuspGen 0 5 j)) := fun j =>
    isParabolic_conj (hcusp j) (mkPSL B⁻¹)
  have honly' : ∀ γ ∈ Γ₂, IsParabolic γ →
      ∃ j : Fin 5, ∃ m : ℤ, m ≠ 0 ∧ ∃ h ∈ Γ₂, h * γ * h⁻¹ = ρ' (cuspGen 0 5 j) ^ m := by
    rintro _ ⟨s, rfl⟩ hpar
    have hpar0 : IsParabolic (ρ s) := by
      have := isParabolic_conj hpar (mkPSL B)
      have heq : mkPSL B * ρ' s * (mkPSL B)⁻¹ = ρ s := by
        change mkPSL B * (mkPSL B⁻¹ * ρ s * (mkPSL B⁻¹)⁻¹) * (mkPSL B)⁻¹ = ρ s
        simp [map_inv]; group
      rwa [heq] at this
    obtain ⟨j, m, hm, _, ⟨u, rfl⟩, hconj⟩ := honly (ρ s) ⟨s, rfl⟩ hpar0
    refine ⟨j, m, hm, ρ' u, ⟨u, rfl⟩, ?_⟩
    change conjHom (ρ u) * conjHom (ρ s) * (conjHom (ρ u))⁻¹ = (conjHom (ρ (cuspGen 0 5 j))) ^ m
    rw [← map_inv, ← map_mul, ← map_mul, hconj, map_zpow]
  have htrans_add : ∀ s x : ℝ, sl2ActBoundary (transSL s) (some x) = some (x + s) := by
    intro s x; simp [sl2ActBoundary, transSL, mkSL2, add_comm]
  have htrans_rigid := orbitS_trans_rigid ha htr
  -- Step 3: Build `Δ = {mkPSL (wordE w)}`, parity `φ : Δ → Bool × Bool`, and `K = ker φ`!
  let delta : Subgroup PSL2R :=
    { carrier := {γ | ∃ w : List (Fin 3), mkPSL (wordE a ha w) = γ}
      one_mem' := ⟨[], map_one mkPSL⟩
      mul_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ =>
        ⟨w₁ ++ w₂, by rw [mkPSL_wordE_append, h₁, h₂]⟩
      inv_mem' := fun ⟨w, hw⟩ =>
        ⟨w.reverse, by rw [mkPSL_wordE_reverse a ha mkPSL_eq_iff, hw]⟩ }
  let P : PSL2R := mkPSL (transSL (-(a + 2)))
  have hP_delta : P ∈ delta := ⟨[0, 1, 2], by
    simp only [P, wordE, mul_one, invE_012, mkPSL_eq_iff]; right; trivial⟩
  have hstab_none : ∀ w : List (Fin 3),
      sl2ActBoundary (wordE a ha w) none = none → ∃ m : ℤ, mkPSL (wordE a ha w) = P ^ m := by
    intro w hfix
    have hred_eq := mkPSL_wordE_redW a ha mkPSL_eq_iff w
    have hfix' : sl2ActBoundary (wordE a ha (redW w)) none = none :=
      (sl2ActBoundary_eq_of_mkPSL hred_eq none).trans hfix
    rw [wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero] at hfix'
    have hq0 : (wordActP (redW w) (1, 0)).2 = 0 := by
      by_contra hq; simp [evalPQ, hq] at hfix'
    obtain ⟨m, hm⟩ := mkPSL_wordE_isPWord a ha mkPSL_eq_iff transSL_zpow
      (wordActP_fix_inf (redW_isReduced w) hq0)
    exact ⟨m, hred_eq.symm.trans hm⟩
  have hpar_eq : ∀ w₁ w₂ : List (Fin 3),
      mkPSL (wordE a ha w₁) = mkPSL (wordE a ha w₂) → wordPar w₁ = wordPar w₂ := by
    intro w₁ w₂ heq
    have h1 : mkPSL (wordE a ha (w₁ ++ w₂.reverse)) = 1 := by
      rw [mkPSL_wordE_append, mkPSL_wordE_reverse a ha mkPSL_eq_iff, heq, mul_inv_cancel]
    have hfix : sl2ActBoundary (wordE a ha (redW (w₁ ++ w₂.reverse))) none = none := by
      rw [sl2ActBoundary_eq_of_mkPSL ((mkPSL_wordE_redW a ha mkPSL_eq_iff _).trans h1),
        sl2ActBoundary_one]
    rw [wordE_act_none ha htr sl2ActBoundary_one sl2ActBoundary_mul actP_ne_zero] at hfix
    have hq0 : (wordActP (redW (w₁ ++ w₂.reverse)) (1, 0)).2 = 0 := by
      by_contra hq; simp [evalPQ, hq] at hfix
    have hp0 : wordPar (w₁ ++ w₂.reverse) = (false, false) := by
      rw [← wordPar_redW]
      exact wordPar_isPWord (wordActP_fix_inf (redW_isReduced (w₁ ++ w₂.reverse)) hq0)
    rw [wordPar_append, wordPar_reverse] at hp0
    calc wordPar w₁ = xor2 (wordPar w₁) (xor2 (wordPar w₂) (wordPar w₂)) := by
          rw [xor2_self, xor2_false]
      _ = xor2 (xor2 (wordPar w₁) (wordPar w₂)) (wordPar w₂) := (xor2_assoc _ _ _).symm
      _ = wordPar w₂ := by rw [hp0, xor2_comm, xor2_false]
  let K : Subgroup PSL2R :=
    { carrier := {γ | ∃ w : List (Fin 3), mkPSL (wordE a ha w) = γ ∧ wordPar w = (false, false)}
      one_mem' := ⟨[], map_one mkPSL, rfl⟩
      mul_mem' := fun ⟨w₁, h₁, p₁⟩ ⟨w₂, h₂, p₂⟩ =>
        ⟨w₁ ++ w₂, by rw [mkPSL_wordE_append, h₁, h₂], by rw [wordPar_append, p₁, p₂]; rfl⟩
      inv_mem' := fun ⟨w, hw, pw⟩ =>
        ⟨w.reverse, by rw [mkPSL_wordE_reverse a ha mkPSL_eq_iff, hw], by
          rw [wordPar_reverse, pw]⟩ }
  have hP_K : P ∈ K := ⟨[0, 1, 2], by
    simp only [P, wordE, mul_one, invE_012, mkPSL_eq_iff]; right; trivial, rfl⟩
  have hK_conj : ∀ {γ}, γ ∈ K → ∀ w : List (Fin 3),
      mkPSL (wordE a ha w) * γ * (mkPSL (wordE a ha w))⁻¹ ∈ K := by
    rintro _ ⟨u, rfl, hu⟩ w
    refine ⟨w ++ u ++ w.reverse, ?_, ?_⟩
    · simp [mkPSL_wordE_append, mkPSL_wordE_reverse a ha mkPSL_eq_iff, mul_assoc]
    · rw [wordPar_append, wordPar_append, wordPar_reverse, hu, xor2_false, xor2_self]
  -- Coset words `tw : Fin 4 → List (Fin 3)` and elements `t i = mkPSL (wordE (tw i))`, `r i = t
  -- i * P * (t i)⁻¹`.
  let tw : Fin 4 → List (Fin 3)
    | 0 => []
    | 1 => [2]
    | 2 => [1]
    | 3 => [0]
  let tElt : Fin 4 → PSL2R := fun i => mkPSL (wordE a ha (tw i))
  let rElt : Fin 4 → PSL2R := fun i => tElt i * P * (tElt i)⁻¹
  have hr_K : ∀ i : Fin 4, rElt i ∈ K := fun i => hK_conj hP_K (tw i)
  have hr_prod : rElt 0 * rElt 1 * rElt 2 * rElt 3 = 1 := by
    set e0 := mkPSL (invE a ha 0)
    set e1 := mkPSL (invE a ha 1)
    set e2 := mkPSL (invE a ha 2)
    have he0 : e0 * e0 = 1 := mkPSL_invE_sq a ha 0 mkPSL_eq_iff
    have he1 : e1 * e1 = 1 := mkPSL_invE_sq a ha 1 mkPSL_eq_iff
    have he2 : e2 * e2 = 1 := mkPSL_invE_sq a ha 2 mkPSL_eq_iff
    have hi0 : e0⁻¹ = e0 := (eq_inv_of_mul_eq_one_left he0).symm
    have hi1 : e1⁻¹ = e1 := (eq_inv_of_mul_eq_one_left he1).symm
    have hi2 : e2⁻¹ = e2 := (eq_inv_of_mul_eq_one_left he2).symm
    have hPe : P = e0 * e1 * e2 := by
      have : P = mkPSL (invE a ha 0 * (invE a ha 1 * invE a ha 2)) := by
        rw [invE_012]; dsimp [P]; rw [mkPSL_eq_iff]; right; rw [neg_neg]
      rw [this, map_mul, map_mul, mul_assoc]
    have ht0 : tElt 0 = 1 := by simp [tElt, tw, wordE]
    have ht1 : tElt 1 = e2 := by simp [tElt, tw, wordE, e2]
    have ht2 : tElt 2 = e1 := by simp [tElt, tw, wordE, e1]
    have ht3 : tElt 3 = e0 := by simp [tElt, tw, wordE, e0]
    dsimp only [rElt]
    rw [ht0, ht1, ht2, ht3, inv_one, one_mul, mul_one, hi0, hi1, hi2, hPe]
    have step : ∀ (g y : PSL2R), g * g = 1 → g * (g * y) = y := fun g y hg => by
      rw [← mul_assoc, hg, one_mul]
    simp only [mul_assoc, step e2 _ he2, step e1 _ he1, step e0 _ he0, he0, he2, mul_one]
  -- Boundary action `actB` of `PSL2R`:
  let actB : PSL2R → Option ℝ → Option ℝ := pslActB sl2ActBoundary_eq_of_mkPSL
  have hactB_mk : ∀ (A : SL2R) x, actB (mkPSL A) x = sl2ActBoundary A x := fun _ _ => rfl
  have hactB_one : ∀ x, actB 1 x = x := fun x => sl2ActBoundary_one x
  have hactB_mul : ∀ g₁ g₂ x, actB (g₁ * g₂) x = actB g₁ (actB g₂ x) := by
    intro g₁ g₂ x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) g₁
    obtain ⟨C, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) g₂
    exact sl2ActBoundary_mul A C x
  let cuspX : Fin 4 → Option ℝ := fun i => actB (tElt i) none
  have hK_decomp : ∀ s ∈ orbitS a ha, ∃ i : Fin 4, ∃ k ∈ K, actB k (cuspX i) = s := by
    rintro _ ⟨w, rfl⟩
    have hex_i : ∃ i : Fin 4, wordPar (tw i) = wordPar w := by
      rcases hp : wordPar w with ⟨(_ | _), (_ | _)⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
    rcases hex_i with ⟨i, hi⟩
    refine ⟨i, mkPSL (wordE a ha w) * (tElt i)⁻¹,
      ⟨w ++ (tw i).reverse, by
        simp [tElt, mkPSL_wordE_append, mkPSL_wordE_reverse a ha mkPSL_eq_iff],
        by
          have htw : wordPar (tw i).reverse = wordPar (tw i) := by fin_cases i <;> rfl
          rw [wordPar_append, htw, hi, xor2_self]⟩, ?_⟩
    dsimp [cuspX]; rw [← hactB_mul, inv_mul_cancel_right]; rfl
  have hP_pow_fix : ∀ m : ℤ, actB (P ^ m) none = none := by
    intro m; dsimp [P]; rw [← map_zpow, transSL_zpow, hactB_mk]
    simp [sl2ActBoundary, transSL, mkSL2]
  have hP_pow_only_fix : ∀ {m : ℤ}, m ≠ 0 → ∀ {x}, actB (P ^ m) x = x → x = none := by
    intro m hm x hfix
    dsimp [P] at hfix; rw [← map_zpow, transSL_zpow, hactB_mk] at hfix
    cases x with
    | none => rfl
    | some y =>
      rw [htrans_add, Option.some.injEq] at hfix
      have h0 : (m : ℝ) * -(a + 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hm0 | ha0
      · exact (hm (Int.cast_eq_zero.mp hm0)).elim
      · linarith
  have hK_unique : ∀ {i j : Fin 4} {k₁ k₂ : PSL2R}, k₁ ∈ K → k₂ ∈ K →
      actB k₁ (cuspX i) = actB k₂ (cuspX j) → i = j ∧ ∃ m : ℤ, k₂ = k₁ * (rElt i) ^ m := by
    rintro i j _ _ ⟨w₁, rfl, p₁⟩ ⟨w₂, rfl, p₂⟩ heq
    have hfix : sl2ActBoundary (wordE a ha ((tw i).reverse ++ w₁.reverse ++ w₂ ++ tw j)) none =
      none := by
      rw [← hactB_mk]
      simp only [mkPSL_wordE_append, mkPSL_wordE_reverse a ha mkPSL_eq_iff]
      have hassoc : (tElt i)⁻¹ * (mkPSL (wordE a ha w₁))⁻¹ * mkPSL (wordE a ha w₂) * tElt j =
          (tElt i)⁻¹ * ((mkPSL (wordE a ha w₁))⁻¹ * (mkPSL (wordE a ha w₂) * tElt j)) := by group
      change actB ((tElt i)⁻¹ * (mkPSL (wordE a ha w₁))⁻¹ * mkPSL (wordE a ha w₂) * tElt j) none
        = none
      rw [hassoc, hactB_mul, hactB_mul, hactB_mul]
      change actB (tElt i)⁻¹ (actB (mkPSL (wordE a ha w₁))⁻¹ (actB (mkPSL (wordE a ha w₂)) (cuspX
        j))) = none
      rw [← heq, ← hactB_mul (mkPSL (wordE a ha w₁))⁻¹, inv_mul_cancel, hactB_one]
      dsimp [cuspX]; rw [← hactB_mul, inv_mul_cancel, hactB_one]
    obtain ⟨m, hm⟩ := hstab_none _ hfix
    have hpar_m : wordPar ((tw i).reverse ++ w₁.reverse ++ w₂ ++ tw j) = (false, false) := by
      have hPm : P ^ m = mkPSL (wordE a ha (
          if 0 ≤ m then (List.replicate m.natAbs [0, 1, 2]).flatten
          else (List.replicate m.natAbs [2, 1, 0]).flatten)) := by
        have h012 : mkPSL (wordE a ha [0, 1, 2]) = P := by
          simp only [P, wordE, mul_one, invE_012, mkPSL_eq_iff]; right; trivial
        have h210 : mkPSL (wordE a ha [2, 1, 0]) = P⁻¹ := by
          have h1 : mkPSL (wordE a ha [2, 1, 0]) = mkPSL (transSL (a + 2)) := by
            simp only [wordE, mul_one, invE_210]
          rw [h1]; dsimp [P]; rw [← map_inv, ← zpow_neg_one, transSL_zpow]; congr 2; ring
        have hrep : ∀ (n : ℕ) (u : List (Fin 3)),
            mkPSL (wordE a ha (List.replicate n u).flatten) = (mkPSL (wordE a ha u)) ^ n := by
          intro n u; induction n with
          | zero => simp [wordE]
          | succ k ih => rw [List.replicate_succ, List.flatten_cons, mkPSL_wordE_append, ih,
            pow_succ']
        split_ifs with h0
        · rw [hrep, h012, ← zpow_natCast, Int.natAbs_of_nonneg h0]
        · rw [hrep, h210, inv_pow, ← zpow_natCast, ← zpow_neg]
          congr 1; omega
      rw [hpar_eq _ _ (hm.trans hPm)]
      split_ifs
      · exact wordPar_isPWord (Or.inl ⟨m.natAbs, rfl⟩)
      · exact wordPar_isPWord (Or.inr ⟨m.natAbs, rfl⟩)
    simp only [wordPar_append, wordPar_reverse, p₁, p₂, xor2_false] at hpar_m
    have hij : i = j := by fin_cases i <;> fin_cases j <;>
      simp [tw, wordPar, genPar, xor2] at hpar_m ⊢
    subst hij
    refine ⟨rfl, m, ?_⟩
    simp only [mkPSL_wordE_append, mkPSL_wordE_reverse a ha mkPSL_eq_iff] at hm
    change (tElt i)⁻¹ * (mkPSL (wordE a ha w₁))⁻¹ * mkPSL (wordE a ha w₂) * tElt i = P ^ m at hm
    have hpow : (rElt i) ^ m = tElt i * P ^ m * (tElt i)⁻¹ :=
      (map_zpow (MulEquiv.toMonoidHom (MulAut.conj (tElt i))) P m).symm
    rw [hpow, ← hm]; group
  -- Step 4: Every parabolic `q ∈ Γ₂` fixing `actB δ none` (`δ ∈ Δ`) equals `δ * P^m * δ⁻¹` (`m ≠
  -- 0`),
  -- hence lies in `K` and has a unique fixed point; therefore `Γ₂ ≤ K`!
  have hpar_in_Gamma2 : ∀ {q : PSL2R}, q ∈ Γ₂ → IsParabolic q →
      ∀ (w : List (Fin 3)), actB q (actB (mkPSL (wordE a ha w)) none) =
        actB (mkPSL (wordE a ha w)) none →
      ∃ m : ℤ, m ≠ 0 ∧ q = mkPSL (wordE a ha w) * P ^ m * (mkPSL (wordE a ha w))⁻¹ := by
    intro q hq hpar w hfix
    set D := wordE a ha w
    set δ := mkPSL D
    let q' : PSL2R := δ⁻¹ * q * δ
    have hpar' : IsParabolic q' := by
      have := isParabolic_conj hpar δ⁻¹; simpa [q', mul_assoc] using this
    obtain ⟨Q', hQ'⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) q'
    change mkPSL Q' = q' at hQ'
    have hfix' : sl2ActBoundary Q' none = none := by
      rw [← hactB_mk, hQ']
      dsimp [q']; rw [hactB_mul, hactB_mul, hfix, ← hactB_mul, inv_mul_cancel, hactB_one]
    obtain ⟨t, ht0, hq'_eq⟩ := parabolic_fix_none_eq_transSL hpar' hQ' hfix'
    have hpres : ∀ k : ℤ, ∀ x ∈ orbitS a ha,
        sl2ActBoundary (transSL ((k : ℝ) * (-t))) x ∈ orbitS a ha := by
      intro k x hx
      rw [← transSL_zpow, ← hactB_mk, map_zpow, ← hq'_eq]
      have hpow : q' ^ k = δ⁻¹ * q ^ k * δ := by
        have := (map_zpow (MulEquiv.toMonoidHom (MulAut.conj δ⁻¹)) q k).symm
        simpa [q', mul_assoc] using this
      have hδx : actB δ x ∈ parabolicFixedPoints Γ₂ := by
        rw [hfxp]; rcases hx with ⟨u, rfl⟩
        exact ⟨w ++ u, by rw [← hactB_mk, mkPSL_wordE_append, hactB_mul]; rfl⟩
      have hqk : actB (q ^ k) (actB δ x) ∈ parabolicFixedPoints Γ₂ := by
        obtain ⟨Qk, hQk⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) (q ^ k)
        change mkPSL Qk = q ^ k at hQk
        rw [← hQk]; exact parabolicFixedPoints_act_mem (hQk.symm ▸ Γ₂.zpow_mem hq k) hδx
      rw [hfxp] at hqk; rcases hqk with ⟨v, hv⟩
      refine ⟨w.reverse ++ v, ?_⟩
      rw [hpow, hactB_mul, hactB_mul, ← hactB_mk, mkPSL_wordE_append,
        mkPSL_wordE_reverse a ha mkPSL_eq_iff, hactB_mul, hactB_mk, hv]
    obtain ⟨m, hm⟩ := htrans_rigid (-t) hpres
    have hm0 : m ≠ 0 := fun h => ht0 (by rw [h] at hm; simp at hm; linarith)
    refine ⟨-m, neg_ne_zero.mpr hm0, ?_⟩
    have hq'P : q' = P ^ (-m) := by
      rw [hq'_eq, hm]; dsimp [P]; rw [← map_zpow, transSL_zpow]; congr 2; push_cast; ring
    calc q = δ * q' * δ⁻¹ := by simp [q', mul_assoc]
      _ = δ * P ^ (-m) * δ⁻¹ := by rw [hq'P]
  have hpar_Gamma2_K : ∀ {q : PSL2R}, q ∈ Γ₂ → IsParabolic q → q ∈ K := by
    intro q hq hpar
    obtain ⟨x, A, hA, hfix⟩ := isParabolic_exists_fix hpar
    have hx : x ∈ orbitS a ha := hfxp ▸ ⟨q, hq, hpar, A, hA, hfix⟩
    rcases hx with ⟨w, rfl⟩
    have hfixB : actB q (actB (mkPSL (wordE a ha w)) none) = actB (mkPSL (wordE a ha w)) none := by
      rw [← hA]; exact hfix
    obtain ⟨m, _, rfl⟩ := hpar_in_Gamma2 hq hpar w hfixB
    exact hK_conj (K.zpow_mem hP_K m) w
  have hGamma2_le_K : Γ₂ ≤ K := by
    let qmk : FreeGroup (SurfaceGen 0 5) →* SurfaceGroup 0 5 := QuotientGroup.mk' _
    rintro _ ⟨s, rfl⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ s
    change (ρ'.comp qmk) w ∈ K
    exact FreeGroup.induction_on w (by rw [map_one]; exact K.one_mem)
      (fun x => by
        rcases x with ⟨i, _⟩ | j
        · exact Fin.elim0 i
        · exact hpar_Gamma2_K ⟨cuspGen 0 5 j, rfl⟩ (hcusp' j))
      (fun x hx => by rw [map_inv]; exact K.inv_mem hx)
      (fun x y hx hy => by rw [map_mul]; exact K.mul_mem hx hy)
  -- Step 5: Right permutation action of `rElt 0..3` on right cosets `Ω = Γ₂ \ K`!
  let cosetRel : Setoid K :=
    { r := fun k₁ k₂ => (k₁ : PSL2R) * (k₂ : PSL2R)⁻¹ ∈ Γ₂
      iseqv := ⟨fun k => by simp [Γ₂.one_mem],
        fun h => by simpa using Γ₂.inv_mem h,
        fun {k₁ k₂ k₃} h₁ h₂ => by
          have := Γ₂.mul_mem h₁ h₂
          convert this using 1; group⟩ }
  let Ω := Quotient cosetRel
  let mkσ : Fin 4 → Equiv.Perm Ω := fun i =>
    { toFun := Quotient.lift (fun k : K => Quotient.mk cosetRel ⟨k.1 * rElt i,
      K.mul_mem k.2 (hr_K i)⟩)
        (fun k₁ k₂ h => Quotient.sound (by
          have heq : (k₁.1 * rElt i) * (k₂.1 * rElt i)⁻¹ = k₁.1 * k₂.1⁻¹ := by group
          change (k₁.1 * rElt i) * (k₂.1 * rElt i)⁻¹ ∈ Γ₂; rwa [heq]))
      invFun := Quotient.lift (fun k : K => Quotient.mk cosetRel ⟨k.1 * (rElt i)⁻¹,
        K.mul_mem k.2 (K.inv_mem (hr_K i))⟩)
        (fun k₁ k₂ h => Quotient.sound (by
          have heq : (k₁.1 * (rElt i)⁻¹) * (k₂.1 * (rElt i)⁻¹)⁻¹ = k₁.1 * k₂.1⁻¹ := by group
          change (k₁.1 * (rElt i)⁻¹) * (k₂.1 * (rElt i)⁻¹)⁻¹ ∈ Γ₂; rwa [heq]))
      left_inv := fun q => Quotient.inductionOn q fun k => Quotient.sound (by
        change k.1 * rElt i * (rElt i)⁻¹ * k.1⁻¹ ∈ Γ₂; simp [Γ₂.one_mem])
      right_inv := fun q => Quotient.inductionOn q fun k => Quotient.sound (by
        change k.1 * (rElt i)⁻¹ * rElt i * k.1⁻¹ ∈ Γ₂; simp [Γ₂.one_mem]) }
  have hσ_zpow : ∀ (i : Fin 4) (m : ℤ) (k : K),
      ((mkσ i) ^ m) (Quotient.mk cosetRel k) =
        Quotient.mk cosetRel ⟨k.1 * (rElt i) ^ m, K.mul_mem k.2 (K.zpow_mem (hr_K i) m)⟩ := by
    intro i m
    have hnat : ∀ (n : ℕ) (k : K), ((mkσ i) ^ n) (Quotient.mk cosetRel k) =
        Quotient.mk cosetRel ⟨k.1 * (rElt i) ^ n, K.mul_mem k.2 (K.pow_mem (hr_K i) n)⟩ := by
      intro n; induction n with
      | zero => intro k; apply Quotient.sound; change k.1 * (k.1 * 1)⁻¹ ∈ Γ₂; simp [Γ₂.one_mem]
      | succ l ih =>
        intro k; rw [pow_succ', Equiv.Perm.mul_apply, ih]
        apply Quotient.sound
        change (k.1 * rElt i ^ l * rElt i) * (k.1 * rElt i ^ (l + 1))⁻¹ ∈ Γ₂
        rw [pow_succ, ← mul_assoc k.1, mul_inv_cancel]; exact Γ₂.one_mem
    intro k; cases m with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat n k
    | negSucc n =>
      change ((mkσ i) ^ (n + 1))⁻¹ (Quotient.mk cosetRel k) = _
      apply ((mkσ i) ^ (n + 1)).injective
      have hcan : ((mkσ i) ^ (n + 1)) (((mkσ i) ^ (n + 1))⁻¹ (Quotient.mk cosetRel k)) =
          Quotient.mk cosetRel k := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hcan, hnat]
      apply Quotient.sound
      change k.1 * (k.1 * (rElt i) ^ (Int.negSucc n) * (rElt i) ^ (n + 1))⁻¹ ∈ Γ₂
      have : (rElt i) ^ (Int.negSucc n) * (rElt i) ^ (n + 1) = 1 := by
        rw [← zpow_natCast, ← zpow_add, show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega,
          zpow_zero]
      rw [mul_assoc k.1, this, mul_one, mul_inv_cancel]; exact Γ₂.one_mem
  have hσ_prod : mkσ 3 * mkσ 2 * mkσ 1 * mkσ 0 = 1 := by
    ext q; refine Quotient.inductionOn q fun k => ?_
    change mkσ 3 (mkσ 2 (mkσ 1 (mkσ 0 (Quotient.mk cosetRel k)))) = Quotient.mk cosetRel k
    apply Quotient.sound
    change k.1 * rElt 0 * rElt 1 * rElt 2 * rElt 3 * k.1⁻¹ ∈ Γ₂
    have : k.1 * rElt 0 * rElt 1 * rElt 2 * rElt 3 = k.1 * (rElt 0 * rElt 1 * rElt 2 * rElt 3) :=
      by
      group
    rw [this, hr_prod, mul_one, mul_inv_cancel]; exact Γ₂.one_mem
  -- Step 6: Bijection `(Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))) ≃ (Γ₂ \ orbitS) ≃ Fin 5`!
  let orbRel : Setoid (orbitS a ha) :=
    { r := fun s₁ s₂ => ∃ γ ∈ Γ₂, actB γ s₁.1 = s₂.1
      iseqv := ⟨fun s => ⟨1, Γ₂.one_mem, hactB_one s.1⟩,
        fun ⟨γ, hγ, h⟩ => ⟨γ⁻¹, Γ₂.inv_mem hγ, by rw [← h, ← hactB_mul, inv_mul_cancel,
          hactB_one]⟩,
        fun ⟨γ₁, h₁, e₁⟩ ⟨γ₂, h₂, e₂⟩ => ⟨γ₂ * γ₁, Γ₂.mul_mem h₂ h₁, by rw [hactB_mul, e₁, e₂]⟩⟩ }
  have hkx_mem : ∀ (i : Fin 4) (k : K), actB k.1 (cuspX i) ∈ orbitS a ha := by
    intro i k; rcases k.2 with ⟨w, hw, _⟩
    exact ⟨w ++ tw i, by rw [← hactB_mk, mkPSL_wordE_append, hw, hactB_mul]⟩
  have hr_fix : ∀ (i : Fin 4) (m : ℤ), actB ((rElt i) ^ m) (cuspX i) = cuspX i := by
    intro i m
    have hpow : (rElt i) ^ m = tElt i * P ^ m * (tElt i)⁻¹ :=
      (map_zpow (MulEquiv.toMonoidHom (MulAut.conj (tElt i))) P m).symm
    dsimp [cuspX]; rw [hpow, hactB_mul, hactB_mul, ← hactB_mul (tElt i)⁻¹,
      inv_mul_cancel, hactB_one, hP_pow_fix]
  let F : (Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))) → Quotient orbRel :=
    fun ⟨i, qo⟩ => Quotient.liftOn qo
      (fun q : Ω => Quotient.liftOn q
        (fun k : K => Quotient.mk orbRel ⟨actB k.1 (cuspX i), hkx_mem i k⟩)
        (fun k₁ k₂ hk => Quotient.sound ⟨k₂.1 * k₁.1⁻¹, by
          have := Γ₂.inv_mem hk; simpa using this,
          by change actB (k₂.1 * k₁.1⁻¹) (actB k₁.1 (cuspX i)) = actB k₂.1 (cuspX i)
             rw [← hactB_mul, inv_mul_cancel_right]⟩))
      (fun q₁ q₂ ⟨m, hm⟩ => by
        refine Quotient.inductionOn₂ q₁ q₂ (fun k₁ k₂ hm => ?_) hm
        rw [hσ_zpow] at hm
        have hrel : (k₁.1 * (rElt i) ^ m) * k₂.1⁻¹ ∈ Γ₂ := Quotient.exact hm
        apply Quotient.sound
        refine ⟨k₂.1 * ((rElt i) ^ m)⁻¹ * k₁.1⁻¹, by simpa [mul_assoc] using Γ₂.inv_mem hrel, ?_⟩
        change actB (k₂.1 * ((rElt i) ^ m)⁻¹ * k₁.1⁻¹) (actB k₁.1 (cuspX i)) = actB k₂.1 (cuspX i)
        have hmul_eq : k₂.1 * ((rElt i) ^ m)⁻¹ * k₁.1⁻¹ * k₁.1 = k₂.1 * (rElt i) ^ (-m) := by
          rw [zpow_neg]; group
        rw [← hactB_mul, hmul_eq, hactB_mul, hr_fix])
  have hF_bij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, qo₁⟩ ⟨i₂, qo₂⟩ heq
      refine Quotient.inductionOn₂ qo₁ qo₂ (fun q₁ q₂ heq => ?_) heq
      refine Quotient.inductionOn₂ q₁ q₂ (fun k₁ k₂ heq => ?_) heq
      rcases Quotient.exact heq with ⟨γ, hγ, hact⟩
      rw [← hactB_mul] at hact
      obtain ⟨rfl, m, hm⟩ := hK_unique (K.mul_mem (hGamma2_le_K hγ) k₁.2) k₂.2 hact
      congr 1; apply Quotient.sound; refine ⟨m, ?_⟩
      rw [hσ_zpow]; apply Quotient.sound
      change k₁.1 * (rElt i₁) ^ m * k₂.1⁻¹ ∈ Γ₂
      rw [hm]; have : k₁.1 * (rElt i₁) ^ m * (γ * k₁.1 * (rElt i₁) ^ m)⁻¹ = γ⁻¹ := by group
      rw [this]; exact Γ₂.inv_mem hγ
    · intro qs; refine Quotient.inductionOn qs fun s => ?_
      obtain ⟨i, k, hk, heq⟩ := hK_decomp s.1 s.2
      refine ⟨⟨i, Quotient.mk _ (Quotient.mk cosetRel ⟨k, hk⟩)⟩, Quotient.sound ?_⟩
      exact ⟨1, Γ₂.one_mem, (hactB_one _).trans heq⟩
  -- Map `G : Fin 5 → Quotient orbRel` using peripheral fixed points!
  have hcusp_fix : ∀ j : Fin 5, ∃ s : orbitS a ha, actB (ρ' (cuspGen 0 5 j)) s.1 = s.1 := by
    intro j
    obtain ⟨x, A, hA, hfix⟩ := isParabolic_exists_fix (hcusp' j)
    refine ⟨⟨x, hfxp ▸ ⟨ρ' (cuspGen 0 5 j), ⟨cuspGen 0 5 j, rfl⟩, hcusp' j, A, hA, hfix⟩⟩, ?_⟩
    change actB (ρ' (cuspGen 0 5 j)) x = x; rw [← hA]; exact hfix
  let cFix : Fin 5 → orbitS a ha := fun j => Classical.choose (hcusp_fix j)
  have hcFix : ∀ j : Fin 5, actB (ρ' (cuspGen 0 5 j)) (cFix j).1 = (cFix j).1 :=
    fun j => Classical.choose_spec (hcusp_fix j)
  let G : Fin 5 → Quotient orbRel := fun j => Quotient.mk orbRel (cFix j)
  have hpar_unique_fix : ∀ {q : PSL2R}, q ∈ Γ₂ → IsParabolic q →
      ∀ {x y : Option ℝ}, x ∈ orbitS a ha → actB q x = x → actB q y = y → x = y := by
    intro q hq hpar x y hx hfx hfy
    rcases hx with ⟨w, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hpar_in_Gamma2 hq hpar w hfx
    set δ := mkPSL (wordE a ha w)
    have hfy' : actB (P ^ m) (actB δ⁻¹ y) = actB δ⁻¹ y := by
      have h1 : actB (δ⁻¹ * (δ * P ^ m * δ⁻¹)) y = actB δ⁻¹ y := by rw [hactB_mul, hfy]
      have h2 : δ⁻¹ * (δ * P ^ m * δ⁻¹) = P ^ m * δ⁻¹ := by group
      rw [h2, hactB_mul] at h1; exact h1
    have hnone := hP_pow_only_fix hm hfy'
    calc actB δ none = actB δ (actB δ⁻¹ y) := by rw [hnone]
      _ = y := by rw [← hactB_mul, mul_inv_cancel, hactB_one]
  have hactB_zpow_fix : ∀ {q : PSL2R} {x : Option ℝ}, actB q x = x →
    ∀ m : ℤ, actB (q ^ m) x = x := by
    intro q x h m
    have hnat : ∀ n : ℕ, actB (q ^ n) x = x := fun n => by
      induction n with
      | zero => rw [pow_zero]; exact hactB_one x
      | succ k ih => rw [pow_succ', hactB_mul, ih, h]
    cases m with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
    | negSucc n =>
      rw [zpow_negSucc]
      conv_lhs => rw [← hnat (n + 1)]
      rw [← hactB_mul, inv_mul_cancel, hactB_one]
  have hG_bij : Function.Bijective G := by
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ heq
      rcases Quotient.exact heq with ⟨γ, ⟨u, rfl⟩, hact⟩
      set q₁ := ρ' (u * cuspGen 0 5 j₁ * u⁻¹)
      set q₂ := ρ' (cuspGen 0 5 j₂)
      have hq₁_par : IsParabolic q₁ := by
        dsimp [q₁]; rw [map_mul, map_mul, map_inv]; exact isParabolic_conj (hcusp' j₁) (ρ' u)
      have hq₁_fix : actB q₁ (cFix j₂).1 = (cFix j₂).1 := by
        dsimp [q₁]; rw [map_mul, map_mul, map_inv, hactB_mul, hactB_mul, ← hact,
          ← hactB_mul (ρ' u)⁻¹, inv_mul_cancel, hactB_one, hcFix j₁]
      rcases (cFix j₂).2 with ⟨w, hw⟩
      have hw' : actB (mkPSL (wordE a ha w)) none = (cFix j₂).1 := hw
      obtain ⟨m₁, hm₁, heq₁⟩ := hpar_in_Gamma2 ⟨_, rfl⟩ hq₁_par w (hw'.symm ▸ hq₁_fix)
      obtain ⟨m₂, hm₂, heq₂⟩ := hpar_in_Gamma2 ⟨_, rfl⟩ (hcusp' j₂) w (hw'.symm ▸ hcFix j₂)
      have hcomm : q₁ ^ m₂ = q₂ ^ m₁ := by
        set δ := mkPSL (wordE a ha w)
        have hp1 : q₁ ^ m₂ = δ * (P ^ m₁) ^ m₂ * δ⁻¹ := by
          dsimp only [q₁]; rw [heq₁];
            exact (map_zpow (MulEquiv.toMonoidHom (MulAut.conj δ)) (P ^ m₁) m₂).symm
        have hp2 : q₂ ^ m₁ = δ * (P ^ m₂) ^ m₁ * δ⁻¹ := by
          dsimp only [q₂]; rw [heq₂];
            exact (map_zpow (MulEquiv.toMonoidHom (MulAut.conj δ)) (P ^ m₂) m₁).symm
        rw [hp1, hp2, ← zpow_mul, ← zpow_mul, mul_comm m₁ m₂]
      have hconj_pow : (u * cuspGen 0 5 j₁ * u⁻¹) ^ m₂ = u * (cuspGen 0 5 j₁) ^ m₂ * u⁻¹ :=
        (map_zpow (MulEquiv.toMonoidHom (MulAut.conj u)) _ m₂).symm
      have hgrp : u * (cuspGen 0 5 j₁) ^ m₂ * u⁻¹ = (cuspGen 0 5 j₂) ^ m₁ := by
        rw [← hconj_pow]; apply hinj'; simp only [map_zpow]; exact hcomm
      exact surf05_cusp_noncommensurable hm₂ hm₁ hgrp
    · intro qs; refine Quotient.inductionOn qs fun s => ?_
      have hs_fxp : s.1 ∈ parabolicFixedPoints Γ₂ := hfxp.symm ▸ s.2
      rcases hs_fxp with ⟨q, hq, hpar, A, hA, hfix⟩
      obtain ⟨j, m, hm, h, hh, hconj⟩ := honly' q hq hpar
      refine ⟨j, Quotient.sound ⟨h⁻¹, Γ₂.inv_mem hh, ?_⟩⟩
      have hcm_par : IsParabolic (ρ' (cuspGen 0 5 j) ^ m) := hconj ▸ isParabolic_conj hpar h
      have hf1 : actB (ρ' (cuspGen 0 5 j) ^ m) (cFix j).1 = (cFix j).1 :=
        hactB_zpow_fix (hcFix j) m
      have hf2 : actB (ρ' (cuspGen 0 5 j) ^ m) (actB h s.1) = actB h s.1 := by
        rw [← hconj, hactB_mul, hactB_mul, ← hactB_mul h⁻¹, inv_mul_cancel, hactB_one, ← hA,
          hactB_mk, hfix]
      have heq := hpar_unique_fix (Γ₂.zpow_mem ⟨_, rfl⟩ m) hcm_par (cFix j).2 hf1 hf2
      change actB h⁻¹ (cFix j).1 = s.1
      rw [heq, ← hactB_mul, inv_mul_cancel, hactB_one]
  let eSig : (Σ i : Fin 4, Quotient (permOrbitRel (mkσ i))) ≃ Fin 5 :=
    (Equiv.ofBijective F hF_bij).trans (Equiv.ofBijective G hG_bij).symm
  have hper : ∀ ω : Ω, ∃ n : ℕ, 0 < n ∧ ((mkσ 0) ^ (n : ℤ)) ω = ω := by
    intro ω; refine Quotient.inductionOn ω fun k => ?_
    have hs : actB k.1 (cuspX 0) ∈ parabolicFixedPoints Γ₂ := hfxp.symm ▸ hkx_mem 0 k
    rcases hs with ⟨q, hq, hpar, A, hA, hfix⟩
    rcases k.2 with ⟨w, hw, _⟩
    have hfix' : actB q (actB (mkPSL (wordE a ha w)) none) = actB (mkPSL (wordE a ha w)) none := by
      have h0 : cuspX 0 = none := by simp [cuspX, tElt, tw, wordE, hactB_one]
      rw [hw, ← h0, ← hA]; exact hfix
    obtain ⟨m, hm, hqm⟩ := hpar_in_Gamma2 hq hpar w hfix'
    rw [hw] at hqm
    have hr0 : rElt 0 = P := by simp [rElt, tElt, tw, wordE]
    refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
    have hm_mem : k.1 * (rElt 0) ^ (m.natAbs : ℤ) * k.1⁻¹ ∈ Γ₂ := by
      rw [hr0]
      rcases Int.natAbs_eq m with hpos | hneg
      · rw [← hpos, ← hqm]; exact hq
      · have : (m.natAbs : ℤ) = -m := by omega
        rw [this, zpow_neg]
        have := Γ₂.inv_mem hq; rw [hqm] at this; convert this using 1; group
    exact (hσ_zpow 0 (m.natAbs : ℤ) k).trans (Quotient.sound hm_mem)
  exact four_perms_five_orbits_false mkσ hσ_prod eSig hper

private def fordStrip (x₀ : ℝ) (m : ℕ) : Set UpperHalfPlane :=
  {z : UpperHalfPlane | x₀ < (z : ℂ).re ∧ (z : ℂ).re < x₀ + (m : ℝ) ∧
    ∀ k : Fin m,
      (1 / 4 : ℝ) < ((z : ℂ).re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2}

private lemma isOpen_fordStrip (x₀ : ℝ) (m : ℕ) : IsOpen (fordStrip x₀ m) := by
  have hre : Continuous (fun z : UpperHalfPlane => (z : ℂ).re) :=
    Complex.continuous_re.comp UpperHalfPlane.continuous_coe
  have him : Continuous (fun z : UpperHalfPlane => (z : ℂ).im) :=
    Complex.continuous_im.comp UpperHalfPlane.continuous_coe
  refine (isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter ?_)
  have hset : {z : UpperHalfPlane | ∀ k : Fin m,
      (1 / 4 : ℝ) < ((z : ℂ).re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2} =
      ⋂ k : Fin m, {z : UpperHalfPlane |
        (1 / 4 : ℝ) < ((z : ℂ).re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2} := by
    ext z; simp
  change IsOpen {z : UpperHalfPlane | ∀ k : Fin m,
    (1 / 4 : ℝ) < ((z : ℂ).re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2}
  rw [hset]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (((hre.sub continuous_const).pow 2).add (him.pow 2))

private lemma fordStrip_closed_sub_closure (x₀ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {z : UpperHalfPlane} (hL : x₀ ≤ (z : ℂ).re) (hR : (z : ℂ).re ≤ x₀ + (m : ℝ))
    (hc : ∀ k : Fin m,
      (1 / 4 : ℝ) ≤ ((z : ℂ).re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2) :
    z ∈ closure (fordStrip x₀ m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy : 0 < (z : ℂ).im := z.im_pos
  let mid : ℝ := x₀ + (m : ℝ) / 2
  let M : ℝ := (m : ℝ) ^ 2 + 1
  rw [mem_closure_iff]
  intro V hV hzV
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (z : ℂ) hzV
  -- Pick tiny `t > 0` with `t < 1`, `t * M < z.im`, and `dist z_t z < ε`!
  let b1 : ℝ := min (1 / 2) (z.im / (2 * M))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hb1 : 0 < b1 := lt_min (by norm_num) (div_pos hy (by positivity))
  let b2 : ℝ := ε / (2 * (|mid - (z : ℂ).re| + 1))
  have hb2 : 0 < b2 := div_pos hε (by positivity)
  let t : ℝ := min b1 b2
  have ht : 0 < t := lt_min hb1 hb2
  have ht_half : t ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht_im : t * M ≤ (z : ℂ).im / 2 := by
    have : t ≤ (z : ℂ).im / (2 * M) := le_trans (min_le_left _ _) (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right this hM_pos.le
    calc t * M ≤ (z : ℂ).im / (2 * M) * M := this
      _ = (z : ℂ).im / 2 := by field_simp
  let wC : ℂ := (z : ℂ) + ((t ^ 2 * (mid - (z : ℂ).re) : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hw_re : wC.re = (z : ℂ).re + t ^ 2 * (mid - (z : ℂ).re) := by
    simp only [wC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have hw_im : wC.im = (z : ℂ).im + t := by
    simp only [wC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  let w : UpperHalfPlane := ⟨wC, by rw [hw_im]; linarith⟩
  refine ⟨w, ?_, ⟨?_, ?_, ?_⟩⟩
  · apply hball; change dist wC (z : ℂ) < ε
    rw [dist_eq_norm]
    have hsub : wC - (z : ℂ) = ((t ^ 2 * (mid - (z : ℂ).re) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp [wC]; ring
    rw [hsub]
    have htri : ‖((t ^ 2 * (mid - (z : ℂ).re) : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ≤
        t * (|mid - (z : ℂ).re| + 1) := by
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖((t ^ 2 * (mid - (z : ℂ).re) : ℝ) : ℂ)‖ = t ^ 2 * |mid - (z : ℂ).re| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sq]
      have h2 : ‖(t : ℂ) * Complex.I‖ = t := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      rw [h1, h2]
      have : t ^ 2 * |mid - (z : ℂ).re| ≤ t * |mid - (z : ℂ).re| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      linarith
    have htb2 : t ≤ b2 := min_le_right _ _
    have htb : t * (|mid - (z : ℂ).re| + 1) ≤ ε / 2 := by
      have hpos : 0 < |mid - (z : ℂ).re| + 1 := by positivity
      calc t * (|mid - (z : ℂ).re| + 1) ≤ b2 * (|mid - (z : ℂ).re| + 1) :=
            mul_le_mul_of_nonneg_right htb2 hpos.le
        _ = ε / 2 := by dsimp [b2]; field_simp
    linarith
  · change x₀ < wC.re; rw [hw_re]
    have ht2 : 0 < t ^ 2 ∧ t ^ 2 < 1 := ⟨sq_pos_of_pos ht, by nlinarith⟩
    dsimp only [mid]; nlinarith
  · change wC.re < x₀ + (m : ℝ); rw [hw_re]
    have ht2 : 0 < t ^ 2 ∧ t ^ 2 < 1 := ⟨sq_pos_of_pos ht, by nlinarith⟩
    dsimp only [mid]; nlinarith
  · intro k
    change (1 / 4 : ℝ) < (wC.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + wC.im ^ 2
    rw [hw_re, hw_im]
    set dx := (z : ℂ).re - (x₀ + (k.1 : ℝ) + 1 / 2)
    set dm := mid - (z : ℂ).re
    have hk_lt : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.2
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hdx_abs : |dx| ≤ (m : ℝ) :=
      abs_le.mpr ⟨by dsimp only [dx]; linarith, by dsimp only [dx]; linarith⟩
    have hdm_abs : |dm| ≤ (m : ℝ) :=
      abs_le.mpr ⟨by dsimp only [dm, mid]; linarith, by dsimp only [dm, mid]; linarith⟩
    have hprod : |dx * dm| ≤ (m : ℝ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hdx_abs hdm_abs (abs_nonneg _) hm_pos.le
    have hge : -(M) ≤ dx * dm := by
      have := (abs_le.mp hprod).1; dsimp only [M]; linarith
    have hexp : ((z : ℂ).re + t ^ 2 * dm - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + ((z : ℂ).im + t) ^ 2 =
        (dx ^ 2 + (z : ℂ).im ^ 2) + 2 * t * ((z : ℂ).im + t * (dx * dm)) +
          t ^ 2 + t ^ 4 * dm ^ 2 := by dsimp only [dx]; ring
    have h1 : 0 ≤ (z : ℂ).im + t * (dx * dm) := by nlinarith
    have h1' : 0 ≤ 2 * t * ((z : ℂ).im + t * (dx * dm)) := mul_nonneg (by linarith) h1
    have h2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have h3 : 0 ≤ t ^ 4 * dm ^ 2 := by positivity
    have hck : (1 / 4 : ℝ) ≤ dx ^ 2 + (z : ℂ).im ^ 2 := hc k
    linarith

private lemma fordStrip_frontier_null (x₀ : ℝ) (m : ℕ)
    (hvol_re : ∀ c : ℝ, volume ({z : ℂ | z.re = c} : Set ℂ) = 0)
    (hvol_im : ∀ c : ℝ, volume ({z : ℂ | z.im = c} : Set ℂ) = 0)
    (hvol_circ : ∀ cx cy r : ℝ,
      volume ({z : ℂ | (z.re - cx) ^ 2 + (z.im - cy) ^ 2 = r ^ 2} : Set ℂ) = 0) :
    volume (frontier (toComplexSet (fordStrip x₀ m))) = 0 := by
  let U : Set ℂ := {z : ℂ | 0 < z.im ∧ x₀ < z.re ∧ z.re < x₀ + (m : ℝ) ∧
    ∀ k : Fin m, (1 / 4 : ℝ) < (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2}
  have hUeq : toComplexSet (fordStrip x₀ m) = U := by
    ext z; constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨w.im_pos, h1, h2, h3⟩
    · rintro ⟨hy, h1, h2, h3⟩; exact ⟨⟨z, hy⟩, ⟨h1, h2, h3⟩, rfl⟩
  have hUopen : IsOpen U := by
    refine (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter ?_))
    have : {z : ℂ | ∀ k : Fin m,
        (1 / 4 : ℝ) < (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2} =
        ⋂ k : Fin m, {z : ℂ |
          (1 / 4 : ℝ) < (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2} := by
      ext z; simp
    change IsOpen {z : ℂ | ∀ k : Fin m,
      (1 / 4 : ℝ) < (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2}
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      (((Complex.continuous_re.sub continuous_const).pow 2).add (Complex.continuous_im.pow 2))
  let F : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ x₀ ≤ z.re ∧ z.re ≤ x₀ + (m : ℝ) ∧
    ∀ k : Fin m, (1 / 4 : ℝ) ≤ (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2}
  have hFclosed : IsClosed F := by
    refine (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter ?_))
    have : {z : ℂ | ∀ k : Fin m,
        (1 / 4 : ℝ) ≤ (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2} =
        ⋂ k : Fin m, {z : ℂ |
          (1 / 4 : ℝ) ≤ (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2} := by
      ext z; simp
    change IsClosed {z : ℂ | ∀ k : Fin m,
      (1 / 4 : ℝ) ≤ (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2}
    rw [this]
    exact isClosed_iInter fun k => isClosed_le continuous_const
      (((Complex.continuous_re.sub continuous_const).pow 2).add (Complex.continuous_im.pow 2))
  have hUF : U ⊆ F := fun z ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, fun k => (h4 k).le⟩
  have hsub : frontier U ⊆ {z : ℂ | z.im = 0} ∪ {z : ℂ | z.re = x₀} ∪
      {z : ℂ | z.re = x₀ + (m : ℝ)} ∪
      ⋃ k : Fin m,
        {z : ℂ | (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z.im - 0) ^ 2 = (1 / 2) ^ 2} := by
    intro z ⟨hzcl, hznot⟩
    rw [hUopen.interior_eq] at hznot
    rcases closure_minimal hUF hFclosed hzcl with ⟨h1, h2, h3, h4⟩
    by_cases e1 : z.im = 0
    · exact Or.inl (Or.inl (Or.inl e1))
    · by_cases e2 : z.re = x₀
      · exact Or.inl (Or.inl (Or.inr e2))
      · by_cases e3 : z.re = x₀ + (m : ℝ)
        · exact Or.inl (Or.inr e3)
        · right
          have hex : ∃ k : Fin m,
              ¬ (1 / 4 : ℝ) < (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2 := by
            by_contra hall; push Not at hall
            exact hznot ⟨lt_of_le_of_ne h1 (Ne.symm e1), lt_of_le_of_ne h2 (Ne.symm e2),
              lt_of_le_of_ne h3 e3, hall⟩
          rcases hex with ⟨k, hk⟩
          refine mem_iUnion.mpr ⟨k, ?_⟩
          have h4k := h4 k
          change (z.re - (x₀ + (k.1 : ℝ) + 1 / 2)) ^ 2 + (z.im - 0) ^ 2 = (1 / 2) ^ 2
          linarith
  rw [hUeq]
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null
    (measure_union_null (hvol_im 0) (hvol_re x₀)) (hvol_re _)) ?_
  exact measure_iUnion_null fun k => hvol_circ _ 0 (1 / 2)

private lemma fordStrip_area (x₀ : ℝ) (m : ℕ)
    (hisOpen_semi : ∀ c : ℝ, IsOpen (semiStrip c))
    (harea_semi : ∀ c : ℝ,
      (∫⁻ z in semiStrip c, ENNReal.ofReal ((z.im ^ 2)⁻¹)) = ENNReal.ofReal Real.pi)
    (hvol_re : ∀ c : ℝ, volume ({z : ℂ | z.re = c} : Set ℂ) = 0) :
    (∫⁻ z in toComplexSet (fordStrip x₀ m), ENNReal.ofReal ((z.im ^ 2)⁻¹)) =
      ENNReal.ofReal (2 * Real.pi * ((m : ℝ) / 2)) := by
  let S : Set ℂ := ⋃ k : Fin m, semiStrip (x₀ + (k.1 : ℝ))
  have hsub : S ⊆ toComplexSet (fordStrip x₀ m) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨k, h1, h2, hy, hc⟩
    have hk_lt : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.2
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    refine ⟨⟨z, hy⟩, ⟨by linarith, by linarith, fun j => ?_⟩, rfl⟩
    by_cases hjk : j = k
    · subst hjk; simpa [add_assoc] using hc
    · have hsep : (1 / 2 : ℝ) < |z.re - (x₀ + (j.1 : ℝ) + 1 / 2)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
          exact lt_abs.mpr (Or.inl (by linarith))
        · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
          exact lt_abs.mpr (Or.inr (by linarith))
      have hsq : (1 / 4 : ℝ) < (z.re - (x₀ + (j.1 : ℝ) + 1 / 2)) ^ 2 := by
        have h1 : |(1 / 2 : ℝ)| < |z.re - (x₀ + (j.1 : ℝ) + 1 / 2)| := by
          rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h2 := sq_lt_sq.mpr h1; linarith
      nlinarith [sq_nonneg z.im]
  have hdiff_sub : toComplexSet (fordStrip x₀ m) \ S ⊆
      ⋃ k : Fin m, {z : ℂ | z.re = x₀ + (k.1 : ℝ)} := by
    rintro z ⟨⟨w, ⟨h1, h2, h3⟩, rfl⟩, hnot⟩
    set n : ℤ := ⌊(w : ℂ).re - x₀⌋
    have hn_le : (n : ℝ) ≤ (w : ℂ).re - x₀ := Int.floor_le _
    have hn_lt : (w : ℂ).re - x₀ < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hn_nn : 0 ≤ n := Int.floor_nonneg.mpr (by linarith)
    have hn_m : n < (m : ℤ) := by
      have : (n : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    let k : Fin m := ⟨n.toNat, by omega⟩
    have hk_cast : (k.1 : ℝ) = (n : ℝ) := by
      have : (k.1 : ℤ) = n := Int.toNat_of_nonneg hn_nn
      exact_mod_cast this
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change (w : ℂ).re = x₀ + (k.1 : ℝ)
    by_contra hne
    have hgt : x₀ + (k.1 : ℝ) < (w : ℂ).re := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    apply hnot; refine mem_iUnion.mpr ⟨k, hgt, by linarith, w.im_pos, ?_⟩
    simpa [add_assoc] using h3 k
  have hdiff_null : volume (toComplexSet (fordStrip x₀ m) \ S) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null fun k => hvol_re _)
  have hae : S =ᵐ[volume] toComplexSet (fordStrip x₀ m) :=
    ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; exact measure_empty, hdiff_null⟩
  rw [← setLIntegral_congr hae]
  have hdisj : Pairwise (fun i j : Fin m => Disjoint (semiStrip (x₀ + (i.1 : ℝ)))
      (semiStrip (x₀ + (j.1 : ℝ)))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      linarith [hi.2.1, hj.1]
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      linarith [hj.2.1, hi.1]
  have hSb : S = ⋃ k ∈ (Finset.univ : Finset (Fin m)), semiStrip (x₀ + (k.1 : ℝ)) := by
    ext z; simp [S]
  rw [hSb, lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij)
    (fun k _ => (hisOpen_semi _).measurableSet)]
  simp only [harea_semi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  congr 1; ring

private lemma mem_closure_pslImageH
    (sl2_smul_coe : ∀ (B : SL2R) (u : UpperHalfPlane),
      ((B • u : UpperHalfPlane) : ℂ) =
        (((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (u : ℂ) +
          ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (u : ℂ) +
          ((B : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)))
    {D : Set UpperHalfPlane} (A : SL2R) {z : UpperHalfPlane}
    (hz : A • z ∈ closure D) : z ∈ closure (pslImageH (mkPSL A⁻¹) D) := by
  have hcont : Continuous (fun w : UpperHalfPlane => A⁻¹ • w) := by
    rw [continuous_induced_rng]
    have hfn : ((fun u : UpperHalfPlane => (u : ℂ)) ∘ fun w : UpperHalfPlane => A⁻¹ • w) =
        fun w : UpperHalfPlane =>
          ((((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (w : ℂ) +
            (((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
          ((((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (w : ℂ) +
            (((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) :=
      funext fun w => sl2_smul_coe A⁻¹ w
    rw [hfn]
    refine Continuous.div ?_ ?_ fun w h0 => ?_
    · exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    · exact (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    · set c := ((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      set d := ((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      have him := congr_arg Complex.im h0; simp at him
      have hc : c = 0 := him.resolve_right w.im_pos.ne'
      have hre := congr_arg Complex.re h0; simp [hc] at hre
      have hdet : ((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * d -
          ((A⁻¹ : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * c = 1 := by
        rw [← Matrix.det_fin_two]; exact A⁻¹.2
      rw [hc, hre] at hdet; norm_num at hdet
  have himg : A⁻¹ • (A • z) ∈ closure ((fun w : UpperHalfPlane => A⁻¹ • w) '' D) :=
    image_closure_subset_closure_image hcont (mem_image_of_mem _ hz)
  rw [inv_smul_smul] at himg
  exact closure_mono (fun v hv => by
    rcases hv with ⟨u, hu, hAu⟩
    exact (⟨A⁻¹, rfl, u, hu, hAu⟩ : v ∈ pslImageH (mkPSL A⁻¹) D)) himg

private lemma ford_circle_ge {Γ : Subgroup PSL2R}
    (sl2_smul_im : ∀ (A : SL2R) (z : UpperHalfPlane),
      ((A • z : UpperHalfPlane) : ℂ).im = (z : ℂ).im /
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (z : ℂ).re +
          (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 +
         ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (z : ℂ).im) ^ 2))
    {M : SL2R} (hM : mkPSL M ∈ Γ) {z : UpperHalfPlane}
    (hmax : ∀ B : SL2R, mkPSL B ∈ Γ →
      ((B • z : UpperHalfPlane) : ℂ).im ≤ ((M • z : UpperHalfPlane) : ℂ).im)
    (G : SL2R) (hG : mkPSL G ∈ Γ) (hc : (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    1 / ((G : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 ≤
      (((M • z : UpperHalfPlane) : ℂ).re +
        (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
      ((M • z : UpperHalfPlane) : ℂ).im ^ 2 := by
  set w : UpperHalfPlane := M • z
  have hle : ((G • w : UpperHalfPlane) : ℂ).im ≤ (w : ℂ).im := by
    rw [← mul_smul]; exact hmax (G * M) (by rw [map_mul]; exact Γ.mul_mem hG hM)
  rw [sl2_smul_im G w] at hle
  set c := (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hy : 0 < (w : ℂ).im := w.im_pos
  have hden : 0 < (c * (w : ℂ).re + d) ^ 2 + (c * (w : ℂ).im) ^ 2 := by
    have : 0 < (c * (w : ℂ).im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc hy.ne')
    positivity
  have h1 : 1 ≤ (c * (w : ℂ).re + d) ^ 2 + (c * (w : ℂ).im) ^ 2 := by
    have := (div_le_iff₀ hden).mp hle
    nlinarith
  have hfact : (c * (w : ℂ).re + d) ^ 2 + (c * (w : ℂ).im) ^ 2 =
      c ^ 2 * (((w : ℂ).re + d / c) ^ 2 + (w : ℂ).im ^ 2) := by field_simp
  rw [div_le_iff₀ hc2, mul_comm, ← hfact]; exact h1

/-- Unified ping-pong consequences for a free subgroup `⟨mkPSL ∘ gen⟩ ≤ PSL(2, ℝ)`:
faithfulness, disjointness of `D`-translates, discreteness, and torsion-freeness! -/
private lemma pingpong_free_props {α : Type*} [DecidableEq α]
    (sl2_neg_smul : ∀ (A : SL2R) (z : UpperHalfPlane), (-A) • z = A • z)
    (mkPSL_eq_iff : ∀ A B : SL2R, mkPSL A = mkPSL B ↔ A = B ∨ A = -B)
    (isFuchsian_of_disjoint_open : ∀ {Γ : Subgroup PSL2R} {U : Set UpperHalfPlane},
      IsOpen U → U.Nonempty → (∀ γ ∈ Γ, γ ≠ 1 → Disjoint (pslImageH γ U) U) → IsFuchsian Γ)
    (toWord_isRedWord : ∀ w : FreeGroup α, IsRedWord w.toWord)
    (lift_eq_wordSL : ∀ (gen : α → SL2R) (w : FreeGroup α),
      FreeGroup.lift (fun a => mkPSL (gen a)) w = mkPSL (wordSL gen w.toWord))
    (pingpong_word : ∀ (gen : α → SL2R) (D : Set UpperHalfPlane)
      (U : α × Bool → Set UpperHalfPlane),
      (∀ l, ∀ z ∈ D, litSL gen l • z ∈ U l) →
      (∀ l l', l ≠ invLit l' → ∀ z ∈ U l', litSL gen l • z ∈ U l) →
      ∀ (L : List (α × Bool)), IsRedWord L → ∀ a, L.head? = some a →
        ∀ z ∈ D, wordSL gen L • z ∈ U a)
    (gen : α → SL2R) (D : Set UpperHalfPlane) (hDopen : IsOpen D) (hDne : D.Nonempty)
    (U : α × Bool → Set UpperHalfPlane)
    (hDU : ∀ l, Disjoint (U l) D)
    (hDmap : ∀ l, ∀ z ∈ D, litSL gen l • z ∈ U l)
    (hUmap : ∀ l l', l ≠ invLit l' → ∀ z ∈ U l', litSL gen l • z ∈ U l) :
    let φ : FreeGroup α →* PSL2R := FreeGroup.lift (fun a => mkPSL (gen a))
    Function.Injective φ ∧
    (∀ γ ∈ φ.range, γ ≠ 1 → Disjoint (pslImageH γ D) D) ∧
    IsFuchsian φ.range ∧
    IsTorsionFree φ.range := by
  intro φ
  have hdisj_word : ∀ w : FreeGroup α, w ≠ 1 → Disjoint (pslImageH (φ w) D) D := by
    intro w hw
    have hne : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw
    cases hL : w.toWord with
    | nil => exact (hne hL).elim
    | cons l ls =>
      refine Set.disjoint_left.mpr fun y ⟨A, hA, z, hzD, hAz⟩ hyD => ?_
      have heq : mkPSL A = mkPSL (wordSL gen w.toWord) := hA.trans (lift_eq_wordSL gen w)
      have hsm : A • z = wordSL gen w.toWord • z := by
        rcases (mkPSL_eq_iff _ _).mp heq with rfl | rfl
        · rfl
        · exact sl2_neg_smul _ _
      have hin : wordSL gen w.toWord • z ∈ U l :=
        pingpong_word gen D U hDmap hUmap w.toWord (toWord_isRedWord w) l (by simp [hL]) z hzD
      rw [← hsm, hAz] at hin
      exact Set.disjoint_left.mp (hDU l) hin hyD
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro w hw; by_contra hne
    rcases hDne with ⟨z₀, hz₀⟩
    have hd := hdisj_word w hne
    rw [hw] at hd
    exact Set.disjoint_left.mp hd ⟨1, map_one mkPSL, z₀, hz₀, one_smul _ _⟩ hz₀
  have hdisj : ∀ γ ∈ φ.range, γ ≠ 1 → Disjoint (pslImageH γ D) D := by
    rintro _ ⟨w, rfl⟩ hne
    exact hdisj_word w (fun h => hne (by simp [h]))
  have hF : IsFuchsian φ.range := isFuchsian_of_disjoint_open hDopen hDne hdisj
  -- Torsion-freeness via `exists_cycRed_conj` (inline: replicate `m` of a cycRed word is
  -- reduced!).
  have hTF : IsTorsionFree φ.range := by
    -- Free group torsion-freeness directly on reduced words by strong induction on
    -- `w.toWord.length`!
    have hfree_tf : ∀ (n : ℕ) (w : FreeGroup α), w.toWord.length = n →
        ∀ m : ℕ, 0 < m → w ^ m = 1 → w = 1 := by
      intro n; induction n using Nat.strong_induction_on with
      | h n ih =>
        intro w hlen m hm hwm
        by_cases hw : w = 1
        · exact hw
        · exfalso
          have hne : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw
          have hred : IsRedWord w.toWord := toWord_isRedWord w
          by_cases hcyc : ∀ a b, w.toWord.head? = some a → w.toWord.getLast? = some b →
            a ≠ invLit b
          · -- `(List.replicate m w.toWord).flatten` is reduced and nonempty!
            cases hL : w.toWord with
            | nil => exact hne hL
            | cons l ls =>
              have hlast_ne : ∀ b, (l :: ls).getLast? = some b → l ≠ invLit b := fun b hb =>
                hcyc l b (by simp [hL]) (by simpa [hL] using hb)
              have hredL : IsRedWord (l :: ls) := hL ▸ hred
              have happ : ∀ (R : List (α × Bool)), IsRedWord R →
                  (∀ a, R.head? = some a → a = l) → IsRedWord ((l :: ls) ++ R) := by
                intro R hR hRh
                have haux : ∀ (X : List (α × Bool)), X ≠ [] → IsRedWord X →
                    (∀ b, X.getLast? = some b → l ≠ invLit b) → IsRedWord (X ++ R) := by
                  intro X; induction X with
                  | nil => intro h; exact (h rfl).elim
                  | cons x xs ihx =>
                    intro _ hx hlx
                    cases xs with
                    | nil =>
                      cases R with
                      | nil => trivial
                      | cons r rs =>
                        have hr : r = l := hRh r rfl
                        have hxl : l ≠ invLit x := hlx x rfl
                        have hxr : x ≠ invLit r := by
                          rw [hr]; intro h; apply hxl; rw [h]
                          rcases r with ⟨c, d⟩; simp [invLit]
                        exact ⟨hxr, hR⟩
                    | cons x' xs' =>
                      exact ⟨hx.1,
                        ihx (List.cons_ne_nil _ _) hx.2 (fun b hb => hlx b (by simpa using hb))⟩
                exact haux (l :: ls) (List.cons_ne_nil _ _) hredL hlast_ne
              have hrep : ∀ k : ℕ, 1 ≤ k →
                  IsRedWord ((List.replicate k (l :: ls)).flatten) ∧
                  ((List.replicate k (l :: ls)).flatten).head? = some l ∧
                  mkPSL (wordSL gen ((List.replicate k (l :: ls)).flatten)) = φ (w ^ k) := by
                intro k; induction k with
                | zero => intro h; omega
                | succ d ihd =>
                  intro _
                  have hw1 : mkPSL (wordSL gen (l :: ls)) = φ w := by
                    rw [← hL, ← lift_eq_wordSL]
                  have hwapp : ∀ X Y, wordSL gen (X ++ Y) = wordSL gen X * wordSL gen Y := by
                    intro X Y; induction X with
                    | nil => simp [wordSL]
                    | cons c cs ihc => simp [wordSL, ihc, mul_assoc]
                  cases d with
                  | zero => simpa [hw1] using hredL
                  | succ d' =>
                    obtain ⟨hr1, hh1, hm1⟩ := ihd (by omega)
                    rw [List.replicate_succ, List.flatten_cons]
                    refine ⟨happ _ hr1 (fun a ha => Option.some.inj (ha.symm.trans hh1)), rfl, ?_⟩
                    rw [hwapp, map_mul, hw1, hm1, ← map_mul, ← pow_succ']
              obtain ⟨hrm, hhm, hmm⟩ := hrep m hm
              rw [hwm, map_one] at hmm
              rcases hDne with ⟨z₀, hz₀⟩
              have hin := pingpong_word gen D U hDmap hUmap _ hrm l hhm z₀ hz₀
              have hsm : wordSL gen ((List.replicate m (l :: ls)).flatten) • z₀ = z₀ := by
                rcases (mkPSL_eq_iff _ _).mp hmm with h1 | h1
                · rw [h1, one_smul]
                · rw [h1, sl2_neg_smul, one_smul]
              rw [hsm] at hin
              exact Set.disjoint_left.mp (hDU l) hin hz₀
          · push Not at hcyc
            rcases hcyc with ⟨a, b, hh, hl, hab⟩
            cases hL : w.toWord with
            | nil => exact hne hL
            | cons a' tail =>
              rw [hL] at hh hl; simp at hh; subst hh
              cases tail using List.reverseRecOn with
              | nil =>
                simp at hl; subst hl
                have : a'.2 = !a'.2 := congr_arg Prod.snd hab
                cases a'.2 <;> simp at this
              | append_singleton mid last =>
                have hlast : (a' :: (mid ++ [last])).getLast? = some last := by
                  rw [← List.cons_append,
                    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
                rw [hlast, Option.some.injEq] at hl; subst hl
                have hlast' : last = invLit a' := by
                  rw [hab]; rcases last with ⟨c, d⟩; simp [invLit]
                subst hlast'
                let g : FreeGroup α := FreeGroup.mk [invLit a']
                let w' : FreeGroup α := g * w * g⁻¹
                have hcan : g * FreeGroup.mk [a'] = 1 := by
                  rcases a' with ⟨x, (_ | _)⟩
                  · exact mul_inv_cancel (FreeGroup.of x)
                  · exact inv_mul_cancel (FreeGroup.of x)
                have hw' : w' = FreeGroup.mk mid := by
                  have hweq : w = FreeGroup.mk ([a'] ++ (mid ++ [invLit a'])) := by
                    rw [← FreeGroup.mk_toWord (x := w), hL]; simp
                  calc w' = g * (FreeGroup.mk [a'] * (FreeGroup.mk mid * g)) * g⁻¹ := by
                        dsimp [w']; rw [hweq, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
                    _ = (g * FreeGroup.mk [a']) * FreeGroup.mk mid * (g * g⁻¹) := by group
                    _ = FreeGroup.mk mid := by rw [hcan, mul_inv_cancel, one_mul, mul_one]
                have hle : ∀ X : List (α × Bool), (FreeGroup.reduce X).length ≤ X.length := by
                  intro X; induction X with
                  | nil => simp
                  | cons c cs ihc =>
                    simp only [FreeGroup.reduce.cons]
                    cases hrc : FreeGroup.reduce cs with
                    | nil => simp
                    | cons d ds => rw [hrc] at ihc; dsimp; split_ifs <;> (simp at ihc ⊢; omega)
                have hlt : w'.toWord.length < n := by
                  have h1 : w'.toWord.length ≤ mid.length := by
                    rw [hw', FreeGroup.toWord_mk]; exact hle mid
                  have h2 : n = mid.length + 2 := by rw [← hlen, hL]; simp
                  omega
                have hw'm : w' ^ m = 1 := by
                  have : w' ^ m = g * w ^ m * g⁻¹ :=
                    (map_pow (MulEquiv.toMonoidHom (MulAut.conj g)) w m).symm
                  rw [this, hwm]; group
                have hw'1 := ih _ hlt w' rfl m hm hw'm
                exact hw (by calc w = g⁻¹ * w' * g := by simp [w', mul_assoc]
                  _ = 1 := by rw [hw'1]; group)
    rintro _ ⟨w, rfl⟩ m hm hwm
    have : w ^ m = 1 := hinj (by rw [map_pow, hwm, map_one])
    rw [hfree_tf w.toWord.length w rfl m hm this, map_one]
  exact ⟨hinj, hdisj, hF, hTF⟩

private lemma isCycRed_to_redChain {α : Type*} {x : α × Bool} {ys : List (α × Bool)}
    (h : IsCycRed (x :: ys)) : IsRedChain (x :: ys) x := by
  rcases h with ⟨_, hred, hcyc⟩
  have hlast : ∀ b, (x :: ys).getLast? = some b → b ≠ invLit x := by
    intro b hb heq; exact hcyc x b rfl hb heq
  have haux : ∀ (u : α × Bool) (vs : List (α × Bool)), IsRedWord (u :: vs) →
      (∀ b, (u :: vs).getLast? = some b → b ≠ invLit x) → IsRedChain (u :: vs) x := by
    intro u vs; induction vs generalizing u with
    | nil => intro _ hl; exact hl u rfl
    | cons v ws ih =>
      intro hr hl
      exact ⟨hr.1, ih v hr.2 (fun b hb => hl b (by simpa using hb))⟩
  exact haux x ys hred hlast

private noncomputable def gen11 (a : ℝ) (ha : 0 < a) (i : Fin 2) : SL2R :=
  let s := Real.sqrt a
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
  match i with
  | 0 => mkSL2 (-s) s (1 / s) (-2 / s) (by field_simp; linarith)
  | 1 => mkSL2 (-(a + 2) / s) s (-1 / s) 0 (by field_simp; ring)

private lemma sl2_inv_mk (a b c d : ℝ) (h : a * d - b * c = 1) :
    (mkSL2 a b c d h)⁻¹ = mkSL2 d (-b) (-c) a (by linarith) := by
  apply mul_left_cancel (a := mkSL2 a b c d h)
  rw [mul_inv_cancel]
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mkSL2] <;> linarith

private lemma gen11_inv0 (a : ℝ) (ha : 0 < a) :
    (gen11 a ha 0)⁻¹ = mkSL2 (-2 / Real.sqrt a) (-Real.sqrt a) (-1 / Real.sqrt a)
      (-Real.sqrt a) (by
        have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        field_simp; linarith [Real.sq_sqrt ha.le]) := by
  have h0 : gen11 a ha 0 = mkSL2 (-Real.sqrt a) (Real.sqrt a) (1 / Real.sqrt a)
      (-2 / Real.sqrt a) (by
        have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        field_simp; linarith [Real.sq_sqrt ha.le]) := rfl
  rw [h0, sl2_inv_mk]; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [mkSL2]; ring

private lemma gen11_inv1 (a : ℝ) (ha : 0 < a) :
    (gen11 a ha 1)⁻¹ = mkSL2 0 (-Real.sqrt a) (1 / Real.sqrt a)
      (-(a + 2) / Real.sqrt a) (by
        have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        field_simp; ring) := by
  have h1 : gen11 a ha 1 = mkSL2 (-(a + 2) / Real.sqrt a) (Real.sqrt a)
      (-1 / Real.sqrt a) 0 (by
        have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        field_simp; ring) := rfl
  rw [h1, sl2_inv_mk]; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [mkSL2]; ring

private lemma gen11_comm (a : ℝ) (ha : 0 < a) :
    gen11 a ha 1 * gen11 a ha 0 * (gen11 a ha 1)⁻¹ * (gen11 a ha 0)⁻¹ =
      -transSL (2 * (a + 2)) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  rw [gen11_inv0, gen11_inv1]
  apply Subtype.ext; ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gen11, transSL, mkSL2] <;> field_simp <;> try nlinarith

private lemma gen11_inv0_inv1 (a : ℝ) (ha : 0 < a) :
    (gen11 a ha 0)⁻¹ * (gen11 a ha 1)⁻¹ = mkSL2 (-1) (a + 4) (-1) (a + 3) (by ring) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  rw [gen11_inv0, gen11_inv1]
  apply Subtype.ext; ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mkSL2] <;> field_simp <;> nlinarith

private def U11 : Fin 2 × Bool → Set UpperHalfPlane
  | (0, true) => {z | (z : ℂ).re < 0}
  | (0, false) => {z | ((z : ℂ).re - 3 / 2) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (1, true) => {z | 2 < (z : ℂ).re}
  | (1, false) => {z | ((z : ℂ).re - 1 / 2) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}

private lemma gen11_pingpong (a : ℝ) (ha : 0 < a)
    (sl2_smul_re_im : ∀ (A : SL2R) (z : UpperHalfPlane),
      let a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      let den := (c * (z : ℂ).re + d) ^ 2 + (c * (z : ℂ).im) ^ 2
      ((A • z : UpperHalfPlane) : ℂ).re =
        ((a * (z : ℂ).re + b) * (c * (z : ℂ).re + d) + a * c * (z : ℂ).im ^ 2) / den ∧
      ((A • z : UpperHalfPlane) : ℂ).im = (z : ℂ).im / den) :
    (∀ l, Disjoint (U11 l) (fordStrip 0 2)) ∧
    (∀ l, ∀ z ∈ fordStrip 0 2, litSL (gen11 a ha) l • z ∈ U11 l) ∧
    (∀ l l', l ≠ invLit l' → ∀ z ∈ U11 l', litSL (gen11 a ha) l • z ∈ U11 l) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h0_re : ∀ z : UpperHalfPlane,
      (1 / 4 : ℝ) < ((z : ℂ).re - 3 / 2) ^ 2 + (z : ℂ).im ^ 2 ↔
        ((gen11 a ha 0 • z : UpperHalfPlane) : ℂ).re < 0 := by
    intro z
    rw [(sl2_smul_re_im (gen11 a ha 0) z).1]
    set x := (z : ℂ).re; set y := (z : ℂ).im
    have hy : 0 < y := z.im_pos
    set s := Real.sqrt a
    change (1 / 4 : ℝ) < _ ↔
      ((-s * x + s) * ((1 / s) * x + (-2 / s)) + (-s) * (1 / s) * y ^ 2) /
        (((1 / s) * x + (-2 / s)) ^ 2 + ((1 / s) * y) ^ 2) < 0
    have hnum : (-s * x + s) * ((1 / s) * x + (-2 / s)) + (-s) * (1 / s) * y ^ 2 =
        -((x - 3 / 2) ^ 2 + y ^ 2 - 1 / 4) := by field_simp; ring
    have hden : 0 < ((1 / s) * x + (-2 / s)) ^ 2 + ((1 / s) * y) ^ 2 := by
      have : 0 < ((1 / s) * y) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (one_div_ne_zero hs) hy.ne')
      positivity
    rw [hnum, div_lt_iff₀ hden, zero_mul]; constructor <;> intro h <;> linarith
  have h1_re : ∀ z : UpperHalfPlane,
      (1 / 4 : ℝ) < ((z : ℂ).re - 1 / 2) ^ 2 + (z : ℂ).im ^ 2 ↔
        2 < ((gen11 a ha 1 • z : UpperHalfPlane) : ℂ).re := by
    intro z
    rw [(sl2_smul_re_im (gen11 a ha 1) z).1]
    set x := (z : ℂ).re; set y := (z : ℂ).im
    have hy : 0 < y := z.im_pos
    set s := Real.sqrt a
    change (1 / 4 : ℝ) < _ ↔
      2 < ((-(a + 2) / s * x + s) * ((-1 / s) * x + 0) + (-(a + 2) / s) * (-1 / s) * y ^ 2) /
        (((-1 / s) * x + 0) ^ 2 + ((-1 / s) * y) ^ 2)
    have hden : 0 < ((-1 / s) * x + 0) ^ 2 + ((-1 / s) * y) ^ 2 := by
      have : 0 < ((-1 / s) * y) ^ 2 := sq_pos_of_ne_zero (by simp [hs, hy.ne'])
      positivity
    rw [lt_div_iff₀ hden]
    have hdiff : (-(a + 2) / s * x + s) * ((-1 / s) * x + 0) +
        (-(a + 2) / s) * (-1 / s) * y ^ 2 -
        2 * (((-1 / s) * x + 0) ^ 2 + ((-1 / s) * y) ^ 2) =
        ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 4) := by
      have hs2' : a = s ^ 2 := hs2.symm
      rw [hs2']; field_simp; ring
    constructor <;> intro h <;> linarith
  have h0i : ∀ z : UpperHalfPlane, 0 < (z : ℂ).re →
      ((((gen11 a ha 0)⁻¹ • z : UpperHalfPlane) : ℂ).re - 3 / 2) ^ 2 +
        (((gen11 a ha 0)⁻¹ • z : UpperHalfPlane) : ℂ).im ^ 2 < 1 / 4 := by
    intro z hz; by_contra hge; push Not at hge
    have hle : ((gen11 a ha 0 • ((gen11 a ha 0)⁻¹ • z) : UpperHalfPlane) : ℂ).re ≤ 0 := by
      by_contra hpos; push Not at hpos
      have : ((z : ℂ).re) = _ := rfl
      -- Strict already handled; check equality via same formula!
      rw [(sl2_smul_re_im (gen11 a ha 0) ((gen11 a ha 0)⁻¹ • z)).1] at hpos
      set u := (((gen11 a ha 0)⁻¹ • z : UpperHalfPlane) : ℂ)
      set s := Real.sqrt a
      have hden : 0 < ((1 / s) * u.re + (-2 / s)) ^ 2 + ((1 / s) * u.im) ^ 2 := by
        have hy := ((gen11 a ha 0)⁻¹ • z).im_pos
        have : 0 < ((1 / s) * u.im) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (one_div_ne_zero hs) hy.ne')
        positivity
      have hnum : (-s * u.re + s) * ((1 / s) * u.re + (-2 / s)) + (-s) * (1 / s) * u.im ^ 2 =
          -((u.re - 3 / 2) ^ 2 + u.im ^ 2 - 1 / 4) := by field_simp; ring
      change 0 < ((-s * u.re + s) * ((1 / s) * u.re + (-2 / s)) + (-s) * (1 / s) * u.im ^ 2) /
        (((1 / s) * u.re + (-2 / s)) ^ 2 + ((1 / s) * u.im) ^ 2) at hpos
      rw [hnum, div_pos_iff_of_pos_right hden] at hpos; linarith
    rw [smul_inv_smul] at hle; linarith
  have h1i : ∀ z : UpperHalfPlane, (z : ℂ).re < 2 →
      ((((gen11 a ha 1)⁻¹ • z : UpperHalfPlane) : ℂ).re - 1 / 2) ^ 2 +
        (((gen11 a ha 1)⁻¹ • z : UpperHalfPlane) : ℂ).im ^ 2 < 1 / 4 := by
    intro z hz; by_contra hge; push Not at hge
    set w := (gen11 a ha 1)⁻¹ • z
    have hge2 : 2 ≤ ((gen11 a ha 1 • w : UpperHalfPlane) : ℂ).re := by
      rw [(sl2_smul_re_im (gen11 a ha 1) w).1]
      set s := Real.sqrt a
      have hden : 0 < ((-1 / s) * (w : ℂ).re + 0) ^ 2 + ((-1 / s) * (w : ℂ).im) ^ 2 := by
        have : 0 < ((-1 / s) * (w : ℂ).im) ^ 2 := sq_pos_of_ne_zero (by simp [hs, w.im_pos.ne'])
        positivity
      change 2 ≤ ((-(a + 2) / s * (w : ℂ).re + s) * ((-1 / s) * (w : ℂ).re + 0) +
        (-(a + 2) / s) * (-1 / s) * (w : ℂ).im ^ 2) /
        (((-1 / s) * (w : ℂ).re + 0) ^ 2 + ((-1 / s) * (w : ℂ).im) ^ 2)
      rw [le_div_iff₀ hden]
      have hdiff : (-(a + 2) / s * (w : ℂ).re + s) * ((-1 / s) * (w : ℂ).re + 0) +
          (-(a + 2) / s) * (-1 / s) * (w : ℂ).im ^ 2 -
          2 * (((-1 / s) * (w : ℂ).re + 0) ^ 2 + ((-1 / s) * (w : ℂ).im) ^ 2) =
          (((w : ℂ).re - 1 / 2) ^ 2 + (w : ℂ).im ^ 2 - 1 / 4) := by
        have hs2' : a = s ^ 2 := hs2.symm
        rw [hs2']; field_simp; ring
      linarith
    have hback : gen11 a ha 1 • w = z := smul_inv_smul _ _
    rw [hback] at hge2; linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, (_ | _)⟩ <;> refine Set.disjoint_left.mpr fun z hu hd => ?_ <;> fin_cases i
    · have h1 : (1 / 4 : ℝ) < ((z : ℂ).re - 3 / 2) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 1 using 2; norm_num
      linarith [show ((z : ℂ).re - 3 / 2) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4 from hu]
    · have h0 : (1 / 4 : ℝ) < ((z : ℂ).re - 1 / 2) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 0 using 2; norm_num
      linarith [show ((z : ℂ).re - 1 / 2) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4 from hu]
    · linarith [show (z : ℂ).re < 0 from hu, hd.1]
    · have : (z : ℂ).re < 2 := by simpa using hd.2.1
      linarith [show 2 < (z : ℂ).re from hu]
  · rintro ⟨i, (_ | _)⟩ z hd <;> fin_cases i
    · exact h0i z hd.1
    · exact h1i z (by linarith [show (z : ℂ).re < 0 + (2 : ℝ) from hd.2.1])
    · exact (h0_re z).mp (by convert hd.2.2 1 using 2; norm_num)
    · exact (h1_re z).mp (by convert hd.2.2 0 using 2; norm_num)
  · rintro ⟨i, bi⟩ ⟨j, bj⟩ hne z hz
    have hy2 : 0 < (z : ℂ).im ^ 2 := sq_pos_of_pos z.im_pos
    fin_cases i <;> cases bi <;> fin_cases j <;> cases bj <;>
      (try exact (hne rfl).elim) <;> simp only [U11, litSL, Set.mem_ofPred_eq] at hz ⊢
    · exact h0i z (by nlinarith)
    · exact h0i z (by nlinarith)
    · exact h0i z (by linarith)
    · exact (h0_re z).mp (by nlinarith)
    · exact (h0_re z).mp (by nlinarith)
    · exact (h0_re z).mp (by nlinarith)
    · exact h1i z (by nlinarith)
    · exact h1i z (by linarith)
    · exact h1i z (by nlinarith)
    · exact (h1_re z).mp (by nlinarith)
    · exact (h1_re z).mp (by nlinarith)
    · exact (h1_re z).mp (by nlinarith)

/-- 5-interval Ford cover for `ρ₁` when `3 / 2 < a < 2`! -/
private lemma gen11_ford_cover {a : ℝ} (ha3 : 3 / 2 < a) (ha2 : a < 2)
    (sl2_smul_re_im : ∀ (A : SL2R) (z : UpperHalfPlane),
      let a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      let b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      let den := (c * (z : ℂ).re + d) ^ 2 + (c * (z : ℂ).im) ^ 2
      ((A • z : UpperHalfPlane) : ℂ).re =
        ((a * (z : ℂ).re + b) * (c * (z : ℂ).re + d) + a * c * (z : ℂ).im ^ 2) / den ∧
      ((A • z : UpperHalfPlane) : ℂ).im = (z : ℂ).im / den)
    (w : UpperHalfPlane)
    (hw1 : 1 ≤ (w : ℂ).re) (hw2 : (w : ℂ).re ≤ 1 + 2 * (a + 2))
    (hc1 : a ≤ ((w : ℂ).re - 2) ^ 2 + (w : ℂ).im ^ 2)
    (hc2 : a ≤ ((w : ℂ).re - (a + 2)) ^ 2 + (w : ℂ).im ^ 2)
    (hc3 : a ≤ ((w : ℂ).re - (a + 4)) ^ 2 + (w : ℂ).im ^ 2)
    (hc4 : a ≤ ((w : ℂ).re - (2 * a + 4)) ^ 2 + (w : ℂ).im ^ 2) :
    let ha : 0 < a := by linarith
    let L : ℝ := 2 * (a + 2)
    ∃ S ∈ ({1, (gen11 a ha 1)⁻¹, (gen11 a ha 0)⁻¹ * (gen11 a ha 1)⁻¹,
        (gen11 a ha 0)⁻¹ * transSL (-L), transSL (-L)} : Set SL2R),
      (0 : ℝ) ≤ ((S • w : UpperHalfPlane) : ℂ).re ∧
      ((S • w : UpperHalfPlane) : ℂ).re ≤ 2 ∧
      (1 / 4 : ℝ) ≤ (((S • w : UpperHalfPlane) : ℂ).re - 1 / 2) ^ 2 +
        ((S • w : UpperHalfPlane) : ℂ).im ^ 2 ∧
      (1 / 4 : ℝ) ≤ (((S • w : UpperHalfPlane) : ℂ).re - 3 / 2) ^ 2 +
        ((S • w : UpperHalfPlane) : ℂ).im ^ 2 := by
  have ha : 0 < a := by linarith
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  let L : ℝ := 2 * (a + 2)
  set x := (w : ℂ).re; set y := (w : ℂ).im
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  -- Helper for Case 2 & Case 4: `u_re = a * ξ / r`, `u_im = a * y / r` with `0 ≤ ξ ≤ a`, `r = ξ²
  -- + y² ≥ a`,
  -- and `(a - ξ)² + y² ≥ a` implies `0 ≤ u_re ≤ 2`, `(u_re - 1/2)² + u_im² ≥ 1/4`, `(u_re -
  -- 3/2)² + u_im² ≥ 1/4`!
  have haux24 : ∀ (ξ r : ℝ), 0 ≤ ξ → ξ ≤ a → r = ξ ^ 2 + y ^ 2 → a ≤ r →
      a ≤ (a - ξ) ^ 2 + y ^ 2 →
      0 ≤ a * ξ / r ∧ a * ξ / r ≤ 2 ∧
      (1 / 4 : ℝ) ≤ (a * ξ / r - 1 / 2) ^ 2 + (a * y / r) ^ 2 ∧
      (1 / 4 : ℝ) ≤ (a * ξ / r - 3 / 2) ^ 2 + (a * y / r) ^ 2 := by
    intro ξ r hξ0 hξa hr har har'
    have hr_pos : 0 < r := by linarith
    have hsq_sum : (a * ξ) ^ 2 + (a * y) ^ 2 = a ^ 2 * r := by rw [hr]; ring
    refine ⟨div_nonneg (mul_nonneg ha.le hξ0) hr_pos.le,
      (div_le_iff₀ hr_pos).mpr (calc a * ξ ≤ a * a := mul_le_mul_of_nonneg_left hξa ha.le
        _ ≤ 2 * a := mul_le_mul_of_nonneg_right ha2.le ha.le
        _ ≤ 2 * r := by linarith), ?_, ?_⟩
    · have : (a * ξ / r - 1 / 2) ^ 2 + (a * y / r) ^ 2 - 1 / 4 = a * (a - ξ) / r := by
        have hrr : r ≠ 0 := hr_pos.ne'
        have hexp : (a * ξ / r - 1 / 2) ^ 2 + (a * y / r) ^ 2 - 1 / 4 =
            ((a * ξ) ^ 2 + (a * y) ^ 2) / r ^ 2 - a * ξ / r := by
          rw [sub_sq, div_pow, div_pow, add_div]; ring
        rw [hexp, hsq_sum, sq r, mul_div_mul_right _ _ hrr, ← sub_div]; ring
      have hnn : 0 ≤ a * (a - ξ) / r := div_nonneg (mul_nonneg ha.le (by linarith)) hr_pos.le
      linarith
    · have : (a * ξ / r - 3 / 2) ^ 2 + (a * y / r) ^ 2 - 1 / 4 =
          (a ^ 2 - 3 * a * ξ + 2 * r) / r := by
        have hrr : r ≠ 0 := hr_pos.ne'
        have hexp : (a * ξ / r - 3 / 2) ^ 2 + (a * y / r) ^ 2 - 1 / 4 =
            ((a * ξ) ^ 2 + (a * y) ^ 2) / r ^ 2 - 3 * a * ξ / r + 2 := by
          rw [sub_sq, div_pow, div_pow, add_div]; ring
        rw [hexp, hsq_sum, sq r, mul_div_mul_right _ _ hrr, ← sub_div,
          div_add' _ _ _ hrr]
      have hnum : 0 ≤ a ^ 2 - 3 * a * ξ + 2 * r := by
        have hid : a ^ 2 - 3 * a * ξ + 2 * r =
            a * (4 - a) / 2 + (r - a) / 2 + 3 * ((a - ξ) ^ 2 + y ^ 2 - a) / 2 := by
          rw [hr]; ring
        have ha4 : 0 ≤ a * (4 - a) := mul_nonneg ha.le (by linarith)
        rw [hid]; linarith
      linarith [div_nonneg hnum hr_pos.le]
  by_cases h_2 : x ≤ 2
  · refine ⟨1, by simp, ?_⟩
    rw [one_smul]; exact ⟨by linarith, h_2, by nlinarith, by nlinarith⟩
  · by_cases h_a2 : x ≤ a + 2
    · refine ⟨(gen11 a ha 1)⁻¹, by simp, ?_⟩
      set S := (gen11 a ha 1)⁻¹
      have hS := gen11_inv1 a ha
      set ξ := a + 2 - x
      set r := ξ ^ 2 + y ^ 2
      have hr : a ≤ r := by dsimp [r, ξ]; linarith
      have hr_pos : 0 < r := by linarith
      have hre : ((S • w : UpperHalfPlane) : ℂ).re = a * ξ / r := by
        dsimp only [S]; rw [hS, (sl2_smul_re_im _ w).1]
        change ((0 * x + -Real.sqrt a) * ((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a) +
          0 * (1 / Real.sqrt a) * y ^ 2) /
          (((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a) ^ 2 +
            ((1 / Real.sqrt a) * y) ^ 2) = a * ξ / r
        have hd : ((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a) ^ 2 +
            ((1 / Real.sqrt a) * y) ^ 2 = r / a := by dsimp only [r, ξ]; field_simp; rw [hs2]; ring
        have hn : (0 * x + -Real.sqrt a) * ((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a) +
            0 * (1 / Real.sqrt a) * y ^ 2 = ξ := by dsimp [ξ]; field_simp; ring
        rw [hn, hd]; field_simp
      have him : ((S • w : UpperHalfPlane) : ℂ).im = a * y / r := by
        dsimp only [S]; rw [hS, (sl2_smul_re_im _ w).2]
        change y / (((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a) ^ 2 +
          ((1 / Real.sqrt a) * y) ^ 2) = a * y / r
        have hd : ((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a) ^ 2 +
            ((1 / Real.sqrt a) * y) ^ 2 = r / a := by dsimp only [r, ξ]; field_simp; rw [hs2]; ring
        rw [hd]; field_simp
      rw [hre, him]
      exact haux24 ξ r (by dsimp [ξ]; linarith) (by dsimp [ξ]; linarith) rfl hr
        (by dsimp [ξ]; linarith)
    · by_cases h_a4 : x ≤ a + 4
      · refine ⟨(gen11 a ha 0)⁻¹ * (gen11 a ha 1)⁻¹, by simp, ?_⟩
        set S := (gen11 a ha 0)⁻¹ * (gen11 a ha 1)⁻¹
        have hS : S = mkSL2 (-1) (a + 4) (-1) (a + 3) (by ring) := gen11_inv0_inv1 a ha
        set η := x - (a + 3)
        set D := η ^ 2 + y ^ 2
        have hD1 : a ≤ D + 2 * η + 1 := by dsimp [D, η]; linarith
        have hD2 : a ≤ D - 2 * η + 1 := by dsimp [D, η]; linarith
        have hD_pos : 0 < D := by linarith
        have hre : ((S • w : UpperHalfPlane) : ℂ).re = 1 - η / D := by
          rw [hS, (sl2_smul_re_im _ w).1]
          change ((-1 * x + (a + 4)) * (-1 * x + (a + 3)) + (-1) * (-1) * y ^ 2) /
            ((-1 * x + (a + 3)) ^ 2 + (-1 * y) ^ 2) = 1 - η / D
          have hd : (-1 * x + (a + 3)) ^ 2 + (-1 * y) ^ 2 = D := by dsimp [D, η]; ring
          have hn : (-1 * x + (a + 4)) * (-1 * x + (a + 3)) + (-1) * (-1) * y ^ 2 = D - η := by
            dsimp [D, η]; ring
          rw [hn, hd]; field_simp
        have him : ((S • w : UpperHalfPlane) : ℂ).im = y / D := by
          rw [hS, (sl2_smul_re_im _ w).2]
          change y / ((-1 * x + (a + 3)) ^ 2 + (-1 * y) ^ 2) = y / D
          congr 1; dsimp [D, η]; ring
        rw [hre, him]
        have h1 : 0 ≤ (D - η) / D := div_nonneg (by linarith) hD_pos.le
        have h2 : 0 ≤ (D + η) / D := div_nonneg (by linarith) hD_pos.le
        have h3 : (1 - η / D - 1 / 2) ^ 2 + (y / D) ^ 2 - 1 / 4 = (1 - η) / D := by
          have hyD : y ^ 2 = D - η ^ 2 := by dsimp [D]; ring
          field_simp; linear_combination hyD
        have h4 : (1 - η / D - 3 / 2) ^ 2 + (y / D) ^ 2 - 1 / 4 = (1 + η) / D := by
          have hyD : y ^ 2 = D - η ^ 2 := by dsimp [D]; ring
          field_simp; linear_combination hyD
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : 1 - η / D = (D - η) / D := by field_simp
          linarith
        · have : 2 - (1 - η / D) = (D + η) / D := by field_simp; ring
          linarith
        · linarith [div_nonneg (show 0 ≤ 1 - η by dsimp [η]; linarith) hD_pos.le]
        · linarith [div_nonneg (show 0 ≤ 1 + η by dsimp [η]; linarith) hD_pos.le]
      · by_cases h_2a4 : x ≤ 2 * a + 4
        · refine ⟨(gen11 a ha 0)⁻¹ * transSL (-L), by simp [L], ?_⟩
          set w' : UpperHalfPlane := transSL (-L) • w
          have hw' : (w' : ℂ).re = x - L ∧ (w' : ℂ).im = y := by
            have h := sl2_smul_re_im (transSL (-L)) w
            dsimp only at h
            have h1 : ((transSL (-L) • w : UpperHalfPlane) : ℂ).re =
              ((1 * x + -L) * (0 * x + 1) + 1 * 0 * y ^ 2) / ((0 * x + 1) ^ 2 + (0 * y) ^ 2) := h.1
            have h2 : ((transSL (-L) • w : UpperHalfPlane) : ℂ).im =
              y / ((0 * x + 1) ^ 2 + (0 * y) ^ 2) := h.2
            exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
          rw [mul_smul]
          set A := (gen11 a ha 0)⁻¹
          have hA := gen11_inv0 a ha
          set ξ := (w' : ℂ).re + a
          set r := ξ ^ 2 + y ^ 2
          have hr : a ≤ r := by dsimp [r, ξ, L] at *; rw [hw'.1]; linarith
          have hr' : a ≤ (a - ξ) ^ 2 + y ^ 2 := by dsimp [ξ, L] at *; rw [hw'.1]; linarith
          have hr_pos : 0 < r := by linarith
          have hd : ((-1 / Real.sqrt a) * (w' : ℂ).re + -Real.sqrt a) ^ 2 +
              ((-1 / Real.sqrt a) * (w' : ℂ).im) ^ 2 = r / a := by
            rw [hw'.2]; dsimp only [r, ξ]; field_simp; rw [hs2]; ring
          have hre : ((A • w' : UpperHalfPlane) : ℂ).re = 2 - a * ξ / r := by
            dsimp only [A]; rw [hA, (sl2_smul_re_im _ w').1]
            change ((-2 / Real.sqrt a * (w' : ℂ).re + -Real.sqrt a) *
              ((-1 / Real.sqrt a) * (w' : ℂ).re + -Real.sqrt a) +
              (-2 / Real.sqrt a) * (-1 / Real.sqrt a) * (w' : ℂ).im ^ 2) /
              (((-1 / Real.sqrt a) * (w' : ℂ).re + -Real.sqrt a) ^ 2 +
                ((-1 / Real.sqrt a) * (w' : ℂ).im) ^ 2) = 2 - a * ξ / r
            rw [hd, hw'.2]
            have hn : (-2 / Real.sqrt a * (w' : ℂ).re + -Real.sqrt a) *
                ((-1 / Real.sqrt a) * (w' : ℂ).re + -Real.sqrt a) +
                (-2 / Real.sqrt a) * (-1 / Real.sqrt a) * y ^ 2 = 2 * r / a - ξ := by
              dsimp only [r, ξ]; field_simp; rw [hs2]; ring
            rw [hn]; field_simp
          have him : ((A • w' : UpperHalfPlane) : ℂ).im = a * y / r := by
            dsimp only [A]; rw [hA, (sl2_smul_re_im _ w').2]
            change (w' : ℂ).im / (((-1 / Real.sqrt a) * (w' : ℂ).re + -Real.sqrt a) ^ 2 +
              ((-1 / Real.sqrt a) * (w' : ℂ).im) ^ 2) = a * y / r
            rw [hd, hw'.2]; field_simp
          obtain ⟨hb1, hb2, hb3, hb4⟩ := haux24 ξ r
            (by dsimp [ξ, L] at *; rw [hw'.1]; linarith)
            (by dsimp [ξ, L] at *; rw [hw'.1]; linarith) rfl hr hr'
          rw [hre, him]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · refine ⟨transSL (-L), by simp [L], ?_⟩
          have h := sl2_smul_re_im (transSL (-L)) w
          dsimp only at h
          have hre : ((transSL (-L) • w : UpperHalfPlane) : ℂ).re = x - L := by
            have h1 : ((transSL (-L) • w : UpperHalfPlane) : ℂ).re =
              ((1 * x + -L) * (0 * x + 1) + 1 * 0 * y ^ 2) /
                ((0 * x + 1) ^ 2 + (0 * y) ^ 2) := h.1
            rw [h1]; ring
          have him : ((transSL (-L) • w : UpperHalfPlane) : ℂ).im = y := by
            have h2 : ((transSL (-L) • w : UpperHalfPlane) : ℂ).im =
              y / ((0 * x + 1) ^ 2 + (0 * y) ^ 2) := h.2
            rw [h2]; ring
          rw [hre, him]
          dsimp [L] at hw2 ⊢
          exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- 4-interval boundary contraction table for `ρ₁` (`a > 0`)! -/
private def iv11 : Fin 2 × Bool → ExtIv
  | (0, true) => .fromInf 0
  | (0, false) => .fin 1 2
  | (1, true) => .toInf 2
  | (1, false) => .fin 0 1

private def prevL11 : Fin 2 × Bool → Fin 2 × Bool
  | (0, true) => (1, true)
  | (1, true) => (0, false)
  | (0, false) => (1, false)
  | (1, false) => (0, true)

private def prevR11 : Fin 2 × Bool → Fin 2 × Bool
  | (0, true) => (1, false)
  | (1, false) => (0, false)
  | (0, false) => (1, true)
  | (1, true) => (0, true)

private lemma gen11_boundary_table {a : ℝ} (ha : 0 < a) :
    (∀ l l', l ≠ invLit l' →
      sl2ActBoundary (litSL (gen11 a ha) l) '' (iv11 l').set ⊆ (iv11 l).set) ∧
    (∀ l l', l ≠ invLit l' → l' ≠ prevL11 l →
      (iv11 l).LStrict (sl2ActBoundary (litSL (gen11 a ha) l) '' (iv11 l').set)) ∧
    (∀ l, l ≠ invLit (prevL11 l) → ∀ S, (iv11 (prevL11 l)).LStrict S →
      (iv11 l).LStrict (sl2ActBoundary (litSL (gen11 a ha) l) '' S)) ∧
    (∀ l l', l ≠ invLit l' → l' ≠ prevR11 l →
      (iv11 l).RStrict (sl2ActBoundary (litSL (gen11 a ha) l) '' (iv11 l').set)) ∧
    (∀ l, l ≠ invLit (prevR11 l) → ∀ S, (iv11 (prevR11 l)).RStrict S →
      (iv11 l).RStrict (sl2ActBoundary (litSL (gen11 a ha) l) '' S)) := by
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  -- Explicit clean boundary action formulas for the 4 literals:
  have hA : ∀ x : ℝ, sl2ActBoundary (gen11 a ha 0) (some x) =
      if x = 2 then none else some (a * (1 - x) / (x - 2)) := by
    intro x
    have hden : (gen11 a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
        (gen11 a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (x - 2) / Real.sqrt a := by
      change (1 / Real.sqrt a) * x + (-2 / Real.sqrt a) = _; ring
    have hnum : (gen11 a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
        (gen11 a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = Real.sqrt a * (1 - x) := by
      change -Real.sqrt a * x + Real.sqrt a = _; ring
    dsimp only [sl2ActBoundary]; rw [hden, hnum]
    by_cases hx : x = 2
    · subst hx; simp
    · have hd : (x - 2) / Real.sqrt a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx) hs
      rw [if_neg hd, if_neg hx, Option.some.injEq]; field_simp; linear_combination (1 - x) * hs2
  have hA_inf : sl2ActBoundary (gen11 a ha 0) none = some (-a) := by
    have hc : (gen11 a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 / Real.sqrt a := rfl
    have ha0 : (gen11 a ha 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -Real.sqrt a := rfl
    dsimp only [sl2ActBoundary]; rw [hc, ha0, if_neg (one_div_ne_zero hs), Option.some.injEq]
    field_simp; linarith
  have hAi_eq := gen11_inv0 a ha
  have hAi : ∀ x : ℝ, -a < x →
      sl2ActBoundary (gen11 a ha 0)⁻¹ (some x) = some ((2 * x + a) / (x + a)) := by
    intro x hx; rw [hAi_eq]
    have hxa : 0 < x + a := by linarith
    have hd : (-1 / Real.sqrt a) * x + -Real.sqrt a = -(x + a) / Real.sqrt a := by
      field_simp; linarith
    have hn : (-2 / Real.sqrt a) * x + -Real.sqrt a = -(2 * x + a) / Real.sqrt a := by
      field_simp; linarith
    have hdn : -(x + a) / Real.sqrt a ≠ 0 := div_ne_zero (by linarith) hs
    change (if (-1 / Real.sqrt a) * x + -Real.sqrt a = 0 then none
      else some (((-2 / Real.sqrt a) * x + -Real.sqrt a) /
        ((-1 / Real.sqrt a) * x + -Real.sqrt a))) = _
    rw [hd, hn, if_neg hdn, Option.some.injEq]; field_simp
  have hAi_inf : sl2ActBoundary (gen11 a ha 0)⁻¹ none = some 2 := by
    rw [hAi_eq]; change (if (-1 / Real.sqrt a) = 0 then _ else
      some ((-2 / Real.sqrt a) / (-1 / Real.sqrt a))) = _
    rw [if_neg (div_ne_zero (by norm_num) hs), Option.some.injEq]; field_simp
  have hB : ∀ x : ℝ, sl2ActBoundary (gen11 a ha 1) (some x) =
      if x = 0 then none else some (a + 2 - a / x) := by
    intro x
    have hd : (gen11 a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
        (gen11 a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -x / Real.sqrt a := by
      change (-1 / Real.sqrt a) * x + 0 = _; ring
    have hn : (gen11 a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
        (gen11 a ha 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (-(a + 2) * x + a) / Real.sqrt a := by
      change (-(a + 2) / Real.sqrt a) * x + Real.sqrt a = _; field_simp; linarith
    dsimp only [sl2ActBoundary]; rw [hd, hn]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [if_neg (div_ne_zero (neg_ne_zero.mpr hx) hs), if_neg hx, Option.some.injEq]
      field_simp; ring
  have hB_inf : sl2ActBoundary (gen11 a ha 1) none = some (a + 2) := by
    dsimp only [sl2ActBoundary]
    change (if (-1 / Real.sqrt a) = 0 then _ else
      some ((-(a + 2) / Real.sqrt a) / (-1 / Real.sqrt a))) = _
    rw [if_neg (div_ne_zero (by norm_num) hs), Option.some.injEq]; field_simp
  have hBi_eq := gen11_inv1 a ha
  have hBi : ∀ x : ℝ, x < a + 2 →
      sl2ActBoundary (gen11 a ha 1)⁻¹ (some x) = some (a / (a + 2 - x)) := by
    intro x hx; rw [hBi_eq]
    have hpos : 0 < a + 2 - x := by linarith
    have hd : (1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a = -(a + 2 - x) / Real.sqrt a := by
      ring
    change (if (1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a = 0 then _ else
      some ((0 * x + -Real.sqrt a) / ((1 / Real.sqrt a) * x + -(a + 2) / Real.sqrt a))) = _
    rw [hd, if_neg (div_ne_zero (by linarith) hs), Option.some.injEq]; field_simp; linarith
  have hBi_inf : sl2ActBoundary (gen11 a ha 1)⁻¹ none = some 0 := by
    rw [hBi_eq]; change (if (1 / Real.sqrt a) = 0 then _ else
      some (0 / (1 / Real.sqrt a))) = _
    rw [if_neg (one_div_ne_zero hs)]; simp
  -- Tiny bounding helpers:
  have hA_bounds : ∀ {x : ℝ}, x < 2 →
      (x ≤ 0 → -a ≤ a * (1 - x) / (x - 2) ∧ a * (1 - x) / (x - 2) ≤ -a / 2) ∧
      (∀ v, 0 ≤ x → x ≤ v → v ≤ 1 →
        -a / 2 ≤ a * (1 - x) / (x - 2) ∧ a * (1 - x) / (x - 2) ≤ a * (1 - v) / (v - 2)) := by
    intro x hx2
    have hneg : x - 2 < 0 := by linarith
    have hpos : 0 < 2 - x := by linarith
    refine ⟨fun hx0 => ⟨?_, ?_⟩, fun v hx0 hxv hv1 => ⟨?_, ?_⟩⟩
    · have : a * (1 - x) / (x - 2) - (-a) = a / (2 - x) := by
        rw [sub_neg_eq_add, eq_comm, div_eq_iff hpos.ne']; symm
        calc (a * (1 - x) / (x - 2) + a) * (2 - x)
            = -(a * (1 - x) / (x - 2) * (x - 2)) + a * (2 - x) := by ring
          _ = a := by rw [div_mul_cancel₀ _ hneg.ne]; ring
      linarith [div_nonneg ha.le hpos.le]
    · have h2p : 2 * (2 - x) ≠ 0 := by positivity
      have : -a / 2 - a * (1 - x) / (x - 2) = a * (-x) / (2 * (2 - x)) := by
        rw [div_sub_div _ _ (by norm_num) hneg.ne,
          div_eq_div_iff (mul_ne_zero (by norm_num) hneg.ne) h2p]; ring
      have hnn : 0 ≤ a * (-x) / (2 * (2 - x)) :=
        div_nonneg (mul_nonneg ha.le (by linarith)) (by positivity)
      linarith
    · have h2p : 2 * (2 - x) ≠ 0 := by positivity
      have : a * (1 - x) / (x - 2) - (-a / 2) = a * x / (2 * (2 - x)) := by
        rw [div_sub_div _ _ hneg.ne (by norm_num),
          div_eq_div_iff (mul_ne_zero hneg.ne (by norm_num)) h2p]; ring
      have hnn : 0 ≤ a * x / (2 * (2 - x)) :=
        div_nonneg (mul_nonneg ha.le hx0) (by positivity)
      linarith
    · have hpv : 0 < 2 - v := by linarith
      have hnv : v - 2 < 0 := by linarith
      have : a * (1 - v) / (v - 2) - a * (1 - x) / (x - 2) =
          a * (v - x) / ((2 - x) * (2 - v)) := by
        rw [div_sub_div _ _ hnv.ne hneg.ne,
          div_eq_div_iff (mul_ne_zero hnv.ne hneg.ne) (mul_ne_zero hpos.ne' hpv.ne')]; ring
      have hnn : 0 ≤ a * (v - x) / ((2 - x) * (2 - v)) :=
        div_nonneg (mul_nonneg ha.le (by linarith)) (mul_pos hpos hpv).le
      linarith
  have hA_gt2 : ∀ {u x : ℝ}, 2 < u → u ≤ x →
      a * (1 - u) / (u - 2) ≤ a * (1 - x) / (x - 2) ∧ a * (1 - x) / (x - 2) ≤ -a := by
    intro u x hu hux
    have hpu : 0 < u - 2 := by linarith
    have hpx : 0 < x - 2 := by linarith
    refine ⟨?_, ?_⟩
    · have : a * (1 - x) / (x - 2) - a * (1 - u) / (u - 2) =
          a * (x - u) / ((u - 2) * (x - 2)) := by
        rw [div_sub_div _ _ hpx.ne' hpu.ne',
          div_eq_div_iff (mul_ne_zero hpx.ne' hpu.ne') (mul_ne_zero hpu.ne' hpx.ne')]; ring
      have hnn : 0 ≤ a * (x - u) / ((u - 2) * (x - 2)) :=
        div_nonneg (mul_nonneg ha.le (by linarith)) (mul_pos hpu hpx).le
      linarith
    · have : -a - a * (1 - x) / (x - 2) = a / (x - 2) := by
        rw [sub_div' hpx.ne']; congr 1; ring
      linarith [div_nonneg ha.le hpx.le]
  have hAi_mono : ∀ {u x : ℝ}, 0 ≤ u → u ≤ x →
      (2 * u + a) / (u + a) ≤ (2 * x + a) / (x + a) ∧ (2 * x + a) / (x + a) < 2 := by
    intro u x hu hux
    have hpu : 0 < u + a := by linarith
    have hpx : 0 < x + a := by linarith
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hpu hpx]; nlinarith
    · rw [div_lt_iff₀ hpx]; linarith
  have hBi_mono : ∀ {u x : ℝ}, u ≤ x → x ≤ 2 →
      0 < a / (a + 2 - u) ∧ a / (a + 2 - u) ≤ a / (a + 2 - x) ∧ a / (a + 2 - x) ≤ 1 := by
    intro u x hux hx2
    have hpx : 0 < a + 2 - x := by linarith
    have hpu : 0 < a + 2 - u := by linarith
    exact ⟨div_pos ha hpu, (div_le_div_iff₀ hpu hpx).mpr (by nlinarith),
      (div_le_iff₀ hpx).mpr (by linarith)⟩
  have hB_pos : ∀ {u x : ℝ}, 0 < u → u ≤ x →
      a + 2 - a / u ≤ a + 2 - a / x ∧ a + 2 - a / x < a + 2 := by
    intro u x hu hux
    have hx : 0 < x := lt_of_lt_of_le hu hux
    exact ⟨by linarith [(div_le_div_iff₀ hx hu).mpr (by nlinarith : a * u ≤ a * x)],
      by linarith [div_pos ha hx]⟩
  -- Prove `hLnew`, `hRnew`, `hmap`, `hLpres`, `hRpres`!
  have hLnew : ∀ l l', l ≠ invLit l' → l' ≠ prevL11 l →
      (iv11 l).LStrict (sl2ActBoundary (litSL (gen11 a ha) l) '' (iv11 l').set) := by
    rintro ⟨i, bi⟩ ⟨j, bj⟩ hne hnL
    fin_cases i <;> cases bi <;> fin_cases j <;> cases bj <;>
      (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
      dsimp [iv11, litSL, ExtIv.LStrict, ExtIv.set]
    · -- A⁻¹ on A⁻¹ = [1, 2]
      refine ⟨(2 + a) / (1 + a), by rw [lt_div_iff₀ (by linarith)]; linarith,
        by rw [div_le_iff₀ (by linarith)]; linarith, ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h1, h2⟩, rfl⟩
      refine ⟨_, hAi x (by linarith), ?_, (hAi_mono zero_le_one (by linarith)).2.le⟩
      simpa using (hAi_mono (show (0 : ℝ) ≤ 1 by norm_num) h1).1
    · -- A⁻¹ on B = toInf 2
      refine ⟨(4 + a) / (2 + a), by rw [lt_div_iff₀ (by linarith)]; linarith,
        by rw [div_le_iff₀ (by linarith)]; linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, h2⟩, rfl⟩
      · exact ⟨2, hAi_inf, by rw [div_le_iff₀ (by linarith)]; linarith, le_rfl⟩
      · refine ⟨_, hAi x (by linarith), ?_, (hAi_mono (by norm_num : (0 : ℝ) ≤ 2) h2).2.le⟩
        simpa [show (2 : ℝ) * 2 = 4 by norm_num] using (hAi_mono (by norm_num : (0 : ℝ) ≤ 2) h2).1
    · -- A on A = fromInf 0
      refine ⟨-a, by linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, hx0⟩, rfl⟩
      · exact ⟨-a, hA_inf, le_rfl, by linarith⟩
      · refine ⟨a * (1 - x) / (x - 2), by rw [hA, if_neg (by linarith)],
          ((hA_bounds (by linarith)).1 hx0).1, by linarith [((hA_bounds (by linarith)).1 hx0).2]⟩
    · -- A on B⁻¹ = [0, 1]
      refine ⟨-a / 2, by linarith, ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h0, h1⟩, rfl⟩
      have hb := (hA_bounds (by linarith)).2 1 h0 h1 le_rfl
      exact ⟨_, by rw [hA, if_neg (by linarith)], hb.1, by simpa using hb.2⟩
    · -- B⁻¹ on A⁻¹ = [1, 2]
      refine ⟨a / (a + 1), div_pos ha (by linarith),
        (div_le_iff₀ (by linarith)).mpr (by linarith), ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h1, h2⟩, rfl⟩
      have hb := hBi_mono h1 h2
      exact ⟨_, hBi x (by linarith), by convert hb.2.1 using 2; ring, hb.2.2⟩
    · -- B⁻¹ on B⁻¹ = [0, 1]
      refine ⟨a / (a + 2), div_pos ha (by linarith),
        (div_le_iff₀ (by linarith)).mpr (by linarith), ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h0, h1⟩, rfl⟩
      have hb := hBi_mono h0 (by linarith)
      refine ⟨_, hBi x (by linarith), by simpa using hb.2.1, hb.2.2⟩
    · -- B on A = fromInf 0
      refine ⟨a + 2, by linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, hx0⟩, rfl⟩
      · exact Or.inr ⟨a + 2, hB_inf, le_rfl⟩
      · by_cases hx : x = 0
        · subst hx; left; simp [hB]
        · have hneg : x < 0 := lt_of_le_of_ne hx0 hx
          right; refine ⟨a + 2 - a / x, by rw [hB, if_neg hx], ?_⟩
          have : 0 < -a / x := by rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
          have heq : a + 2 - a / x = a + 2 + (-a / x) := by ring
          linarith
    · -- B on B = toInf 2
      refine ⟨a / 2 + 2, by linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, h2⟩, rfl⟩
      · exact Or.inr ⟨a + 2, hB_inf, by linarith⟩
      · right; refine ⟨a + 2 - a / x, by rw [hB, if_neg (by linarith)], ?_⟩
        have hb := (hB_pos (by norm_num : (0 : ℝ) < 2) h2).1
        linarith
  have hRnew : ∀ l l', l ≠ invLit l' → l' ≠ prevR11 l →
      (iv11 l).RStrict (sl2ActBoundary (litSL (gen11 a ha) l) '' (iv11 l').set) := by
    rintro ⟨i, bi⟩ ⟨j, bj⟩ hne hnR
    fin_cases i <;> cases bi <;> fin_cases j <;> cases bj <;>
      (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
      dsimp [iv11, litSL, ExtIv.RStrict, ExtIv.set]
    · -- A⁻¹ on A⁻¹ = [1, 2]
      refine ⟨(4 + a) / (2 + a), by rw [le_div_iff₀ (by linarith)]; linarith,
        by rw [div_lt_iff₀ (by linarith)]; linarith, ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h1, h2⟩, rfl⟩
      refine ⟨_, hAi x (by linarith), ?_, ?_⟩
      · have := (hAi_mono (show (0 : ℝ) ≤ 1 by norm_num) h1).1
        exact le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) this
      · have : (2 * x + a) / (x + a) ≤ (2 * 2 + a) / (2 + a) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        linarith
    · -- A⁻¹ on B⁻¹ = [0, 1]
      refine ⟨(2 + a) / (1 + a), by rw [le_div_iff₀ (by linarith)]; linarith,
        by rw [div_lt_iff₀ (by linarith)]; linarith, ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h0, h1⟩, rfl⟩
      refine ⟨_, hAi x (by linarith), ?_, ?_⟩
      · simpa [div_self ha.ne'] using (hAi_mono le_rfl h0).1
      · have : (2 * x + a) / (x + a) ≤ (2 * 1 + a) / (1 + a) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        linarith
    · -- A on A = fromInf 0
      refine ⟨-a / 2, by linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, hx0⟩, rfl⟩
      · exact Or.inr ⟨-a, hA_inf, by linarith⟩
      · exact Or.inr ⟨_, by rw [hA, if_neg (by linarith)], ((hA_bounds (by linarith)).1 hx0).2⟩
    · -- A on B = toInf 2
      refine ⟨-a, by linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, h2⟩, rfl⟩
      · exact Or.inr ⟨-a, hA_inf, le_rfl⟩
      · by_cases hx : x = 2
        · subst hx; left; simp [hA]
        · exact Or.inr ⟨_, by rw [hA, if_neg hx],
          (hA_gt2 (lt_of_le_of_ne h2 (Ne.symm hx)) le_rfl).2⟩
    · -- B⁻¹ on A = fromInf 0
      refine ⟨a / (a + 2), (div_nonneg ha.le (by linarith)),
        (div_lt_iff₀ (by linarith)).mpr (by linarith), ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, hx0⟩, rfl⟩
      · exact ⟨0, hBi_inf, le_rfl, div_nonneg ha.le (by linarith)⟩
      · refine ⟨_, hBi x (by linarith), (hBi_mono le_rfl (by linarith : x ≤ 2)).1.le, ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · -- B⁻¹ on B⁻¹ = [0, 1]
      refine ⟨a / (a + 1), div_nonneg ha.le (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by linarith), ?_⟩
      rintro _ ⟨_, ⟨x, rfl, _, h1⟩, rfl⟩
      refine ⟨_, hBi x (by linarith), (hBi_mono le_rfl (by linarith : x ≤ 2)).1.le, ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · -- B on A⁻¹ = [1, 2]
      refine ⟨a / 2 + 2, by linarith, ?_⟩
      rintro _ ⟨_, ⟨x, rfl, h1, h2⟩, rfl⟩
      refine ⟨_, by rw [hB, if_neg (by linarith)], ?_, ?_⟩
      · have := (hB_pos zero_lt_one h1).1; linarith [div_one a]
      · have : a / 2 ≤ a / x := (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by nlinarith)
        linarith
    · -- B on B = toInf 2
      refine ⟨a + 2, by linarith, ?_⟩
      rintro _ ⟨_, rfl | ⟨x, rfl, h2⟩, rfl⟩
      · exact ⟨a + 2, hB_inf, by linarith, le_rfl⟩
      · have hb := hB_pos (by norm_num : (0 : ℝ) < 2) h2
        exact ⟨_, by rw [hB, if_neg (by linarith)], by linarith [hb.1], hb.2.le⟩
  have hmap : ∀ l l', l ≠ invLit l' →
      sl2ActBoundary (litSL (gen11 a ha) l) '' (iv11 l').set ⊆ (iv11 l).set := by
    intro l l' hne
    by_cases hL : l' = prevL11 l
    · have hnR : l' ≠ prevR11 l := by
        subst hL; rcases l with ⟨i, b⟩; fin_cases i <;> cases b <;> simp [prevL11, prevR11]
      have h := hRnew l l' hne hnR
      cases hi : iv11 l <;> rw [hi] at h
      · rcases h with ⟨v', _, h2, h3⟩;
        exact h3.trans fun _ ⟨x, hx, a1, a2⟩ => ⟨x, hx, a1, le_trans a2 h2.le⟩
      · rcases h with ⟨_, _, h2⟩; exact h2.trans fun _ ⟨x, hx, a1, _⟩ => Or.inr ⟨x, hx, a1⟩
      · rcases h with ⟨v', h1, h2⟩;
        exact h2.trans fun _ hp => hp.imp id fun ⟨x, hx, a2⟩ => ⟨x, hx, le_trans a2 h1.le⟩
    · have h := hLnew l l' hne hL
      cases hi : iv11 l <;> rw [hi] at h
      · rcases h with ⟨u', h1, _, h3⟩;
        exact h3.trans fun _ ⟨x, hx, a1, a2⟩ => ⟨x, hx, le_trans h1.le a1, a2⟩
      · rcases h with ⟨u', h1, h2⟩;
        exact h2.trans fun _ hp => hp.imp id fun ⟨x, hx, a1⟩ => ⟨x, hx, le_trans h1.le a1⟩
      · rcases h with ⟨_, _, h2⟩; exact h2.trans fun _ ⟨x, hx, _, a2⟩ => Or.inr ⟨x, hx, a2⟩
  refine ⟨hmap, hLnew, ?_, hRnew, ?_⟩
  · -- `hLpres` (only 4 cases!)
    rintro ⟨i, b⟩ _ S hS; fin_cases i <;> cases b <;>
      dsimp [prevL11, iv11, litSL, ExtIv.LStrict, ExtIv.set] at hS ⊢
    · -- A⁻¹ on B⁻¹ = [0, 1]
      rcases hS with ⟨u, hu0, hu1, hsub⟩
      refine ⟨(2 * u + a) / (u + a), by rw [lt_div_iff₀ (by linarith)]; linarith,
        by rw [div_le_iff₀ (by linarith)]; linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with ⟨x, rfl, hux, _⟩
      exact ⟨_, hAi x (by linarith), (hAi_mono hu0.le hux).1, (hAi_mono hu0.le hux).2.le⟩
    · -- A on B = toInf 2
      rcases hS with ⟨u, hu2, hsub⟩
      refine ⟨a * (1 - u) / (u - 2), by
        have := (hA_gt2 hu2 le_rfl).2; linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with rfl | ⟨x, rfl, hux⟩
      · exact ⟨-a, hA_inf, (hA_gt2 hu2 le_rfl).2, by linarith⟩
      · exact ⟨_, by rw [hA, if_neg (by linarith)], (hA_gt2 hu2 hux).1,
          by linarith [(hA_gt2 hu2 hux).2]⟩
    · -- B⁻¹ on A = fromInf 0
      rcases hS with ⟨u, hu0, hsub⟩
      refine ⟨a / (a + 2 - u), div_pos ha (by linarith),
        (div_le_iff₀ (by linarith)).mpr (by linarith), ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with ⟨x, rfl, hux, hx0⟩
      have hb := hBi_mono hux (by linarith)
      exact ⟨_, hBi x (by linarith), hb.2.1, hb.2.2⟩
    · -- B on A⁻¹ = [1, 2]
      rcases hS with ⟨u, hu1, _, hsub⟩
      refine ⟨a + 2 - a / u, by
        have : a / u < a := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
        linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with ⟨x, rfl, hux, _⟩
      exact Or.inr ⟨_, by rw [hB, if_neg (by linarith)], (hB_pos (by linarith) hux).1⟩
  · -- `hRpres` (only 4 cases!)
    rintro ⟨i, b⟩ _ S hS; fin_cases i <;> cases b <;>
      dsimp [prevR11, iv11, litSL, ExtIv.RStrict, ExtIv.set] at hS ⊢
    · -- A⁻¹ on B = toInf 2
      rcases hS with ⟨v, hv2, hsub⟩
      refine ⟨(2 * v + a) / (v + a), by rw [le_div_iff₀ (by linarith)]; linarith,
        by rw [div_lt_iff₀ (by linarith)]; linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with ⟨x, rfl, h2x, hxv⟩
      refine ⟨_, hAi x (by linarith), by rw [le_div_iff₀ (by linarith)]; linarith, ?_⟩
      exact (hAi_mono (by linarith) hxv).1
    · -- A on B⁻¹ = [0, 1]
      rcases hS with ⟨v, hv0, hv1, hsub⟩
      refine ⟨a * (1 - v) / (v - 2),
        div_neg_of_pos_of_neg (mul_pos ha (by linarith)) (by linarith), ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with ⟨x, rfl, h0x, hxv⟩
      exact Or.inr ⟨_, by rw [hA, if_neg (by linarith)],
        ((hA_bounds (by linarith)).2 v h0x hxv hv1.le).2⟩
    · -- B⁻¹ on A⁻¹ = [1, 2]
      rcases hS with ⟨v, hv1, hv2, hsub⟩
      refine ⟨a / (a + 2 - v), div_nonneg ha.le (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by linarith), ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with ⟨x, rfl, _, hxv⟩
      refine ⟨_, hBi x (by linarith), div_nonneg ha.le (by linarith),
        (hBi_mono hxv hv2.le).2.1⟩
    · -- B on A = fromInf 0
      rcases hS with ⟨v, hv0, hsub⟩
      refine ⟨a + 2 - a / v, by
        have : 0 < -a / v := by rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
        have heq : a + 2 - a / v = a + 2 + (-a / v) := by ring
        linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hsub hp with rfl | ⟨x, rfl, hxv⟩
      · refine ⟨a + 2, hB_inf, by linarith, ?_⟩
        have : 0 < -a / v := by rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
        have heq : a + 2 - a / v = a + 2 + (-a / v) := by ring
        linarith
      · have hx0 : x < 0 := lt_of_le_of_lt hxv hv0
        refine ⟨_, by rw [hB, if_neg hx0.ne], ?_, ?_⟩
        · have : 0 < -a / x := by rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
          have heq : a + 2 - a / x = a + 2 + (-a / x) := by ring
          linarith
        · have : a / (-x) ≤ a / (-v) :=
            (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
          have e1 : a + 2 - a / x = a + 2 + a / (-x) := by rw [div_neg]; ring
          have e2 : a + 2 - a / v = a + 2 + a / (-v) := by rw [div_neg]; ring
          linarith

private def parabAt (s : ℝ) : SL2R :=
  mkSL2 (1 - 2 * s) (2 * s ^ 2) (-2) (1 + 2 * s) (by ring)

private def parabAtInv (s : ℝ) : SL2R :=
  mkSL2 (1 + 2 * s) (-2 * s ^ 2) 2 (1 - 2 * s) (by ring)

private lemma parabAt_inv (s : ℝ) : (parabAt s)⁻¹ = parabAtInv s := by
  rw [parabAt, sl2_inv_mk]; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [parabAtInv, mkSL2]

private def gen05 : Fin 4 → SL2R
  | 0 => parabAt 0
  | 1 => parabAt 2
  | 2 => parabAt 4
  | 3 => transSL 6

private lemma gen05_c4 :
    (gen05 3)⁻¹ * (gen05 2)⁻¹ * (gen05 1)⁻¹ * (gen05 0)⁻¹ =
      mkSL2 (-7) (-6) 6 5 (by norm_num) := by
  simp only [gen05, parabAt_inv, transSL, sl2_inv_mk]
  apply Subtype.ext; ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [parabAtInv, mkSL2] <;> norm_num

private def U05 : Fin 4 × Bool → Set UpperHalfPlane
  | (0, true) => {z | ((z : ℂ).re - (-1 / 2)) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (0, false) => {z | ((z : ℂ).re - (1 / 2)) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (1, true) => {z | ((z : ℂ).re - (3 / 2)) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (1, false) => {z | ((z : ℂ).re - (5 / 2)) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (2, true) => {z | ((z : ℂ).re - (7 / 2)) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (2, false) => {z | ((z : ℂ).re - (9 / 2)) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4}
  | (3, true) => {z | 5 < (z : ℂ).re}
  | (3, false) => {z | (z : ℂ).re < -1}

private lemma parabAt_smul_disk (s : ℝ)
    (sl2_smul_coe : ∀ (A : SL2R) (z : UpperHalfPlane),
      ((A • z : UpperHalfPlane) : ℂ) =
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) +
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)))
    (z : UpperHalfPlane) :
    ((1 / 4 : ℝ) < ((z : ℂ).re - (s + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 →
      (((parabAt s • z : UpperHalfPlane) : ℂ).re - (s - 1 / 2)) ^ 2 +
        ((parabAt s • z : UpperHalfPlane) : ℂ).im ^ 2 < 1 / 4) ∧
    ((1 / 4 : ℝ) < ((z : ℂ).re - (s - 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 →
      (((parabAtInv s • z : UpperHalfPlane) : ℂ).re - (s + 1 / 2)) ^ 2 +
        ((parabAtInv s • z : UpperHalfPlane) : ℂ).im ^ 2 < 1 / 4) := by
  have hnorm_sq : ∀ (w : ℂ) (c : ℝ), (w.re - c) ^ 2 + w.im ^ 2 = Complex.normSq (w - (c : ℂ)) := by
    intro w c; simp [Complex.normSq_apply, sq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hns : (1 / 4 : ℝ) < Complex.normSq ((z : ℂ) - ((s + 1 / 2 : ℝ) : ℂ)) := by
      rwa [← hnorm_sq]
    have hne : (z : ℂ) - ((s + 1 / 2 : ℝ) : ℂ) ≠ 0 :=
      fun h0 => by rw [h0, map_zero] at hns; norm_num at hns
    have hden : ((-2 : ℝ) : ℂ) * (z : ℂ) + ((1 + 2 * s : ℝ) : ℂ) =
        (-2 : ℂ) * ((z : ℂ) - ((s + 1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    have hid : ((parabAt s • z : UpperHalfPlane) : ℂ) - ((s - 1 / 2 : ℝ) : ℂ) =
        (-1 : ℂ) / (4 * ((z : ℂ) - ((s + 1 / 2 : ℝ) : ℂ))) := by
      rw [sl2_smul_coe]
      change (((1 - 2 * s : ℝ) : ℂ) * (z : ℂ) + ((2 * s ^ 2 : ℝ) : ℂ)) /
        (((-2 : ℝ) : ℂ) * (z : ℂ) + ((1 + 2 * s : ℝ) : ℂ)) - ((s - 1 / 2 : ℝ) : ℂ) = _
      rw [hden]; have hd : (-2 : ℂ) * ((z : ℂ) - ((s + 1 / 2 : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) hne
      have hd4 : (4 : ℂ) * ((z : ℂ) - ((s + 1 / 2 : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) hne
      rw [div_sub' hd, div_eq_div_iff hd hd4]; push_cast; ring
    rw [hnorm_sq, hid, map_div₀, map_mul, Complex.normSq_neg, Complex.normSq_one,
      show Complex.normSq (4 : ℂ) = 16 by norm_num, div_lt_iff₀ (by positivity)]
    linarith
  · have hns : (1 / 4 : ℝ) < Complex.normSq ((z : ℂ) - ((s - 1 / 2 : ℝ) : ℂ)) := by
      rwa [← hnorm_sq]
    have hne : (z : ℂ) - ((s - 1 / 2 : ℝ) : ℂ) ≠ 0 :=
      fun h0 => by rw [h0, map_zero] at hns; norm_num at hns
    have hden : ((2 : ℝ) : ℂ) * (z : ℂ) + ((1 - 2 * s : ℝ) : ℂ) =
        (2 : ℂ) * ((z : ℂ) - ((s - 1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    have hid : ((parabAtInv s • z : UpperHalfPlane) : ℂ) - ((s + 1 / 2 : ℝ) : ℂ) =
        (-1 : ℂ) / (4 * ((z : ℂ) - ((s - 1 / 2 : ℝ) : ℂ))) := by
      rw [sl2_smul_coe]
      change (((1 + 2 * s : ℝ) : ℂ) * (z : ℂ) + ((-2 * s ^ 2 : ℝ) : ℂ)) /
        (((2 : ℝ) : ℂ) * (z : ℂ) + ((1 - 2 * s : ℝ) : ℂ)) - ((s + 1 / 2 : ℝ) : ℂ) = _
      rw [hden]; have hd : (2 : ℂ) * ((z : ℂ) - ((s - 1 / 2 : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) hne
      have hd4 : (4 : ℂ) * ((z : ℂ) - ((s - 1 / 2 : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) hne
      rw [div_sub' hd, div_eq_div_iff hd hd4]; push_cast; ring
    rw [hnorm_sq, hid, map_div₀, map_mul, Complex.normSq_neg, Complex.normSq_one,
      show Complex.normSq (4 : ℂ) = 16 by norm_num, div_lt_iff₀ (by positivity)]
    linarith

private lemma gen05_pingpong
    (sl2_smul_coe : ∀ (A : SL2R) (z : UpperHalfPlane),
      ((A • z : UpperHalfPlane) : ℂ) =
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) +
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ))) :
    (∀ l, Disjoint (U05 l) (fordStrip (-1) 6)) ∧
    (∀ l, ∀ z ∈ fordStrip (-1) 6, litSL gen05 l • z ∈ U05 l) ∧
    (∀ l l', l ≠ invLit l' → ∀ z ∈ U05 l', litSL gen05 l • z ∈ U05 l) := by
  have htr : ∀ (t : ℝ) (z : UpperHalfPlane),
      ((transSL t • z : UpperHalfPlane) : ℂ).re = (z : ℂ).re + t := by
    intro t z
    have h := congr_arg Complex.re (sl2_smul_coe (transSL t) z)
    change ((transSL t • z : UpperHalfPlane) : ℂ).re =
      ((((1 : ℝ) : ℂ) * (z : ℂ) + (t : ℂ)) / (((0 : ℝ) : ℂ) * (z : ℂ) + ((1 : ℝ) : ℂ))).re at h
    simpa using h
  have htr_inv : (transSL 6)⁻¹ = transSL (-6) := by
    rw [transSL, sl2_inv_mk]; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [transSL, mkSL2]
  have hdisk_re : ∀ {z : UpperHalfPlane} {c : ℝ},
      ((z : ℂ).re - c) ^ 2 + (z : ℂ).im ^ 2 < 1 / 4 →
      c - 1 / 2 < (z : ℂ).re ∧ (z : ℂ).re < c + 1 / 2 := by
    intro z c h; have hy : 0 < (z : ℂ).im ^ 2 := sq_pos_of_pos z.im_pos
    exact ⟨by nlinarith, by nlinarith⟩
  have hdisk_out : ∀ {z : UpperHalfPlane} {c : ℝ},
      ((z : ℂ).re ≤ c - 1 / 2 ∨ c + 1 / 2 ≤ (z : ℂ).re) →
      (1 / 4 : ℝ) < ((z : ℂ).re - c) ^ 2 + (z : ℂ).im ^ 2 := by
    intro z c h; have hy : 0 < (z : ℂ).im ^ 2 := sq_pos_of_pos z.im_pos
    rcases h with h | h <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, (_ | _)⟩ <;> refine Set.disjoint_left.mpr fun z hu hd => ?_ <;> fin_cases i
    · have hk := hd.2.2 1; norm_num [U05] at hu hk; linarith
    · have hk := hd.2.2 3; norm_num [U05] at hu hk; linarith
    · have hk := hd.2.2 5; norm_num [U05] at hu hk; linarith
    · linarith [show (z : ℂ).re < -1 from hu, hd.1]
    · have hk := hd.2.2 0; norm_num [U05] at hu hk; linarith
    · have hk := hd.2.2 2; norm_num [U05] at hu hk; linarith
    · have hk := hd.2.2 4; norm_num [U05] at hu hk; linarith
    · have h5 : (z : ℂ).re < 5 := by linarith [show (z : ℂ).re < -1 + (6 : ℝ) from hd.2.1]
      linarith [show 5 < (z : ℂ).re from hu]
  · rintro ⟨i, (_ | _)⟩ z hd <;> fin_cases i <;>
      simp only [litSL, ↓reduceIte, Bool.false_eq_true, gen05, parabAt_inv, htr_inv, U05,
        Set.mem_ofPred_eq]
    · have hk : (1 / 4 : ℝ) < ((z : ℂ).re - (0 - 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 0 using 2; norm_num
      convert (parabAt_smul_disk 0 sl2_smul_coe z).2 hk using 2; ring
    · have hk : (1 / 4 : ℝ) < ((z : ℂ).re - (2 - 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 2 using 2; norm_num
      convert (parabAt_smul_disk 2 sl2_smul_coe z).2 hk using 2; ring
    · have hk : (1 / 4 : ℝ) < ((z : ℂ).re - (4 - 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 4 using 2; norm_num
      convert (parabAt_smul_disk 4 sl2_smul_coe z).2 hk using 2; ring
    · rw [htr]; linarith [show (z : ℂ).re < -1 + (6 : ℝ) from hd.2.1]
    · have hk : (1 / 4 : ℝ) < ((z : ℂ).re - (0 + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 1 using 2; norm_num
      convert (parabAt_smul_disk 0 sl2_smul_coe z).1 hk using 2; ring
    · have hk : (1 / 4 : ℝ) < ((z : ℂ).re - (2 + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 3 using 2; norm_num
      convert (parabAt_smul_disk 2 sl2_smul_coe z).1 hk using 2; ring
    · have hk : (1 / 4 : ℝ) < ((z : ℂ).re - (4 + 1 / 2)) ^ 2 + (z : ℂ).im ^ 2 := by
        convert hd.2.2 5 using 2; norm_num
      convert (parabAt_smul_disk 4 sl2_smul_coe z).1 hk using 2; ring
    · rw [htr]; linarith [show -1 < (z : ℂ).re from hd.1]
  · -- Map `U05 l'` to interval bound on `z.re`:
    have hU_re : ∀ (l' : Fin 4 × Bool) {z : UpperHalfPlane}, z ∈ U05 l' →
        match l' with
        | (0, true) => -1 < (z : ℂ).re ∧ (z : ℂ).re < 0
        | (0, false) => 0 < (z : ℂ).re ∧ (z : ℂ).re < 1
        | (1, true) => 1 < (z : ℂ).re ∧ (z : ℂ).re < 2
        | (1, false) => 2 < (z : ℂ).re ∧ (z : ℂ).re < 3
        | (2, true) => 3 < (z : ℂ).re ∧ (z : ℂ).re < 4
        | (2, false) => 4 < (z : ℂ).re ∧ (z : ℂ).re < 5
        | (3, true) => 5 < (z : ℂ).re
        | (3, false) => (z : ℂ).re < -1 := by
      rintro ⟨j, bj⟩ z hz
      fin_cases j <;> cases bj <;> simp only [U05, Set.mem_ofPred_eq] at hz <;> dsimp only
      · have := hdisk_re hz; constructor <;> linarith
      · have := hdisk_re hz; constructor <;> linarith
      · have := hdisk_re hz; constructor <;> linarith
      · have := hdisk_re hz; constructor <;> linarith
      · have := hdisk_re hz; constructor <;> linarith
      · have := hdisk_re hz; constructor <;> linarith
      · exact hz
      · exact hz
    rintro ⟨i, bi⟩ l' hne z hz
    have hre' := hU_re l' hz
    have hsep : ∀ (s : ℝ) (bad : Fin 4 × Bool), l' ≠ bad →
        (bad = (0, false) ∧ s = 1 / 2 ∨ bad = (0, true) ∧ s = -1 / 2 ∨
         bad = (1, false) ∧ s = 5 / 2 ∨ bad = (1, true) ∧ s = 3 / 2 ∨
         bad = (2, false) ∧ s = 9 / 2 ∨ bad = (2, true) ∧ s = 7 / 2) →
        (1 / 4 : ℝ) < ((z : ℂ).re - s) ^ 2 + (z : ℂ).im ^ 2 := by
      intro s bad hnb hcases
      apply hdisk_out
      rcases l' with ⟨j, bj⟩
      fin_cases j <;> cases bj <;> dsimp only at hre' <;>
        rcases hcases with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb,
          rfl⟩ <;>
        (try exact (hnb (by rw [hb]; rfl)).elim) <;>
        first | (left; linarith) | (right; linarith)
    fin_cases i <;> cases bi <;>
      simp only [litSL, ↓reduceIte, Bool.false_eq_true, gen05, parabAt_inv, htr_inv, U05,
        Set.mem_ofPred_eq]
    · have hne' : l' ≠ (0, true) := fun h => hne (by subst h; rfl)
      have ho := hsep (-1 / 2) (0, true) hne' (Or.inr (Or.inl ⟨rfl, rfl⟩))
      convert (parabAt_smul_disk 0 sl2_smul_coe z).2 (by convert ho using 2; ring) using 2; ring
    · have hne' : l' ≠ (0, false) := fun h => hne (by subst h; rfl)
      have ho := hsep (1 / 2) (0, false) hne' (Or.inl ⟨rfl, rfl⟩)
      convert (parabAt_smul_disk 0 sl2_smul_coe z).1 (by convert ho using 2; ring) using 2; ring
    · have hne' : l' ≠ (1, true) := fun h => hne (by subst h; rfl)
      have ho := hsep (3 / 2) (1, true) hne' (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      convert (parabAt_smul_disk 2 sl2_smul_coe z).2 (by convert ho using 2; ring) using 2; ring
    · have hne' : l' ≠ (1, false) := fun h => hne (by subst h; rfl)
      have ho := hsep (5 / 2) (1, false) hne' (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      convert (parabAt_smul_disk 2 sl2_smul_coe z).1 (by convert ho using 2; ring) using 2; ring
    · have hne' : l' ≠ (2, true) := fun h => hne (by subst h; rfl)
      have ho := hsep (7 / 2) (2, true) hne'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      convert (parabAt_smul_disk 4 sl2_smul_coe z).2 (by convert ho using 2; ring) using 2; ring
    · have hne' : l' ≠ (2, false) := fun h => hne (by subst h; rfl)
      have ho := hsep (9 / 2) (2, false) hne'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      convert (parabAt_smul_disk 4 sl2_smul_coe z).1 (by convert ho using 2; ring) using 2; ring
    · rw [htr]; rcases l' with ⟨j, bj⟩; fin_cases j <;> cases bj <;>
        (try exact (hne rfl).elim) <;> dsimp only at hre' <;> linarith
    · rw [htr]; rcases l' with ⟨j, bj⟩; fin_cases j <;> cases bj <;>
        (try exact (hne rfl).elim) <;> dsimp only at hre' <;> linarith

/-- 8-interval boundary contraction table for `ρ₂` (via parametric `parabAt s`)! -/
private def iv05 : Fin 4 × Bool → ExtIv
  | (0, true) => .fin (-1) 0
  | (0, false) => .fin 0 1
  | (1, true) => .fin 1 2
  | (1, false) => .fin 2 3
  | (2, true) => .fin 3 4
  | (2, false) => .fin 4 5
  | (3, true) => .toInf 5
  | (3, false) => .fromInf (-1)

private def prevL05 : Fin 4 × Bool → Fin 4 × Bool
  | (0, true) => (1, true)
  | (1, true) => (2, true)
  | (2, true) => (3, true)
  | (3, true) => (0, true)
  | l => l

private def prevR05 : Fin 4 × Bool → Fin 4 × Bool
  | (3, false) => (2, false)
  | (2, false) => (1, false)
  | (1, false) => (0, false)
  | (0, false) => (3, false)
  | l => l

private lemma parabAt_boundary (s : ℝ) :
    sl2ActBoundary (parabAt s) none = some (s - 1 / 2) ∧
    (∀ x : ℝ, x ≠ s + 1 / 2 →
      sl2ActBoundary (parabAt s) (some x) = some (s - 1 / 2 + 1 / (2 * (2 * (s - x) + 1)))) ∧
    sl2ActBoundary (parabAtInv s) none = some (s + 1 / 2) ∧
    (∀ x : ℝ, x ≠ s - 1 / 2 →
      sl2ActBoundary (parabAtInv s) (some x) = some (s + 1 / 2 - 1 / (2 * (2 * (x - s) + 1)))) :=
        by
  refine ⟨?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · change (if (-2 : ℝ) = 0 then _ else some ((1 - 2 * s) / (-2))) = _
    rw [if_neg (by norm_num), Option.some.injEq]; ring
  · have hd : (-2 : ℝ) * x + (1 + 2 * s) = 2 * (s - x) + 1 := by ring
    have hdn : 2 * (s - x) + 1 ≠ 0 := fun h => hx (by linarith)
    change (if (-2 : ℝ) * x + (1 + 2 * s) = 0 then _ else
      some (((1 - 2 * s) * x + 2 * s ^ 2) / ((-2 : ℝ) * x + (1 + 2 * s)))) = _
    rw [hd, if_neg hdn, Option.some.injEq]; field_simp; ring
  · change (if (2 : ℝ) = 0 then _ else some ((1 + 2 * s) / 2)) = _
    rw [if_neg (by norm_num), Option.some.injEq]; ring
  · have hd : (2 : ℝ) * x + (1 - 2 * s) = 2 * (x - s) + 1 := by ring
    have hdn : 2 * (x - s) + 1 ≠ 0 := fun h => hx (by linarith)
    change (if (2 : ℝ) * x + (1 - 2 * s) = 0 then _ else
      some (((1 + 2 * s) * x + -2 * s ^ 2) / ((2 : ℝ) * x + (1 - 2 * s)))) = _
    rw [hd, if_neg hdn, Option.some.injEq]; field_simp; ring

/-- Parametric contraction lemma for `parabAt s` on `fin (s - 1) s` and `parabAtInv s` on
`fin s (s + 1)`! Handles ALL 42 transitions of `(0..2, true/false)` in 30 lines! -/
private lemma parabAt_iv_props (s : ℝ) :
    -- `parabAt s` maps `{none} ∪ (-∞, v]` (`v ≤ s`) into `[s - 1/2, f(v)] ⊆ [s - 1, s]` (strict
    -- R if `v < s`)
    (∀ v ≤ s, ∃ v', s - 1 ≤ v' ∧ (v < s → v' < s) ∧ v' ≤ s ∧
      sl2ActBoundary (parabAt s) '' (ExtIv.fromInf v).set ⊆ ExtIv.set (.fin (s - 1 / 2) v')) ∧
    -- `parabAt s` maps `[u, ∞) ∪ {∞}` (`s + 1 ≤ u`) into `[f(u), s - 1/2]` (strict L if `s + 1 <
    -- u`)
    (∀ u, s + 1 ≤ u → ∃ u', s - 1 ≤ u' ∧ (s + 1 < u → s - 1 < u') ∧ u' ≤ s - 1 / 2 ∧
      sl2ActBoundary (parabAt s) '' (ExtIv.toInf u).set ⊆ ExtIv.set (.fin u' (s - 1 / 2))) ∧
    -- `parabAtInv s` maps `[u, ∞) ∪ {∞}` (`s ≤ u`) into `[g(u), s + 1/2]` (strict L if `s < u`)
    (∀ u, s ≤ u → ∃ u', s ≤ u' ∧ (s < u → s < u') ∧ u' ≤ s + 1 / 2 ∧
      sl2ActBoundary (parabAtInv s) '' (ExtIv.toInf u).set ⊆ ExtIv.set (.fin u' (s + 1 / 2))) ∧
    -- `parabAtInv s` maps `{none} ∪ (-∞, v]` (`v ≤ s - 1`) into `[s + 1/2, g(v)]` (strict R if
    -- `v < s - 1`)
    (∀ v ≤ s - 1, ∃ v', s + 1 / 2 ≤ v' ∧ (v < s - 1 → v' < s + 1) ∧ v' ≤ s + 1 ∧
      sl2ActBoundary (parabAtInv s) '' (ExtIv.fromInf v).set ⊆ ExtIv.set (.fin (s +
        1 / 2) v')) := by
  obtain ⟨hpinf, hp, hqinf, hq⟩ := parabAt_boundary s
  refine ⟨fun v hv => ?_, fun u hu => ?_, fun u hu => ?_, fun v hv => ?_⟩
  · have hdv : 1 ≤ 2 * (s - v) + 1 := by linarith
    refine ⟨s - 1 / 2 + 1 / (2 * (2 * (s - v) + 1)), ?_, fun hlt => ?_, ?_, ?_⟩
    · linarith [show 0 ≤ 1 / (2 * (2 * (s - v) + 1)) by positivity]
    · have : 1 / (2 * (2 * (s - v) + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have : 1 / (2 * (2 * (s - v) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    · rintro _ ⟨_, rfl | ⟨x, rfl, hxv⟩, rfl⟩
      · exact ⟨s - 1 / 2, hpinf, le_rfl,
        by linarith [show 0 ≤ 1 / (2 * (2 * (s - v) + 1)) by positivity]⟩
      · have hdx : 1 ≤ 2 * (s - x) + 1 := by linarith
        refine ⟨_, hp x (by linarith),
          by linarith [show 0 ≤ 1 / (2 * (2 * (s - x) + 1)) by positivity], ?_⟩
        have : 1 / (2 * (2 * (s - x) + 1)) ≤ 1 / (2 * (2 * (s - v) + 1)) :=
          (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        linarith
  · have hdu : 1 ≤ 2 * (u - s) - 1 := by linarith
    refine ⟨s - 1 / 2 - 1 / (2 * (2 * (u - s) - 1)), ?_, fun hlt => ?_, ?_, ?_⟩
    · have : 1 / (2 * (2 * (u - s) - 1)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    · have : 1 / (2 * (2 * (u - s) - 1)) < 1 / 2 :=
        (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    · linarith [show 0 ≤ 1 / (2 * (2 * (u - s) - 1)) by positivity]
    · rintro _ ⟨_, rfl | ⟨x, rfl, hux⟩, rfl⟩
      · exact ⟨s - 1 / 2, hpinf,
        by linarith [show 0 ≤ 1 / (2 * (2 * (u - s) - 1)) by positivity], le_rfl⟩
      · have hdx : 1 ≤ 2 * (x - s) - 1 := by linarith
        have heq : s - 1 / 2 + 1 / (2 * (2 * (s - x) + 1)) =
            s - 1 / 2 - 1 / (2 * (2 * (x - s) - 1)) := by
          have h1 : 2 * (2 * (s - x) + 1) = -(2 * (2 * (x - s) - 1)) := by ring
          rw [h1, div_neg]; ring
        refine ⟨_, (hp x (by linarith)).trans (congr_arg some heq), ?_,
          by linarith [show 0 ≤ 1 / (2 * (2 * (x - s) - 1)) by positivity]⟩
        have : 1 / (2 * (2 * (x - s) - 1)) ≤ 1 / (2 * (2 * (u - s) - 1)) :=
          (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        linarith
  · have hdu : 1 ≤ 2 * (u - s) + 1 := by linarith
    refine ⟨s + 1 / 2 - 1 / (2 * (2 * (u - s) + 1)), ?_, fun hlt => ?_, ?_, ?_⟩
    · have : 1 / (2 * (2 * (u - s) + 1)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    · have : 1 / (2 * (2 * (u - s) + 1)) < 1 / 2 :=
        (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    · linarith [show 0 ≤ 1 / (2 * (2 * (u - s) + 1)) by positivity]
    · rintro _ ⟨_, rfl | ⟨x, rfl, hux⟩, rfl⟩
      · exact ⟨s + 1 / 2, hqinf,
        by linarith [show 0 ≤ 1 / (2 * (2 * (u - s) + 1)) by positivity], le_rfl⟩
      · have hdx : 1 ≤ 2 * (x - s) + 1 := by linarith
        refine ⟨_, hq x (by linarith), ?_,
          by linarith [show 0 ≤ 1 / (2 * (2 * (x - s) + 1)) by positivity]⟩
        have : 1 / (2 * (2 * (x - s) + 1)) ≤ 1 / (2 * (2 * (u - s) + 1)) :=
          (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        linarith
  · have hdv : 1 ≤ 2 * (s - v) - 1 := by linarith
    refine ⟨s + 1 / 2 + 1 / (2 * (2 * (s - v) - 1)),
      by linarith [show 0 ≤ 1 / (2 * (2 * (s - v) - 1)) by positivity], fun hlt => ?_, ?_, ?_⟩
    · have : 1 / (2 * (2 * (s - v) - 1)) < 1 / 2 :=
        (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    · have : 1 / (2 * (2 * (s - v) - 1)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    · rintro _ ⟨_, rfl | ⟨x, rfl, hxv⟩, rfl⟩
      · exact ⟨s + 1 / 2, hqinf, le_rfl,
          by linarith [show 0 ≤ 1 / (2 * (2 * (s - v) - 1)) by positivity]⟩
      · have hdx : 1 ≤ 2 * (s - x) - 1 := by linarith
        have heq : s + 1 / 2 - 1 / (2 * (2 * (x - s) + 1)) =
            s + 1 / 2 + 1 / (2 * (2 * (s - x) - 1)) := by
          have h1 : 2 * (2 * (x - s) + 1) = -(2 * (2 * (s - x) - 1)) := by ring
          rw [h1, div_neg, sub_neg_eq_add]
        refine ⟨_, (hq x (by linarith)).trans (congr_arg some heq),
          by linarith [show 0 ≤ 1 / (2 * (2 * (s - x) - 1)) by positivity], ?_⟩
        have : 1 / (2 * (2 * (s - x) - 1)) ≤ 1 / (2 * (2 * (s - v) - 1)) :=
          (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        linarith

private lemma gen05_boundary_lnew :
    ∀ l l', l ≠ invLit l' → l' ≠ prevL05 l →
      (iv05 l).LStrict (sl2ActBoundary (litSL gen05 l) '' (iv05 l').set) := by
  have htr : ∀ t : ℝ, sl2ActBoundary (transSL t) none = none ∧
      ∀ x : ℝ, sl2ActBoundary (transSL t) (some x) = some (x + t) := fun t =>
    ⟨by simp [sl2ActBoundary, transSL, mkSL2],
     fun x => by simp [sl2ActBoundary, transSL, mkSL2, add_comm]⟩
  have htr_inv : (transSL 6)⁻¹ = transSL (-6) := by
    unfold transSL; convert sl2_inv_mk 1 6 0 1 (by ring) using 2; norm_num
  have hfin_le : ∀ {a b v : ℝ}, b ≤ v → (ExtIv.fin a b).set ⊆ (ExtIv.fromInf v).set := by
    rintro a b v hbv _ ⟨x, rfl, _, hxb⟩; exact Or.inr ⟨x, rfl, le_trans hxb hbv⟩
  have hfin_ge : ∀ {a b u : ℝ}, u ≤ a → (ExtIv.fin a b).set ⊆ (ExtIv.toInf u).set := by
    rintro a b u hua _ ⟨x, rfl, hax, _⟩; exact Or.inr ⟨x, rfl, le_trans hua hax⟩
  have hfin_mono : ∀ {a b c d : ℝ}, c ≤ a → b ≤ d →
      (ExtIv.fin a b).set ⊆ (ExtIv.fin c d).set := by
    rintro a b c d hca hbd _ ⟨x, rfl, hax, hxb⟩
    exact ⟨x, rfl, le_trans hca hax, le_trans hxb hbd⟩
  have hp_L : ∀ (s : ℝ) {S : Set (Option ℝ)},
      (S ⊆ (ExtIv.fromInf s).set ∨ ∃ u > s + 1, S ⊆ (ExtIv.toInf u).set) →
      (ExtIv.fin (s - 1) s).LStrict (sl2ActBoundary (parabAt s) '' S) := by
    intro s S h
    rcases h with h | ⟨u, hu, h⟩
    · obtain ⟨v', _, _, hv', hs'⟩ := (parabAt_iv_props s).1 s le_rfl
      exact ⟨s - 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl hv'))⟩
    · obtain ⟨u', _, hlt, hu2, hs'⟩ := (parabAt_iv_props s).2.1 u hu.le
      exact ⟨u', hlt hu, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl (by linarith)))⟩
  have hq_L : ∀ (s : ℝ) {S : Set (Option ℝ)},
      ((∃ u > s, S ⊆ (ExtIv.toInf u).set) ∨ S ⊆ (ExtIv.fromInf (s - 1)).set) →
      (ExtIv.fin s (s + 1)).LStrict (sl2ActBoundary (parabAtInv s) '' S) := by
    intro s S h
    rcases h with ⟨u, hu, h⟩ | h
    · obtain ⟨u', _, hlt, hu2, hs'⟩ := (parabAt_iv_props s).2.2.1 u hu.le
      exact ⟨u', hlt hu, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl (by linarith)))⟩
    · obtain ⟨v', _, _, hv', hs'⟩ := (parabAt_iv_props s).2.2.2 (s - 1) le_rfl
      exact ⟨s + 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl hv'))⟩
  have hfr_mono : ∀ {a b : ℝ}, a ≤ b → (ExtIv.fromInf a).set ⊆ (ExtIv.fromInf b).set := by
    rintro a b hab _ (rfl | ⟨x, rfl, hxa⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, rfl, le_trans hxa hab⟩
  have h0t : (iv05 (0, true)).set = (ExtIv.fin (-1) 0).set := rfl
  have h0f : (iv05 (0, false)).set = (ExtIv.fin 0 1).set := rfl
  have h1t : (iv05 (1, true)).set = (ExtIv.fin 1 2).set := rfl
  have h1f : (iv05 (1, false)).set = (ExtIv.fin 2 3).set := rfl
  have h2t : (iv05 (2, true)).set = (ExtIv.fin 3 4).set := rfl
  have h2f : (iv05 (2, false)).set = (ExtIv.fin 4 5).set := rfl
  have h3t : (iv05 (3, true)).set = (ExtIv.toInf 5).set := rfl
  have h3f : (iv05 (3, false)).set = (ExtIv.fromInf (-1)).set := rfl
  rintro ⟨i, bi⟩ ⟨j, bj⟩ hne hnL
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp)
    with rfl | rfl | rfl | rfl <;> cases bi <;>
    simp only [litSL, ↓reduceIte, Bool.false_eq_true, gen05, parabAt_inv, htr_inv]
  · have hs := hq_L 0 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; refine ⟨_, ?_, hfin_ge le_rfl⟩; linarith)
        | (left; exact ⟨5, by linarith, Subset.rfl⟩)
        | (right; exact hfr_mono (by linarith)))
    simpa [iv05] using hs
  · have hs := hp_L 0 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact hfin_le (by linarith))
        | (left; exact hfr_mono (by linarith))
        | (right; refine ⟨_, ?_, hfin_ge le_rfl⟩; linarith)
        | (right; exact ⟨5, by linarith, Subset.rfl⟩))
    simpa [iv05] using hs
  · have hs := hq_L 2 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; refine ⟨_, ?_, hfin_ge le_rfl⟩; linarith)
        | (left; exact ⟨5, by linarith, Subset.rfl⟩)
        | (right; exact hfin_le (by linarith))
        | (right; exact hfr_mono (by linarith)))
    simpa [iv05, show (2 : ℝ) + 1 = 3 by norm_num] using hs
  · have hs := hp_L 2 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact hfin_le (by linarith))
        | (left; exact hfr_mono (by linarith))
        | (right; refine ⟨_, ?_, hfin_ge le_rfl⟩; linarith)
        | (right; exact ⟨5, by linarith, Subset.rfl⟩))
    simpa [iv05, show (2 : ℝ) - 1 = 1 by norm_num] using hs
  · have hs := hq_L 4 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact ⟨5, by linarith, Subset.rfl⟩)
        | (right; exact hfin_le (by linarith))
        | (right; exact hfr_mono (by linarith)))
    simpa [iv05, show (4 : ℝ) + 1 = 5 by norm_num] using hs
  · have hs := hp_L 4 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact hfin_le (by linarith))
        | (left; exact hfr_mono (by linarith)))
    simpa [iv05, show (4 : ℝ) - 1 = 3 by norm_num] using hs
  · have hsub : ∃ u : ℝ, u ≤ 5 ∧ (iv05 (j, bj)).set ⊆ (ExtIv.fin u 5).set := by
      fin_cases j <;> cases bj <;> (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim)
      · exact ⟨0, by norm_num, hfin_mono le_rfl (by norm_num)⟩
      · exact ⟨-1, by norm_num, hfin_mono le_rfl (by norm_num)⟩
      · exact ⟨2, by norm_num, hfin_mono le_rfl (by norm_num)⟩
      · exact ⟨1, by norm_num, hfin_mono le_rfl (by norm_num)⟩
      · exact ⟨4, by norm_num, hfin_mono le_rfl (by norm_num)⟩
      · exact ⟨3, by norm_num, hfin_mono le_rfl (by norm_num)⟩
    rcases hsub with ⟨u, hu, hs⟩
    refine ⟨u - 6, by linarith, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rcases hs hp with ⟨x, rfl, hux, hx5⟩
    exact ⟨x + -6, (htr (-6)).2 x, by linarith, by linarith⟩
  · obtain ⟨u, hu, hs⟩ : ∃ u > (-1 : ℝ), (iv05 (j, bj)).set ⊆ (ExtIv.toInf u).set := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnL rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t]) <;>
        first
        | (refine ⟨_, ?_, hfin_ge le_rfl⟩; linarith)
        | exact ⟨5, by norm_num, Subset.rfl⟩
    refine ⟨u + 6, by linarith, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rcases hs hp with rfl | ⟨x, rfl, hux⟩
    · exact Or.inl (htr 6).1
    · exact Or.inr ⟨x + 6, (htr 6).2 x, by linarith⟩

private lemma gen05_boundary_rnew :
    ∀ l l', l ≠ invLit l' → l' ≠ prevR05 l →
      (iv05 l).RStrict (sl2ActBoundary (litSL gen05 l) '' (iv05 l').set) := by
  have htr : ∀ t : ℝ, sl2ActBoundary (transSL t) none = none ∧
      ∀ x : ℝ, sl2ActBoundary (transSL t) (some x) = some (x + t) := fun t =>
    ⟨by simp [sl2ActBoundary, transSL, mkSL2],
     fun x => by simp [sl2ActBoundary, transSL, mkSL2, add_comm]⟩
  have htr_inv : (transSL 6)⁻¹ = transSL (-6) := by
    unfold transSL; convert sl2_inv_mk 1 6 0 1 (by ring) using 2; norm_num
  have hfin_le : ∀ {a b v : ℝ}, b ≤ v → (ExtIv.fin a b).set ⊆ (ExtIv.fromInf v).set := by
    rintro a b v hbv _ ⟨x, rfl, _, hxb⟩; exact Or.inr ⟨x, rfl, le_trans hxb hbv⟩
  have hfin_ge : ∀ {a b u : ℝ}, u ≤ a → (ExtIv.fin a b).set ⊆ (ExtIv.toInf u).set := by
    rintro a b u hua _ ⟨x, rfl, hax, _⟩; exact Or.inr ⟨x, rfl, le_trans hua hax⟩
  have hfin_mono : ∀ {a b c d : ℝ}, c ≤ a → b ≤ d →
      (ExtIv.fin a b).set ⊆ (ExtIv.fin c d).set := by
    rintro a b c d hca hbd _ ⟨x, rfl, hax, hxb⟩
    exact ⟨x, rfl, le_trans hca hax, le_trans hxb hbd⟩
  have hp_R : ∀ (s : ℝ) {S : Set (Option ℝ)},
      ((∃ v < s, S ⊆ (ExtIv.fromInf v).set) ∨ S ⊆ (ExtIv.toInf (s + 1)).set) →
      (ExtIv.fin (s - 1) s).RStrict (sl2ActBoundary (parabAt s) '' S) := by
    intro s S h
    rcases h with ⟨v, hv, h⟩ | h
    · obtain ⟨v', hv1, hlt, _, hs'⟩ := (parabAt_iv_props s).1 v hv.le
      exact ⟨v', hv1, hlt hv,
        (image_mono h).trans (hs'.trans (hfin_mono (by linarith) le_rfl))⟩
    · obtain ⟨u', hu', _, _, hs'⟩ := (parabAt_iv_props s).2.1 (s + 1) le_rfl
      exact ⟨s - 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono hu' le_rfl))⟩
  have hq_R : ∀ (s : ℝ) {S : Set (Option ℝ)},
      (S ⊆ (ExtIv.toInf s).set ∨ ∃ v < s - 1, S ⊆ (ExtIv.fromInf v).set) →
      (ExtIv.fin s (s + 1)).RStrict (sl2ActBoundary (parabAtInv s) '' S) := by
    intro s S h
    rcases h with h | ⟨v, hv, h⟩
    · obtain ⟨u', hu', _, _, hs'⟩ := (parabAt_iv_props s).2.2.1 s le_rfl
      exact ⟨s + 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono hu' le_rfl))⟩
    · obtain ⟨v', hv1, hlt, _, hs'⟩ := (parabAt_iv_props s).2.2.2 v hv.le
      exact ⟨v', by linarith, hlt hv,
        (image_mono h).trans (hs'.trans (hfin_mono (by linarith) le_rfl))⟩
  have hto_mono : ∀ {a b : ℝ}, b ≤ a → (ExtIv.toInf a).set ⊆ (ExtIv.toInf b).set := by
    rintro a b hba _ (rfl | ⟨x, rfl, hax⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, rfl, le_trans hba hax⟩
  have h0t : (iv05 (0, true)).set = (ExtIv.fin (-1) 0).set := rfl
  have h0f : (iv05 (0, false)).set = (ExtIv.fin 0 1).set := rfl
  have h1t : (iv05 (1, true)).set = (ExtIv.fin 1 2).set := rfl
  have h1f : (iv05 (1, false)).set = (ExtIv.fin 2 3).set := rfl
  have h2t : (iv05 (2, true)).set = (ExtIv.fin 3 4).set := rfl
  have h2f : (iv05 (2, false)).set = (ExtIv.fin 4 5).set := rfl
  have h3t : (iv05 (3, true)).set = (ExtIv.toInf 5).set := rfl
  have h3f : (iv05 (3, false)).set = (ExtIv.fromInf (-1)).set := rfl
  rintro ⟨i, bi⟩ ⟨j, bj⟩ hne hnR
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp)
    with rfl | rfl | rfl | rfl <;> cases bi <;>
    simp only [litSL, ↓reduceIte, Bool.false_eq_true, gen05, parabAt_inv, htr_inv]
  · have hs := hq_R 0 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t]) <;>
        first
        | (left; exact hfin_ge (by linarith))
        | (left; exact hto_mono (by linarith)))
    simpa [iv05] using hs
  · have hs := hp_R 0 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact ⟨-1, by linarith, Subset.rfl⟩)
        | (right; exact hfin_ge (by linarith))
        | (right; exact hto_mono (by linarith)))
    simpa [iv05] using hs
  · have hs := hq_R 2 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact hfin_ge (by linarith))
        | (left; exact hto_mono (by linarith))
        | (right; refine ⟨_, ?_, hfin_le le_rfl⟩; linarith)
        | (right; exact ⟨-1, by linarith, Subset.rfl⟩))
    simpa [iv05, show (2 : ℝ) + 1 = 3 by norm_num] using hs
  · have hs := hp_R 2 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; refine ⟨_, ?_, hfin_le le_rfl⟩; linarith)
        | (left; exact ⟨-1, by linarith, Subset.rfl⟩)
        | (right; exact hfin_ge (by linarith))
        | (right; exact hto_mono (by linarith)))
    simpa [iv05, show (2 : ℝ) - 1 = 1 by norm_num] using hs
  · have hs := hq_R 4 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; exact hfin_ge (by linarith))
        | (left; exact hto_mono (by linarith))
        | (right; refine ⟨_, ?_, hfin_le le_rfl⟩; linarith)
        | (right; exact ⟨-1, by linarith, Subset.rfl⟩))
    simpa [iv05, show (4 : ℝ) + 1 = 5 by norm_num] using hs
  · have hs := hp_R 4 (S := (iv05 (j, bj)).set) (by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (left; refine ⟨_, ?_, hfin_le le_rfl⟩; linarith)
        | (left; exact ⟨-1, by linarith, Subset.rfl⟩)
        | (right; exact hto_mono (by linarith)))
    simpa [iv05, show (4 : ℝ) - 1 = 3 by norm_num] using hs
  · obtain ⟨v, hv, hs⟩ : ∃ v < (5 : ℝ), (iv05 (j, bj)).set ⊆ (ExtIv.fromInf v).set := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp)
        with rfl | rfl | rfl | rfl <;> cases bj <;>
        (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim) <;>
        (first | rw [h0t] | rw [h0f] | rw [h1t] | rw [h1f]
               | rw [h2t] | rw [h2f] | rw [h3t] | rw [h3f]) <;>
        first
        | (refine ⟨_, ?_, hfin_le le_rfl⟩; linarith)
        | exact ⟨-1, by norm_num, Subset.rfl⟩
    refine ⟨v - 6, by linarith, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rcases hs hp with rfl | ⟨x, rfl, hxv⟩
    · exact Or.inl (htr (-6)).1
    · exact Or.inr ⟨x + -6, (htr (-6)).2 x, by linarith⟩
  · have hsub : ∃ v : ℝ, -1 ≤ v ∧ (iv05 (j, bj)).set ⊆ (ExtIv.fin (-1) v).set := by
      fin_cases j <;> cases bj <;> (try exact (hne rfl).elim) <;> (try exact (hnR rfl).elim)
      · exact ⟨1, by norm_num, hfin_mono (by norm_num) le_rfl⟩
      · exact ⟨0, by norm_num, hfin_mono (by norm_num) le_rfl⟩
      · exact ⟨3, by norm_num, hfin_mono (by norm_num) le_rfl⟩
      · exact ⟨2, by norm_num, hfin_mono (by norm_num) le_rfl⟩
      · exact ⟨5, by norm_num, hfin_mono (by norm_num) le_rfl⟩
      · exact ⟨4, by norm_num, hfin_mono (by norm_num) le_rfl⟩
    rcases hsub with ⟨v, hv, hs⟩
    refine ⟨v + 6, by linarith, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; rcases hs hp with ⟨x, rfl, hx1, hxv⟩
    exact ⟨x + 6, (htr 6).2 x, by linarith, by linarith⟩

private lemma gen05_boundary_table :
    (∀ l l', l ≠ invLit l' → sl2ActBoundary (litSL gen05 l) '' (iv05 l').set ⊆ (iv05 l).set) ∧
    (∀ l l', l ≠ invLit l' → l' ≠ prevL05 l →
      (iv05 l).LStrict (sl2ActBoundary (litSL gen05 l) '' (iv05 l').set)) ∧
    (∀ l, l ≠ invLit (prevL05 l) → ∀ S, (iv05 (prevL05 l)).LStrict S →
      (iv05 l).LStrict (sl2ActBoundary (litSL gen05 l) '' S)) ∧
    (∀ l l', l ≠ invLit l' → l' ≠ prevR05 l →
      (iv05 l).RStrict (sl2ActBoundary (litSL gen05 l) '' (iv05 l').set)) ∧
    (∀ l, l ≠ invLit (prevR05 l) → ∀ S, (iv05 (prevR05 l)).RStrict S →
      (iv05 l).RStrict (sl2ActBoundary (litSL gen05 l) '' S)) := by
  have htr : ∀ t : ℝ, sl2ActBoundary (transSL t) none = none ∧
      ∀ x : ℝ, sl2ActBoundary (transSL t) (some x) = some (x + t) := fun t =>
    ⟨by simp [sl2ActBoundary, transSL, mkSL2],
     fun x => by simp [sl2ActBoundary, transSL, mkSL2, add_comm]⟩
  have htr_inv : (transSL 6)⁻¹ = transSL (-6) := by
    unfold transSL; convert sl2_inv_mk 1 6 0 1 (by ring) using 2; norm_num
  have hfin_mono : ∀ {a b c d : ℝ}, c ≤ a → b ≤ d →
      (ExtIv.fin a b).set ⊆ (ExtIv.fin c d).set := by
    rintro a b c d hca hbd _ ⟨x, rfl, hax, hxb⟩
    exact ⟨x, rfl, le_trans hca hax, le_trans hxb hbd⟩
  have hp_L : ∀ (s : ℝ) {S : Set (Option ℝ)},
      (S ⊆ (ExtIv.fromInf s).set ∨ ∃ u > s + 1, S ⊆ (ExtIv.toInf u).set) →
      (ExtIv.fin (s - 1) s).LStrict (sl2ActBoundary (parabAt s) '' S) := by
    intro s S h
    rcases h with h | ⟨u, hu, h⟩
    · obtain ⟨v', _, _, hv', hs'⟩ := (parabAt_iv_props s).1 s le_rfl
      exact ⟨s - 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl hv'))⟩
    · obtain ⟨u', _, hlt, hu2, hs'⟩ := (parabAt_iv_props s).2.1 u hu.le
      exact ⟨u', hlt hu, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl (by linarith)))⟩
  have hp_R : ∀ (s : ℝ) {S : Set (Option ℝ)},
      ((∃ v < s, S ⊆ (ExtIv.fromInf v).set) ∨ S ⊆ (ExtIv.toInf (s + 1)).set) →
      (ExtIv.fin (s - 1) s).RStrict (sl2ActBoundary (parabAt s) '' S) := by
    intro s S h
    rcases h with ⟨v, hv, h⟩ | h
    · obtain ⟨v', hv1, hlt, _, hs'⟩ := (parabAt_iv_props s).1 v hv.le
      exact ⟨v', hv1, hlt hv,
        (image_mono h).trans (hs'.trans (hfin_mono (by linarith) le_rfl))⟩
    · obtain ⟨u', hu', _, _, hs'⟩ := (parabAt_iv_props s).2.1 (s + 1) le_rfl
      exact ⟨s - 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono hu' le_rfl))⟩
  have hq_L : ∀ (s : ℝ) {S : Set (Option ℝ)},
      ((∃ u > s, S ⊆ (ExtIv.toInf u).set) ∨ S ⊆ (ExtIv.fromInf (s - 1)).set) →
      (ExtIv.fin s (s + 1)).LStrict (sl2ActBoundary (parabAtInv s) '' S) := by
    intro s S h
    rcases h with ⟨u, hu, h⟩ | h
    · obtain ⟨u', _, hlt, hu2, hs'⟩ := (parabAt_iv_props s).2.2.1 u hu.le
      exact ⟨u', hlt hu, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl (by linarith)))⟩
    · obtain ⟨v', _, _, hv', hs'⟩ := (parabAt_iv_props s).2.2.2 (s - 1) le_rfl
      exact ⟨s + 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono le_rfl hv'))⟩
  have hq_R : ∀ (s : ℝ) {S : Set (Option ℝ)},
      (S ⊆ (ExtIv.toInf s).set ∨ ∃ v < s - 1, S ⊆ (ExtIv.fromInf v).set) →
      (ExtIv.fin s (s + 1)).RStrict (sl2ActBoundary (parabAtInv s) '' S) := by
    intro s S h
    rcases h with h | ⟨v, hv, h⟩
    · obtain ⟨u', hu', _, _, hs'⟩ := (parabAt_iv_props s).2.2.1 s le_rfl
      exact ⟨s + 1 / 2, by linarith, by linarith,
        (image_mono h).trans (hs'.trans (hfin_mono hu' le_rfl))⟩
    · obtain ⟨v', hv1, hlt, _, hs'⟩ := (parabAt_iv_props s).2.2.2 v hv.le
      exact ⟨v', by linarith, hlt hv,
        (image_mono h).trans (hs'.trans (hfin_mono (by linarith) le_rfl))⟩
  have hfin_le : ∀ {a b v : ℝ}, b ≤ v → (ExtIv.fin a b).set ⊆ (ExtIv.fromInf v).set := by
    rintro a b v hbv _ ⟨x, rfl, _, hxb⟩; exact Or.inr ⟨x, rfl, le_trans hxb hbv⟩
  have hfin_ge : ∀ {a b u : ℝ}, u ≤ a → (ExtIv.fin a b).set ⊆ (ExtIv.toInf u).set := by
    rintro a b u hua _ ⟨x, rfl, hax, _⟩; exact Or.inr ⟨x, rfl, le_trans hua hax⟩
  have hLnew := gen05_boundary_lnew
  have hRnew := gen05_boundary_rnew
  have hmap : ∀ l l', l ≠ invLit l' →
      sl2ActBoundary (litSL gen05 l) '' (iv05 l').set ⊆ (iv05 l).set := by
    intro l l' hne
    by_cases hL : l' = prevL05 l
    · have hnR : l' ≠ prevR05 l := by
        subst hL; rcases l with ⟨i, b⟩; fin_cases i <;> cases b <;>
          simp [prevL05, prevR05]
      have h := hRnew l l' hne hnR
      cases hi : iv05 l <;> rw [hi] at h
      · rcases h with ⟨v', _, h2, h3⟩;
        exact h3.trans fun _ ⟨x, hx, a1, a2⟩ => ⟨x, hx, a1, le_trans a2 h2.le⟩
      · rcases h with ⟨_, _, h2⟩; exact h2.trans fun _ ⟨x, hx, a1, _⟩ => Or.inr ⟨x, hx, a1⟩
      · rcases h with ⟨v', h1, h2⟩;
        exact h2.trans fun _ hp => hp.imp id fun ⟨x, hx, a2⟩ => ⟨x, hx, le_trans a2 h1.le⟩
    · have h := hLnew l l' hne hL
      cases hi : iv05 l <;> rw [hi] at h
      · rcases h with ⟨u', h1, _, h3⟩;
        exact h3.trans fun _ ⟨x, hx, a1, a2⟩ => ⟨x, hx, le_trans h1.le a1, a2⟩
      · rcases h with ⟨u', h1, h2⟩;
        exact h2.trans fun _ hp => hp.imp id fun ⟨x, hx, a1⟩ => ⟨x, hx, le_trans h1.le a1⟩
      · rcases h with ⟨_, _, h2⟩; exact h2.trans fun _ ⟨x, hx, _, a2⟩ => Or.inr ⟨x, hx, a2⟩
  refine ⟨hmap, hLnew, ?_, hRnew, ?_⟩
  · -- `hLpres` (8 cases, each 1 line via `hp_L` / `hq_L` / `htr`!)
    rintro ⟨i, b⟩ _ S hS
    fin_cases i <;> cases b <;>
      simp only [prevL05, litSL, gen05, parabAt_inv, htr_inv] at hS ⊢
    · rcases hS with ⟨u, hu, _, hs⟩
      simpa [iv05] using hq_L 0 (Or.inl ⟨u, hu, hs.trans (hfin_ge le_rfl)⟩)
    · rcases hS with ⟨u, hu, _, hs⟩
      simpa [iv05] using hp_L 0 (Or.inr ⟨u, by linarith, hs.trans (hfin_ge le_rfl)⟩)
    · rcases hS with ⟨u, hu, _, hs⟩
      simpa [iv05, show (2 : ℝ) + 1 = 3 by norm_num] using
        hq_L 2 (Or.inl ⟨u, hu, hs.trans (hfin_ge le_rfl)⟩)
    · rcases hS with ⟨u, hu, _, hs⟩
      simpa [iv05, show (2 : ℝ) - 1 = 1 by norm_num] using
        hp_L 2 (Or.inr ⟨u, by linarith, hs.trans (hfin_ge le_rfl)⟩)
    · rcases hS with ⟨u, hu, _, hs⟩
      simpa [iv05, show (4 : ℝ) + 1 = 5 by norm_num] using
        hq_L 4 (Or.inl ⟨u, hu, hs.trans (hfin_ge le_rfl)⟩)
    · rcases hS with ⟨u, hu, hs⟩
      simpa [iv05, show (4 : ℝ) - 1 = 3 by norm_num] using hp_L 4 (Or.inr ⟨u, by linarith, hs⟩)
    · rcases hS with ⟨u, hu, hs⟩
      refine ⟨u - 6, by linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hs hp with ⟨x, rfl, hux, hx1⟩
      exact ⟨x + -6, (htr (-6)).2 x, by linarith, by linarith⟩
    · rcases hS with ⟨u, hu, _, hs⟩
      refine ⟨u + 6, by linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hs hp with ⟨x, rfl, hux, _⟩
      exact Or.inr ⟨x + 6, (htr 6).2 x, by linarith⟩
  · -- `hRpres` (8 cases, each 1 line via `hp_R` / `hq_R` / `htr`!)
    rintro ⟨i, b⟩ _ S hS
    fin_cases i <;> cases b <;>
      simp only [prevR05, litSL, gen05, parabAt_inv, htr_inv] at hS ⊢
    · rcases hS with ⟨v, hv, hs⟩
      simpa [iv05] using hq_R 0 (Or.inr ⟨v, by linarith, hs⟩)
    · rcases hS with ⟨v, _, hv, hs⟩
      simpa [iv05] using hp_R 0 (Or.inl ⟨v, hv, hs.trans (hfin_le le_rfl)⟩)
    · rcases hS with ⟨v, _, hv, hs⟩
      simpa [iv05, show (2 : ℝ) + 1 = 3 by norm_num] using
        hq_R 2 (Or.inr ⟨v, by linarith, hs.trans (hfin_le le_rfl)⟩)
    · rcases hS with ⟨v, _, hv, hs⟩
      simpa [iv05, show (2 : ℝ) - 1 = 1 by norm_num] using
        hp_R 2 (Or.inl ⟨v, hv, hs.trans (hfin_le le_rfl)⟩)
    · rcases hS with ⟨v, _, hv, hs⟩
      simpa [iv05, show (4 : ℝ) + 1 = 5 by norm_num] using
        hq_R 4 (Or.inr ⟨v, by linarith, hs.trans (hfin_le le_rfl)⟩)
    · rcases hS with ⟨v, _, hv, hs⟩
      simpa [iv05, show (4 : ℝ) - 1 = 3 by norm_num] using
        hp_R 4 (Or.inl ⟨v, hv, hs.trans (hfin_le le_rfl)⟩)
    · rcases hS with ⟨v, _, hv, hs⟩
      refine ⟨v - 6, by linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hs hp with ⟨x, rfl, _, hxv⟩
      exact Or.inr ⟨x + -6, (htr (-6)).2 x, by linarith⟩
    · rcases hS with ⟨v, hv, hs⟩
      refine ⟨v + 6, by linarith, ?_⟩
      rintro _ ⟨p, hp, rfl⟩; rcases hs hp with ⟨x, rfl, h5x, hxv⟩
      exact ⟨x + 6, (htr 6).2 x, by linarith, by linarith⟩

private lemma four_cycle_wordSL_conj {α : Type*} [DecidableEq α] (gen : α → SL2R)
    (prev : α × Bool → α × Bool) (c0 : α × Bool)
    (hcov : ∀ x : α × Bool, x = c0 ∨ x = prev c0 ∨ x = prev^[2] c0 ∨ x = prev^[3] c0)
    (hper : ∀ x : α × Bool, prev^[4] x = x)
    (hdist : c0 ≠ prev c0 ∧ c0 ≠ prev^[2] c0 ∧ c0 ≠ prev^[3] c0)
    {x : α × Bool} {ys : List (α × Bool)} (hall : AllStep prev (x :: ys) x) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : List (α × Bool),
      mkPSL (wordSL gen w) * mkPSL (wordSL gen (x :: ys)) * (mkPSL (wordSL gen w))⁻¹ =
        (mkPSL (wordSL gen [c0, prev c0, prev^[2] c0, prev^[3] c0])) ^ k := by
  obtain ⟨hlist, hlast⟩ := allStep_eq_iterate prev ys x x hall
  set n := ys.length + 1
  have hiter_mod : ∀ m, prev^[m] x = prev^[m % 4] x := fun m => by
    have hmul : ∀ q, prev^[4 * q] x = x := fun q => by
      induction q with
      | zero => rfl
      | succ d ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [← Nat.div_add_mod m 4, add_comm, Function.iterate_add_apply, hmul]
  have hmod0 : n % 4 = 0 := by
    have heq : x = prev^[n % 4] x := hlast.trans (hiter_mod n)
    have hne : ∀ r ∈ ({1, 2, 3} : Set ℕ), x ≠ prev^[r] x := by
      intro r hr
      have hshift : ∀ t : ℕ, prev^[t] c0 = prev^[r] (prev^[t] c0) → c0 = prev^[r] c0 := by
        intro t ht
        have := congr_arg (prev^[4 - t % 4]) ht
        simp only [← Function.iterate_add_apply] at this
        have h1 : 4 - t % 4 + t = 4 * (t / 4 + 1) := by omega
        have h2 : 4 - t % 4 + (r + t) = r + 4 * (t / 4 + 1) := by omega
        have hmul : ∀ (q : ℕ) (z : α × Bool), prev^[4 * q] z = z := fun q z => by
          induction q with
          | zero => rfl
          | succ d ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hper, ih]
        rw [h1, hmul, h2, Function.iterate_add_apply, hmul] at this; exact this
      rcases hcov x with rfl | rfl | rfl | rfl
      · rcases hr with rfl | rfl | rfl
        · exact hdist.1
        · exact hdist.2.1
        · exact hdist.2.2
      · intro h; have h0 := hshift 1 h
        rcases hr with rfl | rfl | rfl
        · exact hdist.1 h0
        · exact hdist.2.1 h0
        · exact hdist.2.2 h0
      · intro h; have h0 := hshift 2 h
        rcases hr with rfl | rfl | rfl
        · exact hdist.1 h0
        · exact hdist.2.1 h0
        · exact hdist.2.2 h0
      · intro h; have h0 := hshift 3 h
        rcases hr with rfl | rfl | rfl
        · exact hdist.1 h0
        · exact hdist.2.1 h0
        · exact hdist.2.2 h0
    have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
    · exact h
    · exact (hne 1 (by simp) (h ▸ heq)).elim
    · exact (hne 2 (by simp) (h ▸ heq)).elim
    · exact (hne 3 (by simp) (h ▸ heq)).elim
  let k : ℕ := n / 4
  have hn : n = 4 * k := by omega
  have hk : 0 < k := by omega
  have hwapp : ∀ X Y : List (α × Bool), wordSL gen (X ++ Y) = wordSL gen X * wordSL gen Y := by
    intro X Y; induction X with
    | nil => simp [wordSL]
    | cons c cs ih => simp [wordSL, ih, mul_assoc]
  have hpow : wordSL gen ((List.range (4 * k)).map (fun i => prev^[i] x)) =
      (wordSL gen [x, prev x, prev^[2] x, prev^[3] x]) ^ k := by
    induction k with
    | zero => simp [wordSL]
    | succ d ih =>
      rw [Nat.mul_succ, List.range_add, List.map_append, hwapp, ih, pow_succ]
      congr 1
      have h4 : List.range 4 = [0, 1, 2, 3] := rfl
      have hsh : ∀ r, prev^[4 * d + r] x = prev^[r] x := fun r => by
        rw [hiter_mod, show (4 * d + r) % 4 = r % 4 by omega, ← hiter_mod]
      have h0 : prev^[4 * d] x = x := by simpa using hsh 0
      simp [h4, hsh, h0]
  have hrot : ∀ (z : α × Bool),
      ∃ u : List (α × Bool),
        mkPSL (wordSL gen u) * mkPSL (wordSL gen [prev z, prev^[2] z, prev^[3] z, prev^[4] z]) *
          (mkPSL (wordSL gen u))⁻¹ =
        mkPSL (wordSL gen [z, prev z, prev^[2] z, prev^[3] z]) := fun z => by
    refine ⟨[z], ?_⟩
    rw [hper z]
    simp only [wordSL, mul_one, map_mul]
    group
  have hconj1 : ∃ w : List (α × Bool),
      mkPSL (wordSL gen w) * mkPSL (wordSL gen [x, prev x, prev^[2] x, prev^[3] x]) *
        (mkPSL (wordSL gen w))⁻¹ =
      mkPSL (wordSL gen [c0, prev c0, prev^[2] c0, prev^[3] c0]) := by
    have hstep : ∀ z, (∃ w, mkPSL (wordSL gen w) *
        mkPSL (wordSL gen [z, prev z, prev^[2] z, prev^[3] z]) * (mkPSL (wordSL gen w))⁻¹ =
        mkPSL (wordSL gen [c0, prev c0, prev^[2] c0, prev^[3] c0])) →
      ∃ w, mkPSL (wordSL gen w) *
        mkPSL (wordSL gen [prev z, prev (prev z), prev^[2] (prev z), prev^[3] (prev z)]) *
        (mkPSL (wordSL gen w))⁻¹ =
        mkPSL (wordSL gen [c0, prev c0, prev^[2] c0, prev^[3] c0]) := by
      intro z ⟨w1, hw1⟩
      obtain ⟨u, hu⟩ := hrot z
      refine ⟨w1 ++ u, ?_⟩
      have hrew : [prev z, prev (prev z), prev^[2] (prev z), prev^[3] (prev z)] =
          [prev z, prev^[2] z, prev^[3] z, prev^[4] z] := by
        simp [Function.iterate_succ_apply]
      rw [hrew, hwapp, map_mul, mul_inv_rev, ← hw1, ← hu]; group
    have h0 : ∃ w, mkPSL (wordSL gen w) *
        mkPSL (wordSL gen [c0, prev c0, prev^[2] c0, prev^[3] c0]) * (mkPSL (wordSL gen w))⁻¹ =
        mkPSL (wordSL gen [c0, prev c0, prev^[2] c0, prev^[3] c0]) :=
      ⟨[], by simp [wordSL]⟩
    rcases hcov x with rfl | rfl | rfl | rfl
    · exact h0
    · exact hstep c0 h0
    · exact hstep (prev c0) (hstep c0 h0)
    · exact hstep (prev^[2] c0) (hstep (prev c0) (hstep c0 h0))
  obtain ⟨w, hw⟩ := hconj1
  refine ⟨k, hk, w, ?_⟩
  rw [hlist, hn, hpow, map_pow, ← hw]
  exact map_pow (MulEquiv.toMonoidHom (MulAut.conj (mkPSL (wordSL gen w)))) _ k

/-- Helper: map a 1-cycle `prev x = x` under `AllStep prev (x :: ys) x` to `(litSL gen x)^k`! -/
private lemma one_cycle_wordSL_pow {α : Type*} (gen : α → SL2R)
    (prev : α × Bool → α × Bool) {x : α × Bool} (hfix : prev x = x)
    {ys : List (α × Bool)} (hall : AllStep prev (x :: ys) x) :
    ∃ k : ℕ, 0 < k ∧ wordSL gen (x :: ys) = (litSL gen x) ^ k := by
  obtain ⟨hlist, _⟩ := allStep_eq_iterate prev ys x x hall
  have hit : ∀ i, prev^[i] x = x := fun i => by
    induction i with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨ys.length + 1, Nat.succ_pos _, ?_⟩
  rw [hlist]
  have hpow : ∀ n, wordSL gen ((List.range n).map (fun i => prev^[i] x)) = (litSL gen x) ^ n := by
    intro n; induction n with
    | zero => simp [wordSL]
    | succ d ih =>
      rw [List.range_succ, List.map_append]
      have hwapp : ∀ X Y, wordSL gen (X ++ Y) = wordSL gen X * wordSL gen Y := fun X Y => by
        induction X with
        | nil => simp [wordSL]
        | cons c cs ihc => simp [wordSL, ihc, mul_assoc]
      rw [hwapp, ih]; simp [wordSL, hit, pow_succ]
  exact hpow (ys.length + 1)

/-- Explicit marked Fuchsian group `ρ₁ : MarkedFuchsian 1 1` at `a ∈ (3/2, 2)` with
`parabolicFixedPoints ρ₁.1.range = orbitS a ha`! -/
private lemma marked11_witness {a : ℝ} (ha3 : 3 / 2 < a) (ha2 : a < 2) :
    let ha : 0 < a := by linarith
    ∃ ρ₁ : MarkedFuchsian 1 1, parabolicFixedPoints ρ₁.1.range = orbitS a ha := by
  have ha : 0 < a := by linarith
  let φ : FreeGroup (Fin 2) →* PSL2R := FreeGroup.lift (fun i => mkPSL (gen11 a ha i))
  let ρ : SurfaceGroup 1 1 →* PSL2R := φ.comp surf11ToFree2
  have hrange : ρ.range = φ.range := by
    ext g; simp only [ρ, MonoidHom.mem_range, MonoidHom.comp_apply]
    exact ⟨fun ⟨s, hs⟩ => ⟨surf11ToFree2 s, hs⟩,
      fun ⟨w, hw⟩ => ⟨free2ToSurf11 w, by rw [surf11_free2_leftInv, hw]⟩⟩
  let D := fordStrip 0 2
  have hDopen : IsOpen D := isOpen_fordStrip 0 2
  have hDne : D.Nonempty := ⟨⟨(1 : ℂ) + Complex.I, by simp⟩, by
    refine ⟨by simp, by simp, fun k => ?_⟩
    fin_cases k <;> simp <;> norm_num⟩
  obtain ⟨hDU, hDmap, hUmap⟩ := gen11_pingpong a ha sl2_smul_re_im
  obtain ⟨hφ_inj, hdisj, hF, hTF⟩ := pingpong_free_props sl2_neg_smul mkPSL_eq_iff
    (fun hU ⟨_, hz₀⟩ hd =>
      isFuchsian_of_disjoint_open hU hz₀ hd (fun A h => (mkPSL_eq_one_iff A).mp h))
    toWord_isRedWord
    (fun g w => by
      rw [← lift_eq_wordSL g w]
      exact FreeGroup.induction_on w (by simp) (fun _ => by simp)
        (fun _ ih => by simp [ih]) (fun _ _ h1 h2 => by simp [h1, h2]))
    (fun g D' U' h1 h2 => pingpong_word g D' U' h1 (fun l l' z h => h2 l l' h z))
    (gen11 a ha) D hDopen hDne U11
    hDU hDmap hUmap
  have hρ_inj : Function.Injective ρ := hφ_inj.comp surf11_free2_rightInv.injective
  let L : ℝ := 2 * (a + 2)
  have hL : 0 < L := by dsimp [L]; linarith
  have hcusp_eq : ρ (cuspGen 1 1 0) = mkPSL (transSL L) := by
    change φ (surf11ToFree2 (PresentedGroup.of (Sum.inr 0))) = mkPSL (transSL L)
    simp only [surf11ToFree2, PresentedGroup.toGroup.of, φ, map_mul, map_inv,
      FreeGroup.lift_apply_of]
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, gen11_comm, mkPSL_eq_iff]
    right; rfl
  have hcusp_par : ∀ j : Fin 1, IsParabolic (ρ (cuspGen 1 1 j)) := fun j => by
    rw [Subsingleton.elim j 0, hcusp_eq]; exact isParabolic_transSL hL.ne'
  have hTL_mem : mkPSL (transSL L) ∈ φ.range := hrange ▸ hcusp_eq ▸ ⟨cuspGen 1 1 0, rfl⟩
  have hTmL_mem : mkPSL (transSL (-L)) ∈ φ.range := by
    have : transSL (-L) = (transSL L)⁻¹ := by
      rw [← zpow_neg_one, transSL_zpow]; simp
    rw [this, map_inv]; exact φ.range.inv_mem hTL_mem
  -- No extra cusps via `gen11_boundary_table` + `extIv_chain_map`!
  have honly : ∀ γ ∈ ρ.range, IsParabolic γ →
      ∃ j : Fin 1, ∃ m : ℤ, m ≠ 0 ∧ ∃ h ∈ ρ.range, h * γ * h⁻¹ = ρ (cuspGen 1 1 j) ^ m := by
    rw [hrange]
    rintro _ ⟨u, rfl⟩ hpar
    have hu : u ≠ 1 := fun h => hpar.1 (by simp [h])
    obtain ⟨W, g, hcyc, hconj_u⟩ := exists_cycRed_conj hu
    cases hW : W with
    | nil => exact (hcyc.1 hW).elim
    | cons x ys =>
      rw [hW] at hcyc hconj_u
      have hchain : IsRedChain (x :: ys) x := isCycRed_to_redChain hcyc
      obtain ⟨hmap, hLnew, hLpres, hRnew, hRpres⟩ := gen11_boundary_table ha
      have hparW : IsParabolic (mkPSL (wordSL (gen11 a ha) (x :: ys))) := by
        have hmk : ∀ X : List (Fin 2 × Bool),
            φ (FreeGroup.mk X) = mkPSL (wordSL (gen11 a ha) X) := fun X => by
          induction X with
          | nil => change φ 1 = _; simp [wordSL]
          | cons l ls ih =>
            have : FreeGroup.mk (l :: ls) = FreeGroup.mk [l] * FreeGroup.mk ls :=
              (@FreeGroup.mul_mk _ [l] ls).symm
            rw [this, map_mul, ih, wordSL, map_mul]; congr 1
            rcases l with ⟨i, (_ | _)⟩
            · change φ (FreeGroup.of i)⁻¹ = _; simp [φ, litSL, map_inv]
            · change φ (FreeGroup.of i) = _; simp [φ, litSL]
        have heq : φ g * φ u * (φ g)⁻¹ = mkPSL (wordSL (gen11 a ha) (x :: ys)) := by
          rw [← map_inv, ← map_mul, ← map_mul, hconj_u, hmk]
        exact heq ▸ isParabolic_conj hpar (φ g)
      have hmk : ∀ X : List (Fin 2 × Bool),
          φ (FreeGroup.mk X) = mkPSL (wordSL (gen11 a ha) X) := fun X => by
        induction X with
        | nil => change φ 1 = _; simp [wordSL]
        | cons l ls ih =>
          rw [show FreeGroup.mk (l :: ls) = FreeGroup.mk [l] * FreeGroup.mk ls from
            (@FreeGroup.mul_mk _ [l] ls).symm, map_mul, ih, wordSL, map_mul]; congr 1
          rcases l with ⟨i, (_ | _)⟩
          · change φ (FreeGroup.of i)⁻¹ = _; simp [φ, litSL, map_inv]
          · change φ (FreeGroup.of i) = _; simp [φ, litSL]
      have hW_eq : mkPSL (wordSL (gen11 a ha) (x :: ys)) = φ g * φ u * (φ g)⁻¹ := by
        rw [← hmk, ← hconj_u, map_mul, map_mul, map_inv]
      have htrW : |Matrix.trace ((wordSL (gen11 a ha) (x :: ys) : SL2R) :
          Matrix (Fin 2) (Fin 2) ℝ)| = 2 := by
        rcases hparW with ⟨_, A, hA, htr⟩
        rcases (mkPSL_eq_iff _ _).mp hA with rfl | rfl
        · exact htr
        · simpa [Matrix.trace_neg] using htr
      have hor : AllStep prevL11 (x :: ys) x ∨ AllStep prevR11 (x :: ys) x := by
        by_contra hneither; push Not at hneither
        have hLs := (extIv_chain_map (gen11 a ha) sl2ActBoundary_one sl2ActBoundary_mul
          iv11 prevL11 hmap hLnew hLpres x ys x hchain).2 hneither.1
        have hRs := (extIv_chain_map_R (gen11 a ha) sl2ActBoundary_one sl2ActBoundary_mul
          iv11 prevR11 hmap hRnew hRpres x ys x hchain).2 hneither.2
        have hfin : match iv11 x with | .fin u v => u < v | _ => True := by
          rcases x with ⟨i, b⟩; fin_cases i <;> cases b <;> simp [iv11]
        obtain ⟨u, v, u', v', hu', huv', hv', hsub⟩ :=
          extIv_both_strict_sub_Icc (iv11 x) hfin hLs hRs
        refine trace_abs_ne_two_of_sub_Icc (wordSL (gen11 a ha) (x :: ys)) hu' huv' hv'
          (fun t ht => ?_) htrW
        obtain ⟨_, y, hy, hact⟩ := hsub t ht
        dsimp only [sl2ActBoundary] at hact
        split_ifs at hact with hd
        exact ⟨hd, (Option.some.inj hact).symm ▸ hy⟩
      have hw_mem : ∀ w, mkPSL (wordSL (gen11 a ha) w) ∈ φ.range := fun w =>
        ⟨FreeGroup.mk w, hmk w⟩
      rcases hor with hLall | hRall
      · obtain ⟨k, hk, w, hwc⟩ := four_cycle_wordSL_conj (gen11 a ha) prevL11 (0, true)
          (fun ⟨i, b⟩ => by fin_cases i <;> cases b <;> simp [prevL11])
          (fun ⟨i, b⟩ => by fin_cases i <;> cases b <;> rfl)
          (by simp [prevL11]) hLall
        have hbase : mkPSL (wordSL (gen11 a ha)
            [(0, true), prevL11 (0, true), prevL11^[2] (0, true), prevL11^[3] (0, true)]) =
            (ρ (cuspGen 1 1 0))⁻¹ := by
          rw [hcusp_eq]
          have hinv : mkPSL (wordSL (gen11 a ha)
              [(1, true), (0, true), (1, false), (0, false)]) = mkPSL (transSL L) := by
            simp only [wordSL, litSL, ↓reduceIte, Bool.false_eq_true, mul_one]
            rw [show gen11 a ha 1 * (gen11 a ha 0 * ((gen11 a ha 1)⁻¹ * (gen11 a ha 0)⁻¹)) =
              gen11 a ha 1 * gen11 a ha 0 * (gen11 a ha 1)⁻¹ * (gen11 a ha 0)⁻¹ by group,
              gen11_comm, mkPSL_eq_iff]; right; rfl
          rw [← hinv]; apply eq_inv_of_mul_eq_one_left
          simp only [prevL11, Function.iterate_succ_apply', Function.iterate_zero_apply,
            wordSL, litSL, ↓reduceIte, Bool.false_eq_true, mul_one, map_mul, map_inv]
          group
        refine ⟨0, -(k : ℤ), by omega, mkPSL (wordSL (gen11 a ha) w) * φ g,
          φ.range.mul_mem (hw_mem w) ⟨g, rfl⟩, ?_⟩
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← hbase, ← hwc, hW_eq]; group
      · obtain ⟨k, hk, w, hwc⟩ := four_cycle_wordSL_conj (gen11 a ha) prevR11 (1, true)
          (fun ⟨i, b⟩ => by fin_cases i <;> cases b <;> simp [prevR11])
          (fun ⟨i, b⟩ => by fin_cases i <;> cases b <;> rfl)
          (by simp [prevR11]) hRall
        have hbase : mkPSL (wordSL (gen11 a ha)
            [(1, true), prevR11 (1, true), prevR11^[2] (1, true), prevR11^[3] (1, true)]) =
            ρ (cuspGen 1 1 0) := by
          rw [hcusp_eq]
          simp only [prevR11, Function.iterate_succ_apply', Function.iterate_zero_apply,
            wordSL, litSL, ↓reduceIte, Bool.false_eq_true, mul_one]
          rw [show gen11 a ha 1 * (gen11 a ha 0 * ((gen11 a ha 1)⁻¹ * (gen11 a ha 0)⁻¹)) =
            gen11 a ha 1 * gen11 a ha 0 * (gen11 a ha 1)⁻¹ * (gen11 a ha 0)⁻¹ by group,
            gen11_comm, mkPSL_eq_iff]; right; rfl
        refine ⟨0, (k : ℤ), by omega, mkPSL (wordSL (gen11 a ha) w) * φ g,
          φ.range.mul_mem (hw_mem w) ⟨g, rfl⟩, ?_⟩
        rw [zpow_natCast, ← hbase, ← hwc, hW_eq]; group
  -- Covering of `ℍ` by `closure (pslImageH γ D)`:
  have hcov : ∀ z : UpperHalfPlane, ∃ γ ∈ φ.range, z ∈ closure (pslImageH γ D) := by
    intro z
    obtain ⟨M, hM, hw1, hw2, hmax⟩ := exists_ford_max hF hL (div_pos one_pos hL) hTL_mem
      (fun A hA hc => shimizu_bound hF hL hTmL_mem hA hc) z 1
    have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hcirc : ∀ (G : SL2R) (c₀ : ℝ), mkPSL G ∈ φ.range →
        |(G : Matrix (Fin 2) (Fin 2) ℝ) 1 0| = 1 / Real.sqrt a →
        (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -c₀ →
        a ≤ (((M • z : UpperHalfPlane) : ℂ).re - c₀) ^ 2 +
          ((M • z : UpperHalfPlane) : ℂ).im ^ 2 := by
      intro G c₀ hG hc hd
      have hc0 : (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := fun h => by
        rw [h, abs_zero] at hc; exact (one_div_ne_zero hs) hc.symm
      have hf := ford_circle_ge (fun B u => (sl2_smul_re_im B u).2) hM hmax G hG hc0
      have h1 : 1 / ((G : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 = a := by
        rw [← sq_abs, hc]; field_simp; exact hs2
      rw [h1, hd, ← sub_eq_add_neg] at hf; exact hf
    have hg0 : mkPSL (gen11 a ha 0) ∈ φ.range := ⟨FreeGroup.of 0, by simp [φ]⟩
    have hg1 : mkPSL (gen11 a ha 1) ∈ φ.range := ⟨FreeGroup.of 1, by simp [φ]⟩
    have hc1 : a ≤ (((M • z : UpperHalfPlane) : ℂ).re - 2) ^ 2 +
        ((M • z : UpperHalfPlane) : ℂ).im ^ 2 :=
      hcirc (gen11 a ha 0) 2 hg0
        (abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr ha)))
        (by change (-2 / Real.sqrt a) / (1 / Real.sqrt a) = -2; field_simp)
    have hc2 : a ≤ (((M • z : UpperHalfPlane) : ℂ).re - (a + 2)) ^ 2 +
        ((M • z : UpperHalfPlane) : ℂ).im ^ 2 :=
      hcirc (gen11 a ha 1)⁻¹ (a + 2) (by rw [map_inv]; exact φ.range.inv_mem hg1)
        (by rw [gen11_inv1]; exact abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr ha)))
        (by rw [gen11_inv1]
            change (-(a + 2) / Real.sqrt a) / (1 / Real.sqrt a) = -(a + 2); field_simp)
    have hc3 : a ≤ (((M • z : UpperHalfPlane) : ℂ).re - (a + 4)) ^ 2 +
        ((M • z : UpperHalfPlane) : ℂ).im ^ 2 := by
      have hmem : mkPSL ((gen11 a ha 0)⁻¹ * transSL (-L)) ∈ φ.range := by
        rw [map_mul, map_inv]; exact φ.range.mul_mem (φ.range.inv_mem hg0) hTmL_mem
      have hc_val : (((gen11 a ha 0)⁻¹ * transSL (-L) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
          -1 / Real.sqrt a := by
        rw [gen11_inv0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [transSL, mkSL2]
      have hd_val : (((gen11 a ha 0)⁻¹ * transSL (-L) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          (a + 4) / Real.sqrt a := by
        rw [gen11_inv0, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [transSL, mkSL2, L]; field_simp; linarith
      refine hcirc _ (a + 4) hmem ?_ ?_
      · rw [hc_val, show -1 / Real.sqrt a = -(1 / Real.sqrt a) by ring, abs_neg,
          abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr ha))]
      · rw [hc_val, hd_val]; field_simp
    have hc4 : a ≤ (((M • z : UpperHalfPlane) : ℂ).re - (2 * a + 4)) ^ 2 +
        ((M • z : UpperHalfPlane) : ℂ).im ^ 2 := by
      have hmem : mkPSL (gen11 a ha 1 * transSL (-L)) ∈ φ.range := by
        rw [map_mul]; exact φ.range.mul_mem hg1 hTmL_mem
      have hc_val : ((gen11 a ha 1 * transSL (-L) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
          -1 / Real.sqrt a := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [gen11, transSL, mkSL2]
      have hd_val : ((gen11 a ha 1 * transSL (-L) : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          (2 * a + 4) / Real.sqrt a := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [gen11, transSL, mkSL2, L]; ring
      refine hcirc _ (2 * a + 4) hmem ?_ ?_
      · rw [hc_val, show -1 / Real.sqrt a = -(1 / Real.sqrt a) by ring, abs_neg,
          abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr ha))]
      · rw [hc_val, hd_val]; field_simp
    obtain ⟨S, hS_set, hb1, hb2, hb3, hb4⟩ :=
      gen11_ford_cover ha3 ha2 sl2_smul_re_im (M • z) hw1 hw2 hc1 hc2 hc3 hc4
    have hS_mem : mkPSL S ∈ φ.range := by
      rcases hS_set with rfl | rfl | rfl | rfl | rfl
      · rw [map_one]; exact φ.range.one_mem
      · rw [map_inv]; exact φ.range.inv_mem hg1
      · rw [map_mul, map_inv, map_inv]
        exact φ.range.mul_mem (φ.range.inv_mem hg0) (φ.range.inv_mem hg1)
      · rw [map_mul, map_inv]; exact φ.range.mul_mem (φ.range.inv_mem hg0) hTmL_mem
      · exact hTmL_mem
    have hin : (S * M) • z ∈ closure D := by
      rw [mul_smul]
      refine fordStrip_closed_sub_closure 0 (by omega) hb1 (by simpa using hb2) fun k => ?_
      fin_cases k
      · convert hb3 using 2; norm_num
      · convert hb4 using 2; norm_num
    refine ⟨mkPSL (S * M)⁻¹, by
      rw [map_inv, map_mul]; exact φ.range.inv_mem (φ.range.mul_mem hS_mem hM),
      mem_closure_pslImageH sl2_smul_coe (S * M) hin⟩
  have hcovol : HasHyperbolicCovolume ρ.range
      (2 * Real.pi * (2 * ((1 : ℕ) : ℝ) - 2 + ((1 : ℕ) : ℝ))) := by
    rw [hrange]
    refine ⟨D, hDopen, fordStrip_frontier_null 0 2 volume_re_eq_zero volume_im_eq_zero
      volume_circle_zero, hdisj, hcov, ?_⟩
    rw [fordStrip_area 0 2 isOpen_semiStrip lintegral_semiStrip volume_re_eq_zero]
    congr 1; push_cast; ring
  let ρ₁ : MarkedFuchsian 1 1 := ⟨ρ, hρ_inj, hrange ▸ hF, hrange ▸ hTF, hcusp_par, honly, hcovol⟩
  refine ⟨ρ₁, ?_⟩
  -- Finally prove `parabolicFixedPoints ρ.range = orbitS a ha`!
  have hg0_word : mkPSL (gen11 a ha 0) = mkPSL (wordE a ha [0, 1]) := by
    congr 1; apply Subtype.ext; ext i j
    simp only [wordE, mul_one, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [gen11, invE, mkSL2]; ring
  have hg1_word : mkPSL (gen11 a ha 1) = mkPSL (wordE a ha [2, 1]) := by
    have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    congr 1; apply Subtype.ext; ext i j
    simp only [wordE, mul_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [gen11, invE, mkSL2] <;> field_simp <;> linarith
  have hrange_sub_delta : ∀ γ ∈ φ.range, ∃ w : List (Fin 3), mkPSL (wordE a ha w) = γ := by
    rintro _ ⟨u, rfl⟩
    exact FreeGroup.induction_on u ⟨[], map_one mkPSL⟩
      (fun i => by
        fin_cases i
        · exact ⟨[0, 1], by simpa [φ] using hg0_word.symm⟩
        · exact ⟨[2, 1], by simpa [φ] using hg1_word.symm⟩)
      (fun _ ⟨w, hw⟩ =>
        ⟨w.reverse, by rw [mkPSL_wordE_reverse a ha mkPSL_eq_iff, hw, map_inv]⟩)
      (fun x y ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ ++ w₂, by rw [mkPSL_wordE_append, h₁, h₂, map_mul]⟩)
  have hnorm_E1 : ∀ γ ∈ φ.range,
      mkPSL (invE a ha 1) * γ * (mkPSL (invE a ha 1))⁻¹ ∈ φ.range := by
    have he1_sq : mkPSL (invE a ha 1) * mkPSL (invE a ha 1) = 1 :=
      mkPSL_invE_sq a ha 1 mkPSL_eq_iff
    have he1_inv : (mkPSL (invE a ha 1))⁻¹ = mkPSL (invE a ha 1) :=
      (eq_inv_of_mul_eq_one_left he1_sq).symm
    have hstep : ∀ j : Fin 3,
        mkPSL (invE a ha 1) * mkPSL (wordE a ha [j, 1]) * (mkPSL (invE a ha 1))⁻¹ =
          (mkPSL (wordE a ha [j, 1]))⁻¹ := fun j => by
      have hj : (mkPSL (invE a ha j))⁻¹ = mkPSL (invE a ha j) :=
        (eq_inv_of_mul_eq_one_left (mkPSL_invE_sq a ha j mkPSL_eq_iff)).symm
      simp only [wordE, mul_one, map_mul, mul_inv_rev, he1_inv, hj]
      rw [mul_assoc, mul_assoc (mkPSL (invE a ha j)), he1_sq, mul_one]
    let c1 : PSL2R →* PSL2R := MulEquiv.toMonoidHom (MulAut.conj (mkPSL (invE a ha 1)))
    rintro _ ⟨u, rfl⟩
    change (c1.comp φ) u ∈ φ.range
    exact FreeGroup.induction_on u (by rw [map_one]; exact φ.range.one_mem)
      (fun i => by
        fin_cases i
        · have hc : (c1.comp φ) (FreeGroup.of 0) =
              mkPSL (invE a ha 1) * mkPSL (gen11 a ha 0) *
                (mkPSL (invE a ha 1))⁻¹ := by simp [c1, φ]
          change (c1.comp φ) (FreeGroup.of 0) ∈ φ.range
          rw [hc]
          rw [hg0_word, hstep 0, ← hg0_word]; exact φ.range.inv_mem ⟨FreeGroup.of 0, by simp [φ]⟩
        · have hc : (c1.comp φ) (FreeGroup.of 1) =
              mkPSL (invE a ha 1) * mkPSL (gen11 a ha 1) *
                (mkPSL (invE a ha 1))⁻¹ := by simp [c1, φ]
          change (c1.comp φ) (FreeGroup.of 1) ∈ φ.range
          rw [hc]
          rw [hg1_word, hstep 2, ← hg1_word]; exact φ.range.inv_mem ⟨FreeGroup.of 1, by simp [φ]⟩)
      (fun x hx => by rw [map_inv]; exact φ.range.inv_mem hx)
      (fun x y hx hy => by rw [map_mul]; exact φ.range.mul_mem hx hy)
  have hnorm_all : ∀ (w : List (Fin 3)) {γ}, γ ∈ φ.range →
      mkPSL (wordE a ha w) * γ * (mkPSL (wordE a ha w))⁻¹ ∈ φ.range := by
    have hnorm_i : ∀ (i : Fin 3) {γ}, γ ∈ φ.range →
        mkPSL (invE a ha i) * γ * (mkPSL (invE a ha i))⁻¹ ∈ φ.range := by
      intro i γ hγ; fin_cases i
      · have he0 : mkPSL (invE a ha 0) = mkPSL (gen11 a ha 0) * mkPSL (invE a ha 1) := by
          rw [hg0_word]; simp only [wordE, mul_one, map_mul, mul_assoc,
            mkPSL_invE_sq a ha 1 mkPSL_eq_iff, mul_one]
        have h1 := hnorm_E1 γ hγ
        have hg0 : mkPSL (gen11 a ha 0) ∈ φ.range := ⟨FreeGroup.of 0, by simp [φ]⟩
        have := φ.range.mul_mem (φ.range.mul_mem hg0 h1) (φ.range.inv_mem hg0)
        change mkPSL (invE a ha 0) * γ * (mkPSL (invE a ha 0))⁻¹ ∈ φ.range
        rw [he0]; convert this using 1; group
      · exact hnorm_E1 γ hγ
      · have he2 : mkPSL (invE a ha 2) = mkPSL (gen11 a ha 1) * mkPSL (invE a ha 1) := by
          rw [hg1_word]; simp only [wordE, mul_one, map_mul, mul_assoc,
            mkPSL_invE_sq a ha 1 mkPSL_eq_iff, mul_one]
        have h1 := hnorm_E1 γ hγ
        have hg1 : mkPSL (gen11 a ha 1) ∈ φ.range := ⟨FreeGroup.of 1, by simp [φ]⟩
        have := φ.range.mul_mem (φ.range.mul_mem hg1 h1) (φ.range.inv_mem hg1)
        change mkPSL (invE a ha 2) * γ * (mkPSL (invE a ha 2))⁻¹ ∈ φ.range
        rw [he2]; convert this using 1; group
    intro w; induction w with
    | nil => intro γ hγ; simpa [wordE] using hγ
    | cons i ws ih =>
      intro γ hγ; simp only [wordE, map_mul, mul_inv_rev]
      have := hnorm_i i (ih hγ); convert this using 1; group
  ext p; constructor
  · rintro ⟨q, hq, hpar, A, hA, hfix⟩
    obtain ⟨j, m, hm, h, hh, hconj⟩ := honly q hq hpar
    rw [Subsingleton.elim j 0, hcusp_eq] at hconj
    rw [hrange] at hh
    obtain ⟨w, hw⟩ := hrange_sub_delta h hh
    have hfix_none : sl2ActBoundary (wordE a ha w) p = none := by
      have hcm : sl2ActBoundary (transSL ((m : ℝ) * L)) (sl2ActBoundary (wordE a ha w) p) =
          sl2ActBoundary (wordE a ha w) p := by
        rw [← transSL_zpow, ← sl2ActBoundary_mul]
        have heq : mkPSL ((transSL L) ^ m * wordE a ha w) = mkPSL (wordE a ha w * A) := by
          rw [map_mul, map_zpow, hw, ← hconj, map_mul, hw, hA]; group
        rw [sl2ActBoundary_eq_of_mkPSL heq, sl2ActBoundary_mul, hfix]
      cases hp : sl2ActBoundary (wordE a ha w) p with
      | none => rfl
      | some y =>
        rw [hp] at hcm
        simp [sl2ActBoundary, transSL, mkSL2, hm, hL.ne'] at hcm
    refine ⟨w.reverse, ?_⟩
    rw [← hfix_none, ← sl2ActBoundary_mul]
    have h1 : mkPSL (wordE a ha w.reverse * wordE a ha w) = mkPSL 1 := by
      rw [map_mul, mkPSL_wordE_reverse a ha mkPSL_eq_iff, inv_mul_cancel, map_one]
    rw [sl2ActBoundary_eq_of_mkPSL h1, sl2ActBoundary_one]
  · rintro ⟨w, rfl⟩
    let Q : SL2R := wordE a ha w * transSL L * (wordE a ha w)⁻¹
    have hQ_mem : mkPSL Q ∈ ρ.range := by
      rw [hrange]; dsimp [Q]; rw [map_mul, map_mul, map_inv]; exact hnorm_all w hTL_mem
    have hQ_par : IsParabolic (mkPSL Q) := by
      dsimp [Q]; rw [map_mul, map_mul, map_inv]
      exact isParabolic_conj (isParabolic_transSL hL.ne') _
    refine ⟨mkPSL Q, hQ_mem, hQ_par, Q, rfl, ?_⟩
    dsimp [Q]
    rw [sl2ActBoundary_mul, sl2ActBoundary_mul, ← sl2ActBoundary_mul (wordE a ha w)⁻¹,
      inv_mul_cancel, sl2ActBoundary_one]
    have : sl2ActBoundary (transSL L) none = none := by simp [sl2ActBoundary, transSL, mkSL2]
    rw [this]

/-- Explicit non-vacuity witness `ρ₂ : MarkedFuchsian 0 5` in `PSL(2, ℤ)`! -/
private lemma marked05_witness : Nonempty (MarkedFuchsian 0 5) := by
  let φ : FreeGroup (Fin 4) →* PSL2R := FreeGroup.lift (fun i => mkPSL (gen05 i))
  let ρ : SurfaceGroup 0 5 →* PSL2R := φ.comp surf05ToFree4
  have hrange : ρ.range = φ.range := by
    ext g; simp only [ρ, MonoidHom.mem_range, MonoidHom.comp_apply]
    exact ⟨fun ⟨s, hs⟩ => ⟨surf05ToFree4 s, hs⟩,
      fun ⟨w, hw⟩ => ⟨free4ToSurf05 w, by rw [surf05_free4_leftInv, hw]⟩⟩
  let D := fordStrip (-1) 6
  have hDopen : IsOpen D := isOpen_fordStrip (-1) 6
  have hDne : D.Nonempty := ⟨⟨Complex.I, by simp⟩, by
    refine ⟨by simp, by norm_num, fun k => ?_⟩
    have : 0 ≤ (0 - (-1 + (k.1 : ℝ) + 1 / 2)) ^ 2 := sq_nonneg _
    simp; linarith⟩
  obtain ⟨hDU, hDmap, hUmap⟩ := gen05_pingpong sl2_smul_coe
  obtain ⟨hφ_inj, hdisj, hF, hTF⟩ := pingpong_free_props sl2_neg_smul mkPSL_eq_iff
    (fun hU ⟨_, hz₀⟩ hd =>
      isFuchsian_of_disjoint_open hU hz₀ hd (fun A h => (mkPSL_eq_one_iff A).mp h))
    toWord_isRedWord
    (fun g w => by
      rw [← lift_eq_wordSL g w]
      exact FreeGroup.induction_on w (by simp) (fun _ => by simp)
        (fun _ ih => by simp [ih]) (fun _ _ h1 h2 => by simp [h1, h2]))
    (fun g D' U' h1 h2 => pingpong_word g D' U' h1 (fun l l' z h => h2 l l' h z))
    gen05 D hDopen hDne U05
    hDU hDmap hUmap
  have hρ_inj : Function.Injective ρ := hφ_inj.comp surf05_free4_rightInv.injective
  let c4SL : SL2R := mkSL2 (-7) (-6) 6 5 (by norm_num)
  have hcusp_sl : ∀ j : Fin 5, ρ (cuspGen 0 5 j) =
      mkPSL (if h : j.1 < 4 then gen05 ⟨j.1, h⟩ else c4SL) := by
    intro j; fin_cases j <;>
      simp [ρ, φ, cuspGen, surf05ToFree4, PresentedGroup.toGroup.of, map_mul, map_inv]
    rw [← map_inv, ← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, gen05_c4]
  have hcusp_par : ∀ j : Fin 5, IsParabolic (ρ (cuspGen 0 5 j)) := by
    intro j
    have hne : ρ (cuspGen 0 5 j) ≠ 1 := fun h1 => by
      have h0 : cuspGen 0 5 j = 1 := hρ_inj (h1.trans (map_one ρ).symm)
      have := congr_arg surf05ToFree4 h0
      have hpar_not1 : ∀ i : Fin 4, mkPSL (gen05 i) ≠ 1 := fun i hi => by
        rcases (mkPSL_eq_one_iff _).mp hi with h | h <;>
          (have h01 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1
           have h10 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
           fin_cases i <;> simp [gen05, parabAt, transSL, mkSL2] at h01 h10)
      fin_cases j
      · exact hpar_not1 0 (hcusp_sl 0 ▸ h1)
      · exact hpar_not1 1 (hcusp_sl 1 ▸ h1)
      · exact hpar_not1 2 (hcusp_sl 2 ▸ h1)
      · exact hpar_not1 3 (hcusp_sl 3 ▸ h1)
      · have hc4 : mkPSL c4SL = 1 := hcusp_sl 4 ▸ h1
        rcases (mkPSL_eq_one_iff _).mp hc4 with h | h <;>
          (have := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
           simp [c4SL, mkSL2] at this)
    refine ⟨hne, _, (hcusp_sl j).symm, ?_⟩
    fin_cases j <;> simp [gen05, parabAt, transSL, c4SL, mkSL2, Matrix.trace_fin_two] <;> norm_num
  have hT6_mem : mkPSL (transSL 6) ∈ φ.range := ⟨FreeGroup.of 3, by simp [φ, gen05]⟩
  have hTm6_mem : mkPSL (transSL (-6)) ∈ φ.range := by
    have : transSL (-6) = (transSL 6)⁻¹ := by rw [← zpow_neg_one, transSL_zpow]; norm_num
    rw [this, map_inv]; exact φ.range.inv_mem hT6_mem
  -- No extra cusps via `gen05_boundary_table` + `extIv_chain_map`!
  have honly : ∀ γ ∈ ρ.range, IsParabolic γ →
      ∃ j : Fin 5, ∃ m : ℤ, m ≠ 0 ∧ ∃ h ∈ ρ.range, h * γ * h⁻¹ = ρ (cuspGen 0 5 j) ^ m := by
    rw [hrange]
    have hmk : ∀ X : List (Fin 4 × Bool), φ (FreeGroup.mk X) = mkPSL (wordSL gen05 X) :=
      fun X => by
      induction X with
      | nil => change φ 1 = _; simp [wordSL]
      | cons l ls ih =>
        have hml : FreeGroup.mk (l :: ls) = FreeGroup.mk [l] * FreeGroup.mk ls :=
          (@FreeGroup.mul_mk _ [l] ls).symm
        rw [hml, map_mul, ih, wordSL, map_mul]; congr 1
        rcases l with ⟨i, (_ | _)⟩
        · change φ (FreeGroup.of i)⁻¹ = _; simp [φ, litSL, map_inv]
        · change φ (FreeGroup.of i) = _; simp [φ, litSL]
    rintro _ ⟨u, rfl⟩ hpar
    have hu : u ≠ 1 := fun h => hpar.1 (by simp [h])
    obtain ⟨W, g, hcyc, hconj_u⟩ := exists_cycRed_conj hu
    cases hW : W with
    | nil => exact (hcyc.1 hW).elim
    | cons x ys =>
      rw [hW] at hcyc hconj_u
      have hchain : IsRedChain (x :: ys) x := isCycRed_to_redChain hcyc
      obtain ⟨hmap, hLnew, hLpres, hRnew, hRpres⟩ := gen05_boundary_table
      have hW_eq : mkPSL (wordSL gen05 (x :: ys)) = φ g * φ u * (φ g)⁻¹ := by
        rw [← hmk, ← hconj_u, map_mul, map_mul, map_inv]
      have htrW : |Matrix.trace ((wordSL gen05 (x :: ys) : SL2R) :
          Matrix (Fin 2) (Fin 2) ℝ)| = 2 := by
        rcases (hW_eq ▸ isParabolic_conj hpar (φ g)) with ⟨_, A, hA, htr⟩
        rcases (mkPSL_eq_iff _ _).mp hA with rfl | rfl
        · exact htr
        · simpa [Matrix.trace_neg] using htr
      have hor : AllStep prevL05 (x :: ys) x ∨ AllStep prevR05 (x :: ys) x := by
        by_contra hneither; push Not at hneither
        have hLs := (extIv_chain_map gen05 sl2ActBoundary_one sl2ActBoundary_mul
          iv05 prevL05 hmap hLnew hLpres x ys x hchain).2 hneither.1
        have hRs := (extIv_chain_map_R gen05 sl2ActBoundary_one sl2ActBoundary_mul
          iv05 prevR05 hmap hRnew hRpres x ys x hchain).2 hneither.2
        have hfin : match iv05 x with | .fin u v => u < v | _ => True := by
          rcases x with ⟨i, b⟩; fin_cases i <;> cases b <;> simp [iv05] <;> norm_num
        obtain ⟨u, v, u', v', hu', huv', hv', hsub⟩ :=
          extIv_both_strict_sub_Icc (iv05 x) hfin hLs hRs
        refine trace_abs_ne_two_of_sub_Icc (wordSL gen05 (x :: ys)) hu' huv' hv'
          (fun t ht => ?_) htrW
        obtain ⟨_, y, hy, hact⟩ := hsub t ht
        dsimp only [sl2ActBoundary] at hact; split_ifs at hact with hd
        exact ⟨hd, (Option.some.inj hact).symm ▸ hy⟩
      rcases hor with hLall | hRall
      · rcases x with ⟨i, (_ | _)⟩
        · -- `prevL05 (i, false) = (i, false)` → `(gen05 i)^(-k)`!
          obtain ⟨k, hk, hpow⟩ := one_cycle_wordSL_pow gen05 prevL05
            (by fin_cases i <;> rfl) hLall
          refine ⟨i.castSucc, -(k : ℤ), by omega, φ g, ⟨g, rfl⟩, ?_⟩
          rw [← hW_eq, hpow]; simp only [litSL, Bool.false_eq_true, ↓reduceIte];
            rw [map_pow, map_inv, inv_pow, ← zpow_natCast, ← zpow_neg]
          congr 1; rw [hcusp_sl]; simp
        · -- `prevL05` 4-cycle on `(·, true)` → `C_4^(-k)`!
          have hsub4 : ∀ l : Fin 4 × Bool, l.2 = true → prevL05 l =
              (⟨(l.1.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩, true) := by
            rintro ⟨j, (_ | _)⟩ h; · cases h
            fin_cases j <;> rfl
          let cycL : Fin 4 × Bool → Fin 4 × Bool
            | (0, true) => (1, true) | (1, true) => (2, true)
            | (2, true) => (3, true) | (3, true) => (0, true)
            | (0, false) => (1, false) | (1, false) => (2, false)
            | (2, false) => (3, false) | (3, false) => (0, false)
          have hall' : AllStep prevL05 ((i, true) :: ys) (i, true) := hLall
          obtain ⟨hlist, hlast⟩ := allStep_eq_iterate prevL05 ys (i, true) (i, true) hall'
          have hiter : ∀ m, prevL05^[m] (i, true) = (⟨(i.1 + m) % 4, Nat.mod_lt _ (by omega)⟩,
            true) := by
            intro m; induction m with
            | zero => ext <;> simp [Nat.mod_eq_of_lt i.2]
            | succ d ih =>
              rw [Function.iterate_succ_apply', ih, hsub4 _ rfl]; ext <;> simp; omega
          set n := ys.length + 1
          have hmod : n % 4 = 0 := by
            have := congr_arg (fun p => p.1.1) (hlast.trans (hiter n))
            dsimp at this; have := i.2; omega
          let k := n / 4
          have hn : n = 4 * k := by omega
          have hk : 0 < k := by omega
          have hwapp : ∀ X Y, wordSL gen05 (X ++ Y) = wordSL gen05 X * wordSL gen05 Y :=
            fun X Y => by
            induction X with
            | nil => simp [wordSL]
            | cons c cs ihc => simp [wordSL, ihc, mul_assoc]
          have hpow : wordSL gen05 ((List.range (4 * k)).map (fun m => prevL05^[m] (i, true))) =
              (wordSL gen05 [(i, true), prevL05 (i, true), prevL05^[2] (i, true),
                prevL05^[3] (i, true)]) ^ k := by
            induction k with
            | zero => simp [wordSL]
            | succ d ih =>
              rw [Nat.mul_succ, List.range_add, List.map_append, hwapp, ih, pow_succ]
              congr 1
              have hsh : ∀ r, prevL05^[4 * d + r] (i, true) = prevL05^[r] (i, true) := fun r => by
                rw [hiter, hiter]; ext <;> simp; omega
              have h4 : List.range 4 = [0, 1, 2, 3] := rfl
              have h0 := hsh 0; rw [Nat.add_zero] at h0
              simp [h4, hsh, h0]
          have hconj4 : ∃ w : List (Fin 4 × Bool),
              mkPSL (wordSL gen05 w) * mkPSL (wordSL gen05
                [(i, true), prevL05 (i, true), prevL05^[2] (i, true), prevL05^[3] (i, true)]) *
                (mkPSL (wordSL gen05 w))⁻¹ =
              mkPSL (wordSL gen05 [(0, true), (1, true), (2, true), (3, true)]) := by
            fin_cases i
            · exact ⟨[], by simp [wordSL, prevL05]⟩
            · exact ⟨[(0, true)], by simp [wordSL, litSL, prevL05, map_mul]; group⟩
            · exact ⟨[(0, true), (1, true)], by
                simp [wordSL, litSL, prevL05, map_mul]; group⟩
            · exact ⟨[(0, true), (1, true), (2, true)], by
                simp [wordSL, litSL, prevL05, map_mul]; group⟩
          obtain ⟨w, hw⟩ := hconj4
          have hc4_inv : mkPSL (wordSL gen05 [(0, true), (1, true), (2, true), (3, true)]) =
              (ρ (cuspGen 0 5 4))⁻¹ := by
            rw [hcusp_sl 4]
            change _ = (mkPSL c4SL)⁻¹; dsimp [c4SL]; rw [← gen05_c4]
            apply eq_inv_of_mul_eq_one_left
            simp [wordSL, litSL, map_mul, map_inv]; group
          refine ⟨4, -(k : ℤ), by omega, mkPSL (wordSL gen05 w) * φ g,
            φ.range.mul_mem ⟨FreeGroup.mk w, hmk w⟩ ⟨g, rfl⟩, ?_⟩
          have hcp : mkPSL (wordSL gen05 w) * mkPSL (wordSL gen05 ((i, true) :: ys)) *
              (mkPSL (wordSL gen05 w))⁻¹ = (ρ (cuspGen 0 5 4))⁻¹ ^ k := by
            rw [hlist, hn, hpow, map_pow, ← hc4_inv, ← hw]
            exact map_pow (MulEquiv.toMonoidHom (MulAut.conj (mkPSL (wordSL gen05 w)))) _ k
          rw [zpow_neg, zpow_natCast, ← inv_pow, ← hcp, hW_eq]; group
      · rcases x with ⟨i, (_ | _)⟩
        · -- `prevR05` 4-cycle on `(·, false)` → `C_4^k`!
          obtain ⟨hlist, hlast⟩ := allStep_eq_iterate prevR05 ys (i, false) (i, false) hRall
          have hiter : ∀ m, prevR05^[m] (i, false) =
              (⟨(i.1 + 3 * m) % 4, Nat.mod_lt _ (by omega)⟩, false) := by
            intro m; induction m with
            | zero => ext <;> simp [Nat.mod_eq_of_lt i.2]
            | succ d ih =>
              have hsub4 : ∀ j : Fin 4, prevR05 (j, false) =
                  (⟨(j.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩, false) := fun j => by
                fin_cases j <;> rfl
              rw [Function.iterate_succ_apply', ih, hsub4]; ext <;> simp; omega
          set n := ys.length + 1
          have hmod : n % 4 = 0 := by
            have := congr_arg (fun p => p.1.1) (hlast.trans (hiter n))
            dsimp at this; have := i.2; omega
          let k := n / 4
          have hn : n = 4 * k := by omega
          have hk : 0 < k := by omega
          have hwapp : ∀ X Y, wordSL gen05 (X ++ Y) = wordSL gen05 X * wordSL gen05 Y :=
            fun X Y => by
            induction X with
            | nil => simp [wordSL]
            | cons c cs ihc => simp [wordSL, ihc, mul_assoc]
          have hpow : wordSL gen05 ((List.range (4 * k)).map (fun m => prevR05^[m] (i, false))) =
              (wordSL gen05 [(i, false), prevR05 (i, false), prevR05^[2] (i, false),
                prevR05^[3] (i, false)]) ^ k := by
            induction k with
            | zero => simp [wordSL]
            | succ d ih =>
              rw [Nat.mul_succ, List.range_add, List.map_append, hwapp, ih, pow_succ]
              congr 1
              have hsh : ∀ r, prevR05^[4 * d + r] (i, false) = prevR05^[r] (i, false) :=
                fun r => by
                rw [hiter, hiter]; ext <;> simp; omega
              have h4 : List.range 4 = [0, 1, 2, 3] := rfl
              have h0 := hsh 0; rw [Nat.add_zero] at h0
              simp [h4, hsh, h0]
          have hconj4 : ∃ w : List (Fin 4 × Bool),
              mkPSL (wordSL gen05 w) * mkPSL (wordSL gen05
                [(i, false), prevR05 (i, false), prevR05^[2] (i, false), prevR05^[3] (i, false)]) *
                (mkPSL (wordSL gen05 w))⁻¹ =
              mkPSL (wordSL gen05 [(3, false), (2, false), (1, false), (0, false)]) := by
            fin_cases i
            · exact ⟨[(3, false), (2, false), (1, false)], by
                simp [wordSL, litSL, prevR05, map_mul, map_inv]; group⟩
            · exact ⟨[(3, false), (2, false)], by
                simp [wordSL, litSL, prevR05, map_mul, map_inv]; group⟩
            · exact ⟨[(3, false)], by simp [wordSL, litSL, prevR05, map_mul, map_inv]; group⟩
            · exact ⟨[], by simp [wordSL, prevR05]⟩
          obtain ⟨w, hw⟩ := hconj4
          have hc4_eq : mkPSL (wordSL gen05 [(3, false), (2, false), (1, false), (0, false)]) =
              ρ (cuspGen 0 5 4) := by
            rw [hcusp_sl 4]
            change _ = mkPSL c4SL; dsimp [c4SL]; rw [← gen05_c4]
            simp [wordSL, litSL, mul_assoc]
          refine ⟨4, (k : ℤ), by omega, mkPSL (wordSL gen05 w) * φ g,
            φ.range.mul_mem ⟨FreeGroup.mk w, hmk w⟩ ⟨g, rfl⟩, ?_⟩
          have hcp : mkPSL (wordSL gen05 w) * mkPSL (wordSL gen05 ((i, false) :: ys)) *
              (mkPSL (wordSL gen05 w))⁻¹ = (ρ (cuspGen 0 5 4)) ^ k := by
            rw [hlist, hn, hpow, map_pow, ← hc4_eq, ← hw]
            exact map_pow (MulEquiv.toMonoidHom (MulAut.conj (mkPSL (wordSL gen05 w)))) _ k
          rw [zpow_natCast, ← hcp, hW_eq]; group
        · -- `prevR05 (i, true) = (i, true)` → `(gen05 i)^k`!
          obtain ⟨k, hk, hpow⟩ := one_cycle_wordSL_pow gen05 prevR05
            (by fin_cases i <;> rfl) hRall
          refine ⟨i.castSucc, (k : ℤ), by omega, φ g, ⟨g, rfl⟩, ?_⟩
          rw [← hW_eq, hpow, litSL, map_pow, ← zpow_natCast]
          congr 1; rw [hcusp_sl]; simp
  -- Covering of `ℍ` by `closure (pslImageH γ D)` (1-case pure Ford domain on `[-1, 5]`!):
  have hcov : ∀ z : UpperHalfPlane, ∃ γ ∈ φ.range, z ∈ closure (pslImageH γ D) := by
    intro z
    obtain ⟨M, hM, hw1, hw2, hmax⟩ := exists_ford_max hF (by norm_num : (0 : ℝ) < 6)
      (by norm_num : (0 : ℝ) < 1 / 6) hT6_mem
      (fun A hA hc => shimizu_bound hF (by norm_num : (0 : ℝ) < 6) hTm6_mem hA hc) z (-1)
    have hgen_mem : ∀ i : Fin 4, mkPSL (gen05 i) ∈ φ.range := fun i =>
      ⟨FreeGroup.of i, by simp [φ]⟩
    have hin : M • z ∈ closure D := by
      refine fordStrip_closed_sub_closure (-1) (by omega) hw1 hw2 fun k => ?_
      have hf : ∀ (G : SL2R), mkPSL G ∈ φ.range → (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 →
          1 / ((G : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 ≤
            (((M • z : UpperHalfPlane) : ℂ).re +
              (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
            ((M • z : UpperHalfPlane) : ℂ).im ^ 2 :=
        ford_circle_ge (fun B u => (sl2_smul_re_im B u).2) hM hmax
      fin_cases k
      · have h := hf (gen05 0)⁻¹ (by rw [map_inv]; exact φ.range.inv_mem (hgen_mem 0))
          (by simp [gen05, parabAt_inv, parabAtInv, mkSL2])
        simp only [gen05, parabAt_inv] at h
        convert h using 2 <;> simp [parabAtInv, mkSL2] <;> ring
      · have h := hf (gen05 0) (hgen_mem 0) (by simp [gen05, parabAt, mkSL2])
        convert h using 2 <;> simp [gen05, parabAt, mkSL2] <;> ring
      · have h := hf (gen05 1)⁻¹ (by rw [map_inv]; exact φ.range.inv_mem (hgen_mem 1))
          (by simp [gen05, parabAt_inv, parabAtInv, mkSL2])
        simp only [gen05, parabAt_inv] at h
        convert h using 2 <;> simp [parabAtInv, mkSL2] <;> ring
      · have h := hf (gen05 1) (hgen_mem 1) (by simp [gen05, parabAt, mkSL2])
        convert h using 2 <;> simp [gen05, parabAt, mkSL2] <;> ring
      · have h := hf (gen05 2)⁻¹ (by rw [map_inv]; exact φ.range.inv_mem (hgen_mem 2))
          (by simp [gen05, parabAt_inv, parabAtInv, mkSL2])
        simp only [gen05, parabAt_inv] at h
        convert h using 2 <;> simp [parabAtInv, mkSL2] <;> ring
      · have h := hf (gen05 2) (hgen_mem 2) (by simp [gen05, parabAt, mkSL2])
        convert h using 2 <;> simp [gen05, parabAt, mkSL2] <;> ring
    exact ⟨mkPSL M⁻¹, by rw [map_inv]; exact φ.range.inv_mem hM,
      mem_closure_pslImageH sl2_smul_coe M hin⟩
  have hcovol : HasHyperbolicCovolume ρ.range
      (2 * Real.pi * (2 * ((0 : ℕ) : ℝ) - 2 + ((5 : ℕ) : ℝ))) := by
    rw [hrange]
    refine ⟨D, hDopen, fordStrip_frontier_null (-1) 6 volume_re_eq_zero volume_im_eq_zero
      volume_circle_zero, hdisj, hcov, ?_⟩
    rw [fordStrip_area (-1) 6 isOpen_semiStrip lintegral_semiStrip volume_re_eq_zero]
    congr 1; push_cast; ring
  exact ⟨⟨ρ, hρ_inj, hrange ▸ hF, hrange ▸ hTF, hcusp_par, honly, hcovol⟩⟩

/-- Disproof of MO 512138: for `(g, n) = (0, 5)` (the five-punctured sphere `S_{0, 5}`, with
`n = 5 ≥ 1`, `2 - 2g - n = -3 < 0`, `3g + n = 5 > 3`), a marked `(1, 1)` Fuchsian group `ρ₁`
built inside a `(2, 2, 2, ∞)` group at a transcendental parameter `a ∈ (3/2, 2)` admits NO
marked `(0, 5)` Fuchsian group with the same `PSL(2, ℝ)`-class of parabolic fixed-point sets,
so there is no parabolic-fixed-point-class-preserving map (in particular, no such Teichmüller
embedding) `T(S_{1,1}) → T(S_{0,5})`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512138.main) := by
  intro hmain
  obtain ⟨a, ha3, ha2, htr⟩ := exists_transcendental_param
  have ha : 0 < a := by linarith
  obtain ⟨ρ₁, hfxp₁⟩ := marked11_witness ha3 ha2
  obtain ⟨ρ₂⟩ := marked05_witness
  obtain ⟨emb, _, hpres⟩ := hmain 0 5 (by omega) (by omega) (by omega) ρ₁ ρ₂
  have hqc_refl : IsQCConjugate 1 ρ₁.1 ρ₁.1 := by
    refine ⟨Homeomorph.refl UpperHalfPlane, isKQuasiconformalH_refl, fun s => ?_⟩
    obtain ⟨A, hA⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL2R) (ρ₁.1 s)
    exact ⟨A, A, hA, hA, fun _ => rfl⟩
  let x₀ : TeichmullerRep ρ₁ := ⟨ρ₁, 1, hqc_refl⟩
  obtain ⟨y₀, hy₀⟩ := Quot.exists_rep (emb (mkTeich x₀))
  have hsame : SameParabolicFixedPointClass ρ₁.1.range y₀.1.1.range := hpres x₀ y₀ hy₀.symm
  rcases hsame with ⟨B, hB⟩
  rw [hfxp₁] at hB
  rcases y₀.1.2 with ⟨hy_inj, _, _, hy_cusp, hy_only, _⟩
  exact no_marked05_same_fxp ha htr y₀.1.1 hy_inj hy_cusp hy_only ⟨B, hB⟩

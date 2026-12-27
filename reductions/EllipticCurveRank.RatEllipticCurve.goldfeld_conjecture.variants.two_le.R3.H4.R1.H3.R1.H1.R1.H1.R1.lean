import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Bound the density of twists of high Selmer corank using finite-depth rank tails. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1

open EllipticCurveRank Filter WeierstrassCurve
open scoped BigOperators Topology

open private corankAtLeastTwo in
  OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H3
open private selmerTwoInf in corankAtLeastTwo

open private largeCorank in
  OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1.H1

open private hasRoot in
  OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1.H1

private def trivialTwoTorsion (E : RatEllipticCurve) : Prop :=
  ∀ P : E.toWeierstrass.Point, (2 : ℕ) • P = 0 → P = 0

private lemma trivialTwoTorsion_of_no_root (E : RatEllipticCurve) (hE : ¬ hasRoot E) :
    trivialTwoTorsion E := by
  intro P hP
  cases P with
  | zero => rfl
  | some x y hn =>
    exfalso
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at hP
    have hy : y = -y := by
      simpa [RatEllipticCurve.toWeierstrass, Affine.negY] using hP.2
    have hy0 : y = 0 := by linarith
    subst y
    have he := (E.toWeierstrass.equation_iff x 0).mp hn.1
    apply hE
    refine ⟨x, ?_⟩
    simpa [RatEllipticCurve.toWeierstrass] using he.symm

private def hasRank (E : RatEllipticCurve) (d : ℤ) (k r : ℕ) : Prop :=
  ∃ f : (Fin r → ZMod (2 ^ (k + 1))) →+ selmerTwoInf (E.quadraticTwist d),
    Function.Injective f

private def twists (P : ℤ → Prop) (H : ℕ) : Set ℤ :=
  {d ∈ RatEllipticCurve.twistIndexLE H | 0 < d ∧ Squarefree d ∧ P d}

private noncomputable def density (P : ℤ → Prop) (H : ℕ) : ℝ :=
  (twists P H).ncard / (RatEllipticCurve.twistIndexLE H).ncard

private lemma index_finite (H : ℕ) : (RatEllipticCurve.twistIndexLE H).Finite :=
  (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).subset fun _ hd ↦ abs_le.mp hd.2

private lemma density_nonneg (P : ℤ → Prop) (H : ℕ) : 0 ≤ density P H := by
  unfold density
  positivity

private lemma density_le_one (P : ℤ → Prop) (H : ℕ) : density P H ≤ 1 := by
  unfold density
  have hcard := Set.ncard_le_ncard (show twists P H ⊆ _ from fun _ h ↦ h.1) (index_finite H)
  by_cases h : (RatEllipticCurve.twistIndexLE H).ncard = 0
  · simp [h]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)]
    exact_mod_cast hcard

private lemma density_le_add {P Q S : ℤ → Prop} (H : ℕ) (h : ∀ d, P d → Q d ∨ S d) :
    density P H ≤ density Q H + density S H := by
  simp only [density, ← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have hcover : twists P H ⊆ twists Q H ∪ twists S H := by
    rintro d ⟨hi, hp, hs, hd⟩
    rcases h d hd with hq | hs'
    · exact Or.inl ⟨hi, hp, hs, hq⟩
    · exact Or.inr ⟨hi, hp, hs, hs'⟩
  exact (Set.ncard_le_ncard hcover ((index_finite H).subset
    (by rintro d (hd | hd) <;> exact hd.1))).trans (Set.ncard_union_le _ _)

private lemma two_at_depth {E : RatEllipticCurve} {d : ℤ} (h : largeCorank E d) (k : ℕ) :
    hasRank E d k 2 := by
  change corankAtLeastTwo (E.quadraticTwist d) at h
  obtain ⟨f, hf⟩ := h k
  let toPair : (Fin 2 → ZMod (2 ^ (k + 1))) →+
      (ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) :=
    ⟨⟨fun x ↦ (x 0, x 1), rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨f.comp toPair, hf.comp ?_⟩
  intro a b hab
  funext i
  fin_cases i
  · exact congrArg Prod.fst hab
  · exact congrArg Prod.snd hab

private def initialTail (E : RatEllipticCurve) (R : ℕ) (d : ℤ) : Prop :=
  hasRank E d 0 (R + 3)

private def boundedTail (E : RatEllipticCurve) (R k j : ℕ) (d : ℤ) : Prop :=
  ¬ initialTail E R d ∧ hasRank E d k (j + 2)

private noncomputable def weightedTail (E : RatEllipticCurve) (R k H : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (R + 1), (2 : ℝ) ^ j * density (boundedTail E R k j) H

private lemma weighted_bound {E : RatEllipticCurve}
    (h : ∀ (R k : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ H in atTop, weightedTail E R (k + 1) H ≤
        (3 / 4 : ℝ) * weightedTail E R k H + ε)
    (R k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H in atTop, weightedTail E R k H ≤
      (3 / 4 : ℝ) ^ k * (∑ j ∈ Finset.range (R + 1), (2 : ℝ) ^ j) + ε := by
  induction k generalizing ε with
  | zero =>
    apply Eventually.of_forall
    intro H
    simp only [pow_zero, one_mul]
    refine le_add_of_le_of_nonneg ?_ hε.le
    unfold weightedTail
    exact Finset.sum_le_sum (fun j _ ↦ mul_le_of_le_one_right (by positivity) (density_le_one _ _))
  | succ k ih =>
    filter_upwards [ih (ε / 2) (by positivity), h R k (ε / 2) (by positivity)]
      with H hprev hnext
    rw [pow_succ]
    have hscaled := mul_le_mul_of_nonneg_left hprev (by norm_num : 0 ≤ (3 / 4 : ℝ))
    linarith

private lemma density_le_weighted (E : RatEllipticCurve) (R k H : ℕ) :
    density (largeCorank E) H ≤ density (initialTail E R) H + weightedTail E R k H := by
  refine (density_le_add (Q := initialTail E R) (S := boundedTail E R k 0) H ?_).trans ?_
  · intro d hd
    by_cases hi : initialTail E R d
    · exact Or.inl hi
    · exact Or.inr ⟨hi, two_at_depth hd k⟩
  · apply add_le_add_right
    have hterm := Finset.single_le_sum
      (f := fun j ↦ (2 : ℝ) ^ j * density (boundedTail E R k j) H)
      (s := Finset.range (R + 1)) (a := 0)
      (fun j _ ↦ mul_nonneg (by positivity) (density_nonneg _ _))
      (Finset.mem_range.mpr (Nat.succ_pos R))
    simpa only [weightedTail, pow_zero, one_mul] using hterm

/-- Tightness of the first Selmer rank among positive squarefree twists. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, trivialTwoTorsion E → ∀ ε : ℝ, 0 < ε →
    ∃ R : ℕ, ∀ᶠ H in atTop, density (initialTail E R) H < ε

/-- The one-step upper bound supplied by the alternating-matrix transition law
for Selmer ranks with bounded first rank. A rank drop at least halves the weight.
At ranks above one, at most half of alternating matrices give no drop.
See Smith, arXiv 2207.05674, Theorem 1.5, and arXiv 2207.05143, Theorem 2.14. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve, trivialTwoTorsion E → ∀ (R k : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ H in atTop, weightedTail E R (k + 1) H ≤
      (3 / 4 : ℝ) * weightedTail E R k H + ε

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1.H1 := by
  intro hTight hContract E hRoot
  have he := trivialTwoTorsion_of_no_root E hRoot
  change Tendsto (density (largeCorank E)) atTop (𝓝 0)
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall (fun H ↦ ha.trans_le (density_nonneg _ H)), ?_⟩
  intro ε hε
  obtain ⟨R, hR⟩ := hTight E he (ε / 3) (by positivity)
  let C : ℝ := ∑ j ∈ Finset.range (R + 1), (2 : ℝ) ^ j
  have hlim : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_const C
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).2 (ε / 3) (by positivity)).exists
  filter_upwards [hR, weighted_bound (hContract E he) R k (ε / 3) (by positivity)] with H h₁ h₂
  have hcover := density_le_weighted E R k H
  change (3 / 4 : ℝ) ^ k * C < ε / 3 at hk
  change weightedTail E R k H ≤ (3 / 4 : ℝ) ^ k * C + ε / 3 at h₂
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1

import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1_H3_R1

open Green68 MvPolynomial
open scoped Classical

open Finset

/-- Positive mass at quadratic scale and a linear bound at each centre. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, (k = 2 → d = 3) ∧
    ∀ D : ℕ, d < D → ∀ δ : ℝ, 0 < δ → ∃ t B : ℝ, 0 < t ∧ 0 < B ∧
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
          ∀ S ⊆ P, δ * p ≤ (S.card : ℝ) →
            let r := fun x ↦ (((S.powersetCard k).filter fun T : Finset (Fin 2 → ZMod p) ↦ x ∉ T ∧
              Collinear (ZMod p) (↑(insert x T) : Set (Fin 2 → ZMod p))).card : ℝ)
            t * (p : ℝ) ^ 2 ≤ ∑ x ∈ P, r x ∧ ∀ x ∈ P, r x ≤ B * p

/-- Upper discrepancy on every subset of centres, relative to the total mass. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, (k = 2 → d = 3) ∧
    ∀ D : ℕ, d < D → ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
          ∀ S ⊆ P, δ * p ≤ (S.card : ℝ) →
            let r := fun x ↦ (((S.powersetCard k).filter fun T : Finset (Fin 2 → ZMod p) ↦ x ∉ T ∧
              Collinear (ZMod p) (↑(insert x T) : Set (Fin 2 → ZMod p))).card : ℝ)
            ∀ U ⊆ P, (p : ℝ) * ∑ x ∈ U, r x ≤ (∑ x ∈ P, r x) * U.card + ε * p ^ 3

/-- Upper discrepancy controls the second moment by testing the positive deviations. -/
lemma upper_second {α : Type} (P : Finset α) (r : α → ℝ) {q c B ε : ℝ}
    (hq : 0 < q) (hB : 0 < B) (hr : ∀ x ∈ P, 0 ≤ r x) (hb : ∀ x ∈ P, r x ≤ B * q)
    (hu : ∀ U ⊆ P, q * ∑ x ∈ U, r x ≤ c * U.card + ε * q ^ 3) :
    q * ∑ x ∈ P, r x ^ 2 ≤ c * (∑ x ∈ P, r x) + B * ε * q ^ 4 := by
  let U := P.filter fun x ↦ c < q * r x
  have hU : U ⊆ P := filter_subset _ _
  have hsum : (∑ x ∈ U, (q * r x - c)) ≤ ε * q ^ 3 := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ c]
    linarith only [hu U hU]
  calc
    _ ≤ ∑ x ∈ P, (c * r x + B * q * (if c < q * r x then q * r x - c else 0)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      split
      · next h => nlinarith only [mul_le_mul_of_nonneg_right (hb x hx) (sub_nonneg.mpr h.le)]
      · next h => nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h) (hr x hx)]
    _ = c * (∑ x ∈ P, r x) + B * q * ∑ x ∈ U, (q * r x - c) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
    _ ≤ c * (∑ x ∈ P, r x) + B * q * (ε * q ^ 3) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _
    _ = _ := by ring


theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1.H3 := by
  intro bounds discrepancy k hk
  obtain ⟨a, ha, h₁⟩ := bounds k hk
  obtain ⟨b, hb, h₂⟩ := discrepancy k hk
  refine ⟨max a b, fun he ↦ by rw [ha he, hb he, max_self], ?_⟩
  intro D hd δ η hδ hη
  obtain ⟨t, B, ht, hB, N, hN⟩ := h₁ D ((le_max_left _ _).trans_lt hd) δ hδ
  let ε := η * t ^ 2 / B
  obtain ⟨M, hM⟩ := h₂ D ((le_max_right _ _).trans_lt hd) δ ε hδ (by unfold ε; positivity)
  refine ⟨max N M, ?_⟩
  intro p prime hp F hir he hg P S hs many r
  obtain ⟨mass, bound⟩ := hN p ((le_max_left _ _).trans hp) F hir he hg S hs many
  have upper := hM p ((le_max_right _ _).trans hp) F hir he hg S hs many
  have hq : 0 < (p : ℝ) := Nat.cast_pos.mpr prime.out.pos
  have step := upper_second P r (c := ∑ x ∈ P, r x) (ε := ε) hq hB
    (fun x _ ↦ Nat.cast_nonneg _) bound upper
  have loss : B * ε * (p : ℝ) ^ 4 ≤ η * (∑ x ∈ P, r x) ^ 2 := by
    calc
      _ = η * (t * (p : ℝ) ^ 2) ^ 2 := by unfold ε; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) mass 2) hη.le
  exact step.trans (by linarith only [loss])

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1_H3_R1

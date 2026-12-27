import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1_H2_R1

open Green68 MvPolynomial
open scoped Classical

open Finset

/-- A dense sample determines quadratically many unordered collinear k-sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, (k = 2 → d = 3) ∧
    ∀ D : ℕ, d < D → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
          ∀ S ⊆ P, δ * p ≤ (S.card : ℝ) →
            let L := (S.powersetCard k).filter fun T : Finset (Fin 2 → ZMod p) ↦
              Collinear (ZMod p) (T : Set (Fin 2 → ZMod p))
            t * p ^ 2 ≤ (L.card : ℝ)

/-- The average number of rational points on the sampled lines exceeds k,
up to an arbitrarily small additive error at quadratic scale. Each line is
weighted by its number of sampled k-sets. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, (k = 2 → d = 3) ∧
    ∀ D : ℕ, d < D → ∃ a : ℝ, 0 < a ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
          ∀ S ⊆ P, δ * p ≤ (S.card : ℝ) →
            let L := (S.powersetCard k).filter fun T : Finset (Fin 2 → ZMod p) ↦
              Collinear (ZMod p) (T : Set (Fin 2 → ZMod p))
            let count := fun T : Finset (Fin 2 → ZMod p) ↦
              (P.filter fun x ↦ Collinear (ZMod p)
                (↑(insert x T) : Set (Fin 2 → ZMod p))).card
            ((k : ℝ) + a) * L.card ≤ (∑ T ∈ L, (count T : ℝ)) + ε * p ^ 2

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1.H2 := by
  intro mass excess k hk
  obtain ⟨u, hu, h₁⟩ := mass k hk
  obtain ⟨v, hv, h₂⟩ := excess k hk
  refine ⟨max u v, fun he ↦ by rw [hu he, hv he, max_self], ?_⟩
  intro D hd δ hδ
  obtain ⟨t, ht, N, hN⟩ := h₁ D ((le_max_left _ _).trans_lt hd) δ hδ
  obtain ⟨a, ha, h⟩ := h₂ D ((le_max_right _ _).trans_lt hd)
  obtain ⟨M, hM⟩ := h δ (a * t / 2) hδ (by positivity)
  refine ⟨max N M, ?_⟩
  intro p inst hp F hi he hg P S hs many
  have low := hN p ((le_max_left _ _).trans hp) F hi he hg S hs many
  have high := hM p ((le_max_right _ _).trans hp) F hi he hg S hs many
  let L := (S.powersetCard k).filter fun T : Finset (Fin 2 → ZMod p) ↦ Collinear (ZMod p) (T : Set (Fin 2 → ZMod p))
  let count := fun T : Finset (Fin 2 → ZMod p) ↦
    (P.filter fun x ↦ Collinear (ZMod p) (↑(insert x T) : Set (Fin 2 → ZMod p))).card
  change t * (p : ℝ) ^ 2 ≤ (L.card : ℝ) at low
  change ((k : ℝ) + a) * L.card ≤ (∑ T ∈ L, (count T : ℝ)) + a * t / 2 * p ^ 2 at high
  by_contra bad
  have bound : ∑ T ∈ L, (count T : ℝ) ≤ L.card * (k : ℝ) := by
    calc
      _ ≤ ∑ _T ∈ L, (k : ℝ) := by
        apply sum_le_sum
        intro T hT
        obtain ⟨sub, card⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
        apply Nat.cast_le.mpr
        apply le_trans _ card.le
        apply card_le_card
        intro x hx
        obtain ⟨hxP, col⟩ := mem_filter.mp hx
        exact Classical.byContradiction fun hn ↦ bad ⟨x, hxP, T, sub, card, hn, col⟩
      _ = _ := by simp
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr inst.out.pos
  linarith only [high, bound, mul_le_mul_of_nonneg_left low ha.le,
    show 0 < a * t * (p : ℝ) ^ 2 by positivity]

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1_H2_R1

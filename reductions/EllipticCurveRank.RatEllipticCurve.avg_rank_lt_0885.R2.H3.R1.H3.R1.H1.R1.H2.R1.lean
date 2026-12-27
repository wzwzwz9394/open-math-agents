import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! The Kummer comparison and 5-Selmer average on positive-discriminant curves. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1

open CategoryTheory TopRep ContRepresentation ContinuousCohomology
open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve Filter
open scoped BigOperators

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

/-- Cardinality of the inverse image of Sha in the degree-one cohomology of the
rational curve's geometric 5-torsion representation. -/
private noncomputable def selmerFiveCard (E : RatEllipticCurve) : ℕ := by
  let W := E.toWeierstrass
  let G : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := W.galoisRepresentation
  let E5 : Submodule ℤ G := LinearMap.ker ((5 : ℤ) • (LinearMap.id : G →ₗ[ℤ] G))
  let hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5 := fun σ P => by
    have hP : (5 : ℤ) • P.1 = 0 := P.2
    change (5 : ℤ) • G.ρ σ P.1 = 0
    rw [← map_smul, hP, map_zero]
  let r : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
      map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
      map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
      cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
    map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
    map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
  let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) {
      toFun P := P.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_subtype_val
      isIntertwining' _ := by ext P; rfl }
  let φ : continuousCohomology 1 r →+ continuousCohomology 1 G :=
    (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom
  exact Nat.card (W.tateShafarevich.comap φ)

private def positiveLocus (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}

private def noFiveLocus (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H |
    (E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) ∧
      ¬ ∃ P : E.toWeierstrass.Point, P ≠ 0 ∧ (5 : ℤ) • P = 0}

private noncomputable def quotientExcess (E : RatEllipticCurve) : ℝ :=
  ((Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) - 1 : ℕ) : ℝ)

private noncomputable def selmerExcess (E : RatEllipticCurve) : ℝ :=
  ((selmerFiveCard E - 1 : ℕ) : ℝ)

private theorem sum_le_selmer_sum
    (hKummer : ∀ E : RatEllipticCurve,
      Nat.card (E.toWeierstrass.Point ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤ selmerFiveCard E)
    (H : ℕ) :
    (∑ᶠ E : noFiveLocus H, quotientExcess E.1) ≤ ∑ᶠ E : positiveLocus H, selmerExcess E.1 := by
  have hsub : noFiveLocus H ⊆ positiveLocus H := fun _ hE => ⟨hE.1, hE.2.1⟩
  have hpos := (heightLE_finite H).subset (show positiveLocus H ⊆ heightLE H from fun _ hE => hE.1)
  have hsmall := hpos.subset hsub
  rw [finsum_set_coe_eq_finsum_mem (f := quotientExcess),
    finsum_set_coe_eq_finsum_mem (f := selmerExcess),
    finsum_mem_eq_finite_toFinset_sum quotientExcess hsmall,
    finsum_mem_eq_finite_toFinset_sum selmerExcess hpos]
  calc
    _ ≤ ∑ E ∈ hsmall.toFinset, selmerExcess E := by
      refine Finset.sum_le_sum fun E _ => ?_
      unfold quotientExcess selmerExcess
      exact_mod_cast (Nat.sub_le_sub_right (hKummer E) 1)
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun E _ _ => Nat.cast_nonneg _
      intro E hE
      exact hpos.mem_toFinset.mpr (hsub (hsmall.mem_toFinset.mp hE))

/-- The Kummer map embeds the rational 5-quotient into the 5-Selmer group. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Nat.card (E.toWeierstrass.Point ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id :
      E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤ selmerFiveCard E

/-- Section 4.2 of Bhargava–Shankar, arXiv:1312.7859, on the positive-discriminant
family. For the generic locus, discard the nonnegative contributions on the axes.
The omitted curves have negligible count by Proposition 34 and the height bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0},
      ((selmerFiveCard E.1 - 1 : ℕ) : ℝ)) ≤
      (5 + ε) *
        (({E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}.ncard : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro hKummer hAvg ε hε
  filter_upwards [hAvg ε hε] with H hH
  exact (sum_le_selmer_sum hKummer H).trans hH

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1

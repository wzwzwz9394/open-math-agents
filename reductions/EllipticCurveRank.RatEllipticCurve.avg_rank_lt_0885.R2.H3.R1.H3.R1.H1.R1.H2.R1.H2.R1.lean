import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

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
  {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}

private def genericLocus (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}

private noncomputable def selmerExcess (E : RatEllipticCurve) : ℝ :=
  ((selmerFiveCard E - 1 : ℕ) : ℝ)

/-- The Bhargava–Shankar bound from Section 4.2 of arXiv:1312.7859,
on the full positive-discriminant family. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : positiveLocus H, selmerExcess E.1) ≤
      (5 + ε) * ((positiveLocus H).ncard : ℝ)

/-- Removing the axis changes the curve count by a vanishing fraction. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ((positiveLocus H).ncard : ℝ) ≤ (1 + δ) * ((genericLocus H).ncard : ℝ)

private theorem excess_mono (H : ℕ) :
    (∑ᶠ E : genericLocus H, selmerExcess E.1) ≤
      ∑ᶠ E : positiveLocus H, selmerExcess E.1 := by
  classical
  have hsub : genericLocus H ⊆ positiveLocus H := fun _ hE => ⟨hE.1, hE.2.2.2⟩
  have hp := (heightLE_finite H).subset
    (show positiveLocus H ⊆ heightLE H from fun _ hE => hE.1)
  have hg := hp.subset hsub
  rw [finsum_set_coe_eq_finsum_mem (f := selmerExcess),
    finsum_set_coe_eq_finsum_mem (f := selmerExcess),
    finsum_mem_eq_finite_toFinset_sum selmerExcess hg,
    finsum_mem_eq_finite_toFinset_sum selmerExcess hp]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun E _ _ => Nat.cast_nonneg _
  intro E hE
  exact hp.mem_toFinset.mpr (hsub (hg.mem_toFinset.mp hE))

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro hMean hCount ε hε
  let t : ℝ := min ε 1 / 7
  have ht : 0 < t := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have ht1 : t ≤ 1 := by
    dsimp [t]
    linarith [min_le_right ε 1]
  have htε : 7 * t ≤ ε := by
    dsimp [t]
    linarith [min_le_left ε 1]
  have hc : (5 + t) * (1 + t) ≤ 5 + ε := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  filter_upwards [hMean t ht, hCount t ht] with H hM hC
  change (∑ᶠ E : genericLocus H, selmerExcess E.1) ≤
    (5 + ε) * ((genericLocus H).ncard : ℝ)
  calc
    _ ≤ ∑ᶠ E : positiveLocus H, selmerExcess E.1 := excess_mono H
    _ ≤ (5 + t) * ((positiveLocus H).ncard : ℝ) := hM
    _ ≤ (5 + t) * ((1 + t) * ((genericLocus H).ncard : ℝ)) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = ((5 + t) * (1 + t)) * ((genericLocus H).ncard : ℝ) := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

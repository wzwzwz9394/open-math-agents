import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The comparable case is empty. If `P ≤ Q`, then `S ⧸ Q` is a quotient of `(S ⧸ P) ⊗ (S ⧸ Q)`
by the map `a ⊗ b ↦ a * b`. So `S ⧸ Q` has finite length, it is an Artinian ring, and its
dimension is zero. This contradicts `1 < dim (S ⧸ Q)`. The case `Q ≤ P` is symmetric.
-/

namespace OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

open IsLocalRing
open scoped TensorProduct

lemma dim_le_zero_of_le {S : Type} [CommRing S] [IsNoetherianRing S]
    (P Q : Ideal S) (hPQ : P ≤ Q)
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) :
    ringKrullDim (S ⧸ Q) ≤ 0 := by
  let fa : (S ⧸ P) →ₗ[S] (S ⧸ Q) := (Ideal.Quotient.factorₐ S hPQ).toLinearMap
  let f : (S ⧸ P) ⊗[S] (S ⧸ Q) →ₗ[S] (S ⧸ Q) :=
    TensorProduct.lift ((LinearMap.mul S (S ⧸ Q)).comp fa)
  have hf : Function.Surjective f := by
    intro b
    refine ⟨(1 : S ⧸ P) ⊗ₜ b, ?_⟩
    simp [f, fa]
  have hQ : IsFiniteLength S (S ⧸ Q) := hfin.of_surjective hf
  have hA : IsArtinian S (S ⧸ Q) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hQ).2
  have : IsArtinianRing (S ⧸ Q) := isArtinian_of_tower S hA
  have h0 : Ring.KrullDimLE 0 (S ⧸ Q) := isArtinianRing_iff_krullDimLE_zero.mp this
  exact_mod_cast Ring.krullDimLE_iff.mp h0

lemma not_lt_of_le_zero {S : Type} [CommRing S] (I : Ideal S)
    (h0 : ringKrullDim (S ⧸ I) ≤ 0) (h1 : 1 < ringKrullDim (S ⧸ I)) : False := by
  have : (1 : WithBot ℕ∞) < 0 := lt_of_lt_of_le h1 h0
  exact absurd this (by decide)

end OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro S _ _ _ hchar P Q _ _ hfin hdim hP hQ hp hq hrP hrQ hcP hcQ hc
  exfalso
  rcases hc with hPQ | hQP
  · exact OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.not_lt_of_le_zero Q
      (OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.dim_le_zero_of_le P Q hPQ hfin) hq
  · have hfin' : IsFiniteLength S (TensorProduct S (S ⧸ Q) (S ⧸ P)) :=
      (TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).isFiniteLength hfin
    exact OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.not_lt_of_le_zero P
      (OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.dim_le_zero_of_le Q P hQP hfin') hp

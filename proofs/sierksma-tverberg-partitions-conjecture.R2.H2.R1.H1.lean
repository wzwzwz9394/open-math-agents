import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_sierksma_tverberg_partitions_conjecture

private theorem inHull {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ convexHull ℝ (x '' (s : Set (Fin n))) ↔
      ∃ w : stdSimplex ℝ ↥s, ∑ j : ↥s, w.val j • x j = z := by
  classical
  let L : (↥s → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ j : ↥s, (LinearMap.proj (R := ℝ) j).smulRight (x j)
  have eval (w : ↥s → ℝ) : L w = ∑ j : ↥s, w j • x j := by
    simp [L, LinearMap.sum_apply]
  have img : L '' stdSimplex ℝ ↥s = convexHull ℝ (x '' (s : Set (Fin n))) := by
    rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
    congr 1
    ext y
    simp [Function.comp_def, eval, ite_smul, Set.mem_image, Subtype.exists]
  rw [← img]
  simp [Set.mem_image, eval, Subtype.exists]

theorem OMA.solution : OMA.R_sierksma_tverberg_partitions_conjecture_R2_H2_R1.H1 := by
  classical
  intro d r n _ hr P
  let X := Fin n → EuclideanSpace ℝ (Fin d)
  let W := (i : Fin r) → stdSimplex ℝ ↥(P i)
  let b (i : Fin r) (p : X × W) := ∑ j : ↥(P i), (p.2 i).val j • p.1 j
  have cont (i : Fin r) : Continuous (b i) := by
    unfold b
    apply continuous_finsetSum
    intro j _
    have hc : Continuous (fun p : X × W => p.2 i) :=
      (continuous_pi_iff.mp continuous_snd) i
    exact ((continuous_pi_iff.mp (continuous_subtype_val.comp hc)) j).smul
      ((continuous_pi_iff.mp continuous_fst) j.val)
  let i₀ : Fin r := ⟨0, by omega⟩
  let S : Set (X × W) := {p | ∀ i, b i p = b i₀ p}
  have hS : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (cont i) (cont i₀)
  let A := (∀ i, (P i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ k, ∃ i, k ∈ P i)
  have hA : IsClosed { _x : X | A } := isClosed_const
  convert hA.inter (isClosedMap_fst_of_compactSpace S hS) using 1
  ext x
  change IsTverbergPartition x P ↔ A ∧ x ∈ Prod.fst '' S
  constructor
  · rintro ⟨hne, hdis, hcov, z, hz⟩
    choose w hw using fun i => (inHull x (P i) z).mp (hz i)
    exact ⟨⟨hne, hdis, hcov⟩, (x,w), fun i => (hw i).trans (hw i₀).symm, rfl⟩
  · rintro ⟨⟨hne, hdis, hcov⟩, ⟨x, w⟩, hw, rfl⟩
    exact ⟨hne, hdis, hcov, b i₀ (x,w), fun i =>
      (inHull x (P i) _).mpr ⟨w i, hw i⟩⟩

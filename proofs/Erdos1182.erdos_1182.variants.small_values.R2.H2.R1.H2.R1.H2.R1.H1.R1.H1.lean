import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1

open SimpleGraph

private theorem part_card_le {G : SimpleGraph (Fin 9)} {P : SimpleGraph (Fin 16)}
    (avoids : ¬G ⊑ Pᶜ) (A : Set (Fin 16)) [Fintype A]
    (independent : ∀ i ∈ A, ∀ j ∈ A, ¬P.Adj i j) :
    Fintype.card A ≤ 8 := by
  by_contra! large
  have hcard : Fintype.card (Fin 9) ≤ Fintype.card A := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e := f.trans (Function.Embedding.subtype (· ∈ A))
  let hom : G →g Pᶜ :=
    { toFun := e
      map_rel' := fun {i j} h => ⟨e.injective.ne h.ne,
        independent _ (f i).property _ (f j).property⟩ }
  exact avoids ⟨hom.toCopy e.injective⟩

private def label : Fin 16 ≃ Fin 16 := Equiv.swap 7 15

private theorem mask_crossing : ∀ i j : Fin 16,
    ((label i).val ≠ (label j).val ∧ (0xff0003f81fc1fc3f8fe7f7ffe00000 : ℕ).testBit
      (max (label i).val (label j).val * (max (label i).val (label j).val - 1) / 2
        + min (label i).val (label j).val) = true) ↔
      (i.val < 8 ↔ ¬j.val < 8) := by
  decide +kernel

theorem solve :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro P maximal ⟨A, cut⟩ avoids
  have complete (i j : Fin 16) : P.Adj i j ↔ (i ∈ A ↔ j ∉ A) := by
    refine ⟨cut i j, fun cross => ?_⟩
    by_contra missing
    have distinct : i ≠ j := by
      intro eq
      subst j
      by_cases hi : i ∈ A <;> simp [hi] at cross
    obtain ⟨z, hiz, hjz⟩ := BBHFinite.saturation_witness maximal distinct missing
    have same : i ∈ A ↔ j ∈ A := (cut i z hiz).trans (cut j z hjz).symm
    by_cases hj : j ∈ A
    · exact (cross.mp (same.mpr hj)) hj
    · exact hj (same.mp (cross.mpr hj))
  let : Fintype A := Fintype.ofFinite A
  let : Fintype (Aᶜ : Set (Fin 16)) := Fintype.ofFinite _
  have leftBound := part_card_le avoids A
    (fun i hi j hj adj => ((cut i j adj).mp hi) hj)
  have rightBound := part_card_le avoids (Aᶜ : Set (Fin 16))
    (fun i hi j hj adj => hi ((cut i j adj).mpr hj))
  have total : Fintype.card (Aᶜ : Set (Fin 16)) = 16 - Fintype.card A := by
    rw [Fintype.card_compl_set, Fintype.card_fin]
  have leftCard : Fintype.card A = 8 := by omega
  have rightCard : Fintype.card (Aᶜ : Set (Fin 16)) = 8 := by omega
  let left := Fintype.equivFinOfCardEq leftCard
  let right := Fintype.equivFinOfCardEq rightCard
  let e : Fin 16 ≃ Fin 16 :=
    (Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr left right).trans finSumFinEquiv)
  have side (i : Fin 16) : i ∈ A ↔ (e i).val < 8 := by
    by_cases hi : i ∈ A
    · simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi,
        Equiv.sumCongr_apply, Sum.map_inl, hi, true_iff]
      exact (left ⟨i, hi⟩).isLt
    · simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hi,
        Equiv.sumCongr_apply, Sum.map_inr, hi, false_iff]
      change ¬ 8 + (right ⟨i, hi⟩).val < 8
      omega
  refine ⟨e.trans label, fun i j => ?_⟩
  exact (complete i j).trans ((iff_congr (side i) (not_congr (side j))).trans
    (mask_crossing (e i) (e j)).symm)

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1.solve

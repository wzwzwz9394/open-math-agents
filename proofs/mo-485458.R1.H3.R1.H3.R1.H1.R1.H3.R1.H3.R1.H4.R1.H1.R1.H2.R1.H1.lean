import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators Classical

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1

private noncomputable def neighborCount {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (i : Fin n) : ℕ :=
  (B.filter (G.Adj i)).card

private def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p L T : ℝ) (B₀ : Finset (Fin n)),
    0 ≤ p → 0 ≤ T →
    (∀ B : Finset (Fin n), (∑ i ∈ B, (neighborCount G B i : ℝ)) ≤
      p * (B.card : ℝ) ^ 2 + L * B.card) →
    p * (2 * (B₀.card : ℝ)) + L < T / 2 →
    ∃ B : Finset (Fin n), B₀ ⊆ B ∧ B.card ≤ 2 * B₀.card ∧
      ∀ i ∉ B, (neighborCount G B i : ℝ) ≤ T

private theorem neighbor_mono {n} (G : SimpleGraph (Fin n))
    {B C : Finset (Fin n)} (h : B ⊆ C) (i : Fin n) :
    neighborCount G B i ≤ neighborCount G C i :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem solveClosure : Goal := by
  classical
  intro n G p L T B₀ _ hT hMix hSmall
  by_cases he : B₀ = ∅
  · subst B₀
    refine ⟨∅, Finset.Subset.rfl, by simp, ?_⟩
    intro i _
    simpa [neighborCount] using hT
  let mass (B : Finset (Fin n)) : ℝ := ∑ i ∈ B, (neighborCount G B i : ℝ)
  let good := (Finset.univ : Finset (Finset (Fin n))).filter fun B =>
    B₀ ⊆ B ∧ B.card ≤ 2 * B₀.card ∧ T * ((B.card : ℝ) - B₀.card) ≤ mass B
  have h₀ : B₀ ∈ good := by
    have hnonneg : 0 ≤ mass B₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, sub_self, mul_zero]
    exact ⟨Finset.Subset.rfl, by omega, hnonneg⟩
  obtain ⟨B, hB, hMax⟩ := Finset.exists_max_image good Finset.card ⟨B₀, h₀⟩
  have hBg : B₀ ⊆ B ∧ B.card ≤ 2 * B₀.card ∧ T * ((B.card : ℝ) - B₀.card) ≤ mass B :=
    (Finset.mem_filter.mp hB).2
  have hStrict : B.card < 2 * B₀.card := by
    by_contra! hab
    have heq : B.card = 2 * B₀.card := le_antisymm hBg.2.1 hab
    have heq' : (B.card : ℝ) = 2 * (B₀.card : ℝ) := by exact_mod_cast heq
    have hpos₀ : 0 < B₀.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have hpos : 0 < (B.card : ℝ) := by exact_mod_cast (show 0 < B.card by omega)
    have hlt := mul_lt_mul_of_pos_right hSmall hpos
    have hmix := hMix B
    change mass B ≤ p * (B.card : ℝ) ^ 2 + L * B.card at hmix
    have hrel : (B.card : ℝ) - B₀.card = (B.card : ℝ) / 2 := by linarith only [heq']
    have hlow := hBg.2.2
    rw [hrel] at hlow
    rw [← heq'] at hlt
    have hlt' : p * (B.card : ℝ) ^ 2 + L * B.card < T * ((B.card : ℝ) / 2) := by
      calc
        _ = (p * (B.card : ℝ) + L) * B.card := by ring
        _ < (T / 2) * B.card := hlt
        _ = _ := by ring
    exact (not_lt_of_ge (hlow.trans hmix)) hlt'
  refine ⟨B, hBg.1, hBg.2.1, ?_⟩
  intro i hi
  by_contra! hLarge
  have hCard : (insert i B).card = B.card + 1 := Finset.card_insert_of_notMem hi
  have hGrow : mass B + (neighborCount G B i : ℝ) ≤ mass (insert i B) := by
    unfold mass
    rw [Finset.sum_insert hi]
    have hmono : B ⊆ insert i B := Finset.subset_insert _ _
    have hsum : (∑ j ∈ B, (neighborCount G B j : ℝ)) ≤
        ∑ j ∈ B, (neighborCount G (insert i B) j : ℝ) := by
      exact Finset.sum_le_sum fun j _ => by exact_mod_cast neighbor_mono G hmono j
    have hrow : (neighborCount G B i : ℝ) ≤ neighborCount G (insert i B) i := by
      exact_mod_cast neighbor_mono G hmono i
    linarith only [hsum, hrow]
  have hBig : insert i B ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hBg.1.trans (Finset.subset_insert _ _), by omega, ?_⟩
    rw [hCard, Nat.cast_add, Nat.cast_one]
    linarith only [hBg.2.2, hLarge, hGrow]
  have hmax := hMax (insert i B) hBig
  omega

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1.solveClosure

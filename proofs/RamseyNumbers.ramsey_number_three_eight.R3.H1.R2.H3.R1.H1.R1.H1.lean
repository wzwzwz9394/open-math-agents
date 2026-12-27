import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H1_Proof

private lemma card_four_supset (s : Finset (Fin 7)) (hs : s.card ≤ 4) :
    ((powersetCard 4 (univ : Finset (Fin 7))).filter (fun L => s ⊆ L)).card =
      (7 - s.card).choose (4 - s.card) := by
  have hbij :
      ((powersetCard 4 (univ : Finset (Fin 7))).filter (fun L => s ⊆ L)).card =
        (powersetCard (4 - s.card) (univ \ s)).card := by
    refine card_bij (fun L _ => L \ s) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hLQ, hsL⟩ := mem_filter.mp hL
      have hL4 : L.card = 4 := (mem_powersetCard.mp hLQ).2
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
      · rw [card_sdiff_of_subset hsL, hL4]
    · intro L₁ hL₁ L₂ hL₂ heq
      have hs1 : s ⊆ L₁ := (mem_filter.mp hL₁).2
      have hs2 : s ⊆ L₂ := (mem_filter.mp hL₂).2
      calc L₁ = L₁ \ s ∪ s := (sdiff_union_of_subset hs1).symm
        _ = L₂ \ s ∪ s := by rw [heq]
        _ = L₂ := sdiff_union_of_subset hs2
    · intro T hT
      obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
      have hdisj : Disjoint T s := by
        rw [Finset.disjoint_left]
        intro x hx
        exact (mem_sdiff.mp (hTsub hx)).2
      refine ⟨T ∪ s, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
        rw [card_union_of_disjoint hdisj, hTcard]
        omega
      · ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxT | hxs, hns⟩
          · exact hxT
          · exact absurd hxs hns
        · intro hxT
          exact ⟨Or.inl hxT, Finset.disjoint_left.mp hdisj hxT⟩
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]

private lemma local_four_bound
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (hhall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (L : Finset (Fin 7)) (hL4 : L.card = 4) :
    let V := univ.filter (fun i : Fin 20 => A i ⊆ L)
    let P := (V ×ˢ V).filter (fun p => F.Adj p.1 p.2)
    2 * V.card ≤ 8 + P.card := by
  intro V P
  let S : Finset (Fin 20) := V.filter (fun i => ∀ j ∈ V, F.Adj i j → i < j)
  have hS_clique : Fᶜ.IsClique S := by
    intro i hi j hj hne
    refine ⟨hne, fun hadj => ?_⟩
    have hij : i < j := (mem_filter.mp hi).2 j (mem_filter.mp hj).1 hadj
    have hji : j < i := (mem_filter.mp hj).2 i (mem_filter.mp hi).1 hadj.symm
    exact lt_asymm hij hji
  have hS_le : S.card ≤ 4 := by
    calc S.card ≤ (S.biUnion A).card := hhall S hS_clique
      _ ≤ L.card := card_le_card (by
          intro x hx
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          exact (mem_filter.mp (mem_filter.mp hi).1).2 hxi)
      _ = 4 := hL4
  let Plt : Finset (Fin 20 × Fin 20) := P.filter (fun p => p.1 < p.2)
  let Pgt : Finset (Fin 20 × Fin 20) := P.filter (fun p => p.2 < p.1)
  have hdiff_le : (V \ S).card ≤ Plt.card := by
    have hsub : V \ S ⊆ Plt.image Prod.snd := by
      intro i hi
      rw [mem_sdiff] at hi
      have hiV : i ∈ V := hi.1
      have hnot : ¬ ∀ j ∈ V, F.Adj i j → i < j :=
        fun h => hi.2 (mem_filter.mpr ⟨hiV, h⟩)
      push Not at hnot
      obtain ⟨j, hjV, hij, hle⟩ := hnot
      have hlt : j < i := lt_of_le_of_ne hle (F.ne_of_adj hij).symm
      refine mem_image.mpr ⟨(j, i), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hjV, hiV⟩, hij.symm⟩, hlt⟩
    exact (card_le_card hsub).trans card_image_le
  have hP_union : P = Plt ∪ Pgt := by
    ext p
    simp only [Plt, Pgt, mem_union, mem_filter]
    constructor
    · intro hp
      have hadj : F.Adj p.1 p.2 := (mem_filter.mp hp).2
      rcases lt_or_gt_of_ne (F.ne_of_adj hadj) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hP_disj : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  have hP_swap : Pgt.card = Plt.card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hlt⟩ := mem_filter.mp hp
      obtain ⟨hpProd, hadj⟩ := mem_filter.mp hpP
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpProd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp2, hp1⟩, hadj.symm⟩, hlt⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
    · intro q hq
      obtain ⟨hqP, hlt⟩ := mem_filter.mp hq
      obtain ⟨hqProd, hadj⟩ := mem_filter.mp hqP
      obtain ⟨hq1, hq2⟩ := mem_product.mp hqProd
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq2, hq1⟩, hadj.symm⟩, hlt⟩
  have hP_eq : P.card = 2 * Plt.card := by
    rw [hP_union, card_union_of_disjoint hP_disj, hP_swap]
    omega
  have hsplit : (V \ S).card + S.card = V.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

private lemma card_P_eq_sum
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (L : Finset (Fin 7)) :
    let V := univ.filter (fun i : Fin 20 => A i ⊆ L)
    ((V ×ˢ V).filter (fun p => F.Adj p.1 p.2)).card =
      ∑ i : Fin 20, ∑ j : Fin 20,
        if F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L then 1 else 0 := by
  intro V
  rw [card_filter, sum_product]
  dsimp only [V]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : A i ⊆ L
  · simp only [hi, ↓reduceIte, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : A j ⊆ L <;> by_cases hij : F.Adj i j <;> simp [hj, hij]
  · simp [hi]

private lemma sum_V_eq
    (A : Fin 20 → Finset (Fin 7))
    (hcard23 : ∀ i : Fin 20, (A i).card = 2 ∨ (A i).card = 3)
    (hm2_eq : (univ.filter (fun i : Fin 20 => (A i).card = 2)).card = 18)
    (hm3_eq : (univ.filter (fun i : Fin 20 => (A i).card = 3)).card = 2) :
    ∑ L ∈ powersetCard 4 (univ : Finset (Fin 7)),
      (univ.filter (fun i : Fin 20 => A i ⊆ L)).card = 188 := by
  let Q4 : Finset (Finset (Fin 7)) := powersetCard 4 univ
  have h1 : ∑ L ∈ Q4, (univ.filter (fun i : Fin 20 => A i ⊆ L)).card =
      ∑ i : Fin 20, (Q4.filter (fun L => A i ⊆ L)).card := by
    calc ∑ L ∈ Q4, (univ.filter (fun i : Fin 20 => A i ⊆ L)).card
        = ∑ L ∈ Q4, ∑ i : Fin 20, (if A i ⊆ L then 1 else 0) := by
          apply sum_congr rfl
          intro L _
          simp only [sum_boole, Nat.cast_id]
      _ = ∑ i : Fin 20, ∑ L ∈ Q4, (if A i ⊆ L then 1 else 0) := sum_comm
      _ = ∑ i : Fin 20, (Q4.filter (fun L => A i ⊆ L)).card := by
          apply sum_congr rfl
          intro i _
          simp only [sum_boole, Nat.cast_id]
  have h2 : ∑ i : Fin 20, (Q4.filter (fun L => A i ⊆ L)).card =
      ∑ i : Fin 20, ((if (A i).card = 2 then 10 else 0) +
        (if (A i).card = 3 then 4 else 0)) := by
    apply sum_congr rfl
    intro i _
    rcases hcard23 i with h2 | h3
    · rw [card_four_supset (A i) (by omega), h2]
      simp [Nat.choose]
    · rw [card_four_supset (A i) (by omega), h3]
      simp
  rw [h1, h2, sum_add_distrib]
  have s2 : ∑ i : Fin 20, (if (A i).card = 2 then 10 else 0) = 180 := by
    rw [← sum_filter, sum_const, smul_eq_mul, hm2_eq]
  have s3 : ∑ i : Fin 20, (if (A i).card = 3 then 4 else 0) = 8 := by
    rw [← sum_filter, sum_const, smul_eq_mul, hm3_eq]
  rw [s2, s3]

private lemma sum_P_le
    (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (hapart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hdeg : ∀ i, F.degree i + (A i).card = 7)
    (hcard23 : ∀ i : Fin 20, (A i).card = 2 ∨ (A i).card = 3)
    (hm2_eq : (univ.filter (fun i : Fin 20 => (A i).card = 2)).card = 18) :
    ∑ L ∈ powersetCard 4 (univ : Finset (Fin 7)),
      ((univ.filter (fun i : Fin 20 => A i ⊆ L) ×ˢ
        univ.filter (fun i : Fin 20 => A i ⊆ L)).filter (fun p => F.Adj p.1 p.2)).card ≤ 90 := by
  let Q4 : Finset (Finset (Fin 7)) := powersetCard 4 univ
  have h1 : ∑ L ∈ Q4,
        ((univ.filter (fun i : Fin 20 => A i ⊆ L) ×ˢ
          univ.filter (fun i : Fin 20 => A i ⊆ L)).filter (fun p => F.Adj p.1 p.2)).card =
      ∑ i : Fin 20, ∑ j : Fin 20,
        (Q4.filter (fun L => F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L)).card := by
    calc ∑ L ∈ Q4,
          ((univ.filter (fun i : Fin 20 => A i ⊆ L) ×ˢ
            univ.filter (fun i : Fin 20 => A i ⊆ L)).filter (fun p => F.Adj p.1 p.2)).card
        = ∑ L ∈ Q4, ∑ i : Fin 20, ∑ j : Fin 20,
            (if F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L then 1 else 0) :=
          sum_congr rfl (fun L _ => card_P_eq_sum F A L)
      _ = ∑ i : Fin 20, ∑ L ∈ Q4, ∑ j : Fin 20,
            (if F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L then 1 else 0) := sum_comm
      _ = ∑ i : Fin 20, ∑ j : Fin 20, ∑ L ∈ Q4,
            (if F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L then 1 else 0) :=
          sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ i : Fin 20, ∑ j : Fin 20,
            (Q4.filter (fun L => F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L)).card := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          simp only [sum_boole, Nat.cast_id]
  have h2 : ∑ i : Fin 20, ∑ j : Fin 20,
        (Q4.filter (fun L => F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L)).card ≤
      ∑ i : Fin 20, ∑ j : Fin 20, (if (A i).card = 2 ∧ F.Adj i j then 1 else 0) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hij : F.Adj i j
    · have hdisj : Disjoint (A i) (A j) := hapart i j hij
      have hunion : (A i ∪ A j).card = (A i).card + (A j).card := card_union_of_disjoint hdisj
      have hjge : 2 ≤ (A j).card := by rcases hcard23 j with h | h <;> omega
      rcases hcard23 i with hi2 | hi3
      · rw [if_pos ⟨hi2, hij⟩]
        have hsub : Q4.filter (fun L => F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L) ⊆ {A i ∪ A j} := by
          intro L hL
          obtain ⟨hLQ, _, hAiL, hAjL⟩ := mem_filter.mp hL
          have hL4 : L.card = 4 := (mem_powersetCard.mp hLQ).2
          have hUsub : A i ∪ A j ⊆ L := union_subset hAiL hAjL
          have hUeq : A i ∪ A j = L := eq_of_subset_of_card_le hUsub (by omega)
          exact mem_singleton.mpr hUeq.symm
        exact (card_le_card hsub).trans (le_of_eq (card_singleton _))
      · have hempty : Q4.filter (fun L => F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro L hL
          obtain ⟨hLQ, _, hAiL, hAjL⟩ := mem_filter.mp hL
          have hL4 : L.card = 4 := (mem_powersetCard.mp hLQ).2
          have hUle : (A i ∪ A j).card ≤ L.card := card_le_card (union_subset hAiL hAjL)
          omega
        rw [hempty, card_empty]
        exact Nat.zero_le _
    · have hempty : Q4.filter (fun L => F.Adj i j ∧ A i ⊆ L ∧ A j ⊆ L) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro L hL
        exact hij (mem_filter.mp hL).2.1
      rw [hempty, card_empty]
      exact Nat.zero_le _
  have h3 : ∑ i : Fin 20, ∑ j : Fin 20, (if (A i).card = 2 ∧ F.Adj i j then 1 else 0) = 90 := by
    have hinner : ∀ i : Fin 20,
        (∑ j : Fin 20, (if (A i).card = 2 ∧ F.Adj i j then 1 else 0)) =
          if (A i).card = 2 then 5 else 0 := by
      intro i
      by_cases hi2 : (A i).card = 2
      · simp only [hi2, true_and, ↓reduceIte]
        have hdeg_eq : (∑ j : Fin 20, if F.Adj i j then 1 else 0) = F.degree i := by
          have hf : univ.filter (fun j : Fin 20 => F.Adj i j) = F.neighborFinset i := by
            ext j
            simp [SimpleGraph.mem_neighborFinset]
          simp only [sum_boole, Nat.cast_id]
          rw [hf]
          exact F.card_neighborFinset_eq_degree i
        have hdi := hdeg i
        omega
      · simp [hi2]
    rw [sum_congr rfl (fun i _ => hinner i), ← sum_filter, sum_const, smul_eq_mul, hm2_eq]
  exact h1.trans_le (h2.trans_eq h3)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H1_Proof

open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H1_Proof in
theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1.H1 := by
  intro F A _tri _noSeven hsz hapart _hcols hhall hdeg _hcover _hcopies m hm2 hm3 hm1
  have hm1_eq : (univ.filter (fun i : Fin 20 => (A i).card = 1)).card = 0 := hm1
  have hm2_eq : (univ.filter (fun i : Fin 20 => (A i).card = 2)).card = 18 := by
    change 2 * (univ.filter (fun i : Fin 20 => (A i).card = 1)).card +
      (univ.filter (fun i : Fin 20 => (A i).card = 2)).card = 18 at hm2
    omega
  have hm3_eq : (univ.filter (fun i : Fin 20 => (A i).card = 3)).card = 2 := by
    change (univ.filter (fun i : Fin 20 => (A i).card = 3)).card =
      (univ.filter (fun i : Fin 20 => (A i).card = 1)).card + 2 at hm3
    omega
  have hne1 : ∀ i : Fin 20, (A i).card ≠ 1 := by
    intro i hi
    have h0 : univ.filter (fun j : Fin 20 => (A j).card = 1) = ∅ := card_eq_zero.mp hm1_eq
    have hmem : i ∈ univ.filter (fun j : Fin 20 => (A j).card = 1) :=
      mem_filter.mpr ⟨mem_univ i, hi⟩
    rw [h0] at hmem
    exact notMem_empty i hmem
  have hcard23 : ∀ i : Fin 20, (A i).card = 2 ∨ (A i).card = 3 := by
    intro i
    have h1 := hsz i
    have h2 := hne1 i
    omega
  let Q4 : Finset (Finset (Fin 7)) := powersetCard 4 univ
  have hQ4_card : Q4.card = 35 := by
    dsimp only [Q4]
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hlocal : ∀ L ∈ Q4,
      2 * (univ.filter (fun i : Fin 20 => A i ⊆ L)).card ≤
        8 + ((univ.filter (fun i : Fin 20 => A i ⊆ L) ×ˢ
              univ.filter (fun i : Fin 20 => A i ⊆ L)).filter (fun p => F.Adj p.1 p.2)).card :=
    fun L hL => local_four_bound F A hhall L (mem_powersetCard.mp hL).2
  have hsum_le := sum_le_sum hlocal
  have hV := sum_V_eq A hcard23 hm2_eq hm3_eq
  have hP := sum_P_le F A hapart hdeg hcard23 hm2_eq
  rw [← mul_sum, sum_add_distrib, sum_const, hQ4_card, smul_eq_mul] at hsum_le
  change 2 * (∑ L ∈ powersetCard 4 (univ : Finset (Fin 7)),
    (univ.filter (fun i : Fin 20 => A i ⊆ L)).card) ≤
    35 * 8 + ∑ L ∈ powersetCard 4 (univ : Finset (Fin 7)),
      ((univ.filter (fun i : Fin 20 => A i ⊆ L) ×ˢ
        univ.filter (fun i : Fin 20 => A i ⊆ L)).filter (fun p => F.Adj p.1 p.2)).card at hsum_le
  omega

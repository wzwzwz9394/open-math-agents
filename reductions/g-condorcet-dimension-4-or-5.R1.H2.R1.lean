import OMAReductions.R_g_condorcet_dimension_4_or_5_R1
import Mathlib

-- Source: https://hexagonmath.org/2611.00898
-- Credit: @qixingyiguan. The 83-voter milestone is due to @Qwert-ly.
namespace OMA.R_g_condorcet_dimension_4_or_5_R1_H2_R1
open Finset OMA.S_g_condorcet_dimension_4_or_5

/-- Pair-cover obstruction in a strict majority tournament. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 8 ≤ n → n ≤ 82 → n%2 = 0 →
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun v => ∀ s ∈ S, P v a < P v s
    (∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card) →
    (∀ D : Finset (Fin n), D.card = 2 →
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧
      ∀ a ∉ S, n ≤ 2*(B S a).card → 2*(B S a).card = n ∧ D ⊆ B S a) →
    (∀ a b : Fin m, a ≠ b → 2*(B {b} a).card ≠ n) → False

/-- Pair-cover obstruction when at least one head-to-head vote ties. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 8 ≤ n → n ≤ 82 → n%2 = 0 →
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun v => ∀ s ∈ S, P v a < P v s
    (∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card) →
    (∀ D : Finset (Fin n), D.card = 2 →
      ∃ S : Finset (Fin m), S.card ≤ 4 ∧
      ∀ a ∉ S, n ≤ 2*(B S a).card → 2*(B S a).card = n ∧ D ⊆ B S a) →
    (∃ a b : Fin m, a ≠ b ∧ 2*(B {b} a).card = n) → False

theorem main : H1 → H2 → OMA.R_g_condorcet_dimension_4_or_5_R1.H2 := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m P hn h83
    have tot : (univ : Finset (Fin n)).card = n := by simp
    by_cases hsmall : n ≤ 7
    · by_cases hm : m = 0
      · subst m
        exact ⟨∅,by simp,fun a => Fin.elim0 a⟩
      let z : Fin m := ⟨0,by omega⟩
      obtain ⟨D,_,hd⟩ := exists_subset_card_eq
        (show n/2+1 ≤ (univ : Finset (Fin n)).card by omega)
      let S := D.image fun v => (P v).symm z
      refine ⟨S,card_image_le.trans (by omega),?_⟩
      intro a _
      have sub : (univ.filter fun v => ∀ s ∈ S, P v a < P v s) ⊆ univ \ D := by
        intro v hv
        refine mem_sdiff.mpr ⟨mem_univ _,fun hD => ?_⟩
        have he := (mem_filter.mp hv).2 ((P v).symm z) (mem_image_of_mem _ hD)
        rw [Equiv.apply_symm_apply] at he
        exact Nat.not_lt_zero _ (show (P v a).val < 0 from he)
      have hh := card_le_card sub
      rw [card_sdiff_of_subset (subset_univ D),tot] at hh
      omega
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun v => ∀ s ∈ S, P v a < P v s
    have del (D : Finset (Fin n)) (hd : 0 < D.card) (hlt : D.card < n) :
        ∃ S : Finset (Fin m), S.card ≤ 4 ∧
          ∀ a ∉ S, 2*((B S a).card - (D ∩ B S a).card) < n - D.card := by
      let V := univ \ D
      have hv : V.card = n - D.card := by
        unfold V
        rw [card_sdiff_of_subset (subset_univ D),tot]
      let e := V.equivFin.symm
      let Q := fun i => P (e i).val
      obtain ⟨S,hs,hw⟩ := ih V.card (by omega) m Q (by omega) (by omega)
      refine ⟨S,hs,fun a ha => ?_⟩
      have count : (univ.filter fun i => ∀ s ∈ S, Q i a < Q i s).card =
          (B S a \ D).card := by
        refine card_bij (fun i _ => (e i).val) ?_ ?_ ?_
        · intro i hi
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
            (mem_sdiff.mp (e i).property).2⟩
        · exact fun i _ j _ hij => e.injective (Subtype.ext hij)
        · intro v h
          obtain ⟨hb,hd'⟩ := mem_sdiff.mp h
          obtain ⟨i,hi⟩ := e.surjective ⟨v,mem_sdiff.mpr ⟨mem_univ _,hd'⟩⟩
          have eq : (e i).val = v := congrArg Subtype.val hi
          refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
          simp only [Q,eq]
          exact (mem_filter.mp hb).2
      have w := hw a ha
      rw [count,card_sdiff,hv] at w
      exact w
    by_contra bad
    have cover : ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card := by
      intro S hs
      by_contra! h
      exact bad ⟨S,hs,h⟩
    have even : n%2 = 0 := by
      obtain ⟨D,_,hd⟩ := exists_subset_card_eq
        (show 1 ≤ (univ : Finset (Fin n)).card by omega)
      obtain ⟨S,hs,hw⟩ := del D (by omega) (by omega)
      obtain ⟨a,ha,hh⟩ := cover S hs
      have h := hw a ha
      have hi := card_le_card (show D ∩ B S a ⊆ D from inter_subset_left)
      omega
    have pairs : ∀ D : Finset (Fin n), D.card = 2 →
        ∃ S : Finset (Fin m), S.card ≤ 4 ∧
        ∀ a ∉ S, n ≤ 2*(B S a).card → 2*(B S a).card = n ∧ D ⊆ B S a := by
      intro D hd
      obtain ⟨S,hs,hw⟩ := del D (by omega) (by omega)
      refine ⟨S,hs,fun a ha hb => ?_⟩
      have h := hw a ha
      have sub : D ∩ B S a ⊆ D := inter_subset_left
      have hi := card_le_card sub
      have eq := eq_of_subset_of_card_le sub (by omega)
      exact ⟨by omega,eq ▸ (show D ∩ B S a ⊆ B S a from inter_subset_right)⟩
    by_cases tie : ∃ a b : Fin m, a ≠ b ∧ 2*(B {b} a).card = n
    · exact h₂ n m P (by omega) (by omega) even cover pairs tie
    · exact h₁ n m P (by omega) (by omega) even cover pairs
        (fun a b hne he => tie ⟨a,b,hne,he⟩)

end OMA.R_g_condorcet_dimension_4_or_5_R1_H2_R1

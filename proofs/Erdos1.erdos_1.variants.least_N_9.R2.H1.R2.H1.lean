import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R2

open Finset Erdos1

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R2.H1 := by
  intro B hB hn
  let L := B.filter (fun x => 64 < x)
  let S := B.filter (fun x => ¬ 64 < x)
  let d := fun x : ℕ => min x (128 - x)
  let k := L.card / 2
  let P := L.powersetCard k ×ˢ S.powerset
  have split : L.card + S.card = B.card :=
    card_filter_add_card_filter_not (s := B) (fun x => 64 < x)
  have count : ∀ i j : Fin 10, i.val + j.val ≤ 9 →
      (i.val + j.val).choose ((i.val + j.val) / 2) ≤
        i.val.choose (i.val / 2) * 2 ^ j.val := by decide +kernel
  have lower : B.card.choose (B.card / 2) ≤ P.card := by
    rw [← split, card_product, card_powersetCard, card_powerset]
    exact count ⟨L.card, by omega⟩ ⟨S.card, by omega⟩ (by simp only; omega)
  let U := fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2
  have parts (p : Finset ℕ × Finset ℕ) (hp : p ∈ P) :
      p.1 ⊆ L ∧ p.1.card = k ∧ p.2 ⊆ S := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact ⟨(mem_powersetCard.mp a).1, (mem_powersetCard.mp a).2, mem_powerset.mp b⟩
  have sub (p : Finset ℕ × Finset ℕ) (hp : p ∈ P) : U p ∈ B.powerset := by
    obtain ⟨a,_,b⟩ := parts p hp
    exact mem_powerset.mpr (union_subset (a.trans (filter_subset _ _))
      (b.trans (filter_subset _ _)))
  -- Translate all sums by the same offset to make both endpoints nonnegative.
  let f := fun p => (U p).sum id + L.sum d
  apply lower.trans
  change P.card ≤ B.sum d + 1
  have size : (Icc (k * 128) (k * 128 + B.sum d)).card = B.sum d + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [← size]
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨a,c,b⟩ := parts p hp
    have dis : Disjoint p.1 p.2 := Disjoint.mono a b
      (disjoint_filter_filter_not _ _ _)
    have big : p.1.sum id + p.1.sum d = k * 128 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ p.1, 128 := by
          apply sum_congr rfl
          intro x hx
          obtain ⟨hb,hl⟩ := mem_filter.mp (a hx)
          have := (mem_Icc.mp (hB.1 hb)).2
          dsimp [id, d]
          omega
        _ = _ := by simp [c]
    have small : p.2.sum id = p.2.sum d := by
      apply sum_congr rfl
      intro x hx
      have := (mem_filter.mp (b hx)).2
      dsimp [id, d]
      omega
    have total : L.sum d + S.sum d = B.sum d :=
      sum_filter_add_sum_filter_not B (fun x => 64 < x) d
    have al := sum_le_sum_of_subset a (f := d)
    have bs := sum_le_sum_of_subset b (f := d)
    apply mem_Icc.mpr
    dsimp [f, U]
    rw [sum_union dis, small]
    constructor
    · rw [← big]
      exact Nat.add_le_add (Nat.le_add_right _ _) al
    · rw [← big, ← total, add_comm (L.sum d) (S.sum d), ← add_assoc]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_add_right _ _) bs) _
  · intro p hp q hq he
    have eq : U p = U q := congrArg Subtype.val
      (@hB.2 ⟨U p, sub p hp⟩ ⟨U q, sub q hq⟩ (Nat.add_right_cancel he))
    obtain ⟨a,_,b⟩ := parts p hp
    obtain ⟨c,_,e⟩ := parts q hq
    apply Prod.ext <;> ext x <;> have hx := Finset.ext_iff.mp eq x <;>
      simp only [U, mem_union] at hx <;>
      simp only [L, S, subset_iff, mem_filter] at a b c e <;> grind

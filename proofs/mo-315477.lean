import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477 in
theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  let c : Grid m n := (0, 0)
  let a : Grid m n := (0, 1)
  let b : Grid m n := (1, 0)
  have hca : c ≠ a := by simp [c, a, Prod.ext_iff, Fin.ext_iff]
  have hcb : c ≠ b := by simp [c, b, Prod.ext_iff, Fin.ext_iff]
  have hab : a ≠ b := by simp [a, b, Prod.ext_iff, Fin.ext_iff]
  have hAdj : ∀ y, Adjacent c y ↔ y = a ∨ y = b := by
    rintro ⟨y1, y2⟩
    simp only [Adjacent, c, a, b, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    constructor <;> intro h <;> omega
  clear_value c a b
  obtain ⟨U, hUd⟩ : ∃ U : Finset (Grid m n), U = Finset.univ \ {c, a, b} := ⟨_, rfl⟩
  have h3 : ({c, a, b} : Finset (Grid m n)).card = 3 :=
    Finset.card_eq_three.2 ⟨c, a, b, hca, hcb, hab, rfl⟩
  have hU : U.card = (m + 2) * (n + 2) - 3 := by
    rw [hUd, Finset.card_univ_sdiff, h3, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs' : ∀ s ∈ U.powersetCard k, ∀ y ∈ s, y ≠ c ∧ y ≠ a ∧ y ≠ b := fun s hs y hy => by
    simpa [hUd] using (Finset.mem_powersetCard.1 hs).1 hy
  have hfr : ∀ x ∈ ({a, b} : Finset (Grid m n)), ∀ s ∈ U.powersetCard k,
      c ≠ x ∧ c ∉ s ∧ x ∉ s := by
    intro x hx s hs
    have h := hs' s hs
    have hx' : x = a ∨ x = b := by simpa using hx
    refine ⟨by rcases hx' with rfl | rfl <;> assumption, fun h1 => (h _ h1).1 rfl, fun h1 => ?_⟩
    rcases hx' with rfl | rfl
    exacts [(h _ h1).2.1 rfl, (h _ h1).2.2 rfl]
  have hnb : ∀ x ∈ ({a, b} : Finset (Grid m n)), ∀ s ∈ U.powersetCard k, ∀ y,
      y ∈ insert c (insert x s) ∧ Adjacent c y ↔ y = x := by
    intro x hx s hs y
    have h := hs' s hs y
    have hx' : x = a ∨ x = b := by simpa using hx
    simp only [Finset.mem_insert, hAdj]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact (h2.elim (fun h3 => hca (h1.symm.trans h3)) fun h3 => hcb (h1.symm.trans h3)).elim
      · exact h1
      · exact (h2.elim (fun h3 => (h h1).2.1 h3) fun h3 => (h h1).2.2 h3).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), hx'⟩
  have hsubP : evenSubsets m n (k + 2) ⊆ Finset.univ.powersetCard (k + 2) := fun t ht => by
    simp only [evenSubsets, Finset.mem_filter] at ht
    exact ht.1
  have key : (({a, b} : Finset (Grid m n)) ×ˢ U.powersetCard k).card ≤
      (Finset.univ.powersetCard (k + 2) \ evenSubsets m n (k + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => insert c (insert p.1 p.2)) ?_ ?_
    · rintro ⟨x, s⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product] at hp
      obtain ⟨hx, hs⟩ := hp
      obtain ⟨hcx, hcs, hxs⟩ := hfr x hx s hs
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, fun hev => ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hcx, hcs]), Finset.card_insert_of_notMem hxs,
          (Finset.mem_powersetCard.1 hs).2]
      · simp only [evenSubsets, Finset.mem_filter] at hev
        have h1 := hev.2 c (Finset.mem_insert_self _ _)
        rw [Finset.card_eq_one.2 ⟨x, Finset.ext fun y => ?_⟩] at h1
        · exact Nat.not_even_one h1
        · simp only [Finset.mem_filter, Finset.mem_singleton]
          exact hnb x hx s hs y
    · rintro ⟨x, s⟩ hp ⟨y, t⟩ hq heq
      simp only [Finset.mem_coe, Finset.mem_product] at hp hq
      obtain ⟨hx, hs⟩ := hp
      obtain ⟨hy, ht⟩ := hq
      have heq : insert c (insert x s) = insert c (insert y t) := heq
      obtain ⟨hcx, hcs, hxs⟩ := hfr x hx s hs
      obtain ⟨hcy, hct, hyt⟩ := hfr y hy t ht
      have hxy : x = y := (hnb y hy t ht x).1 ⟨by rw [← heq]; simp, (hAdj x).2 (by simpa using hx)⟩
      subst hxy
      have e : ∀ u : Finset (Grid m n), c ∉ u → x ∉ u → ((insert c (insert x u)).erase c).erase x = u :=
        fun u h1 h2 => by rw [Finset.erase_insert (by simp [hcx, h1]), Finset.erase_insert h2]
      congr 1
      rw [← e s hcs hxs, ← e t hct hyt, heq]
  have hT : (({a, b} : Finset (Grid m n)) ×ˢ U.powersetCard k).card =
      2 * ((m + 2) * (n + 2) - 3).choose k := by
    rw [Finset.card_product, Finset.card_pair hab, Finset.card_powersetCard, hU]
  have hP : (Finset.univ.powersetCard (k + 2) : Finset (Finset (Grid m n))).card =
      ((m + 2) * (n + 2)).choose (k + 2) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have h2 := Finset.card_le_card hsubP
  rw [Finset.card_sdiff_of_subset hsubP, hT, hP] at key
  rw [hP] at h2
  omega

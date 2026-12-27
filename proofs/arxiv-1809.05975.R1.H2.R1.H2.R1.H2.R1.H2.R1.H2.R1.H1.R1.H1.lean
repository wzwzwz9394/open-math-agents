import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The planarity library below is adapted from planar-list-colouring.
-- Copyright (c) 2026 Juan Pablo Traverso Gianini.
-- Apache-2.0, as described in the repository LICENSE.
-- Source: https://github.com/jtraverso/planar-list-colouring/tree/5b262124ae6c99661cf1e75bd0351cc7faab80c5
-- Changes: combined modules, removed redundant imports, and ported to Lean 4.33.1.


-- Reference module LeanPool/K5MinorFreeChoosability/Planar/Orbits.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {α : Type*}

noncomputable def numClasses (s : Setoid α) : ℕ := Nat.card (Quotient s)

def addPairSetoid (s : Setoid α) (x y : α) : Setoid α where
  r a b := s a b ∨ (s a x ∧ s y b) ∨ (s a y ∧ s x b)
  iseqv := by
    refine ⟨fun a => Or.inl (s.refl a), ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (s.symm h)
      · exact Or.inr (Or.inr ⟨s.symm h2, s.symm h1⟩)
      · exact Or.inr (Or.inl ⟨s.symm h2, s.symm h1⟩)
    · rintro a b c (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
      · exact Or.inl (s.trans h k)
      · exact Or.inr (Or.inl ⟨s.trans h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨s.trans h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, s.trans h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (s.trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, s.trans h2 k⟩)
      · exact Or.inl (s.trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)

theorem addPairSetoid_of_rel {s : Setoid α} {x y a b : α} (h : s a b) :
    addPairSetoid s x y a b := Or.inl h

theorem addPairSetoid_pair (s : Setoid α) (x y : α) : addPairSetoid s x y x y :=
  Or.inr (Or.inl ⟨s.refl x, s.refl y⟩)

theorem numClasses_congr {s t : Setoid α} (h : ∀ a b, s a b ↔ t a b) :
    numClasses s = numClasses t := by
  have : s = t := Setoid.ext h
  subst this; rfl

theorem numClasses_le_of_le [Finite α] {s t : Setoid α} (h : ∀ a b, s a b → t a b) :
    numClasses t ≤ numClasses s := by
  refine Nat.card_le_card_of_surjective
    (Quotient.lift (fun a => Quotient.mk t a) (fun a b hab => Quotient.sound (h a b hab))) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk s a, rfl⟩

theorem numClasses_le_card [Finite α] (s : Setoid α) : numClasses s ≤ Nat.card α :=
  Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective

theorem numClasses_congr_equiv {β : Type*} {s : Setoid α} {t : Setoid β} (e : α ≃ β)
    (h : ∀ a b, s a b ↔ t (e a) (e b)) : numClasses s = numClasses t :=
  Nat.card_congr (Quotient.congr e h)

private theorem injOn_lift_addPair (s : Setoid α) (x y : α) :
    Set.InjOn (Quotient.lift (fun a => Quotient.mk (addPairSetoid s x y) a)
      (fun _ _ hab => Quotient.sound (Or.inl hab)) : Quotient s → _)
      {q | q ≠ Quotient.mk s y} := by
  intro p hp q hq hpq
  induction p using Quotient.inductionOn with
  | h a =>
  induction q using Quotient.inductionOn with
  | h b =>
  simp only [Set.mem_ofPred_eq, ne_eq] at hp hq
  have hab : addPairSetoid s x y a b := Quotient.exact hpq
  rcases hab with h | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Quotient.sound h
  · exact absurd (Quotient.sound (s.symm h2)) hq
  · exact absurd (Quotient.sound h1) hp

theorem numClasses_le_addPair_succ [Finite α] (s : Setoid α) (x y : α) :
    numClasses s ≤ numClasses (addPairSetoid s x y) + 1 := by
  classical
  have := Fintype.ofFinite α
  set f := (Quotient.lift (fun a => Quotient.mk (addPairSetoid s x y) a)
      (fun a b hab => Quotient.sound (Or.inl hab)) : Quotient s → _) with hf
  have hinj : Set.InjOn f ↑(Finset.univ.erase (Quotient.mk s y)) := by
    intro p hp q hq hpq
    exact injOn_lift_addPair s x y (by simpa using hp) (by simpa using hq) hpq
  have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ] at h1
  simp only [numClasses, Nat.card_eq_fintype_card]
  omega

theorem numClasses_addPair_of_not [Finite α] {s : Setoid α} {x y : α} (hxy : ¬ s x y) :
    numClasses s = numClasses (addPairSetoid s x y) + 1 := by
  classical
  have := Fintype.ofFinite α
  set f := (Quotient.lift (fun a => Quotient.mk (addPairSetoid s x y) a)
      (fun a b hab => Quotient.sound (Or.inl hab)) : Quotient s → _) with hf
  have hinj : Set.InjOn f ↑(Finset.univ.erase (Quotient.mk s y)) := by
    intro p hp q hq hpq
    exact injOn_lift_addPair s x y (by simpa using hp) (by simpa using hq) hpq
  have himg : (Finset.univ.erase (Quotient.mk s y)).image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
    rw [Finset.mem_image]
    by_cases ha : Quotient.mk s a = Quotient.mk s y
    · refine ⟨Quotient.mk s x, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨fun h => hxy (Quotient.exact h), Finset.mem_univ _⟩
      · have hay : s a y := Quotient.exact ha
        exact Quotient.sound (Or.inr (Or.inl ⟨s.refl x, s.symm hay⟩))
    · exact ⟨Quotient.mk s a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩, rfl⟩
  have h1 := Finset.card_image_of_injOn hinj
  rw [himg, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ] at h1
  have hpos : 0 < Fintype.card (Quotient s) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk s x⟩
  simp only [numClasses, Nat.card_eq_fintype_card]
  omega

theorem mul_numClasses_le [Finite α] (s : Setoid α) (k : ℕ)
    (hk : ∀ a, k ≤ Nat.card {b // s a b}) : k * numClasses s ≤ Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk s) (s := (Finset.univ : Finset α)) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hfib : ∀ q : Quotient s, k ≤ (Finset.univ.filter fun a => Quotient.mk s a = q).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
    refine le_trans (hk a) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact Quotient.sound (s.symm hb)
  have : ∑ q : Quotient s, k ≤ ∑ q : Quotient s,
      (Finset.univ.filter fun a => Quotient.mk s a = q).card :=
    Finset.sum_le_sum fun q _ => hfib q
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  simp only [numClasses, Nat.card_eq_fintype_card]
  rw [Finset.card_univ] at hsum
  rw [mul_comm]
  omega

theorem numClasses_eq_restrict (s : Setoid α) (p : α → Prop) (t : Setoid (Subtype p))
    (ht : ∀ a b : Subtype p, t a b ↔ s a b) (hout : ∀ a b, ¬ p a → s a b → a = b)
    [Finite α] :
    numClasses s = numClasses t + Nat.card {x // ¬ p x} := by
  classical
  let g : Quotient t ⊕ {x // ¬ p x} → Quotient s := fun
    | Sum.inl q => Quotient.lift (fun a : Subtype p => Quotient.mk s a.1)
        (fun a b hab => Quotient.sound ((ht a b).1 hab)) q
    | Sum.inr x => Quotient.mk s x.1
  have hg : Function.Bijective g := by
    constructor
    · rintro (q | x) (q' | x') h
      · induction q using Quotient.inductionOn with
        | h a =>
        induction q' using Quotient.inductionOn with
        | h b =>
        exact congrArg Sum.inl (Quotient.sound ((ht a b).2 (Quotient.exact h)))
      · induction q using Quotient.inductionOn with
        | h a =>
        have h' : s x'.1 a.1 := s.symm (Quotient.exact h)
        exact absurd (hout _ _ x'.2 h' ▸ a.2) x'.2
      · induction q' using Quotient.inductionOn with
        | h a =>
        have h' : s x.1 a.1 := Quotient.exact h
        exact absurd (hout _ _ x.2 h' ▸ a.2) x.2
      · have h' : s x.1 x'.1 := Quotient.exact h
        exact congrArg Sum.inr (Subtype.ext (hout _ _ x.2 h'))
    · intro q
      induction q using Quotient.inductionOn with
      | h a =>
      by_cases ha : p a
      · exact ⟨Sum.inl (Quotient.mk t ⟨a, ha⟩), rfl⟩
      · exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  have := Fintype.ofFinite α
  have h1 := Nat.card_eq_of_bijective g hg
  rw [Nat.card_sum] at h1
  exact h1.symm

noncomputable def cycleCount (π : Perm α) : ℕ := numClasses (SameCycle.setoid π)

theorem sameCycle_of_step (s : Setoid α) {π : Perm α} (h : ∀ z, s z (π z)) {a b : α}
    (hab : SameCycle π a b) : s a b := by
  obtain ⟨i, rfl⟩ := hab
  induction i using Int.induction_on with
  | zero => exact s.refl a
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact s.trans ih (h _)
  | pred i ih =>
    have h2 := h ((π ^ (-(i : ℤ) - 1)) a)
    rw [← Perm.mul_apply, ← zpow_one_add] at h2
    rw [show (1 : ℤ) + (-(i : ℤ) - 1) = -i by ring] at h2
    exact s.trans ih (s.symm h2)

variable [DecidableEq α]

theorem sameCycle_le_addPair_mulSwap (π : Perm α) (x y : α) {a b : α}
    (h : SameCycle π a b) : addPairSetoid (SameCycle.setoid (π * swap x y)) x y a b := by
  refine sameCycle_of_step _ (fun z => ?_) h
  by_cases hzx : z = x
  · subst hzx
    refine Or.inr (Or.inl ⟨SameCycle.refl _ _, ?_⟩)
    have : π z = (π * swap z y) y := by simp
    rw [this]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)
  by_cases hzy : z = y
  · subst hzy
    refine Or.inr (Or.inr ⟨SameCycle.refl _ _, ?_⟩)
    have : π z = (π * swap x z) x := by simp
    rw [this]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)
  · refine Or.inl ?_
    have : π z = (π * swap x y) z := by simp [swap_apply_of_ne_of_ne hzx hzy]
    rw [this]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)

theorem sameCycle_of_sameCycle_mulSwap {π : Perm α} {x y : α} (hxy : SameCycle π x y)
    {a b : α} (h : SameCycle (π * swap x y) a b) : SameCycle π a b := by
  refine sameCycle_of_step (SameCycle.setoid π) (fun z => ?_) h
  change SameCycle π z ((π * swap x y) z)
  by_cases hzx : z = x
  · subst hzx
    simp only [Perm.mul_apply, swap_apply_left]
    exact hxy.trans ((sameCycle_apply_right).2 (SameCycle.refl _ _))
  by_cases hzy : z = y
  · subst hzy
    simp only [Perm.mul_apply, swap_apply_right]
    exact hxy.symm.trans ((sameCycle_apply_right).2 (SameCycle.refl _ _))
  · simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hzy]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)

theorem mulSwap_mulSwap (π : Perm α) (x y : α) : π * swap x y * swap x y = π := by
  rw [mul_assoc, swap_mul_self, mul_one]

theorem pow_mulSwap_apply (π : Perm α) (x y : α) (m : ℕ)
    (hm : ∀ i, 0 < i → i < m → (π ^ i) x ≠ x ∧ (π ^ i) x ≠ y) :
    ∀ j, 0 < j → j ≤ m → ((π * swap x y) ^ j) y = (π ^ j) x := by
  intro j hj hjm
  induction j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [pow_succ', Perm.mul_apply, ih hj0 (by omega), pow_succ' π, Perm.mul_apply π]
      obtain ⟨h1, h2⟩ := hm j hj0 (by omega)
      simp [swap_apply_of_ne_of_ne h1 h2]

omit [DecidableEq α] in
private theorem exists_min_pow (π : Perm α) [Finite α] (x t : α) (ht : SameCycle π x t) :
    ∃ m, 0 < m ∧ (π ^ m) x = t ∧ ∀ i, 0 < i → i < m → (π ^ i) x ≠ t := by
  classical
  have hex : ∃ m, 0 < m ∧ (π ^ m) x = t := by
    obtain ⟨i, hi⟩ := ht.exists_nat_pow_eq
    refine ⟨i + orderOf π, ?_, ?_⟩
    · have := orderOf_pos π
      omega
    · rw [add_comm, pow_add, pow_orderOf_eq_one, one_mul, hi]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i hi hlt heq
  exact Nat.find_min hex hlt ⟨hi, heq⟩

theorem sameCycle_mulSwap_of_not [Finite α] {π : Perm α} {x y : α}
    (h : ¬ SameCycle π x y) : SameCycle (π * swap x y) x y := by
  obtain ⟨m, hm0, hmx, hmin⟩ := exists_min_pow π x x (SameCycle.refl _ _)
  have key := pow_mulSwap_apply π x y m (fun i hi hlt => ⟨hmin i hi hlt, fun he =>
    h (he ▸ ⟨(i : ℤ), by simp⟩)⟩) m hm0 le_rfl
  rw [hmx] at key
  have h2 : SameCycle (π * swap x y) y x := ⟨(m : ℤ), by simpa using key⟩
  exact h2.symm

omit [DecidableEq α] in
private theorem pow_apply_mod {π : Perm α} {y : α} {m : ℕ} (hm : (π ^ m) y = y) (k : ℕ) :
    (π ^ k) y = (π ^ (k % m)) y := by
  conv_lhs => rw [← Nat.mod_add_div k m, pow_add, Perm.mul_apply, pow_mul]
  congr 1
  induction k / m with
  | zero => simp
  | succ n ih => rw [pow_succ, Perm.mul_apply, hm, ih]

theorem not_sameCycle_mulSwap_of_sameCycle [Finite α] {π : Perm α} {x y : α} (hne : x ≠ y)
    (h : SameCycle π x y) : ¬ SameCycle (π * swap x y) x y := by
  obtain ⟨m, hm0, hmy, hmin⟩ := exists_min_pow π x y h
  have hnx : ∀ i, 0 < i → i < m → (π ^ i) x ≠ x := by
    intro i hi hlt he
    apply hmin (m - i) (by omega) (by omega)
    have : (π ^ m) x = (π ^ (m - i)) ((π ^ i) x) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
    rw [he] at this
    rw [← this, hmy]
  have key := pow_mulSwap_apply π x y m (fun i hi hlt => ⟨hnx i hi hlt, hmin i hi hlt⟩)
  have hper : ((π * swap x y) ^ m) y = y := by rw [key m hm0 le_rfl, hmy]
  intro hs
  obtain ⟨k, hk⟩ := hs.symm.exists_nat_pow_eq
  rw [pow_apply_mod hper] at hk
  have hlt : k % m < m := Nat.mod_lt _ hm0
  rcases Nat.eq_zero_or_pos (k % m) with h0 | h0
  · rw [h0] at hk
    exact hne (by simpa using hk.symm)
  · rw [key _ h0 hlt.le] at hk
    exact hnx _ h0 hlt hk

theorem cycleCount_mul_swap_of_sameCycle [Finite α] {π : Perm α} {x y : α} (hne : x ≠ y)
    (h : SameCycle π x y) : cycleCount (π * swap x y) = cycleCount π + 1 := by
  have hn := not_sameCycle_mulSwap_of_sameCycle hne h
  have hiff : ∀ a b, SameCycle.setoid π a b ↔
      addPairSetoid (SameCycle.setoid (π * swap x y)) x y a b := by
    intro a b
    refine ⟨sameCycle_le_addPair_mulSwap π x y, ?_⟩
    rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact sameCycle_of_sameCycle_mulSwap h k
    · exact ((sameCycle_of_sameCycle_mulSwap h k1).trans h).trans
        (sameCycle_of_sameCycle_mulSwap h k2)
    · exact ((sameCycle_of_sameCycle_mulSwap h k1).trans h.symm).trans
        (sameCycle_of_sameCycle_mulSwap h k2)
  unfold cycleCount
  rw [numClasses_congr hiff,
    numClasses_addPair_of_not (s := SameCycle.setoid (π * swap x y)) hn]

theorem cycleCount_mul_swap_of_not_sameCycle [Finite α] {π : Perm α} {x y : α}
    (h : ¬ SameCycle π x y) : cycleCount (π * swap x y) + 1 = cycleCount π := by
  have hs := sameCycle_mulSwap_of_not h
  have hle : ∀ {a b}, SameCycle π a b → SameCycle (π * swap x y) a b := by
    intro a b k
    have k' : SameCycle (π * swap x y * swap x y) a b := by rwa [mulSwap_mulSwap]
    exact sameCycle_of_sameCycle_mulSwap hs k'
  have hiff : ∀ a b, SameCycle.setoid (π * swap x y) a b ↔
      addPairSetoid (SameCycle.setoid π) x y a b := by
    intro a b
    constructor
    · intro k
      have := sameCycle_le_addPair_mulSwap (π * swap x y) x y k
      rwa [mulSwap_mulSwap] at this
    · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
      · exact hle k
      · exact ((hle k1).trans hs).trans (hle k2)
      · exact ((hle k1).trans hs.symm).trans (hle k2)
  unfold cycleCount
  rw [numClasses_congr hiff, numClasses_addPair_of_not (s := SameCycle.setoid π) h]

omit [DecidableEq α] in
theorem cycleCount_le_card [Finite α] (π : Perm α) : cycleCount π ≤ Nat.card α :=
  numClasses_le_card _

omit [DecidableEq α] in

theorem cycleCount_one : cycleCount (1 : Perm α) = Nat.card α := by
  unfold cycleCount numClasses
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift id ?_) ⟨?_, ?_⟩)
  · intro a b h
    obtain ⟨i, hi⟩ := h
    simpa using hi
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (show SameCycle 1 a b from ⟨0, by simpa using hpq⟩)
  · intro a
    exact ⟨Quotient.mk _ a, rfl⟩

def removeFromCycle (π : Perm α) (z : α) : Perm α := π * swap (π⁻¹ z) z

theorem removeFromCycle_apply_self (π : Perm α) (z : α) : removeFromCycle π z z = z := by
  simp [removeFromCycle]

theorem removeFromCycle_apply (π : Perm α) {z u : α} (huz : u ≠ z) :
    removeFromCycle π z u = if π u = z then π z else π u := by
  unfold removeFromCycle
  by_cases hu : u = π⁻¹ z
  · subst hu
    simp
  · have hne : π u ≠ z := fun h => hu (by rw [← h]; simp)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hu huz]
    simp [hne]

theorem sameCycle_removeFromCycle {π : Perm α} {z u v : α} (hu : u ≠ z)
    (hv : v ≠ z) (h : SameCycle π u v) : SameCycle (removeFromCycle π z) u v := by
  have h' := sameCycle_le_addPair_mulSwap π (π⁻¹ z) z h
  have hfix : ∀ w, SameCycle (removeFromCycle π z) z w → w = z := fun w hw =>
    (hw.eq_of_left (removeFromCycle_apply_self π z)).symm
  rcases h' with k | ⟨_, k2⟩ | ⟨k1, _⟩
  · exact k
  · exact absurd (hfix v k2) hv
  · exact absurd (hfix u k1.symm) hu

theorem removeFromCycle_eq_of_fixed {π : Perm α} {z : α} (hz : π⁻¹ z = z) :
    removeFromCycle π z = π := by
  rw [removeFromCycle, hz, swap_self]
  exact mul_one π

omit [DecidableEq α] in
theorem sameCycle_inv_apply_self (π : Perm α) (z : α) : SameCycle π (π⁻¹ z) z :=
  ⟨1, by simp⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Planar/Hypermap.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {D : Type*}

def compSetoid (σ α : Perm D) : Setoid D where
  r := Relation.EqvGen (fun a b => b = σ a ∨ b = α a)
  iseqv := Relation.EqvGen.is_equivalence _

noncomputable def numComponents (σ α : Perm D) : ℕ := numClasses (compSetoid σ α)

noncomputable def eulerDefect (σ α : Perm D) : ℤ :=
  (Nat.card D : ℤ) + 2 * (numComponents σ α : ℤ) - cycleCount σ - cycleCount α -
    cycleCount (σ * α)

theorem compSetoid_le (r : Setoid D) {σ α : Perm D} (hσ : ∀ z, r z (σ z))
    (hα : ∀ z, r z (α z)) {a b : D} (h : compSetoid σ α a b) : r a b := by
  change Relation.EqvGen _ a b at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact hσ x
    · exact hα x
  | refl x => exact r.refl x
  | symm x y _ ih => exact r.symm ih
  | trans x y z _ _ ih1 ih2 => exact r.trans ih1 ih2

theorem compSetoid_left (σ α : Perm D) (z : D) : compSetoid σ α z (σ z) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem compSetoid_right (σ α : Perm D) (z : D) : compSetoid σ α z (α z) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

theorem compSetoid_of_sameCycle_left {σ α : Perm D} {a b : D} (h : SameCycle σ a b) :
    compSetoid σ α a b :=
  sameCycle_of_step _ (compSetoid_left σ α) h

theorem compSetoid_of_sameCycle_right {σ α : Perm D} {a b : D} (h : SameCycle α a b) :
    compSetoid σ α a b :=
  sameCycle_of_step _ (compSetoid_right σ α) h

theorem compSetoid_of_sameCycle_mul {σ α : Perm D} {a b : D} (h : SameCycle (σ * α) a b) :
    compSetoid σ α a b :=
  sameCycle_of_step _ (fun z => (compSetoid σ α).trans (compSetoid_right σ α z)
    (compSetoid_left σ α (α z))) h

section Swap

variable [DecidableEq D]

theorem addPair_apply_of_mulSwap (s : Setoid D) (π : Perm D) (x y : D)
    (h : ∀ z, s z ((π * swap x y) z)) (z : D) : addPairSetoid s x y z (π z) := by
  by_cases hzx : z = x
  · subst hzx
    refine Or.inr (Or.inl ⟨s.refl _, ?_⟩)
    simpa using h y
  by_cases hzy : z = y
  · subst hzy
    refine Or.inr (Or.inr ⟨s.refl _, ?_⟩)
    simpa using h x
  · refine Or.inl ?_
    simpa [swap_apply_of_ne_of_ne hzx hzy] using h z

theorem rel_apply_of_mulSwap (s : Setoid D) (π : Perm D) (x y : D)
    (h : ∀ z, s z ((π * swap x y) z)) (hxy : s x y) (z : D) : s z (π z) := by
  rcases addPair_apply_of_mulSwap s π x y h z with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact k
  · exact s.trans (s.trans k1 hxy) k2
  · exact s.trans (s.trans k1 (s.symm hxy)) k2

variable [Finite D]

theorem eulerDefect_le_of_step {σ α σ' α' : Perm D} {a b x y : D} (hab : a ≠ b)
    (hc : cycleCount σ' + cycleCount α' = cycleCount σ + cycleCount α + 1)
    (hφ : σ' * α' = σ * α * swap a b)
    (hK1 : ∀ u v, compSetoid σ α u v → addPairSetoid (compSetoid σ' α') x y u v)
    (hK2 : compSetoid σ' α' a b → ∀ u v, compSetoid σ α u v → compSetoid σ' α' u v) :
    eulerDefect σ' α' ≤ eulerDefect σ α := by
  have hK : numComponents σ' α' ≤ numComponents σ α + 1 := by
    have h1 := numClasses_le_addPair_succ (compSetoid σ' α') x y
    have h2 := numClasses_le_of_le hK1
    unfold numComponents
    omega
  unfold eulerDefect
  by_cases hs : SameCycle (σ * α) a b
  · have h1 := cycleCount_mul_swap_of_sameCycle hab hs
    rw [hφ, h1]
    push_cast
    omega
  · have h1 := cycleCount_mul_swap_of_not_sameCycle hs
    have hs' : SameCycle (σ' * α') a b := hφ ▸ sameCycle_mulSwap_of_not hs
    have hK' : numComponents σ' α' ≤ numComponents σ α :=
      numClasses_le_of_le (hK2 (compSetoid_of_sameCycle_mul hs'))
    rw [hφ]
    omega

theorem eulerDefect_mul_swap_right {σ α : Perm D} {x y : D} (hne : x ≠ y)
    (h : SameCycle α x y) : eulerDefect σ (α * swap x y) ≤ eulerDefect σ α := by
  refine eulerDefect_le_of_step (a := x) (b := y) (x := x) (y := y) hne ?_ (mul_assoc _ _ _)
    ?_ ?_
  · rw [cycleCount_mul_swap_of_sameCycle hne h]
    ring
  · intro u v huv
    exact compSetoid_le _ (fun z => Or.inl (compSetoid_left _ _ z))
      (addPair_apply_of_mulSwap _ α x y (compSetoid_right _ _)) huv
  · intro hxy u v huv
    exact compSetoid_le _ (compSetoid_left _ _)
      (rel_apply_of_mulSwap _ α x y (compSetoid_right _ _) hxy) huv

theorem eulerDefect_mul_swap_left {σ α : Perm D} {x y : D} (hne : x ≠ y)
    (h : SameCycle σ x y) : eulerDefect (σ * swap x y) α ≤ eulerDefect σ α := by
  have hab : α⁻¹ x ≠ α⁻¹ y := fun e => hne (by simpa using congrArg α e)
  refine eulerDefect_le_of_step (a := α⁻¹ x) (b := α⁻¹ y) (x := x) (y := y) hab ?_ ?_ ?_ ?_
  · rw [cycleCount_mul_swap_of_sameCycle hne h]
    ring
  · rw [swap_apply_apply, inv_inv]
    group
  · intro u v huv
    exact compSetoid_le _ (addPair_apply_of_mulSwap _ σ x y (compSetoid_left _ _))
      (fun z => Or.inl (compSetoid_right _ _ z)) huv
  · intro hab' u v huv
    have hxy : compSetoid (σ * swap x y) α x y := by
      have h1 := compSetoid_right (σ * swap x y) α (α⁻¹ x)
      have h2 := compSetoid_right (σ * swap x y) α (α⁻¹ y)
      rw [show α (α⁻¹ x) = x by simp] at h1
      rw [show α (α⁻¹ y) = y by simp] at h2
      exact (compSetoid _ _).trans ((compSetoid _ _).trans ((compSetoid _ _).symm h1) hab') h2
    exact compSetoid_le _ (rel_apply_of_mulSwap _ σ x y (compSetoid_left _ _) hxy)
      (compSetoid_right _ _) huv

theorem eulerDefect_removeFromCycle (σ α : Perm D) (z : D) :
    eulerDefect (removeFromCycle σ z) α ≤ eulerDefect σ α := by
  by_cases hz : σ⁻¹ z = z
  · rw [removeFromCycle_eq_of_fixed hz]
  · exact eulerDefect_mul_swap_left hz (sameCycle_inv_apply_self σ z)

theorem eulerDefect_merge {σ α : Perm D} {x y : D} (hne : x ≠ y) (hαx : α x = y)
    (hαy : α y = x) (h : ¬ SameCycle σ x y) :
    eulerDefect (σ * swap x y) (α * swap x y) ≤ eulerDefect σ α := by
  have hc1 := cycleCount_mul_swap_of_not_sameCycle h
  have hαs : SameCycle α x y := ⟨1, by simp [hαx]⟩
  have hc2 := cycleCount_mul_swap_of_sameCycle hne hαs
  have hφ : σ * swap x y * (α * swap x y) = σ * α := by
    ext z
    simp only [Perm.mul_apply]
    by_cases hzx : z = x
    · subst hzx; simp [hαx, hαy]
    by_cases hzy : z = y
    · subst hzy; simp [hαx, hαy]
    have h1 : α z ≠ x := fun e => hzy (α.injective (e.trans hαy.symm))
    have h2 : α z ≠ y := fun e => hzx (α.injective (e.trans hαx.symm))
    rw [swap_apply_of_ne_of_ne hzx hzy, swap_apply_of_ne_of_ne h1 h2]
  have hxy : compSetoid (σ * swap x y) (α * swap x y) x y :=
    compSetoid_of_sameCycle_left (sameCycle_mulSwap_of_not h)
  have hK : numComponents (σ * swap x y) (α * swap x y) ≤ numComponents σ α := by
    refine numClasses_le_of_le (fun u v huv => ?_)
    exact compSetoid_le _ (rel_apply_of_mulSwap _ σ x y (compSetoid_left _ _) hxy)
      (rel_apply_of_mulSwap _ α x y (compSetoid_right _ _) hxy) huv
  unfold eulerDefect
  rw [hφ]
  omega

end Swap

theorem eulerDefect_one_right [Finite D] (σ : Perm D) : eulerDefect σ 1 = 0 := by
  have hK : numComponents σ 1 = cycleCount σ := by
    refine numClasses_congr (fun a b => ⟨fun h => ?_, compSetoid_of_sameCycle_left⟩)
    exact compSetoid_le (SameCycle.setoid σ) (fun z => ⟨1, by simp⟩)
      (fun z => SameCycle.refl _ _) h
  unfold eulerDefect
  rw [hK, mul_one, cycleCount_one]
  ring

theorem eulerDefect_nonneg [Finite D] (σ α : Perm D) : 0 ≤ eulerDefect σ α := by
  classical
  induction hm : Nat.card D - cycleCount α using Nat.strong_induction_on generalizing α with
  | _ m ih =>
  by_cases hα : α = 1
  · subst hα
    rw [eulerDefect_one_right]
  · obtain ⟨z, hz⟩ : ∃ z, α z ≠ z := by
      by_contra hcon
      push Not at hcon
      exact hα (Equiv.ext hcon)
    have hs : SameCycle α z (α z) := ⟨1, by simp⟩
    have hc := cycleCount_mul_swap_of_sameCycle (Ne.symm hz) hs
    have hle := cycleCount_le_card (α * swap z (α z))
    have h1 := ih (Nat.card D - cycleCount (α * swap z (α z))) (by omega) _ rfl
    exact h1.trans (eulerDefect_mul_swap_right (Ne.symm hz) hs)

theorem sameCycle_permCongr_iff {D' : Type*} (e : D ≃ D') (π : Perm D) (a b : D) :
    SameCycle π a b ↔ SameCycle (e.permCongr π) (e a) (e b) := by
  constructor
  · intro h
    have := sameCycle_of_step (Setoid.comap e (SameCycle.setoid (e.permCongr π)))
      (fun z => by
        rw [Setoid.comap_rel]
        change SameCycle _ _ _
        have : (e.permCongr π) (e z) = e (π z) := by simp [permCongr_apply]
        rw [← this]
        exact ⟨1, by simp⟩) h
    rwa [Setoid.comap_rel] at this
  · intro h
    have := sameCycle_of_step (Setoid.comap e.symm (SameCycle.setoid π))
      (fun z => by
        rw [Setoid.comap_rel]
        change SameCycle _ _ _
        rw [permCongr_apply, symm_apply_apply]
        exact ⟨1, by simp⟩) h
    rw [Setoid.comap_rel, symm_apply_apply, symm_apply_apply] at this
    exact this

theorem cycleCount_permCongr {D' : Type*} (e : D ≃ D') (π : Perm D) :
    cycleCount (e.permCongr π) = cycleCount π :=
  (numClasses_congr_equiv e (sameCycle_permCongr_iff e π)).symm

theorem compSetoid_permCongr_iff {D' : Type*} (e : D ≃ D') (σ α : Perm D) (a b : D) :
    compSetoid σ α a b ↔ compSetoid (e.permCongr σ) (e.permCongr α) (e a) (e b) := by
  constructor
  · intro h
    have := compSetoid_le (Setoid.comap e (compSetoid (e.permCongr σ) (e.permCongr α)))
      (fun z => by
        rw [Setoid.comap_rel]
        have := compSetoid_left (e.permCongr σ) (e.permCongr α) (e z)
        simpa [permCongr_apply] using this)
      (fun z => by
        rw [Setoid.comap_rel]
        have := compSetoid_right (e.permCongr σ) (e.permCongr α) (e z)
        simpa [permCongr_apply] using this) h
    rwa [Setoid.comap_rel] at this
  · intro h
    have := compSetoid_le (Setoid.comap e.symm (compSetoid σ α))
      (fun z => by
        rw [Setoid.comap_rel, permCongr_apply, symm_apply_apply]
        exact compSetoid_left σ α _)
      (fun z => by
        rw [Setoid.comap_rel, permCongr_apply, symm_apply_apply]
        exact compSetoid_right σ α _) h
    rw [Setoid.comap_rel] at this
    simpa using this

theorem eulerDefect_permCongr {D' : Type*} (e : D ≃ D') (σ α : Perm D) :
    eulerDefect (e.permCongr σ) (e.permCongr α) = eulerDefect σ α := by
  unfold eulerDefect numComponents
  rw [← permCongr_mul, cycleCount_permCongr, cycleCount_permCongr, cycleCount_permCongr,
    ← numClasses_congr_equiv e (compSetoid_permCongr_iff e σ α), Nat.card_congr e]

section Subtype

variable (p : D → Prop) [DecidablePred p]

theorem cycleCount_ofSubtype [Finite D] (π : Perm (Subtype p)) :
    cycleCount (ofSubtype π) = cycleCount π + Nat.card {x // ¬ p x} := by
  refine numClasses_eq_restrict _ p _ (fun a b => ?_) (fun a b ha h => ?_)
  · change SameCycle π a b ↔ SameCycle (ofSubtype π) a b
    conv_lhs => rw [← subtypePerm_ofSubtype π]
    exact sameCycle_subtypePerm
  · exact h.eq_of_left (ofSubtype_apply_of_not_mem π ha)

theorem compSetoid_ofSubtype_iff (σ α : Perm (Subtype p)) (a b : Subtype p) :
    compSetoid σ α a b ↔ compSetoid (ofSubtype σ) (ofSubtype α) a.1 b.1 := by
  constructor
  · intro h
    have := compSetoid_le (Setoid.comap Subtype.val (compSetoid (ofSubtype σ) (ofSubtype α)))
      (fun z => by
        rw [Setoid.comap_rel, ← ofSubtype_apply_coe]
        exact compSetoid_left _ _ _)
      (fun z => by
        rw [Setoid.comap_rel, ← ofSubtype_apply_coe]
        exact compSetoid_right _ _ _) h
    rwa [Setoid.comap_rel] at this
  · intro h
    let g : D → Quotient (compSetoid σ α) ⊕ D := fun u =>
      if hu : p u then Sum.inl (Quotient.mk _ ⟨u, hu⟩) else Sum.inr u
    have key : ∀ (π : Perm (Subtype p)), (∀ z, compSetoid σ α z (π z)) →
        ∀ z, Setoid.ker g z (ofSubtype π z) := by
      intro π hπ z
      rw [Setoid.ker_def]
      by_cases hz : p z
      · have h1 : ofSubtype π z = (π ⟨z, hz⟩).1 := ofSubtype_apply_of_mem π hz
        have h2 : p (ofSubtype π z) := h1 ▸ (π ⟨z, hz⟩).2
        simp only [g, hz, h2, ↓reduceDIte]
        congr 1
        apply Quotient.sound
        have : (⟨ofSubtype π z, h2⟩ : Subtype p) = π ⟨z, hz⟩ := Subtype.ext h1
        rw [this]
        exact hπ _
      · rw [ofSubtype_apply_of_not_mem π hz]
    have := compSetoid_le (Setoid.ker g) (key σ (compSetoid_left σ α))
      (key α (compSetoid_right σ α)) h
    rw [Setoid.ker_def] at this
    simp only [g, a.2, b.2, ↓reduceDIte, Sum.inl.injEq] at this
    exact Quotient.exact this

theorem compSetoid_ofSubtype_out (σ α : Perm (Subtype p)) (u v : D) (hu : ¬ p u)
    (h : compSetoid (ofSubtype σ) (ofSubtype α) u v) : u = v := by
  have := compSetoid_le (Setoid.ker fun w => if p w then none else some w)
    (fun z => by
      rw [Setoid.ker_def]
      by_cases hz : p z
      · have h1 := ofSubtype_apply_of_mem σ hz
        have h2 : p (ofSubtype σ z) := h1 ▸ (σ ⟨z, hz⟩).2
        simp [hz, h2]
      · rw [ofSubtype_apply_of_not_mem σ hz])
    (fun z => by
      rw [Setoid.ker_def]
      by_cases hz : p z
      · have h1 := ofSubtype_apply_of_mem α hz
        have h2 : p (ofSubtype α z) := h1 ▸ (α ⟨z, hz⟩).2
        simp [hz, h2]
      · rw [ofSubtype_apply_of_not_mem α hz]) h
  rw [Setoid.ker_def] at this
  by_cases hv : p v
  · simp [hu, hv] at this
  · simpa [hu, hv] using this

theorem eulerDefect_ofSubtype [Finite D] (σ α : Perm (Subtype p)) :
    eulerDefect (ofSubtype σ) (ofSubtype α) = eulerDefect σ α := by
  have hK : numComponents (ofSubtype σ) (ofSubtype α) =
      numComponents σ α + Nat.card {x // ¬ p x} :=
    numClasses_eq_restrict _ p _ (fun a b => compSetoid_ofSubtype_iff p σ α a b)
      (compSetoid_ofSubtype_out p σ α)
  have hn : Nat.card D = Nat.card (Subtype p) + Nat.card {x // ¬ p x} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p).symm
  unfold eulerDefect
  rw [← map_mul, hK, hn, cycleCount_ofSubtype, cycleCount_ofSubtype, cycleCount_ofSubtype]
  push_cast
  ring

end Subtype

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Planar/Embedding.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} (G : SimpleGraph V)

def dartSymm : Perm G.Dart := Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

@[simp] theorem dartSymm_apply (d : G.Dart) : dartSymm G d = d.symm := rfl

structure IsRotationSystem (σ : Perm G.Dart) : Prop where
  fst_apply : ∀ d, (σ d).fst = d.fst
  sameCycle : ∀ d e : G.Dart, d.fst = e.fst → σ.SameCycle d e

structure PlaneMap where

  rot : Perm G.Dart
  isRotationSystem : IsRotationSystem G rot
  eulerDefect_eq_zero : eulerDefect rot (dartSymm G) = 0

def IsPlanar : Prop := Nonempty (PlaneMap G)

namespace PlaneMap

variable {G} (M : PlaneMap G)

def facePerm : Perm G.Dart := M.rot * dartSymm G

theorem facePerm_apply (d : G.Dart) : M.facePerm d = M.rot d.symm := rfl

def Face : Type _ := Quotient (SameCycle.setoid M.facePerm)

noncomputable def numFaces : ℕ := cycleCount M.facePerm

end PlaneMap

theorem sameCycle_dartSymm_iff {d e : G.Dart} :
    SameCycle (dartSymm G) d e ↔ e = d ∨ e = d.symm := by
  constructor
  · intro h
    have := sameCycle_of_step (Setoid.ker SimpleGraph.Dart.edge) (fun z => by
      rw [Setoid.ker_def]; simp) h
    rw [Setoid.ker_def, SimpleGraph.dart_edge_eq_iff] at this
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact ⟨1, by simp⟩

theorem card_edgeSet_eq_cycleCount : Nat.card G.edgeSet = cycleCount (dartSymm G) := by
  unfold cycleCount numClasses
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩)
    (fun a b h => ?_)) ⟨?_, ?_⟩)
  · have h' : SameCycle (dartSymm G) a b := h
    rw [sameCycle_dartSymm_iff] at h'
    rcases h' with rfl | rfl
    · rfl
    · simp
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    change SameCycle _ _ _
    have : a.edge = b.edge := congrArg Subtype.val hpq
    rw [SimpleGraph.dart_edge_eq_iff] at this
    rw [sameCycle_dartSymm_iff]
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
    exact ⟨Quotient.mk _ ⟨(x, y), he⟩, rfl⟩

theorem card_dart_eq_two_mul [Finite V] : Nat.card G.Dart = 2 * cycleCount (dartSymm G) := by
  classical
  have := Fintype.ofFinite V
  rw [← card_edgeSet_eq_cycleCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card]

theorem PlaneMap.euler [Finite V] {G : SimpleGraph V} (M : PlaneMap G) :
    (cycleCount M.rot : ℤ) - Nat.card G.edgeSet + M.numFaces =
      2 * numComponents M.rot (dartSymm G) := by
  have h := M.eulerDefect_eq_zero
  have h2 := card_dart_eq_two_mul G
  rw [card_edgeSet_eq_cycleCount]
  unfold eulerDefect at h
  unfold PlaneMap.numFaces PlaneMap.facePerm
  omega

theorem isPlanar_of_edgeless [Finite V] (h : ∀ u v, ¬ G.Adj u v) : IsPlanar G := by
  have hD : IsEmpty G.Dart := ⟨fun d => h _ _ d.adj⟩
  refine ⟨⟨1, ⟨fun d => hD.elim d, fun d => hD.elim d⟩, ?_⟩⟩
  unfold eulerDefect numComponents cycleCount numClasses
  simp [Nat.card_of_isEmpty]

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/HypermapKit.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {D : Type*}

theorem compSetoid_comm {σ α : Perm D} {a b : D} :
    compSetoid σ α a b ↔ compSetoid α σ a b := by
  constructor
  · intro h
    exact compSetoid_le (compSetoid α σ) (compSetoid_right α σ) (compSetoid_left α σ) h
  · intro h
    exact compSetoid_le (compSetoid σ α) (compSetoid_right σ α) (compSetoid_left σ α) h

theorem numComponents_comm (σ α : Perm D) : numComponents σ α = numComponents α σ :=
  numClasses_congr fun _ _ => compSetoid_comm

theorem eq_of_compSetoid_fixed {σ α : Perm D} {n u : D} (hσ : σ n = n) (hα : α n = n)
    (h : compSetoid σ α n u) : u = n := by
  have key := compSetoid_le (Setoid.ker fun w => (w = n : Prop))
    (fun z => by
      rw [Setoid.ker_def]
      exact propext ⟨fun hz => by rw [hz, hσ], fun hz => σ.injective (hz.trans hσ.symm)⟩)
    (fun z => by
      rw [Setoid.ker_def]
      exact propext ⟨fun hz => by rw [hz, hα], fun hz => α.injective (hz.trans hα.symm)⟩) h
  rw [Setoid.ker_def] at key
  exact key ▸ rfl

section Kit

variable [DecidableEq D]

theorem mulSwap_mul_eq (σ α : Perm D) (p q : D) :
    σ * swap p q * α = σ * α * swap (α⁻¹ p) (α⁻¹ q) := by
  have h := swap_apply_apply α (α⁻¹ p) (α⁻¹ q)
  rw [show α (α⁻¹ p) = p by simp, show α (α⁻¹ q) = q by simp] at h
  rw [h]
  simp [mul_assoc]

theorem eulerDefect_mulSwap_left_eq (σ α : Perm D) (p q : D) :
    eulerDefect (σ * swap p q) α = eulerDefect σ α +
      2 * ((numComponents (σ * swap p q) α : ℤ) - numComponents σ α) -
      ((cycleCount (σ * swap p q) : ℤ) - cycleCount σ) -
      ((cycleCount (σ * α * swap (α⁻¹ p) (α⁻¹ q)) : ℤ) - cycleCount (σ * α)) := by
  unfold eulerDefect
  rw [mulSwap_mul_eq]
  ring

theorem eulerDefect_mulSwap_right_eq (σ α : Perm D) (c d : D) :
    eulerDefect σ (α * swap c d) = eulerDefect σ α +
      2 * ((numComponents σ (α * swap c d) : ℤ) - numComponents σ α) -
      ((cycleCount (α * swap c d) : ℤ) - cycleCount α) -
      ((cycleCount (σ * α * swap c d) : ℤ) - cycleCount (σ * α)) := by
  unfold eulerDefect
  rw [← mul_assoc]
  ring

theorem compSetoid_mulSwap_left_le_addPair (σ α : Perm D) (p q : D) {u v : D}
    (h : compSetoid σ α u v) : addPairSetoid (compSetoid (σ * swap p q) α) p q u v :=
  compSetoid_le _ (addPair_apply_of_mulSwap _ σ p q (compSetoid_left _ _))
    (fun z => Or.inl (compSetoid_right _ _ z)) h

variable [Finite D]

theorem numComponents_mulSwap_left_le_succ (σ α : Perm D) (p q : D) :
    numComponents (σ * swap p q) α ≤ numComponents σ α + 1 := by
  have h1 := numClasses_le_addPair_succ (compSetoid (σ * swap p q) α) p q
  have h2 := numClasses_le_of_le (fun u v h => compSetoid_mulSwap_left_le_addPair σ α p q h)
  unfold numComponents
  omega

theorem numComponents_mulSwap_left_le_of_rel {σ α : Perm D} {p q : D}
    (h : compSetoid (σ * swap p q) α p q) :
    numComponents (σ * swap p q) α ≤ numComponents σ α :=
  numClasses_le_of_le fun _ _ huv =>
    compSetoid_le _ (rel_apply_of_mulSwap _ σ p q (compSetoid_left _ _) h)
      (compSetoid_right _ _) huv

theorem numComponents_mulSwap_left_of_not {σ α : Perm D} {p q : D}
    (h : ¬ compSetoid σ α p q) :
    numComponents σ α = numComponents (σ * swap p q) α + 1 := by
  have hs : ¬ SameCycle σ p q := fun hs => h (compSetoid_of_sameCycle_left hs)
  have hpq : compSetoid (σ * swap p q) α p q :=
    compSetoid_of_sameCycle_left (sameCycle_mulSwap_of_not hs)
  have hold : ∀ u v, compSetoid σ α u v → compSetoid (σ * swap p q) α u v := fun u v huv =>
    compSetoid_le _ (rel_apply_of_mulSwap _ σ p q (compSetoid_left _ _) hpq)
      (compSetoid_right _ _) huv
  have hiff : ∀ u v, compSetoid (σ * swap p q) α u v ↔ addPairSetoid (compSetoid σ α) p q u v := by
    intro u v
    constructor
    · intro huv
      refine compSetoid_le _ (addPair_apply_of_mulSwap _ (σ * swap p q) p q ?_)
        (fun z => Or.inl (compSetoid_right _ _ z)) huv
      intro z
      rw [mulSwap_mulSwap]
      exact compSetoid_left _ _ z
    · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
      · exact hold _ _ k
      · exact (compSetoid _ _).trans (hold _ _ k1) ((compSetoid _ _).trans hpq (hold _ _ k2))
      · exact (compSetoid _ _).trans (hold _ _ k1)
          ((compSetoid _ _).trans ((compSetoid _ _).symm hpq) (hold _ _ k2))
  have h1 := numClasses_addPair_of_not (s := compSetoid σ α) h
  have h2 : numComponents (σ * swap p q) α = numClasses (addPairSetoid (compSetoid σ α) p q) :=
    numClasses_congr hiff
  unfold numComponents at h2 ⊢
  omega

theorem eulerDefect_mulSwap_merge_of_not_rel {σ α : Perm D} {p q : D}
    (h : ¬ compSetoid σ α p q) : eulerDefect (σ * swap p q) α = eulerDefect σ α := by
  have hs : ¬ SameCycle σ p q := fun hs => h (compSetoid_of_sameCycle_left hs)
  have hf : ¬ SameCycle (σ * α) (α⁻¹ p) (α⁻¹ q) := by
    intro hf
    have h1 := compSetoid_of_sameCycle_mul hf
    have hp : compSetoid σ α (α⁻¹ p) p := by
      have := compSetoid_right σ α (α⁻¹ p); simpa using this
    have hq : compSetoid σ α (α⁻¹ q) q := by
      have := compSetoid_right σ α (α⁻¹ q); simpa using this
    exact h ((compSetoid _ _).trans ((compSetoid _ _).symm hp) ((compSetoid _ _).trans h1 hq))
  have e1 := cycleCount_mul_swap_of_not_sameCycle hs
  have e2 := cycleCount_mul_swap_of_not_sameCycle hf
  have e3 := numComponents_mulSwap_left_of_not h
  rw [eulerDefect_mulSwap_left_eq]
  push_cast [← e1, ← e2, e3]
  ring

theorem eulerDefect_mulSwap_le_of_face {σ α : Perm D} {p q : D} (hpq : p ≠ q)
    (hf : SameCycle (σ * α) (α⁻¹ p) (α⁻¹ q)) :
    eulerDefect (σ * swap p q) α ≤ eulerDefect σ α := by
  have hpq' : α⁻¹ p ≠ α⁻¹ q := fun e => hpq (by simpa using congrArg α e)
  have e2 := cycleCount_mul_swap_of_sameCycle hpq' hf
  rw [eulerDefect_mulSwap_left_eq, e2]
  by_cases hs : SameCycle σ p q
  · have e1 := cycleCount_mul_swap_of_sameCycle hpq hs
    have hK := numComponents_mulSwap_left_le_succ σ α p q
    rw [e1]
    push_cast
    omega
  · have e1 := cycleCount_mul_swap_of_not_sameCycle hs
    have hK := numComponents_mulSwap_left_le_of_rel
      (compSetoid_of_sameCycle_left (α := α) (sameCycle_mulSwap_of_not hs))
    rw [← e1]
    push_cast
    omega

theorem eulerDefect_mulSwap_split_face_eq {σ α : Perm D} {p q : D} (hpq : p ≠ q)
    (hs : SameCycle σ p q) (hf : SameCycle (σ * α) (α⁻¹ p) (α⁻¹ q)) :
    eulerDefect (σ * swap p q) α = eulerDefect σ α +
      2 * ((numComponents (σ * swap p q) α : ℤ) - numComponents σ α) - 2 := by
  have hpq' : α⁻¹ p ≠ α⁻¹ q := fun e => hpq (by simpa using congrArg α e)
  have e2 := cycleCount_mul_swap_of_sameCycle hpq' hf
  have e1 := cycleCount_mul_swap_of_sameCycle hpq hs
  rw [eulerDefect_mulSwap_left_eq, e2, e1]
  push_cast
  ring

theorem eulerDefect_mulSwap_split_noface_eq {σ α : Perm D} {p q : D} (hpq : p ≠ q)
    (hs : SameCycle σ p q) (hf : ¬ SameCycle (σ * α) (α⁻¹ p) (α⁻¹ q)) :
    eulerDefect (σ * swap p q) α = eulerDefect σ α +
      2 * ((numComponents (σ * swap p q) α : ℤ) - numComponents σ α) := by
  have e2 := cycleCount_mul_swap_of_not_sameCycle hf
  have e1 := cycleCount_mul_swap_of_sameCycle hpq hs
  rw [eulerDefect_mulSwap_left_eq, e1, ← e2]
  push_cast
  ring

theorem eulerDefect_mulSwap_right_le {σ α : Perm D} {c d : D} (hcd : c ≠ d) (hc : α c = c)
    (hd : α d = d) (hf : SameCycle (σ * α) c d) :
    eulerDefect σ (α * swap c d) ≤ eulerDefect σ α := by
  have hα : ¬ SameCycle α c d := fun h => hcd (h.eq_of_left hc)
  have e1 := cycleCount_mul_swap_of_not_sameCycle hα
  have e2 := cycleCount_mul_swap_of_sameCycle hcd hf
  have hrel : compSetoid (α * swap c d) σ c d := by
    have := compSetoid_left (α * swap c d) σ c
    simpa [hd] using this
  have hK' := numComponents_mulSwap_left_le_of_rel hrel
  have hK : numComponents σ (α * swap c d) ≤ numComponents σ α := by
    rw [numComponents_comm σ, numComponents_comm σ]; exact hK'
  rw [eulerDefect_mulSwap_right_eq, e2, ← e1]
  push_cast
  omega

theorem eulerDefect_uncontract_le {σ α : Perm D} {a b : D} (hab : a ≠ b) (ha : α a = a)
    (hb : α b = b) (hs : SameCycle σ a b) :
    eulerDefect (σ * swap a b) (α * swap a b) ≤ eulerDefect σ α := by
  have hcomm : α * swap a b = swap a b * α := by
    ext z
    simp only [Perm.mul_apply]
    by_cases hza : z = a
    · subst hza; simp [ha, hb]
    by_cases hzb : z = b
    · subst hzb; simp [ha, hb]
    have h1 : α z ≠ a := fun e => hza (α.injective (e.trans ha.symm))
    have h2 : α z ≠ b := fun e => hzb (α.injective (e.trans hb.symm))
    rw [swap_apply_of_ne_of_ne hza hzb, swap_apply_of_ne_of_ne h1 h2]
  have hφ : σ * swap a b * (α * swap a b) = σ * α := by
    rw [hcomm, ← mul_assoc, mul_assoc σ, swap_mul_self, mul_one]
  have hα : ¬ SameCycle α a b := fun h => hab (h.eq_of_left ha)
  have e1 := cycleCount_mul_swap_of_sameCycle hab hs
  have e2 := cycleCount_mul_swap_of_not_sameCycle hα
  have hab' : compSetoid (σ * swap a b) (α * swap a b) a b := by
    have := compSetoid_right (σ * swap a b) (α * swap a b) a
    simpa [hb] using this
  have hK : numComponents (σ * swap a b) (α * swap a b) ≤ numComponents σ α :=
    numClasses_le_of_le fun _ _ huv =>
      compSetoid_le _ (rel_apply_of_mulSwap _ σ a b (compSetoid_left _ _) hab')
        (rel_apply_of_mulSwap _ α a b (compSetoid_right _ _) hab') huv
  unfold eulerDefect
  rw [hφ, e1, ← e2]
  push_cast
  omega

end Kit

section Insert

variable [DecidableEq D]

def insertBefore (σ : Perm D) (h n : D) : Perm D := σ * swap (σ⁻¹ h) n

variable {σ : Perm D} {h n : D}

theorem insertBefore_apply_pred (hσn : σ n = n) (hhn : h ≠ n) :
    insertBefore σ h n (σ⁻¹ h) = n := by
  have : σ⁻¹ h ≠ n := fun e => hhn (by rw [← hσn, ← e]; simp)
  simp [insertBefore, hσn]

theorem insertBefore_apply_new : insertBefore σ h n n = h := by
  simp [insertBefore]

theorem insertBefore_apply_of_ne {u : D} (h1 : u ≠ σ⁻¹ h) (h2 : u ≠ n) :
    insertBefore σ h n u = σ u := by
  change σ (swap (σ⁻¹ h) n u) = σ u
  rw [swap_apply_of_ne_of_ne h1 h2]

theorem insertBefore_inv_apply_new : (insertBefore σ h n)⁻¹ h = n := by
  rw [Perm.inv_eq_iff_eq, insertBefore_apply_new]

theorem sameCycle_insertBefore (hσn : σ n = n) {u v : D} (huv : SameCycle σ u v) :
    SameCycle (insertBefore σ h n) u v := by
  refine sameCycle_of_step (SameCycle.setoid (insertBefore σ h n)) (fun z => ?_) huv
  change SameCycle _ z (σ z)
  by_cases hz1 : z = σ⁻¹ h
  · by_cases hhn : h = n
    · subst hhn
      have : z = h := by rw [hz1]; exact (Perm.inv_eq_iff_eq).2 hσn.symm
      subst this
      rw [hσn]
    · have e1 : insertBefore σ h n z = n := by rw [hz1]; exact insertBefore_apply_pred hσn hhn
      have e2 : insertBefore σ h n n = h := insertBefore_apply_new
      have : σ z = h := by rw [hz1]; simp
      rw [this]
      exact ⟨2, by rw [zpow_two, Perm.mul_apply, e1, e2]⟩
  by_cases hz2 : z = n
  · subst hz2; rw [hσn]
  · rw [← insertBefore_apply_of_ne hz1 hz2]
    exact ⟨1, by simp⟩

theorem sameCycle_insertBefore_new : SameCycle (insertBefore σ h n) n h :=
  ⟨1, by simp [insertBefore_apply_new]⟩

variable [Finite D]

theorem cycleCount_insertBefore (hσn : σ n = n) (hhn : h ≠ n) :
    cycleCount (insertBefore σ h n) + 1 = cycleCount σ := by
  have hne : σ⁻¹ h ≠ n := fun e => hhn (by rw [← hσn, ← e]; simp)
  refine cycleCount_mul_swap_of_not_sameCycle fun hs => hne ?_
  exact (hs.symm.eq_of_left hσn).symm

theorem eulerDefect_insertBefore {α : Perm D} (hσn : σ n = n) (hαn : α n = n) (hhn : h ≠ n) :
    eulerDefect (insertBefore σ h n) α = eulerDefect σ α := by
  have hne : σ⁻¹ h ≠ n := fun e => hhn (by rw [← hσn, ← e]; simp)
  refine eulerDefect_mulSwap_merge_of_not_rel fun hr => hne ?_
  exact eq_of_compSetoid_fixed hσn hαn ((compSetoid _ _).symm hr)

end Insert

theorem sameCycle_mulSwap_of_not_left [DecidableEq D] [Finite D] {π : Perm D} {x y u : D}
    (h : ¬ SameCycle π x y) (hu : SameCycle π x u) : SameCycle (π * swap x y) x u := by
  have hxy := sameCycle_mulSwap_of_not h
  rcases sameCycle_le_addPair_mulSwap π x y hu with k | ⟨_, k2⟩ | ⟨_, k2⟩
  · exact k
  · exact hxy.trans k2
  · exact k2

theorem sameCycle_mulSwap_of_not_right [DecidableEq D] [Finite D] {π : Perm D} {x y u : D}
    (h : ¬ SameCycle π x y) (hu : SameCycle π y u) : SameCycle (π * swap x y) x u := by
  have hxy := sameCycle_mulSwap_of_not h
  have h' : ¬ SameCycle π y x := fun e => h e.symm
  have := sameCycle_mulSwap_of_not_left h' hu
  rw [swap_comm] at this
  exact hxy.trans this

theorem sameCycle_of_cycleCount_le [Finite D] {β : Type*} (π : Perm D) (f : D → β)
    (hf : ∀ d, f (π d) = f d) (hc : cycleCount π ≤ Nat.card (Set.range f)) {d e : D}
    (hde : f d = f e) : SameCycle π d e := by
  let g : Quotient (SameCycle.setoid π) → Set.range f :=
    Quotient.lift (fun d => ⟨f d, d, rfl⟩) (fun a b (hab : SameCycle π a b) =>
      Subtype.ext (by
        change f a = f b
        exact sameCycle_of_step (Setoid.ker f) (fun z => by
          rw [Setoid.ker_def]; exact (hf z).symm) hab))
  have hsurj : Function.Surjective g := by
    rintro ⟨_, d, rfl⟩
    exact ⟨Quotient.mk _ d, rfl⟩
  have hbij := hsurj.bijective_of_nat_card_le hc
  have := hbij.1 (a₁ := Quotient.mk _ d) (a₂ := Quotient.mk _ e) (Subtype.ext hde)
  exact Quotient.exact this

theorem natCard_range_fst (G : SimpleGraph V) :
    Nat.card (Set.range fun d : G.Dart => d.fst) = Nat.card {v // ∃ u, G.Adj v u} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨d.snd, d.adj⟩
  · rintro ⟨u, h⟩; exact ⟨⟨(v, u), h⟩, rfl⟩

theorem isPlanar_of_hypermap [Finite D] {V : Type*} [Finite V] {G : SimpleGraph V}
    (σ α : Perm D) (hdef : eulerDefect σ α ≤ 0) (τ : D → G.Dart) (hτ : Function.Bijective τ)
    (hα : ∀ d, τ (α d) = (τ d).symm) (hσ : ∀ d, (τ (σ d)).fst = (τ d).fst)
    (hc : cycleCount σ ≤ Nat.card {v // ∃ u, G.Adj v u}) : IsPlanar G := by
  classical
  let e := Equiv.ofBijective τ hτ
  have he : ∀ d, e d = τ d := fun _ => rfl
  have : Finite G.Dart := Finite.of_equiv D e
  have hpc : ∀ (π : Perm D) d, (e.permCongr π) d = τ (π (e.symm d)) := fun π d => by
    simp [Equiv.permCongr_apply, he]
  have hrot : ∀ d, (e.permCongr σ) d = τ (σ (e.symm d)) := hpc σ
  have hsymm : e.permCongr α = dartSymm G := by
    refine Equiv.ext fun d => ?_
    rw [hpc, hα, ← he, Equiv.apply_symm_apply]
    rfl
  have hfst : ∀ d, ((e.permCongr σ) d).fst = d.fst := fun d => by
    rw [hrot, hσ, ← he, Equiv.apply_symm_apply]
  have hcc : cycleCount (e.permCongr σ) ≤ Nat.card (Set.range fun d : G.Dart => d.fst) := by
    rw [cycleCount_permCongr, natCard_range_fst]
    exact hc
  refine ⟨⟨e.permCongr σ, ⟨hfst, fun d d' hdd => ?_⟩, ?_⟩⟩
  · exact sameCycle_of_cycleCount_le _ (fun d : G.Dart => d.fst) hfst hcc hdd
  · rw [← hsymm, eulerDefect_permCongr]
    exact le_antisymm hdef (eulerDefect_nonneg σ α)

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Basic.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V C : Type*}

def ListColourable (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : G.Coloring C, ∀ v, c v ∈ L v

def ChoosableWith (G : SimpleGraph V) (C : Type*) (k : ℕ) : Prop :=
  ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) → ListColourable G L

structure CliqueMinorModel (G : SimpleGraph V) (k : ℕ) where
  branch : Fin k → Finset V
  branch_nonempty : ∀ i, (branch i).Nonempty
  branch_connected : ∀ i, (G.induce (↑(branch i) : Set V)).Connected
  branch_disjoint : ∀ i j, i ≠ j → Disjoint (branch i) (branch j)
  branch_adjacent : ∀ i j, i ≠ j →
    ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v

def CliqueMinorFree (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ Nonempty (CliqueMinorModel G k)

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Reach.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {W : Type*}

def RIn (G : SimpleGraph W) (s : Set W) : W → W → Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ s ∧ b ∈ s)

def ConnSet (G : SimpleGraph W) (s : Set W) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, RIn G s a b

def restrict (G : SimpleGraph W) (s : Set W) : SimpleGraph W where
  Adj a b := G.Adj a b ∧ a ∈ s ∧ b ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

@[simp] theorem restrict_adj {G : SimpleGraph W} {s : Set W} {a b : W} :
    (restrict G s).Adj a b ↔ G.Adj a b ∧ a ∈ s ∧ b ∈ s := Iff.rfl

theorem restrict_le (G : SimpleGraph W) (s : Set W) : restrict G s ≤ G :=
  fun _ _ h => h.1

namespace RIn

variable {G G' : SimpleGraph W} {s t : Set W} {a b c : W}

theorem refl (a : W) : RIn G s a a := Relation.ReflTransGen.refl

theorem trans (h₁ : RIn G s a b) (h₂ : RIn G s b c) : RIn G s a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem single (h : G.Adj a b) (ha : a ∈ s) (hb : b ∈ s) : RIn G s a b :=
  Relation.ReflTransGen.single ⟨h, ha, hb⟩

theorem tail (h₁ : RIn G s a b) (h : G.Adj b c) (hb : b ∈ s) (hc : c ∈ s) : RIn G s a c :=
  Relation.ReflTransGen.tail h₁ ⟨h, hb, hc⟩

theorem head (h : G.Adj a b) (ha : a ∈ s) (hb : b ∈ s) (h₁ : RIn G s b c) : RIn G s a c :=
  Relation.ReflTransGen.head ⟨h, ha, hb⟩ h₁

theorem symm (h : RIn G s a b) : RIn G s b a := by
  induction h with
  | refl => exact refl _
  | tail _ hbc ih => exact head hbc.1.symm hbc.2.2 hbc.2.1 ih

theorem mono (h : RIn G s a b) (hG : G ≤ G') (hs : s ⊆ t) : RIn G' t a b := by
  induction h with
  | refl => exact refl _
  | tail _ hbc ih => exact ih.tail (hG hbc.1) (hs hbc.2.1) (hs hbc.2.2)

theorem mono_set (h : RIn G s a b) (hs : s ⊆ t) : RIn G t a b := h.mono le_rfl hs

theorem mono_graph (h : RIn G s a b) (hG : G ≤ G') : RIn G' s a b := h.mono hG subset_rfl

theorem mem (h : RIn G s a b) (ha : a ∈ s) : b ∈ s := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.2

theorem map {W' : Type*} {G' : SimpleGraph W'} {t : Set W'} (f : W → W')
    (hf : ∀ x y, G.Adj x y → x ∈ s → y ∈ s → RIn G' t (f x) (f y))
    (h : RIn G s a b) : RIn G' t (f a) (f b) := by
  induction h with
  | refl => exact refl _
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc.1 hbc.2.1 hbc.2.2)

theorem exit {P : Set W} (h : RIn G s a b) (haP : a ∈ P) (hbP : b ∉ P) :
    ∃ p q, RIn G (s ∩ P) a p ∧ p ∈ s ∧ p ∈ P ∧ q ∈ s ∧ q ∉ P ∧ G.Adj p q := by
  have key : (∃ p q, RIn G (s ∩ P) a p ∧ p ∈ s ∧ p ∈ P ∧ q ∈ s ∧ q ∉ P ∧ G.Adj p q) ∨
      (b ∈ P ∧ RIn G (s ∩ P) a b) := by
    clear hbP
    induction h with
    | refl => exact Or.inr ⟨haP, refl _⟩
    | @tail c d _ hcd ih =>
      rcases ih with hex | ⟨hc, hac⟩
      · exact Or.inl hex
      · by_cases hd : d ∈ P
        · exact Or.inr ⟨hd, hac.tail hcd.1 ⟨hcd.2.1, hc⟩ ⟨hcd.2.2, hd⟩⟩
        · exact Or.inl ⟨c, d, hac, hcd.2.1, hc, hcd.2.2, hd, hcd.1⟩
  rcases key with hex | ⟨hb, _⟩
  · exact hex
  · exact absurd hb hbP

theorem avoid (h : RIn G s a b) {t : W} (ht : ¬ RIn G s a t) : RIn G (s \ {t}) a b := by
  induction h with
  | refl => exact refl _
  | @tail c d hac hcd ih =>
    have hc : c ≠ t := fun hct => ht (hct ▸ hac)
    have hd : d ≠ t := fun hdt => ht (hdt ▸ RIn.tail hac hcd.1 hcd.2.1 hcd.2.2)
    exact ih.tail hcd.1 ⟨hcd.2.1, hc⟩ ⟨hcd.2.2, hd⟩

theorem adj_of_pair (h : RIn G {a, b} a b) (hab : a ≠ b) : G.Adj a b := by
  obtain ⟨p, q, _, _, hp, hq, hqP, hpq⟩ :=
    h.exit (P := {a}) (by simp) (by simpa using hab.symm)
  simp only [Set.mem_singleton_iff] at hp hqP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  subst hp
  rcases hq with rfl | rfl
  · exact absurd rfl hqP
  · exact hpq

end RIn

theorem connSet_iff_induce_connected (G : SimpleGraph W) (s : Set W) :
    ConnSet G s ↔ (G.induce s).Connected := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    have : Nonempty s := ⟨⟨a, ha⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxy := h x hx y hy
    have key : ∀ z, RIn G s x z → ∀ hz : z ∈ s,
        (G.induce s).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail c d _ hcd ih =>
        intro hd
        exact (ih hcd.2.1).trans (SimpleGraph.Adj.reachable (by simpa using hcd.1))
    exact key y hxy hy
  · intro h
    obtain ⟨⟨a, ha⟩⟩ := h.nonempty
    refine ⟨⟨a, ha⟩, fun x hx y hy => ?_⟩
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    have := Relation.ReflTransGen.lift (p := fun a b => G.Adj a b ∧ a ∈ s ∧ b ∈ s)
      Subtype.val (fun u v huv => ⟨by simpa using huv, u.2, v.2⟩) _ _ hr
    exact this

theorem ConnSet.mono {G G' : SimpleGraph W} {s : Set W} (h : ConnSet G s) (hG : G ≤ G') :
    ConnSet G' s :=
  ⟨h.1, fun a ha b hb => (h.2 a ha b hb).mono_graph hG⟩

theorem connSet_singleton (G : SimpleGraph W) (a : W) : ConnSet G {a} :=
  ⟨⟨a, rfl⟩, fun x hx y hy => by
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy; exact RIn.refl _⟩

theorem ConnSet.insert_adj {G : SimpleGraph W} {s : Set W} (h : ConnSet G s) {a b : W}
    (hb : b ∈ s) (hab : G.Adj a b) : ConnSet G (insert a s) := by
  have hsub : s ⊆ insert a s := Set.subset_insert _ _
  have ha : ∀ x ∈ s, RIn G (insert a s) a x := fun x hx =>
    RIn.head hab (Set.mem_insert _ _) (hsub hb) ((h.2 b hb x hx).mono_set hsub)
  refine ⟨⟨a, Set.mem_insert _ _⟩, fun x hx y hy => ?_⟩
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact RIn.refl _
  · exact ha y hy
  · exact (ha x hx).symm
  · exact (h.2 x hx y hy).mono_set hsub

theorem connSet_reach (G : SimpleGraph W) (s : Set W) {a : W} (ha : a ∈ s) :
    ConnSet G {x | x ∈ s ∧ RIn G s a x} := by
  have key : ∀ x, RIn G s a x → RIn G {x | x ∈ s ∧ RIn G s a x} a x := by
    intro x hx
    induction hx with
    | refl => exact RIn.refl _
    | @tail c d hac hcd ih =>
      exact RIn.tail ih hcd.1 ⟨hcd.2.1, hac⟩ ⟨hcd.2.2, RIn.tail hac hcd.1 hcd.2.1 hcd.2.2⟩
  exact ⟨⟨a, ha, RIn.refl _⟩, fun x hx y hy => (key x hx.2).symm.trans (key y hy.2)⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Planar/MinorModel.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V W : Type*}

structure MinorModel (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : W → Finset V
  branch_nonempty : ∀ w, (branch w).Nonempty
  branch_connected : ∀ w, (G.induce (↑(branch w) : Set V)).Connected
  branch_disjoint : ∀ w w', w ≠ w' → Disjoint (branch w) (branch w')
  branch_adjacent : ∀ w w', H.Adj w w' → ∃ u ∈ branch w, ∃ v ∈ branch w', G.Adj u v

def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (MinorModel G H)

abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

instance : DecidableRel K33.Adj := fun u v =>
  decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) Iff.rfl

def K33MinorFree (G : SimpleGraph V) : Prop := ¬ IsMinor K33 G

variable {G : SimpleGraph V} {k : ℕ}

def CliqueMinorModel.toMinorModel (M : CliqueMinorModel G k) :
    MinorModel G (⊤ : SimpleGraph (Fin k)) where
  branch := M.branch
  branch_nonempty := M.branch_nonempty
  branch_connected := M.branch_connected
  branch_disjoint := M.branch_disjoint
  branch_adjacent i j h := M.branch_adjacent i j h

def MinorModel.toCliqueMinorModel (M : MinorModel G (⊤ : SimpleGraph (Fin k))) :
    CliqueMinorModel G k where
  branch := M.branch
  branch_nonempty := M.branch_nonempty
  branch_connected := M.branch_connected
  branch_disjoint := M.branch_disjoint
  branch_adjacent i j h := M.branch_adjacent i j h

theorem cliqueMinorFree_iff_not_isMinor :
    CliqueMinorFree G k ↔ ¬ IsMinor (⊤ : SimpleGraph (Fin k)) G :=
  ⟨fun h ⟨M⟩ => h ⟨M.toCliqueMinorModel⟩, fun h ⟨M⟩ => h ⟨M.toMinorModel⟩⟩

def MinorModel.ofIso {H : SimpleGraph W} (e : H ≃g G) : MinorModel G H where
  branch w := {e w}
  branch_nonempty w := Finset.singleton_nonempty _
  branch_connected w := by
    rw [← connSet_iff_induce_connected]
    simpa using connSet_singleton G (e w)
  branch_disjoint w w' h := by
    simpa using fun h' => h (e.injective h')
  branch_adjacent w w' h := ⟨e w, by simp, e w', by simp, e.map_adj_iff.2 h⟩

namespace MinorModel

variable {H : SimpleGraph W} (M : MinorModel G H)

theorem eq_of_mem {w w' : W} {v : V} (hv : v ∈ M.branch w) (hv' : v ∈ M.branch w') :
    w = w' := by
  by_contra h
  exact Finset.disjoint_left.1 (M.branch_disjoint w w' h) hv hv'

theorem connSet (w : W) : ConnSet G ↑(M.branch w) :=
  (connSet_iff_induce_connected _ _).2 (M.branch_connected w)

include M in

theorem finite_of_finite [Finite V] : Finite W := by
  classical
  refine Finite.of_injective (fun w => (M.branch_nonempty w).choose) (fun w w' h => ?_)
  have h1 := (M.branch_nonempty w).choose_spec
  have h2 := (M.branch_nonempty w').choose_spec
  simp only at h
  rw [h] at h1
  exact M.eq_of_mem h1 h2

end MinorModel

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Planar/MinorClosed.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

namespace MinorModel

variable (M : MinorModel G H)

def SameBranch (u v : V) : Prop := u = v ∨ ∃ w, u ∈ M.branch w ∧ v ∈ M.branch w

theorem SameBranch.symm {M : MinorModel G H} {u v : V} (h : M.SameBranch u v) :
    M.SameBranch v u := by
  rcases h with rfl | ⟨w, hu, hv⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hv, hu⟩

theorem SameBranch.trans {M : MinorModel G H} {u v x : V} (h : M.SameBranch u v)
    (h' : M.SameBranch v x) : M.SameBranch u x := by
  rcases h with rfl | ⟨w, hu, hv⟩
  · exact h'
  rcases h' with rfl | ⟨w', hv', hx⟩
  · exact Or.inr ⟨w, hu, hv⟩
  · obtain rfl := M.eq_of_mem hv hv'
    exact Or.inr ⟨w, hu, hx⟩

def Internal (z : G.Dart) : Prop := ∃ w, z.fst ∈ M.branch w ∧ z.snd ∈ M.branch w

theorem internal_symm {z : G.Dart} : M.Internal z.symm ↔ M.Internal z := by
  constructor <;> rintro ⟨w, h1, h2⟩ <;> exact ⟨w, h2, h1⟩

theorem exists_symm_choice :
    ∃ cd : H.Dart → G.Dart, (∀ e, (cd e).fst ∈ M.branch e.fst) ∧
      (∀ e, (cd e).snd ∈ M.branch e.snd) ∧ ∀ e, cd e.symm = (cd e).symm := by
  classical
  have hf : ∀ e : H.Dart, ∃ d : G.Dart, d.fst ∈ M.branch e.fst ∧ d.snd ∈ M.branch e.snd := by
    intro e
    obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent e.fst e.snd e.adj
    exact ⟨⟨(u, v), huv⟩, hu, hv⟩
  choose f hf1 hf2 using hf
  refine ⟨fun e => if WellOrderingRel e.fst e.snd then f e else (f e.symm).symm, ?_, ?_, ?_⟩
  · intro e
    dsimp only
    split_ifs
    · exact hf1 e
    · exact hf2 e.symm
  · intro e
    dsimp only
    split_ifs
    · exact hf2 e
    · exact hf1 e.symm
  · intro e
    have hne : e.fst ≠ e.snd := e.adj.ne
    have hs1 : e.symm.fst = e.snd := rfl
    have hs2 : e.symm.snd = e.fst := rfl
    dsimp only
    rw [hs1, hs2, SimpleGraph.Dart.symm_symm]
    by_cases h : WellOrderingRel e.fst e.snd
    · simp [h, asymm h]
    · have h' : WellOrderingRel e.snd e.fst := by
        rcases trichotomous_of WellOrderingRel e.fst e.snd with h1 | h1 | h1
        · exact absurd h1 h
        · exact absurd h1 hne
        · exact h1
      simp [h, h']

end MinorModel

section Reduction

variable (M : MinorModel G H) (inK : G.Dart → Prop)

structure RedInv (A : Finset G.Dart) (σ α : Perm G.Dart) (r : V → V) : Prop where
  fix_out : ∀ z, z ∉ A → σ z = z ∧ α z = z
  symm_mem : ∀ z ∈ A, z.symm ∈ A
  α_eq : ∀ z ∈ A, α z = z.symm
  r_rot : ∀ z, r (σ z).fst = r z.fst
  cyc : ∀ z ∈ A, ∀ w ∈ A, r z.fst = r w.fst → SameCycle σ z w
  r_inj : ∀ u v, r u = r v → M.SameBranch u v
  internal : ∀ z, z ∉ A → M.Internal z → r z.fst = r z.snd
  K_sub : ∀ z, inK z → z ∈ A

variable {M inK}

theorem r_eq_of_sameCycle {σ : Perm G.Dart} {r : V → V} (hr : ∀ z, r (σ z).fst = r z.fst)
    {a b : G.Dart} (h : SameCycle σ a b) : r a.fst = r b.fst := by
  have := sameCycle_of_step (Setoid.ker fun d : G.Dart => r d.fst)
    (fun z => by rw [Setoid.ker_def]; exact (hr z).symm) h
  rwa [Setoid.ker_def] at this

variable [DecidableEq V]

theorem removeFromCycle_preserves {D β : Type*} [DecidableEq D] (f : D → β) {π : Perm D}
    (hf : ∀ u, f (π u) = f u) (z : D) (u : D) : f (removeFromCycle π z u) = f u := by
  by_cases huz : u = z
  · rw [huz, removeFromCycle_apply_self]
  · rw [removeFromCycle_apply π huz]
    split_ifs with h
    · rw [hf z, ← h, hf u]
    · exact hf u

theorem removeFromCycle_fix {D : Type*} [DecidableEq D] {π : Perm D} {z u : D} (hu : π u = u)
    (huz : u ≠ z) : removeFromCycle π z u = u := by
  rw [removeFromCycle_apply π huz]
  simp [hu, huz]

theorem RedInv.finish {A : Finset G.Dart} {σ α σ₁ : Perm G.Dart} {r r' : V → V}
    (I : RedInv M inK A σ α r) {z : G.Dart} (hzA : z ∈ A) (hzK : ¬ inK z)
    (hKsymm : ∀ z, inK z → inK z.symm)
    (P1 : ∀ u, u ∉ A → σ₁ u = u) (P2 : ∀ u, r' (σ₁ u).fst = r' u.fst)
    (P3 : ∀ u ∈ A, ∀ v ∈ A, u ≠ z → u ≠ z.symm → v ≠ z → v ≠ z.symm →
      r' u.fst = r' v.fst → SameCycle σ₁ u v)
    (P4 : ∀ u v, r' u = r' v → M.SameBranch u v)
    (P5 : ∀ u, (u ∉ A ∨ u = z ∨ u = z.symm) → M.Internal u → r' u.fst = r' u.snd) :
    RedInv M inK ((A.erase z).erase z.symm)
      (removeFromCycle (removeFromCycle σ₁ z) z.symm) (α * swap z z.symm) r' := by
  have hzz : z ≠ z.symm := (SimpleGraph.Dart.symm_ne z).symm
  have hz'A : z.symm ∈ A := I.symm_mem z hzA
  have hmem : ∀ u, u ∈ (A.erase z).erase z.symm ↔ u ≠ z.symm ∧ u ≠ z ∧ u ∈ A := by
    intro u; simp [Finset.mem_erase]
  have hz'K : ¬ inK z.symm := fun h => hzK (by simpa using hKsymm _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_, P4, ?_, ?_⟩
  · intro u hu
    rw [hmem] at hu
    constructor
    · by_cases h1 : u = z.symm
      · rw [h1, removeFromCycle_apply_self]
      by_cases h2 : u = z
      · rw [h2]
        exact removeFromCycle_fix (removeFromCycle_apply_self _ _) hzz
      have h3 : u ∉ A := by tauto
      have h4 : σ₁ u = u := P1 u h3
      exact removeFromCycle_fix (removeFromCycle_fix h4 h2) h1
    · simp only [Perm.mul_apply]
      by_cases h1 : u = z.symm
      · rw [h1, swap_apply_right, I.α_eq z hzA]
      by_cases h2 : u = z
      · rw [h2, swap_apply_left, I.α_eq _ hz'A, SimpleGraph.Dart.symm_symm]
      have h3 : u ∉ A := by tauto
      rw [swap_apply_of_ne_of_ne h2 h1]
      exact (I.fix_out u h3).2
  · intro u hu
    rw [hmem] at hu ⊢
    refine ⟨fun h => hu.2.1 ?_, fun h => hu.1 ?_, I.symm_mem u hu.2.2⟩
    · simpa using congrArg SimpleGraph.Dart.symm h
    · simpa using congrArg SimpleGraph.Dart.symm h
  · intro u hu
    rw [hmem] at hu
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hu.2.1 hu.1, I.α_eq u hu.2.2]
  · intro u
    exact removeFromCycle_preserves (fun d : G.Dart => r' d.fst)
      (removeFromCycle_preserves (fun d : G.Dart => r' d.fst) P2 z) z.symm u
  · intro u hu v hv huv
    rw [hmem] at hu hv
    exact sameCycle_removeFromCycle hu.1 hv.1
      (sameCycle_removeFromCycle hu.2.1 hv.2.1
        (P3 u hu.2.2 v hv.2.2 hu.2.1 hu.1 hv.2.1 hv.1 huv))
  · intro u hu hint
    rw [hmem] at hu
    exact P5 u (by tauto) hint
  · intro u hu
    rw [hmem]
    refine ⟨fun h => hz'K (h ▸ hu), fun h => hzK (h ▸ hu), I.K_sub u hu⟩

theorem RedInv.step [Finite G.Dart] {A : Finset G.Dart} {σ α : Perm G.Dart}
    {r : V → V} (I : RedInv M inK A σ α r) {z : G.Dart} (hzA : z ∈ A) (hzK : ¬ inK z)
    (hKsymm : ∀ z, inK z → inK z.symm) :
    ∃ σ' α' r', RedInv M inK ((A.erase z).erase z.symm) σ' α' r' ∧
      eulerDefect σ' α' ≤ eulerDefect σ α := by
  have hzz : z ≠ z.symm := (SimpleGraph.Dart.symm_ne z).symm
  have hz'A : z.symm ∈ A := I.symm_mem z hzA
  have hαz : α z = z.symm := I.α_eq z hzA
  have hαz' : α z.symm = z := by rw [I.α_eq _ hz'A, SimpleGraph.Dart.symm_symm]
  by_cases hcase : M.Internal z ∧ r z.fst ≠ r z.snd
  ·
    obtain ⟨hint, hne⟩ := hcase
    set a := z.fst
    set b := z.snd
    let r' : V → V := fun x => if r x = r b then r a else r x
    have hr'resp : ∀ x y, r x = r y → r' x = r' y := by
      intro x y h; simp only [r', h]
    have hr'a : r' a = r a := by simp [r']
    have hr'b : r' b = r a := by simp [r']
    have hnot : ¬ SameCycle σ z z.symm := fun h => hne (r_eq_of_sameCycle I.r_rot h)
    set σ₁ := σ * swap z z.symm
    have hzz₁ : SameCycle σ₁ z z.symm := sameCycle_mulSwap_of_not hnot
    have hle : ∀ {x y}, SameCycle σ x y → SameCycle σ₁ x y := by
      intro x y h
      have h' : SameCycle (σ₁ * swap z z.symm) x y := by
        simp only [σ₁]; rwa [mulSwap_mulSwap]
      exact sameCycle_of_sameCycle_mulSwap hzz₁ h'
    refine ⟨_, _, r', I.finish hzA hzK hKsymm (σ₁ := σ₁) ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro u hu
      have h1 : u ≠ z := fun h => hu (h ▸ hzA)
      have h2 : u ≠ z.symm := fun h => hu (h ▸ hz'A)
      simp only [σ₁, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      exact (I.fix_out u hu).1
    · intro u
      simp only [σ₁, Perm.mul_apply]
      by_cases h1 : u = z
      · rw [h1, swap_apply_left]
        rw [hr'resp _ _ (I.r_rot z.symm)]
        change r' b = r' a
        rw [hr'a, hr'b]
      by_cases h2 : u = z.symm
      · rw [h2, swap_apply_right]
        rw [hr'resp _ _ (I.r_rot z)]
        change r' a = r' b
        rw [hr'a, hr'b]
      · rw [swap_apply_of_ne_of_ne h1 h2]
        exact hr'resp _ _ (I.r_rot u)
    · intro u hu v hv _ _ _ _ huv
      simp only [r'] at huv
      have hzb : r z.symm.fst = r b := rfl
      by_cases hu' : r u.fst = r b <;> by_cases hv' : r v.fst = r b <;>
        simp only [hu', hv', ↓reduceIte] at huv
      · exact hle (I.cyc u hu v hv (hu'.trans hv'.symm))
      · have k1 := hle (I.cyc u hu _ hz'A (hu'.trans hzb.symm))
        have k2 := hle (I.cyc _ hzA v hv huv)
        exact (k1.trans hzz₁.symm).trans k2
      · have k1 := hle (I.cyc u hu _ hzA huv)
        have k2 := hle (I.cyc _ hz'A v hv (hzb.trans hv'.symm))
        exact (k1.trans hzz₁).trans k2
      · exact hle (I.cyc u hu v hv huv)
    · intro u v huv
      have hab : M.SameBranch a b := by
        obtain ⟨w, h1, h2⟩ := hint
        exact Or.inr ⟨w, h1, h2⟩
      simp only [r'] at huv
      by_cases hu' : r u = r b <;> by_cases hv' : r v = r b <;>
        simp only [hu', hv', ↓reduceIte] at huv
      · exact I.r_inj u v (hu'.trans hv'.symm)
      · exact (I.r_inj u b hu').trans (hab.symm.trans (I.r_inj a v huv))
      · exact (I.r_inj u a huv).trans (hab.trans (I.r_inj b v hv'.symm))
      · exact I.r_inj u v huv
    · intro u hu hint'
      rcases hu with hu | rfl | rfl
      · exact hr'resp _ _ (I.internal u hu hint')
      · change r' a = r' b
        rw [hr'a, hr'b]
      · change r' b = r' a
        rw [hr'a, hr'b]
    · calc eulerDefect (removeFromCycle (removeFromCycle σ₁ z) z.symm) (α * swap z z.symm)
          ≤ eulerDefect (removeFromCycle σ₁ z) (α * swap z z.symm) :=
            eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ₁ (α * swap z z.symm) := eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ α := eulerDefect_merge hzz hαz hαz' hnot
  ·
    refine ⟨_, _, r, I.finish hzA hzK hKsymm (σ₁ := σ) (fun u hu => (I.fix_out u hu).1)
      I.r_rot (fun u hu v hv _ _ _ _ h => I.cyc u hu v hv h) I.r_inj ?_, ?_⟩
    · intro u hu hint
      rcases hu with hu | rfl | rfl
      · exact I.internal u hu hint
      · by_contra h
        exact hcase ⟨hint, h⟩
      · rw [M.internal_symm] at hint
        by_contra h
        exact hcase ⟨hint, fun h' => h (by simpa using h'.symm)⟩
    · have hs : SameCycle α z z.symm := ⟨1, by simp [hαz]⟩
      calc eulerDefect (removeFromCycle (removeFromCycle σ z) z.symm) (α * swap z z.symm)
          ≤ eulerDefect (removeFromCycle σ z) (α * swap z z.symm) :=
            eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ (α * swap z z.symm) := eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ α := eulerDefect_mul_swap_right hzz hs

omit [DecidableEq V] in

theorem RedInv.reduce [Finite G.Dart] (hKsymm : ∀ z, inK z → inK z.symm) :
    ∀ (n : ℕ) (A : Finset G.Dart) (σ α : Perm G.Dart) (r : V → V), A.card = n →
      RedInv M inK A σ α r → ∃ A' σ' α' r', RedInv M inK A' σ' α' r' ∧
        (∀ z ∈ A', inK z) ∧ eulerDefect σ' α' ≤ eulerDefect σ α := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A σ α r hn I
  by_cases hall : ∀ z ∈ A, inK z
  · exact ⟨A, σ, α, r, I, hall, le_rfl⟩
  push Not at hall
  obtain ⟨z, hzA, hzK⟩ := hall
  obtain ⟨σ', α', r', I', hδ⟩ := I.step hzA hzK hKsymm
  have hcard : ((A.erase z).erase z.symm).card < n := by
    have hz'A : z.symm ∈ A.erase z :=
      Finset.mem_erase.2 ⟨SimpleGraph.Dart.symm_ne z, I.symm_mem z hzA⟩
    rw [Finset.card_erase_of_mem hz'A, Finset.card_erase_of_mem hzA]
    have : 0 < A.card := Finset.card_pos.2 ⟨z, hzA⟩
    omega
  obtain ⟨A'', σ'', α'', r'', I'', hK'', hδ''⟩ := ih _ hcard _ _ _ _ rfl I'
  exact ⟨A'', σ'', α'', r'', I'', hK'', hδ''.trans hδ⟩

end Reduction

theorem isPlanar_of_minorModel [Finite V] (hG : IsPlanar G) (M : MinorModel G H) :
    IsPlanar H := by
  classical
  have := Fintype.ofFinite V
  have hW : Finite W := M.finite_of_finite
  have hDfin : Finite G.Dart := inferInstance
  obtain ⟨P⟩ := hG
  obtain ⟨cd, hcd1, hcd2, hcds⟩ := M.exists_symm_choice
  have hcd_inj : Function.Injective cd := by
    intro e e' h
    have h1 : e.fst = e'.fst := M.eq_of_mem (hcd1 e) (h ▸ hcd1 e')
    have h2 : e.snd = e'.snd := M.eq_of_mem (hcd2 e) (h ▸ hcd2 e')
    exact SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  let inK : G.Dart → Prop := fun z => ∃ e, cd e = z
  have hKsymm : ∀ z, inK z → inK z.symm := by
    rintro z ⟨e, rfl⟩
    exact ⟨e.symm, hcds e⟩
  have I0 : RedInv M inK Finset.univ P.rot (dartSymm G) id := by
    refine ⟨fun z hz => absurd (Finset.mem_univ z) hz, fun z _ => Finset.mem_univ _,
      fun z _ => rfl, fun z => ?_, fun z _ w _ h => P.isRotationSystem.sameCycle z w h,
      fun u v h => Or.inl h, fun z hz => absurd (Finset.mem_univ z) hz,
      fun z _ => Finset.mem_univ _⟩
    simp [P.isRotationSystem.fst_apply z]
  obtain ⟨A, σ, α, r, I, hAK, hδ⟩ := RedInv.reduce hKsymm _ _ _ _ _ rfl I0
  rw [P.eulerDefect_eq_zero] at hδ
  have hmemA : ∀ e, cd e ∈ A := fun e => I.K_sub _ ⟨e, rfl⟩

  have hconst : ∀ w x y, x ∈ M.branch w → y ∈ M.branch w → r x = r y := by
    intro w x y hx hy
    have hr := (M.connSet w).2 x hx y hy
    clear hy
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨hadj, hb, hc⟩ := hbc
      refine ih.trans ?_
      let d : G.Dart := ⟨(b, c), hadj⟩
      have hdA : d ∉ A := by
        intro hd
        obtain ⟨e, he⟩ := hAK d hd
        have h1 : e.fst = w := M.eq_of_mem (hcd1 e) (by rw [he]; exact hb)
        have h2 : e.snd = w := M.eq_of_mem (hcd2 e) (by rw [he]; exact hc)
        exact e.adj.ne (h1.trans h2.symm)
      exact I.internal d hdA ⟨w, hb, hc⟩

  have hσA : ∀ x, σ x ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [(I.fix_out x hx).1] at h
      exact hx h
    · intro h
      by_contra hx
      have h2 : σ x = x := σ.injective (I.fix_out _ hx).1
      rw [h2] at hx
      exact hx h
  have hαA : ∀ x, α x ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [(I.fix_out x hx).2] at h
      exact hx h
    · intro h
      rw [I.α_eq x h]
      exact I.symm_mem x h
  let g : H.Dart → {z // z ∈ A} := fun e => ⟨cd e, hmemA e⟩
  have hg : Function.Bijective g := by
    refine ⟨fun e e' h => hcd_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨e, he⟩ := hAK z hz
    exact ⟨e, Subtype.ext he⟩
  let eA : {z // z ∈ A} ≃ H.Dart := (Equiv.ofBijective g hg).symm
  have heA_symm : ∀ e, eA.symm e = g e := fun e => rfl
  have heA : ∀ e, eA (g e) = e := fun e => eA.apply_symm_apply e
  let σH : Perm H.Dart := eA.permCongr (σ.subtypePerm hσA)
  have hσH : ∀ e, cd (σH e) = σ (cd e) := by
    intro e
    have : g (σH e) = σ.subtypePerm hσA (g e) := by
      simp only [σH, permCongr_apply, heA_symm]
      exact eA.symm_apply_apply _
    exact congrArg Subtype.val this
  have hαH : eA.permCongr (α.subtypePerm hαA) = dartSymm H := by
    ext1 e
    apply hcd_inj
    have : g (eA.permCongr (α.subtypePerm hαA) e) = α.subtypePerm hαA (g e) := by
      simp only [permCongr_apply, heA_symm]
      exact eA.symm_apply_apply _
    have h2 : cd (eA.permCongr (α.subtypePerm hαA) e) = α (cd e) := congrArg Subtype.val this
    rw [h2, dartSymm_apply, hcds]
    exact I.α_eq _ (hmemA e)
  refine ⟨⟨σH, ⟨fun e => ?_, fun e1 e2 h12 => ?_⟩, ?_⟩⟩
  · have h1 : r (cd (σH e)).fst = r (cd e).fst := by rw [hσH]; exact I.r_rot _
    rcases I.r_inj _ _ h1 with h | ⟨w, hw1, hw2⟩
    · exact M.eq_of_mem (hcd1 _) (h ▸ hcd1 e)
    · exact (M.eq_of_mem (hcd1 _) hw1).trans (M.eq_of_mem (hcd1 e) hw2).symm
  · have hr : r (cd e1).fst = r (cd e2).fst := hconst e1.fst _ _ (hcd1 e1) (h12 ▸ hcd1 e2)
    have hs := I.cyc _ (hmemA e1) _ (hmemA e2) hr
    have hs' : SameCycle (σ.subtypePerm hσA) (g e1) (g e2) := sameCycle_subtypePerm.2 hs
    rw [sameCycle_permCongr_iff eA, heA, heA] at hs'
    exact hs'
  · have hfin : Finite H.Dart := Finite.of_equiv _ eA
    have hle : eulerDefect σH (dartSymm H) ≤ 0 := by
      rw [← hαH, eulerDefect_permCongr, ← eulerDefect_ofSubtype,
        ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (I.fix_out x h).1),
        ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (I.fix_out x h).2)]
      exact hδ
    exact le_antisymm hle (eulerDefect_nonneg _ _)

theorem isPlanar_of_iso [Finite V] (hG : IsPlanar G) (e : H ≃g G) : IsPlanar H :=
  isPlanar_of_minorModel hG (MinorModel.ofIso e)

theorem IsPlanar.of_isMinor [Finite V] (hG : IsPlanar G) (h : IsMinor H G) : IsPlanar H :=
  h.elim fun M => isPlanar_of_minorModel hG M

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} {G : SimpleGraph V}

theorem le_natCard_of_list {D : Type*} [Finite D] {P : D → Prop} (l : List D) (hl : l.Nodup)
    (hP : ∀ x ∈ l, P x) : l.length ≤ Nat.card {x // P x} := by
  classical
  have := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP x (List.mem_toFinset.1 hx)

theorem card_neighbor_le_card_sameCycle [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (d : G.Dart) :
    Nat.card {u // G.Adj d.fst u} ≤ Nat.card {e // SameCycle σ d e} := by
  classical
  have := Fintype.ofFinite V
  refine Nat.card_le_card_of_injective (fun u => ⟨⟨(d.fst, u.1), u.2⟩,
    hσ.sameCycle d _ rfl⟩) fun u u' h => ?_
  have := congrArg (fun e : {e // SameCycle σ d e} => e.1.snd) h
  exact Subtype.ext this

section Faces

variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ

theorem facePerm_fst (d : G.Dart) : ((σ * dartSymm G) d).fst = d.snd := by
  simp [hσ.fst_apply]

theorem face_ne_self (d : G.Dart) : (σ * dartSymm G) d ≠ d := fun h => by
  have := facePerm_fst hσ d
  rw [h] at this
  exact d.adj.ne this

theorem face_face_ne_self [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (d : G.Dart) : (σ * dartSymm G) ((σ * dartSymm G) d) ≠ d := by
  intro h
  set e := (σ * dartSymm G) d with he
  have h1 : e.fst = d.snd := facePerm_fst hσ d
  have h2 : e.snd = d.fst := by
    have := facePerm_fst hσ e
    rw [h] at this
    exact this.symm
  have hed : e = d.symm := SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  have hfix : σ d.symm = d.symm := by
    have : (σ * dartSymm G) d = σ d.symm := rfl
    rw [← this, ← he, hed]
  have hall : ∀ u (hu : G.Adj d.snd u), (⟨(d.snd, u), hu⟩ : G.Dart) = d.symm := by
    intro u hu
    exact ((hσ.sameCycle d.symm ⟨(d.snd, u), hu⟩ rfl).eq_of_left hfix).symm
  have hnt : Nontrivial {u // G.Adj d.snd u} :=
    Finite.one_lt_card_iff_nontrivial.1 (by have := hdeg d.snd; omega)
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩, hne⟩ := hnt.exists_pair_ne
  have k1 := hall u hu
  have k2 := hall u' hu'
  apply hne
  have := congrArg (fun e : G.Dart => e.snd) (k1.trans k2.symm)
  exact Subtype.ext this

theorem three_le_card_face [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (d : G.Dart) : 3 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self hσ hdeg d
  have n3 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  refine le_natCard_of_list [d, φ d, φ (φ d)] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))

theorem four_le_card_face [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (side : V → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v) (d : G.Dart) :
    4 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have hs : ∀ e : G.Dart, side (φ e).fst = !side e.fst := by
    intro e
    rw [facePerm_fst hσ]
    have := hside _ _ e.adj
    revert this
    cases side e.fst <;> cases side e.snd <;> simp
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self hσ hdeg d
  have n3 : φ (φ (φ d)) ≠ d := by
    intro h
    have := hs (φ (φ d))
    rw [h, hs, hs] at this
    cases side d.fst <;> simp at this
  have m1 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  have m2 : φ (φ (φ d)) ≠ φ d := face_face_ne_self hσ hdeg (φ d)
  have m3 : φ (φ (φ d)) ≠ φ (φ d) := face_ne_self hσ (φ (φ d))
  refine le_natCard_of_list [d, φ d, φ (φ d), φ (φ (φ d))] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm m1, Ne.symm m2, Ne.symm m3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2
        (sameCycle_apply_right.2 (SameCycle.refl _ _)))

end Faces

theorem one_le_numComponents {D : Type*} [Finite D] [Nonempty D] (σ α : Perm D) :
    1 ≤ numComponents σ α := by
  have : Nonempty (Quotient (compSetoid σ α)) := ⟨Quotient.mk _ (Classical.arbitrary D)⟩
  exact Nat.card_pos

theorem not_isPlanar_K5 : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨P⟩
  have h0 := P.eulerDefect_eq_zero
  have hn : Nat.card (⊤ : SimpleGraph (Fin 5)).Dart = 20 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdeg : ∀ v : Fin 5, 4 ≤ Nat.card {u // (⊤ : SimpleGraph (Fin 5)).Adj v u} := by
    intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  have hα := card_dart_eq_two_mul (⊤ : SimpleGraph (Fin 5))
  have hσ : 4 * cycleCount P.rot ≤ Nat.card (⊤ : SimpleGraph (Fin 5)).Dart :=
    mul_numClasses_le _ 4 fun d =>
      (hdeg d.fst).trans (card_neighbor_le_card_sameCycle P.isRotationSystem d)
  have hφ : 3 * cycleCount (P.rot * dartSymm _) ≤ Nat.card (⊤ : SimpleGraph (Fin 5)).Dart :=
    mul_numClasses_le _ 3 fun d =>
      three_le_card_face P.isRotationSystem (fun v => le_trans (by norm_num) (hdeg v)) d
  have hne : Nonempty (⊤ : SimpleGraph (Fin 5)).Dart :=
    ⟨⟨((0 : Fin 5), (1 : Fin 5)), by decide⟩⟩
  have hK := one_le_numComponents P.rot (dartSymm (⊤ : SimpleGraph (Fin 5)))
  unfold eulerDefect at h0
  omega

theorem not_isPlanar_K33 : ¬ IsPlanar K33 := by
  rintro ⟨P⟩
  have h0 := P.eulerDefect_eq_zero
  have hn : Nat.card K33.Dart = 18 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdeg : ∀ v, 3 ≤ Nat.card {u // K33.Adj v u} := by
    intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  have hside : ∀ u v, K33.Adj u v → u.isLeft ≠ v.isLeft := by decide
  have hα := card_dart_eq_two_mul K33
  have hσ : 3 * cycleCount P.rot ≤ Nat.card K33.Dart :=
    mul_numClasses_le _ 3 fun d =>
      (hdeg d.fst).trans (card_neighbor_le_card_sameCycle P.isRotationSystem d)
  have hφ : 4 * cycleCount (P.rot * dartSymm _) ≤ Nat.card K33.Dart :=
    mul_numClasses_le _ 4 fun d =>
      four_le_card_face P.isRotationSystem (fun v => le_trans (by norm_num) (hdeg v)) _
        hside d
  have hne : Nonempty K33.Dart := ⟨⟨(Sum.inl 0, Sum.inr 0), by decide⟩⟩
  have hK := one_le_numComponents P.rot (dartSymm K33)
  unfold eulerDefect at h0
  omega

theorem cliqueMinorFree_five_of_isPlanar [Finite V] (hG : IsPlanar G) : CliqueMinorFree G 5 :=
  fun ⟨M⟩ => not_isPlanar_K5 (isPlanar_of_minorModel hG M.toMinorModel)

theorem k33MinorFree_of_isPlanar [Finite V] (hG : IsPlanar G) : K33MinorFree G :=
  fun ⟨M⟩ => not_isPlanar_K33 (isPlanar_of_minorModel hG M)

theorem noK5_noK33_of_isPlanar [Finite V] (hG : IsPlanar G) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧ K33MinorFree G :=
  ⟨cliqueMinorFree_iff_not_isMinor.1 (cliqueMinorFree_five_of_isPlanar hG),
    k33MinorFree_of_isPlanar hG⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Planar/Examples.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} {G : SimpleGraph V}

theorem cycleCount_eq_card_nonisolated {σ : Perm G.Dart} (hσ : IsRotationSystem G σ) :
    cycleCount σ = Nat.card {v // ∃ u, G.Adj v u} := by
  unfold cycleCount numClasses
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun d : G.Dart => (⟨d.fst, d.snd, d.adj⟩ : {v // ∃ u, G.Adj v u})) ?_) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (r_eq_of_sameCycle (r := id) (fun z => hσ.fst_apply z) h)
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (hσ.sameCycle a b (congrArg Subtype.val hpq))
  · rintro ⟨v, u, h⟩
    exact ⟨Quotient.mk _ ⟨(v, u), h⟩, rfl⟩

theorem numComponents_le_one_of_connected [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (hG : G.Connected) : numComponents σ (dartSymm G) ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ (u v : V) (p : G.Walk u v) (d e : G.Dart), d.fst = u → e.fst = v →
      compSetoid σ (dartSymm G) d e := by
    intro u v p
    induction p with
    | nil => exact fun d e hd he =>
        compSetoid_of_sameCycle_left (hσ.sameCycle d e (hd.trans he.symm))
    | @cons a b c h p ih =>
      intro d e hd he
      let x : G.Dart := ⟨(a, b), h⟩
      have h1 : compSetoid σ (dartSymm G) d x := compSetoid_of_sameCycle_left (hσ.sameCycle d x hd)
      have h2 : compSetoid σ (dartSymm G) x x.symm := compSetoid_right _ _ x
      exact (compSetoid _ _).trans h1 ((compSetoid _ _).trans h2 (ih x.symm e rfl he))
  have hsub : Subsingleton (Quotient (compSetoid σ (dartSymm G))) := by
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (key _ _ (hG.preconnected a.fst b.fst).some a b rfl rfl)
  exact Finite.card_le_one_iff_subsingleton.2 hsub

theorem card_le_mul_numClasses {α : Type*} [Finite α] (s : Setoid α) (k : ℕ)
    (hk : ∀ a, Nat.card {b // s a b} ≤ k) : Nat.card α ≤ k * numClasses s := by
  classical
  have := Fintype.ofFinite α
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk s) (s := (Finset.univ : Finset α)) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hfib : ∀ q : Quotient s, (Finset.univ.filter fun a => Quotient.mk s a = q).card ≤ k := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
    refine le_trans ?_ (hk a)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact s.symm (Quotient.exact hb)
  have : ∑ q : Quotient s, (Finset.univ.filter fun a => Quotient.mk s a = q).card ≤
      ∑ q : Quotient s, k :=
    Finset.sum_le_sum fun q _ => hfib q
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  simp only [numClasses, Nat.card_eq_fintype_card]
  rw [Finset.card_univ] at hsum
  rw [mul_comm]
  omega

theorem card_sameCycle_le {α : Type*} [Finite α] (π : Perm α) (k : ℕ) (hk0 : 0 < k)
    (hk : ∀ a, (π ^ k) a = a) (a : α) : Nat.card {b // SameCycle π a b} ≤ k := by
  have hmod : ∀ i, (π ^ i) a = (π ^ (i % k)) a := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i k, pow_add, Perm.mul_apply, pow_mul]
    congr 1
    induction i / k with
    | zero => simp
    | succ n ih => rw [pow_succ, Perm.mul_apply, hk, ih]
  calc Nat.card {b // SameCycle π a b} ≤ Nat.card (Fin k) := by
        refine Nat.card_le_card_of_surjective (fun i : Fin k => ⟨(π ^ (i : ℕ)) a,
          ⟨(i : ℤ), by simp⟩⟩) ?_
        rintro ⟨b, hb⟩
        obtain ⟨i, hi⟩ := hb.exists_nat_pow_eq
        refine ⟨⟨i % k, Nat.mod_lt _ hk0⟩, Subtype.ext ?_⟩
        simp only
        rw [← hmod, hi]
    _ = k := Nat.card_fin k

def k4next : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 0, 0, 2], ![1, 3, 0, 0], ![2, 0, 1, 0]]

theorem k4next_ne : ∀ a b : Fin 4, a ≠ b → a ≠ k4next a b := by decide

def k4rotFun (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(d.fst, k4next d.fst d.snd), by simpa using k4next_ne d.fst d.snd d.adj.ne⟩

theorem k4rotFun_bijective : Function.Bijective k4rotFun := by decide

noncomputable def k4rot : Perm (⊤ : SimpleGraph (Fin 4)).Dart :=
  Equiv.ofBijective _ k4rotFun_bijective

theorem k4rot_apply (d : (⊤ : SimpleGraph (Fin 4)).Dart) : k4rot d = k4rotFun d := rfl

theorem k4rot_sameTail : ∀ d e : (⊤ : SimpleGraph (Fin 4)).Dart, d.fst = e.fst →
    e = d ∨ e = k4rotFun d ∨ e = k4rotFun (k4rotFun d) := by decide

theorem k4face_cube : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
    k4rotFun (k4rotFun (k4rotFun d.symm).symm).symm = d := by decide

theorem isRotationSystem_k4rot : IsRotationSystem (⊤ : SimpleGraph (Fin 4)) k4rot := by
  refine ⟨fun d => rfl, fun d e h => ?_⟩
  rcases k4rot_sameTail d e h with rfl | rfl | rfl
  · exact SameCycle.refl _ _
  · exact ⟨1, by simp [k4rot_apply]⟩
  · refine ⟨2, ?_⟩
    rw [zpow_two, Perm.mul_apply, k4rot_apply, k4rot_apply]

theorem isPlanar_K4 : IsPlanar (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨⟨k4rot, isRotationSystem_k4rot, le_antisymm ?_ (eulerDefect_nonneg _ _)⟩⟩
  have hn : Nat.card (⊤ : SimpleGraph (Fin 4)).Dart = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hα := card_dart_eq_two_mul (⊤ : SimpleGraph (Fin 4))
  have hσ : cycleCount k4rot = 4 := by
    rw [cycleCount_eq_card_nonisolated isRotationSystem_k4rot, Nat.card_eq_fintype_card]
    decide
  have hK := numComponents_le_one_of_connected isRotationSystem_k4rot
    (SimpleGraph.connected_top (V := Fin 4))
  have hφ : Nat.card (⊤ : SimpleGraph (Fin 4)).Dart ≤
      3 * cycleCount (k4rot * dartSymm (⊤ : SimpleGraph (Fin 4))) := by
    refine card_le_mul_numClasses _ 3 fun d => card_sameCycle_le _ 3 (by norm_num) (fun a => ?_) d
    simpa [pow_succ, k4rot_apply] using k4face_cube a
  unfold eulerDefect
  omega

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/SmallPlanar.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V W : Type*}

def mapDart (f : W ↪ V) (G : SimpleGraph W) (d : G.Dart) : (G.map f).Dart :=
  ⟨(f d.fst, f d.snd), (SimpleGraph.map_adj f G _ _).2 ⟨d.fst, d.snd, d.adj, rfl, rfl⟩⟩

theorem mapDart_bijective (f : W ↪ V) (G : SimpleGraph W) : Function.Bijective (mapDart f G) := by
  constructor
  · intro d e h
    have h1 : f d.fst = f e.fst := congrArg (fun z : (G.map f).Dart => z.fst) h
    have h2 : f d.snd = f e.snd := congrArg (fun z : (G.map f).Dart => z.snd) h
    exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (f.injective h1) (f.injective h2))
  · intro d
    obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj f G _ _).1 d.adj
    refine ⟨⟨(u, v), huv⟩, ?_⟩
    refine (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext ?_ ?_)
    · exact hu
    · exact hv

theorem isPlanar_map [Finite V] [Finite W] {G : SimpleGraph W} (f : W ↪ V) (hG : IsPlanar G) :
    IsPlanar (G.map f) := by
  classical
  obtain ⟨P⟩ := hG
  have := Fintype.ofFinite W
  refine isPlanar_of_hypermap P.rot (dartSymm G) P.eulerDefect_eq_zero.le (mapDart f G)
    (mapDart_bijective f G) (fun d => rfl) (fun d => ?_) ?_
  · change f (P.rot d).fst = f d.fst
    rw [P.isRotationSystem.fst_apply]
  · rw [cycleCount_eq_card_nonisolated P.isRotationSystem]
    refine Nat.card_le_card_of_injective (fun v => ⟨f v.1, ?_⟩) ?_
    · obtain ⟨u, hu⟩ := v.2
      exact ⟨f u, (SimpleGraph.map_adj f G _ _).2 ⟨v.1, u, hu, rfl, rfl⟩⟩
    · intro a b h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))

theorem isPlanar_of_card_le_four [Finite V] {H : SimpleGraph V} {S : Finset V}
    (hS : ∀ u v, H.Adj u v → u ∈ S) (h4 : S.card ≤ 4) : IsPlanar H := by
  classical
  let f : (↑S : Set V) ↪ V := Function.Embedding.subtype _
  have hH : (H.induce (↑S : Set V)).map f = H := by
    ext u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u', v', h, rfl, rfl⟩
      exact h
    · intro h
      exact ⟨⟨u, hS u v h⟩, ⟨v, hS v u h.symm⟩, h, rfl, rfl⟩
  rw [← hH]
  refine isPlanar_map f (IsPlanar.of_isMinor isPlanar_K4 ?_)
  have hcard : Fintype.card (↑S : Set V) ≤ Fintype.card (Fin 4) := by
    simpa using h4
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨⟨fun w => {g w}, fun w => Finset.singleton_nonempty _, fun w => ?_, fun w w' h => ?_,
    fun w w' h => ?_⟩⟩
  · rw [← connSet_iff_induce_connected, Finset.coe_singleton]
    exact connSet_singleton _ _
  · exact Finset.disjoint_singleton.2 (fun e => h (g.injective e))
  · refine ⟨g w, Finset.mem_singleton_self _, g w', Finset.mem_singleton_self _, ?_⟩
    exact fun e => h.ne (g.injective e)

theorem numComponents_le_one_of_connSet [Finite V] {G : SimpleGraph V} {σ : Perm G.Dart}
    {S : Finset V} (hσ : IsRotationSystem G σ) (hS : ∀ u v, G.Adj u v → u ∈ S)
    (hc : ConnSet G ↑S) : numComponents σ (dartSymm G) ≤ 1 := by
  have key : ∀ a b, RIn G ↑S a b → ∀ d e : G.Dart, d.fst = a → e.fst = b →
      compSetoid σ (dartSymm G) d e := by
    intro a b h
    induction h with
    | refl => exact fun d e hd he =>
        compSetoid_of_sameCycle_left (hσ.sameCycle d e (hd.trans he.symm))
    | @tail c b _ hcb ih =>
      intro d e hd he
      let x : G.Dart := ⟨(c, b), hcb.1⟩
      have h1 := ih d x hd rfl
      have h2 : compSetoid σ (dartSymm G) x x.symm := compSetoid_right _ _ x
      have h3 : compSetoid σ (dartSymm G) x.symm e :=
        compSetoid_of_sameCycle_left (hσ.sameCycle _ _ he.symm)
      exact (compSetoid _ _).trans h1 ((compSetoid _ _).trans h2 h3)
  have hsub : Subsingleton (Quotient (compSetoid σ (dartSymm G))) := by
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (key _ _ (hc.2 _ (hS _ _ a.adj) _ (hS _ _ b.adj)) a b rfl rfl)
  exact Finite.card_le_one_iff_subsingleton.2 hsub

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Minor.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {W W' : Type*}

section Models

variable {G H : SimpleGraph W} {k : ℕ}

theorem CliqueMinorModel.connSet (M : CliqueMinorModel G k) (i : Fin k) :
    ConnSet G ↑(M.branch i) :=
  (connSet_iff_induce_connected _ _).2 (M.branch_connected i)

def CliqueMinorModel.ofConnSet (branch : Fin k → Finset W)
    (hc : ∀ i, ConnSet G ↑(branch i))
    (hd : ∀ i j, i ≠ j → Disjoint (branch i) (branch j))
    (ha : ∀ i j, i ≠ j → ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v) :
    CliqueMinorModel G k where
  branch := branch
  branch_nonempty i := by
    obtain ⟨x, hx⟩ := (hc i).1
    exact ⟨x, hx⟩
  branch_connected i := (connSet_iff_induce_connected _ _).1 (hc i)
  branch_disjoint := hd
  branch_adjacent := ha

theorem exists_ne_fin (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, j ≠ i := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact exists_ne i

theorem CliqueMinorModel.mem_of_edges (M : CliqueMinorModel H k) (hk : 2 ≤ k) (T : Set W)
    (hT : ∀ x y, H.Adj x y → x ∈ T) (i : Fin k) {x : W} (hx : x ∈ M.branch i) : x ∈ T := by
  obtain ⟨j, hji⟩ := exists_ne_fin hk i
  obtain ⟨u, hu, v, _, huv⟩ := M.branch_adjacent i j hji.symm
  have hr := (M.connSet i).2 u hu x hx
  have huT : u ∈ T := hT u v huv
  clear hu hx
  induction hr with
  | refl => exact huT
  | @tail c d _ hcd _ => exact hT d c hcd.1.symm

end Models

section Transport

variable {H : SimpleGraph W'} {G : SimpleGraph W} {k : ℕ}

theorem connSet_biUnion [DecidableEq W] (T : Set W') (φ : W' → Finset W)
    (hconn : ∀ x ∈ T, ConnSet G ↑(φ x))
    (hadj : ∀ x y, H.Adj x y → ∃ a ∈ φ x, ∃ b ∈ φ y, G.Adj a b)
    (X : Finset W') (hX : ConnSet H ↑X) (hXT : ∀ x ∈ X, x ∈ T) :
    ConnSet G ↑(X.biUnion φ) := by
  obtain ⟨x₀, hx₀⟩ := hX.1
  obtain ⟨a₀, ha₀⟩ := (hconn x₀ (hXT x₀ hx₀)).1
  have hsub : ∀ x ∈ X, (↑(φ x) : Set W) ⊆ ↑(X.biUnion φ) := by
    intro x hx a ha
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at ha ⊢
    exact ⟨x, hx, ha⟩
  have key : ∀ x ∈ X, ∀ a ∈ φ x, ∀ y, RIn H ↑X x y → y ∈ X → ∀ b ∈ φ y,
      RIn G ↑(X.biUnion φ) a b := by
    intro x hx a ha y hxy
    induction hxy with
    | refl =>
      intro _ b hb
      exact ((hconn x (hXT x hx)).2 a ha b hb).mono_set (hsub x hx)
    | @tail c d _ hcd ih =>
      intro hd b hb
      have hc : c ∈ X := hcd.2.1
      obtain ⟨a', ha', b', hb', hab'⟩ := hadj c d hcd.1
      have h1 := ih hc a' ha'
      have h2 := RIn.single (s := ↑(X.biUnion φ)) hab' (hsub c hc ha') (hsub d hd hb')
      have h3 := ((hconn d (hXT d hd)).2 b' hb' b hb).mono_set (hsub d hd)
      exact (h1.trans h2).trans h3
  refine ⟨⟨a₀, hsub x₀ hx₀ ha₀⟩, fun a ha b hb => ?_⟩
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at ha hb
  obtain ⟨x, hx, ha⟩ := ha
  obtain ⟨y, hy, hb⟩ := hb
  exact key x hx a ha y (hX.2 x hx y hy) hy b hb

theorem nonempty_model_of_transport (hk : 2 ≤ k) (T : Set W')
    (hT : ∀ x y, H.Adj x y → x ∈ T) (φ : W' → Finset W)
    (hconn : ∀ x ∈ T, ConnSet G ↑(φ x))
    (hdisj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (φ x) (φ y))
    (hadj : ∀ x y, H.Adj x y → ∃ a ∈ φ x, ∃ b ∈ φ y, G.Adj a b)
    (M : CliqueMinorModel H k) : Nonempty (CliqueMinorModel G k) := by
  classical
  have hmem := M.mem_of_edges hk T hT
  refine ⟨CliqueMinorModel.ofConnSet (fun i => (M.branch i).biUnion φ) (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_)⟩
  · exact connSet_biUnion T φ hconn hadj _ (M.connSet i) (fun x hx => hmem i hx)
  · rw [Finset.disjoint_biUnion_left]
    intro x hx
    rw [Finset.disjoint_biUnion_right]
    intro y hy
    have hxy : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.1 (M.branch_disjoint i j hij) hx hy
    exact hdisj x (hmem i hx) y (hmem j hy) hxy
  · obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := hadj u v huv
    exact ⟨a, Finset.mem_biUnion.2 ⟨u, hu, ha⟩, b, Finset.mem_biUnion.2 ⟨v, hv, hb⟩, hab⟩

theorem cliqueMinorFree_of_transport (hk : 2 ≤ k) (T : Set W')
    (hT : ∀ x y, H.Adj x y → x ∈ T) (φ : W' → Finset W)
    (hconn : ∀ x ∈ T, ConnSet G ↑(φ x))
    (hdisj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (φ x) (φ y))
    (hadj : ∀ x y, H.Adj x y → ∃ a ∈ φ x, ∃ b ∈ φ y, G.Adj a b)
    (hG : CliqueMinorFree G k) : CliqueMinorFree H k :=
  fun ⟨M⟩ => hG (nonempty_model_of_transport hk T hT φ hconn hdisj hadj M)

theorem cliqueMinorFree_of_embedding (f : W' → W) (hf : Function.Injective f)
    (hadj : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) (hG : CliqueMinorFree G k) :
    CliqueMinorFree H k := by
  classical
  rintro ⟨M⟩
  apply hG
  refine ⟨CliqueMinorModel.ofConnSet (fun i => (M.branch i).image f) (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_)⟩
  · obtain ⟨x, hx⟩ := (M.connSet i).1
    refine ⟨⟨f x, by simpa using ⟨x, hx, rfl⟩⟩, ?_⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ((M.connSet i).2 a ha b hb).map f (fun x y hxy hx hy => ?_)
    exact RIn.single (hadj x y hxy) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · rw [Finset.disjoint_image hf]
    exact M.branch_disjoint i j hij
  · obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent i j hij
    exact ⟨f u, Finset.mem_image_of_mem f hu, f v, Finset.mem_image_of_mem f hv, hadj u v huv⟩

end Transport

section Mono

variable {G H : SimpleGraph W} {k : ℕ}

theorem CliqueMinorFree.anti (hG : CliqueMinorFree G k) (hle : H ≤ G) : CliqueMinorFree H k := by
  rintro ⟨M⟩
  exact hG ⟨CliqueMinorModel.ofConnSet M.branch (fun i => (M.connSet i).mono hle)
    M.branch_disjoint (fun i j hij => by
      obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent i j hij
      exact ⟨u, hu, v, hv, hle huv⟩)⟩

theorem cliqueMinorFree_of_edges_subset (hk : 2 ≤ k) (U : Finset W)
    (hU : ∀ a b, H.Adj a b → a ∈ U) (hcard : U.card < k) : CliqueMinorFree H k := by
  classical
  rintro ⟨M⟩
  have hmem := M.mem_of_edges hk (↑U) hU
  have hpick : ∀ i, ∃ x, x ∈ M.branch i := fun i => M.branch_nonempty i
  choose f hf using hpick
  have hinj : Function.Injective (fun i => (⟨f i, hmem i (hf i)⟩ : U)) := by
    intro i j hij
    by_contra hne
    simp only [Subtype.mk.injEq] at hij
    exact Finset.disjoint_left.1 (M.branch_disjoint i j hne) (hf i) (hij ▸ hf j)
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

end Mono

section CliqueSum

variable {H : SimpleGraph W} {k : ℕ}

theorem nonempty_model_restrict_of_meets (U₁ U₂ : Set W)
    (hedge : ∀ a b, H.Adj a b → (a ∈ U₁ ∧ b ∈ U₁) ∨ (a ∈ U₂ ∧ b ∈ U₂))
    (hclique : ∀ a ∈ U₁ ∩ U₂, ∀ b ∈ U₁ ∩ U₂, a ≠ b → H.Adj a b)
    (M : CliqueMinorModel H k) (hmeet : ∀ i, ∃ x ∈ M.branch i, x ∈ U₁) :
    Nonempty (CliqueMinorModel (restrict H U₁) k) := by
  classical

  have hZ : ∀ i, ∀ u ∈ M.branch i, u ∉ U₁ → ∃ z ∈ M.branch i, z ∈ U₁ ∩ U₂ := by
    intro i u hu hu1
    obtain ⟨p, hp, hp1⟩ := hmeet i
    obtain ⟨p', q', _, hp's, hp'1, _, hq'1, hpq⟩ :=
      ((M.connSet i).2 p hp u hu).exit (P := U₁) hp1 hu1
    rcases hedge p' q' hpq with h | h
    · exact absurd h.2 hq'1
    · exact ⟨p', hp's, hp'1, h.1⟩
  refine ⟨CliqueMinorModel.ofConnSet (fun i => (M.branch i).filter (· ∈ U₁))
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_)⟩
  · obtain ⟨x₀, hx₀, hx₀1⟩ := hmeet i
    refine ⟨⟨x₀, by simpa using ⟨hx₀, hx₀1⟩⟩, ?_⟩
    intro p hp q hq
    simp only [Finset.coe_filter] at hp hq
    have key : ∀ r, RIn H ↑(M.branch i) p r → ∃ l, l ∈ M.branch i ∧ l ∈ U₁ ∧
        RIn (restrict H U₁) ↑((M.branch i).filter (· ∈ U₁)) p l ∧ (r ∈ U₁ → l = r) ∧
        (r ∉ U₁ → l ∈ U₂) := by
      intro r hr
      induction hr with
      | refl => exact ⟨p, hp.1, hp.2, RIn.refl _, fun _ => rfl, fun h => absurd hp.2 h⟩
      | @tail c d _ hcd ih =>
        obtain ⟨l, hl, hl1, hpl, hlc, hlc'⟩ := ih
        have hd : d ∈ M.branch i := hcd.2.2
        by_cases hc1 : c ∈ U₁ <;> by_cases hd1 : d ∈ U₁
        · obtain rfl := hlc hc1
          exact ⟨d, hd, hd1, RIn.tail hpl ⟨hcd.1, hc1, hd1⟩ (by simpa using ⟨hl, hl1⟩)
            (by simpa using ⟨hd, hd1⟩),
            fun _ => rfl, fun h => absurd hd1 h⟩
        · obtain rfl := hlc hc1
          refine ⟨l, hl, hl1, hpl, fun h => absurd h hd1, fun _ => ?_⟩
          rcases hedge l d hcd.1 with h | h
          · exact absurd h.2 hd1
          · exact h.1
        · have hl2 := hlc' hc1
          have hd2 : d ∈ U₂ := by
            rcases hedge c d hcd.1 with h | h
            · exact absurd h.1 hc1
            · exact h.2
          refine ⟨d, hd, hd1, ?_, fun _ => rfl, fun h => absurd hd1 h⟩
          by_cases hld : l = d
          · subst hld; exact hpl
          · exact RIn.tail hpl ⟨hclique l ⟨hl1, hl2⟩ d ⟨hd1, hd2⟩ hld, hl1, hd1⟩
              (by simpa using ⟨hl, hl1⟩) (by simpa using ⟨hd, hd1⟩)
        · exact ⟨l, hl, hl1, hpl, fun h => absurd h hd1, fun _ => hlc' hc1⟩
    obtain ⟨l, _, _, hpl, hlq, _⟩ := key q ((M.connSet i).2 p hp.1 q hq.1)
    rw [← hlq hq.2]
    exact hpl
  · exact Finset.disjoint_filter_filter (M.branch_disjoint i j hij)
  · obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent i j hij
    by_cases h1 : u ∈ U₁ ∧ v ∈ U₁
    · exact ⟨u, by simpa using ⟨hu, h1.1⟩, v, by simpa using ⟨hv, h1.2⟩, huv, h1.1, h1.2⟩
    · have h2 : u ∈ U₂ ∧ v ∈ U₂ := by
        rcases hedge u v huv with h | h
        · exact absurd h h1
        · exact h
      have hzu : ∃ z ∈ M.branch i, z ∈ U₁ ∩ U₂ := by
        by_cases hu1 : u ∈ U₁
        · exact ⟨u, hu, hu1, h2.1⟩
        · exact hZ i u hu hu1
      have hzv : ∃ z ∈ M.branch j, z ∈ U₁ ∩ U₂ := by
        by_cases hv1 : v ∈ U₁
        · exact ⟨v, hv, hv1, h2.2⟩
        · exact hZ j v hv hv1
      obtain ⟨z, hz, hzZ⟩ := hzu
      obtain ⟨z', hz', hz'Z⟩ := hzv
      have hne : z ≠ z' := by
        rintro rfl
        exact Finset.disjoint_left.1 (M.branch_disjoint i j hij) hz hz'
      exact ⟨z, by simpa using ⟨hz, hzZ.1⟩, z', by simpa using ⟨hz', hz'Z.1⟩,
        hclique z hzZ z' hz'Z hne, hzZ.1, hz'Z.1⟩

theorem cliqueMinorFree_of_cliqueSum (hk : 2 ≤ k) (U₁ U₂ : Set W)
    (hedge : ∀ a b, H.Adj a b → (a ∈ U₁ ∧ b ∈ U₁) ∨ (a ∈ U₂ ∧ b ∈ U₂))
    (hclique : ∀ a ∈ U₁ ∩ U₂, ∀ b ∈ U₁ ∩ U₂, a ≠ b → H.Adj a b)
    (h₁ : CliqueMinorFree (restrict H U₁) k) (h₂ : CliqueMinorFree (restrict H U₂) k) :
    CliqueMinorFree H k := by
  rintro ⟨M⟩
  by_cases hm1 : ∀ i, ∃ x ∈ M.branch i, x ∈ U₁
  · exact h₁ (nonempty_model_restrict_of_meets U₁ U₂ hedge hclique M hm1)
  by_cases hm2 : ∀ i, ∃ x ∈ M.branch i, x ∈ U₂
  · refine h₂ (nonempty_model_restrict_of_meets U₂ U₁ (fun a b h => (hedge a b h).symm)
      (fun a ha b hb hab => hclique a ⟨ha.2, ha.1⟩ b ⟨hb.2, hb.1⟩ hab) M hm2)
  push Not at hm1 hm2
  obtain ⟨i, hi⟩ := hm1
  obtain ⟨j, hj⟩ := hm2
  by_cases hij : i = j
  · subst hij
    obtain ⟨x, hx⟩ := M.branch_nonempty i
    have := M.mem_of_edges hk (U₁ ∪ U₂) (fun a b h => by
      rcases hedge a b h with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1) i hx
    rcases this with h | h
    · exact hi x hx h
    · exact hj x hx h
  · obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent i j hij
    rcases hedge u v huv with h | h
    · exact hi u hu h.1
    · exact hj v hv h.2

end CliqueSum

section Apex

variable {V : Type*}

def apexExtend (G : SimpleGraph V) (B : Set V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | none, some b => b ∈ B
    | some a, none => a ∈ B
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.irrefl h⟩

@[simp] theorem apexExtend_some_some {G : SimpleGraph V} {B : Set V} {a b : V} :
    (apexExtend G B).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

@[simp] theorem apexExtend_none_some {G : SimpleGraph V} {B : Set V} {b : V} :
    (apexExtend G B).Adj none (some b) ↔ b ∈ B := Iff.rfl

@[simp] theorem apexExtend_some_none {G : SimpleGraph V} {B : Set V} {a : V} :
    (apexExtend G B).Adj (some a) none ↔ a ∈ B := Iff.rfl

@[simp] theorem apexExtend_none_none {G : SimpleGraph V} {B : Set V} :
    ¬ (apexExtend G B).Adj none none := id

theorem apexExtend_mono {G G' : SimpleGraph V} {B B' : Set V} (hG : G ≤ G') (hB : B ⊆ B') :
    apexExtend G B ≤ apexExtend G' B' := by
  rintro (_ | a) (_ | b) h
  · exact h
  · exact hB h
  · exact hB h
  · exact hG h

def K5MinorFree (G : SimpleGraph V) : Prop := CliqueMinorFree G 5

def IsK5Boundary (G : SimpleGraph V) (B : Set V) : Prop := K5MinorFree (apexExtend G B)

theorem k5MinorFree_of_isK5Boundary {G : SimpleGraph V} {B : Set V} (h : IsK5Boundary G B) :
    K5MinorFree G := by
  classical
  exact cliqueMinorFree_of_embedding some (Option.some_injective V)
    (fun x y hxy => by simpa using hxy) h

theorem isK5Boundary_empty_iff {G : SimpleGraph V} : IsK5Boundary G ∅ ↔ K5MinorFree G := by
  classical
  refine ⟨k5MinorFree_of_isK5Boundary, fun h => ?_⟩
  refine cliqueMinorFree_of_transport (by norm_num) (Set.range some) ?_
    (fun x => x.elim ∅ ({·})) ?_ ?_ ?_ h
  · rintro (_ | a) (_ | b) hab
    · exact absurd hab id
    · simp at hab
    · exact ⟨a, rfl⟩
    · exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    simpa using connSet_singleton G a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    simpa using fun h => hab (congrArg some h)
  · rintro (_ | a) (_ | b) hab
    · exact absurd hab id
    · simp at hab
    · simp at hab
    · exact ⟨a, by simp, b, by simp, hab⟩

end Apex

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Separation.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*}

def Touch (G : SimpleGraph V) (X Y : Finset V) : Prop := ∃ a ∈ X, ∃ b ∈ Y, G.Adj a b

theorem Touch.symm {G : SimpleGraph V} {X Y : Finset V} (h : Touch G X Y) : Touch G Y X := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, hab.symm⟩

theorem Touch.mono {G : SimpleGraph V} {X Y X' Y' : Finset V} (h : Touch G X Y) (hX : X ⊆ X')
    (hY : Y ⊆ Y') : Touch G X' Y' := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, hX ha, b, hY hb, hab⟩

variable [DecidableEq V]

def NoSmallSep (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ A B : Finset V, A ∪ B = S → (A ∩ B).card ≤ 2 →
    (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ G.Adj u v) → A ⊆ B ∨ B ⊆ A

omit [DecidableEq V] in

theorem isMinor_K33_of_sets {G : SimpleGraph V} (b : Fin 3 ⊕ Fin 3 → Finset V)
    (hc : ∀ w, ConnSet G ↑(b w)) (hd : ∀ w w', w ≠ w' → Disjoint (b w) (b w'))
    (ha : ∀ i j, Touch G (b (Sum.inl i)) (b (Sum.inr j))) : IsMinor K33 G := by
  refine ⟨⟨b, ?_, ?_, hd, ?_⟩⟩
  · intro w
    obtain ⟨x, hx⟩ := (hc w).1
    exact ⟨x, hx⟩
  · intro w
    exact (connSet_iff_induce_connected _ _).1 (hc w)
  · rintro (i | i) (j | j) h
    · simp at h
    · exact ha i j
    · exact (ha j i).symm
    · simp at h

omit [DecidableEq V] in

theorem isMinor_K33_of_six {G : SimpleGraph V} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Finset V}
    (cX₀ : ConnSet G ↑X₀) (cX₁ : ConnSet G ↑X₁) (cX₂ : ConnSet G ↑X₂)
    (cY₀ : ConnSet G ↑Y₀) (cY₁ : ConnSet G ↑Y₁) (cY₂ : ConnSet G ↑Y₂)
    (d01 : Disjoint X₀ X₁) (d02 : Disjoint X₀ X₂) (d12 : Disjoint X₁ X₂)
    (e01 : Disjoint Y₀ Y₁) (e02 : Disjoint Y₀ Y₂) (e12 : Disjoint Y₁ Y₂)
    (f00 : Disjoint X₀ Y₀) (f01 : Disjoint X₀ Y₁) (f02 : Disjoint X₀ Y₂)
    (f10 : Disjoint X₁ Y₀) (f11 : Disjoint X₁ Y₁) (f12 : Disjoint X₁ Y₂)
    (f20 : Disjoint X₂ Y₀) (f21 : Disjoint X₂ Y₁) (f22 : Disjoint X₂ Y₂)
    (t00 : Touch G X₀ Y₀) (t01 : Touch G X₀ Y₁) (t02 : Touch G X₀ Y₂)
    (t10 : Touch G X₁ Y₀) (t11 : Touch G X₁ Y₁) (t12 : Touch G X₁ Y₂)
    (t20 : Touch G X₂ Y₀) (t21 : Touch G X₂ Y₁) (t22 : Touch G X₂ Y₂) : IsMinor K33 G := by
  refine isMinor_K33_of_sets (fun w => Sum.elim ![X₀, X₁, X₂] ![Y₀, Y₁, Y₂] w) ?_ ?_ ?_
  · rintro (i | i) <;> fin_cases i <;> assumption
  · rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
      simp_all [Disjoint.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;> assumption

omit [DecidableEq V] in

theorem IsMinor.mono {W : Type*} {K : SimpleGraph W} {G G' : SimpleGraph V} (h : IsMinor K G)
    (hle : G ≤ G') : IsMinor K G' := by
  obtain ⟨M⟩ := h
  refine ⟨⟨M.branch, M.branch_nonempty, fun w => ?_, M.branch_disjoint,
    fun w w' hww' => ?_⟩⟩
  · exact (connSet_iff_induce_connected _ _).1 ((M.connSet w).mono hle)
  · obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent w w' hww'
    exact ⟨u, hu, v, hv, hle huv⟩

omit [DecidableEq V] in

theorem MinorModel.mem_of_edges {W : Type*} {K : SimpleGraph W} (hK : ∀ w, ∃ w', K.Adj w w')
    {G : SimpleGraph V} (M : MinorModel G K) (T : Set V) (hT : ∀ x y, G.Adj x y → x ∈ T)
    (w : W) {x : V} (hx : x ∈ M.branch w) : x ∈ T := by
  obtain ⟨w', hww'⟩ := hK w
  obtain ⟨u, hu, v, _, huv⟩ := M.branch_adjacent w w' hww'
  have hr := (M.connSet w).2 u hu x hx
  have huT : u ∈ T := hT u v huv
  clear hu hx
  induction hr with
  | refl => exact huT
  | @tail c d _ hcd _ => exact hT d c hcd.1.symm

omit [DecidableEq V] in

theorem isMinor_of_transport {W : Type*} {K : SimpleGraph W} (hK : ∀ w, ∃ w', K.Adj w w')
    {G' G : SimpleGraph V} (T : Set V) (hT : ∀ x y, G'.Adj x y → x ∈ T) (φ : V → Finset V)
    (hconn : ∀ x ∈ T, ConnSet G ↑(φ x))
    (hdisj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (φ x) (φ y))
    (hadj : ∀ x y, G'.Adj x y → ∃ a ∈ φ x, ∃ b ∈ φ y, G.Adj a b) (h : IsMinor K G') :
    IsMinor K G := by
  classical
  obtain ⟨M⟩ := h
  have hmem := M.mem_of_edges hK T hT
  refine ⟨⟨fun w => (M.branch w).biUnion φ, ?_, ?_, ?_, ?_⟩⟩
  · intro w
    obtain ⟨x, hx⟩ := M.branch_nonempty w
    obtain ⟨a, ha⟩ := (hconn x (hmem w hx)).1
    exact ⟨a, Finset.mem_biUnion.2 ⟨x, hx, ha⟩⟩
  · intro w
    exact (connSet_iff_induce_connected _ _).1
      (connSet_biUnion T φ hconn hadj _ (M.connSet w) (fun x hx => hmem w hx))
  · intro w w' hww'
    rw [Finset.disjoint_biUnion_left]
    intro x hx
    rw [Finset.disjoint_biUnion_right]
    intro y hy
    have hxy : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.1 (M.branch_disjoint w w' hww') hx hy
    exact hdisj x (hmem w hx) y (hmem w' hy) hxy
  · intro w w' hww'
    obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent w w' hww'
    obtain ⟨a, ha, b, hb, hab⟩ := hadj u v huv
    exact ⟨a, Finset.mem_biUnion.2 ⟨u, hu, ha⟩, b, Finset.mem_biUnion.2 ⟨v, hv, hb⟩, hab⟩

omit [DecidableEq V] in
theorem K33_hasNeighbor (w : Fin 3 ⊕ Fin 3) : ∃ w', K33.Adj w w' := by
  rcases w with i | i
  · exact ⟨Sum.inr 0, by simp⟩
  · exact ⟨Sum.inl 0, by simp⟩

omit [DecidableEq V] in
theorem top_five_hasNeighbor (w : Fin 5) : ∃ w', (⊤ : SimpleGraph (Fin 5)).Adj w w' := by
  by_cases h : w = 0
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simpa using h⟩

theorem ConnSet.union_of_touch {G : SimpleGraph V} {X Y : Finset V} (hX : ConnSet G ↑X)
    (hY : ConnSet G ↑Y) (h : Touch G X Y) : ConnSet G ↑(X ∪ Y) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have hXs : (↑X : Set V) ⊆ ↑(X ∪ Y) := by intro x hx; simp_all
  have hYs : (↑Y : Set V) ⊆ ↑(X ∪ Y) := by intro x hx; simp_all
  have hab' : RIn G ↑(X ∪ Y) a b := RIn.single hab (hXs ha) (hYs hb)
  refine ⟨⟨a, hXs ha⟩, fun x hx y hy => ?_⟩
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hX.2 x hx y hy).mono_set hXs
  · exact ((hX.2 x hx a ha).mono_set hXs).trans (hab'.trans ((hY.2 b hb y hy).mono_set hYs))
  · exact ((hY.2 x hx b hb).mono_set hYs).trans
      (hab'.symm.trans ((hX.2 a ha y hy).mono_set hXs))
  · exact (hY.2 x hx y hy).mono_set hYs

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Facial.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {D : Type*}

theorem sameCycle_of_agree {β : Type*} {π π' : Perm D} (f : D → β) (hf : ∀ z, f (π z) = f z)
    {c : β} (hag : ∀ z, f z = c → π' z = π z) {d e : D} (hd : f d = c) (hde : SameCycle π d e) :
    SameCycle π' d e := by
  let s : Setoid D :=
    { r := fun a b => (f a = c ∧ f b = c ∧ SameCycle π' a b) ∨ (f a ≠ c ∧ f b ≠ c)
      iseqv := by
        refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b c'} h k => ?_⟩
        · by_cases h : f a = c
          · exact Or.inl ⟨h, h, SameCycle.refl _ _⟩
          · exact Or.inr ⟨h, h⟩
        · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h2, h1, h3.symm⟩
          · exact Or.inr ⟨h2, h1⟩
        · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases k with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
          · exact Or.inl ⟨h1, k2, h3.trans k3⟩
          · exact absurd h2 k1
          · exact absurd k1 h2
          · exact Or.inr ⟨h1, k2⟩ }
  have key : s d e := by
    refine sameCycle_of_step s (fun z => ?_) hde
    by_cases hz : f z = c
    · refine Or.inl ⟨hz, (hf z).trans hz, ?_⟩
      rw [← hag z hz]
      exact ⟨1, by simp⟩
    · exact Or.inr ⟨hz, fun h => hz ((hf z).symm.trans h)⟩
  rcases key with ⟨-, -, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hd h

theorem exists_not_rel_of_one_lt [Finite D] (s : Setoid D) (h : 1 < numClasses s) :
    ∃ a b, ¬ s a b := by
  by_contra hn
  push Not at hn
  have hsub : Subsingleton (Quotient s) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun a b => Quotient.sound (hn a b)⟩
  have := Finite.card_le_one_iff_subsingleton.2 hsub
  unfold numClasses at h
  omega

variable {V : Type*} {G : SimpleGraph V}

@[simp] theorem dartSymm_inv_apply (d : G.Dart) : (dartSymm G)⁻¹ d = d.symm := by
  rw [Perm.inv_eq_iff_eq]
  simp

theorem PlaneMap.facePerm_symm_rot_inv (M : PlaneMap G) (g : G.Dart) :
    M.facePerm (M.rot⁻¹ g).symm = g := by
  rw [PlaneMap.facePerm_apply]
  simp

theorem PlaneMap.fst_rot_inv (M : PlaneMap G) (g : G.Dart) : (M.rot⁻¹ g).fst = g.fst := by
  have := M.isRotationSystem.fst_apply (M.rot⁻¹ g)
  rw [show M.rot (M.rot⁻¹ g) = g by simp] at this
  exact this.symm

variable [DecidableEq V]

theorem fst_swap_of_fst_eq {a b w : G.Dart} (h : a.fst = b.fst) : (swap a b w).fst = w.fst := by
  by_cases ha : w = a
  · subst ha; simp [h]
  by_cases hb : w = b
  · subst hb; simp [h]
  rw [swap_apply_of_ne_of_ne ha hb]

open Classical in

theorem false_of_split {S Z : Finset V} (σ' : Perm G.Dart) (hS : ∀ u v, G.Adj u v → u ∈ S)
    (hsep : NoSmallSep G S) (hZ : Z.card ≤ 2)
    (hcyc : ∀ d e : G.Dart, d.fst = e.fst → d.fst ∉ Z → SameCycle σ' d e)
    {d1 d2 : G.Dart} (hnot : ¬ compSetoid σ' (dartSymm G) d1 d2)
    (hgood : ∀ d, ∃ e, compSetoid σ' (dartSymm G) d e ∧ e.fst ∉ Z) : False := by
  let R := compSetoid σ' (dartSymm G)
  let A := S.filter fun v => ∃ d : G.Dart, R d1 d ∧ d.fst = v
  let B := S.filter fun v => v ∈ Z ∨ ¬ ∃ d : G.Dart, R d1 d ∧ d.fst = v
  have hcov : A ∪ B = S := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hinter : A ∩ B ⊆ Z := by
    intro v hv
    obtain ⟨hA, hB⟩ := Finset.mem_inter.1 hv
    rcases (Finset.mem_filter.1 hB).2 with h | h
    · exact h
    · exact absurd (Finset.mem_filter.1 hA).2 h
  have hcard : (A ∩ B).card ≤ 2 := (Finset.card_le_card hinter).trans hZ
  have link : ∀ d d' : G.Dart, d.fst = d'.fst → d.fst ∉ Z → R d d' := fun d d' h hz =>
    compSetoid_of_sameCycle_left (hcyc d d' h hz)
  have hcross : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ G.Adj u v := by
    intro u hu huB v hv hvA huv
    obtain ⟨d, hd, hdu⟩ := (Finset.mem_filter.1 hu).2
    have huZ : u ∉ Z := fun h => huB (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, Or.inl h⟩)
    let x : G.Dart := ⟨(u, v), huv⟩
    have hdx : R d x := link d x hdu (hdu ▸ huZ)
    have hxs : R x x.symm := compSetoid_right _ _ x
    exact hvA (Finset.mem_filter.2 ⟨hS v u huv.symm, x.symm,
      R.trans hd (R.trans hdx hxs), rfl⟩)
  rcases hsep A B hcov hcard hcross with hAB | hBA
  · obtain ⟨e, he, heZ⟩ := hgood d1
    have hA : e.fst ∈ A := Finset.mem_filter.2 ⟨hS _ _ e.adj, e, he, rfl⟩
    rcases (Finset.mem_filter.1 (hAB hA)).2 with h | h
    · exact heZ h
    · exact h ⟨e, he, rfl⟩
  · obtain ⟨e, he, heZ⟩ := hgood d2
    have hB : e.fst ∈ B := Finset.mem_filter.2 ⟨hS _ _ e.adj, Or.inr fun ⟨d', hd', hfd⟩ =>
      hnot (R.trans hd' (R.trans (link d' e hfd (hfd ▸ heZ)) (R.symm he)))⟩
    obtain ⟨d', hd', hfd⟩ := (Finset.mem_filter.1 (hBA hB)).2
    exact hnot (R.trans hd' (R.trans (link d' e hfd (hfd ▸ heZ)) (R.symm he)))

variable [Finite V]

theorem PlaneMap.eq_of_sameCycle_face_of_fst (M : PlaneMap G) {S : Finset V}
    (hS : ∀ u v, G.Adj u v → u ∈ S) (hsep : NoSmallSep G S)
    (hK : numComponents M.rot (dartSymm G) ≤ 1) {g g' : G.Dart}
    (hsame : SameCycle M.facePerm g g') (hfst : g.fst = g'.fst) : g = g' := by
  classical
  have := Fintype.ofFinite V
  by_contra hne
  set p := M.rot⁻¹ g with hp
  set q := M.rot⁻¹ g' with hq
  have hpq : p ≠ q := fun h => hne (by simpa [p, q] using congrArg M.rot h)
  have hpf : p.fst = g.fst := M.fst_rot_inv g
  have hqf : q.fst = g.fst := (M.fst_rot_inv g').trans hfst.symm
  have hs : SameCycle M.rot p q := M.isRotationSystem.sameCycle p q (hpf.trans hqf.symm)
  have hf : SameCycle (M.rot * dartSymm G) ((dartSymm G)⁻¹ p) ((dartSymm G)⁻¹ q) := by
    rw [dartSymm_inv_apply, dartSymm_inv_apply]
    have h1 : SameCycle M.facePerm p.symm g :=
      ⟨1, by rw [zpow_one]; exact M.facePerm_symm_rot_inv g⟩
    have h2 : SameCycle M.facePerm q.symm g' :=
      ⟨1, by rw [zpow_one]; exact M.facePerm_symm_rot_inv g'⟩
    exact h1.trans (hsame.trans h2.symm)
  have heq := eulerDefect_mulSwap_split_face_eq hpq hs hf
  have h0 := M.eulerDefect_eq_zero
  have hnn := eulerDefect_nonneg (M.rot * swap p q) (dartSymm G)
  have : Nonempty G.Dart := ⟨g⟩
  have hK1 := one_le_numComponents M.rot (dartSymm G)
  have hK' : 1 < numComponents (M.rot * swap p q) (dartSymm G) := by
    have : (1 : ℤ) < numComponents (M.rot * swap p q) (dartSymm G) := by
      have : (numComponents M.rot (dartSymm G) : ℤ) ≤ 1 := by exact_mod_cast hK
      linarith
    exact_mod_cast this
  obtain ⟨d1, d2, hn⟩ := exists_not_rel_of_one_lt _ hK'
  refine false_of_split (Z := {g.fst}) (M.rot * swap p q) hS hsep (by simp) ?_ hn ?_
  · intro d e hde hdZ
    have hdZ' : d.fst ≠ g.fst := by simpa using hdZ
    refine sameCycle_of_agree (fun d : G.Dart => d.fst) M.isRotationSystem.fst_apply
      (c := d.fst) (fun z hz => ?_) rfl (M.isRotationSystem.sameCycle d e hde)
    have hzp : z ≠ p := fun h => hdZ' (by rw [← hz, h, hpf])
    have hzq : z ≠ q := fun h => hdZ' (by rw [← hz, h, hqf])
    simp [swap_apply_of_ne_of_ne hzp hzq]
  · intro d
    by_cases hd : d.fst = g.fst
    · refine ⟨d.symm, compSetoid_right _ _ d, ?_⟩
      simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Finset.mem_singleton]
      intro h
      exact d.adj.ne (hd.trans h.symm)
    · exact ⟨d, (compSetoid _ _).refl d, by simpa using hd⟩

theorem PlaneMap.two_faces_share (M : PlaneMap G) {S : Finset V}
    (hS : ∀ u v, G.Adj u v → u ∈ S) (hsep : NoSmallSep G S)
    (hK : numComponents M.rot (dartSymm G) ≤ 1) {g₁ g₂ g₁' g₂' : G.Dart}
    (hz : g₁.fst = g₂.fst) (hu : g₁'.fst = g₂'.fst) (hzu : g₁.fst ≠ g₁'.fst)
    (h₁ : SameCycle M.facePerm g₁ g₁') (h₂ : SameCycle M.facePerm g₂ g₂')
    (hdiff : ¬ SameCycle M.facePerm g₁ g₂) :
    (g₁.snd = g₁'.fst ∧ M.rot g₁ = g₂) ∨ (g₂.snd = g₁'.fst ∧ M.rot g₂ = g₁) := by
  classical
  have := Fintype.ofFinite V
  by_contra hn
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  set z := g₁.fst with hzdef
  set u := g₁'.fst with hudef
  have hrs := M.isRotationSystem
  set p₁ := M.rot⁻¹ g₁ with hp₁
  set q₁ := M.rot⁻¹ g₂ with hq₁
  set p₂ := M.rot⁻¹ g₁' with hp₂
  set q₂ := M.rot⁻¹ g₂' with hq₂
  have hp₁f : p₁.fst = z := M.fst_rot_inv g₁
  have hq₁f : q₁.fst = z := (M.fst_rot_inv g₂).trans hz.symm
  have hp₂f : p₂.fst = u := M.fst_rot_inv g₁'
  have hq₂f : q₂.fst = u := (M.fst_rot_inv g₂').trans hu.symm
  have hg12 : g₁ ≠ g₂ := fun h => hdiff (h ▸ SameCycle.refl _ _)
  have hg12' : g₁' ≠ g₂' := fun h => hdiff (h₁.trans ((h ▸ h₂).symm))
  have hpq₁ : p₁ ≠ q₁ := fun h => hg12 (by simpa [p₁, q₁] using congrArg M.rot h)
  have hpq₂ : p₂ ≠ q₂ := fun h => hg12' (by simpa [p₂, q₂] using congrArg M.rot h)
  have fp₁ : SameCycle M.facePerm p₁.symm g₁ :=
    ⟨1, by rw [zpow_one]; exact M.facePerm_symm_rot_inv g₁⟩
  have fq₁ : SameCycle M.facePerm q₁.symm g₂ :=
    ⟨1, by rw [zpow_one]; exact M.facePerm_symm_rot_inv g₂⟩
  have fp₂ : SameCycle M.facePerm p₂.symm g₁' :=
    ⟨1, by rw [zpow_one]; exact M.facePerm_symm_rot_inv g₁'⟩
  have fq₂ : SameCycle M.facePerm q₂.symm g₂' :=
    ⟨1, by rw [zpow_one]; exact M.facePerm_symm_rot_inv g₂'⟩

  have hs₁ : SameCycle M.rot p₁ q₁ := hrs.sameCycle p₁ q₁ (hp₁f.trans hq₁f.symm)
  have hnf₁ : ¬ SameCycle (M.rot * dartSymm G) ((dartSymm G)⁻¹ p₁) ((dartSymm G)⁻¹ q₁) := by
    rw [dartSymm_inv_apply, dartSymm_inv_apply]
    intro h
    exact hdiff (fp₁.symm.trans (h.trans fq₁))
  have e₁ := eulerDefect_mulSwap_split_noface_eq hpq₁ hs₁ hnf₁
  set σ₁ := M.rot * swap p₁ q₁ with hσ₁

  have hag₁ : ∀ w : G.Dart, w.fst = u → σ₁ w = M.rot w := by
    intro w hw
    have h1 : w ≠ p₁ := fun h => hzu (by rw [← hp₁f, ← h, hw])
    have h2 : w ≠ q₁ := fun h => hzu (by rw [← hq₁f, ← h, hw])
    simp [σ₁, swap_apply_of_ne_of_ne h1 h2]
  have hs₂ : SameCycle σ₁ p₂ q₂ :=
    sameCycle_of_agree (fun d : G.Dart => d.fst) hrs.fst_apply hag₁ hp₂f
      (hrs.sameCycle p₂ q₂ (hp₂f.trans hq₂f.symm))
  have hf₂ : SameCycle (σ₁ * dartSymm G) ((dartSymm G)⁻¹ p₂) ((dartSymm G)⁻¹ q₂) := by
    rw [hσ₁, mulSwap_mul_eq, dartSymm_inv_apply, dartSymm_inv_apply, dartSymm_inv_apply,
      dartSymm_inv_apply]
    have hn' : ¬ SameCycle (M.rot * dartSymm G) p₁.symm q₁.symm := by
      simpa using hnf₁
    have a1 : SameCycle (M.rot * dartSymm G * swap p₁.symm q₁.symm) p₁.symm p₂.symm :=
      sameCycle_mulSwap_of_not_left hn' (fp₁.trans (h₁.trans fp₂.symm))
    have a2 : SameCycle (M.rot * dartSymm G * swap p₁.symm q₁.symm) p₁.symm q₂.symm :=
      sameCycle_mulSwap_of_not_right hn' (fq₁.trans (h₂.trans fq₂.symm))
    exact a1.symm.trans a2
  have e₂ := eulerDefect_mulSwap_split_face_eq hpq₂ hs₂ hf₂
  set σ₂ := σ₁ * swap p₂ q₂ with hσ₂
  have h0 := M.eulerDefect_eq_zero
  have hnn := eulerDefect_nonneg σ₂ (dartSymm G)
  have : Nonempty G.Dart := ⟨g₁⟩
  have hK1 := one_le_numComponents M.rot (dartSymm G)
  have hK' : 1 < numComponents σ₂ (dartSymm G) := by
    have : (1 : ℤ) < numComponents σ₂ (dartSymm G) := by
      have : (numComponents M.rot (dartSymm G) : ℤ) ≤ 1 := by exact_mod_cast hK
      linarith
    exact_mod_cast this
  obtain ⟨d1, d2, hnd⟩ := exists_not_rel_of_one_lt _ hK'

  have hag₂ : ∀ w : G.Dart, w.fst ≠ z → w.fst ≠ u → σ₂ w = M.rot w := by
    intro w hwz hwu
    have h1 : w ≠ p₂ := fun h => hwu (h ▸ hp₂f)
    have h2 : w ≠ q₂ := fun h => hwu (h ▸ hq₂f)
    have h3 : w ≠ p₁ := fun h => hwz (h ▸ hp₁f)
    have h4 : w ≠ q₁ := fun h => hwz (h ▸ hq₁f)
    simp [σ₂, σ₁, swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4]
  have hσ₂z : ∀ w : G.Dart, w.fst = z → σ₂ w = σ₁ w := by
    intro w hw
    have h1 : w ≠ p₂ := fun h => hzu (by rw [← hw, h, hp₂f])
    have h2 : w ≠ q₂ := fun h => hzu (by rw [← hw, h, hq₂f])
    simp [σ₂, swap_apply_of_ne_of_ne h1 h2]
  have hσ₂f : ∀ w : G.Dart, (σ₂ w).fst = w.fst := by
    intro w
    simp only [σ₂, σ₁, Perm.mul_apply]
    rw [hrs.fst_apply, fst_swap_of_fst_eq (hp₁f.trans hq₁f.symm),
      fst_swap_of_fst_eq (hp₂f.trans hq₂f.symm)]
  refine false_of_split (Z := {z, u}) σ₂ hS hsep (Finset.card_le_two) ?_ hnd ?_
  · intro d e hde hdZ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdZ
    refine sameCycle_of_agree (fun d : G.Dart => d.fst) hrs.fst_apply (c := d.fst)
      (fun w hw => hag₂ w (hw ▸ hdZ.1) (hw ▸ hdZ.2)) rfl (hrs.sameCycle d e hde)
  · intro d
    by_cases hd : d.fst ∈ ({z, u} : Finset V)
    · by_cases hd' : d.snd ∈ ({z, u} : Finset V)
      ·
        obtain ⟨w, hwd, hwz, hwu⟩ : ∃ w : G.Dart, compSetoid σ₂ (dartSymm G) d w ∧
            w.fst = z ∧ w.snd = u := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
          rcases hd with h | h <;> rcases hd' with h' | h'
          · exact absurd (h.trans h'.symm) d.adj.ne
          · exact ⟨d, (compSetoid _ _).refl d, h, h'⟩
          · exact ⟨d.symm, compSetoid_right _ _ d, by simpa using h', by simpa using h⟩
          · exact absurd (h.trans h'.symm) d.adj.ne
        by_cases hfix : σ₂ w = w
        · exfalso
          rw [hσ₂z w hwz] at hfix
          simp only [σ₁, Perm.mul_apply] at hfix
          by_cases a : w = p₁
          · rw [a, swap_apply_left] at hfix

            have hg : g₂ = p₁ := by simpa [q₁] using hfix
            refine hn2 ?_ ?_
            · rw [hg, ← a, hwu]
            · rw [hg]; simp [p₁]
          by_cases b : w = q₁
          · rw [b, swap_apply_right] at hfix
            have hg : g₁ = q₁ := by simpa [p₁] using hfix
            refine hn1 ?_ ?_
            · rw [hg, ← b, hwu]
            · rw [hg]; simp [q₁]
          rw [swap_apply_of_ne_of_ne a b] at hfix
          have e1 : g₁ = w := (hrs.sameCycle w g₁ (hwz.trans rfl)).eq_of_left hfix |>.symm
          have e2 : g₂ = w := (hrs.sameCycle w g₂ (hwz.trans hz)).eq_of_left hfix |>.symm
          exact hg12 (e1.trans e2.symm)
        · refine ⟨(σ₂ w).symm, ?_, ?_⟩
          · exact (compSetoid _ _).trans hwd ((compSetoid _ _).trans
              (compSetoid_left _ _ w) (compSetoid_right _ _ _))
          · have hf : (σ₂ w).fst = z := (hσ₂f w).trans hwz
            have hne : (σ₂ w).snd ≠ u := by
              intro h
              apply hfix
              exact (SimpleGraph.Dart.ext_iff _ _).2
                (Prod.ext (hf.trans hwz.symm) (h.trans hwu.symm))
            simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun h => (σ₂ w).adj.ne (hf.trans h.symm), hne⟩
      · exact ⟨d.symm, compSetoid_right _ _ d, by simpa using hd'⟩
    · exact ⟨d, (compSetoid _ _).refl d, hd⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/EdgeAdd.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

theorem perm_apply_inv_self {D : Type*} (π : Perm D) (x : D) : π (π⁻¹ x) = x := by simp

section Ext

variable {D D' : Type*} (ι : D' → D) (hι : Function.Injective ι)

open Classical in

noncomputable def extPerm (π : Perm D') : Perm D :=
  ofSubtype ((Equiv.ofInjective ι hι).permCongr π)

theorem extPerm_apply (π : Perm D') (z : D') : extPerm ι hι π (ι z) = ι (π z) := by
  classical
  unfold extPerm
  rw [ofSubtype_apply_of_mem _ ⟨z, rfl⟩]
  have : (⟨ι z, ⟨z, rfl⟩⟩ : Set.range ι) = Equiv.ofInjective ι hι z := rfl
  rw [this, permCongr_apply, symm_apply_apply]
  rfl

theorem extPerm_apply_of_not (π : Perm D') {d : D} (hd : d ∉ Set.range ι) :
    extPerm ι hι π d = d := by
  classical
  unfold extPerm
  exact ofSubtype_apply_of_not_mem _ hd

theorem extPerm_inv_apply (π : Perm D') (z : D') : (extPerm ι hι π)⁻¹ (ι z) = ι (π⁻¹ z) := by
  rw [Perm.inv_eq_iff_eq, extPerm_apply, perm_apply_inv_self]

theorem eulerDefect_extPerm [Finite D] (σ α : Perm D') :
    eulerDefect (extPerm ι hι σ) (extPerm ι hι α) = eulerDefect σ α := by
  classical
  unfold extPerm
  rw [eulerDefect_ofSubtype, eulerDefect_permCongr]

theorem cycleCount_extPerm [Finite D] (π : Perm D') :
    cycleCount (extPerm ι hι π) = cycleCount π + Nat.card {d // d ∉ Set.range ι} := by
  classical
  unfold extPerm
  rw [cycleCount_ofSubtype, cycleCount_permCongr]

end Ext

section Insert

variable {D : Type*} [DecidableEq D] {σ : Perm D} {h n : D}

theorem insertBefore_apply_of_eq {m : D} (hm : σ m = h) (hσn : σ n = n) (hhn : h ≠ n) :
    insertBefore σ h n m = n := by
  have : m = σ⁻¹ h := by rw [← hm]; simp
  rw [this]
  exact insertBefore_apply_pred hσn hhn

theorem insertBefore_apply_of_ne' {u : D} (h1 : σ u ≠ h) (h2 : u ≠ n) :
    insertBefore σ h n u = σ u :=
  insertBefore_apply_of_ne (fun e => h1 (by rw [e]; simp)) h2

end Insert

theorem sameCycle_of_two_step {D D' : Type*} {π : Perm D'} {φ : Perm D} (f : D' → D)
    (hf : ∀ z, φ (f z) = f (π z) ∨ φ (φ (f z)) = f (π z)) {a b : D'} (h : SameCycle π a b) :
    SameCycle φ (f a) (f b) := by
  have := sameCycle_of_step (Setoid.comap f (SameCycle.setoid φ)) (fun z => by
    rw [Setoid.comap_rel]
    change SameCycle φ _ _
    rcases hf z with e | e
    · rw [← e]; exact ⟨1, by simp⟩
    · rw [← e]; exact ⟨2, by rw [zpow_two, Perm.mul_apply]⟩) h
  rwa [Setoid.comap_rel] at this

theorem exists_planeMap_of_hypermap {D : Type*} [Finite D] {V : Type*} [Finite V]
    {G : SimpleGraph V} (σ α : Perm D) (hdef : eulerDefect σ α ≤ 0) (τ : D → G.Dart)
    (hτ : Function.Bijective τ) (hα : ∀ d, τ (α d) = (τ d).symm)
    (hσ : ∀ d, (τ (σ d)).fst = (τ d).fst)
    (hc : cycleCount σ ≤ Nat.card {v // ∃ u, G.Adj v u}) :
    ∃ P : PlaneMap G, ∀ d, P.rot (τ d) = τ (σ d) := by
  classical
  let e := Equiv.ofBijective τ hτ
  have he : ∀ d, e d = τ d := fun _ => rfl
  have : Finite G.Dart := Finite.of_equiv D e
  have hpc : ∀ (π : Perm D) d, (e.permCongr π) d = τ (π (e.symm d)) := fun π d => by
    simp [Equiv.permCongr_apply, he]
  have hsymm : e.permCongr α = dartSymm G := by
    refine Equiv.ext fun d => ?_
    rw [hpc, hα, ← he, Equiv.apply_symm_apply]
    rfl
  have hfst : ∀ d, ((e.permCongr σ) d).fst = d.fst := fun d => by
    rw [hpc, hσ, ← he, Equiv.apply_symm_apply]
  have hcc : cycleCount (e.permCongr σ) ≤ Nat.card (Set.range fun d : G.Dart => d.fst) := by
    rw [cycleCount_permCongr, natCard_range_fst]
    exact hc
  refine ⟨⟨e.permCongr σ, ⟨hfst, fun d d' hdd => ?_⟩, ?_⟩, fun d => ?_⟩
  · exact sameCycle_of_cycleCount_le _ (fun d : G.Dart => d.fst) hfst hcc hdd
  · rw [← hsymm, eulerDefect_permCongr]
    exact le_antisymm hdef (eulerDefect_nonneg σ α)
  · change (e.permCongr σ) (e d) = τ (σ d)
    rw [hpc, Equiv.symm_apply_apply]

section AddEdge

variable {V : Type*} [Finite V] [DecidableEq V] {G G' : SimpleGraph V} (M : PlaneMap G) {u v : V}
  (hadj : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))

include hadj in

def inclDart (z : G.Dart) : G'.Dart := ⟨z.toProd, (hadj _ _).2 (Or.inl z.adj)⟩

omit [Finite V] [DecidableEq V] in
include hadj in
theorem inclDart_injective : Function.Injective (inclDart hadj) := by
  intro z z' h
  have h' := congrArg SimpleGraph.Dart.toProd h
  exact (SimpleGraph.Dart.ext_iff _ _).2 h'

omit [Finite V] [DecidableEq V] in
include hadj in
theorem ne_of_addEdge : u ≠ v := by
  rintro rfl
  exact G'.loopless.irrefl u ((hadj u u).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))

omit [DecidableEq V] in

theorem exists_planeMap_addEdge (huv : ¬ G.Adj u v) (p q : G.Dart) (hp : p.fst = u)
    (hq : q.fst = v) (hf : SameCycle M.facePerm p q) :
    ∃ P : PlaneMap G', ∀ z : G.Dart, z ≠ M.rot⁻¹ p → z ≠ M.rot⁻¹ q →
      P.rot (inclDart hadj z) = inclDart hadj (M.rot z) := by
  classical
  classical
  have := Fintype.ofFinite V
  have hne := ne_of_addEdge hadj
  set ι := inclDart hadj with hιdef
  have hι := inclDart_injective hadj
  let c : G'.Dart := ⟨(u, v), (hadj u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let d : G'.Dart := ⟨(v, u), (hadj v u).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hcd : c ≠ d := fun e => hne (congrArg (fun z : G'.Dart => z.fst) e)
  have hc : c ∉ Set.range ι := by
    rintro ⟨z, hz⟩
    have h' : z.toProd = (u, v) := by have h' := congrArg SimpleGraph.Dart.toProd hz; exact h'
    have hadjz := z.adj
    rw [show z.fst = u from congrArg Prod.fst h', show z.snd = v from congrArg Prod.snd h']
      at hadjz
    exact huv hadjz
  have hd : d ∉ Set.range ι := by
    rintro ⟨z, hz⟩
    have h' : z.toProd = (v, u) := by have h' := congrArg SimpleGraph.Dart.toProd hz; exact h'
    have hadjz := z.adj
    rw [show z.fst = v from congrArg Prod.fst h', show z.snd = u from congrArg Prod.snd h']
      at hadjz
    exact huv hadjz.symm
  have hcover : ∀ e : G'.Dart, e ∈ Set.range ι ∨ e = c ∨ e = d := by
    intro e
    rcases (hadj e.fst e.snd).1 e.adj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨e.toProd, h⟩, rfl⟩
    · exact Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr ((SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)))
  have hpq : p ≠ q := fun e => hne (by rw [← hp, ← hq, e])
  have hpq' : M.rot⁻¹ p ≠ M.rot⁻¹ q := fun e => hpq (M.rot⁻¹.injective e)
  set σ0 := extPerm ι hι M.rot with hσ0
  set α0 := extPerm ι hι (dartSymm G) with hα0
  have hσ0c : σ0 c = c := extPerm_apply_of_not ι hι _ hc
  have hσ0d : σ0 d = d := extPerm_apply_of_not ι hι _ hd
  have hα0c : α0 c = c := extPerm_apply_of_not ι hι _ hc
  have hα0d : α0 d = d := extPerm_apply_of_not ι hι _ hd
  have hσ0ι : ∀ z, σ0 (ι z) = ι (M.rot z) := extPerm_apply ι hι _
  have hα0ι : ∀ z, α0 (ι z) = ι z.symm := extPerm_apply ι hι _
  have hιc : ∀ z, ι z ≠ c := fun z e => hc ⟨z, e⟩
  have hιd : ∀ z, ι z ≠ d := fun z e => hd ⟨z, e⟩
  set σ1 := insertBefore σ0 (ι p) c with hσ1
  set σ2 := insertBefore σ1 (ι q) d with hσ2
  have e1p : σ1 (ι (M.rot⁻¹ p)) = c :=
    insertBefore_apply_of_eq (by rw [hσ0ι, perm_apply_inv_self]) hσ0c (hιc p)
  have e1z : ∀ z, z ≠ M.rot⁻¹ p → σ1 (ι z) = ι (M.rot z) := fun z hz => by
    rw [insertBefore_apply_of_ne' _ (hιc z), hσ0ι]
    rw [hσ0ι]
    exact fun e => hz (by rw [← hι e]; simp)
  have e1c : σ1 c = ι p := insertBefore_apply_new
  have e1d : σ1 d = d := by
    rw [insertBefore_apply_of_ne' _ hcd.symm, hσ0d]
    rw [hσ0d]
    exact (hιd p).symm
  have e2q : σ2 (ι (M.rot⁻¹ q)) = d :=
    insertBefore_apply_of_eq (by rw [e1z _ hpq'.symm, perm_apply_inv_self]) e1d (hιd q)
  have e2z : ∀ z, z ≠ M.rot⁻¹ q → σ2 (ι z) = σ1 (ι z) := fun z hz => by
    refine insertBefore_apply_of_ne' ?_ (hιd z)
    intro e
    by_cases hzp : z = M.rot⁻¹ p
    · rw [hzp, e1p] at e
      exact hιc q e.symm
    · rw [e1z z hzp] at e
      exact hz (by rw [← hι e]; simp)
  have e2d : σ2 d = ι q := insertBefore_apply_new
  have e2c : σ2 c = ι p := by
    rw [insertBefore_apply_of_ne' _ hcd, e1c]
    rw [e1c]
    exact fun e => hpq (hι e)

  set φ := σ2 * α0 with hφ
  have hstep : ∀ z, φ (ι z) = ι (M.facePerm z) ∨ φ (φ (ι z)) = ι (M.facePerm z) := by
    intro z
    simp only [hφ, Perm.mul_apply, hα0ι, PlaneMap.facePerm_apply]
    by_cases hzq : z.symm = M.rot⁻¹ q
    · right
      rw [hzq, e2q, hα0d, e2d, perm_apply_inv_self]
    by_cases hzp : z.symm = M.rot⁻¹ p
    · right
      rw [e2z _ hzq, hzp, e1p, hα0c, e2c, perm_apply_inv_self]
    · left
      rw [e2z _ hzq, e1z _ hzp]
  have hpqφ : SameCycle φ (ι p) (ι q) := sameCycle_of_two_step ι hstep hf
  have hcφ : φ c = ι p := by rw [hφ, Perm.mul_apply, hα0c, e2c]
  have hdφ : φ d = ι q := by rw [hφ, Perm.mul_apply, hα0d, e2d]
  have hfcd : SameCycle φ c d := by
    have h1 : SameCycle φ c (ι p) := hcφ ▸ (sameCycle_apply_right.2 (SameCycle.refl φ c))
    have h2 : SameCycle φ d (ι q) := hdφ ▸ (sameCycle_apply_right.2 (SameCycle.refl φ d))
    exact h1.trans (hpqφ.trans h2.symm)

  have hdef0 : eulerDefect σ0 α0 = 0 := by
    rw [hσ0, hα0, eulerDefect_extPerm]
    exact M.eulerDefect_eq_zero
  have hdef1 : eulerDefect σ1 α0 = 0 := by
    rw [hσ1, eulerDefect_insertBefore hσ0c hα0c (hιc p), hdef0]
  have hdef2 : eulerDefect σ2 α0 = 0 := by
    rw [hσ2, eulerDefect_insertBefore e1d hα0d (hιd q), hdef1]
  have hdef : eulerDefect σ2 (α0 * swap c d) ≤ 0 :=
    (eulerDefect_mulSwap_right_le hcd hα0c hα0d hfcd).trans hdef2.le

  have hcard : Nat.card {e // e ∉ Set.range ι} ≤ 2 := by
    have : Function.Injective fun e : {e // e ∉ Set.range ι} => decide (e.1 = c) := by
      intro e e' h
      rcases hcover e.1 with h1 | h1 | h1
      · exact absurd h1 e.2
      · rcases hcover e'.1 with h2 | h2 | h2
        · exact absurd h2 e'.2
        · exact Subtype.ext (h1.trans h2.symm)
        · simp [h1, h2, Ne.symm hcd] at h
      · rcases hcover e'.1 with h2 | h2 | h2
        · exact absurd h2 e'.2
        · simp [h1, h2, Ne.symm hcd] at h
        · exact Subtype.ext (h1.trans h2.symm)
    have := Nat.card_le_card_of_injective _ this
    simpa using this
  have hcc : cycleCount σ2 ≤ Nat.card {w // ∃ t, G'.Adj w t} := by
    have h1 := cycleCount_insertBefore (σ := σ0) (h := ι p) hσ0c (hιc p)
    have h2 := cycleCount_insertBefore (σ := σ1) (h := ι q) e1d (hιd q)
    have h3 := cycleCount_extPerm ι hι M.rot
    rw [cycleCount_eq_card_nonisolated M.isRotationSystem] at h3
    have h4 : Nat.card {w // ∃ t, G.Adj w t} ≤ Nat.card {w // ∃ t, G'.Adj w t} :=
      Nat.card_le_card_of_injective (fun w => ⟨w.1, w.2.elim fun t ht =>
        ⟨t, (hadj _ _).2 (Or.inl ht)⟩⟩)
        (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
    rw [← hσ1] at h1
    rw [← hσ2] at h2
    rw [← hσ0] at h3
    omega

  have hα : ∀ e, (α0 * swap c d) e = e.symm := by
    intro e
    rcases hcover e with ⟨z, rfl⟩ | rfl | rfl
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hιc z) (hιd z), hα0ι]
      rfl
    · rw [Perm.mul_apply, swap_apply_left, hα0d]
      rfl
    · rw [Perm.mul_apply, swap_apply_right, hα0c]
      rfl
  have hfst : ∀ e, (σ2 e).fst = e.fst := by
    intro e
    rcases hcover e with ⟨z, rfl⟩ | rfl | rfl
    · by_cases hzq : z = M.rot⁻¹ q
      · rw [hzq, e2q]
        change v = (M.rot⁻¹ q).fst
        rw [M.fst_rot_inv, hq]
      by_cases hzp : z = M.rot⁻¹ p
      · rw [e2z _ hzq, hzp, e1p]
        change u = (M.rot⁻¹ p).fst
        rw [M.fst_rot_inv, hp]
      · rw [e2z _ hzq, e1z _ hzp]
        exact M.isRotationSystem.fst_apply z
    · rw [e2c]; exact hp
    · rw [e2d]; exact hq
  obtain ⟨P, hP⟩ := exists_planeMap_of_hypermap σ2 (α0 * swap c d) hdef id Function.bijective_id
    hα hfst hcc
  refine ⟨P, fun z hzp hzq => ?_⟩
  have := hP (ι z)
  simp only [id] at this
  rw [this, e2z _ hzq, e1z _ hzp]

end AddEdge

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/FaceRing.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V}

namespace PlaneMap

variable (M : PlaneMap G)

omit [DecidableEq V] [Finite V] in
theorem sameCycle_face_rot_symm (a : G.Dart) : SameCycle M.facePerm (M.rot a) a.symm := by
  have h : SameCycle M.facePerm a.symm (M.rot a) :=
    ⟨1, by rw [zpow_one, facePerm_apply, SimpleGraph.Dart.symm_symm]⟩
  exact h.symm

omit [DecidableEq V] in
theorem exists_faceLen (a : G.Dart) : ∃ n : ℕ, (M.facePerm ^ n) (M.rot a) = a.symm := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, -, hi⟩ := (M.sameCycle_face_rot_symm a).exists_pow_eq'
  exact ⟨i, hi⟩

open Classical in

noncomputable def faceLen (a : G.Dart) : ℕ := Nat.find (M.exists_faceLen a)

theorem faceLen_spec (a : G.Dart) : (M.facePerm ^ M.faceLen a) (M.rot a) = a.symm := by
  classical
  exact Nat.find_spec (M.exists_faceLen a)

theorem faceLen_min (a : G.Dart) {n : ℕ} (h : n < M.faceLen a) :
    (M.facePerm ^ n) (M.rot a) ≠ a.symm := by
  classical
  exact Nat.find_min (M.exists_faceLen a) h

noncomputable def ringSet (a : G.Dart) : Finset V :=
  (Finset.Ico 1 (M.faceLen a)).image fun n => ((M.facePerm ^ n) (M.rot a)).fst

theorem mem_ringSet {a : G.Dart} {v : V} :
    v ∈ M.ringSet a ↔ ∃ n, 1 ≤ n ∧ n < M.faceLen a ∧ ((M.facePerm ^ n) (M.rot a)).fst = v := by
  simp [ringSet, and_assoc]

omit [DecidableEq V] [Finite V] in
theorem fst_facePerm_pow_succ (d : G.Dart) (n : ℕ) :
    ((M.facePerm ^ (n + 1)) d).fst = ((M.facePerm ^ n) d).snd := by
  rw [pow_succ', Perm.mul_apply, facePerm_apply, M.isRotationSystem.fst_apply]
  rfl

theorem faceLen_pos (a : G.Dart) : 0 < M.faceLen a := by
  rcases Nat.eq_zero_or_pos (M.faceLen a) with h | h
  · have := M.faceLen_spec a
    rw [h, pow_zero, Perm.one_apply] at this
    have hf := congrArg (fun d : G.Dart => d.fst) this
    simp only [M.isRotationSystem.fst_apply, SimpleGraph.Dart.symm_toProd, Prod.fst_swap] at hf
    exact absurd hf a.adj.ne
  · exact h

theorem facePerm_pow_ne_rot (a : G.Dart) {n : ℕ} (h0 : 0 < n) (hn : n < M.faceLen a) :
    (M.facePerm ^ n) (M.rot a) ≠ M.rot a := by
  intro h
  have := M.faceLen_spec a
  have e : M.faceLen a = (M.faceLen a - n) + n := by omega
  rw [e, pow_add, Perm.mul_apply, h] at this
  exact M.faceLen_min a (by omega) this

theorem one_lt_faceLen {a : G.Dart} (ha : M.rot a ≠ a) : 1 < M.faceLen a := by
  have h0 := M.faceLen_pos a
  by_contra h
  have h1 : M.faceLen a = 1 := by omega
  have := M.faceLen_spec a
  rw [h1, pow_one, facePerm_apply] at this

  have hf := congrArg (fun d : G.Dart => d.fst) this
  simp only [M.isRotationSystem.fst_apply, SimpleGraph.Dart.symm_toProd, Prod.fst_swap] at hf
  apply ha
  refine (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (M.isRotationSystem.fst_apply a) hf)

theorem ringSet_mem_snd_rot {a : G.Dart} (ha : M.rot a ≠ a) : (M.rot a).snd ∈ M.ringSet a := by
  rw [mem_ringSet]
  refine ⟨1, le_rfl, M.one_lt_faceLen ha, ?_⟩
  have := M.fst_facePerm_pow_succ (M.rot a) 0
  simpa using this

variable {S : Finset V} (hS : ∀ u v, G.Adj u v → u ∈ S) (hsep : NoSmallSep G S)
  (hK : numComponents M.rot (dartSymm G) ≤ 1)
include hS hsep hK

theorem not_mem_ringSet_fst (a : G.Dart) : a.fst ∉ M.ringSet a := by
  rw [mem_ringSet]
  rintro ⟨n, h1, h2, h3⟩
  have hs : SameCycle M.facePerm ((M.facePerm ^ n) (M.rot a)) (M.rot a) :=
    sameCycle_pow_left.2 (SameCycle.refl _ _)
  have := M.eq_of_sameCycle_face_of_fst hS hsep hK hs
    (h3.trans (M.isRotationSystem.fst_apply a).symm)
  exact M.facePerm_pow_ne_rot a (by omega) h2 this

theorem not_mem_ringSet_snd (a : G.Dart) : a.snd ∉ M.ringSet a := by
  rw [mem_ringSet]
  rintro ⟨n, h1, h2, h3⟩
  have hs : SameCycle M.facePerm ((M.facePerm ^ n) (M.rot a)) a.symm :=
    sameCycle_pow_left.2 (M.sameCycle_face_rot_symm a)
  have := M.eq_of_sameCycle_face_of_fst hS hsep hK hs (by simpa using h3)
  exact M.faceLen_min a h2 this

omit hS hsep hK in
theorem connSet_ringSet {a : G.Dart} (ha : M.rot a ≠ a) : ConnSet G ↑(M.ringSet a) := by
  have h1 := M.one_lt_faceLen ha
  have key : ∀ m, 1 ≤ m → m < M.faceLen a →
      ConnSet G ↑((Finset.Ico 1 (m + 1)).image fun n => ((M.facePerm ^ n) (M.rot a)).fst) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show Finset.Ico 1 (0 + 1 + 1) = {1} by decide, Finset.image_singleton,
          Finset.coe_singleton]
        exact connSet_singleton G _
      · have e : (Finset.Ico 1 (m + 1 + 1)).image (fun n => ((M.facePerm ^ n) (M.rot a)).fst) =
            insert ((M.facePerm ^ (m + 1)) (M.rot a)).fst
              ((Finset.Ico 1 (m + 1)).image fun n => ((M.facePerm ^ n) (M.rot a)).fst) := by
          rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.image_insert]
        rw [e, Finset.coe_insert]
        refine (ih hm (by omega)).insert_adj (b := ((M.facePerm ^ m) (M.rot a)).fst) ?_ ?_
        · simp only [Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
          exact ⟨m, ⟨hm, by omega⟩, rfl⟩
        · rw [M.fst_facePerm_pow_succ]
          exact ((M.facePerm ^ m) (M.rot a)).adj.symm
  have := key (M.faceLen a - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

omit hS hsep hK in
theorem touch_ringSet_rot {a : G.Dart} (ha : M.rot a ≠ a) :
    Touch G (M.ringSet (M.rot a)) (M.ringSet a) := by
  have ha' : M.rot (M.rot a) ≠ M.rot a := fun h => ha (M.rot.injective h)
  have h1 := M.one_lt_faceLen ha'
  set L := M.faceLen (M.rot a)
  refine ⟨((M.facePerm ^ (L - 1)) (M.rot (M.rot a))).fst, ?_, (M.rot a).snd,
    M.ringSet_mem_snd_rot ha, ?_⟩
  · rw [mem_ringSet]
    exact ⟨L - 1, by omega, by omega, rfl⟩
  · have hs := M.fst_facePerm_pow_succ (M.rot (M.rot a)) (L - 1)
    rw [Nat.sub_add_cancel (by omega), M.faceLen_spec] at hs
    have hadj := ((M.facePerm ^ (L - 1)) (M.rot (M.rot a))).adj
    rw [← hs] at hadj
    simpa using hadj

theorem disjoint_ringSet {a b : G.Dart} (hab : a ≠ b) (hfst : a.fst = b.fst) :
    Disjoint (M.ringSet a) (M.ringSet b) := by
  rw [Finset.disjoint_left]
  intro u hua hub
  have hua' := hua
  have hub' := hub
  rw [mem_ringSet] at hua' hub'
  obtain ⟨n, hn1, hn2, hn3⟩ := hua'
  obtain ⟨m, hm1, hm2, hm3⟩ := hub'
  have hrs := M.isRotationSystem
  have hdiff : ¬ SameCycle M.facePerm (M.rot a) (M.rot b) := by
    intro h
    exact hab (M.rot.injective (M.eq_of_sameCycle_face_of_fst hS hsep hK h
      (by rw [hrs.fst_apply, hrs.fst_apply, hfst])))
  have hzu : (M.rot a).fst ≠ ((M.facePerm ^ n) (M.rot a)).fst := by
    rw [hrs.fst_apply, hn3]
    intro h
    exact M.not_mem_ringSet_fst hS hsep hK a (h ▸ hua)
  rcases M.two_faces_share hS hsep hK (g₁ := M.rot a) (g₂ := M.rot b)
      (g₁' := (M.facePerm ^ n) (M.rot a)) (g₂' := (M.facePerm ^ m) (M.rot b))
      (by rw [hrs.fst_apply, hrs.fst_apply, hfst]) (by rw [hn3, hm3]) hzu
      ⟨n, by simp⟩ ⟨m, by simp⟩ hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : M.rot a = b := M.rot.injective h2
    rw [hn3, hb] at h1
    exact M.not_mem_ringSet_snd hS hsep hK b (h1 ▸ hub)
  · have ha' : M.rot b = a := M.rot.injective h2
    rw [hn3, ha'] at h1
    exact M.not_mem_ringSet_snd hS hsep hK a (h1 ▸ hua)

end PlaneMap

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/K5Model.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*} {G : SimpleGraph V}

theorem fin5_exists_third (a b : Fin 5) : ∃ c, c ≠ a ∧ c ≠ b := by
  revert a b; decide

theorem fin5_exists_two_ne (i : Fin 5) : ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  revert i; decide

theorem fin5_exists_rest (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ d ≠ e := by
  revert a b c; decide

theorem pair_choice_bool : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Bool,
    (x0 || y0) = true → (x1 || y1) = true → (x2 || y2) = true → (x3 || y3) = true →
    ((x0 && x1) || (x0 && x2) || (x0 && x3) || (x1 && x2) || (x1 && x3) || (x2 && x3)) = true →
    ((y0 && y1) || (y0 && y2) || (y0 && y3) || (y1 && y2) || (y1 && y3) || (y2 && y3)) = true →
    ((x0 && x1 && y2 && y3) || (x0 && x2 && y1 && y3) || (x0 && x3 && y1 && y2) ||
      (x1 && x2 && y0 && y3) || (x1 && x3 && y0 && y2) || (x2 && x3 && y0 && y1)) = true := by
  decide

theorem pair_choice_fin4 (p q : Fin 4 → Prop) (hpq : ∀ k, p k ∨ q k)
    (hp : ∃ k l, k ≠ l ∧ p k ∧ p l) (hq : ∃ k l, k ≠ l ∧ q k ∧ q l) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ p a ∧ p b ∧ q c ∧ q d := by
  classical
  have key := pair_choice_bool (decide (p 0)) (decide (p 1)) (decide (p 2)) (decide (p 3))
    (decide (q 0)) (decide (q 1)) (decide (q 2)) (decide (q 3))
    (by simpa using hpq 0) (by simpa using hpq 1) (by simpa using hpq 2) (by simpa using hpq 3)
    (by
      obtain ⟨k, l, hkl, hk, hl⟩ := hp
      fin_cases k <;> fin_cases l <;> simp_all)
    (by
      obtain ⟨k, l, hkl, hk, hl⟩ := hq
      fin_cases k <;> fin_cases l <;> simp_all)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at key
  rcases key with ((((⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) |
    ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      h1, h2, h3, h4⟩
  · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      h1, h2, h3, h4⟩
  · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      h1, h2, h3, h4⟩
  · exact ⟨1, 2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide,
      h1, h2, h3, h4⟩
  · exact ⟨1, 3, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide,
      h1, h2, h3, h4⟩
  · exact ⟨2, 3, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide,
      h1, h2, h3, h4⟩

theorem pair_choice_fin5 (i : Fin 5) (p q : Fin 5 → Prop) (hpq : ∀ k, k ≠ i → p k ∨ q k)
    (hp : ∃ k l, k ≠ l ∧ k ≠ i ∧ l ≠ i ∧ p k ∧ p l)
    (hq : ∃ k l, k ≠ l ∧ k ≠ i ∧ l ≠ i ∧ q k ∧ q l) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i ∧ p a ∧ p b ∧ q c ∧ q d := by
  have conv : ∀ r : Fin 5 → Prop, (∃ k l, k ≠ l ∧ k ≠ i ∧ l ≠ i ∧ r k ∧ r l) →
      ∃ k l : Fin 4, k ≠ l ∧ r (i.succAbove k) ∧ r (i.succAbove l) := by
    rintro r ⟨k, l, hkl, hki, hli, hk, hl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hli
    exact ⟨k', l', fun h => hkl (h ▸ rfl), hk, hl⟩
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, ha, hb, hc, hd⟩ :=
    pair_choice_fin4 (fun k => p (i.succAbove k)) (fun k => q (i.succAbove k))
      (fun k => hpq _ (Fin.succAbove_ne i k)) (conv p hp) (conv q hq)
  have inj := Fin.succAbove_right_injective (p := i)
  exact ⟨_, _, _, _, fun h => hab (inj h), fun h => hcd (inj h), fun h => hac (inj h),
    fun h => had (inj h), fun h => hbc (inj h), fun h => hbd (inj h), Fin.succAbove_ne i a,
    Fin.succAbove_ne i b, Fin.succAbove_ne i c, Fin.succAbove_ne i d, ha, hb, hc, hd⟩

namespace CliqueMinorModel

def size {k : ℕ} (M : CliqueMinorModel G k) : ℕ := ∑ i, (M.branch i).card

def replace {k : ℕ} (M : CliqueMinorModel G k) (i : Fin k) (B' : Finset V)
    (hc : ConnSet G ↑B') (hsub : B' ⊆ M.branch i)
    (ht : ∀ j, j ≠ i → Touch G B' (M.branch j)) : CliqueMinorModel G k :=
  CliqueMinorModel.ofConnSet (Function.update M.branch i B')
    (fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simpa [hj] using M.connSet j)
    (fun j l hjl => by
      by_cases hj : j = i
      · subst hj
        have hl : l ≠ j := fun h => hjl h.symm
        simpa [hl] using (M.branch_disjoint j l hjl).mono_left hsub
      · by_cases hl : l = i
        · subst hl
          simpa [hj] using (M.branch_disjoint j l hjl).mono_right hsub
        · simpa [hj, hl] using M.branch_disjoint j l hjl)
    (fun j l hjl => by
      by_cases hj : j = i
      · subst hj
        have hl : l ≠ j := fun h => hjl h.symm
        simpa [hl, Touch] using ht l hl
      · by_cases hl : l = i
        · subst hl
          obtain ⟨a, ha, b, hb, hab⟩ := ht j hj
          exact ⟨b, by simpa [hj] using hb, a, by simpa using ha, hab.symm⟩
        · simpa [hj, hl] using M.branch_adjacent j l hjl)

theorem size_replace_lt {k : ℕ} (M : CliqueMinorModel G k) (i : Fin k) (B' : Finset V)
    (hc : ConnSet G ↑B') (hsub : B' ⊆ M.branch i) (hne : B' ≠ M.branch i)
    (ht : ∀ j, j ≠ i → Touch G B' (M.branch j)) : (M.replace i B' hc hsub ht).size < M.size := by
  unfold size replace CliqueMinorModel.ofConnSet
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst hj; simpa using Finset.card_le_card hsub
    · simp [hj]
  · exact ⟨i, Finset.mem_univ _, by
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)⟩

end CliqueMinorModel

def IsMinimalK5 (M : CliqueMinorModel G 5) : Prop := ∀ M' : CliqueMinorModel G 5, M.size ≤ M'.size

theorem exists_isMinimalK5 (h : Nonempty (CliqueMinorModel G 5)) :
    ∃ M : CliqueMinorModel G 5, IsMinimalK5 M := by
  classical
  have hex : ∃ n, ∃ M : CliqueMinorModel G 5, M.size = n := ⟨_, h.some, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  refine ⟨M, fun M' => ?_⟩
  rw [hM]
  exact Nat.find_min' hex ⟨M', rfl⟩

theorem IsMinimalK5.no_replace {M : CliqueMinorModel G 5} (hM : IsMinimalK5 M) (i : Fin 5)
    (B' : Finset V) (hc : ConnSet G ↑B') (hsub : B' ⊆ M.branch i) (hne : B' ≠ M.branch i)
    (ht : ∀ j, j ≠ i → Touch G B' (M.branch j)) : False := by
  have h1 := M.size_replace_lt i B' hc hsub hne ht
  have h2 := hM (M.replace i B' hc hsub ht)
  omega

theorem isMinor_K33_of_split (M : CliqueMinorModel G 5) (i : Fin 5) (X Y : Finset V)
    (hX : X ⊆ M.branch i) (hY : Y ⊆ M.branch i) (hXY : Disjoint X Y)
    (cX : ConnSet G ↑X) (cY : ConnSet G ↑Y) (tXY : Touch G X Y)
    (hcov : ∀ j, j ≠ i → Touch G X (M.branch j) ∨ Touch G Y (M.branch j))
    (twoX : ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Touch G X (M.branch j) ∧ Touch G X (M.branch k))
    (twoY : ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Touch G Y (M.branch j) ∧ Touch G Y (M.branch k)) :
    IsMinor K33 G := by
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, hai, hbi, hci, hdi, ha, hb, hc, hd⟩ :=
    pair_choice_fin5 i _ _ hcov twoX twoY
  have D := M.branch_disjoint
  have T := M.branch_adjacent
  have tc : ∀ j l, j ≠ l → Touch G (M.branch j) (M.branch l) := fun j l h => T j l h

  exact isMinor_K33_of_six cX (M.connSet c) (M.connSet d) cY (M.connSet a) (M.connSet b)
    ((D i c hci.symm).mono_left hX) ((D i d hdi.symm).mono_left hX) (D c d hcd)
    ((D i a hai.symm).mono_left hY) ((D i b hbi.symm).mono_left hY) (D a b hab)
    hXY ((D i a hai.symm).mono_left hX) ((D i b hbi.symm).mono_left hX)
    ((D c i hci).mono_right hY) (D c a (Ne.symm hac)) (D c b (Ne.symm hbc))
    ((D d i hdi).mono_right hY) (D d a (Ne.symm had)) (D d b (Ne.symm hbd))
    tXY ha hb hc.symm (tc c a (Ne.symm hac)) (tc c b (Ne.symm hbc))
    hd.symm (tc d a (Ne.symm had)) (tc d b (Ne.symm hbd))

theorem isMinor_K33_of_bridge (M : CliqueMinorModel G 5) {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (C Pa Pb : Finset V) (hPa : Pa ⊆ M.branch a) (hPb : Pb ⊆ M.branch b)
    (cC : ConnSet G ↑C) (cPa : ConnSet G ↑Pa) (cPb : ConnSet G ↑Pb)
    (dCa : Disjoint C Pa) (dCb : Disjoint C Pb) (dCc : Disjoint C (M.branch c))
    (dCd : Disjoint C (M.branch d)) (dCe : Disjoint C (M.branch e))
    (tCa : Touch G C Pa) (tCb : Touch G C Pb) (tCc : Touch G C (M.branch c))
    (tda : Touch G (M.branch d) Pa) (tdb : Touch G (M.branch d) Pb)
    (tea : Touch G (M.branch e) Pa) (teb : Touch G (M.branch e) Pb) : IsMinor K33 G := by
  have D := M.branch_disjoint
  have tc : ∀ j l, j ≠ l → Touch G (M.branch j) (M.branch l) := fun j l h => M.branch_adjacent j l h
  exact isMinor_K33_of_six cC (M.connSet d) (M.connSet e) cPa cPb (M.connSet c)
    dCd dCe (D d e hde) ((D a b hab).mono hPa hPb) ((D a c hac).mono_left hPa)
    ((D b c hbc).mono_left hPb) dCa dCb dCc ((D d a (Ne.symm had)).mono_right hPa)
    ((D d b (Ne.symm hbd)).mono_right hPb) (D d c (Ne.symm hcd))
    ((D e a (Ne.symm hae)).mono_right hPa) ((D e b (Ne.symm hbe)).mono_right hPb)
    (D e c (Ne.symm hce)) tCa tCb tCc tda tdb (tc d c (Ne.symm hcd)) tea teb
    (tc e c (Ne.symm hce))

theorem false_of_noSmallSep [DecidableEq V] {S : Finset V} (hsep : NoSmallSep G S) (Y N : Finset V)
    (hYS : Y ⊆ S) (hNS : N ⊆ S) (hYN : Disjoint Y N) (hN : N.card ≤ 2) (hYne : Y.Nonempty)
    (hout : ∃ v ∈ S, v ∉ Y ∧ v ∉ N) (hnb : ∀ y ∈ Y, ∀ u, G.Adj y u → u ∈ Y ∨ u ∈ N) :
    False := by
  have hcov : (Y ∪ N) ∪ (S \ Y) = S := by
    ext v; constructor
    · intro hv
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact hYS hv
        · exact hNS hv
      · exact (Finset.mem_sdiff.1 hv).1
    · intro hv
      by_cases hvY : v ∈ Y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvY)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, hvY⟩)
  have hint : (Y ∪ N) ∩ (S \ Y) ⊆ N := by
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
    rcases Finset.mem_union.1 h1 with h | h
    · exact absurd h (Finset.mem_sdiff.1 h2).2
    · exact h
  rcases hsep (Y ∪ N) (S \ Y) hcov ((Finset.card_le_card hint).trans hN) (by
      intro u hu huB v hv hvA huv
      have huY : u ∈ Y := by
        rcases Finset.mem_union.1 hu with h | h
        · exact h
        · exact absurd (Finset.mem_sdiff.2 ⟨hNS h, Finset.disjoint_right.1 hYN h⟩) huB
      rcases hnb u huY v huv with h | h
      · exact (Finset.mem_sdiff.1 hv).2 h
      · exact hvA (Finset.mem_union_right _ h)) with h | h
  · obtain ⟨y, hy⟩ := hYne
    exact (Finset.mem_sdiff.1 (h (Finset.mem_union_left _ hy))).2 hy
  · obtain ⟨v, hvS, hvY, hvN⟩ := hout
    rcases Finset.mem_union.1 (h (Finset.mem_sdiff.2 ⟨hvS, hvY⟩)) with h' | h'
    · exact hvY h'
    · exact hvN h'

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Star.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

structure BranchStar (M : CliqueMinorModel G 5) (i : Fin 5) where
  z : V
  R : Fin 5 → Finset V
  z_mem : z ∈ M.branch i
  R_sub : ∀ j, R j ⊆ (M.branch i).erase z
  R_self : R i = ∅
  R_disj : ∀ j k, j ≠ k → Disjoint (R j) (R k)
  cover : ∀ x ∈ M.branch i, x ≠ z → ∃ j, x ∈ R j
  touch_z : ∀ j, j ≠ i → R j = ∅ → Touch G {z} (M.branch j)
  conn : ∀ j, (R j).Nonempty → ConnSet G ↑(R j)
  touch_center : ∀ j, (R j).Nonempty → Touch G (R j) {z}
  touch_target : ∀ j, (R j).Nonempty → Touch G (R j) (M.branch j)
  no_other : ∀ j k, k ≠ i → k ≠ j → ¬ Touch G (R j) (M.branch k)

namespace BranchStar

variable {M : CliqueMinorModel G 5} {i : Fin 5} (st : BranchStar M i)

theorem z_not_mem (j : Fin 5) : st.z ∉ st.R j := fun h => by
  simpa using st.R_sub j h

theorem R_sub_branch (j : Fin 5) : st.R j ⊆ M.branch i :=
  (st.R_sub j).trans (Finset.erase_subset _ _)

theorem rest_conn (J : Finset (Fin 5)) : ConnSet G ↑(M.branch i \ J.biUnion st.R) := by
  have hz : st.z ∈ M.branch i \ J.biUnion st.R := by
    refine Finset.mem_sdiff.2 ⟨st.z_mem, ?_⟩
    simp only [Finset.mem_biUnion, not_exists, not_and]
    exact fun j _ => st.z_not_mem j
  have key : ∀ y ∈ M.branch i \ J.biUnion st.R, RIn G ↑(M.branch i \ J.biUnion st.R) y st.z := by
    intro y hy
    obtain ⟨hyB, hyJ⟩ := Finset.mem_sdiff.1 hy
    by_cases hyz : y = st.z
    · subst hyz; exact RIn.refl _
    obtain ⟨k, hk⟩ := st.cover y hyB hyz
    have hkJ : k ∉ J := fun hkJ => hyJ (Finset.mem_biUnion.2 ⟨k, hkJ, hk⟩)
    have hsub : st.R k ⊆ M.branch i \ J.biUnion st.R := by
      intro x hx
      refine Finset.mem_sdiff.2 ⟨st.R_sub_branch k hx, ?_⟩
      simp only [Finset.mem_biUnion, not_exists, not_and]
      intro j hj hxj
      have hjk : j ≠ k := fun h => hkJ (h ▸ hj)
      exact Finset.disjoint_left.1 (st.R_disj j k hjk) hxj hx
    have hne : (st.R k).Nonempty := ⟨y, hk⟩
    obtain ⟨w, hw, z', hz', hwz⟩ := st.touch_center k hne
    rw [Finset.mem_singleton] at hz'
    subst hz'
    exact (((st.conn k hne).2 y hk w hw).mono_set (by exact_mod_cast hsub)).tail hwz
      (by exact_mod_cast hsub hw) (by exact_mod_cast hz)
  refine ⟨⟨st.z, by exact_mod_cast hz⟩, fun x hx y hy => ?_⟩
  exact (key x (by exact_mod_cast hx)).trans (key y (by exact_mod_cast hy)).symm

theorem rest_touch (J : Finset (Fin 5)) {k : Fin 5} (hki : k ≠ i)
    (hkJ : ∀ j ∈ J, j ≠ k) :
    Touch G (M.branch i \ J.biUnion st.R) (M.branch k) := by
  obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent i k hki.symm
  refine ⟨u, Finset.mem_sdiff.2 ⟨hu, ?_⟩, v, hv, huv⟩
  simp only [Finset.mem_biUnion, not_exists, not_and]
  intro j hj huj
  exact st.no_other j k hki (hkJ j hj).symm ⟨u, huj, v, hv, huv⟩

end BranchStar

namespace StarConstruction

variable (M : CliqueMinorModel G 5) (i : Fin 5)

def TwoC (X : Finset V) : Prop :=
  ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Touch G X (M.branch j) ∧ Touch G X (M.branch k)

def Heavy (X : Finset V) : Prop :=
  X ⊆ M.branch i ∧ ConnSet G ↑X ∧ (M.branch i \ X = ∅ ∨ ConnSet G ↑(M.branch i \ X)) ∧
    TwoC M i X

theorem heavy_branch : Heavy M i (M.branch i) := by
  obtain ⟨j, k, hjk, hji, hki⟩ := fin5_exists_two_ne i
  exact ⟨subset_rfl, M.connSet i, Or.inl (Finset.sdiff_self _), j, k, hjk, hji, hki,
    M.branch_adjacent i j hji.symm, M.branch_adjacent i k hki.symm⟩

structure Setup where
  X : Finset V
  z : V
  heavy : Heavy M i X
  min : ∀ Y, Heavy M i Y → X.card ≤ Y.card
  z_mem : z ∈ X
  z_adj : (M.branch i \ X).Nonempty → ∃ u ∈ M.branch i \ X, G.Adj z u

theorem exists_setup : Nonempty (Setup M i) := by
  classical
  have hex : ∃ n, ∃ X, Heavy M i X ∧ X.card = n := ⟨_, _, heavy_branch M i, rfl⟩
  obtain ⟨X, hX, hXc⟩ := Nat.find_spec hex
  have hmin : ∀ Y, Heavy M i Y → X.card ≤ Y.card := fun Y hY => by
    rw [hXc]; exact Nat.find_min' hex ⟨Y, hY, rfl⟩
  obtain ⟨⟨x₀, hx₀⟩, hXc'⟩ := hX.2.1
  by_cases hU : (M.branch i \ X).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hU
    have hr := (M.connSet i).2 x₀ (hX.1 hx₀) u₀ (Finset.mem_sdiff.1 hu₀).1
    obtain ⟨p, q, -, hp, hpX, hq, hqX, hpq⟩ := hr.exit (P := ↑X) hx₀
      (by exact_mod_cast (Finset.mem_sdiff.1 hu₀).2)
    exact ⟨⟨X, p, hX, hmin, hpX, fun _ => ⟨q, Finset.mem_sdiff.2 ⟨hq, hqX⟩, hpq⟩⟩⟩
  · exact ⟨⟨X, x₀, hX, hmin, hx₀, fun h => absurd h hU⟩⟩

variable {M i} (s : Setup M i)

def U : Finset V := M.branch i \ s.X

def Xz : Finset V := s.X.erase s.z

open Classical in

noncomputable def comp (x : V) : Finset V := (Xz s).filter fun y => RIn G ↑(Xz s) x y

open Classical in

noncomputable def piece (x : V) : Finset V := if x ∈ U s then U s else comp s x

theorem X_sub : s.X ⊆ M.branch i := s.heavy.1

theorem X_conn : ConnSet G ↑s.X := s.heavy.2.1

theorem U_conn (h : (U s).Nonempty) : ConnSet G ↑(U s) := by
  rcases s.heavy.2.2.1 with h' | h'
  · exact absurd h' h.ne_empty
  · exact h'

theorem mem_comp {x y : V} : y ∈ comp s x ↔ y ∈ Xz s ∧ RIn G ↑(Xz s) x y := by
  unfold comp; simp

theorem comp_sub (x : V) : comp s x ⊆ Xz s := fun _ hy => ((mem_comp s).1 hy).1

theorem mem_comp_self {x : V} (hx : x ∈ Xz s) : x ∈ comp s x :=
  (mem_comp s).2 ⟨hx, RIn.refl _⟩

theorem comp_conn {x : V} (hx : x ∈ Xz s) : ConnSet G ↑(comp s x) := by
  have h := connSet_reach G (↑(Xz s)) (a := x) (by exact_mod_cast hx)
  have he : (↑(comp s x) : Set V) = {y | y ∈ (↑(Xz s) : Set V) ∧ RIn G ↑(Xz s) x y} := by
    ext y; simp [mem_comp]
  rw [he]; exact h

theorem comp_eq {x y : V} (hy : y ∈ comp s x) : comp s y = comp s x := by
  obtain ⟨hyX, hxy⟩ := (mem_comp s).1 hy
  ext w
  simp only [mem_comp]
  constructor
  · rintro ⟨hw, hyw⟩; exact ⟨hw, hxy.trans hyw⟩
  · rintro ⟨hw, hxw⟩; exact ⟨hw, hxy.symm.trans hxw⟩

theorem comp_disj {x y : V} (hy : y ∉ comp s x) : Disjoint (comp s x) (comp s y) := by
  rw [Finset.disjoint_left]
  intro w hwx hwy
  obtain ⟨-, hxw⟩ := (mem_comp s).1 hwx
  obtain ⟨-, hyw⟩ := (mem_comp s).1 hwy
  have hyX : y ∈ Xz s := by
    have := (mem_comp s).1 hwy
    exact hyw.symm.mem this.1
  exact hy ((mem_comp s).2 ⟨hyX, hxw.trans hyw.symm⟩)

theorem comp_touch_z {x : V} (hx : x ∈ Xz s) : ∃ w ∈ comp s x, G.Adj w s.z := by
  have hxX : x ∈ s.X := Finset.mem_of_mem_erase hx
  have hr := (X_conn s).2 x hxX s.z s.z_mem
  have hzc : s.z ∉ comp s x := fun h => by
    have := comp_sub s x h
    simp [Xz] at this
  obtain ⟨p, q, hxp, hp, hpP, hq, hqP, hpq⟩ := hr.exit (P := ↑(comp s x))
    (by exact_mod_cast mem_comp_self s hx) (by exact_mod_cast hzc)
  by_cases hqz : q = s.z
  · subst hqz; exact ⟨p, by exact_mod_cast hpP, hpq⟩
  · exfalso
    have hpc : p ∈ comp s x := by exact_mod_cast hpP
    have hqX : q ∈ Xz s := Finset.mem_erase.2 ⟨hqz, by exact_mod_cast hq⟩
    obtain ⟨hpX, hxp'⟩ := (mem_comp s).1 hpc
    exact hqP (by exact_mod_cast (mem_comp s).2 ⟨hqX, hxp'.tail hpq
      (by exact_mod_cast hpX) (by exact_mod_cast hqX)⟩)

theorem mem_U_or_Xz {x : V} (hx : x ∈ (M.branch i).erase s.z) : x ∈ U s ∨ x ∈ Xz s := by
  by_cases hxX : x ∈ s.X
  · exact Or.inr (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hxX⟩)
  · exact Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hx, hxX⟩)

theorem Xz_not_U {x : V} (hx : x ∈ Xz s) : x ∉ U s := fun h =>
  (Finset.mem_sdiff.1 h).2 (Finset.mem_of_mem_erase hx)

theorem piece_U {x : V} (hx : x ∈ U s) : piece s x = U s := by
  unfold piece; simp [hx]

theorem piece_comp {x : V} (hx : x ∈ Xz s) : piece s x = comp s x := by
  unfold piece; simp [Xz_not_U s hx]

theorem mem_piece_self {x : V} (hx : x ∈ (M.branch i).erase s.z) : x ∈ piece s x := by
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h]; exact h
  · rw [piece_comp s h]; exact mem_comp_self s h

theorem z_not_U : s.z ∉ U s := fun h => (Finset.mem_sdiff.1 h).2 s.z_mem

theorem piece_sub {x : V} (hx : x ∈ (M.branch i).erase s.z) :
    piece s x ⊆ (M.branch i).erase s.z := by
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h]
    intro y hy
    exact Finset.mem_erase.2 ⟨fun hyz => z_not_U s (hyz ▸ hy), (Finset.mem_sdiff.1 hy).1⟩
  · rw [piece_comp s h]
    intro y hy
    have := comp_sub s x hy
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 this).1,
      X_sub s (Finset.mem_of_mem_erase this)⟩

theorem piece_conn {x : V} (hx : x ∈ (M.branch i).erase s.z) : ConnSet G ↑(piece s x) := by
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h]; exact U_conn s ⟨x, h⟩
  · rw [piece_comp s h]; exact comp_conn s h

theorem piece_eq {x y : V} (hx : x ∈ (M.branch i).erase s.z) (hy : y ∈ piece s x) :
    piece s y = piece s x := by
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h] at hy ⊢; exact piece_U s hy
  · rw [piece_comp s h] at hy ⊢
    rw [piece_comp s (comp_sub s x hy)]
    exact comp_eq s hy

theorem piece_touch_z {x : V} (hx : x ∈ (M.branch i).erase s.z) :
    Touch G (piece s x) {s.z} := by
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h]
    obtain ⟨u, hu, hzu⟩ := s.z_adj ⟨x, h⟩
    exact ⟨u, hu, s.z, Finset.mem_singleton_self _, hzu.symm⟩
  · rw [piece_comp s h]
    obtain ⟨w, hw, hwz⟩ := comp_touch_z s h
    exact ⟨w, hw, s.z, Finset.mem_singleton_self _, hwz⟩

theorem piece_disj {x y : V} (hx : x ∈ (M.branch i).erase s.z)
    (hy : y ∈ (M.branch i).erase s.z) (hne : piece s x ≠ piece s y) :
    Disjoint (piece s x) (piece s y) := by
  rw [Finset.disjoint_left]
  intro w hwx hwy
  exact hne ((piece_eq s hx hwx).symm.trans (piece_eq s hy hwy))

theorem rest_conn_comp (x : V) : ConnSet G ↑(M.branch i \ comp s x) := by
  have hzB : s.z ∈ M.branch i \ comp s x := by
    refine Finset.mem_sdiff.2 ⟨X_sub s s.z_mem, fun h => ?_⟩
    have := comp_sub s x h
    simp [Xz] at this
  set R := M.branch i \ comp s x with hR
  have key : ∀ y ∈ R, RIn G ↑R y s.z := by
    intro y hy
    obtain ⟨hyB, hyc⟩ := Finset.mem_sdiff.1 hy
    by_cases hyz : y = s.z
    · subst hyz; exact RIn.refl _
    rcases mem_U_or_Xz s (Finset.mem_erase.2 ⟨hyz, hyB⟩) with hyU | hyX
    · have hUsub : U s ⊆ R := by
        intro u hu
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hu).1, fun h => ?_⟩
        exact Xz_not_U s (comp_sub s x h) hu
      obtain ⟨u, hu, hzu⟩ := s.z_adj ⟨y, hyU⟩
      exact (((U_conn s ⟨y, hyU⟩).2 y hyU u hu).mono_set (by exact_mod_cast hUsub)).tail
        hzu.symm (by exact_mod_cast hUsub hu) (by exact_mod_cast hzB)
    · have hdisj := comp_disj s hyc
      have hcsub : comp s y ⊆ R := by
        intro w hw
        refine Finset.mem_sdiff.2 ⟨X_sub s (Finset.mem_of_mem_erase (comp_sub s y hw)),
          fun h => Finset.disjoint_left.1 hdisj h hw⟩
      obtain ⟨w, hw, hwz⟩ := comp_touch_z s hyX
      exact (((comp_conn s hyX).2 y (mem_comp_self s hyX) w hw).mono_set
        (by exact_mod_cast hcsub)).tail hwz (by exact_mod_cast hcsub hw)
        (by exact_mod_cast hzB)
  refine ⟨⟨s.z, by exact_mod_cast hzB⟩, fun a ha b hb => ?_⟩
  exact (key a (by exact_mod_cast ha)).trans (key b (by exact_mod_cast hb)).symm

theorem piece_rest_conn {x : V} (hx : x ∈ (M.branch i).erase s.z) :
    ConnSet G ↑(M.branch i \ piece s x) := by
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h]
    unfold U
    rw [Finset.sdiff_sdiff_eq_self (X_sub s)]
    exact X_conn s
  · rw [piece_comp s h]; exact rest_conn_comp s x

theorem piece_not_twoC (hK : ¬ IsMinor K33 G) {x : V} (hx : x ∈ (M.branch i).erase s.z) :
    ¬ TwoC M i (piece s x) := by
  intro h2
  rcases mem_U_or_Xz s hx with h | h
  · rw [piece_U s h] at h2
    obtain ⟨u, hu, hzu⟩ := s.z_adj ⟨x, h⟩
    refine hK (isMinor_K33_of_split M i s.X (U s) (X_sub s) Finset.sdiff_subset
      (Finset.disjoint_sdiff) (X_conn s) (U_conn s ⟨x, h⟩) ⟨s.z, s.z_mem, u, hu, hzu⟩
      (fun j hji => ?_) s.heavy.2.2.2 h2)
    obtain ⟨a, ha, b, hb, hab⟩ := M.branch_adjacent i j hji.symm
    by_cases haX : a ∈ s.X
    · exact Or.inl ⟨a, haX, b, hb, hab⟩
    · exact Or.inr ⟨a, Finset.mem_sdiff.2 ⟨ha, haX⟩, b, hb, hab⟩
  · rw [piece_comp s h] at h2
    have hheavy : Heavy M i (comp s x) :=
      ⟨fun y hy => X_sub s (Finset.mem_of_mem_erase (comp_sub s x hy)), comp_conn s h,
        Or.inr (rest_conn_comp s x), h2⟩
    have h1 := s.min _ hheavy
    have h2' : (comp s x).card < s.X.card :=
      lt_of_le_of_lt (Finset.card_le_card (comp_sub s x))
        (Finset.card_erase_lt_of_mem s.z_mem)
    omega

theorem piece_contact (hM : IsMinimalK5 M) {x : V} (hx : x ∈ (M.branch i).erase s.z) :
    ∃ j, j ≠ i ∧ Touch G (piece s x) (M.branch j) := by
  by_contra hcon
  push Not at hcon
  refine hM.no_replace i (M.branch i \ piece s x) (piece_rest_conn s hx) Finset.sdiff_subset
    (fun h => ?_) (fun j hji => ?_)
  · have hxB := Finset.mem_of_mem_erase hx
    rw [← h] at hxB
    exact (Finset.mem_sdiff.1 hxB).2 (mem_piece_self s hx)
  · obtain ⟨a, ha, b, hb, hab⟩ := M.branch_adjacent i j hji.symm
    refine ⟨a, Finset.mem_sdiff.2 ⟨ha, fun hap => ?_⟩, b, hb, hab⟩
    exact hcon j hji ⟨a, hap, b, hb, hab⟩

theorem piece_unique (hM : IsMinimalK5 M) (hK : ¬ IsMinor K33 G) {x y : V}
    (hx : x ∈ (M.branch i).erase s.z) (hy : y ∈ (M.branch i).erase s.z) {j : Fin 5}
    (hji : j ≠ i) (htx : Touch G (piece s x) (M.branch j))
    (hty : Touch G (piece s y) (M.branch j)) : piece s x = piece s y := by
  by_contra hne
  have hdisj := piece_disj s hx hy hne
  refine hM.no_replace i (M.branch i \ piece s x) (piece_rest_conn s hx) Finset.sdiff_subset
    (fun h => ?_) (fun k hki => ?_)
  · have hxB := Finset.mem_of_mem_erase hx
    rw [← h] at hxB
    exact (Finset.mem_sdiff.1 hxB).2 (mem_piece_self s hx)
  · by_cases hkj : k = j
    · subst hkj
      obtain ⟨a, ha, b, hb, hab⟩ := hty
      refine ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase (piece_sub s hy ha), fun hax =>
        Finset.disjoint_left.1 hdisj hax ha⟩, b, hb, hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := M.branch_adjacent i k hki.symm
      refine ⟨a, Finset.mem_sdiff.2 ⟨ha, fun hap => ?_⟩, b, hb, hab⟩
      exact piece_not_twoC s hK hx ⟨j, k, Ne.symm hkj, hji, hki, htx, ⟨a, hap, b, hb, hab⟩⟩

open Classical in

noncomputable def ray (j : Fin 5) : Finset V :=
  ((M.branch i).erase s.z).filter fun x => j ≠ i ∧ Touch G (piece s x) (M.branch j)

theorem mem_ray {j : Fin 5} {x : V} :
    x ∈ ray s j ↔ x ∈ (M.branch i).erase s.z ∧ j ≠ i ∧ Touch G (piece s x) (M.branch j) := by
  unfold ray; simp

theorem ray_eq_piece (hM : IsMinimalK5 M) (hK : ¬ IsMinor K33 G) {j : Fin 5} {x₀ : V}
    (hx₀ : x₀ ∈ ray s j) : ray s j = piece s x₀ := by
  obtain ⟨hx₀B, hji, ht₀⟩ := (mem_ray s).1 hx₀
  ext y
  constructor
  · intro hy
    obtain ⟨hyB, -, hty⟩ := (mem_ray s).1 hy
    rw [← piece_unique s hM hK hyB hx₀B hji hty ht₀]
    exact mem_piece_self s hyB
  · intro hy
    have hyB := piece_sub s hx₀B hy
    refine (mem_ray s).2 ⟨hyB, hji, ?_⟩
    rw [piece_eq s hx₀B hy]; exact ht₀

noncomputable def toStar (hM : IsMinimalK5 M) (hK : ¬ IsMinor K33 G) : BranchStar M i where
  z := s.z
  R := ray s
  z_mem := X_sub s s.z_mem
  R_sub j := fun x hx => ((mem_ray s).1 hx).1
  R_self := by
    ext x; simp [mem_ray]
  R_disj j k hjk := by
    rw [Finset.disjoint_left]
    intro x hxj hxk
    obtain ⟨hxB, hji, htj⟩ := (mem_ray s).1 hxj
    obtain ⟨-, hki, htk⟩ := (mem_ray s).1 hxk
    exact piece_not_twoC s hK hxB ⟨j, k, hjk, hji, hki, htj, htk⟩
  cover x hx hxz := by
    have hxB : x ∈ (M.branch i).erase s.z := Finset.mem_erase.2 ⟨hxz, hx⟩
    obtain ⟨j, hji, ht⟩ := piece_contact s hM hxB
    exact ⟨j, (mem_ray s).2 ⟨hxB, hji, ht⟩⟩
  touch_z j hji hR := by
    obtain ⟨a, ha, b, hb, hab⟩ := M.branch_adjacent i j hji.symm
    by_cases haz : a = s.z
    · exact ⟨s.z, Finset.mem_singleton_self _, b, hb, haz ▸ hab⟩
    · exfalso
      have haB : a ∈ (M.branch i).erase s.z := Finset.mem_erase.2 ⟨haz, ha⟩
      have : a ∈ ray s j := (mem_ray s).2 ⟨haB, hji, ⟨a, mem_piece_self s haB, b, hb, hab⟩⟩
      rw [hR] at this
      simp at this
  conn j hne := by
    obtain ⟨x₀, hx₀⟩ := hne
    rw [ray_eq_piece s hM hK hx₀]
    exact piece_conn s ((mem_ray s).1 hx₀).1
  touch_center j hne := by
    obtain ⟨x₀, hx₀⟩ := hne
    rw [ray_eq_piece s hM hK hx₀]
    exact piece_touch_z s ((mem_ray s).1 hx₀).1
  touch_target j hne := by
    obtain ⟨x₀, hx₀⟩ := hne
    rw [ray_eq_piece s hM hK hx₀]
    exact ((mem_ray s).1 hx₀).2.2
  no_other j k hki hkj := by
    rintro ⟨x, hx, b, hb, hxb⟩
    obtain ⟨hxB, hji, htj⟩ := (mem_ray s).1 hx
    exact piece_not_twoC s hK hxB ⟨j, k, Ne.symm hkj, hji, hki, htj,
      ⟨x, mem_piece_self s hxB, b, hb, hxb⟩⟩

end StarConstruction

theorem exists_branchStar {M : CliqueMinorModel G 5} (hM : IsMinimalK5 M)
    (hK : ¬ IsMinor K33 G) (i : Fin 5) : Nonempty (BranchStar M i) :=
  ⟨StarConstruction.toStar (StarConstruction.exists_setup M i).some hM hK⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Hall.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*} {G : SimpleGraph V}

open Classical in

noncomputable def reachIn (G : SimpleGraph V) (W : Finset V) (x : V) : Finset V :=
  W.filter fun y => RIn G ↑W x y

theorem mem_reachIn {W : Finset V} {x y : V} : y ∈ reachIn G W x ↔ y ∈ W ∧ RIn G ↑W x y := by
  unfold reachIn; simp

theorem reachIn_sub (W : Finset V) (x : V) : reachIn G W x ⊆ W := fun _ hy =>
  (mem_reachIn.1 hy).1

theorem reachIn_conn {W : Finset V} {x : V} (hx : x ∈ W) : ConnSet G ↑(reachIn G W x) := by
  have h := connSet_reach G (↑W) (a := x) (by exact_mod_cast hx)
  have he : (↑(reachIn G W x) : Set V) = {y | y ∈ (↑W : Set V) ∧ RIn G ↑W x y} := by
    ext y; simp [mem_reachIn]
  rw [he]; exact h

theorem mem_reachIn_self {W : Finset V} {x : V} (hx : x ∈ W) : x ∈ reachIn G W x :=
  mem_reachIn.2 ⟨hx, RIn.refl _⟩

theorem reachIn_closed {W : Finset V} {x y w : V} (hy : y ∈ reachIn G W x) (hw : w ∈ W)
    (hyw : G.Adj y w) : w ∈ reachIn G W x := by
  obtain ⟨hyW, hxy⟩ := mem_reachIn.1 hy
  exact mem_reachIn.2 ⟨hw, hxy.tail hyw (by exact_mod_cast hyW) (by exact_mod_cast hw)⟩

theorem sub_reachIn {W Q : Finset V} {x q : V} (hQW : Q ⊆ W) (hQ : ConnSet G ↑Q)
    (hq : q ∈ Q) (hqR : q ∈ reachIn G W x) : Q ⊆ reachIn G W x := by
  intro y hy
  obtain ⟨-, hxq⟩ := mem_reachIn.1 hqR
  exact mem_reachIn.2 ⟨hQW hy, hxq.trans ((hQ.2 q hq y hy).mono_set (by exact_mod_cast hQW))⟩

variable [DecidableEq V]

namespace BranchStar

variable {M : CliqueMinorModel G 5} {i : Fin 5} (st : BranchStar M i)

theorem rest_conn1 (j : Fin 5) : ConnSet G ↑(M.branch i \ st.R j) := by
  simpa using st.rest_conn {j}

theorem rest_conn2 (j k : Fin 5) : ConnSet G ↑(M.branch i \ (st.R j ∪ st.R k)) := by
  have h := st.rest_conn {j, k}
  rwa [Finset.biUnion_insert, Finset.singleton_biUnion] at h

theorem rest_touch1 {j k : Fin 5} (hki : k ≠ i) (hkj : k ≠ j) :
    Touch G (M.branch i \ st.R j) (M.branch k) := by
  simpa using st.rest_touch {j} hki (by simpa using Ne.symm hkj)

theorem rest_touch2 {j l k : Fin 5} (hki : k ≠ i) (hkj : k ≠ j) (hkl : k ≠ l) :
    Touch G (M.branch i \ (st.R j ∪ st.R l)) (M.branch k) := by
  have h := st.rest_touch {j, l} hki (by
    intro m hm
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact Ne.symm hkj
    · rw [Finset.mem_singleton.1 h]; exact Ne.symm hkl)
  rwa [Finset.biUnion_insert, Finset.singleton_biUnion] at h

theorem z_mem_rest1 (j : Fin 5) : st.z ∈ M.branch i \ st.R j :=
  Finset.mem_sdiff.2 ⟨st.z_mem, st.z_not_mem j⟩

theorem z_mem_rest2 (j k : Fin 5) : st.z ∈ M.branch i \ (st.R j ∪ st.R k) :=
  Finset.mem_sdiff.2 ⟨st.z_mem, by simp [st.z_not_mem j, st.z_not_mem k]⟩

end BranchStar

theorem isMinor_K33_of_noSmallSep {S : Finset V} (hS : ∀ u v, G.Adj u v → u ∈ S)
    (hsep : NoSmallSep G S) (hcard : 6 ≤ S.card) (hK5 : Nonempty (CliqueMinorModel G 5)) :
    IsMinor K33 G := by
  classical
  by_contra hK
  obtain ⟨M, hM⟩ := exists_isMinimalK5 hK5
  have st : ∀ i, BranchStar M i := fun i => (exists_branchStar hM hK i).some
  have hBS : ∀ i, M.branch i ⊆ S := fun i x hx =>
    M.mem_of_edges (by norm_num) (↑S) (fun x y h => hS x y h) i hx
  have DB := M.branch_disjoint
  have disjB : ∀ {i j : Fin 5} {x : V}, i ≠ j → x ∈ M.branch i → x ∉ M.branch j :=
    fun hij hx hx' => Finset.disjoint_left.1 (DB _ _ hij) hx hx'
  set D := S.filter fun v => ∀ i, v ∉ M.branch i with hD
  have hDB : ∀ {i : Fin 5} {x : V}, x ∈ D → x ∉ M.branch i := fun hx =>
    (Finset.mem_filter.1 hx).2 _
  by_cases hA : ∃ a b, a ≠ b ∧ ((st a).R b).Nonempty
  · obtain ⟨a, b, hab, x₀, hx₀⟩ := hA
    set Q₁ := (st a).R b with hQ₁
    set Q₂ := (st b).R a with hQ₂
    set W := Q₁ ∪ Q₂ ∪ D with hW
    set Y := reachIn G W x₀ with hY
    have hQ₁a : Q₁ ⊆ M.branch a := (st a).R_sub_branch b
    have hQ₂b : Q₂ ⊆ M.branch b := (st b).R_sub_branch a
    have hQ₁W : Q₁ ⊆ W := fun x hx => by simp [hW, hx]
    have hQ₂W : Q₂ ⊆ W := fun x hx => by simp [hW, hx]
    have hQ₁ne : Q₁.Nonempty := ⟨x₀, hx₀⟩
    have hx₀W : x₀ ∈ W := hQ₁W hx₀
    have hQ₁Y : Q₁ ⊆ Y := sub_reachIn hQ₁W ((st a).conn b hQ₁ne) hx₀ (mem_reachIn_self hx₀W)
    have hYW : Y ⊆ W := reachIn_sub W x₀
    have hYconn : ConnSet G ↑Y := reachIn_conn hx₀W

    have hWbranch : ∀ {x : V} {c : Fin 5}, x ∈ W → x ∈ M.branch c → (c = a ∧ x ∈ Q₁) ∨
        (c = b ∧ x ∈ Q₂) := by
      intro x c hxW hxc
      simp only [hW, Finset.mem_union] at hxW
      rcases hxW with (hx | hx) | hx
      · by_cases hca : c = a
        · exact Or.inl ⟨hca, hx⟩
        · exact absurd hxc (disjB (Ne.symm hca) (hQ₁a hx))
      · by_cases hcb : c = b
        · exact Or.inr ⟨hcb, hx⟩
        · exact absurd hxc (disjB (Ne.symm hcb) (hQ₂b hx))
      · exact absurd hxc (hDB hx)
    have hYdisj : ∀ c, c ≠ a → c ≠ b → Disjoint Y (M.branch c) := by
      intro c hca hcb
      rw [Finset.disjoint_left]
      intro x hxY hxc
      rcases hWbranch (hYW hxY) hxc with ⟨h, -⟩ | ⟨h, -⟩
      · exact hca h
      · exact hcb h
    have hYdisja : Disjoint Y (M.branch a \ Q₁) := by
      rw [Finset.disjoint_left]
      intro x hxY hx
      obtain ⟨hxa, hxQ⟩ := Finset.mem_sdiff.1 hx
      rcases hWbranch (hYW hxY) hxa with ⟨-, h⟩ | ⟨h, -⟩
      · exact hxQ h
      · exact hab h
    have hYdisjb : Disjoint Y (M.branch b \ Q₂) := by
      rw [Finset.disjoint_left]
      intro x hxY hx
      obtain ⟨hxb, hxQ⟩ := Finset.mem_sdiff.1 hx
      rcases hWbranch (hYW hxY) hxb with ⟨h, -⟩ | ⟨-, h⟩
      · exact hab h.symm
      · exact hxQ h

    have T1 : Touch G Y (M.branch a \ Q₁) := by
      obtain ⟨w, hw, z', hz', hwz⟩ := (st a).touch_center b hQ₁ne
      rw [Finset.mem_singleton] at hz'
      subst hz'
      exact ⟨w, hQ₁Y hw, _, (st a).z_mem_rest1 b, hwz⟩
    have T2 : Touch G Y (M.branch b \ Q₂) := by
      obtain ⟨w, hw, v, hv, hwv⟩ := (st a).touch_target b hQ₁ne
      by_cases hvQ : v ∈ Q₂
      · have hvY : v ∈ Y := reachIn_closed (hQ₁Y hw) (hQ₂W hvQ) hwv
        have hQ₂ne : Q₂.Nonempty := ⟨v, hvQ⟩
        have hQ₂Y : Q₂ ⊆ Y := sub_reachIn hQ₂W ((st b).conn a hQ₂ne) hvQ hvY
        obtain ⟨w', hw', z', hz', hwz⟩ := (st b).touch_center a hQ₂ne
        rw [Finset.mem_singleton] at hz'
        subst hz'
        exact ⟨w', hQ₂Y hw', _, (st b).z_mem_rest1 a, hwz⟩
      · exact ⟨w, hQ₁Y hw, v, Finset.mem_sdiff.2 ⟨hv, hvQ⟩, hwv⟩

    obtain ⟨c₀, hc₀a, hc₀b⟩ := fin5_exists_third a b
    have hzW : ∀ c, (st c).z ∉ W := by
      intro c hzW
      rcases hWbranch hzW (st c).z_mem with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact (st _).z_not_mem _ h
      · exact (st _).z_not_mem _ h
    have hzne : ∀ {c c' : Fin 5}, c ≠ c' → (st c).z ≠ (st c').z := fun h he =>
      disjB h (st _).z_mem (he ▸ (st _).z_mem)
    have hbridge : ∃ y ∈ Y, ∃ u, G.Adj y u ∧ u ∉ Y ∧ u ≠ (st a).z ∧ u ≠ (st b).z := by
      by_contra hno
      push Not at hno
      refine false_of_noSmallSep hsep Y {(st a).z, (st b).z}
        (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ ⟨x₀, hQ₁Y hx₀⟩ ?_ ?_
      · rcases Finset.mem_union.1 (hYW hx) with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact hBS a (hQ₁a h)
          · exact hBS b (hQ₂b h)
        · exact (Finset.mem_filter.1 h).1
      · rcases Finset.mem_insert.1 hx with rfl | h
        · exact hBS a (st a).z_mem
        · rw [Finset.mem_singleton.1 h]; exact hBS b (st b).z_mem
      · rw [Finset.disjoint_left]
        intro x hxY hx
        rcases Finset.mem_insert.1 hx with rfl | h
        · exact hzW a (hYW hxY)
        · rw [Finset.mem_singleton.1 h] at hxY; exact hzW b (hYW hxY)
      · exact Finset.card_le_two
      · refine ⟨(st c₀).z, hBS c₀ (st c₀).z_mem, fun h => hzW c₀ (hYW h), ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hzne hc₀a, hzne hc₀b⟩
      · intro y hy u hyu
        by_cases huY : u ∈ Y
        · exact Or.inl huY
        · right
          by_cases hua : u = (st a).z
          · simp [hua]
          · simp [hno y hy u hyu huY hua]
    obtain ⟨y, hy, u, hyu, huY, hua, hub⟩ := hbridge
    have huS : u ∈ S := hS u y hyu.symm
    have huW : u ∉ W := fun h => huY (reachIn_closed hy h hyu)
    have huD : u ∉ D := fun h => huW (by simp [hW, h])
    have huQ₁ : u ∉ Q₁ := fun h => huW (hQ₁W h)
    have huQ₂ : u ∉ Q₂ := fun h => huW (hQ₂W h)
    obtain ⟨c, huc⟩ : ∃ c, u ∈ M.branch c := by
      by_contra h
      push Not at h
      exact huD (Finset.mem_filter.2 ⟨huS, h⟩)
    by_cases hca : c = a
    ·
      subst hca
      obtain ⟨k, hk⟩ := (st c).cover u huc hua
      have hkc : k ≠ c := fun h => by rw [h, (st c).R_self] at hk; simp at hk
      have hkb : k ≠ b := fun h => huQ₁ (by rw [hQ₁, ← h]; exact hk)
      obtain ⟨d, e, hdc, hdb, hdk, hec, heb, hek, hde⟩ := fin5_exists_rest c b k hab
        (Ne.symm hkc) (Ne.symm hkb)
      set Rk := (st c).R k
      have hRk : Rk.Nonempty := ⟨u, hk⟩
      have hRkc : Rk ⊆ M.branch c := (st c).R_sub_branch k
      refine hK (isMinor_K33_of_bridge M hab (Ne.symm hkc) (Ne.symm hdc) (Ne.symm hec)
        (Ne.symm hkb) (Ne.symm hdb) (Ne.symm heb) (Ne.symm hdk) (Ne.symm hek) hde
        (Y ∪ Rk) (M.branch c \ (Q₁ ∪ Rk)) (M.branch b \ Q₂) Finset.sdiff_subset
        Finset.sdiff_subset (hYconn.union_of_touch ((st c).conn k hRk) ⟨y, hy, u, hk, hyu⟩)
        ((st c).rest_conn2 b k) ((st b).rest_conn1 c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rw [Finset.disjoint_union_left]
        refine ⟨hYdisja.mono_right (Finset.sdiff_subset_sdiff subset_rfl
          Finset.subset_union_left), ?_⟩
        exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2
          (Finset.mem_union_right _ hx)
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisjb, (DB c b hab).mono hRkc Finset.sdiff_subset⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisj k hkc hkb, (DB c k (Ne.symm hkc)).mono_left hRkc⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisj d hdc hdb, (DB c d (Ne.symm hdc)).mono_left hRkc⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisj e hec heb, (DB c e (Ne.symm hec)).mono_left hRkc⟩
      · obtain ⟨w, hw, z', hz', hwz⟩ := (st c).touch_center k hRk
        rw [Finset.mem_singleton] at hz'
        subst hz'
        exact ⟨w, Finset.mem_union_right _ hw, _, (st c).z_mem_rest2 b k, hwz⟩
      · exact T2.mono Finset.subset_union_left subset_rfl
      · exact ((st c).touch_target k hRk).mono Finset.subset_union_right subset_rfl
      · exact ((st c).rest_touch2 hdc hdb hdk).symm
      · exact ((st b).rest_touch1 hdb hdc).symm
      · exact ((st c).rest_touch2 hec heb hek).symm
      · exact ((st b).rest_touch1 heb hec).symm
    by_cases hcb : c = b
    ·
      subst hcb
      obtain ⟨k, hk⟩ := (st c).cover u huc hub
      have hkc : k ≠ c := fun h => by rw [h, (st c).R_self] at hk; simp at hk
      have hka : k ≠ a := fun h => huQ₂ (by rw [hQ₂, ← h]; exact hk)
      obtain ⟨d, e, hda, hdc, hdk, hea, hec, hek, hde⟩ := fin5_exists_rest a c k hab
        (Ne.symm hka) (Ne.symm hkc)
      set Rk := (st c).R k
      have hRk : Rk.Nonempty := ⟨u, hk⟩
      have hRkc : Rk ⊆ M.branch c := (st c).R_sub_branch k
      refine hK (isMinor_K33_of_bridge M hab (Ne.symm hka) (Ne.symm hda) (Ne.symm hea)
        (Ne.symm hkc) (Ne.symm hdc) (Ne.symm hec) (Ne.symm hdk) (Ne.symm hek) hde
        (Y ∪ Rk) (M.branch a \ Q₁) (M.branch c \ (Q₂ ∪ Rk)) Finset.sdiff_subset
        Finset.sdiff_subset (hYconn.union_of_touch ((st c).conn k hRk) ⟨y, hy, u, hk, hyu⟩)
        ((st a).rest_conn1 c) ((st c).rest_conn2 a k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisja, (DB c a (Ne.symm hab)).mono hRkc Finset.sdiff_subset⟩
      · rw [Finset.disjoint_union_left]
        refine ⟨hYdisjb.mono_right (Finset.sdiff_subset_sdiff subset_rfl
          Finset.subset_union_left), ?_⟩
        exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2
          (Finset.mem_union_right _ hx)
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisj k hka hkc, (DB c k (Ne.symm hkc)).mono_left hRkc⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisj d hda hdc, (DB c d (Ne.symm hdc)).mono_left hRkc⟩
      · rw [Finset.disjoint_union_left]
        exact ⟨hYdisj e hea hec, (DB c e (Ne.symm hec)).mono_left hRkc⟩
      · exact T1.mono Finset.subset_union_left subset_rfl
      · obtain ⟨w, hw, z', hz', hwz⟩ := (st c).touch_center k hRk
        rw [Finset.mem_singleton] at hz'
        subst hz'
        exact ⟨w, Finset.mem_union_right _ hw, _, (st c).z_mem_rest2 a k, hwz⟩
      · exact ((st c).touch_target k hRk).mono Finset.subset_union_right subset_rfl
      · exact ((st a).rest_touch1 hda hdc).symm
      · exact ((st c).rest_touch2 hdc hda hdk).symm
      · exact ((st a).rest_touch1 hea hec).symm
      · exact ((st c).rest_touch2 hec hea hek).symm
    ·
      obtain ⟨d, e, hda, hdb, hdc, hea, heb, hec, hde⟩ := fin5_exists_rest a b c hab
        (Ne.symm hca) (Ne.symm hcb)
      exact hK (isMinor_K33_of_bridge M hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hea)
        (Ne.symm hcb) (Ne.symm hdb) (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) hde
        Y (M.branch a \ Q₁) (M.branch b \ Q₂) Finset.sdiff_subset Finset.sdiff_subset hYconn
        ((st a).rest_conn1 b) ((st b).rest_conn1 a) hYdisja hYdisjb (hYdisj c hca hcb)
        (hYdisj d hda hdb) (hYdisj e hea heb) T1 T2 ⟨y, hy, u, huc, hyu⟩
        ((st a).rest_touch1 hda hdb).symm ((st b).rest_touch1 hdb hda).symm
        ((st a).rest_touch1 hea heb).symm ((st b).rest_touch1 heb hea).symm)
  ·
    push Not at hA
    have hsing : ∀ i, ∀ x ∈ M.branch i, x = (st i).z := by
      intro i x hx
      by_contra hxz
      obtain ⟨j, hj⟩ := (st i).cover x hx hxz
      by_cases hji : j = i
      · rw [hji, (st i).R_self] at hj; simp at hj
      · rw [hA i j (Ne.symm hji)] at hj; simp at hj
    set Z := Finset.univ.image fun i => (st i).z with hZ
    have hzinj : Function.Injective fun i => (st i).z := by
      intro i j hij
      by_contra hne
      exact disjB hne (st i).z_mem (by simpa [← hij] using (st j).z_mem)
    have hZcard : Z.card = 5 := by
      rw [hZ, Finset.card_image_of_injective _ hzinj]; simp
    obtain ⟨x₀, hx₀S, hx₀Z⟩ : ∃ x ∈ S, x ∉ Z := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (show S ⊆ Z from h)
      omega
    have hx₀D : x₀ ∈ D := by
      refine Finset.mem_filter.2 ⟨hx₀S, fun i hi => hx₀Z ?_⟩
      rw [hsing i x₀ hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    set Y := reachIn G D x₀ with hY
    have hYD : Y ⊆ D := reachIn_sub D x₀
    set N := Z.filter fun v => ∃ y ∈ Y, G.Adj y v with hN
    have hNZ : N ⊆ Z := Finset.filter_subset _ _
    have hZS : Z ⊆ S := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact hBS i (st i).z_mem
    have hZD : ∀ v ∈ Z, v ∉ D := by
      intro v hv hvD
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact hDB hvD (st i).z_mem
    by_cases hNc : N.card ≤ 2
    · refine false_of_noSmallSep hsep Y N (hYD.trans (Finset.filter_subset _ _))
        (hNZ.trans hZS) ?_ hNc ⟨x₀, mem_reachIn_self hx₀D⟩ ?_ ?_
      · rw [Finset.disjoint_left]
        intro x hxY hxN
        exact hZD x (hNZ hxN) (hYD hxY)
      · obtain ⟨v, hvZ, hvN⟩ : ∃ v ∈ Z, v ∉ N := by
          by_contra h
          push Not at h
          have := Finset.card_le_card (show Z ⊆ N from h)
          omega
        exact ⟨v, hZS hvZ, fun h => hZD v hvZ (hYD h), hvN⟩
      · intro y hy u hyu
        have huS : u ∈ S := hS u y hyu.symm
        by_cases huD : u ∈ D
        · exact Or.inl (reachIn_closed hy huD hyu)
        · right
          obtain ⟨c, huc⟩ : ∃ c, u ∈ M.branch c := by
            by_contra h
            push Not at h
            exact huD (Finset.mem_filter.2 ⟨huS, h⟩)
          refine Finset.mem_filter.2 ⟨?_, y, hy, hyu⟩
          rw [hsing c u huc]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    · push Not at hNc
      obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.1 hNc
      obtain ⟨hpZ, yp, hyp, hpa⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqZ, yq, hyq, hqa⟩ := Finset.mem_filter.1 hq
      obtain ⟨hrZ, yr, hyr, hra⟩ := Finset.mem_filter.1 hr
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hpZ
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hqZ
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hrZ
      have hab : a ≠ b := fun h => hpq (by rw [h])
      have hac : a ≠ c := fun h => hpr (by rw [h])
      have hbc : b ≠ c := fun h => hqr (by rw [h])
      obtain ⟨d, e, hda, hdb, hdc, hea, heb, hec, hde⟩ := fin5_exists_rest a b c hab hac hbc
      have hYdisj : ∀ i, Disjoint Y (M.branch i) := fun i =>
        Finset.disjoint_left.2 fun x hx hx' => hDB (hYD hx) hx'
      exact hK (isMinor_K33_of_bridge M hab hac (Ne.symm hda) (Ne.symm hea) hbc
        (Ne.symm hdb) (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) hde Y (M.branch a) (M.branch b)
        subset_rfl subset_rfl (reachIn_conn hx₀D) (M.connSet a) (M.connSet b) (hYdisj a)
        (hYdisj b) (hYdisj c) (hYdisj d) (hYdisj e) ⟨yp, hyp, _, (st a).z_mem, hpa⟩
        ⟨yq, hyq, _, (st b).z_mem, hqa⟩ ⟨yr, hyr, _, (st c).z_mem, hra⟩
        (M.branch_adjacent d a hda) (M.branch_adjacent d b hdb) (M.branch_adjacent e a hea)
        (M.branch_adjacent e b heb))

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Contract.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*}

def contractGraph (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ (G.Adj u v ∨ (u = x ∧ G.Adj y v) ∨ (v = x ∧ G.Adj u y))
  symm := ⟨fun u v ⟨h1, h2, h3, h4⟩ => ⟨Ne.symm h1, h3, h2, by
    rcases h4 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h, h'.symm⟩)
    · exact Or.inr (Or.inl ⟨h, h'.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G : SimpleGraph V} {x y : V}

theorem contractGraph_adj {u v : V} : (contractGraph G x y).Adj u v ↔
    u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ (G.Adj u v ∨ (u = x ∧ G.Adj y v) ∨ (v = x ∧ G.Adj u y)) :=
  Iff.rfl

theorem contractGraph_adj_of_ne {u v : V} (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y)
    (hvy : v ≠ y) : (contractGraph G x y).Adj u v ↔ G.Adj u v := by
  rw [contractGraph_adj]
  constructor
  · rintro ⟨-, -, -, h | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h
    · exact absurd h hux
    · exact absurd h hvx
  · intro h
    exact ⟨h.ne, huy, hvy, Or.inl h⟩

theorem contractGraph_adj_x {v : V} (hxy : x ≠ y) :
    (contractGraph G x y).Adj x v ↔ v ≠ x ∧ v ≠ y ∧ (G.Adj x v ∨ G.Adj y v) := by
  rw [contractGraph_adj]
  constructor
  · rintro ⟨h1, -, h3, h | ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact ⟨Ne.symm h1, h3, Or.inl h⟩
    · exact ⟨Ne.symm h1, h3, Or.inr h⟩
    · exact absurd h.symm h1
  · rintro ⟨h1, h2, h | h⟩
    · exact ⟨Ne.symm h1, hxy, h2, Or.inl h⟩
    · exact ⟨Ne.symm h1, hxy, h2, Or.inr (Or.inl ⟨rfl, h⟩)⟩

theorem contractGraph_not_adj_y (v : V) : ¬ (contractGraph G x y).Adj y v := fun h => h.2.1 rfl

theorem contractGraph_support [DecidableEq V] {S : Finset V} (hS : ∀ u v, G.Adj u v → u ∈ S)
    (hxy : G.Adj x y)
    {u v : V} (h : (contractGraph G x y).Adj u v) : u ∈ S.erase y := by
  obtain ⟨-, huy, -, h | ⟨h, -⟩ | ⟨-, h⟩⟩ := h
  · exact Finset.mem_erase.2 ⟨huy, hS u v h⟩
  · exact Finset.mem_erase.2 ⟨huy, h ▸ hS x y hxy⟩
  · exact Finset.mem_erase.2 ⟨huy, hS u y h⟩

theorem isMinor_of_isMinor_contractGraph {W : Type*} {K : SimpleGraph W}
    (hK : ∀ w, ∃ w', K.Adj w w') (hxy : G.Adj x y) (h : IsMinor K (contractGraph G x y)) :
    IsMinor K G := by
  classical
  have hne : x ≠ y := hxy.ne
  let φ : V → Finset V := fun v => if v = x then {x, y} else {v}
  have hφx : φ x = {x, y} := by simp [φ]
  have hφ : ∀ v, v ≠ x → φ v = {v} := fun v hv => by simp [φ, hv]
  have hmem : ∀ v, v ∈ φ v := fun v => by
    by_cases hv : v = x
    · subst hv; simp [hφx]
    · simp [hφ v hv]
  refine isMinor_of_transport hK {v | v ≠ y}
    (fun u v (huv : (contractGraph G x y).Adj u v) => huv.2.1) φ (fun v _ => ?_)
    (fun u hu v hv huv => ?_) (fun u v huv => ?_) h
  · by_cases hv : v = x
    · subst hv
      rw [hφx, Finset.coe_insert, Finset.coe_singleton]
      exact (connSet_singleton G y).insert_adj (Set.mem_singleton y) hxy
    · rw [hφ v hv, Finset.coe_singleton]; exact connSet_singleton G v
  · simp only [Set.mem_ofPred_eq] at hu hv
    by_cases hux : u = x
    · subst hux
      rw [hφx, hφ v (Ne.symm huv)]
      simp [Ne.symm huv, hv]
    · by_cases hvx : v = x
      · subst hvx
        rw [hφx, hφ u hux]
        simp [hux, hu]
      · rw [hφ u hux, hφ v hvx]; simpa using huv
  · obtain ⟨-, -, -, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := huv
    · exact ⟨u, hmem u, v, hmem v, h⟩
    · refine ⟨y, ?_, v, hmem v, h2⟩
      rw [h1, hφx]; simp
    · refine ⟨u, hmem u, y, ?_, h2⟩
      rw [h1, hφx]; simp

theorem k5MinorFree_contractGraph (hxy : G.Adj x y) (h : K5MinorFree G) :
    K5MinorFree (contractGraph G x y) := by
  unfold K5MinorFree at h ⊢
  rw [cliqueMinorFree_iff_not_isMinor] at h ⊢
  exact fun h' => h (isMinor_of_isMinor_contractGraph top_five_hasNeighbor hxy h')

theorem k33MinorFree_contractGraph (hxy : G.Adj x y) (h : K33MinorFree G) :
    K33MinorFree (contractGraph G x y) :=
  fun h' => h (isMinor_of_isMinor_contractGraph K33_hasNeighbor hxy h')

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/RotRing.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*}

theorem ConnSet.union_touch [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : ConnSet G ↑A) (hB : ConnSet G ↑B) (h : Touch G A B) : ConnSet G ↑(A ∪ B) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have hAU : (↑A : Set V) ⊆ ↑(A ∪ B) := Finset.coe_subset.2 Finset.subset_union_left
  have hBU : (↑B : Set V) ⊆ ↑(A ∪ B) := Finset.coe_subset.2 Finset.subset_union_right
  have hpq' : RIn G ↑(A ∪ B) p q := RIn.single hpq (hAU hp) (hBU hq)
  have key : ∀ c ∈ (↑(A ∪ B) : Set V), RIn G ↑(A ∪ B) p c := by
    intro c hc
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hc) with hc | hc
    · exact (hA.2 p hp c hc).mono_set hAU
    · exact hpq'.trans ((hB.2 q hq c hc).mono_set hBU)
  exact ⟨⟨p, hAU hp⟩, fun a ha b hb => (key a ha).symm.trans (key b hb)⟩

theorem ConnSet.of_adj {G G' : SimpleGraph V} {X : Set V} (h : ConnSet G X)
    (hadj : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → G'.Adj u v) : ConnSet G' X := by
  refine ⟨h.1, fun a ha b hb => ?_⟩
  have hr := h.2 a ha b hb
  clear hb
  induction hr with
  | refl => exact RIn.refl _
  | tail _ hcd ih => exact ih.tail (hadj _ hcd.2.1 _ hcd.2.2 hcd.1) hcd.2.1 hcd.2.2

namespace PlaneMap

variable {G : SimpleGraph V} (M : PlaneMap G) (e0 : G.Dart)

def rd (i : ℕ) : G.Dart := (M.rot ^ i) e0

theorem rd_zero : M.rd e0 0 = e0 := by simp [rd]

theorem rd_succ (i : ℕ) : M.rd e0 (i + 1) = M.rot (M.rd e0 i) := by
  simp [rd, pow_succ']

theorem rd_fst (i : ℕ) : (M.rd e0 i).fst = e0.fst := by
  induction i with
  | zero => simp [rd]
  | succ i ih => rw [rd_succ, M.isRotationSystem.fst_apply, ih]

theorem rd_add (i j : ℕ) : M.rd e0 (i + j) = (M.rot ^ i) (M.rd e0 j) := by
  simp [rd, pow_add]

variable [Finite V]

theorem exists_rper : ∃ n, 0 < n ∧ (M.rot ^ n) e0 = e0 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi, -, h⟩ := (SameCycle.refl M.rot e0).exists_pow_eq''
  exact ⟨i, hi, h⟩

open Classical in

noncomputable def rper : ℕ := Nat.find (M.exists_rper e0)

theorem rper_pos : 0 < M.rper e0 := by
  classical
  exact (Nat.find_spec (M.exists_rper e0)).1

theorem rd_rper : M.rd e0 (M.rper e0) = e0 := by
  classical
  exact (Nat.find_spec (M.exists_rper e0)).2

theorem rd_ne_self {n : ℕ} (h0 : 0 < n) (hn : n < M.rper e0) : M.rd e0 n ≠ e0 := by
  classical
  exact fun h => Nat.find_min (M.exists_rper e0) hn ⟨h0, h⟩

theorem rd_add_rper (i : ℕ) : M.rd e0 (i + M.rper e0) = M.rd e0 i := by
  rw [rd_add, rd_rper]
  rfl

theorem rd_add_mul (i m : ℕ) : M.rd e0 (i + M.rper e0 * m) = M.rd e0 i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, rd_add_rper, ih]

theorem rd_mod (i : ℕ) : M.rd e0 (i % M.rper e0) = M.rd e0 i := by
  conv_rhs => rw [← Nat.mod_add_div i (M.rper e0)]
  rw [rd_add_mul]

theorem rd_injOn {i j : ℕ} (hij : i < j) (hj : j < i + M.rper e0) : M.rd e0 i ≠ M.rd e0 j := by
  intro h
  have h2 : M.rd e0 j = (M.rot ^ i) (M.rd e0 (j - i)) := by
    rw [← rd_add]; congr 1; omega
  rw [h2] at h
  have h3 : M.rd e0 (j - i) = e0 :=
    (M.rot ^ i).injective (h.symm.trans (rfl : M.rd e0 i = (M.rot ^ i) e0))
  exact M.rd_ne_self e0 (by omega) (by omega) h3

theorem exists_rd_eq {d : G.Dart} (hd : d.fst = e0.fst) : ∃ i < M.rper e0, M.rd e0 i = d := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, -, -, h⟩ := (M.isRotationSystem.sameCycle e0 d hd.symm).exists_pow_eq''
  exact ⟨i % M.rper e0, Nat.mod_lt _ (M.rper_pos e0), by rw [rd_mod]; exact h⟩

theorem exists_window (s i : ℕ) : ∃ t < M.rper e0, M.rd e0 (s + t) = M.rd e0 i := by
  set k := M.rper e0 with hk
  have hk1 : 1 ≤ k := M.rper_pos e0
  refine ⟨(i + (k - 1) * s) % k, Nat.mod_lt _ (by omega), ?_⟩
  have e1 : s + (i + (k - 1) * s) % k + k * ((i + (k - 1) * s) / k) = i + k * s := by
    have := Nat.mod_add_div (i + (k - 1) * s) k
    have h2 : (k - 1) * s + s = k * s := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
    omega
  rw [← M.rd_add_mul e0 (s + (i + (k - 1) * s) % k) ((i + (k - 1) * s) / k), e1, rd_add_mul]

theorem rot_rd_ne (h2 : 2 ≤ M.rper e0) (i : ℕ) : M.rot (M.rd e0 i) ≠ M.rd e0 i := by
  rw [← rd_succ]
  exact (M.rd_injOn e0 (Nat.lt_succ_self i) (by omega)).symm

variable [DecidableEq V]

noncomputable def ring (a b : ℕ) : Finset V :=
  (Finset.Ico a b).biUnion fun t => M.ringSet (M.rd e0 t)

theorem mem_ring {a b : ℕ} {v : V} :
    v ∈ M.ring e0 a b ↔ ∃ t, a ≤ t ∧ t < b ∧ v ∈ M.ringSet (M.rd e0 t) := by
  simp [ring, and_assoc]

theorem ringSet_subset_ring {a b t : ℕ} (ha : a ≤ t) (hb : t < b) :
    M.ringSet (M.rd e0 t) ⊆ M.ring e0 a b :=
  Finset.subset_biUnion_of_mem (fun t => M.ringSet (M.rd e0 t)) (Finset.mem_Ico.2 ⟨ha, hb⟩)

theorem snd_mem_ring (h2 : 2 ≤ M.rper e0) {a b j : ℕ} (ha : a ≤ j) (hb : j < b) :
    (M.rd e0 (j + 1)).snd ∈ M.ring e0 a b := by
  refine M.ringSet_subset_ring e0 ha hb ?_
  rw [rd_succ]
  exact M.ringSet_mem_snd_rot (M.rot_rd_ne e0 h2 j)

theorem snd_mem_ring' (h2 : 2 ≤ M.rper e0) {a b : ℕ} (hab : a < b) :
    (M.rd e0 b).snd ∈ M.ring e0 a b := by
  have := M.snd_mem_ring e0 h2 (j := b - 1) (by omega : a ≤ b - 1) (by omega : b - 1 < b)
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem exists_adj_of_mem_ring {a b : ℕ} {v : V} (hv : v ∈ M.ring e0 a b) : ∃ u, G.Adj v u := by
  obtain ⟨t, -, -, hv⟩ := (M.mem_ring e0).1 hv
  obtain ⟨n, -, -, rfl⟩ := (M.mem_ringSet).1 hv
  exact ⟨_, ((M.facePerm ^ n) (M.rot (M.rd e0 t))).adj⟩

theorem connSet_ring (h2 : 2 ≤ M.rper e0) {a b : ℕ} (hab : a < b) : ConnSet G ↑(M.ring e0 a b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [ring, Nat.Ico_succ_singleton, Finset.singleton_biUnion]
    exact M.connSet_ringSet (M.rot_rd_ne e0 h2 a)
  | succ b hb ih =>
    have e : M.ring e0 a (b + 1) = M.ringSet (M.rd e0 b) ∪ M.ring e0 a b := by
      rw [ring, Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.biUnion_insert]
      rfl
    rw [e]
    refine ConnSet.union_touch (M.connSet_ringSet (M.rot_rd_ne e0 h2 b)) ih ?_
    have ht := M.touch_ringSet_rot (M.rot_rd_ne e0 h2 (b - 1))
    rw [← rd_succ, Nat.sub_add_cancel (by omega)] at ht
    exact ht.mono subset_rfl (M.ringSet_subset_ring e0 (by omega) (by omega))

theorem touch_ring (h2 : 2 ≤ M.rper e0) {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    Touch G (M.ring e0 a b) (M.ring e0 b c) := by
  have ht := M.touch_ringSet_rot (M.rot_rd_ne e0 h2 (b - 1))
  rw [← rd_succ, Nat.sub_add_cancel (by omega)] at ht
  exact (ht.mono (M.ringSet_subset_ring e0 le_rfl hbc)
    (M.ringSet_subset_ring e0 (by omega) (by omega))).symm

theorem ring_add_rper (a b : ℕ) : M.ring e0 (a + M.rper e0) (b + M.rper e0) = M.ring e0 a b := by
  ext v
  rw [mem_ring, mem_ring]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨t - M.rper e0, by omega, by omega, ?_⟩
    rwa [← rd_add_rper, Nat.sub_add_cancel (by omega)]
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t + M.rper e0, by omega, by omega, by rwa [rd_add_rper]⟩

variable {S : Finset V} (hS : ∀ u v, G.Adj u v → u ∈ S) (hsep : NoSmallSep G S)
  (hK : numComponents M.rot (dartSymm G) ≤ 1)
include hS hsep hK

theorem disjoint_ring {a b c d : ℕ} (hbc : b ≤ c) (hd : d ≤ a + M.rper e0) :
    Disjoint (M.ring e0 a b) (M.ring e0 c d) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨t, ht1, ht2, ht3⟩ := (M.mem_ring e0).1 hv
  obtain ⟨t', ht1', ht2', ht3'⟩ := (M.mem_ring e0).1 hv'
  have hne := M.rd_injOn e0 (i := t) (j := t') (by omega) (by omega)
  have := M.disjoint_ringSet hS hsep hK hne (by rw [rd_fst, rd_fst])
  exact Finset.disjoint_left.1 this ht3 ht3'

theorem not_mem_ring_fst (a b : ℕ) : e0.fst ∉ M.ring e0 a b := by
  intro h
  obtain ⟨t, -, -, ht⟩ := (M.mem_ring e0).1 h
  have := M.not_mem_ringSet_fst hS hsep hK (M.rd e0 t)
  rw [rd_fst] at this
  exact this ht

end PlaneMap

section Contracted

variable [DecidableEq V] [Finite V] {H : SimpleGraph V} {x y : V}
  (M : PlaneMap (contractGraph H x y)) (e0 : (contractGraph H x y).Dart)

omit [DecidableEq V] [Finite V] in
theorem rd_snd_ne_y (i : ℕ) : (M.rd e0 i).snd ≠ y := by
  intro h
  have := (M.rd e0 i).adj.symm
  rw [h] at this
  exact contractGraph_not_adj_y _ this

theorem not_mem_ring_y (a b : ℕ) : y ∉ M.ring e0 a b := by
  intro h
  obtain ⟨u, hu⟩ := M.exists_adj_of_mem_ring e0 h
  exact contractGraph_not_adj_y _ hu

omit [DecidableEq V] [Finite V] in
theorem adj_of_contract_adj {u v : V} (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y)
    (h : (contractGraph H x y).Adj u v) : H.Adj u v :=
  (contractGraph_adj_of_ne hux hvx huy hvy).1 h

omit [DecidableEq V] [Finite V] in
theorem ne_of_not_mem {X : Finset V} {z u : V} (hz : z ∉ X) (hu : u ∈ (↑X : Set V)) : u ≠ z :=
  fun e => hz (by rw [← e]; exact Finset.mem_coe.1 hu)

omit [DecidableEq V] [Finite V] in
theorem connSet_finset_singleton (z : V) : ConnSet H ↑({z} : Finset V) := by
  rw [Finset.coe_singleton]
  exact connSet_singleton H z

omit [DecidableEq V] [Finite V] in
theorem connSet_of_contract {X : Finset V} (hx : x ∉ X) (hy : y ∉ X)
    (h : ConnSet (contractGraph H x y) ↑X) : ConnSet H ↑X :=
  h.of_adj fun _ hu _ hv huv =>
    adj_of_contract_adj (ne_of_not_mem hx hu) (ne_of_not_mem hx hv) (ne_of_not_mem hy hu)
      (ne_of_not_mem hy hv) huv

omit [DecidableEq V] [Finite V] in
theorem touch_of_contract {X Y : Finset V} (hx : x ∉ X) (hy : y ∉ X) (hx' : x ∉ Y)
    (hy' : y ∉ Y) (h : Touch (contractGraph H x y) X Y) : Touch H X Y := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  exact ⟨u, hu, v, hv, adj_of_contract_adj (ne_of_not_mem hx hu) (ne_of_not_mem hx' hv)
    (ne_of_not_mem hy hu) (ne_of_not_mem hy' hv) huv⟩

variable {S : Finset V} (hS : ∀ u v, (contractGraph H x y).Adj u v → u ∈ S)
  (hsep : NoSmallSep (contractGraph H x y) S)
  (hK : numComponents M.rot (dartSymm (contractGraph H x y)) ≤ 1)
  (he0 : e0.fst = x) (h2 : 2 ≤ M.rper e0)
include hS hsep hK he0 h2

omit h2 in
theorem not_mem_ring_x (a b : ℕ) : x ∉ M.ring e0 a b := by
  have := M.not_mem_ring_fst e0 hS hsep hK a b
  rwa [he0] at this

theorem connSet_ring_H {a b : ℕ} (hab : a < b) : ConnSet H ↑(M.ring e0 a b) :=
  connSet_of_contract (not_mem_ring_x M e0 hS hsep hK he0 a b) (not_mem_ring_y M e0 a b)
    (M.connSet_ring e0 h2 hab)

theorem touch_ring_H {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    Touch H (M.ring e0 a b) (M.ring e0 b c) :=
  touch_of_contract (not_mem_ring_x M e0 hS hsep hK he0 a b) (not_mem_ring_y M e0 a b)
    (not_mem_ring_x M e0 hS hsep hK he0 b c) (not_mem_ring_y M e0 b c)
    (M.touch_ring e0 h2 hab hbc)

omit h2 in
theorem disjoint_singleton_x_ring (a b : ℕ) : Disjoint {x} (M.ring e0 a b) :=
  Finset.disjoint_singleton_left.2 (not_mem_ring_x M e0 hS hsep hK he0 a b)

omit hS hsep hK he0 h2 in
theorem disjoint_singleton_y_ring (a b : ℕ) : Disjoint {y} (M.ring e0 a b) :=
  Finset.disjoint_singleton_left.2 (not_mem_ring_y M e0 a b)

omit hS hsep hK he0 h2 in
theorem touch_singleton_ring {z : V} {a b j : ℕ} (hj : (M.rd e0 j).snd ∈ M.ring e0 a b)
    (h : H.Adj z (M.rd e0 j).snd) : Touch H {z} (M.ring e0 a b) :=
  ⟨z, Finset.mem_singleton_self z, _, hj, h⟩

theorem not_k5MinorFree_of_three (hxy : H.Adj x y) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hca : c < a + M.rper e0)
    (hxa : H.Adj x (M.rd e0 a).snd) (hya : H.Adj y (M.rd e0 a).snd)
    (hxb : H.Adj x (M.rd e0 b).snd) (hyb : H.Adj y (M.rd e0 b).snd)
    (hxc : H.Adj x (M.rd e0 c).snd) (hyc : H.Adj y (M.rd e0 c).snd) : ¬ K5MinorFree H := by
  intro hfree
  apply hfree
  set k := M.rper e0
  have hwa : (M.rd e0 (a + k)).snd = (M.rd e0 a).snd := by rw [M.rd_add_rper]
  have mb := M.snd_mem_ring' e0 h2 hab
  have mc := M.snd_mem_ring' e0 h2 hbc
  have ma := M.snd_mem_ring' e0 h2 (by omega : c < a + k)
  rw [hwa] at ma
  have c1 := connSet_ring_H M e0 hS hsep hK he0 h2 hab
  have c2 := connSet_ring_H M e0 hS hsep hK he0 h2 hbc
  have c3 := connSet_ring_H M e0 hS hsep hK he0 h2 (by omega : c < a + k)
  have dx := disjoint_singleton_x_ring M e0 hS hsep hK he0
  have dy := disjoint_singleton_y_ring (H := H) M e0
  have d12 := M.disjoint_ring e0 hS hsep hK (a := a) (b := b) (c := b) (d := c) le_rfl (by omega)
  have d13 := M.disjoint_ring e0 hS hsep hK (a := a) (b := b) (c := c) (d := a + k)
    (by omega) le_rfl
  have d23 := M.disjoint_ring e0 hS hsep hK (a := b) (b := c) (c := c) (d := a + k) le_rfl
    (by omega)
  have dxy : Disjoint ({x} : Finset V) {y} := Finset.disjoint_singleton.2 hxy.ne
  have t01 : Touch H {x} {y} :=
    ⟨x, Finset.mem_singleton_self _, y, Finset.mem_singleton_self _, hxy⟩
  have t02 := touch_singleton_ring M e0 mb hxb
  have t03 := touch_singleton_ring M e0 mc hxc
  have t04 := touch_singleton_ring M e0 ma hxa
  have t12 := touch_singleton_ring M e0 mb hyb
  have t13 := touch_singleton_ring M e0 mc hyc
  have t14 := touch_singleton_ring M e0 ma hya
  have t23 := touch_ring_H M e0 hS hsep hK he0 h2 hab hbc
  have t34 := touch_ring_H M e0 hS hsep hK he0 h2 hbc (by omega : c < a + k)
  have t24 : Touch H (M.ring e0 a b) (M.ring e0 c (a + k)) := by
    have := touch_ring_H M e0 hS hsep hK he0 h2 (a := c) (b := a + k) (c := b + k) (by omega)
      (by omega)
    rw [M.ring_add_rper] at this
    exact this.symm
  refine ⟨CliqueMinorModel.ofConnSet
    ![{x}, {y}, M.ring e0 a b, M.ring e0 b c, M.ring e0 c (a + k)] (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_)⟩
  · fin_cases i
    · exact connSet_finset_singleton x
    · exact connSet_finset_singleton y
    · exact c1
    · exact c2
    · exact c3
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact dxy | exact dxy.symm | exact dx _ _ | exact (dx _ _).symm
      | exact dy _ _ | exact (dy _ _).symm | exact d12 | exact d12.symm | exact d13
      | exact d13.symm | exact d23 | exact d23.symm
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact t01 | exact t01.symm | exact t02 | exact t02.symm | exact t03 | exact t03.symm
      | exact t04 | exact t04.symm | exact t12 | exact t12.symm | exact t13 | exact t13.symm
      | exact t14 | exact t14.symm | exact t23 | exact t23.symm | exact t34 | exact t34.symm
      | exact t24 | exact t24.symm

theorem isMinor_K33_of_alternating (hxy : H.Adj x y) {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hda : d < a + M.rper e0)
    (hya : H.Adj y (M.rd e0 a).snd) (hxb : H.Adj x (M.rd e0 b).snd)
    (hyc : H.Adj y (M.rd e0 c).snd) (hxd : H.Adj x (M.rd e0 d).snd) : IsMinor K33 H := by
  set k := M.rper e0
  have hwa : (M.rd e0 (a + k)).snd = (M.rd e0 a).snd := by rw [M.rd_add_rper]
  have ma := M.snd_mem_ring' e0 h2 hda
  rw [hwa] at ma
  have mb := M.snd_mem_ring' e0 h2 hab
  have mc := M.snd_mem_ring' e0 h2 hbc
  have md := M.snd_mem_ring' e0 h2 hcd
  have dx := disjoint_singleton_x_ring M e0 hS hsep hK he0
  have dy := disjoint_singleton_y_ring (H := H) M e0
  have DR := fun {a b c d : ℕ} (h1 : b ≤ c) (h2 : d ≤ a + k) =>
    M.disjoint_ring e0 hS hsep hK (a := a) (b := b) (c := c) (d := d) h1 h2
  have TR := fun {a b c : ℕ} (h1 : a < b) (h2' : b < c) =>
    touch_ring_H M e0 hS hsep hK he0 h2 (a := a) (b := b) (c := c) h1 h2'
  have t11 : Touch H (M.ring e0 d (a + k)) (M.ring e0 a b) := by
    have := TR (a := d) (b := a + k) (c := b + k) (by omega) (by omega)
    rwa [M.ring_add_rper] at this
  exact isMinor_K33_of_six (X₀ := {x}) (X₁ := M.ring e0 d (a + k)) (X₂ := M.ring e0 b c)
    (Y₀ := {y}) (Y₁ := M.ring e0 a b) (Y₂ := M.ring e0 c d)
    (connSet_finset_singleton x) (connSet_ring_H M e0 hS hsep hK he0 h2 hda)
    (connSet_ring_H M e0 hS hsep hK he0 h2 hbc) (connSet_finset_singleton y)
    (connSet_ring_H M e0 hS hsep hK he0 h2 hab) (connSet_ring_H M e0 hS hsep hK he0 h2 hcd)
    (dx _ _) (dx _ _) (DR (by omega) (by omega)).symm
    (dy _ _) (dy _ _) (DR (by omega) (by omega))
    (Finset.disjoint_singleton.2 hxy.ne) (dx _ _) (dx _ _)
    (dy _ _).symm (DR (by omega) (by omega)).symm (DR (by omega) (by omega)).symm
    (dy _ _).symm (DR (by omega) (by omega)).symm (DR (by omega) (by omega))
    ⟨x, Finset.mem_singleton_self _, y, Finset.mem_singleton_self _, hxy⟩
    (touch_singleton_ring M e0 mb hxb) (touch_singleton_ring M e0 md hxd)
    (touch_singleton_ring M e0 ma hya).symm t11 (TR hcd (by omega)).symm
    (touch_singleton_ring M e0 mc hyc).symm (TR hab hbc).symm (TR hbc hcd)

end Contracted

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Uncontract.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*}

def splitGraph (H : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ¬ (u = y ∧ H.Adj x v) ∧ ¬ (v = y ∧ H.Adj x u)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

variable {H : SimpleGraph V} {x y : V}

theorem splitGraph_adj {u v : V} : (splitGraph H x y).Adj u v ↔
    H.Adj u v ∧ ¬ (u = y ∧ H.Adj x v) ∧ ¬ (v = y ∧ H.Adj x u) := Iff.rfl

theorem splitGraph_le : splitGraph H x y ≤ H := fun _ _ h => h.1

open Classical in

noncomputable def liftV (H : SimpleGraph V) (x y a b : V) : V :=
  if a = x ∧ ¬ H.Adj x b then y else a

theorem liftV_of_ne {a b : V} (ha : a ≠ x) : liftV H x y a b = a := by
  unfold liftV
  split_ifs with h
  · exact absurd h.1 ha
  · rfl

theorem liftV_x_of_adj {b : V} (hb : H.Adj x b) : liftV H x y x b = x := by
  unfold liftV
  split_ifs with h
  · exact absurd hb h.2
  · rfl

theorem liftV_x_of_not_adj {b : V} (hb : ¬ H.Adj x b) : liftV H x y x b = y := by
  unfold liftV
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, hb⟩ h

theorem splitGraph_adj_lift_x (hxy : H.Adj x y) {v : V} (h : (contractGraph H x y).Adj x v) :
    (splitGraph H x y).Adj (liftV H x y x v) (liftV H x y v x) := by
  obtain ⟨hvx, hvy, hc⟩ := (contractGraph_adj_x hxy.ne).1 h
  rw [liftV_of_ne hvx]
  by_cases hxv : H.Adj x v
  · rw [liftV_x_of_adj hxv]
    exact ⟨hxv, fun h => hxy.ne h.1, fun h => hvy h.1⟩
  · rw [liftV_x_of_not_adj hxv]
    exact ⟨hc.resolve_left hxv, fun h => hxv h.2, fun h => hvy h.1⟩

theorem splitGraph_adj_lift (hxy : H.Adj x y) {u v : V} (h : (contractGraph H x y).Adj u v) :
    (splitGraph H x y).Adj (liftV H x y u v) (liftV H x y v u) := by
  by_cases hux : u = x
  · subst hux
    exact splitGraph_adj_lift_x hxy h
  by_cases hvx : v = x
  · subst hvx
    exact (splitGraph_adj_lift_x hxy h.symm).symm
  obtain ⟨-, huy, hvy, hc⟩ := h
  rw [liftV_of_ne hux, liftV_of_ne hvx]
  have huv : H.Adj u v := by
    rcases hc with hc | ⟨e, -⟩ | ⟨e, -⟩
    · exact hc
    · exact absurd e hux
    · exact absurd e hvx
  exact ⟨huv, fun h => huy h.1, fun h => hvy h.1⟩

noncomputable def liftDart (hxy : H.Adj x y) (g : (contractGraph H x y).Dart) :
    (splitGraph H x y).Dart :=
  ⟨(liftV H x y g.fst g.snd, liftV H x y g.snd g.fst), splitGraph_adj_lift hxy g.adj⟩

theorem liftDart_toProd (hxy : H.Adj x y) (g : (contractGraph H x y).Dart) :
    (liftDart hxy g).toProd = (liftV H x y g.fst g.snd, liftV H x y g.snd g.fst) := rfl

theorem liftDart_symm (hxy : H.Adj x y) (g : (contractGraph H x y).Dart) :
    liftDart hxy g.symm = (liftDart hxy g).symm := rfl

theorem fst_ne_y_of_contract (g : (contractGraph H x y).Dart) : g.fst ≠ y := fun e =>
  contractGraph_not_adj_y _ (e ▸ g.adj)

theorem snd_ne_y_of_contract (g : (contractGraph H x y).Dart) : g.snd ≠ y := fun e =>
  contractGraph_not_adj_y _ (e ▸ g.adj.symm)

theorem eq_of_liftV_eq {a b a' b' : V} (ha : a ≠ y) (ha' : a' ≠ y)
    (h : liftV H x y a b = liftV H x y a' b') : a = a' := by
  classical
  have key : ∀ {c d : V}, c ≠ y → (if liftV H x y c d = y then x else liftV H x y c d) = c := by
    intro c d hc
    by_cases hcx : c = x
    · subst hcx
      by_cases hxd : H.Adj c d
      · rw [liftV_x_of_adj hxd]; simp [hc]
      · rw [liftV_x_of_not_adj hxd]; simp
    · rw [liftV_of_ne hcx]; simp [hc]
  rw [← key (d := b) ha, ← key (d := b') ha', h]

theorem liftDart_injective (hxy : H.Adj x y) : Function.Injective (liftDart hxy) := by
  intro g g' h
  have h' : (liftDart hxy g).toProd = (liftDart hxy g').toProd := by rw [h]
  rw [liftDart_toProd, liftDart_toProd, Prod.mk.injEq] at h'
  refine (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext ?_ ?_)
  · exact eq_of_liftV_eq (fst_ne_y_of_contract g) (fst_ne_y_of_contract g') h'.1
  · exact eq_of_liftV_eq (snd_ne_y_of_contract g) (snd_ne_y_of_contract g') h'.2

theorem liftV_mem_xy {a b : V} (ha : a ≠ y) (h : liftV H x y a b = x ∨ liftV H x y a b = y) :
    a = x := by
  by_contra hax
  rw [liftV_of_ne hax] at h
  exact h.elim hax ha

theorem liftDart_cover (hxy : H.Adj x y) (d : (splitGraph H x y).Dart) :
    d ∈ Set.range (liftDart hxy) ∨ d.toProd = (x, y) ∨ d.toProd = (y, x) := by
  obtain ⟨⟨p, q⟩, hpq, h2, h3⟩ := d
  have mk : ∀ g : (contractGraph H x y).Dart, liftV H x y g.fst g.snd = p →
      liftV H x y g.snd g.fst = q →
      (⟨(p, q), ⟨hpq, h2, h3⟩⟩ : (splitGraph H x y).Dart) ∈ Set.range (liftDart hxy) :=
    fun g e1 e2 => ⟨g, (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext e1 e2)⟩
  by_cases hpx : p = x
  · subst hpx
    by_cases hqy : q = y
    · exact Or.inr (Or.inl (Prod.ext rfl hqy))
    have hqx : q ≠ p := hpq.ne.symm
    left
    exact mk ⟨(p, q), (contractGraph_adj_x hxy.ne).2 ⟨hqx, hqy, Or.inl hpq⟩⟩
      (liftV_x_of_adj hpq) (liftV_of_ne hqx)
  by_cases hpy : p = y
  · subst hpy
    by_cases hqx : q = x
    · exact Or.inr (Or.inr (Prod.ext rfl hqx))
    have hxq : ¬ H.Adj x q := fun h => h2 ⟨rfl, h⟩
    have hqy : q ≠ p := hpq.ne.symm
    left
    exact mk ⟨(x, q), (contractGraph_adj_x hxy.ne).2 ⟨hqx, hqy, Or.inr hpq⟩⟩
      (liftV_x_of_not_adj hxq) (liftV_of_ne hqx)
  left
  by_cases hqx : q = x
  · subst hqx
    refine mk ⟨(p, q), ((contractGraph_adj_x hxy.ne).2 ⟨hpx, hpy, Or.inl hpq.symm⟩).symm⟩
      (liftV_of_ne hpx) (liftV_x_of_adj hpq.symm)
  by_cases hqy : q = y
  · subst hqy
    have hxp : ¬ H.Adj x p := fun h => h3 ⟨rfl, h⟩
    refine mk ⟨(p, x), ((contractGraph_adj_x hxy.ne).2 ⟨hpx, hpy, Or.inr hpq.symm⟩).symm⟩
      (liftV_of_ne hpx) (liftV_x_of_not_adj hxp)
  exact mk ⟨(p, q), (contractGraph_adj_of_ne hpx hqx hpy hqy).2 hpq⟩ (liftV_of_ne hpx)
    (liftV_of_ne hqx)

theorem liftDart_toProd_ne (hxy : H.Adj x y) (g : (contractGraph H x y).Dart) :
    (liftDart hxy g).toProd ≠ (x, y) ∧ (liftDart hxy g).toProd ≠ (y, x) := by
  have key : ¬ ((liftDart hxy g).fst = x ∨ (liftDart hxy g).fst = y) ∨
      ¬ ((liftDart hxy g).snd = x ∨ (liftDart hxy g).snd = y) := by
    by_contra h
    push Not at h
    have h1 := liftV_mem_xy (fst_ne_y_of_contract g) h.1
    have h2 := liftV_mem_xy (snd_ne_y_of_contract g) h.2
    exact g.adj.ne (h1.trans h2.symm)
  constructor
  · intro e
    have e1 : (liftDart hxy g).fst = x := congrArg Prod.fst e
    have e2 : (liftDart hxy g).snd = y := congrArg Prod.snd e
    rcases key with k | k
    · exact k (Or.inl e1)
    · exact k (Or.inr e2)
  · intro e
    have e1 : (liftDart hxy g).fst = y := congrArg Prod.fst e
    have e2 : (liftDart hxy g).snd = x := congrArg Prod.snd e
    rcases key with k | k
    · exact k (Or.inr e1)
    · exact k (Or.inl e2)

theorem natCard_subtype_lt [Finite V] {P Q : V → Prop} (hPQ : ∀ v, P v → Q v) {z : V}
    (hz : Q z) (hnz : ¬ P z) : Nat.card {v // P v} + 1 ≤ Nat.card {v // Q v} := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨z, by simp [hz], by simp [hnz]⟩)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hPQ v hv

theorem natCard_compl_le_two {D : Type*} [Finite D] (R : Set D) (a b : D)
    (h : ∀ e, e ∈ R ∨ e = a ∨ e = b) : Nat.card {e // e ∉ R} ≤ 2 := by
  classical
  have hinj : Function.Injective fun e : {e // e ∉ R} => decide (e.1 = a) := by
    intro e e' he
    rcases h e.1 with h1 | h1 | h1
    · exact absurd h1 e.2
    · rcases h e'.1 with h2 | h2 | h2
      · exact absurd h2 e'.2
      · exact Subtype.ext (h1.trans h2.symm)
      · by_cases hab : b = a
        · exact Subtype.ext (h1.trans (h2.trans hab).symm)
        · simp [h1, h2, hab] at he
    · rcases h e'.1 with h2 | h2 | h2
      · exact absurd h2 e'.2
      · by_cases hab : b = a
        · exact Subtype.ext ((h1.trans hab).trans h2.symm)
        · simp [h1, h2, hab] at he
      · exact Subtype.ext (h1.trans h2.symm)
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

section Split

variable [Finite V] [DecidableEq V] (hxy : H.Adj x y) (M : PlaneMap (contractGraph H x y))
  (e0 : (contractGraph H x y).Dart) (he0 : e0.fst = x)
include hxy he0

omit [DecidableEq V] in

theorem exists_planeMap_split {s ℓ : ℕ} (hℓ : ℓ + 1 < M.rper e0)
    (hA : ∀ t, 1 ≤ t → t ≤ ℓ → ¬ H.Adj x (M.rd e0 (s + t)).snd)
    (hB : ∀ t, ℓ + 1 ≤ t → t ≤ M.rper e0 → H.Adj x (M.rd e0 (s + t)).snd) :
    ∃ P : PlaneMap (splitGraph H x y),
      (∀ d : (splitGraph H x y).Dart, d.toProd = (x, (M.rd e0 s).snd) →
        (P.rot d).toProd = (x, y)) ∧
      (∀ d : (splitGraph H x y).Dart, d.toProd = (x, y) →
        (P.rot d).toProd = (x, (M.rd e0 (s + ℓ + 1)).snd)) := by
  classical
  classical
  have := Fintype.ofFinite V
  set k := M.rper e0 with hk
  set ι := liftDart hxy with hιdef
  have hι := liftDart_injective hxy
  have hxy' : (splitGraph H x y).Adj x y := ⟨hxy, fun h => hxy.ne h.1, fun h => H.irrefl h.2⟩
  set b : (splitGraph H x y).Dart := ⟨(x, y), hxy'⟩ with hbdef
  set a : (splitGraph H x y).Dart := b.symm with hadef
  have hab : a ≠ b := fun e => hxy.ne (by
    have h := congrArg (fun z : (splitGraph H x y).Dart => z.snd) e
    exact h)
  have hιa : ∀ g, ι g ≠ a := fun g hg => (liftDart_toProd_ne hxy g).2 (by
    change (ι g).toProd = (y, x); rw [hg]; rfl)
  have hιb : ∀ g, ι g ≠ b := fun g hg => (liftDart_toProd_ne hxy g).1 (by
    change (ι g).toProd = (x, y); rw [hg])
  have ha : a ∉ Set.range ι := fun ⟨g, hg⟩ => hιa g hg
  have hb : b ∉ Set.range ι := fun ⟨g, hg⟩ => hιb g hg
  have hcover : ∀ e, e ∈ Set.range ι ∨ e = a ∨ e = b := by
    intro e
    rcases liftDart_cover hxy e with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ((SimpleGraph.Dart.ext_iff _ _).2 h))
    · exact Or.inr (Or.inl ((SimpleGraph.Dart.ext_iff _ _).2 h))

  have hrdfst : ∀ j, (M.rd e0 j).fst = x := fun j => by rw [M.rd_fst, he0]
  have hwx : ∀ j, (M.rd e0 j).snd ≠ x := fun j h => by
    have := (M.rd e0 j).adj
    rw [hrdfst j, h] at this
    exact this.ne rfl
  have hιfst : ∀ j, (ι (M.rd e0 j)).fst = liftV H x y x (M.rd e0 j).snd := fun j => by
    change liftV H x y (M.rd e0 j).fst (M.rd e0 j).snd = _
    rw [hrdfst j]
  have hιsnd : ∀ j, (ι (M.rd e0 j)).snd = (M.rd e0 j).snd := fun j => by
    change liftV H x y (M.rd e0 j).snd (M.rd e0 j).fst = _
    exact liftV_of_ne (hwx j)
  have hfX : ∀ j, H.Adj x (M.rd e0 j).snd → (ι (M.rd e0 j)).fst = x := fun j h => by
    rw [hιfst, liftV_x_of_adj h]
  have hfY : ∀ j, ¬ H.Adj x (M.rd e0 j).snd → (ι (M.rd e0 j)).fst = y := fun j h => by
    rw [hιfst, liftV_x_of_not_adj h]
  have hfst_ne : ∀ g : (contractGraph H x y).Dart, g.fst ≠ x → (ι g).fst = g.fst :=
    fun g h => liftV_of_ne h
  have hwin : ∀ g : (contractGraph H x y).Dart, g.fst = x →
      ∃ t, 1 ≤ t ∧ t ≤ k ∧ g = M.rd e0 (s + t) := by
    intro g hg
    obtain ⟨i, -, hi⟩ := M.exists_rd_eq e0 (d := g) (by rw [he0]; exact hg)
    obtain ⟨t, ht, ht'⟩ := M.exists_window e0 (s + 1) i
    exact ⟨t + 1, by omega, by omega, by rw [← hi, ← ht', add_assoc, add_comm 1 t]⟩
  have hrds : M.rd e0 (s + k) = M.rd e0 s := M.rd_add_rper e0 s
  have hXs : H.Adj x (M.rd e0 s).snd := by rw [← hrds]; exact hB k (by omega) le_rfl
  have hXl : H.Adj x (M.rd e0 (s + ℓ + 1)).snd := by
    rw [add_assoc]; exact hB (ℓ + 1) le_rfl (by omega)

  set σ0 := extPerm ι hι M.rot with hσ0
  set α0 := extPerm ι hι (dartSymm _) with hα0
  have hσ0ι : ∀ g, σ0 (ι g) = ι (M.rot g) := extPerm_apply ι hι _
  have hα0ι : ∀ g, α0 (ι g) = ι g.symm := extPerm_apply ι hι _
  have hσ0a : σ0 a = a := extPerm_apply_of_not ι hι _ ha
  have hσ0b : σ0 b = b := extPerm_apply_of_not ι hι _ hb
  have hα0a : α0 a = a := extPerm_apply_of_not ι hι _ ha
  have hα0b : α0 b = b := extPerm_apply_of_not ι hι _ hb
  have hσ0rd : ∀ j, σ0 (ι (M.rd e0 j)) = ι (M.rd e0 (j + 1)) := fun j => by
    rw [hσ0ι, M.rd_succ]
  set h1 := ι (M.rd e0 (s + 1)) with hh1
  set h2 := ι (M.rd e0 (s + ℓ + 1)) with hh2
  set σ1 := insertBefore σ0 h1 b with hσ1
  set σ2 := insertBefore σ1 h2 a with hσ2
  have e1 : ∀ e, e ≠ b → σ1 e = if σ0 e = h1 then b else σ0 e := by
    intro e he
    split_ifs with h
    · exact insertBefore_apply_of_eq h hσ0b (hιb _)
    · exact insertBefore_apply_of_ne' h he
  have e1b : σ1 b = h1 := insertBefore_apply_new
  have e1a : σ1 a = a := by
    rw [e1 a hab, hσ0a, if_neg (fun h => hιa _ h.symm)]
  have e2 : ∀ e, e ≠ a → σ2 e = if σ1 e = h2 then a else σ1 e := by
    intro e he
    split_ifs with h
    · exact insertBefore_apply_of_eq h e1a (hιa _)
    · exact insertBefore_apply_of_ne' h he
  have e2a : σ2 a = h2 := insertBefore_apply_new
  set σ3 := σ2 * swap a b with hσ3
  set α3 := α0 * swap a b with hα3
  have e3a : σ3 a = σ2 b := by rw [hσ3, Perm.mul_apply, swap_apply_left]
  have e3b : σ3 b = h2 := by rw [hσ3, Perm.mul_apply, swap_apply_right, e2a]
  have e3ι : ∀ g, σ3 (ι g) = σ2 (ι g) := fun g => by
    rw [hσ3, Perm.mul_apply, swap_apply_of_ne_of_ne (hιa g) (hιb g)]

  have hs1 : σ1 (ι (M.rd e0 s)) = b := by
    rw [e1 _ (hιb _), if_pos (hσ0rd s)]
  have hs3 : σ3 (ι (M.rd e0 s)) = b := by
    rw [e3ι, e2 _ (hιa _), if_neg (by rw [hs1]; exact fun h => hιb _ h.symm), hs1]

  have hsc0 : ∀ i j, SameCycle σ0 (ι (M.rd e0 i)) (ι (M.rd e0 j)) := fun i j =>
    sameCycle_of_two_step ι (fun z => Or.inl (hσ0ι z))
      (M.isRotationSystem.sameCycle _ _ (by rw [hrdfst, hrdfst]))
  have hsc12 : SameCycle σ2 h1 h2 :=
    sameCycle_insertBefore e1a (sameCycle_insertBefore hσ0b (hsc0 _ _))
  have hscb : SameCycle σ2 b h1 :=
    sameCycle_insertBefore e1a (by rw [← e1b]; exact ⟨1, by simp⟩)
  have hsca : SameCycle σ2 a h2 := by rw [← e2a]; exact ⟨1, by simp⟩
  have hsc : SameCycle σ2 a b := hsca.trans (hsc12.symm.trans hscb.symm)

  have hd0 : eulerDefect σ0 α0 = 0 := by
    rw [hσ0, hα0, eulerDefect_extPerm]
    exact M.eulerDefect_eq_zero
  have hd2 : eulerDefect σ2 α0 = 0 := by
    rw [hσ2, eulerDefect_insertBefore e1a hα0a (hιa _), hσ1,
      eulerDefect_insertBefore hσ0b hα0b (hιb _), hd0]
  have hd3 : eulerDefect σ3 α3 ≤ 0 := (eulerDefect_uncontract_le hab hα0a hα0b hsc).trans hd2.le

  have hcc : cycleCount σ3 ≤ Nat.card {v // ∃ u, (splitGraph H x y).Adj v u} := by
    have c1 := cycleCount_insertBefore (σ := σ0) (h := h1) hσ0b (hιb _)
    have c2 := cycleCount_insertBefore (σ := σ1) (h := h2) e1a (hιa _)
    have c3 := cycleCount_mul_swap_of_sameCycle hab hsc
    have c0 := cycleCount_extPerm ι hι M.rot
    rw [cycleCount_eq_card_nonisolated M.isRotationSystem] at c0
    have c4 := natCard_compl_le_two (Set.range ι) a b hcover
    have c5 : Nat.card {v // ∃ u, (contractGraph H x y).Adj v u} + 1 ≤
        Nat.card {v // ∃ u, (splitGraph H x y).Adj v u} := by
      refine natCard_subtype_lt (fun v hv => ?_) ⟨x, hxy'.symm⟩
        (fun ⟨u, hu⟩ => contractGraph_not_adj_y u hu)
      obtain ⟨u, hu⟩ := hv
      by_cases hvx : v = x
      · exact ⟨y, hvx ▸ hxy'⟩
      · have h := (ι ⟨(v, u), hu⟩).adj
        have e : (ι ⟨(v, u), hu⟩).fst = v := liftV_of_ne hvx
        rw [e] at h
        exact ⟨_, h⟩
    rw [← hσ1] at c1
    rw [← hσ2] at c2
    rw [← hσ0] at c0
    rw [← hσ3] at c3
    omega

  have hα : ∀ e, α3 e = e.symm := by
    intro e
    rcases hcover e with ⟨g, rfl⟩ | rfl | rfl
    · rw [hα3, Perm.mul_apply, swap_apply_of_ne_of_ne (hιa g) (hιb g), hα0ι]
      rfl
    · rw [hα3, Perm.mul_apply, swap_apply_left, hα0b, hadef, SimpleGraph.Dart.symm_symm]
    · rw [hα3, Perm.mul_apply, swap_apply_right, hα0a]

  have hℓ0 : ℓ = 0 → h1 = h2 := fun h => by simp only [hh1, hh2, h, add_zero]
  have hfst : ∀ e, (σ3 e).fst = e.fst := by
    intro e
    rcases hcover e with ⟨g, rfl⟩ | rfl | rfl
    · rw [e3ι, e2 _ (hιa _)]
      by_cases hg2 : σ1 (ι g) = h2
      · rw [if_pos hg2]

        have hg1 : σ0 (ι g) ≠ h1 := by
          intro h
          rw [e1 _ (hιb _), if_pos h] at hg2
          exact hιb _ hg2.symm
        rw [e1 _ (hιb _), if_neg hg1, hσ0ι] at hg2
        have hrot : M.rot g = M.rot (M.rd e0 (s + ℓ)) := by
          rw [hι hg2, ← M.rd_succ]
        have hgl : g = M.rd e0 (s + ℓ) := M.rot.injective hrot
        have hl : 1 ≤ ℓ := by
          by_contra hl
          apply hg1
          rw [hσ0ι, hι hg2, hh1, show ℓ = 0 by omega]
        rw [hgl, hfY _ (hA ℓ hl le_rfl)]
        rfl
      rw [if_neg hg2, e1 _ (hιb _)]
      by_cases hg1 : σ0 (ι g) = h1
      · rw [if_pos hg1]
        rw [hσ0ι] at hg1
        have hrot : M.rot g = M.rot (M.rd e0 s) := by rw [hι hg1, ← M.rd_succ]
        rw [M.rot.injective hrot, hfX _ hXs]
      rw [if_neg hg1, hσ0ι]
      by_cases hgx : g.fst = x
      · obtain ⟨t, ht1, htk, rfl⟩ := hwin g hgx
        rw [← M.rd_succ]
        have htk' : t < k := by
          rcases Nat.lt_or_ge t k with h | h
          · exact h
          · exfalso
            apply hg1
            rw [hσ0rd, hh1]
            congr 1
            rw [show s + t + 1 = (s + 1) + k by omega]
            exact M.rd_add_rper e0 (s + 1)
        rw [show s + t + 1 = s + (t + 1) by omega]
        by_cases htl : t + 1 ≤ ℓ
        · rw [hfY _ (hA (t + 1) (by omega) htl), hfY _ (hA t ht1 (by omega))]
        by_cases htl' : t = ℓ
        · exfalso
          apply hg2
          rw [e1 _ (hιb _), if_neg hg1, hσ0rd, hh2, ← htl']
        · rw [hfX _ (hB (t + 1) (by omega) (by omega)), hfX _ (hB t (by omega) (by omega))]
      · rw [hfst_ne _ hgx, hfst_ne _ (by rw [M.isRotationSystem.fst_apply]; exact hgx),
          M.isRotationSystem.fst_apply]
    · rw [e3a, e2 _ hab.symm, e1b]
      by_cases h12 : h1 = h2
      · rw [if_pos h12]
      · rw [if_neg h12]
        have hl : 1 ≤ ℓ := by
          by_contra hl
          exact h12 (hℓ0 (by omega))
        rw [hh1, hfY _ (hA 1 le_rfl hl)]
        rfl
    · rw [e3b, hh2, hfX _ hXl]
  obtain ⟨P, hP⟩ := exists_planeMap_of_hypermap σ3 α3 hd3 id Function.bijective_id hα hfst hcc
  refine ⟨P, fun d hd => ?_, fun d hd => ?_⟩
  · have hd' : d = ι (M.rd e0 s) := by
      refine (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext ?_ ?_)
      · have h' := congrArg Prod.fst hd
        change d.fst = x at h'
        rw [h', hfX _ hXs]
      · have h' := congrArg Prod.snd hd
        change d.snd = (M.rd e0 s).snd at h'
        rw [h', hιsnd]
    have := hP d
    simp only [id] at this
    rw [this, hd', hs3]
  · have hd' : d = b := (SimpleGraph.Dart.ext_iff _ _).2 hd
    have := hP d
    simp only [id] at this
    rw [this, hd', e3b, hh2]
    refine Prod.ext ?_ ?_
    · exact hfX _ hXl
    · exact hιsnd _

end Split

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Thomassen.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*}

theorem isPlanar_congr {G G' : SimpleGraph V} (h : ∀ a b, G.Adj a b ↔ G'.Adj a b)
    (hG : IsPlanar G) : IsPlanar G' := by
  have : G = G' := by
    ext a b
    exact h a b
  exact this ▸ hG

def addEdgeGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
  symm := ⟨fun a b h => by
    rcases h with h | ⟨hne, h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨hne, -⟩
    · exact G.loopless.irrefl a h
    · exact hne rfl⟩

theorem addEdgeGraph_adj {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (a b : V) :
    (addEdgeGraph G u v).Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1, h.2]; exact huv, Or.inl h⟩
    · exact Or.inr ⟨by rw [h.1, h.2]; exact huv.symm, Or.inr h⟩

variable [Finite V] [DecidableEq V]

omit [DecidableEq V] in

theorem flank_first {G G' : SimpleGraph V} (N : PlaneMap G) {x y ws wl : V}
    (hadj : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = y ∧ b = ws) ∨ (a = ws ∧ b = y))
    (hny : ¬ G.Adj y ws) (hxy : G.Adj x y) (hxs : G.Adj x ws)
    (h1 : ∀ d : G.Dart, d.toProd = (x, ws) → (N.rot d).toProd = (x, y))
    (h2 : ∀ d : G.Dart, d.toProd = (x, y) → (N.rot d).toProd = (x, wl)) :
    ∃ N' : PlaneMap G', ∀ d : G'.Dart, d.toProd = (x, y) → (N'.rot d).toProd = (x, wl) := by
  classical
  let b : G.Dart := ⟨(x, y), hxy⟩
  let a : G.Dart := b.symm
  let g : G.Dart := ⟨(x, ws), hxs⟩
  have hgb : N.rot g = b := (SimpleGraph.Dart.ext_iff _ _).2 (h1 g rfl)
  have hp : (N.rot a).fst = y := N.isRotationSystem.fst_apply a
  have hf : SameCycle N.facePerm (N.rot a) g.symm := by
    refine SameCycle.symm ⟨2, ?_⟩
    rw [zpow_two, Perm.mul_apply, PlaneMap.facePerm_apply, PlaneMap.facePerm_apply,
      SimpleGraph.Dart.symm_symm, hgb]
  obtain ⟨N', hN'⟩ := exists_planeMap_addEdge N hadj hny (N.rot a) g.symm hp rfl hf
  refine ⟨N', fun d hd => ?_⟩
  have hd' : d = inclDart hadj b := (SimpleGraph.Dart.ext_iff _ _).2 hd
  have hba : b ≠ N.rot⁻¹ (N.rot a) := by
    rw [show N.rot⁻¹ (N.rot a) = a by simp]
    exact fun e => hxy.ne (congrArg (fun z : G.Dart => z.fst) e)
  have hbq : b ≠ N.rot⁻¹ g.symm := by
    intro e
    have := congrArg (fun z : G.Dart => z.fst) e
    simp only [N.fst_rot_inv] at this
    exact hxs.ne this
  rw [hd', hN' b hba hbq]
  exact h2 b rfl

omit [DecidableEq V] in

theorem flank_last {G G' : SimpleGraph V} (N : PlaneMap G) {x y wl : V}
    (hadj : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = y ∧ b = wl) ∨ (a = wl ∧ b = y))
    (hny : ¬ G.Adj y wl) (hxy : G.Adj x y) (hxl : G.Adj x wl)
    (h2 : ∀ d : G.Dart, d.toProd = (x, y) → (N.rot d).toProd = (x, wl)) :
    IsPlanar G' := by
  classical
  let b : G.Dart := ⟨(x, y), hxy⟩
  let g : G.Dart := ⟨(x, wl), hxl⟩
  have hbg : N.rot b = g := (SimpleGraph.Dart.ext_iff _ _).2 (h2 b rfl)
  have hq : (N.rot g.symm).fst = wl := N.isRotationSystem.fst_apply g.symm
  have hf : SameCycle N.facePerm b.symm (N.rot g.symm) := by
    refine ⟨2, ?_⟩
    rw [zpow_two, Perm.mul_apply, PlaneMap.facePerm_apply, PlaneMap.facePerm_apply,
      SimpleGraph.Dart.symm_symm, hbg]
  obtain ⟨N', -⟩ := exists_planeMap_addEdge N hadj hny b.symm (N.rot g.symm) rfl hq hf
  exact ⟨N'⟩

section Good

variable {H : SimpleGraph V} {x y : V} (hxy : H.Adj x y) (M : PlaneMap (contractGraph H x y))
  (e0 : (contractGraph H x y).Dart) (he0 : e0.fst = x)
include hxy he0

omit [DecidableEq V] in

theorem isPlanar_of_good {s ℓ : ℕ} (hℓ : ℓ + 1 < M.rper e0)
    (hA : ∀ t, 1 ≤ t → t ≤ ℓ → ¬ H.Adj x (M.rd e0 (s + t)).snd)
    (hB : ∀ t, ℓ + 1 ≤ t → t ≤ M.rper e0 → H.Adj x (M.rd e0 (s + t)).snd ∧
      (H.Adj y (M.rd e0 (s + t)).snd → t = ℓ + 1 ∨ t = M.rper e0)) : IsPlanar H := by
  classical
  obtain ⟨P, hP1, hP2⟩ :=
    exists_planeMap_split hxy M e0 he0 hℓ hA (fun t h1 h2 => (hB t h1 h2).1)
  set k := M.rper e0 with hk
  set ws := (M.rd e0 s).snd with hws
  set wl := (M.rd e0 (s + ℓ + 1)).snd with hwl
  have hrdfst : ∀ j, (M.rd e0 j).fst = x := fun j => by rw [M.rd_fst, he0]
  have hwy : ∀ j, (M.rd e0 j).snd ≠ y := rd_snd_ne_y M e0
  have hrds : M.rd e0 (s + k) = M.rd e0 s := M.rd_add_rper e0 s
  have hXs : H.Adj x ws := by
    have := (hB k (by omega) le_rfl).1
    rwa [hrds] at this
  have hXl : H.Adj x wl := by
    have := (hB (ℓ + 1) le_rfl (by omega)).1
    rwa [← add_assoc] at this
  have hsl : ws ≠ wl := by
    intro e
    refine M.rd_injOn e0 (i := s) (j := s + ℓ + 1) (by omega) (by omega) ?_
    exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (by rw [hrdfst, hrdfst]) e)
  have hwin : ∀ v, (contractGraph H x y).Adj x v →
      ∃ t, 1 ≤ t ∧ t ≤ k ∧ (M.rd e0 (s + t)).snd = v := by
    intro v hv
    obtain ⟨i, -, hi⟩ := M.exists_rd_eq e0 (d := ⟨(x, v), hv⟩) he0.symm
    obtain ⟨t, ht, ht'⟩ := M.exists_window e0 (s + 1) i
    refine ⟨t + 1, by omega, by omega, ?_⟩
    rw [← add_assoc, add_right_comm, ht', hi]
  have hkey : ∀ v, H.Adj y v → H.Adj x v → v = ws ∨ v = wl := by
    intro v hyv hxv
    have hv : (contractGraph H x y).Adj x v :=
      (contractGraph_adj_x hxy.ne).2 ⟨hxv.ne.symm, hyv.ne.symm, Or.inl hxv⟩
    obtain ⟨t, ht1, htk, rfl⟩ := hwin v hv
    by_cases htl : t ≤ ℓ
    · exact absurd hxv (hA t ht1 htl)
    · rcases (hB t (by omega) htk).2 hyv with h | h
      · right
        rw [h, ← add_assoc]
      · left
        rw [h, hrds]
  have hsplit : ∀ a b, H.Adj a b ↔ (splitGraph H x y).Adj a b ∨
      (H.Adj y ws ∧ ((a = y ∧ b = ws) ∨ (a = ws ∧ b = y))) ∨
      (H.Adj y wl ∧ ((a = y ∧ b = wl) ∨ (a = wl ∧ b = y))) := by
    intro a b
    constructor
    · intro h
      by_cases hs : (splitGraph H x y).Adj a b
      · exact Or.inl hs
      right
      rw [splitGraph_adj] at hs
      push Not at hs
      by_cases ha : a = y ∧ H.Adj x b
      · obtain ⟨rfl, hxb⟩ := ha
        rcases hkey b h hxb with rfl | rfl
        · exact Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩
      · have hb : b = y ∧ H.Adj x a := by
          by_contra hb
          exact hb (hs h (fun h1 h2 => ha ⟨h1, h2⟩))
        obtain ⟨rfl, hxa⟩ := hb
        rcases hkey a h.symm hxa with rfl | rfl
        · exact Or.inl ⟨h.symm, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨h.symm, Or.inr ⟨rfl, rfl⟩⟩
    · rintro (h | ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact h.1
      · exact h
      · exact h.symm
      · exact h
      · exact h.symm
  have sxy : (splitGraph H x y).Adj x y := ⟨hxy, fun h => hxy.ne h.1, fun h => H.irrefl h.2⟩
  have sxs : (splitGraph H x y).Adj x ws := ⟨hXs, fun h => hxy.ne h.1, fun h => hwy s h.1⟩
  have sxl : (splitGraph H x y).Adj x wl := ⟨hXl, fun h => hxy.ne h.1, fun h => hwy _ h.1⟩
  have nys : ¬ (splitGraph H x y).Adj y ws := fun h => h.2.1 ⟨rfl, hXs⟩
  have nyl : ¬ (splitGraph H x y).Adj y wl := fun h => h.2.1 ⟨rfl, hXl⟩
  by_cases Bs : H.Adj y ws <;> by_cases Bl : H.Adj y wl
  ·
    have hadj1 := addEdgeGraph_adj (G := splitGraph H x y) (hwy s).symm
    obtain ⟨N1, hN1⟩ := flank_first P hadj1 nys sxy sxs hP1 hP2
    refine flank_last N1 (G' := H) (fun a b => ?_) ?_ (Or.inl sxy) (Or.inl sxl) hN1
    · rw [hsplit, hadj1]
      simp only [Bs, Bl, true_and]
      tauto
    · rw [hadj1]
      rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact nyl h
      · exact hsl h.symm
      · exact hwy s h.symm
  · obtain ⟨N1, -⟩ := flank_first P (G' := H) (fun a b => by
      rw [hsplit]; simp only [Bs, Bl, true_and, false_and, or_false]) nys sxy sxs hP1 hP2
    exact ⟨N1⟩
  · exact flank_last P (G' := H) (fun a b => by
      rw [hsplit]; simp only [Bs, Bl, true_and, false_and, false_or]) nyl sxy sxl hP2
  · exact isPlanar_congr (fun a b => by
      rw [hsplit]; simp only [Bs, Bl, false_and, or_false]) ⟨P⟩

end Good

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Contractible.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def IsSide (G : SimpleGraph V) (S Z R : Finset V) : Prop :=
  R ⊆ S ∧ Disjoint R Z ∧ R.Nonempty ∧ (S \ (R ∪ Z)).Nonempty ∧
    ∀ p ∈ R, ∀ q ∈ S, q ∉ R → q ∉ Z → ¬ G.Adj p q

theorem IsSide.compl {S Z R : Finset V} (h : IsSide G S Z R) :
    IsSide G S Z (S \ (R ∪ Z)) := by
  obtain ⟨hRS, hRZ, hRne, hcne, hcr⟩ := h
  refine ⟨Finset.sdiff_subset, ?_, hcne, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha haZ
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at ha
    exact ha.2.2 haZ
  · obtain ⟨r, hr⟩ := hRne
    refine ⟨r, Finset.mem_sdiff.2 ⟨hRS hr, ?_⟩⟩
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_sdiff.1 h).2 (Finset.mem_union_left _ hr)
    · exact Finset.disjoint_left.1 hRZ hr h
  · intro p hp q hq hqc hqZ hpq
    obtain ⟨hpS, hpRZ⟩ := Finset.mem_sdiff.1 hp
    have hpR : p ∉ R := fun h => hpRZ (Finset.mem_union_left _ h)
    have hpZ : p ∉ Z := fun h => hpRZ (Finset.mem_union_right _ h)
    have hqR : q ∈ R := by
      by_contra hqR
      exact hqc (Finset.mem_sdiff.2 ⟨hq, fun h => (Finset.mem_union.1 h).elim hqR hqZ⟩)
    exact hcr q hqR p hpS hpR hpZ hpq.symm

theorem IsSide.false {S Z R : Finset V} (h : IsSide G S Z R) (hsep : NoSmallSep G S)
    (hZS : Z ⊆ S) (hZ : Z.card ≤ 2) : False := by
  obtain ⟨hRS, hRZ, ⟨r, hr⟩, ⟨q, hq⟩, hcr⟩ := h
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hq
  have hcov : (R ∪ Z) ∪ (S \ R) = S := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, -⟩)
      · exact hRS h
      · exact hZS h
      · exact h
    · intro ha
      by_cases haR : a ∈ R
      · exact Or.inl (Or.inl haR)
      · exact Or.inr ⟨ha, haR⟩
  have hint : (R ∪ Z) ∩ (S \ R) ⊆ Z := by
    intro a ha
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at ha
    rcases ha.1 with h | h
    · exact absurd h ha.2.2
    · exact h
  rcases hsep (R ∪ Z) (S \ R) hcov ((Finset.card_le_card hint).trans hZ) (by
      intro u hu huB v hv hvA huv
      simp only [Finset.mem_union, Finset.mem_sdiff, not_and, not_not, not_or] at hu huB hv hvA
      have huR : u ∈ R := by
        rcases hu with h | h
        · exact h
        · exact huB (hZS h)
      exact hcr u huR v hv.1 hv.2 hvA.2 huv) with h | h
  · have := h (Finset.mem_union_left _ hr)
    exact (Finset.mem_sdiff.1 this).2 hr
  · have := h (Finset.mem_sdiff.2 ⟨hq.1, hq.2.1⟩)
    rcases Finset.mem_union.1 this with h' | h'
    · exact hq.2.1 h'
    · exact hq.2.2 h'

def TripleSep (G : SimpleGraph V) (S : Finset V) (x y w : V) (P : Finset V) : Prop :=
  G.Adj x y ∧ w ≠ x ∧ w ≠ y ∧ x ∈ S ∧ y ∈ S ∧ w ∈ S ∧ IsSide G S {x, y, w} P

theorem false_of_contract_sep_of_mem {S A B : Finset V} {x y : V}
    (hsep : NoSmallSep G S) (hxy : G.Adj x y)
    (hcov : A ∪ B = S.erase y) (hcard : (A ∩ B).card ≤ 2)
    (hcross : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ (contractGraph G x y).Adj u v)
    (hBA : ¬ B ⊆ A) (hxA : x ∈ A) (hxB : x ∉ B) : False := by
  have hAS : ∀ a ∈ A, a ∈ S ∧ a ≠ y := fun a ha => by
    have : a ∈ S.erase y := hcov ▸ Finset.mem_union_left _ ha
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hBS : ∀ b ∈ B, b ∈ S ∧ b ≠ y := fun b hb => by
    have : b ∈ S.erase y := hcov ▸ Finset.mem_union_right _ hb
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hside : IsSide G S (A ∩ B) (B \ A) := by
    refine ⟨fun b hb => (hBS b (Finset.mem_sdiff.1 hb).1).1, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha ha'
      exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_inter.1 ha').1
    · obtain ⟨b, hb, hbA⟩ := Finset.not_subset.1 hBA
      exact ⟨b, Finset.mem_sdiff.2 ⟨hb, hbA⟩⟩
    · refine ⟨x, Finset.mem_sdiff.2 ⟨(hAS x hxA).1, ?_⟩⟩
      intro h
      rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxA
      · exact hxB (Finset.mem_inter.1 h).2
    · intro p hp q hq hqR hqZ hpq
      obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.1 hp
      have hpy : p ≠ y := (hBS p hpB).2
      have hpx : p ≠ x := fun h => hpA (h ▸ hxA)
      by_cases hqy : q = y
      · subst hqy
        exact hcross x hxA hxB p hpB hpA
          ((contractGraph_adj_x hxy.ne).2 ⟨hpx, hpy, Or.inr hpq.symm⟩)
      · have hq' : q ∈ A ∪ B := hcov ▸ Finset.mem_erase.2 ⟨hqy, hq⟩
        have hqA : q ∈ A := by
          rcases Finset.mem_union.1 hq' with h | h
          · exact h
          · exact absurd (Finset.mem_sdiff.2 ⟨h, fun h' => hqZ (Finset.mem_inter.2 ⟨h', h⟩)⟩)
              hqR
        have hqB : q ∉ B := fun h => hqZ (Finset.mem_inter.2 ⟨hqA, h⟩)
        by_cases hqx : q = x
        · subst hqx
          exact hcross q hqA hqB p hpB hpA
            ((contractGraph_adj_x hxy.ne).2 ⟨hpx, hpy, Or.inl hpq.symm⟩)
        · exact hcross q hqA hqB p hpB hpA
            ((contractGraph_adj_of_ne hqx hpx hqy hpy).2 hpq.symm)
  refine hside.false hsep ?_ hcard
  intro a ha
  exact (hAS a (Finset.mem_inter.1 ha).1).1

theorem exists_tripleSep_of_not_noSmallSep {S : Finset V} {x y : V}
    (hS : ∀ u v, G.Adj u v → u ∈ S) (hsep : NoSmallSep G S) (hxy : G.Adj x y)
    (hn : ¬ NoSmallSep (contractGraph G x y) (S.erase y)) :
    ∃ w P, TripleSep G S x y w P := by
  unfold NoSmallSep at hn
  push Not at hn
  obtain ⟨A, B, hcov, hcard, hcross, hAB, hBA⟩ := hn
  have hxS : x ∈ S.erase y := Finset.mem_erase.2 ⟨hxy.ne, hS x y hxy⟩
  rw [← hcov] at hxS
  have hAS : ∀ a ∈ A, a ∈ S ∧ a ≠ y := fun a ha => by
    have : a ∈ S.erase y := hcov ▸ Finset.mem_union_left _ ha
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hBS : ∀ b ∈ B, b ∈ S ∧ b ≠ y := fun b hb => by
    have : b ∈ S.erase y := hcov ▸ Finset.mem_union_right _ hb
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  by_cases hxB : x ∈ B
  · by_cases hxA : x ∈ A
    ·
      have hxI : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hxA, hxB⟩
      by_cases hc1 : (A ∩ B).card ≤ 1
      · exfalso
        have hside : IsSide G S (insert y (A ∩ B)) (B \ A) := by
          refine ⟨fun b hb => (hBS b (Finset.mem_sdiff.1 hb).1).1, ?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_left]
            intro a ha ha'
            rcases Finset.mem_insert.1 ha' with h | h
            · exact (hBS a (Finset.mem_sdiff.1 ha).1).2 h
            · exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_inter.1 h).1
          · obtain ⟨b, hb, hbA⟩ := Finset.not_subset.1 hBA
            exact ⟨b, Finset.mem_sdiff.2 ⟨hb, hbA⟩⟩
          · obtain ⟨a, ha, haB⟩ := Finset.not_subset.1 hAB
            refine ⟨a, Finset.mem_sdiff.2 ⟨(hAS a ha).1, ?_⟩⟩
            intro h
            rcases Finset.mem_union.1 h with h | h
            · exact (Finset.mem_sdiff.1 h).2 ha
            · rcases Finset.mem_insert.1 h with h | h
              · exact (hAS a ha).2 h
              · exact haB (Finset.mem_inter.1 h).2
          · intro p hp q hq hqR hqZ hpq
            obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.1 hp
            have hqy : q ≠ y := fun h => hqZ (Finset.mem_insert.2 (Or.inl h))
            have hq' : q ∈ A ∪ B := hcov ▸ Finset.mem_erase.2 ⟨hqy, hq⟩
            have hqI : q ∉ A ∩ B := fun h => hqZ (Finset.mem_insert_of_mem h)
            have hqA : q ∈ A := by
              rcases Finset.mem_union.1 hq' with h | h
              · exact h
              · exact absurd (Finset.mem_sdiff.2 ⟨h, fun h' => hqI (Finset.mem_inter.2 ⟨h', h⟩)⟩)
                  hqR
            have hqB : q ∉ B := fun h => hqI (Finset.mem_inter.2 ⟨hqA, h⟩)
            have hqx : q ≠ x := fun h => hqB (h ▸ hxB)
            have hpx : p ≠ x := fun h => hpA (h ▸ hxA)
            exact hcross q hqA hqB p hpB hpA
              ((contractGraph_adj_of_ne hqx hpx hqy (hBS p hpB).2).2 hpq.symm)
        refine hside.false hsep ?_ ?_
        · intro a ha
          rcases Finset.mem_insert.1 ha with h | h
          · exact h ▸ hS y x hxy.symm
          · exact (hAS a (Finset.mem_inter.1 h).1).1
        · exact (Finset.card_insert_le _ _).trans (by omega)
      · have hc2 : (A ∩ B).card = 2 := by omega
        obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc2
        obtain ⟨w, hw, hwx⟩ : ∃ w, A ∩ B = {x, w} ∧ w ≠ x := by
          rw [he] at hxI
          rcases Finset.mem_insert.1 hxI with h | h
          · exact ⟨b, by rw [he, h], fun e => hab (h.symm.trans e.symm)⟩
          · rw [Finset.mem_singleton] at h
            exact ⟨a, by rw [he, h, Finset.pair_comm], fun e => hab (e.trans h)⟩
        have hwI : w ∈ A ∩ B := by rw [hw]; simp
        have hwB := (Finset.mem_inter.1 hwI).2
        have hwA := (Finset.mem_inter.1 hwI).1
        refine ⟨w, B \ A, hxy, hwx, (hBS w hwB).2, (hAS x hxA).1, hS y x hxy.symm,
          (hBS w hwB).1, fun b hb => (hBS b (Finset.mem_sdiff.1 hb).1).1, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro c hc hc'
          obtain ⟨hcB, hcA⟩ := Finset.mem_sdiff.1 hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
          rcases hc' with h | h | h
          · exact hcA (h ▸ hxA)
          · exact (hBS c hcB).2 h
          · exact hcA (h ▸ hwA)
        · obtain ⟨b, hb, hbA⟩ := Finset.not_subset.1 hBA
          exact ⟨b, Finset.mem_sdiff.2 ⟨hb, hbA⟩⟩
        · obtain ⟨c, hc, hcB⟩ := Finset.not_subset.1 hAB
          refine ⟨c, ?_⟩
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, not_or, not_and]
          exact ⟨(hAS c hc).1, fun h => absurd h hcB, fun h => hcB (h ▸ hxB), (hAS c hc).2,
            fun h => hcB (h ▸ hwB)⟩
        · intro p hp q hq hqR hqZ hpq
          obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.1 hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqZ
          obtain ⟨hqx, hqy, hqw⟩ := hqZ
          have hq' : q ∈ A ∪ B := hcov ▸ Finset.mem_erase.2 ⟨hqy, hq⟩
          have hqI : q ∉ A ∩ B := by rw [hw]; simp [hqx, hqw]
          have hqA : q ∈ A := by
            rcases Finset.mem_union.1 hq' with h | h
            · exact h
            · exact absurd (Finset.mem_sdiff.2 ⟨h, fun h' => hqI (Finset.mem_inter.2 ⟨h', h⟩)⟩)
                hqR
          have hqB : q ∉ B := fun h => hqI (Finset.mem_inter.2 ⟨hqA, h⟩)
          have hpx : p ≠ x := fun h => hpA (h ▸ hxA)
          exact hcross q hqA hqB p hpB hpA
            ((contractGraph_adj_of_ne hqx hpx hqy (hBS p hpB).2).2 hpq.symm)
    · exfalso
      have hcov' : B ∪ A = S.erase y := by rw [Finset.union_comm]; exact hcov
      have hcard' : (B ∩ A).card ≤ 2 := by rw [Finset.inter_comm]; exact hcard
      exact false_of_contract_sep_of_mem hsep hxy hcov' hcard'
        (fun u hu huA v hv hvB huv => hcross v hv hvB u hu huA huv.symm) hAB hxB hxA
  · exfalso
    have hxA : x ∈ A := (Finset.mem_union.1 hxS).resolve_right hxB
    exact false_of_contract_sep_of_mem hsep hxy hcov hcard hcross hBA hxA hxB

theorem exists_adj_of_noSmallSep {S : Finset V} (hsep : NoSmallSep G S) (h2 : 2 ≤ S.card)
    {v : V} (hv : v ∈ S) : ∃ u, G.Adj v u := by
  by_contra hn
  push Not at hn
  have hside : IsSide G S ∅ {v} := by
    refine ⟨Finset.singleton_subset_iff.2 hv, Finset.disjoint_empty_right _,
      Finset.singleton_nonempty v, ?_, ?_⟩
    · obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne h2 v
      exact ⟨a, by simp [ha, hav]⟩
    · intro p hp q _ _ _ hpq
      rw [Finset.mem_singleton] at hp
      exact hn q (hp ▸ hpq)
  exact hside.false hsep (Finset.empty_subset _) (by simp)

theorem exists_contractible_edge_of_noSmallSep {S : Finset V} (hS : ∀ u v, G.Adj u v → u ∈ S)
    (hsep : NoSmallSep G S) (h2 : 2 ≤ S.card) :
    ∃ x y, G.Adj x y ∧ NoSmallSep (contractGraph G x y) (S.erase y) := by
  classical
  by_contra hall
  push Not at hall
  have hex : ∃ n, ∃ x y w P, TripleSep G S x y w P ∧ P.card = n := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨u, hvu⟩ := exists_adj_of_noSmallSep hsep h2 hv
    obtain ⟨w, P, hT⟩ := exists_tripleSep_of_not_noSmallSep hS hsep hvu (hall v u hvu)
    exact ⟨_, v, u, w, P, hT, rfl⟩
  obtain ⟨x, y, w, P, hT, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ x' y' w' P', TripleSep G S x' y' w' P' → Nat.find hex ≤ P'.card :=
    fun x' y' w' P' h => Nat.find_min' hex ⟨x', y', w', P', h, rfl⟩
  obtain ⟨hxy, hwx, hwy, hxS, hyS, hwS, hPS, hPZ, hPne, hPc, hPcr⟩ := hT
  have hxP : x ∉ P := fun h => Finset.disjoint_left.1 hPZ h (by simp)
  have hyP : y ∉ P := fun h => Finset.disjoint_left.1 hPZ h (by simp)
  have hwP : w ∉ P := fun h => Finset.disjoint_left.1 hPZ h (by simp)

  obtain ⟨v, hvP, hwv⟩ : ∃ v ∈ P, G.Adj w v := by
    by_contra hnv
    push Not at hnv
    have hside : IsSide G S {x, y} P := by
      refine ⟨hPS, ?_, hPne, ⟨w, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]
        intro a ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl
        · exact hxP ha
        · exact hyP ha
      · simp [hwS, hwP, hwx, hwy]
      · intro p hp q hq hqP hqZ hpq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqZ
        by_cases hqw : q = w
        · exact hnv p hp (hqw ▸ hpq.symm)
        · exact hPcr p hp q hq hqP (by simp [hqZ.1, hqZ.2, hqw]) hpq
    refine hside.false hsep ?_ (Finset.card_le_two)
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hxS
    · exact hyS
  have hvS : v ∈ S := hPS hvP
  have hvx : v ≠ x := fun h => hxP (h ▸ hvP)
  have hvy : v ≠ y := fun h => hyP (h ▸ hvP)

  obtain ⟨u, P₂, hT₂⟩ := exists_tripleSep_of_not_noSmallSep hS hsep hwv (hall w v hwv)
  obtain ⟨-, huw, huv, -, -, huS, hside₂⟩ := hT₂

  obtain ⟨R, hR, hxR, hyR⟩ : ∃ R, IsSide G S {w, v, u} R ∧ x ∉ R ∧ y ∉ R := by
    by_cases hP₂ : x ∈ P₂ ∨ y ∈ P₂
    · refine ⟨_, hside₂.compl, ?_, ?_⟩
      · intro hxR
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hxR
        rcases hP₂ with h | h
        · exact hxR.2.1 h
        · exact hside₂.2.2.2.2 y h x hxS hxR.2.1 hxR.2.2 hxy.symm
      · intro hyR
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hyR
        rcases hP₂ with h | h
        · exact hside₂.2.2.2.2 x h y hyS hyR.2.1 hyR.2.2 hxy
        · exact hyR.2.1 h
    · push Not at hP₂
      exact ⟨P₂, hside₂, hP₂.1, hP₂.2⟩
  obtain ⟨hRS, hRZ, ⟨t, ht⟩, -, hRcr⟩ := hR

  set D := reachIn G R t with hD
  have hDR : D ⊆ R := reachIn_sub R t
  have hDZ : ∀ d ∈ D, d ≠ w ∧ d ≠ v ∧ d ≠ u := by
    intro d hd
    have := Finset.disjoint_left.1 hRZ (hDR hd)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hDcr : ∀ p ∈ D, ∀ q ∈ S, q ∉ D → q ≠ w → q ≠ v → q ≠ u → ¬ G.Adj p q := by
    intro p hp q hq hqD hqw hqv hqu hpq
    by_cases hqR : q ∈ R
    · exact hqD (reachIn_closed hp hqR hpq)
    · exact hRcr p (hDR hp) q hq hqR (by simp [hqw, hqv, hqu]) hpq

  obtain ⟨t', ht'D, hvt'⟩ : ∃ t' ∈ D, G.Adj v t' := by
    by_contra hnv
    push Not at hnv
    have hside : IsSide G S {w, u} D := by
      refine ⟨hDR.trans hRS, ?_, ⟨t, mem_reachIn_self ht⟩, ⟨v, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]
        intro a ha ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl
        · exact (hDZ a ha).1 rfl
        · exact (hDZ a ha).2.2 rfl
      · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        exact ⟨hvS, fun h => (hDZ v h).2.1 rfl, hwv.ne.symm, Ne.symm huv⟩
      · intro p hp q hq hqD hqZ hpq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqZ
        by_cases hqv : q = v
        · exact hnv p hp (hqv ▸ hpq.symm)
        · exact hDcr p hp q hq hqD hqZ.1 hqv hqZ.2 hpq
    refine hside.false hsep ?_ (Finset.card_le_two)
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hwS
    · exact huS

  have hDok : ∀ d ∈ D, d ∈ S ∧ d ≠ x ∧ d ≠ y ∧ d ≠ w := fun d hd =>
    ⟨hRS (hDR hd), fun h => hxR (h ▸ hDR hd), fun h => hyR (h ▸ hDR hd), (hDZ d hd).1⟩
  have step : ∀ a b, a ∈ P → b ∈ D → G.Adj a b → b ∈ P := by
    intro a b ha hb hab
    by_contra hbP
    obtain ⟨hbS, hbx, hby, hbw⟩ := hDok b hb
    exact hPcr a ha b hbS hbP (by simp [hbx, hby, hbw]) hab
  have ht'P : t' ∈ P := step v t' hvP ht'D hvt'
  have hDP : D ⊆ P := by
    intro d hd
    have hr := (reachIn_conn (G := G) ht).2 t' ht'D d hd
    induction hr with
    | refl => exact ht'P
    | @tail b c _ hbc ih =>
      exact step b c (ih (by exact_mod_cast hbc.2.1)) (by exact_mod_cast hbc.2.2) hbc.1
  have hvD : v ∉ D := fun h => (hDZ v h).2.1 rfl
  have hlt : D.card < P.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hDP, fun h => hvD (h ▸ hvP)⟩)

  have hT' : TripleSep G S w v u D := by
    refine ⟨hwv, huw, huv, hwS, hvS, huS, hDR.trans hRS, ?_, ⟨t, mem_reachIn_self ht⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      obtain ⟨h1, h2, h3⟩ := hDZ a ha
      rcases ha' with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · by_cases hxu : x = u
      · refine ⟨y, ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        exact ⟨hyS, fun h => hyR (hDR h), Ne.symm hwy, Ne.symm hvy,
          fun h => hxy.ne (hxu.trans h.symm)⟩
      · refine ⟨x, ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        exact ⟨hxS, fun h => hxR (hDR h), Ne.symm hwx, Ne.symm hvx, hxu⟩
    · intro p hp q hq hqD hqZ hpq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqZ
      exact hDcr p hp q hq hqD hqZ.1 hqZ.2.1 hqZ.2.2 hpq
  have := hmin w v u D hT'
  omega

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/CyclicWord.lean
section

namespace LeanPool.K5MinorFreeChoosability

theorem periodic_add_mul {P : ℕ → Prop} {k : ℕ} (hP : ∀ i, P (i + k) ↔ P i) (i m : ℕ) :
    P (i + k * m) ↔ P i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, hP, ih]

theorem cyclic_trichotomy (k : ℕ) (px py : ℕ → Prop)
    (hper : ∀ i, (px (i + k) ↔ px i) ∧ (py (i + k) ↔ py i)) (hcov : ∀ i, px i ∨ py i)
    (h2 : ∀ s, ∃ t, 1 ≤ t ∧ t < k ∧ px (s + t)) :
    (∃ a b c, a < b ∧ b < c ∧ c < a + k ∧ (px a ∧ py a) ∧ (px b ∧ py b) ∧ (px c ∧ py c)) ∨
    (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < a + k ∧ py a ∧ px b ∧ py c ∧ px d) ∨
    (∃ s ℓ, ℓ + 1 < k ∧ (∀ t, 1 ≤ t → t ≤ ℓ → py (s + t) ∧ ¬ px (s + t)) ∧
      (∀ t, ℓ + 1 ≤ t → t ≤ k → px (s + t) ∧ (py (s + t) → t = ℓ + 1 ∨ t = k))) := by
  classical
  have hk : 2 ≤ k := by
    obtain ⟨t, h1, h2, -⟩ := h2 0
    omega
  have hpx : ∀ i, px (i + k) ↔ px i := fun i => (hper i).1
  have hpy : ∀ i, py (i + k) ↔ py i := fun i => (hper i).2
  by_cases hA : ∃ s, px s ∧ ¬ px (s + 1)
  ·
    obtain ⟨s, hs, hs1⟩ := hA
    have hexℓ : ∃ ℓ, px (s + 1 + ℓ) := ⟨k - 1, by
      rw [show s + 1 + (k - 1) = s + k by omega, hpx]; exact hs⟩
    set ℓ := Nat.find hexℓ with hℓ
    have hℓspec : px (s + 1 + ℓ) := Nat.find_spec hexℓ
    have hℓmin : ∀ t, t < ℓ → ¬ px (s + 1 + t) := fun t ht => Nat.find_min hexℓ ht
    have hℓpos : 1 ≤ ℓ := by
      by_contra h
      have : ℓ = 0 := by omega
      rw [this, add_zero] at hℓspec
      exact hs1 hℓspec
    have hℓk : ℓ + 1 ≤ k := by
      by_contra h
      exact hℓmin (k - 1) (by omega) (by
        rw [show s + 1 + (k - 1) = s + k by omega, hpx]; exact hs)
    have hrun : ∀ t, 1 ≤ t → t ≤ ℓ → py (s + t) ∧ ¬ px (s + t) := by
      intro t ht1 htℓ
      have hn : ¬ px (s + t) := by
        have := hℓmin (t - 1) (by omega)
        rwa [show s + 1 + (t - 1) = s + t by omega] at this
      exact ⟨(hcov _).resolve_left hn, hn⟩
    have hlt : ℓ + 1 < k := by
      by_contra h
      have hℓk' : ℓ + 1 = k := by omega
      obtain ⟨t, ht1, htk, ht⟩ := h2 s
      exact (hrun t ht1 (by omega)).2 ht
    have hflank : px (s + (ℓ + 1)) := by rwa [show s + (ℓ + 1) = s + 1 + ℓ by omega]
    have hlast : px (s + k) := by rw [hpx]; exact hs
    by_cases hbad : ∃ t, ℓ + 1 < t ∧ t < k ∧ py (s + t)
    · obtain ⟨t, ht1, ht2, ht⟩ := hbad
      right; left
      exact ⟨s + 1, s + (ℓ + 1), s + t, s + k, by omega, by omega, by omega, by omega,
        (hrun 1 le_rfl hℓpos).1, hflank, ht, hlast⟩
    · push Not at hbad
      right; right
      refine ⟨s, ℓ, hlt, hrun, fun t ht1 ht2 => ⟨?_, fun hy => ?_⟩⟩
      · rcases Nat.eq_or_lt_of_le ht1 with h | h
        · rw [← h]; exact hflank
        rcases Nat.eq_or_lt_of_le ht2 with h' | h'
        · rw [h']; exact hlast
        exact (hcov _).resolve_right (hbad t h h')
      · by_contra hne
        push Not at hne
        exact hbad t (by omega) (by omega) hy
  ·
    push Not at hA
    obtain ⟨t0, -, -, ht0⟩ := h2 0
    have hfwd : ∀ n, px (t0 + n) := by
      intro n
      induction n with
      | zero => simpa using ht0
      | succ n ih => exact hA _ ih
    have hall : ∀ i, px i := by
      intro i
      have := hfwd (i + k * t0 - t0)
      rw [show t0 + (i + k * t0 - t0) = i + k * t0 by
        have : t0 ≤ k * t0 := Nat.le_mul_of_pos_left t0 (by omega)
        omega] at this
      exact (periodic_add_mul hpx i t0).1 this
    by_cases hY : ∃ b, py b
    · obtain ⟨b, hb⟩ := hY
      by_cases hW : ∃ j, 1 ≤ j ∧ j < k ∧ py (b + j)
      · set j₁ := Nat.find hW with hj₁
        obtain ⟨hj1, hjk, hjy⟩ := Nat.find_spec hW
        have hjmin : ∀ j, j < j₁ → ¬ (1 ≤ j ∧ j < k ∧ py (b + j)) := fun j hj =>
          Nat.find_min hW hj
        by_cases h3 : ∃ j, j₁ < j ∧ j < k ∧ py (b + j)
        · obtain ⟨j, hj1', hjk', hjy'⟩ := h3
          left
          exact ⟨b, b + j₁, b + j, by omega, by omega, by omega, ⟨hall _, hb⟩, ⟨hall _, hjy⟩,
            ⟨hall _, hjy'⟩⟩
        · push Not at h3
          have honly : ∀ j, 1 ≤ j → j < k → py (b + j) → j = j₁ := by
            intro j hj1' hjk' hjy'
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · exact hjmin j h ⟨hj1', hjk', hjy'⟩
            · exact h3 j h hjk' hjy'
          by_cases hj₁1 : j₁ = 1
          · right; right
            refine ⟨b, 0, by omega, fun t ht1 ht2 => by omega, fun t ht1 ht2 => ⟨hall _, ?_⟩⟩
            intro hy
            rcases Nat.eq_or_lt_of_le ht2 with h | h
            · exact Or.inr h
            · exact Or.inl (by have := honly t ht1 h hy; omega)
          · by_cases hj₁k : j₁ = k - 1
            · right; right
              refine ⟨b + j₁, 0, by omega, fun t ht1 ht2 => by omega,
                fun t ht1 ht2 => ⟨hall _, ?_⟩⟩
              intro hy
              rcases Nat.eq_or_lt_of_le ht2 with h | h
              · exact Or.inr h
              · rcases Nat.eq_or_lt_of_le ht1 with h' | h'
                · exact Or.inl h'.symm
                · exfalso
                  have e : b + j₁ + t = b + (t - 1) + k := by omega
                  rw [e, hpy] at hy
                  have := honly (t - 1) (by omega) (by omega) hy
                  omega
            · right; left
              exact ⟨b, b + 1, b + j₁, b + j₁ + 1, by omega, by omega, by omega, by omega, hb,
                hall _, hjy, hall _⟩
      · push Not at hW
        right; right
        refine ⟨b, 0, by omega, fun t ht1 ht2 => by omega, fun t ht1 ht2 => ⟨hall _, ?_⟩⟩
        intro hy
        rcases Nat.eq_or_lt_of_le ht2 with h | h
        · exact Or.inr h
        · exact absurd hy (hW t ht1 h)
    · push Not at hY
      right; right
      exact ⟨0, 0, by omega, fun t ht1 ht2 => by omega,
        fun t _ _ => ⟨hall _, fun hy => absurd hy (hY _)⟩⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/PrimeLeafAttack.lean
section

namespace LeanPool.K5MinorFreeChoosability

theorem NoSmallSep.connSet_sdiff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S Z : Finset V} (h : NoSmallSep G S) (hZS : Z ⊆ S) (hZ : Z.card ≤ 2)
    (hne : (S \ Z).Nonempty) : ConnSet G ↑(S \ Z) := by
  classical
  refine ⟨hne, ?_⟩
  intro x hx y hy
  let W := S \ Z
  let C := reachIn G W x
  let A := C ∪ Z
  let B := (W \ C) ∪ Z
  have hCW : C ⊆ W := reachIn_sub W x
  have hxC : x ∈ C := mem_reachIn_self hx
  have hxZ : x ∉ Z := (Finset.mem_sdiff.1 hx).2
  have hcover : A ∪ B = S := by
    ext v
    simp only [A, B, W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hvC | hvZ) | (⟨⟨hvS, _⟩, _⟩ | hvZ))
      · exact (Finset.mem_sdiff.1 (hCW hvC)).1
      · exact hZS hvZ
      · exact hvS
      · exact hZS hvZ
    · intro hvS
      by_cases hvZ : v ∈ Z
      · exact Or.inl (Or.inr hvZ)
      · by_cases hvC : v ∈ C
        · exact Or.inl (Or.inl hvC)
        · exact Or.inr (Or.inl ⟨⟨hvS, hvZ⟩, hvC⟩)
  have hinter : A ∩ B ⊆ Z := by
    intro v hv
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.1 hv
    by_contra hvZ
    have hvC := (Finset.mem_union.1 hvA).resolve_right hvZ
    have hvNC := (Finset.mem_sdiff.1 ((Finset.mem_union.1 hvB).resolve_right hvZ)).2
    exact hvNC hvC
  have hcross : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ G.Adj u v := by
    intro u hu huB v hv hvA huv
    have huZ : u ∉ Z := fun huZ => huB (Finset.mem_union_right _ huZ)
    have hvZ : v ∉ Z := fun hvZ => hvA (Finset.mem_union_right _ hvZ)
    have huC := (Finset.mem_union.1 hu).resolve_right huZ
    have hvWC := (Finset.mem_union.1 hv).resolve_right hvZ
    have hvC := reachIn_closed huC (Finset.mem_sdiff.1 hvWC).1 huv
    exact (Finset.mem_sdiff.1 hvWC).2 hvC
  rcases h A B hcover ((Finset.card_le_card hinter).trans hZ) hcross with hAB | hBA
  · have hxB := hAB (Finset.mem_union_left _ hxC)
    rcases Finset.mem_union.1 hxB with hxWC | hxZ'
    · exact ((Finset.mem_sdiff.1 hxWC).2 hxC).elim
    · exact (hxZ hxZ').elim
  · have hyC : y ∈ C := by
      by_contra hyC
      have hyB : y ∈ B := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hy, hyC⟩)
      rcases Finset.mem_union.1 (hBA hyB) with hyC' | hyZ
      · exact hyC hyC'
      · exact (Finset.mem_sdiff.1 hy).2 hyZ
    exact (mem_reachIn.1 hyC).2

theorem noSmallSep_of_connSet_sdiff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V}
    (h : ∀ Z : Finset V, Z ⊆ S → Z.card ≤ 2 →
      (S \ Z).Nonempty → ConnSet G ↑(S \ Z)) : NoSmallSep G S := by
  classical
  intro A B hcover hcard hcross
  by_contra hn
  have hAB : ¬ A ⊆ B := fun hab => hn (Or.inl hab)
  have hBA : ¬ B ⊆ A := fun hba => hn (Or.inr hba)
  obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.1 hAB
  obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.1 hBA
  have hZS : A ∩ B ⊆ S := by
    intro z hz
    rw [← hcover]
    exact Finset.mem_union_left _ (Finset.mem_inter.1 hz).1
  have hxW : x ∈ S \ (A ∩ B) := by
    rw [← hcover]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hxA,
      fun hx => hxB (Finset.mem_inter.1 hx).2⟩
  have hyW : y ∈ S \ (A ∩ B) := by
    rw [← hcover]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hyB,
      fun hy => hyA (Finset.mem_inter.1 hy).1⟩
  have hxy := (h (A ∩ B) hZS hcard ⟨x, hxW⟩).2 x hxW y hyW
  obtain ⟨u, v, _, huW, huA, hvW, hvA, huv⟩ :=
    hxy.exit (P := (↑A : Set V)) hxA hyA
  have huB : u ∉ B := by
    intro huB
    exact (Finset.mem_sdiff.1 huW).2 (Finset.mem_inter.2 ⟨huA, huB⟩)
  have hvB : v ∈ B := by
    have hvS := (Finset.mem_sdiff.1 hvW).1
    rw [← hcover] at hvS
    exact (Finset.mem_union.1 hvS).resolve_left hvA
  exact hcross u huA huB v hvB hvA huv

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Decomposition.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*}

variable [DecidableEq V] in

inductive K33Decomp (H : SimpleGraph V) : Finset V → Prop
  | small {S : Finset V} : S.card ≤ 5 → K33MinorFree (restrict H ↑S) → K33Decomp H S
  | prime {S : Finset V} : K5MinorFree (restrict H ↑S) → K33MinorFree (restrict H ↑S) →
      NoSmallSep (restrict H ↑S) S → K33Decomp H S
  | glue {A B : Finset V} : ¬ A ⊆ B → ¬ B ⊆ A → (A ∩ B).card ≤ 2 →
      (∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → H.Adj u v) →
      (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) →
      K33Decomp H A → K33Decomp H B → K33Decomp H (A ∪ B)

theorem restrict_congr {H₁ H₂ : SimpleGraph V} {S : Finset V}
    (h : ∀ u ∈ S, ∀ v ∈ S, H₁.Adj u v ↔ H₂.Adj u v) :
    restrict H₁ ↑S = restrict H₂ ↑S := by
  ext u v
  simp only [restrict_adj, Finset.mem_coe]
  constructor
  · rintro ⟨huv, hu, hv⟩; exact ⟨(h u hu v hv).1 huv, hu, hv⟩
  · rintro ⟨huv, hu, hv⟩; exact ⟨(h u hu v hv).2 huv, hu, hv⟩

variable [DecidableEq V] in

theorem K33Decomp.congr {H₁ H₂ : SimpleGraph V} {S : Finset V} (hd : K33Decomp H₁ S)
    (h : ∀ u ∈ S, ∀ v ∈ S, H₁.Adj u v ↔ H₂.Adj u v) : K33Decomp H₂ S := by
  induction hd with
  | small hc hk => exact K33Decomp.small hc (by rwa [← restrict_congr h])
  | prime h5 h33 hs =>
    exact K33Decomp.prime (by rwa [← restrict_congr h]) (by rwa [← restrict_congr h])
      (by rwa [← restrict_congr h])
  | @glue A B hAB hBA hc hcl hnc _ _ ihA ihB =>
    have hA : ∀ u ∈ A, u ∈ A ∪ B := fun u hu => Finset.mem_union_left _ hu
    have hB : ∀ u ∈ B, u ∈ A ∪ B := fun u hu => Finset.mem_union_right _ hu
    refine K33Decomp.glue hAB hBA hc (fun u hu v hv huv => ?_) (fun u hu huB v hv hvA => ?_)
      (ihA fun u hu v hv => h u (hA u hu) v (hA v hv))
      (ihB fun u hu v hv => h u (hB u hu) v (hB v hv))
    · exact (h u (hA u (Finset.mem_inter.1 hu).1) v (hA v (Finset.mem_inter.1 hv).1)).1
        (hcl u hu v hv huv)
    · rw [← h u (hA u hu) v (hB v hv)]
      exact hnc u hu huB v hv hvA

theorem restrict_eq_self {H : SimpleGraph V} {S : Finset V} (hS : ∀ u v, H.Adj u v → u ∈ S) :
    restrict H ↑S = H := by
  ext u v
  simp only [restrict_adj, Finset.mem_coe]
  exact ⟨fun h => h.1, fun h => ⟨h, hS u v h, hS v u h.symm⟩⟩

def pieceGraph (H : SimpleGraph V) (A K : Finset V) : SimpleGraph V where
  Adj u v := u ∈ A ∧ v ∈ A ∧ (H.Adj u v ∨ (u ∈ K ∧ v ∈ K ∧ u ≠ v))
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.imp (fun h => h.symm)
    (fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩)⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.elim (fun h => H.irrefl h) (fun h => h.2.2 rfl)⟩

theorem pieceGraph_adj {H : SimpleGraph V} {A K : Finset V} {u v : V} :
    (pieceGraph H A K).Adj u v ↔ u ∈ A ∧ v ∈ A ∧ (H.Adj u v ∨ (u ∈ K ∧ v ∈ K ∧ u ≠ v)) :=
  Iff.rfl

theorem k33MinorFree_pieceGraph_of_clique {H : SimpleGraph V} {A K : Finset V}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (hH : K33MinorFree H) :
    K33MinorFree (pieceGraph H A K) := by
  intro h
  refine hH (h.mono fun u v huv => ?_)
  obtain ⟨-, -, h | ⟨hu, hv, hne⟩⟩ := huv
  · exact h
  · exact hK u hu v hv hne

variable [DecidableEq V]

theorem k33MinorFree_pieceGraph_of_path {H : SimpleGraph V} {A : Finset V} {x y : V}
    (hxy : x ≠ y) (C : Finset V) (hCA : Disjoint C A) (hC : ConnSet H ↑C)
    (hCx : Touch H C {x}) (hCy : Touch H C {y}) (hH : K33MinorFree H) :
    K33MinorFree (pieceGraph H A {x, y}) := by
  intro h
  let φ : V → Finset V := fun v => if v = x then insert x C else {v}
  have hφx : φ x = insert x C := by simp [φ]
  have hφ : ∀ v, v ≠ x → φ v = {v} := fun v hv => by simp [φ, hv]
  have hmem : ∀ v, v ∈ φ v := fun v => by
    by_cases hv : v = x
    · subst hv; simp [hφx]
    · simp [hφ v hv]
  refine hH (isMinor_of_transport K33_hasNeighbor (↑A)
    (fun u v (huv : (pieceGraph H A {x, y}).Adj u v) => huv.1) φ
    (fun v hv => ?_) (fun v hv w hw hvw => ?_) (fun v w hvw => ?_) h)
  · by_cases hvx : v = x
    · subst hvx
      rw [hφx, Finset.coe_insert]
      obtain ⟨c, hc, x', hx', hcx⟩ := hCx
      rw [Finset.mem_singleton] at hx'
      subst hx'
      exact hC.insert_adj hc hcx.symm
    · rw [hφ v hvx, Finset.coe_singleton]; exact connSet_singleton H v
  · have hvC : ∀ u ∈ (↑A : Set V), u ∉ C := fun u hu huC =>
      Finset.disjoint_left.1 hCA huC (by exact_mod_cast hu)
    by_cases hvx : v = x
    · subst hvx
      have hwx : w ≠ v := Ne.symm hvw
      rw [hφx, hφ w hwx]
      simp [hwx, hvC w hw]
    · by_cases hwx : w = x
      · subst hwx
        rw [hφx, hφ v hvx]
        simp [hvx, hvC v hv]
      · rw [hφ v hvx, hφ w hwx]; simpa using hvw
  · obtain ⟨-, -, hadj | ⟨hv, hw, hne⟩⟩ := hvw
    · exact ⟨v, hmem v, w, hmem w, hadj⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      have hyx : y ≠ x := Ne.symm hxy
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · exact absurd (hv.trans hw.symm) hne
      · obtain ⟨c, hc, y', hy', hcy⟩ := hCy
        rw [Finset.mem_singleton] at hy'
        refine ⟨c, ?_, w, hmem w, ?_⟩
        · rw [hv, hφx]; exact Finset.mem_insert_of_mem hc
        · rw [hw, ← hy']; exact hcy
      · obtain ⟨c, hc, y', hy', hcy⟩ := hCy
        rw [Finset.mem_singleton] at hy'
        refine ⟨v, hmem v, c, ?_, ?_⟩
        · rw [hw, hφx]; exact Finset.mem_insert_of_mem hc
        · rw [hv, ← hy']; exact hcy.symm
      · exact absurd (hv.trans hw.symm) hne

def IsSmallSep (H : SimpleGraph V) (S A B : Finset V) : Prop :=
  A ∪ B = S ∧ (A ∩ B).card ≤ 2 ∧ (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) ∧
    ¬ A ⊆ B ∧ ¬ B ⊆ A

theorem IsSmallSep.symm {H : SimpleGraph V} {S A B : Finset V} (h : IsSmallSep H S A B) :
    IsSmallSep H S B A := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [Finset.union_comm]; exact h1, by rw [Finset.inter_comm]; exact h2,
    fun u hu huA v hv hvB huv => h3 v hv hvB u hu huA huv.symm, h5, h4⟩

theorem exists_path_of_minSep {H : SimpleGraph V} {S A B : Finset V} {x y : V}
    (hsep : IsSmallSep H S A B) (hK : A ∩ B = {x, y})
    (hmin : ∀ A' B', IsSmallSep H S A' B' → 2 ≤ (A' ∩ B').card) :
    ∃ C : Finset V, C ⊆ B \ A ∧ ConnSet H ↑C ∧ Touch H C {x} ∧ Touch H C {y} := by
  obtain ⟨hcov, -, hnc, hAB, hBA⟩ := hsep
  have hxK : x ∈ A ∩ B := by rw [hK]; simp
  have hyK : y ∈ A ∩ B := by rw [hK]; simp
  obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.1 hBA
  obtain ⟨a, haA, haB⟩ := Finset.not_subset.1 hAB
  have hSA : A ⊆ S := hcov ▸ Finset.subset_union_left
  have hSB : B ⊆ S := hcov ▸ Finset.subset_union_right
  have hbS : b ∈ S \ (A ∩ B) := Finset.mem_sdiff.2 ⟨hSB hbB, fun h => hbA (Finset.mem_inter.1 h).1⟩
  set C := reachIn H (S \ (A ∩ B)) b with hC

  have hCsub : C ⊆ B \ A := by
    intro w hw
    obtain ⟨-, hbw⟩ := mem_reachIn.1 hw
    have key : ∀ w, RIn H ↑(S \ (A ∩ B)) b w → w ∈ B \ A := by
      intro w hbw
      induction hbw with
      | refl => exact Finset.mem_sdiff.2 ⟨hbB, hbA⟩
      | @tail p q _ hpq ih =>
        obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.1 ih
        have hqS : q ∈ S \ (A ∩ B) := by exact_mod_cast hpq.2.2
        obtain ⟨hqS', hqK⟩ := Finset.mem_sdiff.1 hqS
        by_cases hqB : q ∈ B
        · exact Finset.mem_sdiff.2 ⟨hqB, fun hqA => hqK (Finset.mem_inter.2 ⟨hqA, hqB⟩)⟩
        · have hqA : q ∈ A := by
            rw [← hcov] at hqS'
            exact (Finset.mem_union.1 hqS').resolve_right hqB
          exact absurd hpq.1.symm (hnc q hqA hqB p hpB hpA)
    exact key w hbw
  have hCconn : ConnSet H ↑C := reachIn_conn hbS
  have hbC : b ∈ C := mem_reachIn_self hbS

  have touch : ∀ p q, A ∩ B = {p, q} → Touch H C {p} := by
    intro p q hpq
    by_contra hno
    have hqK : q ∈ A ∩ B := by rw [hpq]; simp
    have hpK : p ∈ A ∩ B := by rw [hpq]; simp
    have hqS : q ∈ S := hSA (Finset.mem_inter.1 hqK).1
    have hqC : q ∉ C := fun h => (Finset.mem_sdiff.1 (hCsub h)).2 (Finset.mem_inter.1 hqK).1
    have hCS : C ⊆ S := fun w hw => hSB (Finset.mem_sdiff.1 (hCsub hw)).1
    have hsep' : IsSmallSep H S (insert q C) (S \ C) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro ((rfl | h) | ⟨h, -⟩)
          · exact hqS
          · exact hCS h
          · exact h
        · intro hw
          by_cases hwC : w ∈ C
          · exact Or.inl (Or.inr hwC)
          · exact Or.inr ⟨hw, hwC⟩
      · refine (Finset.card_le_card (t := {q}) ?_).trans (by simp)
        intro w hw
        obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hw
        rcases Finset.mem_insert.1 h1 with rfl | h
        · simp
        · exact absurd h (Finset.mem_sdiff.1 h2).2
      · intro u hu huB v hv hvA huv
        have huC : u ∈ C := by
          rcases Finset.mem_insert.1 hu with rfl | h
          · exact absurd (Finset.mem_sdiff.2 ⟨hqS, hqC⟩) huB
          · exact h
        obtain ⟨hvS, hvC⟩ := Finset.mem_sdiff.1 hv
        have hvq : v ≠ q := fun h => hvA (h ▸ Finset.mem_insert_self _ _)
        have hvp : v ≠ p := fun h => hno ⟨u, huC, p, Finset.mem_singleton_self _, h ▸ huv⟩
        have hvK : v ∉ A ∩ B := by
          rw [hpq]; simp [hvp, hvq]
        exact hvC (reachIn_closed huC (Finset.mem_sdiff.2 ⟨hvS, hvK⟩) huv)
      · intro h
        exact (Finset.mem_sdiff.1 (h (Finset.mem_insert_of_mem hbC))).2 hbC
      · intro h
        have haS : a ∈ S \ C := Finset.mem_sdiff.2 ⟨hSA haA,
          fun h' => haB (Finset.mem_sdiff.1 (hCsub h')).1⟩
        rcases Finset.mem_insert.1 (h haS) with h' | h'
        · exact haB (h' ▸ (Finset.mem_inter.1 hqK).2)
        · exact (Finset.mem_sdiff.1 haS).2 h'
    have := hmin _ _ hsep'
    have hle : (insert q C ∩ (S \ C)).card ≤ 1 := by
      refine (Finset.card_le_card (t := {q}) ?_).trans (by simp)
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hw
      rcases Finset.mem_insert.1 h1 with rfl | h
      · simp
      · exact absurd h (Finset.mem_sdiff.1 h2).2
    omega
  refine ⟨C, hCsub, hCconn, touch x y hK, touch y x ?_⟩
  rw [hK, Finset.pair_comm]

theorem exists_k33Decomp_of_support : ∀ (n : ℕ) (H : SimpleGraph V) (S : Finset V),
    S.card = n → (∀ u v, H.Adj u v → u ∈ S) → K33MinorFree H →
    ∃ H' : SimpleGraph V, H ≤ H' ∧ (∀ u v, H'.Adj u v → u ∈ S) ∧ K33Decomp H' S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H S hn hS hK
  by_cases hsmall : S.card ≤ 5
  · exact ⟨H, le_rfl, hS, K33Decomp.small hsmall (by rwa [restrict_eq_self hS])⟩
  by_cases hns : NoSmallSep H S
  · by_cases h5 : K5MinorFree H
    · refine ⟨H, le_rfl, hS, K33Decomp.prime ?_ ?_ ?_⟩ <;> rw [restrict_eq_self hS] <;>
        assumption
    · exfalso
      exact hK (isMinor_K33_of_noSmallSep hS hns (by omega) (not_not.1 h5))

  have hex : ∃ k, ∃ A B, IsSmallSep H S A B ∧ (A ∩ B).card = k := by
    unfold NoSmallSep at hns
    push Not at hns
    obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := hns
    exact ⟨_, A, B, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  classical
  obtain ⟨A, B, hsep, hk⟩ := Nat.find_spec hex
  have hmin : ∀ A' B', IsSmallSep H S A' B' → (A ∩ B).card ≤ (A' ∩ B').card := by
    intro A' B' h'
    rw [hk]; exact Nat.find_min' hex ⟨A', B', h', rfl⟩
  obtain ⟨hcov, hcard, hnc, hAB, hBA⟩ := hsep
  have hSA : A ⊆ S := hcov ▸ Finset.subset_union_left
  have hSB : B ⊆ S := hcov ▸ Finset.subset_union_right
  set K := A ∩ B with hKdef

  have hpieces : K33MinorFree (pieceGraph H A K) ∧ K33MinorFree (pieceGraph H B K) := by
    by_cases hcl : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v
    · exact ⟨k33MinorFree_pieceGraph_of_clique hcl hK, k33MinorFree_pieceGraph_of_clique hcl hK⟩
    · push Not at hcl
      obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := hcl
      have hK2 : K = {x, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · rw [Finset.card_pair hxy]; exact hcard
      have hmin2 : ∀ A' B', IsSmallSep H S A' B' → 2 ≤ (A' ∩ B').card := by
        intro A' B' h'
        have := hmin A' B' h'
        rw [hK2, Finset.card_pair hxy] at this
        exact this
      obtain ⟨C, hCsub, hCconn, hCx, hCy⟩ :=
        exists_path_of_minSep ⟨hcov, hcard, hnc, hAB, hBA⟩ hK2 hmin2
      have hK2' : B ∩ A = {x, y} := by rw [Finset.inter_comm]; exact hK2
      obtain ⟨C', hC'sub, hC'conn, hC'x, hC'y⟩ :=
        exists_path_of_minSep (IsSmallSep.symm ⟨hcov, hcard, hnc, hAB, hBA⟩) hK2'
          (fun A' B' h' => hmin2 A' B' h')
      refine ⟨?_, ?_⟩
      · rw [hK2]
        exact k33MinorFree_pieceGraph_of_path hxy C
          (Finset.disjoint_left.2 fun w hw hwA => (Finset.mem_sdiff.1 (hCsub hw)).2 hwA)
          hCconn hCx hCy hK
      · rw [hK2]
        exact k33MinorFree_pieceGraph_of_path hxy C'
          (Finset.disjoint_left.2 fun w hw hwB => (Finset.mem_sdiff.1 (hC'sub hw)).2 hwB)
          hC'conn hC'x hC'y hK
  have hltA : A.card < n := by
    rw [← hn]
    obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.1 hBA
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSA,
      fun h => hbA (h ▸ hSB hbB)⟩)
  have hltB : B.card < n := by
    rw [← hn]
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.1 hAB
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSB,
      fun h => haB (h ▸ hSA haA)⟩)
  obtain ⟨HA, hHA, hHAS, hdA⟩ := ih _ hltA (pieceGraph H A K) A rfl
    (fun u v huv => huv.1) hpieces.1
  obtain ⟨HB, hHB, hHBS, hdB⟩ := ih _ hltB (pieceGraph H B K) B rfl
    (fun u v huv => huv.1) hpieces.2
  have hHAS' : ∀ u v, HA.Adj u v → u ∈ A ∧ v ∈ A := fun u v h =>
    ⟨hHAS u v h, hHAS v u h.symm⟩
  have hHBS' : ∀ u v, HB.Adj u v → u ∈ B ∧ v ∈ B := fun u v h =>
    ⟨hHBS u v h, hHBS v u h.symm⟩
  have hKA : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → HA.Adj u v := fun u hu v hv huv =>
    hHA ⟨(Finset.mem_inter.1 hu).1, (Finset.mem_inter.1 hv).1, Or.inr ⟨hu, hv, huv⟩⟩
  have hKB : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → HB.Adj u v := fun u hu v hv huv =>
    hHB ⟨(Finset.mem_inter.1 hu).2, (Finset.mem_inter.1 hv).2, Or.inr ⟨hu, hv, huv⟩⟩
  refine ⟨HA ⊔ HB, ?_, ?_, ?_⟩
  · intro u v huv
    have huS := hS u v huv
    have hvS := hS v u huv.symm
    rw [← hcov] at huS hvS
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · exact Or.inl (hHA ⟨huA, hvA, Or.inl huv⟩)
      · have hvB := (Finset.mem_union.1 hvS).resolve_left hvA
        by_cases huB : u ∈ B
        · exact Or.inr (hHB ⟨huB, hvB, Or.inl huv⟩)
        · exact absurd huv (hnc u huA huB v hvB hvA)
    · have huB := (Finset.mem_union.1 huS).resolve_left huA
      by_cases hvB : v ∈ B
      · exact Or.inr (hHB ⟨huB, hvB, Or.inl huv⟩)
      · have hvA := (Finset.mem_union.1 hvS).resolve_right hvB
        exact absurd huv.symm (hnc v hvA hvB u huB huA)
  · intro u v huv
    rcases huv with h | h
    · exact hSA (hHAS u v h)
    · exact hSB (hHBS u v h)
  · rw [← hcov]
    refine K33Decomp.glue hAB hBA hcard (fun u hu v hv huv => Or.inl (hKA u hu v hv huv))
      (fun u hu huB v hv hvA huv => ?_) (hdA.congr fun u hu v hv => ?_)
      (hdB.congr fun u hu v hv => ?_)
    · rcases huv with h | h
      · exact hvA (hHAS' u v h).2
      · exact huB (hHBS' u v h).1
    · constructor
      · exact fun h => Or.inl h
      · rintro (h | h)
        · exact h
        · exact hKA u (Finset.mem_inter.2 ⟨hu, (hHBS' u v h).1⟩) v
            (Finset.mem_inter.2 ⟨hv, (hHBS' u v h).2⟩) h.ne
    · constructor
      · exact fun h => Or.inr h
      · rintro (h | h)
        · exact hKB u (Finset.mem_inter.2 ⟨(hHAS' u v h).1, hu⟩) v
            (Finset.mem_inter.2 ⟨(hHAS' u v h).2, hv⟩) h.ne
        · exact h

theorem exists_k33Decomp [Fintype V] (G : SimpleGraph V) (hG : K33MinorFree G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ K33Decomp H Finset.univ := by
  obtain ⟨H, hGH, -, hd⟩ :=
    exists_k33Decomp_of_support _ G Finset.univ rfl (fun _ _ _ => Finset.mem_univ _) hG
  exact ⟨H, hGH, hd⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/DecompositionConverse.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem rIn_restrict_of_sub {H : SimpleGraph V} {T A : Set V} {s : Set V} (hs : s ⊆ A)
    {a b : V} (h : RIn (restrict H T) s a b) : RIn (restrict H A) s a b := by
  induction h with
  | refl => exact RIn.refl _
  | tail _ hcd ih => exact ih.tail ⟨hcd.1.1, hs hcd.2.1, hs hcd.2.2⟩ hcd.2.1 hcd.2.2

theorem isMinor_K33_project {H : SimpleGraph V} {A B : Finset V}
    (hcl : ∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → H.Adj u v)
    (hnc : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v)
    {T : Finset V} (hT : T = A ∪ B) (Mo : MinorModel (restrict H ↑T) K33)
    (hside : ∀ w, (∀ k ∈ Mo.branch w, k ∉ A ∩ B) → Mo.branch w ⊆ A) :
    IsMinor K33 (restrict H ↑A) := by
  classical
  have hmemAB : ∀ w, ∀ x ∈ Mo.branch w, x ∈ A ∪ B := fun w x hx => by
    have := Mo.mem_of_edges K33_hasNeighbor (↑T) (fun x y h => h.2.1) w hx
    rw [← hT]; exact_mod_cast this

  let Y : Fin 3 ⊕ Fin 3 → Finset V := fun w => Mo.branch w ∩ A
  have hYsub : ∀ w, Y w ⊆ Mo.branch w := fun w => Finset.inter_subset_left
  have hYA : ∀ w, Y w ⊆ A := fun w => Finset.inter_subset_right

  have hmeet : ∀ w, ∀ u ∈ Mo.branch w, u ∉ A → ∃ k ∈ Mo.branch w, k ∈ A ∩ B := by
    intro w u hu huA
    by_contra h
    push Not at h
    exact huA (hside w h hu)
  have hconn : ∀ w, ConnSet (restrict H ↑A) ↑(Y w) := by
    intro w
    by_cases hw : ∃ k ∈ Mo.branch w, k ∈ A ∩ B
    · obtain ⟨k₀, hk₀, hk₀K⟩ := hw
      have hk₀Y : k₀ ∈ Y w := Finset.mem_inter.2 ⟨hk₀, (Finset.mem_inter.1 hk₀K).1⟩
      have key : ∀ a ∈ Y w, RIn (restrict H ↑A) ↑(Y w) a k₀ := by
        intro a ha
        obtain ⟨haX, haA⟩ := Finset.mem_inter.1 ha

        have toK : ∀ q ∈ Mo.branch w, q ∈ A ∩ B → RIn (restrict H ↑A) ↑(Y w) q k₀ := by
          intro q hq hqK
          by_cases hqk : q = k₀
          · subst hqk; exact RIn.refl _
          · have hqY : q ∈ Y w := Finset.mem_inter.2 ⟨hq, (Finset.mem_inter.1 hqK).1⟩
            exact RIn.single ⟨hcl q hqK k₀ hk₀K hqk, (Finset.mem_inter.1 hqK).1,
              (Finset.mem_inter.1 hk₀K).1⟩ (by exact_mod_cast hqY) (by exact_mod_cast hk₀Y)
        by_cases haB : a ∈ B
        · exact toK a haX (Finset.mem_inter.2 ⟨haA, haB⟩)
        · have hr := (Mo.connSet w).2 a haX k₀ hk₀
          obtain ⟨p, q, hap, hpX, hpP, hqX, hqP, hpq⟩ := hr.exit (P := ↑(A \ B))
            (by simp [haA, haB]) (by simp [(Finset.mem_inter.1 hk₀K).2])
          have hpAB : p ∈ A \ B := by exact_mod_cast hpP
          have hqAB : q ∈ A ∪ B := hmemAB w q (by exact_mod_cast hqX)
          have hqK : q ∈ A ∩ B := by
            have hqA : q ∈ A := by
              by_contra hqA
              have hqB : q ∈ B := (Finset.mem_union.1 hqAB).resolve_left hqA
              exact hnc p (Finset.mem_sdiff.1 hpAB).1 (Finset.mem_sdiff.1 hpAB).2 q hqB hqA hpq.1
            refine Finset.mem_inter.2 ⟨hqA, ?_⟩
            by_contra hqB
            exact hqP (by simp [hqA, hqB])
          have hsub : (↑(Mo.branch w) : Set V) ∩ ↑(A \ B) ⊆ ↑(Y w) := by
            intro x ⟨hx1, hx2⟩
            have hx2' : x ∈ A \ B := by exact_mod_cast hx2
            exact_mod_cast Finset.mem_inter.2 ⟨by exact_mod_cast hx1, (Finset.mem_sdiff.1 hx2').1⟩
          have hpY : p ∈ Y w := Finset.mem_inter.2 ⟨by exact_mod_cast hpX,
            (Finset.mem_sdiff.1 hpAB).1⟩
          have hqY : q ∈ Y w := Finset.mem_inter.2 ⟨by exact_mod_cast hqX,
            (Finset.mem_inter.1 hqK).1⟩
          have h1 : RIn (restrict H ↑A) ↑(Y w) a p :=
            rIn_restrict_of_sub (fun x hx => by exact_mod_cast hYA w (by exact_mod_cast hx))
              (hap.mono_set hsub)
          exact (h1.tail ⟨hpq.1, by exact_mod_cast (Finset.mem_sdiff.1 hpAB).1,
            by exact_mod_cast (Finset.mem_inter.1 hqK).1⟩ (by exact_mod_cast hpY)
            (by exact_mod_cast hqY)).trans (toK q (by exact_mod_cast hqX) hqK)
      exact ⟨⟨k₀, by exact_mod_cast hk₀Y⟩, fun a ha b hb =>
        (key a (by exact_mod_cast ha)).trans (key b (by exact_mod_cast hb)).symm⟩
    · push Not at hw
      have hXA := hside w hw
      have hYeq : Y w = Mo.branch w := Finset.inter_eq_left.2 hXA
      rw [hYeq]
      have hc := Mo.connSet w
      exact ⟨hc.1, fun a ha b hb =>
        rIn_restrict_of_sub (fun x hx => by exact_mod_cast hXA (by exact_mod_cast hx))
          (hc.2 a ha b hb)⟩
  refine isMinor_K33_of_sets Y hconn (fun w w' hww' => (Mo.branch_disjoint w w' hww').mono
    (hYsub w) (hYsub w')) (fun i j => ?_)
  obtain ⟨u, hu, v, hv, huv⟩ := Mo.branch_adjacent (Sum.inl i) (Sum.inr j) (by simp)
  have hne : (Sum.inl i : Fin 3 ⊕ Fin 3) ≠ Sum.inr j := by simp
  by_cases huA : u ∈ A
  · by_cases hvA : v ∈ A
    · exact ⟨u, Finset.mem_inter.2 ⟨hu, huA⟩, v, Finset.mem_inter.2 ⟨hv, hvA⟩,
        huv.1, huA, hvA⟩
    ·
      have hvB : v ∈ B := (Finset.mem_union.1 (hmemAB _ v hv)).resolve_left hvA
      have huB : u ∈ B := by
        by_contra huB
        exact hnc u huA huB v hvB hvA huv.1
      obtain ⟨k', hk', hk'K⟩ := hmeet _ v hv hvA
      have hk'u : u ≠ k' := fun h => Finset.disjoint_left.1 (Mo.branch_disjoint _ _ hne) hu
        (h ▸ hk')
      exact ⟨u, Finset.mem_inter.2 ⟨hu, huA⟩, k', Finset.mem_inter.2 ⟨hk',
        (Finset.mem_inter.1 hk'K).1⟩, hcl u (Finset.mem_inter.2 ⟨huA, huB⟩) k' hk'K hk'u,
        huA, (Finset.mem_inter.1 hk'K).1⟩
  · have huB : u ∈ B := (Finset.mem_union.1 (hmemAB _ u hu)).resolve_left huA
    have hvB : v ∈ B := by
      by_contra hvB
      have hvA : v ∈ A := (Finset.mem_union.1 (hmemAB _ v hv)).resolve_right hvB
      exact hnc v hvA hvB u huB huA huv.1.symm
    obtain ⟨k, hk, hkK⟩ := hmeet _ u hu huA
    obtain ⟨k', hk', hk'K⟩ : ∃ k' ∈ Mo.branch (Sum.inr j), k' ∈ A ∩ B := by
      by_cases hvA : v ∈ A
      · exact ⟨v, hv, Finset.mem_inter.2 ⟨hvA, hvB⟩⟩
      · exact hmeet _ v hv hvA
    have hkk' : k ≠ k' := fun h => Finset.disjoint_left.1 (Mo.branch_disjoint _ _ hne) hk
      (h ▸ hk')
    exact ⟨k, Finset.mem_inter.2 ⟨hk, (Finset.mem_inter.1 hkK).1⟩, k',
      Finset.mem_inter.2 ⟨hk', (Finset.mem_inter.1 hk'K).1⟩, hcl k hkK k' hk'K hkk',
      (Finset.mem_inter.1 hkK).1, (Finset.mem_inter.1 hk'K).1⟩

theorem k33MinorFree_restrict_union {H : SimpleGraph V} {A B : Finset V}
    (hcard : (A ∩ B).card ≤ 2) (hcl : ∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → H.Adj u v)
    (hnc : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v)
    (hA : K33MinorFree (restrict H ↑A)) (hB : K33MinorFree (restrict H ↑B)) :
    K33MinorFree (restrict H ↑(A ∪ B)) := by
  classical
  rintro ⟨Mo⟩
  have hmemAB : ∀ w, ∀ x ∈ Mo.branch w, x ∈ A ∪ B := fun w x hx => by
    have := Mo.mem_of_edges K33_hasNeighbor (↑(A ∪ B)) (fun x y h => h.2.1) w hx
    exact_mod_cast this
  let MK : Fin 3 ⊕ Fin 3 → Prop := fun w => ∃ k ∈ Mo.branch w, k ∈ A ∩ B

  have hthree : ∀ w₁ w₂ w₃, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ → MK w₁ → MK w₂ → MK w₃ → False := by
    rintro w₁ w₂ w₃ h12 h13 h23 ⟨k₁, hk₁, hK₁⟩ ⟨k₂, hk₂, hK₂⟩ ⟨k₃, hk₃, hK₃⟩
    have hd : ∀ {w w' : Fin 3 ⊕ Fin 3} {k k' : V}, w ≠ w' → k ∈ Mo.branch w →
        k' ∈ Mo.branch w' → k ≠ k' := fun h hk hk' he =>
      Finset.disjoint_left.1 (Mo.branch_disjoint _ _ h) hk (he ▸ hk')
    have hsub : ({k₁, k₂, k₃} : Finset V) ⊆ A ∩ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hd h12 hk₁ hk₂, hd h13 hk₁ hk₃]),
      Finset.card_pair (hd h23 hk₂ hk₃)] at hc
    omega

  have hpure : ∀ w, ¬ MK w → Mo.branch w ⊆ A \ B ∨ Mo.branch w ⊆ B \ A := by
    intro w hw
    simp only [MK, not_exists, not_and] at hw
    obtain ⟨x₀, hx₀⟩ := Mo.branch_nonempty w
    have hx₀K : x₀ ∉ A ∩ B := hw x₀ hx₀
    have side : ∀ P Q : Finset V, (∀ u ∈ P, u ∉ Q → ∀ v ∈ Q, v ∉ P → ¬ H.Adj u v) →
        x₀ ∈ P → x₀ ∉ Q → (∀ x ∈ Mo.branch w, x ∈ P ∪ Q) →
        (∀ x ∈ Mo.branch w, ¬ (x ∈ P ∧ x ∈ Q)) → Mo.branch w ⊆ P \ Q := by
      intro P Q hPQ hx₀P hx₀Q hcov hnot x hx
      have hr := (Mo.connSet w).2 x₀ hx₀ x hx
      induction hr with
      | refl => exact Finset.mem_sdiff.2 ⟨hx₀P, hx₀Q⟩
      | @tail p q _ hpq ih =>
        have hpX : p ∈ Mo.branch w := by exact_mod_cast hpq.2.1
        have hqX : q ∈ Mo.branch w := by exact_mod_cast hpq.2.2
        obtain ⟨hpP, hpQ⟩ := Finset.mem_sdiff.1 (ih hpX)
        have hqPQ := hcov q hqX
        by_cases hqP : q ∈ P
        · exact Finset.mem_sdiff.2 ⟨hqP, fun hqQ => hnot q hqX ⟨hqP, hqQ⟩⟩
        · exact absurd hpq.1.1 (hPQ p hpP hpQ q ((Finset.mem_union.1 hqPQ).resolve_left hqP) hqP)
    have hnotK : ∀ x ∈ Mo.branch w, ¬ (x ∈ A ∧ x ∈ B) := fun x hx h =>
      hw x hx (Finset.mem_inter.2 h)
    by_cases hx₀A : x₀ ∈ A
    · have hx₀B : x₀ ∉ B := fun h => hx₀K (Finset.mem_inter.2 ⟨hx₀A, h⟩)
      exact Or.inl (side A B hnc hx₀A hx₀B (hmemAB w) hnotK)
    · have hx₀B : x₀ ∈ B := (Finset.mem_union.1 (hmemAB w x₀ hx₀)).resolve_left hx₀A
      refine Or.inr (side B A (fun u hu huA v hv hvB huv => hnc v hv hvB u hu huA huv.symm)
        hx₀B hx₀A (fun x hx => by rw [Finset.union_comm]; exact hmemAB w x hx)
        (fun x hx h => hnotK x hx ⟨h.2, h.1⟩))

  have hsame : ∀ w w', ¬ MK w → ¬ MK w' → K33.Adj w w' → Mo.branch w ⊆ A \ B →
      Mo.branch w' ⊆ A \ B := by
    intro w w' hw hw' hadj hwA
    rcases hpure w' hw' with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu, v, hv, huv⟩ := Mo.branch_adjacent w w' hadj
      exact hnc u (Finset.mem_sdiff.1 (hwA hu)).1 (Finset.mem_sdiff.1 (hwA hu)).2 v
        (Finset.mem_sdiff.1 (h hv)).1 (Finset.mem_sdiff.1 (h hv)).2 huv.1
  have hsame' : ∀ w w', ¬ MK w → ¬ MK w' → K33.Adj w w' → Mo.branch w ⊆ B \ A →
      Mo.branch w' ⊆ B \ A := by
    intro w w' hw hw' hadj hwB
    rcases hpure w' hw' with h | h
    · exfalso
      obtain ⟨u, hu, v, hv, huv⟩ := Mo.branch_adjacent w w' hadj
      exact hnc v (Finset.mem_sdiff.1 (h hv)).1 (Finset.mem_sdiff.1 (h hv)).2 u
        (Finset.mem_sdiff.1 (hwB hu)).1 (Finset.mem_sdiff.1 (hwB hu)).2 huv.1.symm
    · exact h

  have hpath : ∀ w w', ¬ MK w → ¬ MK w' → w = w' ∨ K33.Adj w w' ∨
      ∃ w'', ¬ MK w'' ∧ K33.Adj w w'' ∧ K33.Adj w'' w' := by
    intro w w' hw hw'
    rcases w with i | i <;> rcases w' with j | j
    · by_cases hij : i = j
      · exact Or.inl (by rw [hij])
      · right; right
        by_contra hno
        push Not at hno
        have h0 : MK (Sum.inr 0) := by
          by_contra h; exact hno _ h (by simp) (by simp)
        have h1 : MK (Sum.inr 1) := by
          by_contra h; exact hno _ h (by simp) (by simp)
        have h2 : MK (Sum.inr 2) := by
          by_contra h; exact hno _ h (by simp) (by simp)
        exact hthree _ _ _ (by decide) (by decide) (by decide) h0 h1 h2
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by simp))
    · by_cases hij : i = j
      · exact Or.inl (by rw [hij])
      · right; right
        by_contra hno
        push Not at hno
        have h0 : MK (Sum.inl 0) := by
          by_contra h; exact hno _ h (by simp) (by simp)
        have h1 : MK (Sum.inl 1) := by
          by_contra h; exact hno _ h (by simp) (by simp)
        have h2 : MK (Sum.inl 2) := by
          by_contra h; exact hno _ h (by simp) (by simp)
        exact hthree _ _ _ (by decide) (by decide) (by decide) h0 h1 h2

  obtain ⟨w₀, hw₀⟩ : ∃ w, ¬ MK w := by
    by_contra h
    push Not at h
    exact hthree (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
      (h _) (h _) (h _)
  rcases hpure w₀ hw₀ with h₀ | h₀
  · refine hA (isMinor_K33_project hcl hnc rfl Mo fun w hw => ?_)
    have hw' : ¬ MK w := fun ⟨k, hk, hkK⟩ => hw k hk hkK
    have : Mo.branch w ⊆ A \ B := by
      rcases hpath w₀ w hw₀ hw' with rfl | hadj | ⟨w'', hw'', h1, h2⟩
      · exact h₀
      · exact hsame _ _ hw₀ hw' hadj h₀
      · exact hsame _ _ hw'' hw' h2 (hsame _ _ hw₀ hw'' h1 h₀)
    exact this.trans Finset.sdiff_subset
  · have hcl' : ∀ u ∈ B ∩ A, ∀ v ∈ B ∩ A, u ≠ v → H.Adj u v := by
      rw [Finset.inter_comm]; exact hcl
    have hnc' : ∀ u ∈ B, u ∉ A → ∀ v ∈ A, v ∉ B → ¬ H.Adj u v :=
      fun u hu huA v hv hvB huv => hnc v hv hvB u hu huA huv.symm
    refine hB (isMinor_K33_project hcl' hnc' (Finset.union_comm A B) Mo fun w hw => ?_)
    have hw' : ¬ MK w := fun ⟨k, hk, hkK⟩ => hw k hk (by rwa [Finset.inter_comm])
    have : Mo.branch w ⊆ B \ A := by
      rcases hpath w₀ w hw₀ hw' with rfl | hadj | ⟨w'', hw'', h1, h2⟩
      · exact h₀
      · exact hsame' _ _ hw₀ hw' hadj h₀
      · exact hsame' _ _ hw'' hw' h2 (hsame' _ _ hw₀ hw'' h1 h₀)
    exact this.trans Finset.sdiff_subset

theorem k33MinorFree_of_k33Decomp {H : SimpleGraph V} {S : Finset V} (hd : K33Decomp H S) :
    K33MinorFree (restrict H ↑S) := by
  induction hd with
  | small _ h => exact h
  | prime _ h _ => exact h
  | glue _ _ hcard hcl hnc _ _ ihA ihB => exact k33MinorFree_restrict_union hcard hcl hnc ihA ihB

theorem k33MinorFree_iff_exists_k33Decomp [Fintype V] (G : SimpleGraph V) :
    K33MinorFree G ↔ ∃ H : SimpleGraph V, G ≤ H ∧ K33Decomp H Finset.univ := by
  constructor
  · exact exists_k33Decomp G
  · rintro ⟨H, hGH, hd⟩ hG
    have h := k33MinorFree_of_k33Decomp hd
    have he : restrict H ↑(Finset.univ : Finset V) = H := by
      ext u v; simp [restrict_adj]
    rw [he] at h
    exact h (hG.mono hGH)

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/PlanarLeaves.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*} [DecidableEq V]

inductive K33DecompPlanar (H : SimpleGraph V) : Finset V → Prop
  | small {S : Finset V} : S.card ≤ 5 → K33MinorFree (restrict H ↑S) → K33DecompPlanar H S
  | planar {S : Finset V} : IsPlanar (restrict H ↑S) → K33DecompPlanar H S
  | glue {A B : Finset V} : ¬ A ⊆ B → ¬ B ⊆ A → (A ∩ B).card ≤ 2 →
      (∀ u ∈ A ∩ B, ∀ v ∈ A ∩ B, u ≠ v → H.Adj u v) →
      (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) →
      K33DecompPlanar H A → K33DecompPlanar H B → K33DecompPlanar H (A ∪ B)

theorem k33MinorFree_of_k33DecompPlanar [Finite V] {H : SimpleGraph V} {S : Finset V}
    (hd : K33DecompPlanar H S) : K33MinorFree (restrict H ↑S) := by
  induction hd with
  | small _ h => exact h
  | planar h => exact k33MinorFree_of_isPlanar h
  | glue _ _ hcard hcl hnc _ _ ihA ihB => exact k33MinorFree_restrict_union hcard hcl hnc ihA ihB

def PrimeLeafPlanarity (H : SimpleGraph V) : Prop :=
  ∀ S : Finset V, K5MinorFree (restrict H ↑S) → K33MinorFree (restrict H ↑S) →
    NoSmallSep (restrict H ↑S) S → IsPlanar (restrict H ↑S)

theorem K33Decomp.toPlanar {H : SimpleGraph V} (hP : PrimeLeafPlanarity H) {S : Finset V}
    (hd : K33Decomp H S) : K33DecompPlanar H S := by
  induction hd with
  | small hS h => exact .small hS h
  | prime h5 h33 hsep => exact .planar (hP _ h5 h33 hsep)
  | glue hAB hBA hcard hcl hnc _ _ ihA ihB => exact .glue hAB hBA hcard hcl hnc ihA ihB

theorem exists_k33DecompPlanar_of_primeLeafPlanarity [Fintype V]
    (hP : ∀ H : SimpleGraph V, PrimeLeafPlanarity H) (G : SimpleGraph V) (hG : K33MinorFree G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ K33DecompPlanar H Finset.univ := by
  obtain ⟨H, hGH, hd⟩ := exists_k33Decomp G hG
  exact ⟨H, hGH, hd.toPlanar (hP H)⟩

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Kuratowski.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} [DecidableEq V]

theorem exists_adj_not_mem_of_noSmallSep {H : SimpleGraph V} {S : Finset V}
    (hsep : NoSmallSep H S) (h4 : 4 ≤ S.card) {v : V} (hv : v ∈ S) (Z : Finset V)
    (hZ : Z.card ≤ 2) : ∃ u, u ∉ Z ∧ H.Adj v u := by
  by_contra hn
  push Not at hn
  set Z0 := (Z.erase v) ∩ S with hZ0def
  have hZ0 : Z0.card ≤ 2 :=
    (Finset.card_le_card (Finset.inter_subset_left.trans (Finset.erase_subset _ _))).trans hZ
  have hside : IsSide H S Z0 {v} := by
    refine ⟨Finset.singleton_subset_iff.2 hv, ?_, Finset.singleton_nonempty v, ?_, ?_⟩
    · exact Finset.disjoint_singleton_left.2 (fun h => by simp [Z0] at h)
    · rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      have h1 := Finset.card_union_le {v} Z0
      rw [Finset.card_singleton] at h1
      omega
    · intro p hp q hq hqR hqZ hpq
      rw [Finset.mem_singleton] at hp hqR
      subst hp
      by_cases hqZ' : q ∈ Z
      · exact hqZ (Finset.mem_inter.2 ⟨Finset.mem_erase.2 ⟨hqR, hqZ'⟩, hq⟩)
      · exact hn q hqZ' hpq
  exact hside.false hsep Finset.inter_subset_right hZ0

variable [Finite V]

theorem isPlanar_of_noSmallSep_aux (n : ℕ) : ∀ (H : SimpleGraph V) (S : Finset V), S.card = n →
    (∀ u v, H.Adj u v → u ∈ S) → NoSmallSep H S → K5MinorFree H → K33MinorFree H →
    IsPlanar H := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H S hn hS hsep h5 h33
  by_cases hsmall : S.card ≤ 4
  · exact isPlanar_of_card_le_four hS hsmall
  push Not at hsmall
  obtain ⟨x, y, hxy, hsepc⟩ := exists_contractible_edge_of_noSmallSep hS hsep (by omega)
  have hxS : x ∈ S := hS x y hxy
  have hyS : y ∈ S := hS y x hxy.symm
  have hSc : ∀ u v, (contractGraph H x y).Adj u v → u ∈ S.erase y :=
    fun u v h => contractGraph_support hS hxy h
  have hcard : (S.erase y).card < n := by
    rw [Finset.card_erase_of_mem hyS]
    omega
  obtain ⟨M⟩ := ih _ hcard (contractGraph H x y) (S.erase y) rfl hSc hsepc
    (k5MinorFree_contractGraph hxy h5) (k33MinorFree_contractGraph hxy h33)
  have hK : numComponents M.rot (dartSymm _) ≤ 1 := by
    have hc := hsepc.connSet_sdiff (Z := ∅) (Finset.empty_subset _) (by simp)
      ⟨x, by simp [hxy.ne, hxS]⟩
    rw [Finset.sdiff_empty] at hc
    exact numComponents_le_one_of_connSet M.isRotationSystem hSc hc

  obtain ⟨w1, hw1, hxw1⟩ :=
    exists_adj_not_mem_of_noSmallSep hsep (by omega) hxS {y} (by simp)
  obtain ⟨w2, hw2, hxw2⟩ :=
    exists_adj_not_mem_of_noSmallSep hsep (by omega) hxS {y, w1} Finset.card_le_two
  rw [Finset.mem_singleton] at hw1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw2
  have hc1 : (contractGraph H x y).Adj x w1 :=
    (contractGraph_adj_x hxy.ne).2 ⟨hxw1.ne.symm, hw1, Or.inl hxw1⟩
  have hc2 : (contractGraph H x y).Adj x w2 :=
    (contractGraph_adj_x hxy.ne).2 ⟨hxw2.ne.symm, hw2.1, Or.inl hxw2⟩
  set e0 : (contractGraph H x y).Dart := ⟨(x, w1), hc1⟩ with he0def
  have he0 : e0.fst = x := rfl
  set k := M.rper e0 with hk
  obtain ⟨i2, -, hrd2⟩ := M.exists_rd_eq e0 (d := ⟨(x, w2), hc2⟩) rfl
  have hw12 : ∀ j, M.rd e0 j = e0 → M.rd e0 j ≠ ⟨(x, w2), hc2⟩ := by
    intro j h1 h2
    have := congrArg (fun d : (contractGraph H x y).Dart => d.snd) (h1.symm.trans h2)
    exact hw2.2 this.symm
  have h2 : 2 ≤ k := by
    by_contra hk2
    have hk1 : k = 1 := by have := M.rper_pos e0; omega
    have hrd : M.rd e0 i2 = e0 := by
      rw [← M.rd_mod, ← hk, hk1, Nat.mod_one, M.rd_zero]
    exact hw12 i2 hrd hrd2
  have hrdx : ∀ i, (contractGraph H x y).Adj x (M.rd e0 i).snd := by
    intro i
    have := (M.rd e0 i).adj
    rwa [M.rd_fst] at this
  have hper : ∀ i, (H.Adj x (M.rd e0 (i + k)).snd ↔ H.Adj x (M.rd e0 i).snd) ∧
      (H.Adj y (M.rd e0 (i + k)).snd ↔ H.Adj y (M.rd e0 i).snd) := by
    intro i
    rw [hk, M.rd_add_rper]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hcov : ∀ i, H.Adj x (M.rd e0 i).snd ∨ H.Adj y (M.rd e0 i).snd :=
    fun i => ((contractGraph_adj_x hxy.ne).1 (hrdx i)).2.2
  have hpos : ∀ s, ∃ t, 1 ≤ t ∧ t < k ∧ H.Adj x (M.rd e0 (s + t)).snd := by
    intro s
    obtain ⟨t1, ht1, h1⟩ := M.exists_window e0 s 0
    obtain ⟨t2, ht2, h2'⟩ := M.exists_window e0 s i2
    rw [M.rd_zero] at h1
    rw [hrd2] at h2'
    by_cases ht10 : t1 = 0
    · refine ⟨t2, ?_, ht2, by rw [h2']; exact hxw2⟩
      by_contra ht20
      have : t2 = 0 := by omega
      subst this
      subst ht10
      exact hw12 (s + 0) h1 h2'
    · exact ⟨t1, by omega, ht1, by rw [h1]; exact hxw1⟩
  rcases cyclic_trichotomy k (fun i => H.Adj x (M.rd e0 i).snd)
      (fun i => H.Adj y (M.rd e0 i).snd) hper hcov hpos with
    ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ | ⟨a, b, c, d, hab, hbc, hcd, hda, ha, hb, hc, hd⟩ |
      ⟨s, ℓ, hℓ, hA, hB⟩
  · exact absurd h5 (not_k5MinorFree_of_three M e0 hSc hsepc hK he0 h2 hxy hab hbc hca
      ha.1 ha.2 hb.1 hb.2 hc.1 hc.2)
  · exact absurd (isMinor_K33_of_alternating M e0 hSc hsepc hK he0 h2 hxy hab hbc hcd hda
      ha hb hc hd) h33
  · exact isPlanar_of_good hxy M e0 he0 hℓ (fun t h1 h2 => (hA t h1 h2).2) hB

theorem isPlanar_of_noSmallSep {H : SimpleGraph V} {S : Finset V}
    (hS : ∀ u v, H.Adj u v → u ∈ S) (hsep : NoSmallSep H S) (h5 : K5MinorFree H)
    (h33 : K33MinorFree H) : IsPlanar H :=
  isPlanar_of_noSmallSep_aux _ H S rfl hS hsep h5 h33

theorem primeLeafPlanarity (H : SimpleGraph V) : PrimeLeafPlanarity H :=
  fun _ h5 h33 hsep => isPlanar_of_noSmallSep (fun _ _ h => Finset.mem_coe.1 h.2.1) hsep h5 h33

omit [Finite V] in

theorem exists_k33DecompPlanar [Fintype V] (G : SimpleGraph V) (hG : K33MinorFree G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ K33DecompPlanar H Finset.univ :=
  exists_k33DecompPlanar_of_primeLeafPlanarity (fun H => primeLeafPlanarity H) G hG

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/GlueKit.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

section Sum

variable {α β : Type*}

theorem numClasses_sum [Finite α] [Finite β] (s : Setoid (α ⊕ β))
    (h : ∀ a b, ¬ s (Sum.inl a) (Sum.inr b)) :
    numClasses s = numClasses (s.comap Sum.inl) + numClasses (s.comap Sum.inr) := by
  unfold numClasses
  rw [← Nat.card_sum]
  let f : α ⊕ β → Quotient (s.comap Sum.inl) ⊕ Quotient (s.comap Sum.inr) :=
    Sum.elim (fun a => Sum.inl (Quotient.mk _ a)) (fun b => Sum.inr (Quotient.mk _ b))
  have hf : ∀ x y, s x y → f x = f y := by
    rintro (a | b) (a' | b') hxy
    · exact congrArg Sum.inl (Quotient.sound hxy)
    · exact absurd hxy (h a b')
    · exact absurd (s.symm hxy) (h a' b)
    · exact congrArg Sum.inr (Quotient.sound hxy)
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f hf) ⟨?_, ?_⟩)
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
    apply Quotient.sound
    rcases x with a | b <;> rcases y with a' | b'
    · have hpq' : f (Sum.inl a) = f (Sum.inl a') := hpq
      have h3 : Quotient.mk (s.comap Sum.inl) a = Quotient.mk _ a' := Sum.inl.inj hpq'
      have h4 := Quotient.exact h3
      exact h4
    · exact absurd hpq (by simp [f])
    · exact absurd hpq (by simp [f])
    · have hpq' : f (Sum.inr b) = f (Sum.inr b') := hpq
      have h3 : Quotient.mk (s.comap Sum.inr) b = Quotient.mk _ b' := Sum.inr.inj hpq'
      have h4 := Quotient.exact h3
      exact h4
  · rintro (q | q)
    · induction q using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ (Sum.inl a), rfl⟩
    · induction q using Quotient.inductionOn with
      | h b => exact ⟨Quotient.mk _ (Sum.inr b), rfl⟩

theorem sumCongr_pow (σ : Perm α) (τ : Perm β) (n : ℕ) :
    (Perm.sumCongr σ τ) ^ n = Perm.sumCongr (σ ^ n) (τ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Perm.sumCongr_mul, pow_succ, pow_succ]

theorem sumCongr_zpow (σ : Perm α) (τ : Perm β) (i : ℤ) :
    (Perm.sumCongr σ τ) ^ i = Perm.sumCongr (σ ^ i) (τ ^ i) := by
  rcases i with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact sumCongr_pow σ τ n
  · simp only [zpow_negSucc]
    rw [sumCongr_pow, Perm.sumCongr_inv]

theorem sameCycle_sumCongr_inl {σ : Perm α} {τ : Perm β} {a b : α} :
    SameCycle (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inl b) ↔ SameCycle σ a b := by
  constructor
  · rintro ⟨i, hi⟩
    rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl] at hi
    exact ⟨i, Sum.inl.inj hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl, hi]⟩

theorem sameCycle_sumCongr_inr {σ : Perm α} {τ : Perm β} {a b : β} :
    SameCycle (Perm.sumCongr σ τ) (Sum.inr a) (Sum.inr b) ↔ SameCycle τ a b := by
  constructor
  · rintro ⟨i, hi⟩
    rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr] at hi
    exact ⟨i, Sum.inr.inj hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr, hi]⟩

theorem not_sameCycle_sumCongr {σ : Perm α} {τ : Perm β} (a : α) (b : β) :
    ¬ SameCycle (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b) := by
  rintro ⟨i, hi⟩
  rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl] at hi
  exact Sum.inl_ne_inr hi

def sumSideComp (σ α' : Perm α) (τ β' : Perm β) :
    α ⊕ β → Quotient (compSetoid σ α') ⊕ Quotient (compSetoid τ β') :=
  Sum.elim (fun a => Sum.inl (Quotient.mk _ a)) (fun b => Sum.inr (Quotient.mk _ b))

theorem sumSideComp_of_compSetoid {σ α' : Perm α} {τ β' : Perm β} {x y : α ⊕ β}
    (h : compSetoid (Perm.sumCongr σ τ) (Perm.sumCongr α' β') x y) :
    sumSideComp σ α' τ β' x = sumSideComp σ α' τ β' y := by
  have key := compSetoid_le (Setoid.ker (sumSideComp σ α' τ β'))
    (fun z => by
      rw [Setoid.ker_def]
      rcases z with a | b
      · exact congrArg Sum.inl (Quotient.sound (compSetoid_left σ α' a))
      · exact congrArg Sum.inr (Quotient.sound (compSetoid_left τ β' b)))
    (fun z => by
      rw [Setoid.ker_def]
      rcases z with a | b
      · exact congrArg Sum.inl (Quotient.sound (compSetoid_right σ α' a))
      · exact congrArg Sum.inr (Quotient.sound (compSetoid_right τ β' b))) h
  rwa [Setoid.ker_def] at key

theorem compSetoid_sumCongr_inl {σ α' : Perm α} {τ β' : Perm β} {a b : α} :
    compSetoid (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inl a) (Sum.inl b) ↔
      compSetoid σ α' a b := by
  constructor
  · intro h
    exact Quotient.exact (Sum.inl.inj (sumSideComp_of_compSetoid h))
  · intro h
    have key := compSetoid_le
      (Setoid.comap Sum.inl (compSetoid (Perm.sumCongr σ τ) (Perm.sumCongr α' β')))
      (fun z => by
        rw [Setoid.comap_rel]
        exact compSetoid_left (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inl z))
      (fun z => by
        rw [Setoid.comap_rel]
        exact compSetoid_right (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inl z)) h
    rwa [Setoid.comap_rel] at key

theorem compSetoid_sumCongr_inr {σ α' : Perm α} {τ β' : Perm β} {a b : β} :
    compSetoid (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inr a) (Sum.inr b) ↔
      compSetoid τ β' a b := by
  constructor
  · intro h
    exact Quotient.exact (Sum.inr.inj (sumSideComp_of_compSetoid h))
  · intro h
    have key := compSetoid_le
      (Setoid.comap Sum.inr (compSetoid (Perm.sumCongr σ τ) (Perm.sumCongr α' β')))
      (fun z => by
        rw [Setoid.comap_rel]
        exact compSetoid_left (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inr z))
      (fun z => by
        rw [Setoid.comap_rel]
        exact compSetoid_right (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inr z)) h
    rwa [Setoid.comap_rel] at key

theorem not_compSetoid_sumCongr {σ α' : Perm α} {τ β' : Perm β} (a : α) (b : β) :
    ¬ compSetoid (Perm.sumCongr σ τ) (Perm.sumCongr α' β') (Sum.inl a) (Sum.inr b) := fun h =>
  Sum.inl_ne_inr (sumSideComp_of_compSetoid h)

theorem cycleCount_sumCongr [Finite α] [Finite β] (σ : Perm α) (τ : Perm β) :
    cycleCount (Perm.sumCongr σ τ) = cycleCount σ + cycleCount τ := by
  unfold cycleCount
  rw [numClasses_sum _ (fun a b => not_sameCycle_sumCongr a b)]
  congr 1
  · exact numClasses_congr fun a b => by
      rw [Setoid.comap_rel]; exact sameCycle_sumCongr_inl
  · exact numClasses_congr fun a b => by
      rw [Setoid.comap_rel]; exact sameCycle_sumCongr_inr

theorem numComponents_sumCongr [Finite α] [Finite β] (σ α' : Perm α) (τ β' : Perm β) :
    numComponents (Perm.sumCongr σ τ) (Perm.sumCongr α' β') =
      numComponents σ α' + numComponents τ β' := by
  unfold numComponents
  rw [numClasses_sum _ (fun a b => not_compSetoid_sumCongr a b)]
  congr 1
  · exact numClasses_congr fun a b => by
      rw [Setoid.comap_rel]; exact compSetoid_sumCongr_inl
  · exact numClasses_congr fun a b => by
      rw [Setoid.comap_rel]; exact compSetoid_sumCongr_inr

theorem eulerDefect_sumCongr [Finite α] [Finite β] (σ α' : Perm α) (τ β' : Perm β) :
    eulerDefect (Perm.sumCongr σ τ) (Perm.sumCongr α' β') =
      eulerDefect σ α' + eulerDefect τ β' := by
  unfold eulerDefect
  rw [Perm.sumCongr_mul, Nat.card_sum, numComponents_sumCongr, cycleCount_sumCongr,
    cycleCount_sumCongr, cycleCount_sumCongr]
  push_cast
  ring

end Sum

theorem sameCycle_of_agree_until {X Y : Type*} [Finite X] {π : Perm X} {φ : Perm Y} (f : X → Y)
    {z0 : X} (hf : ∀ z, z ≠ z0 → φ (f z) = f (π z)) {a : X} (ha : SameCycle π a z0) :
    SameCycle φ (f a) (f z0) := by
  classical
  have := Fintype.ofFinite X
  have hex : ∃ n : ℕ, (π ^ n) a = z0 := by
    obtain ⟨i, -, hi⟩ := ha.exists_pow_eq'
    exact ⟨i, hi⟩
  let n := Nat.find hex
  have hn : (π ^ n) a = z0 := Nat.find_spec hex
  have hmin : ∀ j < n, (π ^ j) a ≠ z0 := fun j hj => Nat.find_min hex hj
  have key : ∀ j ≤ n, (φ ^ j) (f a) = f ((π ^ j) a) := by
    intro j
    induction j with
    | zero => intro; simp
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega), hf _ (hmin j (by omega)), pow_succ',
        Perm.mul_apply]
  exact ⟨n, by rw [zpow_natCast, key n le_rfl, hn]⟩

theorem cycleCount_removeFromCycle {X : Type*} [DecidableEq X] [Finite X] {π : Perm X} {z : X}
    (hz : π z ≠ z) : cycleCount (removeFromCycle π z) = cycleCount π + 1 := by
  have hz' : π⁻¹ z ≠ z := fun h => hz (by
    have := congrArg π h
    simp only [perm_apply_inv_self] at this
    exact this.symm)
  exact cycleCount_mul_swap_of_sameCycle hz' (sameCycle_inv_apply_self π z)

theorem mulSwap_preserves {X β : Type*} [DecidableEq X] (F : X → β) {π : Perm X}
    (hF : ∀ w, F (π w) = F w) {a b : X} (hab : F a = F b) (w : X) :
    F ((π * swap a b) w) = F w := by
  rw [Perm.mul_apply, hF]
  by_cases hwa : w = a
  · rw [hwa, swap_apply_left, hab]
  by_cases hwb : w = b
  · rw [hwb, swap_apply_right, hab]
  rw [swap_apply_of_ne_of_ne hwa hwb]

theorem natCard_or_add_and {X : Type*} [Finite X] (P Q : X → Prop) :
    Nat.card {x // P x ∨ Q x} + Nat.card {x // P x ∧ Q x} =
      Nat.card {x // P x} + Nat.card {x // Q x} := by
  classical
  have := Fintype.ofFinite X
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.filter_or, Finset.filter_and, Finset.card_union_add_card_inter]

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/Glue.lean
section

namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

theorem isPlanar_of_hypermap_sub {D : Type*} [Finite D] {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : D → Prop) (σ α : Perm D)
    (hfix : ∀ x, ¬ P x → σ x = x ∧ α x = x) (hdef : eulerDefect σ α ≤ 0) (τ : D → G.Dart)
    (hα : ∀ x, P x → τ (α x) = (τ x).symm) (hσ : ∀ x, P x → (τ (σ x)).fst = (τ x).fst)
    (hinj : ∀ x y, P x → P y → τ x = τ y → x = y) (hsurj : ∀ e, ∃ x, P x ∧ τ x = e)
    (hc : cycleCount σ ≤ Nat.card {v // ∃ u, G.Adj v u} + Nat.card {x // ¬ P x}) :
    IsPlanar G := by
  classical
  have hP : ∀ (π : Perm D), (∀ x, ¬ P x → π x = x) → ∀ x, P (π x) ↔ P x := by
    intro π hπ x
    constructor
    · intro h
      by_contra hx
      rw [hπ x hx] at h
      exact hx h
    · intro h
      by_contra hx
      have : π (π x) = π x := hπ _ hx
      exact hx (by rw [π.injective this]; exact h)
  have hσP := hP σ (fun x hx => (hfix x hx).1)
  have hαP := hP α (fun x hx => (hfix x hx).2)
  have hσ' : ofSubtype (σ.subtypePerm hσP) = σ :=
    ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (hfix x h).1)
  have hα' : ofSubtype (α.subtypePerm hαP) = α :=
    ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (hfix x h).2)
  refine isPlanar_of_hypermap (σ.subtypePerm hσP) (α.subtypePerm hαP) ?_
    (fun x => τ x.1) ⟨fun x y h => Subtype.ext (hinj _ _ x.2 y.2 h), fun e => ?_⟩
    (fun x => hα x.1 x.2) (fun x => hσ x.1 x.2) ?_
  · rw [← eulerDefect_ofSubtype, hσ', hα']
    exact hdef
  · obtain ⟨x, hx, rfl⟩ := hsurj e
    exact ⟨⟨x, hx⟩, rfl⟩
  · have := cycleCount_ofSubtype P (σ.subtypePerm hσP)
    rw [hσ'] at this
    omega

variable {V : Type*} [Finite V] [DecidableEq V]

section Glue

variable {GA GB : SimpleGraph V}

def sumDart : GA.Dart ⊕ GB.Dart → (GA ⊔ GB).Dart :=
  Sum.elim (fun d => ⟨d.toProd, (SimpleGraph.sup_adj _ _ _ _).2 (Or.inl d.adj)⟩)
    (fun d => ⟨d.toProd, (SimpleGraph.sup_adj _ _ _ _).2 (Or.inr d.adj)⟩)

omit [Finite V] [DecidableEq V] in
theorem sumDart_toProd (x : GA.Dart ⊕ GB.Dart) :
    (sumDart x).toProd =
      Sum.elim (fun d : GA.Dart => d.toProd) (fun d : GB.Dart => d.toProd) x := by
  rcases x with d | d <;> rfl

omit [Finite V] [DecidableEq V] in
theorem sumDart_symm (x : GA.Dart ⊕ GB.Dart) :
    sumDart (Perm.sumCongr (dartSymm GA) (dartSymm GB) x) = (sumDart x).symm := by
  rcases x with d | d <;> rfl

omit [Finite V] [DecidableEq V] in
theorem sumDart_surj (e : (GA ⊔ GB).Dart) : ∃ x, sumDart x = e := by
  rcases (SimpleGraph.sup_adj _ _ _ _).1 e.adj with h | h
  · exact ⟨Sum.inl ⟨e.toProd, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨e.toProd, h⟩, rfl⟩

omit [DecidableEq V] in
theorem natCard_nonisolated_sup :
    Nat.card {v // ∃ u, GA.Adj v u} + Nat.card {v // ∃ u, GB.Adj v u} =
      Nat.card {v // ∃ u, (GA ⊔ GB).Adj v u} +
        Nat.card {v // (∃ u, GA.Adj v u) ∧ (∃ u, GB.Adj v u)} := by
  rw [← natCard_or_add_and]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by
    simp only [SimpleGraph.sup_adj]
    exact ⟨fun h => h.elim (fun ⟨u, hu⟩ => ⟨u, Or.inl hu⟩) (fun ⟨u, hu⟩ => ⟨u, Or.inr hu⟩),
      fun ⟨u, hu⟩ => hu.elim (fun h => Or.inl ⟨u, h⟩) (fun h => Or.inr ⟨u, h⟩)⟩)

end Glue

section Glue2

variable {GA GB : SimpleGraph V} {A B : Finset V} (hA : ∀ u v, GA.Adj u v → u ∈ A)
  (hB : ∀ u v, GB.Adj u v → u ∈ B)
include hA hB

omit [Finite V] in
theorem mem_inter_of_toProd_eq {a : GA.Dart} {b : GB.Dart} (h : a.toProd = b.toProd) :
    a.fst ∈ A ∩ B ∧ a.snd ∈ A ∩ B := by
  have h1 : a.fst = b.fst := congrArg Prod.fst h
  have h2 : a.snd = b.snd := congrArg Prod.snd h
  refine ⟨Finset.mem_inter.2 ⟨hA _ _ a.adj, h1 ▸ hB _ _ b.adj⟩,
    Finset.mem_inter.2 ⟨hA _ _ a.adj.symm, h2 ▸ hB _ _ b.adj.symm⟩⟩

theorem isPlanar_sup_of_le_one (MA : PlaneMap GA) (MB : PlaneMap GB)
    (h1 : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p = q) : IsPlanar (GA ⊔ GB) := by
  classical
  have := Fintype.ofFinite V
  set σ0 := Perm.sumCongr MA.rot MB.rot with hσ0
  set α0 := Perm.sumCongr (dartSymm GA) (dartSymm GB) with hα0
  have hdef0 : eulerDefect σ0 α0 = 0 := by
    rw [hσ0, hα0, eulerDefect_sumCongr, MA.eulerDefect_eq_zero, MB.eulerDefect_eq_zero,
      add_zero]
  have hF0 : ∀ x, (sumDart (σ0 x)).fst = (sumDart x).fst := by
    rintro (d | d)
    · exact MA.isRotationSystem.fst_apply d
    · exact MB.isRotationSystem.fst_apply d
  have hc0 : cycleCount σ0 = Nat.card {v // ∃ u, GA.Adj v u} + Nat.card {v // ∃ u, GB.Adj v u} := by
    rw [hσ0, cycleCount_sumCongr, cycleCount_eq_card_nonisolated MA.isRotationSystem,
      cycleCount_eq_card_nonisolated MB.isRotationSystem]
  have hnon := natCard_nonisolated_sup (GA := GA) (GB := GB)
  have hcommon : ∀ v, (∃ u, GA.Adj v u) → (∃ u, GB.Adj v u) → v ∈ A ∩ B :=
    fun v ⟨u, hu⟩ ⟨u', hu'⟩ => Finset.mem_inter.2 ⟨hA v u hu, hB v u' hu'⟩
  have hinj : ∀ x y : GA.Dart ⊕ GB.Dart, sumDart x = sumDart y → x = y := by
    rintro (a | b) (a' | b') h <;> have h' := congrArg SimpleGraph.Dart.toProd h
    · exact congrArg Sum.inl ((SimpleGraph.Dart.ext_iff _ _).2 h')
    · exfalso
      obtain ⟨k1, k2⟩ := mem_inter_of_toProd_eq hA hB (a := a) (b := b') h'
      exact a.adj.ne (h1 _ k1 _ k2)
    · exfalso
      obtain ⟨k1, k2⟩ := mem_inter_of_toProd_eq hA hB (a := a') (b := b) h'.symm
      exact a'.adj.ne (h1 _ k1 _ k2)
    · exact congrArg Sum.inr ((SimpleGraph.Dart.ext_iff _ _).2 h')
  have hsurj : ∀ e : (GA ⊔ GB).Dart, ∃ x, True ∧ sumDart x = e := fun e => by
    obtain ⟨x, hx⟩ := sumDart_surj e
    exact ⟨x, trivial, hx⟩
  by_cases hu : ∃ (dA : GA.Dart) (dB : GB.Dart), dA.fst = dB.fst
  · obtain ⟨dA, dB, hfst⟩ := hu
    refine isPlanar_of_hypermap_sub (fun _ => True) (σ0 * swap (Sum.inl dA) (Sum.inr dB)) α0
      (fun x hx => absurd trivial hx) ?_ sumDart (fun x _ => sumDart_symm x)
      (fun x _ => mulSwap_preserves (fun x => (sumDart x).fst) hF0
        (a := Sum.inl dA) (b := Sum.inr dB) hfst x)
      (fun x y _ _ h => hinj x y h) hsurj ?_
    · rw [eulerDefect_mulSwap_merge_of_not_rel (not_compSetoid_sumCongr dA dB), hdef0]
    · have hc := cycleCount_mul_swap_of_not_sameCycle (π := σ0) (not_sameCycle_sumCongr dA dB)
      have hcom : Nat.card {v // (∃ u, GA.Adj v u) ∧ (∃ u, GB.Adj v u)} ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => Subtype.ext
          (h1 _ (hcommon _ a.2.1 a.2.2) _ (hcommon _ b.2.1 b.2.2))⟩
      omega
  · push Not at hu
    refine isPlanar_of_hypermap_sub (fun _ => True) σ0 α0 (fun x hx => absurd trivial hx)
      hdef0.le sumDart (fun x _ => sumDart_symm x) (fun x _ => hF0 x)
      (fun x y _ _ h => hinj x y h) hsurj ?_
    have : IsEmpty {v // (∃ u, GA.Adj v u) ∧ (∃ u, GB.Adj v u)} :=
      ⟨fun ⟨v, ⟨u, h⟩, ⟨u', h'⟩⟩ => hu ⟨(v, u), h⟩ ⟨(v, u'), h'⟩ rfl⟩
    have hcom : Nat.card {v // (∃ u, GA.Adj v u) ∧ (∃ u, GB.Adj v u)} = 0 := Nat.card_of_isEmpty
    omega

theorem isPlanar_sup_of_two (MA : PlaneMap GA) (MB : PlaneMap GB) {u v : V} (huv : u ≠ v)
    (hK : A ∩ B = {u, v}) (hAuv : GA.Adj u v) (hBuv : GB.Adj u v) : IsPlanar (GA ⊔ GB) := by
  classical
  have := Fintype.ofFinite V
  set σ0 := Perm.sumCongr MA.rot MB.rot with hσ0
  set α0 := Perm.sumCongr (dartSymm GA) (dartSymm GB) with hα0
  have hdef0 : eulerDefect σ0 α0 = 0 := by
    rw [hσ0, hα0, eulerDefect_sumCongr, MA.eulerDefect_eq_zero, MB.eulerDefect_eq_zero,
      add_zero]
  let F : GA.Dart ⊕ GB.Dart → V := fun x => (sumDart x).fst
  have hF0 : ∀ x, F (σ0 x) = F x := by
    rintro (d | d)
    · exact MA.isRotationSystem.fst_apply d
    · exact MB.isRotationSystem.fst_apply d
  have hc0 : cycleCount σ0 = Nat.card {v // ∃ u, GA.Adj v u} + Nat.card {v // ∃ u, GB.Adj v u} := by
    rw [hσ0, cycleCount_sumCongr, cycleCount_eq_card_nonisolated MA.isRotationSystem,
      cycleCount_eq_card_nonisolated MB.isRotationSystem]
  have hnon := natCard_nonisolated_sup (GA := GA) (GB := GB)
  have hcommon : ∀ v, (∃ u, GA.Adj v u) → (∃ u, GB.Adj v u) → v ∈ A ∩ B :=
    fun v ⟨u, hu⟩ ⟨u', hu'⟩ => Finset.mem_inter.2 ⟨hA v u hu, hB v u' hu'⟩
  let pA : GA.Dart := ⟨(u, v), hAuv⟩
  let pB : GB.Dart := ⟨(u, v), hBuv⟩
  have hσ0l : ∀ d, σ0 (Sum.inl d) = Sum.inl (MA.rot d) := fun d => rfl
  have hσ0r : ∀ d, σ0 (Sum.inr d) = Sum.inr (MB.rot d) := fun d => rfl
  have hα0l : ∀ d, α0 (Sum.inl d) = Sum.inl d.symm := fun d => rfl
  have hα0r : ∀ d, α0 (Sum.inr d) = Sum.inr d.symm := fun d => rfl
  have hne_of_F : ∀ x y, F x ≠ F y → x ≠ y := fun x y h e => h (e ▸ rfl)
  set p : GA.Dart ⊕ GB.Dart := Sum.inl (MA.rot⁻¹ pA.symm) with hp
  set q : GA.Dart ⊕ GB.Dart := Sum.inr (MB.rot⁻¹ pB.symm) with hq
  have hFp : F p = v := by
    change (MA.rot⁻¹ pA.symm).fst = v
    rw [MA.fst_rot_inv]
    rfl
  have hFq : F q = v := by
    change (MB.rot⁻¹ pB.symm).fst = v
    rw [MB.fst_rot_inv]
    rfl
  have hFpA : F (Sum.inl pA) = u := rfl
  have hFpB : F (Sum.inr pB) = u := rfl
  have hFqB : F (Sum.inr pB.symm) = v := rfl
  set σ1 := σ0 * swap (Sum.inl pA) (Sum.inr pB) with hσ1
  set σ2 := σ1 * swap p q with hσ2
  set σ3 := removeFromCycle σ2 (Sum.inr pB) with hσ3
  set σ4 := removeFromCycle σ3 (Sum.inr pB.symm) with hσ4
  set α4 := α0 * swap (Sum.inr pB) (Sum.inr pB.symm) with hα4
  have hF1 : ∀ x, F (σ1 x) = F x := mulSwap_preserves F hF0 (by rw [hFpA, hFpB])
  have hF2 : ∀ x, F (σ2 x) = F x := mulSwap_preserves F hF1 (by rw [hFp, hFq])
  have hF3 : ∀ x, F (σ3 x) = F x := removeFromCycle_preserves F hF2 _
  have hF4 : ∀ x, F (σ4 x) = F x := removeFromCycle_preserves F hF3 _
  have e1 : ∀ x, x ≠ Sum.inl pA → x ≠ Sum.inr pB → σ1 x = σ0 x := fun x h1 h2 => by
    rw [hσ1, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have e1pA : σ1 (Sum.inl pA) = Sum.inr (MB.rot pB) := by
    rw [hσ1, Perm.mul_apply, swap_apply_left]
    rfl
  have e1pB : σ1 (Sum.inr pB) = Sum.inl (MA.rot pA) := by
    rw [hσ1, Perm.mul_apply, swap_apply_right]
    rfl
  have hp1 : p ≠ Sum.inl pA := hne_of_F _ _ (by rw [hFp, hFpA]; exact huv.symm)
  have hp2 : p ≠ Sum.inr pB := Sum.inl_ne_inr
  have hq1 : q ≠ Sum.inl pA := Sum.inr_ne_inl
  have hq2 : q ≠ Sum.inr pB := hne_of_F _ _ (by rw [hFq, hFpB]; exact huv.symm)
  have e1p : σ1 p = Sum.inl pA.symm := by
    rw [e1 p hp1 hp2, hp, hσ0l, perm_apply_inv_self]
  have e1q : σ1 q = Sum.inr pB.symm := by
    rw [e1 q hq1 hq2, hq, hσ0r, perm_apply_inv_self]

  have hd1 : eulerDefect σ1 α0 = 0 := by
    rw [hσ1, eulerDefect_mulSwap_merge_of_not_rel (not_compSetoid_sumCongr pA pB), hdef0]
  set φ1 := σ1 * α0 with hφ1
  have hφp : φ1 (α0⁻¹ p) = Sum.inl pA.symm := by
    rw [hφ1, Perm.mul_apply, perm_apply_inv_self, e1p]
  have hφq : φ1 (α0⁻¹ q) = Sum.inr pB.symm := by
    rw [hφ1, Perm.mul_apply, perm_apply_inv_self, e1q]
  have hφqA : φ1 (Sum.inl pA.symm) = Sum.inr (MB.facePerm pB.symm) := by
    rw [hφ1, Perm.mul_apply, hα0l, SimpleGraph.Dart.symm_symm, e1pA, PlaneMap.facePerm_apply,
      SimpleGraph.Dart.symm_symm]
  have hagree : ∀ z, z ≠ pB.symm → φ1 (Sum.inr z) = Sum.inr (MB.facePerm z) := by
    intro z hz
    have hz' : Sum.inr z.symm ≠ (Sum.inr pB : GA.Dart ⊕ GB.Dart) := by
      intro h
      apply hz
      rw [← Sum.inr.inj h, SimpleGraph.Dart.symm_symm]
    rw [hφ1, Perm.mul_apply, hα0r, e1 _ Sum.inr_ne_inl hz', hσ0r, PlaneMap.facePerm_apply]
  have hseg : SameCycle φ1 (Sum.inr (MB.facePerm pB.symm)) (Sum.inr pB.symm) :=
    sameCycle_of_agree_until Sum.inr hagree (sameCycle_apply_left.2 (SameCycle.refl _ _))
  have hface : SameCycle φ1 (α0⁻¹ p) (α0⁻¹ q) := by
    have a1 : SameCycle φ1 (α0⁻¹ p) (Sum.inl pA.symm) := by
      rw [← hφp]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    have a2 : SameCycle φ1 (Sum.inl pA.symm) (Sum.inr (MB.facePerm pB.symm)) := by
      rw [← hφqA]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    have a3 : SameCycle φ1 (α0⁻¹ q) (Sum.inr pB.symm) := by
      rw [← hφq]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    exact a1.trans (a2.trans (hseg.trans a3.symm))
  have hd2 : eulerDefect σ2 α0 ≤ 0 :=
    (eulerDefect_mulSwap_le_of_face Sum.inl_ne_inr hface).trans hd1.le
  have hBne : (Sum.inr pB : GA.Dart ⊕ GB.Dart) ≠ Sum.inr pB.symm :=
    hne_of_F _ _ (by rw [hFpB, hFqB]; exact huv)
  have hd4 : eulerDefect σ4 α4 ≤ 0 :=
    (eulerDefect_mul_swap_right hBne ⟨1, by rw [zpow_one, hα0r]⟩).trans
      ((eulerDefect_removeFromCycle _ _ _).trans ((eulerDefect_removeFromCycle _ _ _).trans hd2))

  let P : GA.Dart ⊕ GB.Dart → Prop := fun x => x ≠ Sum.inr pB ∧ x ≠ Sum.inr pB.symm
  have hfix : ∀ x, ¬ P x → σ4 x = x ∧ α4 x = x := by
    intro x hx
    have hx' : x = Sum.inr pB ∨ x = Sum.inr pB.symm := by
      by_contra h
      push Not at h
      exact hx h
    rcases hx' with rfl | rfl
    · refine ⟨removeFromCycle_fix (removeFromCycle_apply_self _ _) hBne, ?_⟩
      rw [hα4, Perm.mul_apply, swap_apply_left, hα0r, SimpleGraph.Dart.symm_symm]
    · refine ⟨removeFromCycle_apply_self _ _, ?_⟩
      rw [hα4, Perm.mul_apply, swap_apply_right, hα0r]
  have hα : ∀ x, P x → sumDart (α4 x) = (sumDart x).symm := by
    intro x hx
    rw [hα4, Perm.mul_apply, swap_apply_of_ne_of_ne hx.1 hx.2]
    exact sumDart_symm x
  have hinj : ∀ x y, P x → P y → sumDart x = sumDart y → x = y := by
    have key : ∀ (a : GA.Dart) (b : GB.Dart), a.toProd = b.toProd → b = pB ∨ b = pB.symm := by
      intro a b h
      obtain ⟨k1, k2⟩ := mem_inter_of_toProd_eq hA hB h
      rw [hK, Finset.mem_insert, Finset.mem_singleton] at k1 k2
      have h1 : a.fst = b.fst := congrArg Prod.fst h
      have h2 : a.snd = b.snd := congrArg Prod.snd h
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
      · exact absurd (k1.trans k2.symm) a.adj.ne
      · left
        exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (h1 ▸ k1) (h2 ▸ k2))
      · right
        exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext (h1 ▸ k1) (h2 ▸ k2))
      · exact absurd (k1.trans k2.symm) a.adj.ne
    rintro (a | b) (a' | b') hx hy h <;> have h' := congrArg SimpleGraph.Dart.toProd h
    · exact congrArg Sum.inl ((SimpleGraph.Dart.ext_iff _ _).2 h')
    · rcases key a b' h' with rfl | rfl
      · exact absurd rfl hy.1
      · exact absurd rfl hy.2
    · rcases key a' b h'.symm with rfl | rfl
      · exact absurd rfl hx.1
      · exact absurd rfl hx.2
    · exact congrArg Sum.inr ((SimpleGraph.Dart.ext_iff _ _).2 h')
  have hsurj : ∀ e : (GA ⊔ GB).Dart, ∃ x, P x ∧ sumDart x = e := by
    intro e
    by_cases hAe : GA.Adj e.fst e.snd
    · exact ⟨Sum.inl ⟨e.toProd, hAe⟩, ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩, rfl⟩
    · have hBe : GB.Adj e.fst e.snd := ((SimpleGraph.sup_adj _ _ _ _).1 e.adj).resolve_left hAe
      refine ⟨Sum.inr ⟨e.toProd, hBe⟩, ⟨fun h => ?_, fun h => ?_⟩, rfl⟩
      · have := congrArg SimpleGraph.Dart.toProd (Sum.inr.inj h)
        apply hAe
        rw [show e.fst = u from congrArg Prod.fst this, show e.snd = v from congrArg Prod.snd this]
        exact hAuv
      · have := congrArg SimpleGraph.Dart.toProd (Sum.inr.inj h)
        apply hAe
        rw [show e.fst = v from congrArg Prod.fst this, show e.snd = u from congrArg Prod.snd this]
        exact hAuv.symm

  have c1 : cycleCount σ1 + 1 = cycleCount σ0 :=
    cycleCount_mul_swap_of_not_sameCycle (π := σ0) (not_sameCycle_sumCongr pA pB)
  have hnsc : ¬ SameCycle σ1 p q := by
    let g : GA.Dart ⊕ GB.Dart → V × Bool :=
      fun x => (F x, if F x = v then Sum.isLeft x else true)
    have hg : ∀ x, g (σ1 x) = g x := by
      intro x
      refine Prod.ext (hF1 x) ?_
      change (if F (σ1 x) = v then Sum.isLeft (σ1 x) else true) =
        (if F x = v then Sum.isLeft x else true)
      rw [hF1 x]
      split_ifs with hx
      · have hx1 : x ≠ Sum.inl pA := hne_of_F _ _ (by rw [hx, hFpA]; exact huv.symm)
        have hx2 : x ≠ Sum.inr pB := hne_of_F _ _ (by rw [hx, hFpB]; exact huv.symm)
        rw [e1 x hx1 hx2]
        rcases x with d | d <;> rfl
      · rfl
    intro h
    have := sameCycle_of_step (Setoid.ker g) (fun z => by rw [Setoid.ker_def]; exact (hg z).symm) h
    rw [Setoid.ker_def] at this
    have h2 := congrArg Prod.snd this
    change (if F p = v then Sum.isLeft p else true) = (if F q = v then Sum.isLeft q else true)
      at h2
    simp only [hFp, hFq] at h2
    exact Bool.noConfusion h2
  have c2 : cycleCount σ2 + 1 = cycleCount σ1 := cycleCount_mul_swap_of_not_sameCycle hnsc
  have hpBp : (Sum.inr pB : GA.Dart ⊕ GB.Dart) ≠ p := Sum.inr_ne_inl
  have hpBq : (Sum.inr pB : GA.Dart ⊕ GB.Dart) ≠ q := fun h => hq2 h.symm
  have e2pB : σ2 (Sum.inr pB) = Sum.inl (MA.rot pA) := by
    rw [hσ2, Perm.mul_apply, swap_apply_of_ne_of_ne hpBp hpBq, e1pB]
  have c3 : cycleCount σ3 = cycleCount σ2 + 1 :=
    cycleCount_removeFromCycle (by rw [e2pB]; exact Sum.inl_ne_inr)
  have e2qB : σ2 (Sum.inr pB.symm) ≠ Sum.inr pB.symm := by
    by_cases hqq : (Sum.inr pB.symm : GA.Dart ⊕ GB.Dart) = q
    · rw [hqq, hσ2, Perm.mul_apply, swap_apply_right, e1p]
      exact Sum.inl_ne_inr
    · have hqp : (Sum.inr pB.symm : GA.Dart ⊕ GB.Dart) ≠ p := Sum.inr_ne_inl
      rw [hσ2, Perm.mul_apply, swap_apply_of_ne_of_ne hqp hqq,
        e1 _ Sum.inr_ne_inl (fun h => hBne h.symm), hσ0r]
      intro h
      apply hqq
      rw [hq]
      congr 1
      have h' := Sum.inr.inj h
      rw [Perm.eq_inv_iff_eq, h']
  have c4 : cycleCount σ4 = cycleCount σ3 + 1 := by
    refine cycleCount_removeFromCycle ?_
    rw [hσ3, removeFromCycle_apply _ (fun h => hBne h.symm)]
    have : σ2 (Sum.inr pB.symm) ≠ Sum.inr pB :=
      hne_of_F _ _ (by rw [hF2, hFqB, hFpB]; exact huv.symm)
    rw [if_neg this]
    exact e2qB
  have hcom : Nat.card {v // (∃ u, GA.Adj v u) ∧ (∃ u, GB.Adj v u)} ≤ 2 := by
    have h := Nat.card_le_card_of_injective
      (fun w : {v // (∃ u, GA.Adj v u) ∧ (∃ u, GB.Adj v u)} =>
        (⟨w.1, hcommon _ w.2.1 w.2.2⟩ : ↥(A ∩ B)))
      (fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
    have h2 : Nat.card ↥(A ∩ B) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hK, Finset.card_pair huv]
    omega
  have hout : 2 ≤ Nat.card {x // ¬ P x} := by
    have h := Nat.card_le_card_of_injective
      (fun b : Bool => (cond b ⟨Sum.inr pB, fun h => h.1 rfl⟩ ⟨Sum.inr pB.symm, fun h => h.2 rfl⟩ :
        {x // ¬ P x}))
      (by
        intro a b h
        cases a <;> cases b
        · rfl
        · exact absurd (congrArg Subtype.val h) (fun e => hBne e.symm)
        · exact absurd (congrArg Subtype.val h) hBne
        · rfl)
    simpa using h
  refine isPlanar_of_hypermap_sub P σ4 α4 hfix hd4 sumDart hα (fun x _ => hF4 x) hinj hsurj ?_
  omega

end Glue2

end LeanPool.K5MinorFreeChoosability

end

-- Reference module LeanPool/K5MinorFreeChoosability/Wagner/WagnerA.lean
section

namespace LeanPool.K5MinorFreeChoosability

variable {V : Type*}

theorem IsPlanar.mono [Finite V] {G G' : SimpleGraph V} (hG : IsPlanar G') (hle : G ≤ G') :
    IsPlanar G :=
  hG.of_isMinor (IsMinor.mono ⟨MinorModel.ofIso SimpleGraph.Iso.refl⟩ hle)

theorem k5MinorFree_pieceGraph_of_clique {H : SimpleGraph V} {A K : Finset V}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (hH : K5MinorFree H) :
    K5MinorFree (pieceGraph H A K) := by
  unfold K5MinorFree at hH ⊢
  rw [cliqueMinorFree_iff_not_isMinor] at hH ⊢
  refine fun h => hH (h.mono fun u v huv => ?_)
  obtain ⟨-, -, h | ⟨hu, hv, hne⟩⟩ := huv
  · exact h
  · exact hK u hu v hv hne

variable [DecidableEq V]

theorem isMinor_of_isMinor_pieceGraph_of_path {W : Type*} {K : SimpleGraph W}
    (hK : ∀ w, ∃ w', K.Adj w w') {H : SimpleGraph V} {A : Finset V} {x y : V}
    (hxy : x ≠ y) (C : Finset V) (hCA : Disjoint C A) (hC : ConnSet H ↑C)
    (hCx : Touch H C {x}) (hCy : Touch H C {y}) (h : IsMinor K (pieceGraph H A {x, y})) :
    IsMinor K H := by
  let φ : V → Finset V := fun v => if v = x then insert x C else {v}
  have hφx : φ x = insert x C := by simp [φ]
  have hφ : ∀ v, v ≠ x → φ v = {v} := fun v hv => by simp [φ, hv]
  have hmem : ∀ v, v ∈ φ v := fun v => by
    by_cases hv : v = x
    · subst hv; simp [hφx]
    · simp [hφ v hv]
  refine isMinor_of_transport hK (↑A)
    (fun u v (huv : (pieceGraph H A {x, y}).Adj u v) => huv.1) φ
    (fun v hv => ?_) (fun v hv w hw hvw => ?_) (fun v w hvw => ?_) h
  · by_cases hvx : v = x
    · subst hvx
      rw [hφx, Finset.coe_insert]
      obtain ⟨c, hc, x', hx', hcx⟩ := hCx
      rw [Finset.mem_singleton] at hx'
      subst hx'
      exact hC.insert_adj hc hcx.symm
    · rw [hφ v hvx, Finset.coe_singleton]; exact connSet_singleton H v
  · have hvC : ∀ u ∈ (↑A : Set V), u ∉ C := fun u hu huC =>
      Finset.disjoint_left.1 hCA huC (by exact_mod_cast hu)
    by_cases hvx : v = x
    · subst hvx
      have hwx : w ≠ v := Ne.symm hvw
      rw [hφx, hφ w hwx]
      simp [hwx, hvC w hw]
    · by_cases hwx : w = x
      · subst hwx
        rw [hφx, hφ v hvx]
        simp [hvx, hvC v hv]
      · rw [hφ v hvx, hφ w hwx]; simpa using hvw
  · obtain ⟨-, -, hadj | ⟨hv, hw, hne⟩⟩ := hvw
    · exact ⟨v, hmem v, w, hmem w, hadj⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with hv | hv <;> rcases hw with hw | hw
      · exact absurd (hv.trans hw.symm) hne
      · obtain ⟨c, hc, y', hy', hcy⟩ := hCy
        rw [Finset.mem_singleton] at hy'
        refine ⟨c, ?_, w, hmem w, ?_⟩
        · rw [hv, hφx]; exact Finset.mem_insert_of_mem hc
        · rw [hw, ← hy']; exact hcy
      · obtain ⟨c, hc, y', hy', hcy⟩ := hCy
        rw [Finset.mem_singleton] at hy'
        refine ⟨v, hmem v, c, ?_, ?_⟩
        · rw [hw, hφx]; exact Finset.mem_insert_of_mem hc
        · rw [hv, ← hy']; exact hcy.symm
      · exact absurd (hv.trans hw.symm) hne

theorem k5MinorFree_pieceGraph_of_path {H : SimpleGraph V} {A : Finset V} {x y : V}
    (hxy : x ≠ y) (C : Finset V) (hCA : Disjoint C A) (hC : ConnSet H ↑C)
    (hCx : Touch H C {x}) (hCy : Touch H C {y}) (hH : K5MinorFree H) :
    K5MinorFree (pieceGraph H A {x, y}) := by
  unfold K5MinorFree at hH ⊢
  rw [cliqueMinorFree_iff_not_isMinor] at hH ⊢
  exact fun h => hH (isMinor_of_isMinor_pieceGraph_of_path top_five_hasNeighbor hxy C hCA hC
    hCx hCy h)

variable [Finite V]

omit [DecidableEq V] in

theorem isPlanar_of_minorFree_aux : ∀ (n : ℕ) (H : SimpleGraph V) (S : Finset V),
    S.card = n → (∀ u v, H.Adj u v → u ∈ S) → K5MinorFree H → K33MinorFree H →
    IsPlanar H := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H S hn hS h5 hK
  by_cases hns : NoSmallSep H S
  · exact isPlanar_of_noSmallSep hS hns h5 hK

  have hex : ∃ k, ∃ A B, IsSmallSep H S A B ∧ (A ∩ B).card = k := by
    unfold NoSmallSep at hns
    push Not at hns
    obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := hns
    exact ⟨_, A, B, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  obtain ⟨A, B, hsep, hk⟩ := Nat.find_spec hex
  have hmin : ∀ A' B', IsSmallSep H S A' B' → (A ∩ B).card ≤ (A' ∩ B').card := by
    intro A' B' h'
    rw [hk]; exact Nat.find_min' hex ⟨A', B', h', rfl⟩
  obtain ⟨hcov, hcard, hnc, hAB, hBA⟩ := hsep
  have hSA : A ⊆ S := hcov ▸ Finset.subset_union_left
  have hSB : B ⊆ S := hcov ▸ Finset.subset_union_right
  set K := A ∩ B with hKdef

  have hpieces : (K5MinorFree (pieceGraph H A K) ∧ K33MinorFree (pieceGraph H A K)) ∧
      (K5MinorFree (pieceGraph H B K) ∧ K33MinorFree (pieceGraph H B K)) := by
    by_cases hcl : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v
    · exact ⟨⟨k5MinorFree_pieceGraph_of_clique hcl h5, k33MinorFree_pieceGraph_of_clique hcl hK⟩,
        ⟨k5MinorFree_pieceGraph_of_clique hcl h5, k33MinorFree_pieceGraph_of_clique hcl hK⟩⟩
    · push Not at hcl
      obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := hcl
      have hK2 : K = {x, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · rw [Finset.card_pair hxy]; exact hcard
      have hmin2 : ∀ A' B', IsSmallSep H S A' B' → 2 ≤ (A' ∩ B').card := by
        intro A' B' h'
        have := hmin A' B' h'
        rw [hK2, Finset.card_pair hxy] at this
        exact this
      obtain ⟨C, hCsub, hCconn, hCx, hCy⟩ :=
        exists_path_of_minSep ⟨hcov, hcard, hnc, hAB, hBA⟩ hK2 hmin2
      have hK2' : B ∩ A = {x, y} := by rw [Finset.inter_comm]; exact hK2
      obtain ⟨C', hC'sub, hC'conn, hC'x, hC'y⟩ :=
        exists_path_of_minSep (IsSmallSep.symm ⟨hcov, hcard, hnc, hAB, hBA⟩) hK2'
          (fun A' B' h' => hmin2 A' B' h')
      have hdA : Disjoint C A :=
        Finset.disjoint_left.2 fun w hw hwA => (Finset.mem_sdiff.1 (hCsub hw)).2 hwA
      have hdB : Disjoint C' B :=
        Finset.disjoint_left.2 fun w hw hwB => (Finset.mem_sdiff.1 (hC'sub hw)).2 hwB
      rw [hK2]
      exact ⟨⟨k5MinorFree_pieceGraph_of_path hxy C hdA hCconn hCx hCy h5,
          k33MinorFree_pieceGraph_of_path hxy C hdA hCconn hCx hCy hK⟩,
        ⟨k5MinorFree_pieceGraph_of_path hxy C' hdB hC'conn hC'x hC'y h5,
          k33MinorFree_pieceGraph_of_path hxy C' hdB hC'conn hC'x hC'y hK⟩⟩
  have hltA : A.card < n := by
    rw [← hn]
    obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.1 hBA
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSA,
      fun h => hbA (h ▸ hSB hbB)⟩)
  have hltB : B.card < n := by
    rw [← hn]
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.1 hAB
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSB,
      fun h => haB (h ▸ hSA haA)⟩)
  have hsA : ∀ u v, (pieceGraph H A K).Adj u v → u ∈ A := fun u v huv => huv.1
  have hsB : ∀ u v, (pieceGraph H B K).Adj u v → u ∈ B := fun u v huv => huv.1
  obtain ⟨MA⟩ := ih _ hltA (pieceGraph H A K) A rfl hsA hpieces.1.1 hpieces.1.2
  obtain ⟨MB⟩ := ih _ hltB (pieceGraph H B K) B rfl hsB hpieces.2.1 hpieces.2.2

  have hle : H ≤ pieceGraph H A K ⊔ pieceGraph H B K := by
    intro u v huv
    have huS := hS u v huv
    have hvS := hS v u huv.symm
    rw [← hcov] at huS hvS
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · exact Or.inl ⟨huA, hvA, Or.inl huv⟩
      · have hvB := (Finset.mem_union.1 hvS).resolve_left hvA
        by_cases huB : u ∈ B
        · exact Or.inr ⟨huB, hvB, Or.inl huv⟩
        · exact absurd huv (hnc u huA huB v hvB hvA)
    · have huB := (Finset.mem_union.1 huS).resolve_left huA
      by_cases hvB : v ∈ B
      · exact Or.inr ⟨huB, hvB, Or.inl huv⟩
      · have hvA := (Finset.mem_union.1 hvS).resolve_right hvB
        exact absurd huv.symm (hnc v hvA hvB u huB huA)
  refine IsPlanar.mono ?_ hle

  by_cases h1 : K.card ≤ 1
  · exact isPlanar_sup_of_le_one hsA hsB MA MB fun p hp q hq => Finset.card_le_one.1 h1 p hp q hq
  · obtain ⟨x, y, hxy, hxyK⟩ := Finset.card_eq_two.1 (by omega : K.card = 2)
    have hxK : x ∈ K := by rw [hxyK]; simp
    have hyK : y ∈ K := by rw [hxyK]; simp
    exact isPlanar_sup_of_two hsA hsB MA MB hxy hxyK
      ⟨(Finset.mem_inter.1 hxK).1, (Finset.mem_inter.1 hyK).1, Or.inr ⟨hxK, hyK, hxy⟩⟩
      ⟨(Finset.mem_inter.1 hxK).2, (Finset.mem_inter.1 hyK).2, Or.inr ⟨hxK, hyK, hxy⟩⟩

omit [DecidableEq V] in

theorem isPlanar_of_k5MinorFree_of_k33MinorFree (G : SimpleGraph V) (h5 : K5MinorFree G)
    (h33 : K33MinorFree G) : IsPlanar G := by
  have := Fintype.ofFinite V
  exact isPlanar_of_minorFree_aux _ G Finset.univ rfl (fun _ _ _ => Finset.mem_univ _) h5 h33

omit [DecidableEq V] in

theorem isPlanar_iff_k5MinorFree_and_k33MinorFree (G : SimpleGraph V) :
    IsPlanar G ↔ K5MinorFree G ∧ K33MinorFree G :=
  ⟨fun h => ⟨cliqueMinorFree_five_of_isPlanar h, k33MinorFree_of_isPlanar h⟩,
    fun h => isPlanar_of_k5MinorFree_of_k33MinorFree G h.1 h.2⟩

end LeanPool.K5MinorFreeChoosability

end
namespace SeparatorRotation
open SimpleGraph Equiv Equiv.Perm

private theorem exits_cycle {D : Type*} [Finite D] (r : Perm D) {a b : D}
    (h : r.SameCycle a b) (P : D → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ d, P d ∧ ¬ P (r d) := by
  classical
  by_contra noexit
  have closed {d : D} (hd : P d) : P (r d) := by
    by_contra hnd
    exact noexit ⟨d, hd, hnd⟩
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp (k : ℕ) : P ((r ^ k) a) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact closed ih
  exact hb (hn ▸ hp n)

theorem links_of_rotation {V : Type} [Finite V] (G : SimpleGraph V) (r : Perm G.Dart)
    (tail : ∀ d, (r d).fst = d.fst)
    (orbit : ∀ d e : G.Dart, d.fst = e.fst → r.SameCycle d e)
    (step : ∀ d, d.snd ≠ (r d).snd → G.Adj d.snd (r d).snd) :
    ∀ s w : V, (G.induce {x | G.Adj s x ∧ x ≠ w}).Preconnected := by
  letI : Finite G.Dart := Finite.of_injective Dart.toProd (fun a b h => Dart.ext a b h)
  intro s w
  let T : Set V := {z | G.Adj s z ∧ z ≠ w}
  intro (x : T) (y : T)
  by_contra hxy
  let a : G.Dart := ⟨(s, x.val), x.property.1⟩
  let b : G.Dart := ⟨(s, y.val), y.property.1⟩
  let P (d : G.Dart) := d.fst = s ∧
    ∃ hd : d.snd ∈ T, (G.induce T).Reachable x ⟨d.snd, hd⟩
  let Q (d : G.Dart) := d.fst = s ∧ d.snd ≠ w ∧ ¬ P d
  have ha : P a := ⟨rfl, x.property, Reachable.rfl⟩
  have hb : Q b := ⟨rfl, y.property.2, fun ⟨_, _, h⟩ => hxy h⟩
  have hPnot : ¬ P b := hb.2.2
  have hQnot : ¬ Q a := fun h => h.2.2 ha
  have stable {d : G.Dart} (ht : d.fst = s) (hd : d.snd ≠ w)
      (hrd : (r d).snd ≠ w) : P (r d) ↔ P d := by
    have ht' := (tail d).trans ht
    have hu : d.snd ∈ T := ⟨ht ▸ d.adj, hd⟩
    have hv : (r d).snd ∈ T := ⟨ht' ▸ (r d).adj, hrd⟩
    have hreach : (G.induce T).Reachable ⟨d.snd, hu⟩ ⟨(r d).snd, hv⟩ := by
      by_cases he : d.snd = (r d).snd
      · have eq : (⟨d.snd, hu⟩ : T) = ⟨(r d).snd, hv⟩ := Subtype.ext he
        rw [← eq]
      · exact (show (G.induce T).Adj ⟨d.snd, hu⟩ ⟨(r d).snd, hv⟩ from step d he).reachable
    constructor
    · rintro ⟨_, _, h⟩
      exact ⟨ht, hu, h.trans hreach.symm⟩
    · rintro ⟨_, _, h⟩
      exact ⟨ht', hv, h.trans hreach⟩
  obtain ⟨d, hd, hdr⟩ := exits_cycle r (orbit a b rfl) P ha hPnot
  obtain ⟨e, he, her⟩ := exits_cycle r (orbit b a rfl) Q hb hQnot
  have ht := hd.1
  obtain ⟨hdT, _⟩ := hd.2
  obtain ⟨ht', heW, heP⟩ := he
  have hrd : (r d).snd = w := by
    by_contra hne
    exact hdr ((stable ht hdT.2 hne).mpr hd)
  have hre : (r e).snd = w := by
    by_contra hne
    exact her ⟨(tail e).trans ht', hne, fun h => heP ((stable ht' heW hne).mp h)⟩
  have heq : r d = r e := Dart.ext _ _
    (Prod.ext (((tail d).trans ht).trans ((tail e).trans ht').symm) (hrd.trans hre.symm))
  exact heP (r.injective heq ▸ hd)

end SeparatorRotation

namespace SeparatorRotation
open SimpleGraph Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

private theorem no_complete_iff {V : Type} [Fintype V] (G : SimpleGraph V) :
    K5MinorFree G ↔ ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  classical
  constructor
  · intro hm h
    obtain ⟨B, hB, hd, he⟩ := h
    let F (i : Fin 5) := (B i).toFinset
    apply hm
    refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      obtain ⟨v, hv⟩ := (hB i).1
      exact ⟨v, by simpa [F] using hv⟩
    · intro i
      have hF : (F i : Set V) = B i := by
        ext x
        change x ∈ F i ↔ x ∈ B i
        exact Set.mem_toFinset
      rw [hF]
      exact (hB i).2
    · intro i j hij
      exact Finset.disjoint_left.mpr fun v hv h' =>
        Set.disjoint_left.mp (hd i j hij) (by simpa [F] using hv) (by simpa [F] using h')
    · intro i j hij
      obtain ⟨u, hu, v, hv, huv⟩ := he i j hij
      exact ⟨u, by simpa [F] using hu, v, by simpa [F] using hv, huv⟩
  · intro hn ⟨M⟩
    apply hn
    refine ⟨fun i => (M.branch i : Set V), ?_, ?_, ?_⟩
    · intro i
      obtain ⟨v, hv⟩ := M.branch_nonempty i
      exact ⟨⟨v, hv⟩, M.branch_connected i⟩
    · intro i j hij
      exact Finset.disjoint_left.mp (M.branch_disjoint i j hij) |> Set.disjoint_left.mpr
    · exact M.branch_adjacent

private theorem no_bipartite_iff {V : Type} [Fintype V] (G : SimpleGraph V) :
    K33MinorFree G ↔ ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)) := by
  classical
  constructor
  · intro hn ⟨A, B, hA, hB, hAA, hBB, hAB, hE⟩
    apply hn
    let S : Fin 3 ⊕ Fin 3 → Set V := Sum.elim A B
    have hS (i) : (S i).Nonempty ∧ (G.induce (S i)).Connected := by
      cases i with
      | inl i => exact hA i
      | inr i => exact hB i
    have hd (i j : Fin 3 ⊕ Fin 3) (h : i ≠ j) : Disjoint (S i) (S j) := by
      cases i <;> cases j
      · exact hAA _ _ (fun e => h (congrArg Sum.inl e))
      · exact hAB _ _
      · exact (hAB _ _).symm
      · exact hBB _ _ (fun e => h (congrArg Sum.inr e))
    have he (i j : Fin 3 ⊕ Fin 3) (h : K33.Adj i j) :
        ∃ u ∈ S i, ∃ v ∈ S j, G.Adj u v := by
      cases i <;> cases j
      · simp at h
      · exact hE _ _
      · obtain ⟨u, hu, v, hv, huv⟩ := hE _ _
        exact ⟨v, hv, u, hu, huv.symm⟩
      · simp at h
    let F (i : Fin 3 ⊕ Fin 3) := (S i).toFinset
    refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      obtain ⟨v, hv⟩ := (hS i).1
      exact ⟨v, by simpa [F] using hv⟩
    · intro i
      have hF : (F i : Set V) = S i := by
        ext x
        change x ∈ F i ↔ x ∈ S i
        exact Set.mem_toFinset
      rw [hF]
      exact (hS i).2
    · intro i j hij
      exact Finset.disjoint_left.mpr fun v hv h' =>
        Set.disjoint_left.mp (hd i j hij) (by simpa [F] using hv) (by simpa [F] using h')
    · intro i j hij
      obtain ⟨u, hu, v, hv, huv⟩ := he i j hij
      exact ⟨u, by simpa [F] using hu, v, by simpa [F] using hv, huv⟩
  · intro hn ⟨M⟩
    apply hn
    have hb (i) : (M.branch i : Set V).Nonempty ∧
        (G.induce (M.branch i : Set V)).Connected := by
      obtain ⟨v, hv⟩ := M.branch_nonempty i
      exact ⟨⟨v, hv⟩, M.branch_connected i⟩
    have hd (i j) (h : i ≠ j) : Disjoint (M.branch i : Set V) (M.branch j : Set V) :=
      Set.disjoint_left.mpr (Finset.disjoint_left.mp (M.branch_disjoint i j h))
    refine ⟨fun i => M.branch (Sum.inl i), fun j => M.branch (Sum.inr j),
      fun i => hb (.inl i), fun j => hb (.inr j), ?_, ?_, ?_, ?_⟩
    · intro i j h
      exact hd _ _ (Sum.inl_injective.ne h)
    · intro i j h
      exact hd _ _ (Sum.inr_injective.ne h)
    · intro i j
      exact hd _ _ Sum.inl_ne_inr
    · intro i j
      exact M.branch_adjacent (.inl i) (.inr j) (by simp)

theorem links_of_maximal_planar {V : Type} [Fintype V] (G : SimpleGraph V)
    (hmax : Maximal (fun F => K5MinorFree F ∧ K33MinorFree F) G) :
    ∀ s w : V, (G.induce {z | G.Adj s z ∧ z ≠ w}).Preconnected := by
  obtain ⟨M⟩ := (isPlanar_iff_k5MinorFree_and_k33MinorFree G).mpr hmax.prop
  apply links_of_rotation G M.rot M.isRotationSystem.fst_apply M.isRotationSystem.sameCycle
  intro d hne
  by_contra hmissing
  let q := M.facePerm (M.rot d)
  have hface : M.facePerm.SameCycle d.symm q :=
    (M.sameCycle_face_rot_symm d).symm.trans ⟨1, by rw [zpow_one]⟩
  have hq : q.fst = (M.rot d).snd := by
    change (M.rot (M.rot d).symm).fst = _
    rw [M.isRotationSystem.fst_apply]
    rfl
  let F := addEdgeGraph G d.snd (M.rot d).snd
  have hadj := addEdgeGraph_adj (G := G) hne
  obtain ⟨MF, _⟩ := exists_planeMap_addEdge M hadj hmissing d.symm q rfl hq hface
  have hg : G ≤ F := fun a b h => (hadj a b).mpr (Or.inl h)
  have hf : F ≤ G := hmax.le_of_ge ((isPlanar_iff_k5MinorFree_and_k33MinorFree F).mp ⟨MF⟩) hg
  exact hmissing (hf ((hadj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

end SeparatorRotation


-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph

theorem swap_sides {V : Type} {G : SimpleGraph V} {S : Finset V} {A B : Set V}
    (h : S.card = 5 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : (S.card = 5 ∧ B.Nonempty ∧ A.Nonempty ∧ Disjoint B A ∧
      (∀ v, v ∉ S ↔ v ∈ B ∨ v ∈ A) ∧ ∀ a ∈ B, ∀ b ∈ A, ¬ G.Adj a b) :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm,
    fun v => (h.2.2.2.2.1 v).trans or_comm,
    fun b hb a ha e => h.2.2.2.2.2 a ha b hb e.symm⟩

private theorem mem_of_reachable_of_closed {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (closed : ∀ ⦃x y⦄, G.Adj x y → P x → P y) {a b : V}
    (hab : G.Reachable a b) (ha : P a) : P b := by
  have hpath := (G.reachable_iff_reflTransGen a b).mp hab
  clear hab
  induction hpath with
  | refl => exact ha
  | tail _ h ih => exact closed h ih

theorem component_contacts {V : Type} (G : SimpleGraph V) {S : Finset V}
    {A B : Set V} (hc : ∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) (hs : S.card = 5 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    ∃ C : Set V, C ⊆ A ∧ C.Nonempty ∧ (G.induce C).Connected ∧
      ∀ s ∈ S, ∃ x ∈ C, G.Adj x s := by
  classical
  obtain ⟨hS, ⟨a, ha⟩, ⟨b, hb⟩, hab, hcov, hcross⟩ := hs
  let F := (G.induce A).spanningCoe
  let C := F.connectedComponentMk a
  have hac : a ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hmap {x y : V} : F.Adj x y ↔ x ∈ A ∧ y ∈ A ∧ G.Adj x y := by
    change ((G.induce A).map (Function.Embedding.subtype _)).Adj x y ↔ _
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u, v, e, rfl, rfl⟩
      exact ⟨u.property, v.property, e⟩
    · rintro ⟨hx, hy, e⟩
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, e, rfl, rfl⟩
  have hsub : C.supp ⊆ A := by
    intro x hx
    exact mem_of_reachable_of_closed (P := fun y => y ∈ A)
      (by intro u v e hu; exact (hmap.mp e).2.1) (C.reachable_of_mem_supp hac hx) ha
  refine ⟨C.supp, hsub, ⟨a, hac⟩,
    C.connected_toSimpleGraph.mono (by intro u v e; exact (hmap.mp e).2.2), ?_⟩
  intro s hss
  by_contra! hnone
  let T : Set V := (↑(S.erase s) : Set V)ᶜ
  have hT (x : V) (hx : x ∈ A ∨ x ∈ B) : x ∈ T :=
    fun h => (hcov x).mpr hx (Finset.mem_of_mem_erase h)
  have hcard : (S.erase s).card ≤ 4 := by
    rw [Finset.card_erase_of_mem hss, hS]
  have hr := hc (S.erase s) hcard ⟨a, hT a (Or.inl ha)⟩ ⟨b, hT b (Or.inr hb)⟩
  have hbc : b ∈ C.supp := mem_of_reachable_of_closed
    (P := fun x : T => x.val ∈ C.supp) (by
      intro x y e hx
      have hyS : y.val ∉ S := by
        intro hy
        by_cases hy' : y.val = s
        · exact hnone x hx (hy' ▸ (show G.Adj x.val y.val from e))
        · exact y.property (Finset.mem_erase.mpr ⟨hy', hy⟩)
      rcases (hcov y.val).mp hyS with hy | hy
      · exact C.mem_supp_of_adj_mem_supp hx (hmap.mpr ⟨hsub hx, hy, e⟩)
      · exact False.elim (hcross x (hsub hx) y hy e)) hr hac
  exact Set.disjoint_left.mp hab (hsub hbc) hb

private theorem separator_degree_ge {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hl : ∀ s w : V, (G.induce {x | G.Adj s x ∧ x ≠ w}).Preconnected) (hc : ∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) {S : Finset V} {A B : Set V}
    (hs : S.card = 5 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (s : V) (hss : s ∈ S) :
    2 ≤ (S.filter fun x => G.Adj s x).card := by
  classical
  by_contra! hcard
  let N := S.filter fun x => G.Adj s x
  have hunique := Finset.card_le_one.mp (show N.card ≤ 1 by dsimp only [N]; omega)
  obtain ⟨w, hwS, hw⟩ : ∃ w ∈ S, ∀ x ∈ N, x = w := by
    by_cases hn : N.Nonempty
    · obtain ⟨w, hw⟩ := hn
      exact ⟨w, (Finset.mem_filter.mp hw).1, fun x hx => hunique x hx w hw⟩
    · exact ⟨s, hss, fun x hx => (hn ⟨x, hx⟩).elim⟩
  obtain ⟨C, hCA, _, _, hC⟩ := component_contacts G hc hs
  obtain ⟨D, hDB, _, _, hD⟩ := component_contacts G hc (swap_sides hs)
  obtain ⟨a, ha, has⟩ := hC s hss
  obtain ⟨b, hb, hbs⟩ := hD s hss
  let T : Set V := {x | G.Adj s x ∧ x ≠ w}
  have hab := hs.2.2.2.1
  have hcov := hs.2.2.2.2.1
  have hcross := hs.2.2.2.2.2
  have hsplit (x : T) : x.val ∈ A ∨ x.val ∈ B := by
    apply (hcov x).mp
    intro hx
    exact x.property.2 (hw x (Finset.mem_filter.mpr ⟨hx, x.property.1⟩))
  have ha' : a ≠ w := fun e => (hcov a).mpr (Or.inl (hCA ha)) (e.symm ▸ hwS)
  have hb' : b ≠ w := fun e => (hcov b).mpr (Or.inr (hDB hb)) (e.symm ▸ hwS)
  have hr := hl s w ⟨a, has.symm, ha'⟩ ⟨b, hbs.symm, hb'⟩
  have hbA : b ∈ A := mem_of_reachable_of_closed (P := fun x : T => x.val ∈ A) (by
    intro u v e hu
    rcases hsplit v with hv | hv
    · exact hv
    · exact False.elim (hcross u hu v hv e)) hr (hCA ha)
  exact Set.disjoint_left.mp hab hbA (hDB hb)

private theorem cycle_of_degree_two {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.card = 5)
    (hdeg : ∀ v ∈ S, (S.filter fun x => G.Adj v x).card = 2) :
    ∃ v : Fin 5 → V, Function.Injective v ∧ (∀ u, u ∈ S ↔ ∃ i, v i = u) ∧
      ∀ i, G.Adj (v i) (v (i + 1)) := by
  classical
  let N (v : V) := S.filter fun x => G.Adj v x
  have memN {x y : V} : y ∈ N x ↔ y ∈ S ∧ G.Adj x y := Finset.mem_filter
  have complete {T : Finset V} (hTS : T ⊆ S) (hT : 3 ≤ T.card)
      (hclosed : ∀ x ∈ T, N x ⊆ T) : T = S := by
    apply le_antisymm hTS
    intro x hx
    by_contra hxT
    have hsN : insert x (N x) ⊆ S \ T := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_sdiff.mpr ⟨hx, hxT⟩
      · obtain ⟨hyS, hxy⟩ := memN.mp hy
        exact Finset.mem_sdiff.mpr ⟨hyS, fun hyT => hxT (hclosed y hyT
          (memN.mpr ⟨hx, hxy.symm⟩))⟩
    have h := Finset.card_le_card hsN
    rw [Finset.card_insert_of_notMem (fun hm => G.irrefl (memN.mp hm).2),
      hdeg x hx, Finset.card_sdiff_of_subset hTS, hS] at h
    omega
  have exactly {x a b : V} (hx : x ∈ S) (ha : a ∈ N x) (hb : b ∈ N x)
      (hne : a ≠ b) : N x = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ha
      · exact (Finset.mem_singleton.mp hy).symm ▸ hb
    · rw [hdeg x hx, Finset.card_insert_of_notMem (by simpa), Finset.card_singleton]
  have step {x a : V} (hx : x ∈ S) (ha : a ∈ N x) :
      ∃ b ∈ S, G.Adj x b ∧ b ≠ a := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
      (show 1 < (N x).card by rw [hdeg x hx]; decide)
    by_cases he : p = a
    · exact ⟨q, (memN.mp hq).1, (memN.mp hq).2, fun h => hpq (he.trans h.symm)⟩
    · exact ⟨p, (memN.mp hp).1, (memN.mp hp).2, he⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (N a).card by rw [hdeg a ha]; decide)
  obtain ⟨hbS, hab⟩ := memN.mp hb
  obtain ⟨c, hcS, hbc, hca⟩ := step hbS (memN.mpr ⟨ha, hab.symm⟩)
  obtain ⟨d, hdS, hcd, hdb⟩ := step hcS (memN.mpr ⟨hbS, hbc.symm⟩)
  have hda : d ≠ a := by
    intro hd
    subst d
    let T : Finset V := {a, b, c}
    have hTcard : T.card = 3 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hbc.ne
      · simp [hab.ne, hca.symm]
    have heq := complete (T := T) (by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
      (by omega) (by
        intro x hx y hy
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · rw [exactly ha hb (memN.mpr ⟨hcS, hcd.symm⟩) hbc.ne] at hy
          exact Or.inr (by simpa using hy)
        · rw [exactly hbS (memN.mpr ⟨ha, hab.symm⟩) (memN.mpr ⟨hcS, hbc⟩) hca.symm] at hy
          have hy' : y = a ∨ y = c := by simpa using hy
          tauto
        · rw [exactly hcS (memN.mpr ⟨ha, hcd⟩) (memN.mpr ⟨hbS, hbc.symm⟩) hab.ne] at hy
          have hy' : y = a ∨ y = b := by simpa using hy
          tauto)
    rw [heq, hS] at hTcard
    omega
  obtain ⟨e, heS, hde, hec⟩ := step hdS (memN.mpr ⟨hcS, hcd.symm⟩)
  have NB := exactly hbS (memN.mpr ⟨ha, hab.symm⟩) (memN.mpr ⟨hcS, hbc⟩) hca.symm
  have NC := exactly hcS (memN.mpr ⟨hbS, hbc.symm⟩) (memN.mpr ⟨hdS, hcd⟩) hdb.symm
  have heb : e ≠ b := by
    intro he
    subst e
    have hdB : d ∈ N b := memN.mpr ⟨hdS, hde.symm⟩
    rw [NB] at hdB
    simp [hda, hcd.ne.symm] at hdB
  have hea : e ≠ a := by
    intro he
    subst e
    let T : Finset V := {a, b, c, d}
    have hTcard : T.card = 4 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hcd.ne
      · simp [hbc.ne, hdb.symm]
      · simp [hab.ne, hca.symm, hda.symm]
    have ND := exactly hdS (memN.mpr ⟨hcS, hcd.symm⟩) (memN.mpr ⟨ha, hde⟩) hca
    have NA' := exactly ha hb (memN.mpr ⟨hdS, hde.symm⟩) hdb.symm
    have heq := complete (T := T) (by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by omega) (by
        intro x hx y hy
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · rw [NA'] at hy
          have hy' : y = b ∨ y = d := by simpa using hy
          tauto
        · rw [NB] at hy
          have hy' : y = a ∨ y = c := by simpa using hy
          tauto
        · rw [NC] at hy
          have hy' : y = b ∨ y = d := by simpa using hy
          tauto
        · rw [ND] at hy
          have hy' : y = c ∨ y = a := by simpa using hy
          tauto)
    rw [heq, hS] at hTcard
    omega
  have hSeq : ({a, b, c, d, e} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hde.ne
      · simp [hcd.ne, hec.symm]
      · simp [hbc.ne, hdb.symm, heb.symm]
      · simp [hab.ne, hca.symm, hda.symm, hea.symm]
  obtain ⟨f, hfS, hef, hfd⟩ := step heS (memN.mpr ⟨hdS, hde.symm⟩)
  have hfa : f = a := by
    have hf := hfS
    rw [← hSeq] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | hf | hf | hf | hf
    · rfl
    · subst f
      have heB : e ∈ N b := memN.mpr ⟨heS, hef.symm⟩
      rw [NB] at heB
      simp [hea, hec] at heB
    · subst f
      have heC : e ∈ N c := memN.mpr ⟨heS, hef.symm⟩
      rw [NC] at heC
      simp [heb, hde.ne.symm] at heC
    · exact (hfd hf).elim
    · exact (hef.ne hf.symm).elim
  subst f
  let v : Fin 5 → V := ![a, b, c, d, e]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals (change _ = _ at h; exact False.elim (by
      first
      | exact hab.ne h
      | exact hab.ne h.symm
      | exact hbc.ne h
      | exact hbc.ne h.symm
      | exact hcd.ne h
      | exact hcd.ne h.symm
      | exact hde.ne h
      | exact hde.ne h.symm
      | exact hca h
      | exact hca h.symm
      | exact hda h
      | exact hda h.symm
      | exact hea h
      | exact hea h.symm
      | exact hdb h
      | exact hdb h.symm
      | exact heb h
      | exact heb h.symm
      | exact hec h
      | exact hec h.symm))
  · intro x
    rw [← hSeq]
    constructor
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hef


/-- In a plane triangulation, the neighbors of a vertex occur on a cycle.
The required consequence here is preconnectedness after deleting one vertex. -/
def H1 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Maximal admissible G → (∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) →
    ∀ s w : V, (G.induce {x | G.Adj s x ∧ x ≠ w}).Preconnected

/-- Each vertex in a five-vertex separator has at most two neighbors there. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [DecidableRel G.Adj],
    (¬ (∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))) →
    (∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) →
    ∀ (S : Finset V) (A B : Set V), (S.card = 5 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      ∀ s ∈ S, (S.filter fun x => G.Adj s x).card ≤ 2

theorem main : H1 → H2 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro links cap
  dsimp only [OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1]
  intro V _ G hmax hc S A B hS hA hB hd hcov hcross
  have hs : S.card = 5 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b :=
    ⟨hS, hA, hB, hd, hcov, hcross⟩
  classical
  exact cycle_of_degree_two G S hS (fun s hss => le_antisymm
    (cap V G hmax.prop.2 hc S A B hs s hss)
    (separator_degree_ge G (links V G hmax hc) hc hs s hss))

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1


-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2
open SimpleGraph OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

private theorem singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨v, rfl⟩, fun y => ?_⟩
  let x : ({v} : Set V) := ⟨v, rfl⟩
  change (G.induce ({v} : Set V)).Reachable x y
  have h : x = y := Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)
  subst y
  exact Reachable.rfl

private theorem separator_degree_le {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hf : ¬ (∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))) (hc : ∀ T : Finset V, T.card ≤ 4 → (G.induce (T : Set V)ᶜ).Preconnected) {S : Finset V} {A B : Set V}
    (hs : S.card = 5 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (s : V) (hss : s ∈ S) :
    (S.filter fun x => G.Adj s x).card ≤ 2 := by
  classical
  by_contra! hcard
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hcard
  obtain ⟨C, hCA, hC, hconnC, hattachC⟩ := component_contacts G hc hs
  obtain ⟨D, hDB, hD, hconnD, hattachD⟩ := component_contacts G hc (swap_sides hs)
  let L : Fin 3 → Set V := ![C, D, {s}]
  let R : Fin 3 → Set V := ![{x}, {y}, {z}]
  have hCx (v : V) (hv : v ∈ S) : v ∉ C :=
    fun h => (hs.2.2.2.2.1 v).mpr (Or.inl (hCA h)) hv
  have hDx (v : V) (hv : v ∈ S) : v ∉ D :=
    fun h => (hs.2.2.2.2.1 v).mpr (Or.inr (hDB h)) hv
  have hCD : Disjoint C D := hs.2.2.2.1.mono hCA hDB
  have hne (v : V) (e : G.Adj s v) : s ≠ v := e.ne
  have hxS := (Finset.mem_filter.mp hx).1
  have hyS := (Finset.mem_filter.mp hy).1
  have hzS := (Finset.mem_filter.mp hz).1
  have hxs := (Finset.mem_filter.mp hx).2
  have hys := (Finset.mem_filter.mp hy).2
  have hzs := (Finset.mem_filter.mp hz).2
  apply hf
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hC, hconnC⟩
    · exact ⟨hD, hconnD⟩
    · exact ⟨Set.singleton_nonempty _, singleton_connected G _⟩
  · intro j
    fin_cases j <;> exact ⟨Set.singleton_nonempty _, singleton_connected G _⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
    all_goals first
      | exact hCD
      | exact hCD.symm
      | exact Set.disjoint_singleton_left.mpr (hCx s hss)
      | exact Set.disjoint_singleton_left.mpr (hDx s hss)
      | exact Set.disjoint_singleton_right.mpr (hCx s hss)
      | exact Set.disjoint_singleton_right.mpr (hDx s hss)
  · intro i j h
    fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
    all_goals (apply Set.disjoint_singleton.mpr; solve_by_elim)
  · intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Set.disjoint_singleton.mpr (hne _ (by assumption))
      | exact Set.disjoint_singleton_right.mpr (hCx _ (by assumption))
      | exact Set.disjoint_singleton_right.mpr (hDx _ (by assumption))
  · have edges (v) (hv : v ∈ S) (e : G.Adj s v) :
        (∀ i, ∃ u ∈ L i, ∃ w ∈ ({v} : Set V), G.Adj u w) := by
      intro i
      fin_cases i
      · obtain ⟨u, hu, huv⟩ := hattachC v hv
        exact ⟨u, hu, v, rfl, huv⟩
      · obtain ⟨u, hu, huv⟩ := hattachD v hv
        exact ⟨u, hu, v, rfl, huv⟩
      · exact ⟨s, rfl, v, rfl, e⟩
    intro i j
    fin_cases j
    · exact edges x hxS hxs i
    · exact edges y hyS hys i
    · exact edges z hzS hzs i


end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem SeparatorRotation.separator_cap : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro V G _ hf hc S A B hs s hss
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.separator_degree_le G hf hc hs s hss

namespace SeparatorRotation

open LeanPool.K5MinorFreeChoosability

theorem link_hypothesis : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ G hmax _
  have hm : Maximal (fun F => K5MinorFree F ∧ K33MinorFree F) G := by
    refine ⟨⟨(no_complete_iff G).mpr hmax.prop.1, (no_bipartite_iff G).mpr hmax.prop.2⟩, ?_⟩
    intro F hf hle
    exact hmax.le_of_ge ⟨(no_complete_iff F).mp hf.1, (no_bipartite_iff F).mp hf.2⟩ hle
  exact links_of_maximal_planar G hm

end SeparatorRotation

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.main SeparatorRotation.link_hypothesis SeparatorRotation.separator_cap

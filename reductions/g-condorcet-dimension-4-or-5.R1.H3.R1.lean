import OMAReductions.R_g_condorcet_dimension_4_or_5_R1
import Mathlib

-- Credit: @qixingyiguan
-- Source: https://hexagonmath.org/2611.00898 and the R1 split by @Qwert-ly
namespace OMA.R_g_condorcet_dimension_4_or_5_R1_H3_R1
open Finset OMA.S_g_condorcet_dimension_4_or_5

def H1 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 84 ≤ n → 33 ≤ m →
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun v => ∀ s ∈ S, P v a < P v s
    (∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card) →
    (∀ (S : Finset (Fin m)), S.card ≤ 3 → ∀ v : Fin n,
      ∃ a ∉ S, n ≤ 2*(B S a).card ∧
        (∀ c ∉ S, n ≤ 2*(B S c).card → P v a ≤ P v c) ∧
        ∃ b ∉ insert a S, n ≤ 2*(B (insert a S) b).card ∧ v ∉ B (insert a S) b) →
    (∀ S : Finset (Fin m), S.card ≤ 3 → ∃ a ∉ S, n < 2*(B S a).card) → False

def H2 : Prop :=
  ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 84 ≤ n → 33 ≤ m →
    let B := fun (S : Finset (Fin m)) (a : Fin m) =>
      univ.filter fun v => ∀ s ∈ S, P v a < P v s
    (∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a ∉ S, n ≤ 2*(B S a).card) →
    (∀ (S : Finset (Fin m)), S.card ≤ 3 → ∀ v : Fin n,
      ∃ a ∉ S, n ≤ 2*(B S a).card ∧
        (∀ c ∉ S, n ≤ 2*(B S c).card → P v a ≤ P v c) ∧
        ∃ b ∉ insert a S, n ≤ 2*(B (insert a S) b).card ∧ v ∉ B (insert a S) b) →
    (∃ S : Finset (Fin m), S.card ≤ 3 ∧
      (∀ c ∉ S, 2*(B S c).card ≤ n) ∧
      ∀ v : Fin n, ∃ b ∉ S, 2*(B S b).card = n ∧ v ∉ B S b) → False

theorem main : H1 → H2 → OMA.R_g_condorcet_dimension_4_or_5_R1.H3 := by
  intro h₁ h₂ n m P _ hn hm
  let B := fun (S : Finset (Fin m)) (a : Fin m) =>
    univ.filter fun v => ∀ s ∈ S, P v a < P v s
  by_contra fail
  have bad (S : Finset (Fin m)) (hs : S.card ≤ 4) : ∃ a ∉ S, n ≤ 2*(B S a).card := by
    by_contra h
    push Not at h
    exact fail ⟨S,hs,fun a ha => h a ha⟩
  have sub (S : Finset (Fin m)) (a b : Fin m) : B (insert a S) b ⊆ B S b := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,fun c hc => (mem_filter.mp hv).2 c (mem_insert_of_mem hc)⟩
  have step : ∀ (S : Finset (Fin m)), S.card ≤ 3 → ∀ v : Fin n,
      ∃ a ∉ S, n ≤ 2*(B S a).card ∧
        (∀ c ∉ S, n ≤ 2*(B S c).card → P v a ≤ P v c) ∧
        ∃ b ∉ insert a S, n ≤ 2*(B (insert a S) b).card ∧ v ∉ B (insert a S) b := by
    intro S hs v
    let T := univ.filter fun c => c ∉ S ∧ n ≤ 2*(B S c).card
    obtain ⟨c,hc,hc'⟩ := bad S (by omega)
    obtain ⟨a,ha,hmin⟩ := exists_min_image T (P v)
      ⟨c,mem_filter.mpr ⟨mem_univ _,hc,hc'⟩⟩
    obtain ⟨ha₀,ha₁⟩ := (mem_filter.mp ha).2
    have best (x : Fin m) (hx : x ∉ S) (hy : n ≤ 2*(B S x).card) : P v a ≤ P v x :=
      hmin x (mem_filter.mpr ⟨mem_univ _,hx,hy⟩)
    obtain ⟨b,hb,hb'⟩ := bad (insert a S) (by rw [card_insert_of_notMem ha₀]; omega)
    refine ⟨a,ha₀,ha₁,best,b,hb,hb',?_⟩
    intro hv
    have hle := best b (fun h => hb (mem_insert_of_mem h))
      (hb'.trans (Nat.mul_le_mul_left 2 (card_le_card (sub S a b))))
    exact (not_lt_of_ge hle) ((mem_filter.mp hv).2 a (mem_insert_self _ _))
  by_cases h : ∀ S : Finset (Fin m), S.card ≤ 3 → ∃ a ∉ S, n < 2*(B S a).card
  · exact h₁ n m P hn hm bad step h
  push Not at h
  obtain ⟨S,hs,cap⟩ := h
  refine h₂ n m P hn hm bad step ⟨S,hs,cap,?_⟩
  intro v
  obtain ⟨a,_,_,_,b,hb,hl,hv⟩ := step S hs v
  have hout : b ∉ S := fun h => hb (mem_insert_of_mem h)
  have hi := cap b hout
  have hc := card_le_card (sub S a b)
  have he := eq_of_subset_of_card_le (sub S a b) (by omega)
  have ht : 2*(B S b).card = n := by omega
  have hv' : v ∉ B S b := by rw [← he]; exact hv
  exact ⟨b,hout,ht,hv'⟩

end OMA.R_g_condorcet_dimension_4_or_5_R1_H3_R1

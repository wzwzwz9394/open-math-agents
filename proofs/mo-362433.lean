import OMAStatements.S_mo_362433
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

-- Problem: mo-362433
-- Upstream: formal-conjectures statements/mo-362433.lean:0 (declaration OMA.S_mo_362433.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/362433 (Hollis Williams)
-- Vivek Shende suggested Feynman integrals. See the statement for references.
-- Crux: one exceptional vertical line gives just five possible point counts
-- in total. Products of at most four linear factors separate the five strata.

open OMA.S_mo_362433 Finset

namespace TwoEdgeProjection

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private lemma root (a b x : K) (ha : a ≠ 0) :
    a*x+b = 0 ↔ x = -b/a := by
  rw [eq_div_iff ha, mul_comm x, eq_neg_iff_add_eq_zero]

private lemma line [DecidableEq K] (a b : K) (ha : a ≠ 0) :
    (∑ x : K, if a*x+b = 0 then 1 else 0 : ℕ) = 1 := by
  simp_rw [root a b _ ha]
  simp

def sizes (q : ℕ) : Finset ℕ := {0, q-1, q, q-1+q, q*q}

private lemma bilinear [DecidableEq K] (a b c d : K) :
    (∑ x : K, ∑ y : K, if (a*x+b)*y+(c*x+d) = 0 then 1 else 0 : ℕ)
      ∈ sizes (Fintype.card K) := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, zero_add]
    by_cases hb : b = 0
    · subst b
      simp only [zero_mul, zero_add, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      by_cases hc : c = 0
      · subst c
        by_cases hd : d = 0 <;> simp [hd, sizes]
      · rw [line c d hc]
        simp [sizes]
    · simp_rw [line b _ hb]
      simp [sizes]
  · let t := -b / a
    let B := fun x : K => ∑ y : K, if (a*x+b)*y+(c*x+d) = 0 then 1 else 0
    change (∑ x, B x) ∈ _
    rw [← sum_erase_add _ _ (mem_univ t)]
    have he : ∑ x ∈ univ.erase t, B x = Fintype.card K - 1 := by
      calc
        _ = ∑ _x ∈ univ.erase t, 1 := by
          refine sum_congr rfl fun x hx => line _ _ ?_
          exact mt (root a b x ha).mp (mem_erase.mp hx).1
        _ = _ := by simp [card_erase_of_mem]
    rw [he]
    have ht : a*t+b = 0 := (root a b t ha).mpr rfl
    by_cases h : c*t+d = 0 <;> simp [B, ht, h, sizes]

private lemma allowed {m v : ℕ} (G : Graph v m) (z : Fin m → K) :
    fiber G z ∈ sizes (Fintype.card K) := by
  classical
  unfold fiber psi
  exact bilinear _ _ _ _

variable {A : Type} [Fintype A]

private lemma moments (f g : A → ℕ)
    (h : ∀ j : ℕ, j ≤ 4 → (∑ z, (f z : ℤ)^j) = ∑ z, (g z : ℤ)^j)
    (S : Finset ℕ) (j : ℕ) (hj : S.card + j ≤ 4) :
    (∑ z, (f z : ℤ)^j * ∏ a ∈ S, ((f z : ℤ) - a)) =
     ∑ z, (g z : ℤ)^j * ∏ a ∈ S, ((g z : ℤ) - a) := by
  induction S using Finset.induction_on generalizing j with
  | empty => simpa using h j (by simpa using hj)
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hj
    have expand (u : A → ℕ) (z : A) :
        (u z : ℤ)^j * ∏ k ∈ insert a S, ((u z : ℤ) - k) =
        (u z : ℤ)^(j+1) * (∏ k ∈ S, ((u z : ℤ) - k)) -
          a * ((u z : ℤ)^j * ∏ k ∈ S, ((u z : ℤ) - k)) := by
      rw [prod_insert ha]
      ring
    simp only [expand, sum_sub_distrib, ← mul_sum]
    rw [ih (j+1) (by omega), ih j (by omega)]

private lemma indicator (f : A → ℕ) (S : Finset ℕ) (hf : ∀ z, f z ∈ S) (t : ℕ) :
    (∑ z, ∏ a ∈ S.erase t, ((f z : ℤ) - a)) =
    ((univ.filter fun z => f z = t).card : ℤ) * ∏ a ∈ S.erase t, ((t : ℤ) - a) := by
  let w := ∏ a ∈ S.erase t, ((t : ℤ) - a)
  calc
    _ = ∑ z : A, if f z = t then w else 0 := by
      refine sum_congr rfl fun z _ => ?_
      split
      · next h => rw [h]
      · next h => exact prod_eq_zero (mem_erase.mpr ⟨h, hf z⟩) (sub_self _)
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

private lemma breakdown (f : A → ℕ) (S : Finset ℕ) (hf : ∀ z, f z ∈ S) (j : ℕ) :
    (∑ z, (f z : ℤ)^j) = ∑ t ∈ S, ((univ.filter fun z => f z = t).card : ℤ) * (t : ℤ)^j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := f) (fun i _ => hf i)]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ _z ∈ univ.filter (fun z => f z = t), (t : ℤ)^j := by
      refine sum_congr rfl fun z hz => ?_
      rw [(mem_filter.mp hz).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma small (q : ℕ) : (sizes q).card ≤ 5 := by
  unfold sizes
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

end TwoEdgeProjection

open TwoEdgeProjection

theorem OMA.solution : type_of% @OMA.S_mo_362433.main := by
  intro K _ _ v w m G H
  let S := sizes (Fintype.card K)
  let f : (Fin m → K) → ℕ := fiber G
  let g : (Fin m → K) → ℕ := fiber H
  have hf : ∀ z, f z ∈ S := allowed G
  have hg : ∀ z, g z ∈ S := allowed H
  constructor
  · intro h j _ _
    change (∑ z, (f z : ℤ)^j) = ∑ z, (g z : ℤ)^j
    rw [breakdown f S hf, breakdown g S hg]
    refine sum_congr rfl fun t _ => ?_
    change (hist K G t : ℤ) * _ = (hist K H t : ℤ) * _
    rw [h]
  · intro h
    funext t
    change (univ.filter fun z => f z = t).card = (univ.filter fun z => g z = t).card
    by_cases ht : t ∈ S
    · have hJ : ∀ j : ℕ, j ≤ 4 → (∑ z, (f z : ℤ)^j) = ∑ z, (g z : ℤ)^j := by
        intro j hj
        cases j with
        | zero => simp
        | succ k => exact h _ (by omega) hj
      have hb : (S.erase t).card + 0 ≤ 4 := by
        have hs : S.card ≤ 5 := small _
        rw [card_erase_of_mem ht]
        omega
      have he := moments f g hJ (S.erase t) 0 hb
      simp only [pow_zero, one_mul, indicator f S hf t, indicator g S hg t] at he
      have hw : (∏ a ∈ S.erase t, ((t : ℤ) - a)) ≠ 0 := by
        refine prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
        exact fun e => (mem_erase.mp ha).1 (Int.ofNat_inj.mp e.symm)
      exact Int.ofNat_inj.mp (mul_right_cancel₀ hw he)
    · have none (u : (Fin m → K) → ℕ) (hu : ∀ z, u z ∈ S) :
          (univ.filter fun z => u z = t) = ∅ := by
        ext z
        simp [show u z ≠ t from fun e => ht (e ▸ hu z)]
      rw [none f hf, none g hg]

import OMAStatements.S_mo_264967
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Int

-- Problem: mo-264967
-- Upstream: formal-conjectures statements/mo-264967.lean:0 (declaration OMA.S_mo_264967.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/264967 (Gorbz)
-- Closed forms from Kronheimer-Mrowka Prop. 7.23 and the
-- Aspinwall-Morrison multiple cover formula, as detailed in the statement.
-- Crux: on the radical the negative intersection form is a sum
-- of integral squares. The canonical pairing fixes the sign of a unit vector.

open OMA.S_mo_264967
open scoped Classical

private theorem unitVector {m : ℕ} (a : Fin m → ℤ)
    (h : ∑ i, a i * a i = 1) (s : ∑ i, a i = 1) :
    ∃ i, a = fun j => if j = i then 1 else 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h0
    simp [h0] at s
  have pos (j) (hj : a j ≠ 0) : 1 ≤ a j * a j := by
    have := mul_self_pos.mpr hj
    omega
  have hrest := Finset.sum_erase_add Finset.univ (fun j => a j * a j)
    (Finset.mem_univ i)
  have he (j) (hj : j ≠ i) : a j = 0 := by
    by_contra hn
    have hle : a j * a j ≤ ∑ k ∈ Finset.univ.erase i, a k * a k :=
      Finset.single_le_sum (f := fun k => a k * a k)
        (fun k _ => mul_self_nonneg _) (by simp [hj])
    linarith [pos i hi, pos j hn]
  have hi1 : a i = 1 := by
    rw [← s]
    exact (Finset.sum_eq_single i (fun j _ hj => he j hj)
      (by simp)).symm
  exact ⟨i, funext fun j => by
    by_cases hj : j = i
    · simp [hj, hi1]
    · simp [hj, he j hj]⟩

theorem OMA.solution : type_of% @OMA.S_mo_264967.main := by
  intro V _ _ B hB m
  have hD (x y : Lattice V m) : donaldson B x y = B x.1 y.1 := by
    simp [donaldson, intersection]
  have hE (i : Fin m) (x : Lattice V m) :
      intersection B (exceptional V i) x = -x.2 i := by
    simp [intersection, exceptional, ite_mul]
  have hK (i : Fin m) : canonical (exceptional V i) = -1 := by
    simp [canonical, exceptional]
  have crit (x : Lattice V m) : root B x ↔ ∃ i, x = exceptional V i := by
    constructor
    · rintro ⟨hk, hq, hr⟩
      have hv : x.1 = 0 := hB _ fun w => by
        simpa only [hD] using hr (w, 0)
      simp [intersection, hv] at hq
      simp [canonical] at hk
      obtain ⟨i, hi⟩ := unitVector x.2 hq hk
      exact ⟨i, Prod.ext hv hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hK i, by rw [hE]; simp [exceptional], fun y => by simp [hD, exceptional]⟩
  constructor
  · intro d _ β _
    have c : (∃ x : Lattice V m, root B x ∧ β = d • x) ↔
        ∃ i : Fin m, β = d • exceptional V i := by
      simp only [crit]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, h⟩
        exact ⟨i, h⟩
      · rintro ⟨i, h⟩
        exact ⟨_, ⟨i, rfl⟩, h⟩
    simp only [c, localGW]
  · have inj : Function.Injective (exceptional V (m := m)) := by
      intro i j h
      by_contra hij
      have e := congrArg (fun x : Lattice V m => x.2 i) h
      simp [exceptional, hij] at e
    refine ⟨Finset.univ.image (exceptional V), ?_, ?_⟩
    · intro x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, localGW, one_smul]
      constructor
      · rintro ⟨i, rfl⟩
        rw [if_pos ⟨i, rfl⟩]
        exact ⟨hK i, by simp⟩
      · rintro ⟨_, hn⟩
        split at hn
        · rename_i h
          obtain ⟨i, hi⟩ := h
          exact ⟨i, hi.symm⟩
        · contradiction
    · intro x y
      rw [Finset.sum_image inj.injOn]
      simp only [hE, neg_mul_neg, donaldson]

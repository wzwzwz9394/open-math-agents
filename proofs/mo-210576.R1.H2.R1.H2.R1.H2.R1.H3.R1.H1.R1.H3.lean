import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
open scoped BigOperators

private def EdgeBalance {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → V → ZMod 3) : Prop :=
  (∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v) ∧ (∀ v, ∑ u, f u v = 2)

private def BranchFree {V : Type} [Fintype V] (f : V → V → ZMod 3) : Prop :=
  ∀ v, (Finset.univ.filter fun u => f v u ≠ 0).card ≠ 3

private def Shift {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) (v : V) (k : ℕ) : ZMod 3 :=
  ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))

private def PairChecks {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) (v : V) : Prop :=
  let L := Function.minimalPeriod (n : V → V) v
  let D := Shift n y v
  ∀ i j, i < L → j < L → y ((n ^ i) v) = 1 →
    (y ((n ^ j) v) = 1 → D j = D i) ∧ (y ((n ^ j) v) = 2 → D j - D i ≠ 2)

private def CycleTest {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) : Prop :=
  ∀ v,
    let L := Function.minimalPeriod (n : V → V) v
    let D := Shift n y v
    let e := fun i : ℕ => y ((n ^ i) v)
    D L = 0 ∧ PairChecks n y v ∧ (¬ ∀ d : ZMod 3, ∃ i < L, e i = 2 ∧ D i = d)

private theorem localTable : ∀ (a b y : ZMod 3), a - b - y = 2 →
    ¬ (a ≠ 0 ∧ b ≠ 0 ∧ y ≠ 0) →
    (y = 1 → a = 0) ∧ (y = 2 → a ≠ 2) := by
  decide +kernel

private theorem cycleOfPhase {V : Type} (n : Equiv.Perm V) (y a : V → ZMod 3)
    (h : ∀ v, ((y v = 1 → a v = 0) ∧ (y v = 2 → a v ≠ 2)) ∧
      a (n v) = a v + (1 - y v)) : CycleTest n y := by
  have shift (v : V) (i : ℕ) : a ((n ^ i) v) = a v + Shift n y v i := by
    induction i with
    | zero => simp [Shift]
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, (h ((n ^ i) v)).2, ih]
      simp only [Shift, Finset.sum_range_succ, add_assoc]
  intro v
  have periodic : (n ^ Function.minimalPeriod (n : V → V) v) v = v :=
    Function.iterate_minimalPeriod
  have closed := shift v (Function.minimalPeriod (n : V → V) v)
  rw [periodic] at closed
  refine ⟨by linear_combination -closed, ?_, ?_⟩
  · intro i j _ _ hi
    have zeroI : a v + Shift n y v i = 0 := (shift v i).symm.trans ((h _).1.1 hi)
    constructor
    · intro hj
      have zeroJ : a v + Shift n y v j = 0 := (shift v j).symm.trans ((h _).1.1 hj)
      linear_combination zeroJ - zeroI
    · intro hj bad
      apply (h ((n ^ j) v)).1.2 hj
      rw [shift]
      linear_combination zeroI + bad
  · intro full
    obtain ⟨i, _, hi, di⟩ := full (2 - a v)
    apply (h ((n ^ i) v)).1.2 hi
    rw [shift]
    linear_combination di

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  classical
  intro V _ _ G _ cubic m hm ma n hn
  change ∀ f, EdgeBalance G f → BranchFree f → ∃ y : V → ZMod 3,
    (∀ v, y (m v) = -y v) ∧ CycleTest n y
  intro f hf free
  let y (v : V) := f v (m v)
  let a (v : V) := f (n.symm v) v
  refine ⟨y, fun v => ?_, cycleOfPhase n y a fun v => ?_⟩
  · simpa only [y, hm v] using hf.2.1 v (m v)
  have hpred : G.Adj v (n.symm v) := by
    simpa only [Equiv.apply_symm_apply] using (hn (n.symm v)).1.symm
  have p_ne_n : n.symm v ≠ n v := by
    intro he
    exact (hn v).2.2 (by rw [← he, Equiv.apply_symm_apply])
  have p_ne_m : n.symm v ≠ m v := by
    intro he
    apply (hn (n.symm v)).2.1
    rw [Equiv.apply_symm_apply, he, hm]
  have n_ne_m := (hn v).2.1
  let T : Finset V := {n.symm v, n v, m v}
  have tcard : T.card = 3 := by simp [T, p_ne_n, p_ne_m, n_ne_m]
  have neighbors : T = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le _ (by change G.degree v ≤ T.card; rw [cubic v, tcard])
    intro u hu
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).2 hpred
    · exact (G.mem_neighborFinset _ _).2 (hn v).1
    · exact (G.mem_neighborFinset _ _).2 (ma v)
  have allSum : (∑ u ∈ T, f u v) = 2 := by
    rw [← hf.2.2 v]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro u _ hu
    by_contra nonzero
    exact hu (neighbors ▸ (G.mem_neighborFinset _ _).2 (hf.1 _ _ nonzero).symm)
  have eval : a v - a (n v) - y v = 2 := by
    have notMem : n.symm v ∉ ({n v, m v} : Finset V) := by simp [p_ne_n, p_ne_m]
    have notEq : n v ∉ ({m v} : Finset V) := by simpa using n_ne_m
    simpa only [T, Finset.sum_insert notMem, Finset.sum_insert notEq, Finset.sum_singleton,
      hf.2.1 v (n v), hf.2.1 v (m v), a, y, Equiv.symm_apply_apply, sub_eq_add_neg,
      add_assoc] using allSum
  have notAll : ¬ (a v ≠ 0 ∧ a (n v) ≠ 0 ∧ y v ≠ 0) := by
    rintro ⟨hp, hn', hm'⟩
    have supp : (Finset.univ.filter fun u => f v u ≠ 0) = T := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [neighbors]
        exact (G.mem_neighborFinset _ _).2 (hf.1 _ _ h)
      · intro h
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · rw [hf.2.1 (n.symm v) v, neg_ne_zero]
          exact hp
        · simpa only [a, Equiv.symm_apply_apply] using hn'
        · exact hm'
    exact free v (supp ▸ tcard)
  refine ⟨localTable _ _ _ eval notAll, ?_⟩
  have two : (2 : ZMod 3) = -1 := by decide +kernel
  rw [two] at eval
  linear_combination -eval

import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R2
import Mathlib

-- Credit: @jmillertasirio
/-! Exclude four tetrahedral summands using two finite sets of pair sums. -/

open PollocksConjecture

private def gather (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gather f n ||| f n

private theorem included {f : ℕ → ℕ} {i n t : ℕ} (hi : i < n)
    (ht : (f i).testBit t = true) : (gather f n).testBit t = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gather, Nat.testBit_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · simp [ih h]
    · simp [ht]

private def marks (f : ℕ → ℕ) := gather (fun i => 1 <<< f i) 127

private theorem marked (f : ℕ → ℕ) {i : ℕ} (hi : i < 127) :
    (marks f).testBit (f i) = true := by
  apply included hi
  simp [Nat.testBit_shiftLeft]

-- Test sums of two entries against the complements of sums of two entries.
private def leftPairs := gather (fun i => marks tetrahedral <<< tetrahedral i) 127
private def rightPairs :=
  gather (fun i => marks (fun j => 343867 - tetrahedral j) >>> tetrahedral i) 127

set_option maxRecDepth 4096 in
private theorem separated : leftPairs &&& rightPairs = 0 := by
  decide +kernel

private theorem small {n : ℕ} (h : tetrahedral n ≤ 343867) : n < 127 := by
  by_contra! hn
  have : tetrahedral 127 ≤ tetrahedral n := by
    unfold tetrahedral
    gcongr
  exact (by decide : ¬ tetrahedral 127 ≤ 343867) (this.trans h)

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R2.H1 := by
  intro f h
  rw [Fin.sum_univ_four] at h
  let t := tetrahedral (f 0) + tetrahedral (f 1)
  have l : leftPairs.testBit t = true := by
    apply included (i := f 0) (small (by omega))
    rw [Nat.testBit_shiftLeft, show t - tetrahedral (f 0) = tetrahedral (f 1) by
      unfold t; omega, marked tetrahedral (small (by omega : tetrahedral (f 1) ≤ 343867))]
    simp [t]
  have r : rightPairs.testBit t = true := by
    apply included (i := f 2) (small (by omega))
    rw [Nat.testBit_shiftRight, show tetrahedral (f 2) + t = 343867 - tetrahedral (f 3) by
      unfold t; omega]
    exact marked (fun j => 343867 - tetrahedral j) (small (by omega))
  have he := congrArg (fun x : ℕ => x.testBit t) separated
  simp [Nat.testBit_and, l, r] at he

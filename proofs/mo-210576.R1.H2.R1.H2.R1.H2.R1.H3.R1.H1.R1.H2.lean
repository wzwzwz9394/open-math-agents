import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
open scoped BigOperators

private def Shift {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) (v : V) (k : ℕ) : ZMod 3 :=
  ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))

private def PairChecks {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) (v : V) : Prop :=
  let L := Function.minimalPeriod (n : V → V) v
  let D := Shift n y v
  ∀ i j, i < L → j < L → y ((n ^ i) v) = 1 →
    (y ((n ^ j) v) = 1 → D j = D i) ∧ (y ((n ^ j) v) = 2 → D j - D i ≠ 2)

private def BoundedTest {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) : Prop :=
  ∀ v,
    let L := Function.minimalPeriod (n : V → V) v
    let D := Shift n y v
    let e := fun i : ℕ => y ((n ^ i) v)
    D L = 0 ∧ PairChecks n y v ∧
      ((∃ i < L, e i = 1) ∨
        ∀ i j k, i < L → j < L → k < L → e i = 2 → e j = 2 → e k = 2 →
          i = j ∨ i = k ∨ j = k)

private def CycleTest {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) : Prop :=
  ∀ v,
    let L := Function.minimalPeriod (n : V → V) v
    let D := Shift n y v
    let e := fun i : ℕ => y ((n ^ i) v)
    D L = 0 ∧ PairChecks n y v ∧ (¬ ∀ d : ZMod 3, ∃ i < L, e i = 2 ∧ D i = d)

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro V n y
  change BoundedTest n y → CycleTest n y
  intro h v
  obtain ⟨hClose, hPair, hMarks⟩ := h v
  refine ⟨hClose, hPair, fun full => ?_⟩
  rcases hMarks with ⟨i, hi, hLeaf⟩ | hTwo
  · obtain ⟨j, hj, hCenter, hShift⟩ := full (2 + Shift n y v i)
    have forbidden := (hPair i j hi hj hLeaf).2 hCenter
    apply forbidden
    rw [hShift]
    ring
  · obtain ⟨i, hi, yi, di⟩ := full 0
    obtain ⟨j, hj, yj, dj⟩ := full 1
    obtain ⟨k, hk, yk, dk⟩ := full 2
    rcases hTwo i j k hi hj hk yi yj yk with he | he | he
    · exact (by decide +kernel : (0 : ZMod 3) ≠ 1) (di.symm.trans (he ▸ dj))
    · exact (by decide +kernel : (0 : ZMod 3) ≠ 2) (di.symm.trans (he ▸ dk))
    · exact (by decide +kernel : (1 : ZMod 3) ≠ 2) (dj.symm.trans (he ▸ dk))


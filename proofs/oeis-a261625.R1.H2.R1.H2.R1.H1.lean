import OMAReductions.R_oeis_a261625_R1_H2_R1_H2_R1

-- Step oeis-a261625.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a261625.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Reduction by @walterreade (https://lefttosolve.com/r/148659#reductions/oeis-a261625.R1.H2.R1.H2.R1.lean).
-- OEIS A261625 (https://oeis.org/A261625), stated by @divmxnd0x.
-- @prathameshnium and @Alewawa reduced the problem to smaller prime
-- searches. Compare @chrisneeley's other residue class in
-- https://github.com/lefttosolve2/open-math-agents/pull/365909.
-- @perturbedmuffin reported a larger numerical test of the root
-- conjecture. Here the kernel checks the stronger witness conditions.
namespace PrimeOffsets

-- At index i the entry is p - 1 for n = 1002 + i. These choices
-- work over the entire interval, without the three extra hypotheses.
def offsets : List ℕ := [
  16, 4, 12, 4, 6, 6, 12, 10, 18, 6, 4, 6, 4, 6, 18, 16,
  4, 60, 6, 10, 6, 4, 12, 6, 16, 6, 30, 18, 10, 12, 4, 4,
  12, 6, 6, 66, 4, 4, 36, 6, 16, 12, 4, 6, 6, 36, 12, 12,
  4, 12, 138, 10, 4, 96, 6, 4, 12, 30, 4, 6, 6, 4, 60, 4,
  6, 18, 4, 10, 6, 6, 4, 30, 4, 6, 36, 10, 6, 18, 6, 12,
  18, 10, 4, 18, 10, 4, 6, 4, 22, 6, 6, 4, 42, 6, 6, 30,
  12, 4, 18, 6, 4, 6, 12, 4, 6, 10, 12, 12, 4, 22, 6, 6,
  4, 6, 10, 6, 6, 18, 4, 36, 6, 4, 18, 10, 10, 6, 4, 4,
  6, 10, 6, 12, 40, 10, 12, 4, 6, 12, 4, 10, 30, 16, 12, 6,
  28, 6, 60, 4, 16, 6, 16, 22, 18, 4, 12, 78, 6, 4, 6, 6,
  4, 42, 4, 6, 6, 36, 4, 12, 10, 6, 36, 6, 30, 30, 6, 18,
  6, 12, 4, 12, 4, 4, 18, 12, 36, 126, 6, 30, 12, 12, 16, 6,
  10, 12, 6, 4, 4, 12, 4, 6, 6, 4, 4, 12, 6, 6, 30, 52,
  10, 12, 18, 12, 42, 4, 6, 96, 6, 4, 6, 10, 4, 30, 10, 6,
  12, 4, 6, 18, 10, 16, 6, 4, 4, 6, 6, 16, 72, 4, 10, 78,
  4, 4, 12, 10, 6, 18, 4, 10, 18, 6, 4, 30, 10, 4, 6, 16,
  6, 42, 6, 10, 6, 42, 10, 6, 12, 6, 12, 4, 4, 36, 10, 6,
  12, 4, 12, 78, 4, 10, 6, 6, 10, 6, 10, 18, 6, 6, 4, 18,
  6, 10, 6, 6, 10, 12, 22, 4, 6, 4, 10, 96]

def test (i : ℕ) : Bool :=
  let n := 1002 + i
  let d := offsets.getD i 0
  let k := (d - 4) / 6
  let r := d - 6*k
  let m := d*n + 1
  decide ((r = 4 ∨ r = 6) ∧ 6*k + r = d ∧ d + 1 ≤ n ∧
    (d + 1).Prime ∧ m.Coprime m.sqrt.factorial)

set_option maxRecDepth 4096 in
theorem checked : (List.range 300).all test = true := by decide +kernel

end PrimeOffsets

theorem OMA.solution : OMA.R_oeis_a261625_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  have h := List.all_eq_true.mp PrimeOffsets.checked (n-1002) (List.mem_range.mpr (by omega))
  simp only [PrimeOffsets.test, show 1002+(n-1002)=n by omega, decide_eq_true_eq] at h
  let d := PrimeOffsets.offsets.getD (n-1002) 0
  let k := (d-4)/6
  refine ⟨k, d-6*k, h.1, ?_⟩
  have e : 6*k+(d-6*k)=d := h.2.1
  rw [e]
  exact h.2.2

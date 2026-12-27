import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A decomposition for each k, including the cases where 6k-1 is prime. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 110^2) && (List.range' 2 108).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 110 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 108 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def leftTerms : List ℕ :=
  [2, 1, 2, 3, 6, 5, 1, 2, 3, 1, 2, 3, 1, 2, 3,
   7, 5, 6, 7, 11, 12, 10, 11, 1, 2, 3, 18, 1, 1, 2,
   3, 5, 5, 1, 2, 3, 1, 2, 1, 2, 3, 6, 1, 2, 1,
   2, 3, 6, 5, 1, 2, 3, 11, 5, 1, 2, 3, 16, 1, 1,
   2, 3, 1, 2, 3, 7, 1, 2, 1, 2, 3, 1, 2, 3, 7,
   5, 6, 1, 2, 3, 10, 5, 1, 2, 3, 18, 5, 1, 2, 1,
   2, 1, 1, 1, 2, 3, 5, 1, 2, 3, 10, 1, 2, 1, 1,
   2, 3, 5, 1, 2, 3, 1, 2, 3, 1, 2, 3, 7, 5, 6,
   7, 1, 1, 2, 3, 5, 1, 1, 2, 3, 5, 1, 2, 1, 1,
   2, 3, 5, 5, 1, 2, 3, 1, 2, 3, 7, 5, 1, 1, 2,
   3, 5, 5, 6, 7, 17, 10, 1, 2, 1, 2, 1, 2, 1, 2,
   3, 6, 5, 1, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 2,
   3, 6, 1, 2, 3, 10, 5, 6, 7, 1, 2, 1, 1, 2, 3,
   5, 5, 1, 2, 1, 2, 1, 1, 2, 1, 2, 3, 6, 1, 2,
   3, 10, 5, 1, 2, 3, 13, 5, 6, 7, 13, 18, 1, 1, 2,
   3, 5, 1, 2, 3, 18, 1, 1, 1, 2, 3, 5, 1, 2, 3,
   10, 1, 2, 3, 12, 5, 6, 1, 1, 2, 3, 5, 1, 2, 3,
   23, 5, 6, 7, 12, 13, 10, 1, 2, 1, 2, 1, 2, 3, 1,
   2, 1, 2, 1, 2, 3, 6, 5, 6, 1, 2, 3, 10, 5, 6,
   7, 1, 1, 1, 1, 2, 3, 5, 1, 2, 3, 10, 1, 2, 3]

private def test (k : ℕ) : Bool :=
  let a := leftTerms[k-1685]?.getD 0
  decide (a < k-a) && (smallCheck (6*a+1) && smallCheck (6*(k-a)+1))

set_option maxRecDepth 4000 in
private theorem checked : (List.range' 1685 300).all test = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi _
  have m : k ∈ List.range' 1685 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked k m
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, _, h.1, by omega, smallCheck_sound h.2.1, smallCheck_sound h.2.2⟩

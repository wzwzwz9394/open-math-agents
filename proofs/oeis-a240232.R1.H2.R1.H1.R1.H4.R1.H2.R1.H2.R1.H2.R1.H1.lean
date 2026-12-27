import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The witness list covers every integer congruent to 1 modulo 4
in this interval, including the composite inputs. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 317^2) && (List.range' 2 315).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 317 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 315 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def offsets : List ℕ :=
  [10, 18, 14, 46, 78, 38, 34, 30, 40, 36, 150, 14, 10, 96, 28,
   12, 36, 4, 30, 18, 20, 6, 60, 10, 6, 48, 10, 12, 36, 4,
   28, 36, 22, 36, 78, 8, 4, 66, 86, 12, 30, 26, 22, 66, 14,
   60, 6, 2, 70, 24, 10, 6, 54, 50, 24, 138, 14, 10, 300, 2,
   18, 84, 14, 6, 72, 22, 24, 6, 10, 12, 30, 4, 22, 36, 26]

private def test (p : ℕ) : Bool :=
  let a := offsets[(p-9529)/4]?.getD 0
  decide (0 < a) && (smallCheck (p+a) && smallCheck (p+a^2))

set_option maxRecDepth 4000 in
private theorem checked : (List.range' 9526 300).all
    (fun p => p % 4 != 1 || test p) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ hp
  have m : p ∈ List.range' 9526 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked p m
  simp only [hp, bne_self_eq_false, Bool.false_or, test, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨_, h.1, smallCheck_sound h.2.1, smallCheck_sound h.2.2⟩

import OMAReductions.R_oeis_a356109_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! One witness works up to and including the right endpoint. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 11205^2) && (List.range' 2 11203).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 11205 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 11203 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a356109_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M _ hi
  refine ⟨11204, by omega, ?_, ?_, ?_, ?_⟩ <;> apply smallCheck_sound <;> decide +kernel

import OMAReductions.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Choose q for each m in the interval, then check q and 30m - 49q by
the square-root criterion. Ten bits suffice for each q. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 196^2) && (List.range' 2 194).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 196 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 194 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def data : ℕ := 0x1c110001701c0b01c0701c0001c1105c0b01c0b0000d02c0702c0701c000440702c1101c0b000070340701c0702c000340b04c0d02c0d0001101c070940b01c0007c0b01c0b01c110000702c0b02c1701c0001c0702c0702c1100007044070440d02c0001c13034070340d0000d01c070440b01c0002c070440702c0b0000701c0b04c0701c0005c1101c0d01c070000b0440b0440b02c0001c0701c070440d0000701c0704c0b02c0005c0b01c0701c070000d0440b02c070340004c0701c0d0340d0000b04c1101c070340002c0b01c070340b0000b0340701c0d01c0002c1101c0b01c070000b02c070340701c00044070d407044070000701c0d04c0b01c0001c0701c070440d0000b0340b02c0d01c000440d02c0b044170000701c130340b01c0001c0702c0b02c070000b04c1701c0d01c0002c070341302c070000701c0b02c0d01c000340d02c0701c0b0000b02c070340701c0004c070440702c0d000070340b0340b0440001c0b0340d01c170000703407

private def witness (m : ℕ) : ℕ :=
  (data >>> (10 * (m - 963))) % 1024

private def test (m : ℕ) : Bool :=
  decide (7 ∣ m) || (smallCheck (witness m) && smallCheck (30*m - witness m*49))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range' 963 300).all test = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm
  have mem : m ∈ List.range' 963 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked m mem
  simp only [test, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hm, false_or] at h
  exact ⟨witness m, smallCheck_sound h.1, smallCheck_sound h.2⟩

import OMAReductions.R_oeis_a073703_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! For every n in the interval, find primes with difference 2n.
The primality assumption on n is unnecessary. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 360^2) && (List.range' 2 358).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 360 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 358 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def starts : ℕ := 0x1c1702c030140704c0b034030140707c0b03425044130ac1709403014071240b0343d0441310c170f4490741f13c3b0946700c0501c2f02c030140704c0301403014070340b0341300c0501c030140700c0500c0501c0d02c0d04c1104c1f05c1d07c1d07c252542500c0501c3d02c0d0f4030140705c0b0341d044030140713c030140300c0500c0501c0d02c0d00c0501c1f02c0d00c0501c2502c0d0ac1104c4f05c250f403014070bc0b03429044130bc1700c0501c1f00c0501c1102c0d00c0500c0501c0d02c0d04c1104c2500c0501c1d02c030140704c0b0343d0441300c0501c2502c0d00c0501c4902c0d13c1104c3d00c0501c03014030140700c0501c1300c0500c0501c0300c0501c0b02c030140704c0b034250441307c17094250741f0ac2f0943d00c0500c0501c0d02c0d04c1104c030140707c030140300c0501c03014070440b03417044130741700c030140702c0b00c0501c1302c0d0f41104c1f05c2500c0501c2b02c0d1241104c4f05c3b

private def valid (n : ℕ) : Bool :=
  let p := (starts >>> (10*(n-62919))) % 1024
  smallCheck p && smallCheck (p + 2*n)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem checked : (List.range' 62919 300).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a073703_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  have mem : n ∈ List.range' 62919 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked n mem
  simp only [valid, Bool.and_eq_true] at h
  exact ⟨_, smallCheck_sound h.1, smallCheck_sound h.2⟩

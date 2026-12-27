import OMAReductions.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Exhibit a symmetric prime pair about every midpoint in this interval,
without any primality assumptions on the midpoint or on nearby integers. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 93^2) && (List.range' 2 91).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 93 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 91 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def distances : ℕ := 0x380f0d81609018034210e41012c030101b0f0010c0090d42d0180500c2a014270b402030240b03f060070f0150503f084190600f05c1b0781306c1202018054160302d0a00f078110a8870102d084070b4090a00300c040780f004210b40a0e41501c06018110300c0280f0300d0486001012018070541800803084010181e0100309c0a15c0c0340f1440d00c12014060a80200c180040c0900802406014060780e0b40c0043c0f02806c06014180b41105430064180c01003c7804c120840a054240342406c1009c1e0741e0542200c18064061500d00c4b02c330480803c3c0140c06008024360700c00c04108300043c12c0400c270dc0f018070482d028150c001084420100306c0701815028030f0140180f038030780b06c1502015060050482a0380f0a80200c510040f018070240901c060a801024030080303c0100c1202809108070180f0140603008030150041200c0201845058120a8010242a01c0c0180503c120280903c2000c6c0100606c0800c15

private def gap (n : ℕ) : ℕ := (distances >>> (10 * (n - 1696))) % 1024

private def verify (n : ℕ) : Bool :=
  let d := gap n
  decide (0 < d ∧ d ≤ n) &&
    (smallCheck (4 * (n-d) + 3) && smallCheck (4 * (n+d) + 3))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range' 1696 300).all verify = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  have m : n ∈ List.range' 1696 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked n m
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨gap n, h.1.2, smallCheck_sound h.2.1, smallCheck_sound h.2.2⟩

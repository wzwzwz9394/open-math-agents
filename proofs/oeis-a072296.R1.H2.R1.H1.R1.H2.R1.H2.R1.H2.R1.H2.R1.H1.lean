import OMAReductions.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Exhibit a symmetric prime pair about every midpoint in this interval,
without any primality assumptions on the midpoint or on nearby integers. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 71^2) && (List.range' 2 69).all (fun i => p == i || p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 71 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 69 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  have hne : p ≠ i := (hs.trans_lt (Nat.sqrt_lt_self (by omega))).ne'
  simp [hne, Nat.mod_eq_zero_of_dvd hd] at hn


private def distances : ℕ := 0x80601405038030340c0280b02009028050180702414028010080100c05010030100201801014030080402407004070100400c070300102803008160180502003044050500d0080f0280f0300701c05028070200c0500e00803048010141101c080280b0200200c090041104408038010080101c0a024070180203c04028020280402402010050140a00c010340602c0500c0701806020130080b0100d00807040050280302005018070080301001008010080102820020070040500c0206c13050080080a0140f01c0c03c09028020200d0140b00c08014010400200c030041500c02020060100500c07014010280200805010050080301001008010080101805004020040902001014040100301c0d0040e00c02034130180801c08014060300c0340a004050180701401008010080100405010030100401c0101c0b0280200c070040601c0400c0402c0c00408024100140401409028070040a02c2301404014010400a004020040e0140400c10024080100c02c04

private def gap (n : ℕ) : ℕ := (distances >>> (10 * (n - 496))) % 1024

private def verify (n : ℕ) : Bool :=
  let d := gap n
  decide (0 < d ∧ d ≤ n) &&
    (smallCheck (6 * (n-d) + 1) && smallCheck (6 * (n+d) + 1))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range' 496 300).all verify = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  have m : n ∈ List.range' 496 300 := by rw [List.mem_range'_1]; omega
  have h := List.all_eq_true.mp checked n m
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨gap n, h.1.1, h.1.2, smallCheck_sound h.2.1, smallCheck_sound h.2.2⟩

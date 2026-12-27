import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Each 10-bit record is a positive distance to two primes around the given odd
midpoint. The kernel checks each candidate using the square-root criterion. -/

private def smallCheck (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 330^2) && (List.range' 2 328).all (fun i => p % i != 0)

private theorem smallCheck_sound {p : ℕ} (h : smallCheck p) : p.Prime := by
  unfold smallCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h1
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro i hi hs hd
  have hlt : Nat.sqrt p < 330 := Nat.sqrt_lt.mpr hb
  have hm : i ∈ List.range' 2 328 := by rw [List.mem_range'_1]; omega
  have hn := List.all_eq_true.mp h2 i hm
  simp [Nat.mod_eq_zero_of_dvd hd] at hn

private def offsets : ℕ := 0x30ae038361b0083c02a0a02a0c0220907e098d20f0160608a07018120461214a0a042270024800601036390440d8120403c030461081e0701e0601a078a81b8240300e0a82a190600f0020f01e0e03c2283e018120400c120320181e0701e0f026078e4170180300e048f0050241e0020781e020061e0820d8120400c1b00a2405a0801e18026060661181e1200e0484e050540f01c1684208806120281082a028300c0100d8360583c018160780c07024018140a80c0382a01808

private def gap (i : ℕ) : ℕ := (offsets >>> (10*i)) % 1024

private def verify (i : ℕ) : Bool :=
  let n := 104001 + 2*i
  decide (0 < gap i ∧ gap i ≤ n) && (smallCheck (n - gap i) && smallCheck (n + gap i))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem allChecked : (List.range 150).all verify = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  rintro n lo hi _ ⟨j, hj⟩
  obtain ⟨i, hi', rfl⟩ : ∃ i : ℕ, i < 150 ∧ n = 104001 + 2*i :=
    ⟨j - 52000, by omega, by omega⟩
  have test := List.all_eq_true.mp allChecked i (List.mem_range.mpr hi')
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at test
  exact ⟨gap i, test.1.2, smallCheck_sound test.2.1, smallCheck_sound test.2.2⟩

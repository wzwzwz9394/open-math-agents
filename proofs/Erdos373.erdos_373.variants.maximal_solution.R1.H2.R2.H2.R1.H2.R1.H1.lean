import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1

-- Credit: @damred
-- Source: https://www.erdosproblems.com/373
-- Each block of three hexadecimal digits proposes a prime for one index.
-- A separate kernel check certifies primality. The sieve checks divisibility
-- of the chosen maximum directly against the binomial coefficient.
private def pf (i : Nat) : Nat :=
  (0x00501709500b02503b00712504906101d01100302900d01304711b02f11900701f08b11501700b08900d01110f00510d04305901303500b10708301d00d02502b10100201107f0170070fb00505301f01302900703d00300b0f10050ef01104f03b02f00d0e901d00b0170e50130e30710050070df02501100b04906d01f00302b06b0470350d300701300d01706702901101d0650430050c700b0c500700d0610c10030bf01300702f01101f02501703d00d0b50050b305903b00b00701d0ad02b01301100d0070a705300b0290a300301700503504f09d00d01f00b01101309700509502500704901d00300d04702f00708b01708901100504301300b08300d02b00207f00700501f02903d00b00501103b00d01d01701307100702500b06d00306b03500700d06701106500500b00706100301302f01f01700d00505900b01d02b01100705302900300504f00d00b01300502504900304700701701104300b00d00200701f03d00503b01d01300700b00303500d01100500700302f01700500b02b00702900500d01302500300701100b00201f00501d00700300d00500301700b00700501300301100200500700d00300b005003002007003005002003002002002 >>> (12 * i)) % 4096

private def peak (n : Nat) : Nat → Nat
  | 0 => 2
  | k+1 => max (peak n k) (pf (n-k))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 16384 in
private theorem sieve :
    ∀ i : Fin 301, 16 < i.val → ∀ j : Fin (i.val / 2 + 1), 2 ≤ j.val →
      let n := i.val
      let k := j.val
      let C := n.factorial / (k.factorial * (n-k).factorial)
      let p := peak n k
      p ∣ C ∧ ((max 7 p).factorial ∣ C * k.factorial → n = 225 ∧ k = 2) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem pf_prime : ∀ i : Fin 301, (pf i.val).Prime := by
  decide +kernel

private theorem peak_prime (n : ℕ) (hn : n ≤ 300) (k : ℕ) : (peak n k).Prime := by
  induction k with
  | zero => exact Nat.prime_two
  | succ k ih =>
    rw [peak]
    rcases le_total (peak n k) (pf (n-k)) with h | h
    · rw [max_eq_right h]
      exact pf_prime ⟨n-k, by omega⟩
    · rw [max_eq_left h]
      exact ih

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n k b t e hn hlow hk hkb hb hbn hprime heq ht _
  have check : peak n k ∣ n.choose k ∧
      ((max 7 (peak n k)).factorial ∣ n.choose k * k.factorial → n = 225 ∧ k = 2) := by
    rw [Nat.choose_eq_factorial_div_factorial (show k ≤ n by omega)]
    exact sieve ⟨n, by omega⟩ hlow ⟨k, show k < n / 2 + 1 by omega⟩ hk
  have hp := hprime _ (peak_prime n hn k) check.1
  have prod : n.choose k * k.factorial = b.factorial * t := by
    rw [heq, Nat.mul_right_comm, Nat.div_mul_cancel
      (Nat.factorial_dvd_factorial (Nat.le_of_lt hkb))]
  have hdiv : b.factorial ∣ n.choose k * k.factorial := ⟨t, prod⟩
  have hcase := check.2 (Nat.dvd_trans
    (Nat.factorial_dvd_factorial (max_le hb hp)) hdiv)
  obtain ⟨rfl, rfl⟩ := hcase
  have val : Nat.choose 225 2 = 25200 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2 ≤ 225)]
    decide +kernel
  rw [val] at hdiv heq
  have hb7 : b = 7 := by
    by_contra h
    have impossible : ¬ (8 : ℕ).factorial ∣ 25200 * (2 : ℕ).factorial := by decide
    exact impossible (Nat.dvd_trans (Nat.factorial_dvd_factorial (by omega)) hdiv)
  rw [hb7, show (7 : ℕ).factorial / (2 : ℕ).factorial = 2520 by decide] at heq
  have ht10 : t = 10 := by omega
  subst t
  exact ((by decide : ¬ (5 : ℕ).factorial ∣ 10) (ht 5 (by decide) (by decide))).elim

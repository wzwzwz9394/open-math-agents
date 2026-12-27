import OMAReductions.R_oeis_a064114_R2_H1_R1

-- Credit: @damred
-- Source: https://oeis.org/A064114
open OMA.S_oeis_a064114 Finset

-- Sum the unitary divisors below k, with divisibility checked before the gcd.
private def uSum (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => uSum m k + if k ∣ m ∧ Nat.gcd k (m / k) = 1 then k else 0

-- qD < s, so only q up to s/D needs to be considered.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem smallCases :
    ∀ i : Fin 301,
      let m := i.val
      let s := uSum m (m+1)
      let D := 2*m - s
      0 < m → 0 < D → ∀ j : Fin (s / D + 1),
        let q := j.val
        Nat.gcd q m = 1 → ¬ 10 ∣ q * m → q * D < s → s - q * D < q →
        (m = 84 ∧ s - q * D = 8) ∨ (m = 126 ∧ s - q * D = 12) := by
  decide +kernel

private theorem possibilities {m s D q e : Nat} (hm : m ≤ 300) (hm0 : 0 < m)
    (hu : s = uSum m (m+1)) (hcop : Nat.gcd q m = 1) (h10 : ¬ 10 ∣ q*m)
    (hD : 0 < D) (hs : s + D = 2*m) (he : 0 < e) (hse : s = q*D + e) (heq : e < q) :
    (m = 84 ∧ e = 8) ∨ (m = 126 ∧ e = 12) := by
  have check := smallCases ⟨m, by omega⟩
  dsimp only at check
  rw [← hu, show 2*m - s = D by omega] at check
  have bound : q ≤ s / D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
  have out := check hm0 hD ⟨q, Nat.lt_succ_of_le bound⟩ hcop h10 (by change q * D < s; omega)
    (by change s - q * D < q; omega)
  change (m = 84 ∧ s - q * D = 8) ∨ (m = 126 ∧ s - q * D = 12) at out
  rw [show s - q * D = e by omega] at out
  exact out

private theorem uSum_eq (m : ℕ) (hm : 0 < m) : usigma m = uSum m (m+1) := by
  have hd : unitaryDivisors m =
      (range (m+1)).filter (fun k => k ∣ m ∧ Nat.gcd k (m / k) = 1) := by
    ext k
    simp only [unitaryDivisors, mem_filter, Nat.mem_divisors, mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.1.1), h.1.1, h.2⟩,
      fun h => ⟨⟨h.2.1, hm.ne'⟩, h.2.2⟩⟩
  have aux (n : ℕ) :
      (∑ k ∈ range n, if k ∣ m ∧ Nat.gcd k (m / k) = 1 then k else 0) = uSum m n := by
    induction n with
    | zero => simp [uSum]
    | succ k ih => rw [sum_range_succ, ih, uSum]
  rw [usigma, hd, sum_filter]
  exact aux _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a064114_R2_H1_R1.H1 := by
  intro m p a q D e hm hm0 hp _ hq hpm h10 hD hs he hse heq
  have hcop : Nat.Coprime q m := by
    rw [hq]
    exact Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpm)
  rcases possibilities hm hm0 (uSum_eq m hm0) hcop h10 hD hs he hse heq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨{1, 3, 4}, by decide +kernel, by decide +kernel⟩
  · exact ⟨{1, 2, 9}, by decide +kernel, by decide +kernel⟩

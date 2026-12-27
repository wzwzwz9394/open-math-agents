import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1

-- Step Erdos418.erdos_418.variants.odd_noncototient.R1.H1.R1.H1: hypothesis H1 of reduction Erdos418.erdos_418.variants.odd_noncototient.R1.H1.R1
-- Credit: @csjune

namespace Erdos418R1H1R1H1

private def isPrime300 (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range' 2 16).all fun d => Nat.ble n d || Nat.blt 0 (n % d)

private def witnessList : List (ℕ × ℕ) :=
  [(53, 3), (59, 5), (61, 13), (67, 3), (71, 3),
   (73, 7), (79, 7), (83, 3), (89, 5), (97, 3),
   (101, 3), (103, 7), (107, 3), (109, 7), (113, 3),
   (127, 3), (131, 5), (137, 3), (139, 7), (149, 5)]

private def lookupQ : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, p => if Nat.beq k p then v else lookupQ rest p

private def witnessQ (p : ℕ) : ℕ :=
  lookupQ witnessList p

private def checkRange : Bool :=
  (List.range' 51 100).all fun p =>
    !isPrime300 p ||
      (Nat.blt (witnessQ p) p && isPrime300 (witnessQ p) && isPrime300 (2 * p - witnessQ p))

private lemma isPrime300_of_prime {n : ℕ} (hp : n.Prime) : isPrime300 n = true := by
  unfold isPrime300
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  rw [List.mem_range'_1] at hd
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq]
  by_cases hle : n ≤ d
  · exact Or.inl hle
  · refine Or.inr ?_
    by_contra h0
    have hmod : n % d = 0 := by omega
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma prime_of_isPrime300 {n : ℕ} (hle : n ≤ 300) (h : isPrime300 n = true) : n.Prime := by
  unfold isPrime300 at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hn2, hall⟩ := h
  by_contra hnp
  have hd_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hd_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hd_ge2 : 2 ≤ n.minFac := hd_prime.two_le
  have hd_lt18 : n.minFac < 18 := by nlinarith
  have hd_lt : n.minFac < n := by nlinarith
  have hmem := List.all_eq_true.mp hall n.minFac (List.mem_range'_1.mpr (by omega))
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hmem
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  omega

private lemma checkRange_true : checkRange = true := by
  decide +kernel

end Erdos418R1H1R1H1

theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1.H1 := by
  intro k p hk300 _ hk100 hp hkp _ hqr _
  have hp_mem : p ∈ List.range' 51 100 := List.mem_range'_1.mpr (by omega)
  have hchk := List.all_eq_true.mp Erdos418R1H1R1H1.checkRange_true p hp_mem
  have hpB : Erdos418R1H1R1H1.isPrime300 p = true := Erdos418R1H1R1H1.isPrime300_of_prime hp
  rw [hpB] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at hchk
  obtain ⟨⟨hq_lt, hqB⟩, hrB⟩ := hchk
  have hq : (Erdos418R1H1R1H1.witnessQ p).Prime :=
    Erdos418R1H1R1H1.prime_of_isPrime300 (by omega) hqB
  have hr : (2 * p - Erdos418R1H1R1H1.witnessQ p).Prime :=
    Erdos418R1H1R1H1.prime_of_isPrime300 (by omega) hrB
  have hne : Erdos418R1H1R1H1.witnessQ p ≠ 2 * p - Erdos418R1H1R1H1.witnessQ p := by omega
  have heq :
      k = (Erdos418R1H1R1H1.witnessQ p) ^ 0 * (2 * p - Erdos418R1H1R1H1.witnessQ p) ^ 0 *
        (Erdos418R1H1R1H1.witnessQ p + (2 * p - Erdos418R1H1R1H1.witnessQ p) - 1) := by
    simp only [pow_zero, one_mul]
    omega
  exact (hqr _ _ 0 0 hq hr hne heq).elim

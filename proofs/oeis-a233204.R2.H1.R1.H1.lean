import OMAReductions.R_oeis_a233204_R2_H1_R1
import Mathlib

/-!
# Proof of `oeis-a233204.R2.H1.R1.H1`

For every `3 < n ≤ 303` with `Nat.nth Nat.Prime (n - 2) % 5 = 1`, we verify that there
exist `0 < k < m` with `k + m = n` such that `2 ^ k * Nat.nth Nat.Prime (m - 1) + 3` is prime.
We certify the list of all `303` primes below `2000` against `Nat.nth Nat.Prime` in a single
linear pass, then verify each of the `73` qualifying values of `n` using explicit `(k, fuel)`
witnesses and exact `√v`-bounded odd trial division in the kernel.
-/

namespace OMA.Proof_oeis_a233204_R2_H1_R1_H1

private def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noDiv n (k + 1)

private theorem noDiv_true {n m k : ℕ} (h : noDiv n m = true) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    n % k ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact h.1
      · exact ih h.2 (by omega)

private theorem noDiv_of_prime {p m : ℕ} (hp : p.Prime) (hm : m < p) : noDiv p m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (by omega)⟩
      intro hmod
      have hdvd : m + 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

private def isPrime2000 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDiv n (min (n - 1) 45)

private theorem isPrime2000_sound {n : ℕ} (h : isPrime2000 n = true) (hn : n ≤ 2000) : n.Prime := by
  simp only [isPrime2000, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm45 : n.minFac ≤ 45 := by
    by_contra hgt
    have : 46 ≤ n.minFac := by omega
    nlinarith
  have hmlt : n.minFac ≤ n - 1 := by
    have : n.minFac < n := by nlinarith
    omega
  exact noDiv_true h.2 hm2 (le_min hmlt hm45) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private theorem isPrime2000_of_prime {p : ℕ} (hp : p.Prime) : isPrime2000 p = true := by
  simp only [isPrime2000, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp (by have := hp.two_le; omega)⟩

private def noOddDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => (n % d != 0) && noOddDiv n (d + 2) fuel

private theorem noOddDiv_true (n : ℕ) :
    ∀ fuel d k, noOddDiv n d fuel = true →
      d % 2 = 1 → k % 2 = 1 → d ≤ k → k < d + 2 * fuel → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d k _ _ _ _ _; omega
  | succ fuel ih =>
    intro d k h hd hk hle hlt
    simp only [noOddDiv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact h.1
    · exact ih (d + 2) k h.2 (by omega) hk (by omega) (by omega)

private def isPrimeWithFuel (n fuel : ℕ) : Bool :=
  decide (3 ≤ n ∧ n % 2 = 1 ∧ n < (3 + 2 * fuel) * (3 + 2 * fuel)) && noOddDiv n 3 fuel

private theorem isPrimeWithFuel_sound {n fuel : ℕ} (h : isPrimeWithFuel n fuel = true) :
    n.Prime := by
  simp only [isPrimeWithFuel, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hn3, hnodd, hlt_sq⟩, hnodiv⟩
  by_contra hnp
  have hmprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm2 : 2 ≤ n.minFac := hmprime.two_le
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmodd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2dvd : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := h2dvd.trans hmdvd
    omega
  have hm3 : 3 ≤ n.minFac := by omega
  have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmlt : n.minFac < 3 + 2 * fuel := by
    by_contra hge
    have : 3 + 2 * fuel ≤ n.minFac := by omega
    nlinarith
  exact noOddDiv_true n fuel 3 n.minFac hnodiv rfl hmodd hm3 hmlt (Nat.mod_eq_zero_of_dvd hmdvd)

private def verifyAllPrimes : ℕ → ℕ → List ℕ → Bool
  | 0, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, n, l =>
    if isPrime2000 n then
      match l with
      | [] => false
      | p :: rest => (n == p) && verifyAllPrimes fuel (n + 1) rest
    else
      verifyAllPrimes fuel (n + 1) l

private theorem verifyAllPrimes_sound :
    ∀ fuel n c l,
      n + fuel ≤ 2001 →
      c = Nat.count Nat.Prime n →
      verifyAllPrimes fuel n l = true →
      ∀ i (hi : i < l.length), Nat.nth Nat.Prime (c + i) = l[i] := by
  intro fuel
  induction fuel with
  | zero =>
    intro n c l _ _ h i hi
    cases l with
    | nil => simp at hi
    | cons _ _ => simp [verifyAllPrimes] at h
  | succ fuel ih =>
    intro n c l hbound hc h i hi
    have hn : n ≤ 2000 := by omega
    cases hip : isPrime2000 n with
    | true =>
      have hprime : n.Prime := isPrime2000_sound hip hn
      have hc' : c + 1 = Nat.count Nat.Prime (n + 1) := by
        rw [hc, Nat.count_succ]
        simp [hprime]
      simp only [verifyAllPrimes, hip, ↓reduceIte] at h
      cases l with
      | nil => simp at h
      | cons p rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, hrest⟩
        cases i with
        | zero =>
          simp only [add_zero, List.getElem_cons_zero]
          rw [hc]
          exact Nat.nth_count hprime
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hidx : c + (j + 1) = (c + 1) + j := by omega
          rw [hidx]
          exact ih (n + 1) (c + 1) rest (by omega) hc' hrest j (by simpa using hi)
    | false =>
      have hnp : ¬ n.Prime := fun hp => by
        rw [isPrime2000_of_prime hp] at hip
        cases hip
      have hc' : c = Nat.count Nat.Prime (n + 1) := by
        rw [hc, Nat.count_succ]
        simp [hnp]
      simp only [verifyAllPrimes, hip, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (n + 1) c l (by omega) hc' h i hi

private def primesList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]

private theorem primesList_ok : verifyAllPrimes 2000 0 primesList = true := by decide +kernel
private theorem primesList_len : 303 ≤ primesList.length := by decide +kernel

private theorem primesList_getD {i : ℕ} (hi : i < 303) :
    primesList.getD i 0 = Nat.nth Nat.Prime i := by
  have hilt : i < primesList.length := lt_of_lt_of_le hi primesList_len
  have hnth := verifyAllPrimes_sound 2000 0 0 primesList (by omega) (by simp) primesList_ok i hilt
  rw [zero_add] at hnth
  rw [hnth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]
  rfl

private def witnesses : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 8), (0, 0), (2, 5), (0, 0), (0, 0), (0, 0), (0, 0), (2, 7), (0, 0), (2, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 14), (0, 0), (0, 0), (0, 0), (2, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 12), (2, 12), (0, 0), (0, 0), (0, 0), (3, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 21), (2, 15), (0, 0), (0, 0), (0, 0), (6, 61), (0, 0), (5, 45), (0, 0), (0, 0), (0, 0), (2, 17), (0, 0), (0, 0), (13, 724), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 38), (0, 0), (0, 0), (9, 218), (4, 39), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 20), (0, 0), (0, 0), (0, 0), (0, 0), (2, 21), (0, 0), (0, 0), (0, 0), (2, 22), (0, 0), (4, 44), (0, 0), (0, 0), (0, 0), (0, 0), (3, 33), (0, 0), (0, 0), (0, 0), (0, 0), (2, 23), (0, 0), (0, 0), (0, 0), (0, 0), (4, 49), (6, 98), (0, 0), (0, 0), (0, 0), (0, 0), (3, 35), (0, 0), (0, 0), (0, 0), (3, 36), (2, 25), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 53), (0, 0), (3, 38), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 39), (8, 220), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 29), (0, 0), (0, 0), (0, 0), (2, 29), (0, 0), (0, 0), (0, 0), (7, 167), (0, 0), (0, 0), (0, 0), (6, 121), (0, 0), (0, 0), (8, 244), (0, 0), (0, 0), (0, 0), (0, 0), (2, 31), (7, 177), (0, 0), (0, 0), (0, 0), (9, 358), (11, 713), (0, 0), (0, 0), (0, 0), (4, 64), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 33), (0, 0), (0, 0), (3, 47), (4, 67), (0, 0), (0, 0), (4, 68), (0, 0), (0, 0), (0, 0), (0, 0), (2, 34), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 50), (0, 0), (3, 50), (0, 0), (0, 0), (0, 0), (2, 35), (0, 0), (4, 72), (0, 0), (0, 0), (3, 51), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 37), (0, 0), (0, 0), (2, 37), (4, 75), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 76), (0, 0), (5, 108), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 39), (0, 0), (0, 0), (0, 0), (6, 157), (0, 0), (0, 0), (0, 0), (0, 0), (3, 56), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 460), (0, 0), (0, 0), (4, 82), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 41), (2, 41), (0, 0), (5, 119), (0, 0), (10, 673), (0, 0), (3, 60), (0, 0), (0, 0), (0, 0), (0, 0), (2, 42), (0, 0), (0, 0), (3, 61), (0, 0), (0, 0), (3, 61), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

private def checkOne (n : ℕ) : Bool :=
  if primesList.getD (n - 2) 0 % 5 != 1 then true
  else
    let kf := witnesses.getD (n - 4) (0, 0)
    let k := kf.1
    let fuel := kf.2
    let m := n - k
    let v := 2 ^ k * primesList.getD (m - 1) 0 + 3
    decide (0 < k ∧ k < m ∧ k + m = n) && isPrimeWithFuel v fuel

private theorem checkOne_sound {n : ℕ} (hlo : 3 < n) (hhi : n ≤ 303)
    (hmod : primesList.getD (n - 2) 0 % 5 = 1) (h : checkOne n = true) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧
      (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime := by
  unfold checkOne at h
  have hne : (primesList.getD (n - 2) 0 % 5 != 1) = false := by
    rw [hmod]
    rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hkpos, hkm, hsum⟩, hvprime⟩
  set kf := witnesses.getD (n - 4) (0, 0)
  have hm_lt : n - kf.1 - 1 < 303 := by omega
  have hpr := isPrimeWithFuel_sound hvprime
  rw [primesList_getD hm_lt] at hpr
  exact ⟨kf.1, n - kf.1, hkpos, hkm, hsum, hpr⟩

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | n, count + 1 => checkOne n && checkRange (n + 1) count

private theorem checkRange_sound :
    ∀ count lo, checkRange lo count = true →
      ∀ n, lo ≤ n → n < lo + count → checkOne n = true := by
  intro count
  induction count with
  | zero => intro lo _ n h1 h2; omega
  | succ count ih =>
    intro lo h n h1 h2
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private theorem ok_1 : checkRange 4 60 = true := by decide +kernel
private theorem ok_2 : checkRange 64 60 = true := by decide +kernel
private theorem ok_3 : checkRange 124 60 = true := by decide +kernel
private theorem ok_4 : checkRange 184 60 = true := by decide +kernel
private theorem ok_5 : checkRange 244 60 = true := by decide +kernel

end OMA.Proof_oeis_a233204_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a233204_R2_H1_R1.H1 := by
  intro n hlo hhi hmod
  have hmod' : OMA.Proof_oeis_a233204_R2_H1_R1_H1.primesList.getD (n - 2) 0 % 5 = 1 := by
    rw [OMA.Proof_oeis_a233204_R2_H1_R1_H1.primesList_getD (by omega)]
    exact hmod
  have hchk : OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkOne n = true := by
    by_cases c1 : n < 64
    · exact OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkRange_sound 60 4
        OMA.Proof_oeis_a233204_R2_H1_R1_H1.ok_1 n (by omega) c1
    · by_cases c2 : n < 124
      · exact OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkRange_sound 60 64
          OMA.Proof_oeis_a233204_R2_H1_R1_H1.ok_2 n (by omega) c2
      · by_cases c3 : n < 184
        · exact OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkRange_sound 60 124
            OMA.Proof_oeis_a233204_R2_H1_R1_H1.ok_3 n (by omega) c3
        · by_cases c4 : n < 244
          · exact OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkRange_sound 60 184
              OMA.Proof_oeis_a233204_R2_H1_R1_H1.ok_4 n (by omega) c4
          · exact OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkRange_sound 60 244
              OMA.Proof_oeis_a233204_R2_H1_R1_H1.ok_5 n (by omega) (by omega)
  exact OMA.Proof_oeis_a233204_R2_H1_R1_H1.checkOne_sound hlo hhi hmod' hchk

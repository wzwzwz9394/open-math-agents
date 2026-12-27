import OMAReductions.R_oeis_a393273_R1_H2_R1

-- Step oeis-a393273.R1.H2.R1.H1: for n in [128, 428] the right side is at least n / 4 ≥ 32, since
-- Nat.sqrt (Nat.sqrt n) lies in [1, 4]. A list of 442 primes below 3100 (each checked by trial
-- division up to 56) gives Nat.nth Nat.Prime k < 3100 for k ≤ 430. A chain of checkpoint primes
-- with steps ≤ 64 then bounds every gap nth (k + 1) - nth k by 64.

namespace OMA.A393273Cert

theorem prime_of (n : ℕ) (h2 : 2 ≤ n) (hn : n < 3249)
    (hall : ∀ q ∈ List.range' 2 55, n < q * q ∨ n % q ≠ 0) : n.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  have hq2 := hq.two_le
  have hq57 : n.minFac < 57 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 55 := by
    rw [List.mem_range']
    exact ⟨n.minFac - 2, by omega, by omega⟩
  rcases hall _ hmem with h | h
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def L : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
    401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
    631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
    751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
    877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
    1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
    1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
    1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
    1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
    1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
    1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
    1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
    1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
    1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
    2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
    2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
    2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
    2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
    2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
    2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
    2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
    2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
    2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061,
    3067, 3079, 3083, 3089]

def C : List ℕ :=
  [2, 61, 113, 173, 233, 293, 353, 409, 467, 523, 587, 647, 709, 773, 829, 887, 947, 1009,
    1069, 1129, 1193, 1249, 1307, 1367, 1429, 1493, 1553, 1613, 1669, 1733, 1789, 1847, 1907,
    1951, 2011, 2069, 2131, 2179, 2243, 2297, 2357, 2417, 2477, 2539, 2593, 2657, 2719, 2777,
    2837, 2897, 2957, 3019, 3083, 3137]

theorem hL : ∀ x ∈ L, x < 3100 ∧ 2 ≤ x ∧ ∀ q ∈ List.range' 2 55, x < q * q ∨ x % q ≠ 0 := by
  decide +kernel

theorem hLnd : L.Nodup := by
  decide +kernel

theorem hLlen : L.length = 442 := by
  decide +kernel

theorem hCp : ∀ x ∈ C, x < 3249 ∧ 2 ≤ x ∧ ∀ q ∈ List.range' 2 55, x < q * q ∨ x % q ≠ 0 := by
  decide +kernel

def okA (a : ℕ) : Bool := C.any (fun q => decide (a < q) && decide (q ≤ a + 64))

def chkA : ℕ → Bool
  | 0 => true
  | n + 1 => okA n && chkA n

theorem chkA_spec : ∀ n, chkA n = true → ∀ a < n, okA a = true
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero _)
  | n + 1, h, a, ha => by
    simp only [chkA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
    · exact chkA_spec n h.2 a hlt
    · subst heq
      exact h.1

theorem hA : chkA 3100 = true := by
  decide +kernel

theorem hC (a : ℕ) (ha : a < 3100) : ∃ q ∈ C, a < q ∧ q ≤ a + 64 := by
  have h := chkA_spec 3100 hA a ha
  simp only [okA, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem count_ge : 442 ≤ Nat.count Nat.Prime 3100 := by
  rw [Nat.count_eq_card_filter_range]
  calc 442 = L.toFinset.card := by rw [List.toFinset_card_of_nodup hLnd, hLlen]
    _ ≤ ((Finset.range 3100).filter Nat.Prime).card := by
      apply Finset.card_le_card
      intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨h1, h2, h3⟩ := hL x hx
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨h1, prime_of x h2 (by omega) h3⟩

theorem nth_lt (k : ℕ) (hk : k ≤ 430) : Nat.nth Nat.Prime k < 3100 :=
  Nat.nth_lt_of_lt_count (p := Nat.Prime) (by have := count_ge; omega)

theorem gap (k : ℕ) (hk : k ≤ 430) : Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime k + 64 := by
  obtain ⟨q, hq, h1, h2⟩ := hC _ (nth_lt k hk)
  obtain ⟨c1, c2, c3⟩ := hCp q hq
  have hqp := prime_of q c2 c1 c3
  by_contra hc
  have hlt : q < Nat.nth Nat.Prime (k + 1) := by omega
  have := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) hlt hqp
  omega

end OMA.A393273Cert

theorem OMA.solution : OMA.R_oeis_a393273_R1_H2_R1.H1 := by
  intro n hn1 hn2 j hj
  have hg := OMA.A393273Cert.gap (j + 1) (by omega)
  have e : j + 2 = j + 1 + 1 := rfl
  rw [e]
  have hs1 : Nat.sqrt n < 25 := Nat.sqrt_lt'.mpr (lt_of_le_of_lt hn2 (by norm_num))
  have hs2 : Nat.sqrt (Nat.sqrt n) < 5 := Nat.sqrt_lt'.mpr (lt_of_lt_of_le hs1 (by norm_num))
  have hs3 : 0 < Nat.sqrt (Nat.sqrt n) := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hdiv : n / 4 ≤ n / Nat.sqrt (Nat.sqrt n) := Nat.div_le_div_left (by omega) hs3
  omega

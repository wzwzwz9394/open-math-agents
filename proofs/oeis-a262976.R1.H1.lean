import OMAReductions.R_oeis_a262976_R1
import Mathlib

-- Credit: @Briggs599 for the prime counts and finiteness proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/239900
-- Shifts and coverage adapted from the A282426 shortening by @qwe75983
-- of the original solution by @ToshikiShimizu.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c02200a06df8d068a6425508f162635355e32fd1/proofs/oeis-a282426.R1.H1.lean

namespace A262976Small

open OMA.S_oeis_a262976

def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 75).all (fun d => decide (n < d * d) || n % d != 0)

theorem isPrimeB_iff {n : ℕ} (hn : n < 5929) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hm2 := hmp.two_le
    have hle : Nat.minFac n ≤ 76 := by nlinarith
    rcases h (Nat.minFac n) ⟨hm2, by omega⟩ with h1 | h1
    · nlinarith
    · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h
        have := hp.two_le
        nlinarith

theorem pi_eq (m : ℕ) (hm : m < 5929) :
    Nat.primeCounting m = Nat.count (fun k => isPrimeB k = true) (m + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  exact (isPrimeB_iff (by omega)).symm

def piTab : List ℕ := [0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30, 34, 39, 44, 48, 54, 61, 66, 72, 78, 85, 92, 99, 105, 114, 122, 129, 137, 146, 154, 162, 172, 181, 191, 200, 210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329, 342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487, 503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675, 690, 705, 722, 739, 757]

theorem cnt_tab : ∀ z < 76, piTab.getD z 0 + Nat.count (fun k => isPrimeB (z * z + 1 + k) = true) (2 * z + 1)
    = piTab.getD (z + 1) 0 := by decide +kernel

theorem cnt_sq : ∀ z : ℕ, z < 77 → Nat.count (fun k => isPrimeB k = true) (z * z + 1) = piTab.getD z 0
  | 0, _ => by decide +kernel
  | z + 1, hz => by
    rw [show (z + 1) * (z + 1) + 1 = (z * z + 1) + (2 * z + 1) by ring, Nat.count_add,
      cnt_sq z (by omega)]
    exact cnt_tab z (by omega)

theorem pi_tab (z : ℕ) (hz : z < 77) : Nat.primeCounting (z ^ 2) = piTab.getD z 0 := by
  rw [pi_eq _ (by nlinarith), sq]
  exact cnt_sq z hz

/-- Each allowed translation of a set of natural numbers is a shift of its bitset. -/
private def shifts (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => shifts b f m ||| (b <<< f m)

private theorem read_shift {b n m : ℕ} {f : ℕ → ℕ}
    (h : (shifts b f m).testBit n = true) :
    ∃ i < m, ∃ j, b.testBit j = true ∧ n = j + f i := by
  induction m with
  | zero => simp [shifts] at h
  | succ m ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨i, hi, rest⟩ := ih h
      exact ⟨i, by omega, rest⟩
    · exact ⟨m, by omega, n - f m, h.2, by omega⟩

/-- Start at z = 1. Each bit is a sum of three legal terms. -/
private def sums : ℕ :=
  shifts (shifts (shifts 1 (fun i => piTab.getD (i + 1) 0) 76) (· ^ 2) 55) (2 ^ ·) 12

private theorem covered (n : ℕ) (hn : 0 < n) (hu : n ≤ 3000) :
    sums.testBit n = true := by
  have check : (sums >>> 1) % 2 ^ 3000 = 2 ^ 3000 - 1 := by decide +kernel
  have bit := congrArg (fun b : ℕ => b.testBit (n - 1)) check
  have lt : n - 1 < 3000 := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show 1 + (n - 1) = n by omega, lt, decide_true, Bool.true_and] using bit

theorem lt_pow (x : ℕ) : x < 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Nat.tendsto_primeCounting.eventually_gt_atTop n)
  apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic N)))
  rintro ⟨x, y, z⟩ hmem
  simp only [Set.mem_ofPred_eq, P] at hmem
  obtain ⟨hz, he⟩ := hmem
  simp only [Set.mem_prod, Set.mem_Iic]
  have hx := lt_pow x
  have hy : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
  refine ⟨by omega, by omega, ?_⟩
  by_contra h
  push Not at h
  have hz2 : N ≤ z ^ 2 := by nlinarith
  have := hN (z ^ 2) hz2
  omega

end A262976Small

open A262976Small in
theorem OMA.solution : OMA.R_oeis_a262976_R1.H1 := by
  intro n hn hu
  apply (Set.ncard_pos (fin n)).mpr
  obtain ⟨x, _, r, hr, hn'⟩ := read_shift (covered n hn hu)
  obtain ⟨y, _, s, hs, hr'⟩ := read_shift hr
  obtain ⟨i, hi, t, ht, hs'⟩ := read_shift hs
  have ht0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
  refine ⟨(x, y, i + 1), Nat.succ_pos i, ?_⟩
  change 2 ^ x + y ^ 2 + Nat.primeCounting ((i + 1) ^ 2) = n
  rw [pi_tab (i + 1) (by omega)]
  omega

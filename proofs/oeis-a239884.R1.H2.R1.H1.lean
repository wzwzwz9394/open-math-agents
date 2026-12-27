import OMAReductions.R_oeis_a239884_R1_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt

open scoped BigOperators

namespace OMA.A239884SquareWindow

-- 素因数ごとの寄与は 2m 以下なので、素数の個数で積を評価できる
private theorem centralBinom_upper (m : ℕ) (hm : 0 < m) :
    m.centralBinom ≤ (2 * m) ^ (2 * m).primeCounting := by
  rw [← Nat.prod_pow_factorization_centralBinom]
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have hfilter : (∏ p ∈ (2 * m).primesLE, f p) =
      ∏ p ∈ Finset.range (2 * m + 1), f p := by
    rw [Nat.primesLE_eq_filter_range]
    apply Finset.prod_filter_of_ne
    intro p _ hp
    by_contra hn
    exact hp (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hn])
  change (∏ p ∈ Finset.range (2 * m + 1), f p) ≤ (2 * m) ^ (2 * m).primeCounting
  rw [← hfilter, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun p _ => ?_
  exact Nat.pow_factorization_choose_le (Nat.mul_pos (by decide) hm)

private theorem square_le_two_pow (k : ℕ) (hk : 9 ≤ k) :
    (2 * k + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by
        have hmul := Nat.mul_le_mul_left k hk
        nlinarith only [hk, hmul]
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem primeCounting_square {n : ℕ} (hn : 256 < n) :
    n ≤ (n * n).primeCounting := by
  let k := n / 2
  let m := k * n
  have hk : 9 ≤ k := by dsimp [k]; omega
  have hnm : n ≤ m := by
    simpa [m] using Nat.mul_le_mul_right n (show 1 ≤ k by omega)
  have h2m : 2 * m ≤ n * n := by
    have h : 2 * k ≤ n := by dsimp [k]; omega
    simpa [m, Nat.mul_assoc] using Nat.mul_le_mul_right n h
  have hsq : n * n ≤ 2 ^ k := by
    have h : n ≤ 2 * k + 1 := by dsimp [k]; omega
    simpa [pow_two] using (Nat.pow_le_pow_left h 2).trans (square_le_two_pow k hk)
  have hlarge : 4 ≤ m := by omega
  have hlow : 2 ^ m < m.centralBinom := by
    have h := Nat.four_pow_lt_mul_centralBinom m hlarge
    have h' : (2 ^ m) * 2 ^ m < (2 ^ m) * m.centralBinom := calc
      (2 ^ m) * 2 ^ m = 4 ^ m := by rw [← mul_pow]; rfl
      _ < m * m.centralBinom := h
      _ ≤ (2 ^ m) * m.centralBinom := Nat.mul_le_mul_right _ m.lt_two_pow_self.le
    exact (Nat.lt_of_mul_lt_mul_left h')
  by_contra! hcount
  have hcount' : (2 * m).primeCounting ≤ n :=
    (Nat.monotone_primeCounting h2m).trans hcount.le
  have hup : m.centralBinom ≤ (n * n) ^ n := calc
    _ ≤ (2 * m) ^ (2 * m).primeCounting := centralBinom_upper m (by omega)
    _ ≤ (n * n) ^ (2 * m).primeCounting := Nat.pow_le_pow_left h2m _
    _ ≤ (n * n) ^ n := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hcount'
  have hpow : (n * n) ^ n ≤ 2 ^ m := by
    change (n * n) ^ n ≤ 2 ^ (k * n)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hsq n
  exact hlow.not_ge (hup.trans hpow)

private theorem primeCounting_upper {n : ℕ} (hn : 2 ≤ n) :
    n.primeCounting ≤ n / 2 + 1 := by
  have h := Nat.primeCounting_add_le (a := 2) (k := 2) (by decide) (by decide) (n - 2)
  rw [show 2 + (n - 2) = n by omega,
    show (2 : ℕ).primeCounting = 1 by decide, show Nat.totient 2 = 1 by decide, one_mul] at h
  omega

-- 閾値の定義と素数計数との対応は分割 oeis-a239884.R1.H2.R1 による
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/260124 (@para1lel)
private noncomputable def primeRank (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

private noncomputable def threshold (r : ℕ) : ℕ := primeRank (primeRank r)

private theorem count_ge {r x : ℕ} (hr : 0 < r) :
    r ≤ x.primeCounting ↔ primeRank r ≤ x := by
  have h := Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime (a := r - 1) (b := x + 1)
  change r - 1 < x.primeCounting ↔ primeRank r < x + 1 at h
  omega

private theorem double_ge {r x : ℕ} (hr : 0 < r) :
    r ≤ x.primeCounting.primeCounting ↔ threshold r ≤ x :=
  (count_ge hr).trans (count_ge (Nat.prime_nth_prime _).pos)

private theorem square_window (n : ℕ) (hn : 256 < n) :
    ∃ s : ℕ, 0 < s ∧
      max n (threshold (s * s)) ≤ min (n * n) (threshold (s * s + 1) - 1) := by
  let p := n.primeCounting
  let s := p.sqrt
  have hp : 16 ≤ p := calc
    16 = (53 : ℕ).primeCounting := by decide
    _ ≤ p := Nat.monotone_primeCounting (by omega)
  have hs : 4 ≤ s := Nat.le_sqrt.mpr hp
  have hspos : 0 < s := by omega
  have hss : 0 < s * s := Nat.mul_pos hspos hspos
  have hlo : p.primeCounting ≤ s * s := by
    have h := primeCounting_upper (n := p) (by omega)
    have hsupper : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
    have hsmul := Nat.mul_le_mul_left s hs
    have hbound : p + 2 ≤ 2 * (s * s) := by nlinarith only [hs, hsupper, hsmul]
    omega
  have hhi : s * s ≤ (n * n).primeCounting.primeCounting :=
    (Nat.sqrt_le p).trans (Nat.monotone_primeCounting (primeCounting_square hn))
  have hleft : n < threshold (s * s + 1) := by
    by_contra! h
    have hh := (double_ge (r := s * s + 1) (x := n) (by omega)).mpr h
    change s * s + 1 ≤ p.primeCounting at hh
    omega
  have hright : threshold (s * s) ≤ n * n := (double_ge hss).mp hhi
  obtain ⟨x, hx⟩ := (Nat.surjective_primeCounting.comp Nat.surjective_primeCounting) (s * s)
  change x.primeCounting.primeCounting = s * s at hx
  have hxlo : threshold (s * s) ≤ x := (double_ge hss).mp (by omega)
  have hxhi : x < threshold (s * s + 1) := by
    by_contra! h
    have hh := (double_ge (r := s * s + 1) (x := x) (by omega)).mpr h
    omega
  have hnn : n ≤ n * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ n by omega)
  refine ⟨s, hspos, ?_⟩
  simp only [max_le_iff, le_min_iff]
  omega

end OMA.A239884SquareWindow

theorem OMA.solution : OMA.R_oeis_a239884_R1_H2_R1.H1 :=
  OMA.A239884SquareWindow.square_window

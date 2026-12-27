import OMAStatements.S_mo_385819

-- The first 54 coefficients are carried along as an integer list; the stability claim is divisibility by X^(M+1).
open PowerSeries OMA.S_mo_385819

def S (k : ℕ) (l : List ℤ) := l.zipWith (· - ·) (.replicate (k + 1) 0 ++ l)

def c : ℕ → List ℤ
  | 0 => 1 :: .replicate 53 0
  | M + 1 => (S M)^[26] (c M)

theorem r M : ∀ n < 54, (c M)[n]? = some (coeff n (eta26 M)) := by
  induction M with
  | zero => intro n _; interval_cases n <;> simp [eta26, c, coeff_one]
  | succ M i =>
    rw [eta26, Finset.prod_range_succ, mul_pow, ← eta26, c]
    generalize 26 = j
    induction j with
    | zero => simpa
    | succ j i =>
      intro n h
      rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply', mul_sub, map_sub, coeff_mul_X_pow', mul_one, S, List.getElem?_zipWith, i _ h, List.getElem?_append]
      by_cases l : n < M + 1
      · simp [l, l.not_ge]
      · simp [l, not_lt.1 l, i (n - (M + 1)) (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_385819.main := by
  have a M n (h : n ≤ M) : coeff n (eta26 (M + 1)) = coeff n (eta26 M) :=
    sub_eq_zero.1 ((map_sub (coeff n) _ _).symm.trans (X_pow_dvd_iff.1 (dvd_trans ⟨-∏ k ∈ Finset.range M, (1 - X ^ (k + 1)), by rw [Finset.prod_range_succ]; ring⟩ (sub_dvd_pow_sub_pow _ _ 26)) n (Nat.lt_add_one_of_le h)))
  refine ⟨a, fun M h => ?_⟩
  have k n (l : n < 54) : (c 54)[n]? = some (coeff n (eta26 M)) := by
    rw [r _ _ l]
    induction M, h using Nat.le_induction with
    | base => rfl
    | succ M h i => rw [i, a M _ (by omega)]
  have : (c 54)[0]? = some 1 ∧ (c 54)[1]? = some (-26) ∧ (c 54)[2]? = some 299 ∧ (c 54)[3]? = some (-1950) ∧ (c 54)[4]? = some 7475 ∧
      ∀ n < 54, ((c 54)[n]? = some 0 ↔ n ∈ ({9, 20, 31, 42, 43, 53} : Finset ℕ)) := by decide +kernel
  grind

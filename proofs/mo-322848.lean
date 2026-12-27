import OMAStatements.S_mo_322848

namespace OMA.S_mo_322848
open Polynomial Finset

theorem G_closed : ∀ n k, gaussianMinusOne n k =
    if n % 2 = 0 ∧ k % 2 = 1 then 0 else ((n / 2).choose (k / 2) : ℤ)
  | _, 0 => by simp [gaussianMinusOne]
  | 0, k + 1 => by
    rw [gaussianMinusOne]; split_ifs
    · rfl
    · simp [Nat.choose_eq_zero_of_lt (show 0 < (k + 1) / 2 by omega)]
  | n + 1, k + 1 => by
    rw [gaussianMinusOne, G_closed n k, G_closed n (k + 1),
      show (-1 : ℤ) ^ (k + 1) = if k % 2 = 1 then 1 else -1 by
        rcases Nat.even_or_odd' k with ⟨_, rfl | rfl⟩ <;> simp [pow_add, pow_mul]]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    split_ifs <;> try omega
    · simp [show (n + 1) / 2 = n / 2 by omega, show (k + 1) / 2 = k / 2 by omega]
    · simp [show (n + 1) / 2 = n / 2 by omega]
    · simp [show (k + 1) / 2 = k / 2 by omega]
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega, show (k + 1) / 2 = k / 2 + 1 by omega,
        Nat.choose_succ_succ]; push_cast; ring

theorem G_nonneg (n k : ℕ) : 0 ≤ gaussianMinusOne n k := by
  rw [G_closed]; split_ifs <;> positivity

theorem G_symm (n k : ℕ) (h : k ≤ n) : gaussianMinusOne n (n - k) = gaussianMinusOne n k := by
  rw [G_closed, G_closed]
  split_ifs <;> first
    | rfl
    | omega
    | rw [show (n - k) / 2 = n / 2 - k / 2 by omega, Nat.choose_symm (by omega)]

theorem B_succ (n : ℕ) : eulerianMinusOne (n + 1) = ∑ k ∈ range (n + 1),
    C (gaussianMinusOne (n + 1) (k + 1)) *
      (geometricPolynomial (k + 1) * (X ^ (n - k) + X) +
        C ((2 : ℤ) ^ (k + 1)) * X * geometricPolynomial k * eulerianMinusOne (n - k)) := by
  rw [eulerianMinusOne, ← Fin.sum_univ_eq_sum_range]

theorem coeff_S (k i : ℕ) : (geometricPolynomial k).coeff i = if i < k then 1 else 0 := by
  simp [geometricPolynomial, coeff_X_pow]

theorem invariant : ∀ N, (eulerianMinusOne N).natDegree ≤ N ∧
    reflect N (eulerianMinusOne N) = eulerianMinusOne N
  | 0 => by simp [eulerianMinusOne, reflect_zero]
  | n + 1 => by
    have hSd (k : ℕ) : (geometricPolynomial (k + 1)).natDegree ≤ k :=
      natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [coeff_S, if_neg (by omega)]
    have hPd (m : ℕ) : ((X : ℤ[X]) ^ m + X).natDegree ≤ m + 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    have hSr (k : ℕ) : reflect k (geometricPolynomial (k + 1)) = geometricPolynomial (k + 1) := by
      ext i; rw [coeff_reflect, coeff_S, coeff_S]
      by_cases h : i ≤ k
      · simp [revAt_le h]; omega
      · rw [revAt_eq_self_of_lt (by omega)]
    have hXr (N : ℕ) (h : 1 ≤ N) : reflect N (X : ℤ[X]) = X ^ (N - 1) := by
      simpa [revAt_le h] using reflect_monomial (R := ℤ) N 1
    have hXS (k : ℕ) : (X * geometricPolynomial k).natDegree ≤ k + 1 ∧
        reflect (k + 1) (X * geometricPolynomial k) = X * geometricPolynomial k := by
      cases k with
      | zero => simp [geometricPolynomial, reflect_zero]
      | succ k =>
        refine ⟨(natDegree_mul_le_of_le natDegree_X_le (hSd k)).trans (by omega), ?_⟩
        rw [show k + 1 + 1 = 2 + k by omega,
          reflect_mul _ _ (natDegree_X_le.trans (by omega)) (hSd k), hSr, hXr 2 (by omega)]
        simp
    rw [B_succ]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun k hk => ?_, ?_⟩
    · have := mem_range.1 hk
      have ⟨h1, _⟩ := invariant (n - k)
      refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
        ((natDegree_mul_le_of_le (hSd k) (hPd _)).trans (by omega)) ?_)
      rw [mul_assoc, mul_assoc]
      exact (natDegree_C_mul_le _ _).trans (by
        rw [← mul_assoc]; exact (natDegree_mul_le_of_le (hXS k).1 h1).trans (by omega))
    · rw [show ∀ (s : Finset ℕ) (f : ℕ → ℤ[X]),
          reflect (n + 1) (∑ i ∈ s, f i) = ∑ i ∈ s, reflect (n + 1) (f i) from
        fun s f => map_sum (⟨⟨reflect (n + 1), reflect_zero⟩, fun p q => reflect_add p q _⟩ : ℤ[X] →+ ℤ[X]) f s]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      have ⟨h1, h2⟩ := invariant (n - k)
      rw [reflect_C_mul, reflect_add]
      congr 2
      · rw [show n + 1 = k + (n - k + 1) by omega, reflect_mul _ _ (hSd k) (hPd _), hSr,
          reflect_add, reflect_monomial, revAt_le (by omega : n - k ≤ n - k + 1), hXr _ (by omega)]
        simp [add_comm]
      · rw [mul_assoc, mul_assoc, reflect_C_mul, ← mul_assoc,
          show n + 1 = (k + 1) + (n - k) by omega,
          reflect_mul _ _ (hXS k).1 h1, (hXS k).2, h2]

theorem palin (N j : ℕ) (h : j ≤ N) :
    (eulerianMinusOne N).coeff (N - j) = (eulerianMinusOne N).coeff j := by
  simpa [coeff_reflect, revAt_le h] using congrArg (·.coeff j) (invariant N).2

theorem coeff_zero_B (n : ℕ) : (eulerianMinusOne (n + 1)).coeff 0 = 1 := by
  rw [B_succ, finsetSum_coeff, sum_eq_single n]
  · simp [G_closed, show ¬ ((n + 1) % 2 = 0 ∧ (n + 1) % 2 = 1) by omega,
      eulerianMinusOne, coeff_add, mul_coeff_zero, coeff_S]
  · intro k hk hkn
    simp [coeff_add, mul_coeff_zero, coeff_S, coeff_X_pow]
    intro h; have := mem_range.1 hk; omega
  · simp

theorem Q_all : ∀ N a b, a ≤ b → a + b ≤ N →
    (eulerianMinusOne N).coeff a ≤ (eulerianMinusOne N).coeff b
  | 0 => by intro _ _ _ _; simp [eulerianMinusOne]
  | n + 1 => by
    have hs : ∀ j, 2 * j + 1 ≤ n + 1 →
        (eulerianMinusOne (n + 1)).coeff j ≤ (eulerianMinusOne (n + 1)).coeff (j + 1) := by
      intro j hj
      by_cases he : 2 * j + 1 = n + 1
      · rw [← palin (n + 1) (j + 1) (by omega), show n + 1 - (j + 1) = j by omega]
      have hj' : 2 * j + 1 ≤ n := by omega
      have hd : (eulerianMinusOne (n + 1)).coeff (j + 1) - (eulerianMinusOne (n + 1)).coeff j =
          ∑ k ∈ range (n + 1), gaussianMinusOne (n + 1) (k + 1) *
            ((((1 : ℤ[X]) - X ^ (k + 1)) * (X ^ (n - k) + X)).coeff (j + 1) +
              2 ^ (k + 1) * ((1 - X ^ k) * eulerianMinusOne (n - k)).coeff j) := by
        have h : (1 - X) * eulerianMinusOne (n + 1) = ∑ k ∈ range (n + 1),
            C (gaussianMinusOne (n + 1) (k + 1)) * ((1 - X ^ (k + 1)) * (X ^ (n - k) + X) +
              C ((2 : ℤ) ^ (k + 1)) * (X * ((1 - X ^ k) * eulerianMinusOne (n - k)))) := by
          rw [B_succ, mul_sum]
          exact sum_congr rfl fun k _ => by
            simp only [geometricPolynomial]
            rw [← mul_neg_geom_sum (X : ℤ[X]) (k + 1), ← mul_neg_geom_sum (X : ℤ[X]) k]; ring
        have h2 := congrArg (·.coeff (j + 1)) h
        simp only [coeff_X_mul, finsetSum_coeff, coeff_C_mul, coeff_add] at h2
        rw [← h2, sub_mul, one_mul, coeff_sub, coeff_X_mul]
      rw [← sub_nonneg, hd]
      have t1 (k : ℕ) (hk : k ≤ n) : -(if k + 1 = j then (1 : ℤ) else 0) ≤
          (((1 : ℤ[X]) - X ^ (k + 1)) * (X ^ (n - k) + X)).coeff (j + 1) := by
        rw [show ((1 : ℤ[X]) - X ^ (k + 1)) * (X ^ (n - k) + X) =
          X ^ (n - k) + X ^ 1 - X ^ (n + 1) - X ^ (k + 2) by
            rw [show n + 1 = (k + 1) + (n - k) by omega]; ring]
        simp only [coeff_sub, coeff_add, coeff_X_pow]; split_ifs <;> omega
      have t2 (k : ℕ) (hk : k ≤ n) : 0 ≤ ((1 - X ^ k) * eulerianMinusOne (n - k)).coeff j := by
        rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
        split_ifs with h
        · exact sub_nonneg.2 (Q_all _ _ _ (by omega) (by omega))
        · rw [sub_zero]; cases hm : n - k with
          | zero => simp [eulerianMinusOne]
          | succ m =>
            by_cases hjm : j ≤ m + 1
            · linarith [Q_all (m + 1) 0 j (by omega) (by omega), coeff_zero_B m]
            · rw [coeff_eq_zero_of_natDegree_lt (by have := (invariant (m + 1)).1; omega)]
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact sum_nonneg fun k hk => by
          have hk' : k ≤ n := by have := mem_range.1 hk; omega
          have h1 := t1 k hk'; rw [if_neg (by omega)] at h1
          exact mul_nonneg (G_nonneg _ _) (add_nonneg (by linarith)
            (mul_nonneg (by positivity) (t2 k hk')))
      · refine le_trans (le_of_eq (b := ∑ k ∈ range (n + 1),
            ((if k = n - j then gaussianMinusOne (n + 1) j else 0) -
              (if k = j - 1 then gaussianMinusOne (n + 1) j else 0))) ?_) (sum_le_sum fun k hk => ?_)
        · rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq',
            if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)), sub_self]
        · have hk' : k ≤ n := by have := mem_range.1 hk; omega
          have h1 := t1 k hk'; have h2 := t2 k hk'
          have hG := G_nonneg (n + 1) (k + 1)
          have hp : (1 : ℤ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
          by_cases hkn : k = n - j
          · rw [if_pos hkn, if_neg (by omega), sub_zero]
            rw [if_neg (by omega)] at h1
            have ht2 : ((1 - X ^ k) * eulerianMinusOne (n - k)).coeff j = 1 := by
              rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero,
                show n - k = j by omega]
              obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
              rw [hi, ← palin (i + 1) (i + 1) le_rfl, Nat.sub_self, coeff_zero_B]
            rw [ht2, show gaussianMinusOne (n + 1) (k + 1) = gaussianMinusOne (n + 1) j by
              rw [← G_symm (n + 1) j (by omega)]; congr 1; omega]
            nlinarith [G_nonneg (n + 1) j]
          · rw [if_neg hkn, zero_sub]
            by_cases hkj : k = j - 1
            · rw [if_pos hkj, show gaussianMinusOne (n + 1) j = gaussianMinusOne (n + 1) (k + 1) by
                congr 1; omega]
              rw [if_pos (by omega)] at h1
              have hAB : (-1 : ℤ) ≤ (((1 : ℤ[X]) - X ^ (k + 1)) * (X ^ (n - k) + X)).coeff (j + 1) +
                  2 ^ (k + 1) * ((1 - X ^ k) * eulerianMinusOne (n - k)).coeff j := by
                linarith [mul_nonneg (show (0 : ℤ) ≤ 2 ^ (k + 1) by positivity) h2]
              linarith [mul_le_mul_of_nonneg_left hAB hG]
            · rw [if_neg hkj, neg_zero]; rw [if_neg (by omega)] at h1
              exact mul_nonneg hG (add_nonneg (by linarith) (mul_nonneg (by positivity) h2))
    have mono : ∀ b a, a ≤ b → 2 * b ≤ n + 1 →
        (eulerianMinusOne (n + 1)).coeff a ≤ (eulerianMinusOne (n + 1)).coeff b := by
      intro b; induction b with
      | zero => intro a ha _; simp [Nat.le_zero.1 ha]
      | succ b ih =>
        intro a ha hb
        rcases eq_or_lt_of_le ha with rfl | _
        · exact le_rfl
        · exact (ih a (by omega) (by omega)).trans (hs b (by omega))
    intro a b hab habN
    by_cases hb : 2 * b ≤ n + 1
    · exact mono b a hab hb
    · rw [← palin (n + 1) b (by omega)]; exact mono (n + 1 - b) a (by omega) (by omega)

end OMA.S_mo_322848

theorem OMA.solution : type_of% @OMA.S_mo_322848.main := by
  intro N _
  exact ⟨N / 2, Nat.div_le_self N 2,
    fun a ha b hb hab => OMA.S_mo_322848.Q_all N a b hab (by simp only [Set.mem_Icc] at ha hb; omega),
    fun a ha b hb hab => by
      simp only [Set.mem_Icc] at ha hb
      rcases eq_or_lt_of_le hab with rfl | _
      · exact le_rfl
      dsimp only
      rw [← OMA.S_mo_322848.palin N b hb.2, ← OMA.S_mo_322848.palin N a ha.2]
      exact OMA.S_mo_322848.Q_all N _ _ (by omega) (by omega)⟩

import OMAStatements.S_mo_339883

namespace OMA.P_mo_339883

open MvPolynomial Finset Function

variable {σ : Type} [DecidableEq σ]

/-- Q S l = prod over j in S, j != l, of (x_j - x_l). -/
noncomputable def Q (S : Finset σ) (l : σ) : MvPolynomial σ ℚ := ∏ j ∈ S.erase l, (X j - X l)

/-- The Dyson numerator on the variables in S. -/
noncomputable def G (S : Finset σ) (a : σ → ℕ) : MvPolynomial σ ℚ := ∏ l ∈ S, Q S l ^ a l

/-- The target exponent on the variables in S. -/
noncomputable def mono (S : Finset σ) (a : σ → ℕ) : σ →₀ ℕ := ∑ j ∈ S, Finsupp.single j ((∑ i ∈ S, a i) - a j)

/-- The exponent of prod over j in S, j != i, of x_j. -/
noncomputable def uu (S : Finset σ) (i : σ) : σ →₀ ℕ := ∑ j ∈ S.erase i, Finsupp.single j 1

/-- Lagrange interpolation of the constant 1 at the nodes x_j, evaluated at 0, with denominators cleared. -/
lemma lagrange (S : Finset σ) (hS : S.Nonempty) :
    ∑ i ∈ S, (∏ j ∈ S.erase i, (X j : MvPolynomial σ ℚ)) * ∏ l ∈ S.erase i, Q S l =
      ∏ l ∈ S, Q S l := by
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ), Injective φ :=
    ⟨_, IsFractionRing.injective _ _⟩
  have hv : Injective fun j => φ (X j) := hφ.comp X_injective
  have h := congrArg (Polynomial.eval 0) (Lagrange.sum_basis hv.injOn hS)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub] at h
  apply hφ
  simp only [map_sum, map_mul, map_prod, map_sub, Q]
  refine .trans ?_ (one_mul _)
  rw [← h, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase S _ hi, ← mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have : φ (X i) - φ (X j) ≠ 0 := sub_ne_zero.2 (hv.ne (ne_of_mem_erase hj).symm)
  field_simp
  ring

/-- p = x_i^d + (terms of x_i-degree < d). -/
def Top (i : σ) (d : ℕ) (p : MvPolynomial σ ℚ) : Prop :=
  ∀ m : σ →₀ ℕ, d ≤ m i → coeff m p = coeff m (X i ^ d)

lemma top_mul {i : σ} {d e : ℕ} {p q : MvPolynomial σ ℚ} (hp : Top i d p) (hq : Top i e q) :
    Top i (d + e) (p * q) := by
  intro m hm
  rw [pow_add, coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← mem_antidiagonal.1 hx] at hm
  simp at hm
  by_cases h : d ≤ x.1 i
  · rw [hp _ h]
    by_cases h' : e ≤ x.2 i
    · rw [hq _ h']
    · rw [coeff_X_pow i x.1, if_neg fun h'' => by simp [← h''] at hm; omega, zero_mul, zero_mul]
  · rw [hq _ (by omega), coeff_X_pow i x.2, if_neg fun h'' => by simp [← h''] at hm; omega, mul_zero,
      mul_zero]

lemma top_X {i l : σ} (hl : l ≠ i) : Top i 1 (X i - X l : MvPolynomial σ ℚ) := by
  intro m hm
  rw [coeff_sub, pow_one, sub_eq_self, coeff_X, if_neg]
  rintro rfl
  simp [hl] at hm

lemma top_pow {i : σ} {p : MvPolynomial σ ℚ} (hp : Top i 1 p) (n : ℕ) : Top i n (p ^ n) := by
  induction n with
  | zero => simp [Top]
  | succ n ih => rw [pow_succ]; exact top_mul ih hp

lemma top_prod (i : σ) (a : σ → ℕ) (T : Finset σ) (hiT : i ∉ T) :
    Top i (∑ l ∈ T, a l) (∏ l ∈ T, (X i - X l : MvPolynomial σ ℚ) ^ a l) := by
  induction T using Finset.induction_on with
  | empty => simp [Top]
  | insert l T hl ih =>
    rw [prod_insert hl, sum_insert hl]
    exact top_mul (top_pow (top_X (ne_of_mem_of_not_mem (mem_insert_self l T) hiT)) _)
      (ih (mt mem_insert_of_mem hiT))

lemma coeff_top {i : σ} {P H : MvPolynomial σ ℚ} {A : ℕ} (hP : P ∈ supported ℚ {j | j ≠ i})
    (hH : Top i A H)
    (m : σ →₀ ℕ) (hm : m i = 0) :
    coeff (m + Finsupp.single i A) (P * H) = coeff m P := by
  rw [← mul_one (coeff m P), ← coeff_mul_monomial m (Finsupp.single i A), ← X_pow_eq_monomial,
    coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have := congrArg (· i) (mem_antidiagonal.1 hx)
  simp [hm] at this
  by_cases h : x.1 i = 0
  · rw [hH _ (by omega)]
  · simp [notMem_support_iff.1 fun h' => h (mem_support_notMem_vars_zero h' fun hv =>
      mem_supported.1 hP hv rfl)]

lemma G_rec (S : Finset σ) (hS : S.Nonempty) (a : σ → ℕ) (ha : ∀ i ∈ S, 1 ≤ a i) :
    G S a = ∑ i ∈ S, monomial (uu S i) 1 * G S (update a i (a i - 1)) := by
  have h : ∀ T ⊆ S, ∏ l ∈ T, Q S l ^ a l = (∏ l ∈ T, Q S l ^ (a l - 1)) * ∏ l ∈ T, Q S l :=
    fun T hT => by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun l hl => by rw [← pow_succ, Nat.sub_add_cancel (ha l (hT hl))]
  rw [G, h S subset_rfl, ← lagrange S hS, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h2 : G S (update a i (a i - 1)) = Q S i ^ (a i - 1) * ∏ l ∈ S.erase i, Q S l ^ a l := by
    rw [G, ← mul_prod_erase S _ hi, update_self]
    congr 1
    exact prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]
  have hX : monomial (uu S i) (1 : ℚ) = ∏ j ∈ S.erase i, X j := by
    rw [uu, monomial_sum_one]
    rfl
  rw [h2, h _ (erase_subset i S), ← mul_prod_erase S _ hi, hX]
  ring

lemma sum_update (S : Finset σ) (a : σ → ℕ) (i : σ) (hi : i ∈ S) (hai : 1 ≤ a i) :
    ∑ l ∈ S, update a i (a i - 1) l = (∑ l ∈ S, a l) - 1 := by
  rw [sum_update_of_mem hi, sdiff_singleton_eq_erase, ← add_sum_erase S a hi]
  omega

lemma mono_add (S : Finset σ) (a : σ → ℕ) (i : σ) (hi : i ∈ S) (ha : ∀ j ∈ S, 1 ≤ a j) :
    mono S a = uu S i + mono S (update a i (a i - 1)) := by
  ext x
  simp only [Finsupp.add_apply, mono, uu, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq',
    sum_update S a i hi (ha i hi)]
  have e := (add_sum_erase S a hi).symm
  have := ha i hi
  by_cases hx : x = i
  · subst hx
    simp [hi]
    omega
  · rw [update_of_ne hx]
    by_cases hxS : x ∈ S
    · have : a x ≤ ∑ l ∈ S.erase i, a l :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hx, hxS⟩)
      simp [hx, hxS]
      omega
    · simp [hxS]

theorem claim (N : ℕ) : ∀ (S : Finset σ) (a : σ → ℕ), S.card + ∑ i ∈ S, a i = N →
    coeff (mono S a) (G S a) = ((∑ i ∈ S, a i).factorial : ℚ) / ∏ i ∈ S, ((a i).factorial : ℚ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S a hN
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [G, mono]
  by_cases h0 : ∃ i ∈ S, a i = 0
  · obtain ⟨i, hi, hai⟩ := h0
    have hsum := sum_erase S hai
    have hG : G S a = G (S.erase i) a * ∏ l ∈ S.erase i, (X i - X l : MvPolynomial σ ℚ) ^ a l := by
      rw [G, ← mul_prod_erase S _ hi, hai, pow_zero, one_mul, G, ← prod_mul_distrib]
      refine prod_congr rfl fun l hl => ?_
      rw [Q, Q, ← mul_prod_erase (S.erase l) _ (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hi⟩),
        erase_right_comm, mul_pow, mul_comm]
    have hmono : mono S a = mono (S.erase i) a + Finsupp.single i (∑ l ∈ S.erase i, a l) := by
      rw [mono, mono, ← hsum, ← add_sum_erase S _ hi, hai, Nat.sub_zero, add_comm]
    have hP : G (S.erase i) a ∈ supported ℚ {j | j ≠ i} := by
      refine prod_mem fun l hl => pow_mem (prod_mem fun j hj => sub_mem ?_ ?_) _
      · simpa using ne_of_mem_erase (mem_of_mem_erase hj)
      · simpa using ne_of_mem_erase hl
    rw [hmono, hG, coeff_top hP (top_prod i a _ (notMem_erase i S)) _ (by
      simp only [mono, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']; simp), ← hsum,
      ← mul_prod_erase S _ hi, hai]
    have := card_erase_lt_of_mem hi
    simpa using ih _ (by omega) (S.erase i) a rfl
  · have ha : ∀ i ∈ S, 1 ≤ a i := fun i hi => Nat.one_le_iff_ne_zero.2 fun h => h0 ⟨i, hi, h⟩
    rw [G_rec S hS a ha, coeff_sum]
    obtain ⟨i0, hi0⟩ := hS
    have hA : 1 ≤ ∑ l ∈ S, a l := (ha i0 hi0).trans (single_le_sum (fun _ _ => Nat.zero_le _) hi0)
    rw [← Nat.mul_factorial_pred (by omega : ∑ l ∈ S, a l ≠ 0), Nat.cast_mul, mul_comm,
      Nat.cast_sum, mul_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hai := ha i hi
    have hp : ∏ l ∈ S, ((update a i (a i - 1) l).factorial : ℚ) =
        ((a i - 1).factorial : ℚ) * ∏ l ∈ S.erase i, ((a l).factorial : ℚ) := by
      rw [← mul_prod_erase S _ hi, update_self]
      congr 1
      exact prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]
    rw [mono_add S a i hi ha, coeff_monomial_mul, one_mul,
      ih _ (by rw [sum_update S a i hi hai]; omega) S _ rfl, sum_update S a i hi hai, hp,
      ← mul_prod_erase S _ hi, ← Nat.mul_factorial_pred (by omega : a i ≠ 0), Nat.cast_mul,
      mul_assoc, mul_comm (a i : ℚ),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (by omega) : (a i : ℚ) ≠ 0)]

end OMA.P_mo_339883

open OMA.S_mo_339883 OMA.P_mo_339883 in
theorem OMA.solution : type_of% @OMA.S_mo_339883.main := by
  have key (n) (a : Fin n → ℕ) : MvPolynomial.coeff (dysonMono n a) (dysonNum n a) =
      ((∑ i, a i).factorial : ℚ) / ∏ i, ((a i).factorial : ℚ) := by
    rw [show dysonNum n a = G Finset.univ a by simp only [dysonNum, G, Q, Finset.prod_pow]]
    exact claim _ Finset.univ a rfl
  refine ⟨key, fun n k => ?_⟩
  rw [key]
  simp

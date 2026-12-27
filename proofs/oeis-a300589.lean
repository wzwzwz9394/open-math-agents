import OMAStatements.S_oeis_a300589
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @HBreitkreutz
-- Credit: @matteson (shorter proof #140415)
-- Credit: @StarrySky123123 (Euler derivative and coefficient simplification)
-- Source: https://oeis.org/A300617 (Paul D. Hanna)
-- Source: https://oeis.org/A300589 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/38473 (truncation)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377156 (A300617)
namespace OMA.A300589Proof

open OMA.S_oeis_a300589 (truncation expCoeff)
open PowerSeries

noncomputable def expMultiple (g : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  subst (C (n : ℚ) * g) (PowerSeries.exp ℚ)

variable {R : Type*} [CommRing R]

/-- The Euler derivative multiplies the coefficient in degree n by n. -/
noncomputable def euler (f : PowerSeries R) : PowerSeries R :=
  X * derivative R f

lemma euler_coeff (f : PowerSeries R) (n : ℕ) :
    coeff n (euler f) = (n : R) * coeff n f := by
  cases n <;> simp [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma euler_X : euler (X : PowerSeries R) = X := by simp [euler]

lemma euler_add (f g : PowerSeries R) : euler (f + g) = euler f + euler g := by
  simp [euler, mul_add]

lemma euler_sub (f g : PowerSeries R) : euler (f - g) = euler f - euler g := by
  simp [euler, mul_sub]

lemma euler_mul (f g : PowerSeries R) :
    euler (f * g) = euler f * g + f * euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

/-- Clearing the factor of X permits the entire calculation in the power-series ring. -/
lemma normalization (g v a : PowerSeries R)
    (ha : X * a = X * (g * g + v + v) - v * v)
    (hx : (1 - euler g) * v = X) (hv : euler v = (1 - euler g) * g) :
    euler (euler a + a) = g + g := by
  have hprod : v * euler v = X * g := by rw [hv, ← hx]; ring
  have hsum : g * euler g + euler v = g := by rw [hv]; ring
  have hd := congrArg euler ha
  simp only [euler_mul, euler_X, euler_add, euler_sub] at hd
  have hcancel : X * (euler a + a) = X * (g * g + v + v) := by
    linear_combination hd + 2 * X * hsum - 2 * hprod
  have hinner : euler a + a = g * g + v + v := by
    exact X_mul_cancel hcancel
  rw [hinner, euler_add, euler_add, euler_mul]
  linear_combination 2 * hsum

lemma exponential_zero (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff 0 (expMultiple g n) = 1 := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  unfold expMultiple
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero ht), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma euler_exponential (g : PowerSeries ℚ) (hg : constantCoeff g = 0) (n : ℕ) :
    euler (expMultiple g n) = C (n : ℚ) * (euler g * expMultiple g n) := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  have hs : HasSubst (C (n : ℚ) * g) := HasSubst.of_constantCoeff_zero ht
  unfold euler expMultiple
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- Formal integration by parts at a fixed positive degree. -/
lemma coefficient_parts (f e q : PowerSeries R) (n : ℕ)
    (he : euler e = C (n : R) * (q * e)) :
    coeff n (euler f * e) = (n : R) * coeff n (f * (1 - q) * e) := by
  have h := euler_coeff (f * e) n
  rw [euler_mul, map_add, he,
    show f * (C (n : R) * (q * e)) = C (n : R) * (f * q * e) by ring,
    coeff_C_mul] at h
  rw [show f * (1 - q) * e = f * e - f * q * e by ring, map_sub]
  linear_combination h

/-- Over any domain, arbitrary weights with nonzero constant terms suffice.
The lowest nonzero coefficient cannot disappear in the corresponding product. -/
lemma diagonal_vanish [IsDomain R] (f : PowerSeries R) (e : ℕ → PowerSeries R)
    (he : ∀ n, coeff 0 (e n) ≠ 0) (hf : ∀ n, coeff n (f * e n) = 0) :
    f = 0 := by
  by_contra h
  let n := f.order.toNat
  have hz : (e n).order = ↑(0 : ℕ) :=
    order_eq_nat.mpr ⟨he n, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have ht : (f * e n).order = ↑n := by
    rw [order_mul, hz, Nat.cast_zero, add_zero]
    exact (ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr h)).symm
  exact (order_eq_nat.mp ht).1 (hf n)

/-- The defining expMultiple identities force the second differential equation,
given the first one. -/
lemma flow_of_coefficients (g v : PowerSeries ℚ) (hg : constantCoeff g = 0)
    (hx : (1 - euler g) * v = X)
    (hsource : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    euler v = (1 - euler g) * g := by
  apply sub_eq_zero.mp
  apply diagonal_vanish _ (expMultiple g) (fun n => by rw [exponential_zero g hg]; exact one_ne_zero)
  intro n
  cases n with
  | zero => simp [euler, coeff_zero_eq_constantCoeff, hg]
  | succ k =>
    let e := expMultiple g (k + 1)
    let q := euler g
    have he : euler e = C ((k + 1 : ℕ) : ℚ) * (q * e) := euler_exponential g hg _
    have hg' := coefficient_parts g e q (k + 1) he
    have hv' := coefficient_parts v e q (k + 1) he
    have hdegree := euler_coeff e (k + 1)
    rw [he, coeff_C_mul] at hdegree
    have hn : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hco : coeff (k + 1) (q * e) = coeff (k + 1) e :=
      mul_left_cancel₀ hn hdegree
    have hx' : v * (1 - q) = X := (mul_comm _ _).trans hx
    rw [hx', coeff_succ_X_mul] at hv'
    have hdef := hsource (k+1) (Nat.succ_pos k)
    change coeff (k + 1) ((euler v - (1 - q) * g) * e) = 0
    rw [sub_mul, map_sub, sub_eq_zero, mul_comm (1 - q) g]
    apply mul_left_cancel₀ hn
    rw [← hg', hco, hdef, hv', Nat.add_sub_cancel, pow_two, mul_assoc]

abbrev integers : Subring ℚ := (Int.castRingHom ℚ).range

lemma integer_product (f h : PowerSeries ℚ)
    (hf : ∀ i, coeff i f ∈ integers) (hh : ∀ j, coeff j h ∈ integers) (n : ℕ) :
    coeff n (f * h) ∈ integers := by
  rw [coeff_mul]
  exact integers.sum_mem fun ⟨i, j⟩ _ => integers.mul_mem (hf i) (hh j)

lemma integer_product_lower (S : Subring R) (f h : PowerSeries R) (n : ℕ)
    (f0 : coeff 0 f = 0) (h0 : coeff 0 h = 0)
    (hf : ∀ i < n, coeff i f ∈ S) (hh : ∀ j < n, coeff j h ∈ S) :
    coeff n (f * h) ∈ S := by
  rw [coeff_mul]
  apply S.sum_mem
  rintro ⟨i, j⟩ hij
  have hsum : i + j = n := by simpa using hij
  change coeff i f * coeff j h ∈ S
  by_cases hi : i = 0
  · simp [hi, f0]
  by_cases hj : j = 0
  · simp [hj, h0]
  exact S.mul_mem (hf _ (by omega)) (hh _ (by omega))

/-- The coupled flow descends to every subring of its coefficient ring. -/
lemma integer_flow (S : Subring R) (g v : PowerSeries R) (hg : constantCoeff g = 0)
    (hx : (1 - euler g) * v = X) (hv : euler v = (1 - euler g) * g) :
    ∀ n, coeff n v ∈ S ∧ coeff n g ∈ S := by
  have hg0 : coeff 0 g = 0 := by simpa only [coeff_zero_eq_constantCoeff] using hg
  have h0 := congrArg constantCoeff hx
  have hv0 : coeff 0 v = 0 := by simpa [euler, coeff_zero_eq_constantCoeff] using h0
  have hq0 : coeff 0 (euler g) = 0 := by simp [euler_coeff]
  have vr : v = X + euler g * v := by linear_combination hx
  have gr : g = euler v + euler g * g := by linear_combination -hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have dq : ∀ j < n, coeff j (euler g) ∈ S := by
      intro j hj
      rw [euler_coeff]
      exact S.mul_mem (natCast_mem S j) (ih j hj).2
    have cx : coeff n (X : PowerSeries R) ∈ S := by
      by_cases hn : n = 1 <;> simp [coeff_X, hn]
    have vi : coeff n v ∈ S := by
      rw [congrArg (coeff n) vr, map_add]
      exact S.add_mem cx (integer_product_lower S _ _ n hq0 hv0 dq fun j hj => (ih j hj).1)
    refine ⟨vi, ?_⟩
    rw [congrArg (coeff n) gr, map_add, euler_coeff]
    exact S.add_mem (S.mul_mem (natCast_mem S n) vi)
      (integer_product_lower S _ _ n hq0 hg0 dq fun j hj => (ih j hj).2)

/-- For every rational series satisfying the OEIS expMultiple identity,
each positive-degree coefficient is an integral multiple of its triangular number. -/
theorem source_integrality (g : PowerSeries ℚ) (hg : constantCoeff g = 0)
    (hs : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    ∀ n : ℕ, 0 < n → ∃ b : ℤ, coeff n g / ((n : ℚ) * (n+1) / 2) = (b : ℚ) := by
  let h := 1 - euler g
  let v : PowerSeries ℚ := X * h⁻¹
  have h0 : constantCoeff h = 1 := by simp [h, euler]
  have hx : (1 - euler g) * v = X := by
    change h * (X * h⁻¹) = X
    rw [mul_left_comm, PowerSeries.mul_inv_cancel h (by rw [h0]; norm_num), mul_one]
  have hv := flow_of_coefficients g v hg hx hs
  have whole := integer_flow integers g v hg hx hv
  let c := h⁻¹
  have hxc : X * c = v := rfl
  let a := g * g + v + v - v * c
  have ha : X * a = X * (g * g + v + v) - v * v := by
    dsimp [a]
    linear_combination -v * hxc
  have flow := normalization g v a ha hx hv
  intro n hn
  have ca : coeff n a ∈ integers := by
    change coeff n (g * g + v + v - v * c) ∈ integers
    rw [map_sub, map_add, map_add]
    apply integers.sub_mem
    · exact integers.add_mem (integers.add_mem (integer_product g g
        (fun j => (whole j).2) (fun j => (whole j).2) n) (whole n).1) (whole n).1
    · apply integer_product v c (fun j => (whole j).1) _ n
      intro j
      exact (coeff_succ_X_mul j c) ▸ (show coeff (j+1) (X*c) ∈ integers from (whole (j+1)).1)
  obtain ⟨z, hz⟩ := ca
  change (z : ℚ) = coeff n a at hz
  have hcoef := congrArg (coeff n) flow
  simp only [euler_coeff, map_add] at hcoef
  refine ⟨z, (div_eq_iff (by positivity : (n : ℚ) * (n+1) / 2 ≠ 0)).mpr ?_⟩
  rw [hz]
  linear_combination -hcoef / 2

noncomputable def series : PowerSeries ℚ :=
  mk fun k => (truncation k).coeff k

lemma unchanged (n j : ℕ) (hj : j ≠ n + 1) :
    (truncation (n + 1)).coeff j = (truncation n).coeff j := by
  simp [truncation, Polynomial.coeff_monomial, Ne.symm hj]

lemma above_degree (n j : ℕ) (hj : n < j) : (truncation n).coeff j = 0 := by
  induction n with
  | zero => simp [truncation]
  | succ n ih =>
    rw [unchanged _ _ (by omega)]
    exact ih (by omega)

lemma agrees (j n : ℕ) (hj : j ≤ n) :
    coeff j series = coeff j (truncation n : PowerSeries ℚ) := by
  induction n, hj using Nat.le_induction with
  | base => simp [series]
  | succ n hj ih => rw [ih, Polynomial.coeff_coe, Polynomial.coeff_coe, unchanged _ _ (by omega)]

lemma series_zero : constantCoeff series = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [series, truncation]

variable {f g : PowerSeries ℚ}

/-- Comparing a single exponential coefficient takes no explicit factorial expansion.
The terms in the sum depend only on lower degrees of f. -/
lemma exp_row (hf : constantCoeff f = 0) (j k : ℕ) :
    (k : ℚ) * coeff k (expMultiple f j) =
      (j : ℚ) *
        ((∑ i ∈ Finset.range k,
          (i : ℚ) * coeff i f * coeff (k-i) (expMultiple f j)) +
          (k : ℚ) * coeff k f) := by
  rw [← euler_coeff, euler_exponential f hf, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i m => coeff i (euler f) * coeff m (expMultiple f j)),
    Finset.sum_range_succ]
  simp only [euler_coeff, Nat.sub_self, exponential_zero f hf, mul_one]

lemma exp_difference (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (j k : ℕ) (h : ∀ i < k, coeff i f = coeff i g) :
    coeff k (expMultiple f j) - coeff k (expMultiple g j) =
      (j : ℚ) * (coeff k f - coeff k g) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [exponential_zero f hf, exponential_zero g hg, coeff_zero_eq_constantCoeff, hf, hg]
      ring
    have he (i : ℕ) (hi : i < k) :
        coeff i (expMultiple f j) = coeff i (expMultiple g j) := by
      apply sub_eq_zero.mp
      rw [ih i hi (fun a ha => h a (by omega)), h i hi, sub_self, mul_zero]
    have sums :
        (∑ i ∈ Finset.range k,
          (i : ℚ) * coeff i f * coeff (k-i) (expMultiple f j)) =
        ∑ i ∈ Finset.range k,
          (i : ℚ) * coeff i g * coeff (k-i) (expMultiple g j) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · simp [hi0]
      rw [h i (Finset.mem_range.mp hi), he (k-i) (by omega)]
    have h₁ := exp_row hf j k
    rw [sums] at h₁
    apply mul_left_cancel₀ (show (k : ℚ) ≠ 0 by exact_mod_cast hk)
    linear_combination h₁ - exp_row hg j k

/-- The formal exponential is a finite coefficient sum in each degree. -/
lemma exponential_coeff (a : PowerSeries ℚ) (ha : constantCoeff a = 0) (n k : ℕ) :
    coeff k (expMultiple a n) =
      ∑ i ∈ Finset.range (k + 1), (n : ℚ) ^ i / (i.factorial : ℚ) * coeff k (a ^ i) := by
  let t := C (n : ℚ) * a
  have ht : constantCoeff t = 0 := by simp [t, ha]
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero ht
  change coeff k (subst t (PowerSeries.exp ℚ)) = _
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) ?_]
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [t]
    rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul]
    simp only [Algebra.algebraMap_self_apply, smul_eq_mul]
    ring
  · intro i hi
    apply Finset.mem_range.mpr
    by_contra! h
    have lt : (k : ℕ∞) < (i : ℕ∞) := by exact_mod_cast (show k < i by omega)
    have hz : coeff k (t ^ i) = 0 :=
      coeff_of_lt_order k (lt.trans_le (le_order_pow_of_constantCoeff_eq_zero i ht))
    exact hi (by simp [hz])

lemma exp_poly (p : Polynomial ℚ) (h : constantCoeff (p : PowerSeries ℚ) = 0)
    (n j : ℕ) : coeff j (expMultiple (p : PowerSeries ℚ) n) = expCoeff p n j := by
  rw [exponential_coeff _ h]
  simp only [expCoeff, ← Polynomial.coe_pow, Polynomial.coeff_coe]

/-- The first coefficient at which a truncation can differ contributes linearly.
Lower coefficients of the two exponentials coincide, regardless of later terms. -/
lemma defining (n : ℕ) (hn : 0 < n) :
    coeff n (expMultiple series n) = (n : ℚ)^2 * coeff (n-1) (expMultiple series n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p := truncation k
  have hp : constantCoeff (p : PowerSeries ℚ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, ← agrees 0 k (Nat.zero_le k),
      coeff_zero_eq_constantCoeff, series_zero]
  have low := exp_difference series_zero hp (k+1) k (fun i hi => agrees i k hi.le)
  have top := exp_difference series_zero hp (k+1) (k+1)
    (fun i hi => agrees i k (by omega))
  rw [agrees k k le_rfl, sub_self, mul_zero, sub_eq_zero, exp_poly p hp] at low
  rw [exp_poly p hp, Polynomial.coeff_coe,
    show p.coeff (k+1) = 0 from above_degree k _ (by omega), sub_zero] at top
  have hc : coeff (k+1) series =
      (((k+1 : ℕ) : ℚ)^2 * expCoeff p (k+1) k - expCoeff p (k+1) (k+1)) /
        ((k+1 : ℕ) : ℚ) := by
    simp [p, series, truncation, above_degree k (k+1) (Nat.lt_succ_self k)]
  rw [eq_div_iff (by positivity : ((k+1 : ℕ) : ℚ) ≠ 0)] at hc
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, low]
  linear_combination top + hc

end OMA.A300589Proof

open OMA.A300589Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a300589.main := by
  intro n hn
  simpa only [series, PowerSeries.coeff_mk] using
    source_integrality series series_zero defining n hn

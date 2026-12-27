import OMAStatements.S_oeis_a300617

-- Credit: @HBreitkreutz
-- Credit: @matteson (shorter proof #140415)
-- Credit: @StarrySky123123 (Euler derivative and coefficient simplification)
-- Source: https://oeis.org/A300617 (Paul D. Hanna)
namespace OMA.A300617Proof

open OMA.S_oeis_a300617 (expMultiple)

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The Euler derivative multiplies the coefficient in degree n by n. -/
noncomputable def euler (f : R⟦X⟧) : R⟦X⟧ :=
  X * derivative R f

lemma euler_coeff (f : R⟦X⟧) (n : ℕ) :
    coeff n (euler f) = (n : R) * coeff n f := by
  cases n <;> simp [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma euler_X : euler (X : R⟦X⟧) = X := by simp [euler]

lemma euler_add (f g : R⟦X⟧) : euler (f + g) = euler f + euler g := by
  simp [euler, mul_add]

lemma euler_sub (f g : R⟦X⟧) : euler (f - g) = euler f - euler g := by
  simp [euler, mul_sub]

lemma euler_mul (f g : R⟦X⟧) :
    euler (f * g) = euler f * g + f * euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

/-- Clearing the factor of X permits the entire calculation in the power-series ring. -/
lemma normalization (g v a : R⟦X⟧)
    (ha : X * a = X * (g * g + v + v) - v * v)
    (hx : (1 - euler g) * v = X) (hv : euler v = (1 - euler g) * g) :
    euler (euler a + a) = g + g := by
  have hprod : v * euler v = X * g := by rw [hv, ← hx]; ring
  have hsum : g * euler g + euler v = g := by rw [hv]; ring
  have hd := congrArg euler ha
  simp only [euler_mul, euler_X, euler_add, euler_sub] at hd
  have hcancel : X * (euler a + a) = X * (g * g + v + v) := by
    linear_combination hd + 2 * X * hsum - 2 * hprod
  rw [X_mul_cancel hcancel, euler_add, euler_add, euler_mul]
  linear_combination 2 * hsum

lemma exponential_zero (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff 0 (expMultiple g n) = 1 := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  unfold expMultiple
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero ht), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma euler_exponential (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    euler (expMultiple g n) = C (n : ℚ) * (euler g * expMultiple g n) := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  have hs : HasSubst (C (n : ℚ) * g) := HasSubst.of_constantCoeff_zero ht
  unfold euler expMultiple
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- Formal integration by parts at a fixed positive degree. -/
lemma coefficient_parts (f e q : ℚ⟦X⟧) (n : ℕ)
    (he : euler e = C (n : ℚ) * (q * e)) :
    coeff n (euler f * e) = (n : ℚ) * coeff n (f * (1 - q) * e) := by
  have h := euler_coeff (f * e) n
  rw [euler_mul, map_add, he,
    show f * (C (n : ℚ) * (q * e)) = C (n : ℚ) * (f * q * e) by ring,
    coeff_C_mul] at h
  rw [show f * (1 - q) * e = f * e - f * q * e by ring, map_sub]
  linear_combination h

/-- Over any domain, arbitrary weights with nonzero constant terms suffice.
The lowest nonzero coefficient cannot disappear in the corresponding product. -/
lemma diagonal_vanish [IsDomain R] (f : R⟦X⟧) (e : ℕ → R⟦X⟧)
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
lemma flow_of_coefficients (g v : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hx : (1 - euler g) * v = X)
    (hsource : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    euler v = (1 - euler g) * g := by
  apply sub_eq_zero.mp
  apply diagonal_vanish _ (expMultiple g) (fun n => by rw [exponential_zero g hg]; exact one_ne_zero)
  rintro (_|k)
  · simp [euler,hg]
  · let e := expMultiple g (k + 1)
    let q := euler g
    have he : euler e = C ((k + 1 : ℕ) : ℚ) * (q * e) := euler_exponential g hg _
    have hg' := coefficient_parts g e q (k + 1) he
    have hv' := coefficient_parts v e q (k + 1) he
    have hdegree := euler_coeff e (k + 1)
    rw [he, coeff_C_mul] at hdegree
    have hn : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hco : coeff (k + 1) (q * e) = coeff (k + 1) e :=
      mul_left_cancel₀ hn hdegree
    have hx' : v * (1 - q) = X := (mul_comm _ _).trans hx
    rw [hx', coeff_succ_X_mul] at hv'
    change coeff (k + 1) ((euler v - (1 - q) * g) * e) = 0
    rw [sub_mul, map_sub, sub_eq_zero, mul_comm (1 - q) g]
    apply mul_left_cancel₀ hn
    have hd : coeff (k+1) e = ((k+1:ℕ):ℚ)^2 * coeff k e := hsource (k+1) (by omega)
    rw [← hg',hco,hv',hd]
    ring

abbrev integers : Subring ℚ := (Int.castRingHom ℚ).range

lemma integer_product (f h : ℚ⟦X⟧)
    (hf : ∀ i, coeff i f ∈ integers) (hh : ∀ j, coeff j h ∈ integers) (n : ℕ) :
    coeff n (f * h) ∈ integers := by
  rw [coeff_mul]
  exact integers.sum_mem fun ⟨i, j⟩ _ => integers.mul_mem (hf i) (hh j)

lemma integer_product_lower (f h : ℚ⟦X⟧) (n : ℕ)
    (f0 : coeff 0 f = 0) (h0 : coeff 0 h = 0)
    (hf : ∀ i < n, coeff i f ∈ integers) (hh : ∀ j < n, coeff j h ∈ integers) :
    coeff n (f * h) ∈ integers := by
  rw [coeff_mul]
  apply integers.sum_mem
  rintro ⟨i, j⟩ hij
  have hsum : i + j = n := by simpa using hij
  change coeff i f * coeff j h ∈ integers
  by_cases hi : i = 0
  · simp [hi, f0]
  by_cases hj : j = 0
  · simp [hj, h0]
  exact integers.mul_mem (hf _ (by omega)) (hh _ (by omega))

lemma integer_flow (g v : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hx : (1 - euler g) * v = X) (hv : euler v = (1 - euler g) * g) :
    ∀ n, coeff n v ∈ integers ∧ coeff n g ∈ integers := by
  have hg0 : coeff 0 g = 0 := by simpa using hg
  have h0 := congrArg constantCoeff hx
  have hv0 : coeff 0 v = 0 := by simpa [euler, coeff_zero_eq_constantCoeff] using h0
  have hq0 : coeff 0 (euler g) = 0 := by simp [euler_coeff]
  have vr : v = X + euler g * v := by linear_combination hx
  have gr : g = euler v + euler g * g := by linear_combination -hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have dq : ∀ j < n, coeff j (euler g) ∈ integers := by
      intro j hj
      rw [euler_coeff]
      exact integers.mul_mem (natCast_mem integers j) (ih j hj).2
    have cx : coeff n (X : ℚ⟦X⟧) ∈ integers := by
      simp [coeff_X]; split <;> simp
    have vi : coeff n v ∈ integers := by
      rw [congrArg (coeff n) vr, map_add]
      exact integers.add_mem cx (integer_product_lower _ _ n hq0 hv0 dq fun j hj => (ih j hj).1)
    refine ⟨vi, ?_⟩
    rw [congrArg (coeff n) gr, map_add, euler_coeff]
    exact integers.add_mem (integers.mul_mem (natCast_mem integers n) vi)
      (integer_product_lower _ _ n hq0 hg0 dq fun j hj => (ih j hj).2)

/-- For every rational series satisfying the OEIS expMultiple identity,
each positive-degree coefficient is an integral multiple of its triangular number. -/
theorem source_integrality (g : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hs : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    ∀ n : ℕ, 0 < n → ∃ b : ℤ, coeff n g = (b : ℚ) ∧
      ((n * (n + 1) / 2 : ℕ) : ℤ) ∣ b := by
  let h := 1 - euler g
  let v : ℚ⟦X⟧ := X * h⁻¹
  have h0 : constantCoeff h = 1 := by simp [h, euler]
  have hx : (1 - euler g) * v = X := by
    change h * (X * h⁻¹) = X
    rw [mul_left_comm, PowerSeries.mul_inv_cancel h (by rw [h0]; norm_num), mul_one]
  have hv := flow_of_coefficients g v hg hx hs
  have whole := integer_flow g v hg hx hv
  let c : ℚ⟦X⟧ := mk fun k => coeff (k + 1) v
  have hxc : X * c = v := by
    ext (_|k) <;> simp [c,v,coeff_succ_X_mul]
  let a := g * g + v + v - v * c
  have ha : X * a = X * (g * g + v + v) - v * v := by
    dsimp [a]
    linear_combination -v * hxc
  have flow := normalization g v a ha hx hv
  intro n _
  have ca : coeff n a ∈ integers := by
    dsimp only [a]
    rw [map_sub, map_add, map_add]
    apply integers.sub_mem
    · exact integers.add_mem (integers.add_mem (integer_product g g
        (fun j => (whole j).2) (fun j => (whole j).2) n) (whole n).1) (whole n).1
    · apply integer_product v c (fun j => (whole j).1) _ n
      intro j
      simpa only [c, coeff_mk] using (whole (j + 1)).1
  obtain ⟨z, hz⟩ := ca
  change (z : ℚ) = coeff n a at hz
  have hcoef := congrArg (coeff n) flow
  simp only [euler_coeff, map_add] at hcoef
  have ht : (2 : ℚ) * (↑(n * (n + 1) / 2) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (n.two_dvd_mul_add_one)
  refine ⟨((n * (n + 1) / 2 : ℕ) : ℤ) * z, ?_, ⟨z, rfl⟩⟩
  rw [Int.cast_mul, Int.cast_natCast, hz]
  linear_combination -hcoef / 2 - coeff n a * ht / 2

end OMA.A300617Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300617.main := by
  intro g h
  exact OMA.A300617Proof.source_integrality g h.1 h.2

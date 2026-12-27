import OMAStatements.S_minc_brualdi_characterize_barycentric_matrices

open OMA.S_minc_brualdi_characterize_barycentric_matrices
namespace OMABary

variable {n : ℕ}

noncomputable def mix (A : Matrix (Fin n) (Fin n) ℕ) (w : Matching A → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ σ : Matching A, w σ • σ.val.permMatrix ℝ

private lemma faceSum {M : Type} [AddCommMonoid M] (A : Matrix (Fin n) (Fin n) ℕ)
    (f : Equiv.Perm (Fin n) → M) (hf : ∀ σ, (¬ ∀ i, A i (σ i) = 1) → f σ = 0) :
    (∑ σ : Matching A, f σ.val) = ∑ σ, f σ := by
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun σ : Equiv.Perm (Fin n) => ∀ i, A i (σ i) = 1) f
  have hz : (∑ σ : {σ : Equiv.Perm (Fin n) // ¬ ∀ i, A i (σ i) = 1}, f σ.val) = 0 :=
    Finset.sum_eq_zero fun σ _ => hf σ.val σ.property
  rwa [hz, add_zero] at h

theorem mix_iff (A : Matrix (Fin n) (Fin n) ℕ) (hb : ∀ i j, A i j ≤ 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (X ∈ doublyStochastic ℝ (Fin n) ∧ (∀ i j, A i j = 0 → X i j = 0)) ↔
      ∃ w : Matching A → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧ mix A w = X := by
  constructor
  · rintro ⟨hX, hzero⟩
    obtain ⟨w, hw, hsum, hmix⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hX
    have hoff (σ : Equiv.Perm (Fin n)) (hσ : ¬ ∀ i, A i (σ i) = 1) : w σ = 0 := by
      obtain ⟨i, hi⟩ := not_forall.mp hσ
      have hAi : A i (σ i) = 0 := by
        have := hb i (σ i)
        omega
      refine le_antisymm ?_ (hw σ)
      calc
        w σ = (w σ • σ.permMatrix ℝ) i (σ i) := by simp [Equiv.toPEquiv_apply]
        _ ≤ (∑ τ, w τ • τ.permMatrix ℝ) i (σ i) := by
          rw [Matrix.sum_apply]
          refine Finset.single_le_sum (f := fun τ => (w τ • τ.permMatrix ℝ) i (σ i))
            ?_ (Finset.mem_univ σ)
          intro τ _
          rw [Matrix.smul_apply, smul_eq_mul]
          exact mul_nonneg (hw τ) (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic)
        _ = 0 := by rw [hmix, hzero i (σ i) hAi]
    refine ⟨fun σ => w σ.val, fun σ => hw σ.val, (faceSum A w hoff).trans hsum, ?_⟩
    refine (faceSum A (fun σ => w σ • σ.permMatrix ℝ) ?_).trans hmix
    intro σ hσ
    rw [hoff σ hσ, zero_smul]
  · rintro ⟨w, hw, hsum, rfl⟩
    constructor
    · exact convex_doublyStochastic.sum_mem (z := fun σ : Matching A => σ.val.permMatrix ℝ)
        (fun σ _ => hw σ) hsum (fun _ _ => permMatrix_mem_doublyStochastic)
    · intro i j hij
      rw [mix, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hne : σ.val i ≠ j := by
        intro heq
        have hi := σ.property i
        rw [heq, hij] at hi
        exact Nat.zero_ne_one hi
      simp [Equiv.toPEquiv_apply, hne]

private lemma expandPermSum {A : Matrix (Fin n) (Fin n) ℕ} (e : Fin n → Matching A) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, (e i).val.permMatrix ℝ i (σ i)) =
      if Function.Injective (fun i => (e i).val i) then (1 : ℝ) else 0 := by
  let f : Fin n → Fin n := fun i => (e i).val i
  have hzero (σ : Equiv.Perm (Fin n)) (h : ⇑σ ≠ f) :
      (∏ i, (e i).val.permMatrix ℝ i (σ i)) = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change σ i ≠ (e i).val i at hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hi.symm]
  by_cases hf : Function.Injective f
  · rw [if_pos hf]
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf.bijective_of_finite
    rw [Finset.sum_eq_single τ]
    · apply Finset.prod_eq_one
      intro i _
      change (e i).val.permMatrix ℝ i ((e i).val i) = 1
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]
    · intro σ _ hστ
      exact hzero σ fun h => hστ (Equiv.ext (congrFun h))
    · simp
  · rw [if_neg hf]
    refine Finset.sum_eq_zero fun σ _ => hzero σ fun h => hf ?_
    rw [← h]
    exact σ.injective

theorem mix_permanent (A : Matrix (Fin n) (Fin n) ℕ) (w : Matching A → ℝ) :
    (mix A w).permanent = ∑ e ∈ edges A, ∏ i : Fin n, w (e i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, edges, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, expandPermSum, mul_ite, mul_one, mul_zero]

theorem form_deriv {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Fin n → V))
    (x : V → ℝ) (v : V) :
    HasDerivAt (fun t : ℝ => form E (fun u => if u = v then x u + t else x u))
      (2 * x v * link E x v) 0 := by
  have derivFactor (u : V) :
      HasDerivAt (fun t : ℝ => (if u = v then x u + t else x u) ^ 2)
        (if u = v then 2 * x v else 0) 0 := by
    by_cases h : u = v
    · subst u
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x v)).fun_pow 2
    · simpa [h] using hasDerivAt_const (0 : ℝ) (x u ^ 2)
  unfold form link
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro e _
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => derivFactor (e i))).congr_deriv ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : e i = v <;> simp [hi, mul_comm]

section Spectral

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem homogeneous_min (E : Finset (Fin n → V)) (x : V → ℝ)
    (hx : (∑ v, x v ^ 2) = 1)
    (hmin : ∀ y : V → ℝ, (∑ v, y v ^ 2) = 1 → form E x ≤ form E y)
    (y : V → ℝ) :
    form E x * (∑ v, y v ^ 2) ^ n ≤ form E y := by
  let M := ∑ v, y v ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨z, hz, hyz⟩ :
      ∃ z : V → ℝ, (∑ v, z v ^ 2) = 1 ∧ ∀ v, y v ^ 2 = z v ^ 2 * M := by
    by_cases h : M = 0
    · refine ⟨x, hx, fun v => ?_⟩
      rw [h, mul_zero]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).mp h v
        (Finset.mem_univ _)
    · refine ⟨fun v => y v / Real.sqrt M, ?_, fun v => ?_⟩
      · simp only [div_pow, Real.sq_sqrt hM, ← Finset.sum_div]
        exact div_self h
      · rw [div_pow, Real.sq_sqrt hM, div_mul_cancel₀ _ h]
  refine (mul_le_mul_of_nonneg_right (hmin z hz) (pow_nonneg hM n)).trans_eq ?_
  unfold form
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [hyz, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem sqnorm_deriv (x : V → ℝ) (v : V) :
    HasDerivAt (fun t : ℝ => ∑ u, (if u = v then x u + t else x u) ^ 2) (2 * x v) 0 := by
  have h : ∀ u ∈ (Finset.univ : Finset V),
      HasDerivAt (fun t : ℝ => (if u = v then x u + t else x u) ^ 2)
        (if u = v then 2 * x v else 0) 0 := by
    intro u _
    by_cases hu : u = v
    · subst u
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x v)).fun_pow 2
    · simpa [hu] using hasDerivAt_const (0 : ℝ) (x u ^ 2)
  simpa using HasDerivAt.fun_sum h

/-- By homogeneity, an extremum on the sphere gives an unconstrained
minimum of a polynomial difference. Differentiate in one vertex at a time. -/
theorem eigen_of_min (E : Finset (Fin n → V)) (x : V → ℝ)
    (hx : (∑ v, x v ^ 2) = 1)
    (hmin : ∀ y : V → ℝ, (∑ v, y v ^ 2) = 1 → form E x ≤ form E y) :
    ∀ v, x v * link E x v = (n : ℝ) * form E x * x v := by
  intro v
  let f := fun t : ℝ => fun u : V => if u = v then x u + t else x u
  have f0 : f 0 = x := by ext; simp [f]
  have hg : IsLocalMin (fun t : ℝ =>
      form E (f t) - form E x * (∑ u, (f t u) ^ 2) ^ n) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    change form E (f 0) - form E x * (∑ u, (f 0 u) ^ 2) ^ n ≤ _
    rw [f0, hx, one_pow, mul_one, sub_self]
    exact sub_nonneg.mpr (homogeneous_min E x hx hmin (f t))
  have hderiv := (form_deriv E x v).sub
    (((sqnorm_deriv x v).fun_pow n).const_mul (form E x))
  have eq := hg.hasDerivAt_eq_zero hderiv
  simp only [add_zero, ite_self, hx, one_pow, mul_one] at eq
  linarith

private theorem compact_unit (V : Type) [Fintype V] :
    IsCompact {x : V → ℝ | (∑ v, x v ^ 2) = 1} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun _ : V => (-1 : ℝ)) (b := fun _ : V => (1 : ℝ)))
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro x hx
  have h (v : V) : x v ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun u => x u ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ v)).trans_eq hx
  exact ⟨fun v => show -1 ≤ x v by nlinarith [h v], fun v => show x v ≤ 1 by nlinarith [h v]⟩

theorem spectrum_le (E : Finset (Fin n → V)) (y : V → ℝ) (hy : (∑ v, y v ^ 2) = 1) :
    ∃ r ∈ zSpectrum E, r ≤ form E y := by
  have hcont : Continuous (form E) := by unfold form; fun_prop
  obtain ⟨x, hx, hmin⟩ := (compact_unit V).exists_isMinOn ⟨y, hy⟩ hcont.continuousOn
  have hc : ∀ z : V → ℝ, (∑ v, z v ^ 2) = 1 → form E x ≤ form E z :=
    fun _ hz => hmin hz
  exact ⟨form E x, ⟨x, hx, rfl, eigen_of_min E x hx hc⟩, hc y hy⟩

end Spectral

/-- Uniform weights on the vertices give the edge density. -/
private theorem uniform_value (A : Matrix (Fin n) (Fin n) ℕ) :
    (barycenter A).permanent =
      ((edges A).card : ℝ) / (Fintype.card (Matching A) : ℝ) ^ n := by
  have hu : barycenter A = mix A (fun _ => (Fintype.card (Matching A) : ℝ)⁻¹) := by
    unfold barycenter mix
    rw [Finset.smul_sum]
  rw [hu, mix_permanent]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul, inv_pow, div_eq_mul_inv]

/-- The Leibniz formula identifies the normalization with Brualdi's
denominator per(A), because the matched entries are all one. -/
theorem matching_count (A : Matrix (Fin n) (Fin n) ℕ) (hb : ∀ i j, A i j ≤ 1) :
    Fintype.card (Matching A) = A.permanent := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply]
  have hzero (σ : Equiv.Perm (Fin n)) (hσ : ¬ ∀ i, A i (σ i) = 1) :
      (∏ i, A i (σ i)) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have := hb i (σ i)
    omega
  rw [← faceSum A (fun σ => ∏ i, A i (σ i)) hzero]
  have hone (σ : Matching A) : (∏ i, A i (σ.val i)) = 1 :=
    Finset.prod_eq_one fun i _ => σ.property i
  simp [hone]

end OMABary

open OMABary

theorem OMA.solution : type_of% @OMA.S_minc_brualdi_characterize_barycentric_matrices.main := by
  intro n A hb hp
  constructor
  · intro h
    have hmin (x : Matching A → ℝ) (hx : (∑ v, x v ^ 2) = 1) :
        ((edges A).card : ℝ) / (Fintype.card (Matching A) : ℝ) ^ n ≤ form (edges A) x := by
      let w : Matching A → ℝ := fun v => x v ^ 2
      obtain ⟨hds, hz⟩ := (mix_iff A hb (mix A w)).mpr ⟨w, fun _ => sq_nonneg _, hx, rfl⟩
      have hv := h (mix A w) hds hz
      rw [uniform_value, mix_permanent] at hv
      exact hv
    refine ⟨?_, ?_⟩
    · let m := (Fintype.card (Matching A) : ℝ)
      have hm : 0 < m := by
        unfold m
        rw [matching_count A hb]
        exact_mod_cast hp
      let u : Matching A → ℝ := fun _ => Real.sqrt (m⁻¹)
      have hu (v : Matching A) : u v ^ 2 = m⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hm.le)
      have hu1 : (∑ v, u v ^ 2) = 1 := by
        simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hm.ne'
      have huval : form (edges A) u = ((edges A).card : ℝ) / m ^ n := by
        simp only [form, hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
      refine ⟨u, hu1, huval, ?_⟩
      have he := eigen_of_min (edges A) u hu1 (fun y hy => huval.le.trans (hmin y hy))
      rw [huval] at he
      exact he
    · rintro r ⟨x, hx, hxval, _⟩
      exact (hmin x hx).trans_eq hxval
  · intro h X hds hz
    obtain ⟨w, hw, hw1, rfl⟩ := (mix_iff A hb X).mp ⟨hds, hz⟩
    let y : Matching A → ℝ := fun v => Real.sqrt (w v)
    have hy (v : Matching A) : y v ^ 2 = w v := Real.sq_sqrt (hw v)
    have hy1 : (∑ v, y v ^ 2) = 1 := by simp only [hy, hw1]
    obtain ⟨r, hr, hrle⟩ := spectrum_le (edges A) y hy1
    rw [uniform_value, mix_permanent]
    refine (h.2 hr).trans ?_
    simpa only [form, hy] using hrle

import OMAStatements.S_minc_brualdi_characterize_cohesive_matrices

/-!
# The matching hypergraph of a cohesive support
Source: https://yair-lavi.com/mincs-list/problem-14/ (Brualdi, 1985).
The Birkhoff decomposition and spectral lemmas were developed jointly
with our companion proof of Minc problem 15. Here we use positive weights
to treat relative interior as well as positivity on the whole support.
-/

open OMA.S_minc_brualdi_characterize_cohesive_matrices
namespace OMACoh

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

private lemma exists_small_entry_bound (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i j, 0 < X i j → δ ≤ X i j := by
  classical
  let entries := Finset.univ.image (fun p : Fin n × Fin n => X p.1 p.2)
  let s := insert (1 : ℝ) (entries.filter (0 < ·))
  have h1 : (1 : ℝ) ∈ s := Finset.mem_insert_self _ _
  have hs : s.Nonempty := ⟨1, h1⟩
  have hpos : 0 < s.min' hs := by
    rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · exact h.symm ▸ zero_lt_one
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨δ, hδ, hmin⟩ := exists_between hpos
  refine ⟨δ, hδ, hmin.trans_le (s.min'_le _ h1), fun i j hij => ?_⟩
  apply hmin.le.trans
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, hij⟩)

private lemma mix_zero_of_inactive (A : Matrix (Fin n) (Fin n) ℕ) (w : Matching A → ℝ)
    (i j : Fin n) (h : ¬ active A i j) : mix A w i j = 0 := by
  rw [mix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hσ : σ.val i ≠ j := fun he => h ⟨σ, he⟩
  simp [Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ]

theorem all_weights (A : Matrix (Fin n) (Fin n) ℕ) (hb : ∀ i j, A i j ≤ 1)
    (X : Matrix (Fin n) (Fin n) ℝ) (hf : face A X) (hx : ∀ i j, active A i j → 0 < X i j) :
    ∃ w : Matching A → ℝ, (∀ σ, 0 < w σ) ∧ (∑ σ, w σ) = 1 ∧ mix A w = X := by
  obtain ⟨v, _, hv, _⟩ := (mix_iff A hb X).mp hf
  have : Nonempty (Matching A) := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (hv.trans_ne one_ne_zero))
  let u : Matching A → ℝ := fun _ => (Fintype.card (Matching A) : ℝ)⁻¹
  have hu : ∀ σ, 0 < u σ := by
    intro σ
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hus : (∑ σ, u σ) = 1 := by
    simp [u, nsmul_eq_mul, Fintype.card_ne_zero]
  let U := mix A u
  obtain ⟨hU, hUs⟩ := (mix_iff A hb U).mpr ⟨u, fun σ => (hu σ).le, hus, rfl⟩
  obtain ⟨δ, hδ, hδ1, hbound⟩ := exists_small_entry_bound X
  have hs := sub_pos.mpr hδ1
  have hrem : ∃ Y ∈ doublyStochastic ℝ (Fin n), X - δ • U = (1 - δ) • Y := by
    rw [exists_mem_doublyStochastic_eq_smul_iff hs.le]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_nonneg]
      by_cases hij : active A i j
      · exact (mul_le_of_le_one_right hδ.le (le_one_of_mem_doublyStochastic hU)).trans
          (hbound i j (hx i j hij))
      · have hzero : U i j = 0 := mix_zero_of_inactive A u i j hij
        rw [hzero, mul_zero]
        exact nonneg_of_mem_doublyStochastic hf.1
    · intro i
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_row_of_mem_doublyStochastic hf.1,
        sum_row_of_mem_doublyStochastic hU, mul_one]
    · intro j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_col_of_mem_doublyStochastic hf.1,
        sum_col_of_mem_doublyStochastic hU, mul_one]
  obtain ⟨Y, hY, heq⟩ := hrem
  have hYs : ∀ i j, A i j = 0 → Y i j = 0 := by
    intro i j hij
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) heq.symm
    simpa [Matrix.smul_apply, hf.2 i j hij, hUs i j hij, hs.ne'] using he
  obtain ⟨w, hw, hws, hmix⟩ := (mix_iff A hb Y).mp ⟨hY, hYs⟩
  refine ⟨fun σ => (1 - δ) * w σ + δ * u σ, fun σ => ?_, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le (hw σ)) (mul_pos hδ (hu σ))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hws, hus,
      mul_one, mul_one, sub_add_cancel]
  · simp only [mix, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    change (1 - δ) • mix A w + δ • U = X
    rw [hmix, ← heq, sub_add_cancel]

private theorem mix_apply (A : Matrix (Fin n) (Fin n) ℕ) (w : Matching A → ℝ)
    (i j : Fin n) :
    mix A w i j = ∑ σ : Matching A with σ.val i = j, w σ := by
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_filter]

theorem active_pos (A : Matrix (Fin n) (Fin n) ℕ) (w : Matching A → ℝ)
    (hw : ∀ σ, 0 < w σ) : ∀ i j, active A i j → 0 < mix A w i j := by
  rintro i j ⟨σ, hσ⟩
  rw [mix_apply]
  exact Finset.sum_pos (fun τ _ => hw τ)
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩

theorem positive_active (A : Matrix (Fin n) (Fin n) ℕ) (hb : ∀ i j, A i j ≤ 1)
    (X : Matrix (Fin n) (Fin n) ℝ) (hf : face A X) :
    ∀ i j, 0 < X i j → active A i j := by
  obtain ⟨w, _, _, rfl⟩ := (mix_iff A hb X).mp hf
  intro i j hij
  rw [mix_apply] at hij
  obtain ⟨σ, hσ⟩ := Finset.nonempty_of_sum_ne_zero hij.ne'
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

theorem both (A : Matrix (Fin n) (Fin n) ℕ) (hb : ∀ i j, A i j ≤ 1) :
    attained A (fun i j => A i j = 1) ↔
      (∀ i j, A i j = 1 → active A i j) ∧ attained A (active A) := by
  constructor
  · rintro ⟨X, hf, hp, hmin⟩
    refine ⟨fun i j hij => positive_active A hb X hf i j (hp i j hij), X, hf, ?_, hmin⟩
    rintro i j ⟨σ, rfl⟩
    exact hp i (σ.val i) (σ.property i)
  · rintro ⟨hs, X, hf, hp, hmin⟩
    exact ⟨X, hf, fun i j hij => hp i j (hs i j hij), hmin⟩

/-- The least eigenvalue is attained at a vector with no zero coordinate
exactly when a minimum on the face can be attained with positive weight
on every supported permutation. -/
theorem equivalence (A : Matrix (Fin n) (Fin n) ℕ) (hb : ∀ i j, A i j ≤ 1) :
    attained A (active A) ↔ fullGroundState (edges A) := by
  constructor
  · rintro ⟨X, hf, hx, hmin⟩
    obtain ⟨w, hw, hw1, rfl⟩ := all_weights A hb X hf hx
    let x : Matching A → ℝ := fun v => Real.sqrt (w v)
    have hs (v : Matching A) : x v ^ 2 = w v := Real.sq_sqrt (hw v).le
    have hx1 : (∑ v, x v ^ 2) = 1 := by simp only [hs, hw1]
    have he : form (edges A) x = (mix A w).permanent := by
      rw [mix_permanent]
      simp only [form, hs]
    have hm : ∀ y : Matching A → ℝ, (∑ v, y v ^ 2) = 1 →
        form (edges A) x ≤ form (edges A) y := by
      intro y hy
      let z : Matching A → ℝ := fun v => y v ^ 2
      have hz : face A (mix A z) :=
        (mix_iff A hb _).mpr ⟨z, fun _ => sq_nonneg _, hy, rfl⟩
      rw [he]
      have H := hmin (mix A z) hz
      rw [mix_permanent A z] at H
      exact H
    refine ⟨x, hx1, fun v => (Real.sqrt_pos.2 (hw v)).ne', eigen_of_min _ x hx1 hm, ?_⟩
    rintro t ⟨y, hy, rfl, _⟩
    exact hm y hy
  · rintro ⟨x, hx, hpos, _, hleast⟩
    let w : Matching A → ℝ := fun v => x v ^ 2
    have hw : ∀ v, 0 < w v := fun v => sq_pos_of_ne_zero (hpos v)
    refine ⟨mix A w, (mix_iff A hb _).mpr ⟨w, fun v => (hw v).le, hx, rfl⟩,
      active_pos A w hw, ?_⟩
    intro Y hf
    obtain ⟨z, hz, hz1, rfl⟩ := (mix_iff A hb _).mp hf
    let y : Matching A → ℝ := fun v => Real.sqrt (z v)
    have hs (v : Matching A) : y v ^ 2 = z v := Real.sq_sqrt (hz v)
    have hy : (∑ v, y v ^ 2) = 1 := by simp only [hs, hz1]
    obtain ⟨r, hr, hrle⟩ := spectrum_le (edges A) y hy
    rw [mix_permanent, mix_permanent]
    refine (hleast r hr).trans ?_
    simpa only [form, hs] using hrle

end OMACoh

open OMACoh

theorem OMA.solution : type_of% @OMA.S_minc_brualdi_characterize_cohesive_matrices.main := by
  intro n A hb _
  exact ⟨equivalence A hb, (both A hb).trans (and_congr_right fun _ => equivalence A hb)⟩

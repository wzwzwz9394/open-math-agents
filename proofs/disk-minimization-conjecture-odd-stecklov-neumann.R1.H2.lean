import OMAReductions.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

-- Step disk-minimization-conjecture-odd-stecklov-neumann.R1.H2: hypothesis H2 of reduction disk-minimization-conjecture-odd-stecklov-neumann.R1
-- Credit: @amp2600
-- H2 := ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →     ∀ Γ : Set ℝ, Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →     volume Γ = ENNReal.ofReal (2 * Real.pi * α) →     (∃ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j))) ∧     ∀ u : Fin (k + 1) → TrigPoly, (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j, c j • u j)) →       BddAbove {r : ℝ | ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧         r = dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /         bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)}

open Finset
open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
open scoped ENNReal Polynomial
namespace DiskTuple
noncomputable section
open Polynomial.Chebyshev
variable {m : ℕ}

private def series (c : Fin m → ℝ) : ℝ[X] := ∑ i, c i • T ℝ i.val

private lemma series_ne {c : Fin m → ℝ} (hc : c ≠ 0) : series c ≠ 0 := by
  have hne : (univ.filter (fun i => c i ≠ 0)).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ Fin.val hne
  have hci := (mem_filter.mp hi).2
  have h : (series c).coeff i.val ≠ 0 := by
    rw [series, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [sum_eq_single i, Polynomial.coeff_smul]
    · have h₁ := Polynomial.leadingCoeff_ne_zero.mpr (T_ne_zero ℝ (i.val : ℤ))
      rw [Polynomial.leadingCoeff, natDegree_T] at h₁
      exact mul_ne_zero hci h₁
    · intro j _ hji
      by_cases hz : c j = 0
      · simp [hz]
      have hj := hmax j (mem_filter.mpr ⟨mem_univ _, hz⟩)
      have hlt : (T ℝ (j.val : ℤ)).natDegree < i.val := by
        rw [natDegree_T, Int.natAbs_natCast]
        exact lt_of_le_of_ne hj (fun e => hji (Fin.ext e))
      rw [Polynomial.coeff_smul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    · simp
  intro e
  simp [e] at h

private lemma cos_fiber (v : ℝ) : {x : ℝ | Real.cos x = v}.Countable := by
  by_cases hex : ∃ u, Real.cos u = v
  · obtain ⟨u,rfl⟩ := hex
    refine ((Set.countable_range (fun k : ℤ => 2*k*Real.pi + u)).union
      (Set.countable_range (fun k : ℤ => 2*k*Real.pi - u))).mono ?_
    intro x hx
    obtain ⟨k,h|h⟩ := Real.cos_eq_cos_iff.mp (show Real.cos u = Real.cos x from Eq.symm hx)
    · exact Or.inl ⟨k,h.symm⟩
    · exact Or.inr ⟨k,h.symm⟩
  · exact Set.countable_empty.mono (fun x hx => (hex ⟨x,hx⟩).elim)

private lemma eval_cont (p : TrigPoly) : Continuous (trigEval p) := by
  unfold trigEval Finsupp.sum
  fun_prop

private lemma eval_mix (u : Fin m → TrigPoly) (c : Fin m → ℝ) (x : ℝ) :
    trigEval (∑ i, c i • u i) x = ∑ i, c i * trigEval (u i) x := by
  let C := Finsupp.linearCombination ℝ (fun n : ℕ => Real.cos (n*x))
  let S := Finsupp.linearCombination ℝ (fun n : ℕ => Real.sin (((n+1 : ℕ):ℝ)*x))
  have he (p : TrigPoly) : trigEval p x = C p.1 + S p.2 := by
    simp [C, S, trigEval, Finsupp.linearCombination_apply]
  simp only [he, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib]

private def family (j : Fin m) : TrigPoly := (Finsupp.single j.val 1, 0)

private lemma eval_series (c : Fin m → ℝ) (x : ℝ) :
    trigEval (∑ i, c i • family i) x = (series c).eval (Real.cos x) := by
  rw [eval_mix, series, Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp [family, trigEval, Finsupp.sum_single_index, Polynomial.eval_smul, T_real_cos]

private lemma pos (Γ : Set ℝ) (hs : Γ ⊆ Set.Ico 0 (2*Real.pi)) (hg : volume Γ ≠ 0)
    (c : Fin m → ℝ) (hc : c ≠ 0) : 0 < bdryL2 Γ (∑ i, c i • family i) := by
  let p := ∑ i, c i • family i
  have hz : {x : ℝ | trigEval p x = 0}.Countable := by
    have hs' := ((series c).roots.toFinset.finite_toSet.countable).biUnion
      (fun a _ => cos_fiber a)
    apply hs'.mono
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨Real.cos x, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (series_ne hc)]
    exact (eval_series c x).symm.trans hx
  have hf : IntegrableOn (fun x => (trigEval p x)^2) Γ := by
    exact ((eval_cont p).pow 2).continuousOn.integrableOn_Icc.mono_set
      (hs.trans Set.Ico_subset_Icc_self)
  have hn : 0 ≤ (fun x => (trigEval p x)^2) := fun _ => sq_nonneg _
  unfold bdryL2
  refine lt_of_le_of_ne (integral_nonneg hn) fun h => ?_
  have h0 := (integral_eq_zero_iff_of_nonneg hn hf).mp h.symm
  have h1 : ∀ᵐ x ∂volume.restrict Γ, trigEval p x ≠ 0 :=
    ae_iff.mpr (by simpa using hz.measure_zero (volume.restrict Γ))
  have : NeZero (volume.restrict Γ) := ⟨by
    intro e
    exact hg (by simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) e)⟩
  obtain ⟨x, hx, hx'⟩ := (h0.and h1).exists
  exact hx' (sq_eq_zero_iff.mp hx)

private lemma boundary_cont (u : Fin m → TrigPoly)
    (Γ : Set ℝ) (hs : Γ ⊆ Set.Ico 0 (2*Real.pi)) :
    Continuous (fun c : Fin m → ℝ => bdryL2 Γ (∑ i, c i • u i)) := by
  have he (c : Fin m → ℝ) : bdryL2 Γ (∑ i, c i • u i) =
      ∑ i, ∑ j, (c i * c j) * ∫ x in Γ, trigEval (u i) x * trigEval (u j) x := by
    have hi (i j : Fin m) : IntegrableOn (fun x =>
        c i * c j * (trigEval (u i) x * trigEval (u j) x)) Γ := by
      have h := (continuous_const (y := c i*c j)).mul ((eval_cont (u i)).mul (eval_cont (u j)))
      exact h.continuousOn.integrableOn_Icc.mono_set (hs.trans Set.Ico_subset_Icc_self)
    unfold bdryL2
    simp_rw [eval_mix, sq, sum_mul_sum, mul_mul_mul_comm (c _) (trigEval _ _) (c _)]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact sum_congr rfl (fun j _ => integral_const_mul _ _)
  simp_rw [he]
  fun_prop

private lemma wt_cont (u : Fin m → ℕ →₀ ℝ) (w : ℕ → ℝ) :
    Continuous (fun c : Fin m → ℝ =>
      (∑ i, c i • u i).sum (fun n a => w n * a^2)) := by
  let S := univ.biUnion (fun i => (u i).support)
  have hs (c : Fin m → ℝ) : (∑ i, c i • u i).support ⊆ S := by
    intro n hn
    by_contra h
    have hzero (i) : u i n = 0 := by
      by_contra hi
      exact h (mem_biUnion.mpr ⟨i, mem_univ _, Finsupp.mem_support_iff.mpr hi⟩)
    exact Finsupp.mem_support_iff.mp hn (by simp [Finsupp.finsetSum_apply, hzero])
  have eq (c : Fin m → ℝ) := Finsupp.sum_of_support_subset _ (hs c)
    (fun n a => w n * a^2) (by simp)
  simp_rw [eq, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  fun_prop

private lemma energy_cont (u : Fin m → TrigPoly) :
    Continuous (fun c : Fin m → ℝ => dirichletEnergy (∑ i, c i • u i)) := by
  simp only [dirichletEnergy, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  exact continuous_const.mul ((wt_cont (fun i => (u i).1) (fun n => n)).add
    (wt_cont (fun i => (u i).2) (fun n => ((n+1 : ℕ):ℝ))))

private lemma wt_scale (u : ℕ →₀ ℝ) (w : ℕ → ℝ) (r : ℝ) :
    (r • u).sum (fun n a => w n * a^2) = r^2 * u.sum (fun n a => w n * a^2) := by
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

private lemma scaling (Γ : Set ℝ) (u : Fin m → TrigPoly) (c : Fin m → ℝ)
    {r : ℝ} (hr : r ≠ 0) :
    dirichletEnergy (∑ i, (r • c) i • u i) / bdryL2 Γ (∑ i, (r • c) i • u i) =
    dirichletEnergy (∑ i, c i • u i) / bdryL2 Γ (∑ i, c i • u i) := by
  have he (p : TrigPoly) : dirichletEnergy (r • p) = r^2 * dirichletEnergy p := by
    unfold dirichletEnergy
    rw [Prod.smul_fst, Prod.smul_snd, wt_scale p.1 (fun n => n),
      wt_scale p.2 (fun n => ((n+1 : ℕ) : ℝ))]
    ring
  have hB : bdryL2 Γ (∑ i, (r • c) i • u i) = r^2 * bdryL2 Γ (∑ i, c i • u i) := by
    unfold bdryL2
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [eval_mix, eval_mix, ← mul_pow]
    simp [Finset.mul_sum, mul_assoc]
  rw [hB]
  have he' : ∑ i, (r • c) i • u i = r • ∑ i, c i • u i := by
    simp [Finset.smul_sum, smul_smul]
  rw [he', he, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
end
end DiskTuple

theorem OMA.solution : OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.H2 := by
  intro k _ _ α hα _ Γ hs _ hv
  constructor
  · refine ⟨DiskTuple.family, DiskTuple.pos Γ hs ?_⟩
    rw [hv]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  intro u hu
  let Q := fun c : Fin (k+1) → ℝ =>
    dirichletEnergy (∑ i, c i • u i) / bdryL2 Γ (∑ i, c i • u i)
  have hQ : ContinuousOn Q (Metric.sphere 0 1) := by
    refine (DiskTuple.energy_cont u).continuousOn.div
      (DiskTuple.boundary_cont u Γ hs).continuousOn ?_
    intro c hc
    exact (hu c (by rintro rfl; simp at hc)).ne'
  refine ((isCompact_sphere _ _).bddAbove_image hQ).mono ?_
  rintro _ ⟨c,hc,rfl⟩
  refine ⟨‖c‖⁻¹ • c, ?_, DiskTuple.scaling Γ u c (inv_ne_zero (norm_ne_zero_iff.mpr hc))⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

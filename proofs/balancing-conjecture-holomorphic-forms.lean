import OMAStatements.S_balancing_conjecture_holomorphic_forms

open MvPolynomial Filter
open scoped Topology

namespace ProjectiveBalance

-- 取关系式的最低可能次数时，理想生成元的乘子只留下常数项。
private lemma lowestPart (a : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (k : ℕ) :
    homogeneousComponent k (a * X i ^ k) = C (coeff 0 a) * X i ^ k := by
  ext d
  simp only [coeff_homogeneousComponent, X_pow_eq_monomial, coeff_mul_monomial', mul_one]
  by_cases hd : Finsupp.single i k ≤ d
  · simp only [if_pos hd, coeff_C]
    obtain ⟨e, rfl⟩ := exists_add_of_le hd
    by_cases he : e = 0
    · subst e
      simp
    · simp [Finsupp.degree_eq_zero_iff, he, Ne.symm he]
  · simp [hd]

private lemma diagonal (n : ℕ) (D : MvPolynomial (Fin 2) ℤ) :
    (D.IsHomogeneous n ∧ eval ![1, 0] D = 1 ∧
      D * (X 0 - X 1) ∈ Ideal.span ({X 0 ^ (n + 1), X 1 ^ (n + 1)} :
        Set (MvPolynomial (Fin 2) ℤ))) ↔
    D = X 0 ^ n + X 1 * ∑ i ∈ Finset.range n, X 0 ^ i * X 1 ^ (n - 1 - i) := by
  have hgeom : (X 0 ^ n + X 1 * ∑ i ∈ Finset.range n, X 0 ^ i * X 1 ^ (n - 1 - i)) *
      (X 0 - X 1) = (X 0 ^ (n + 1) - X 1 ^ (n + 1) : MvPolynomial (Fin 2) ℤ) := by
    rw [← geom_sum₂_succ_eq]
    exact geom_sum₂_mul _ _ (n + 1)
  constructor
  · rintro ⟨hD, hnorm, hrel⟩
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hrel
    have htop := congrArg (homogeneousComponent (n + 1)) hab
    rw [map_add, lowestPart, lowestPart, homogeneousComponent_eq_self
      (hD.mul ((isHomogeneous_X ℤ 0).sub (isHomogeneous_X ℤ 1)))] at htop
    -- 在 (1,0) 与 (1,1) 处求值确定两个系数。
    have ha : coeff 0 a = 1 := by
      simpa [hnorm] using congrArg (eval ![(1 : ℤ), 0]) htop
    have hb : coeff 0 b = -1 := by
      have h : 1 + coeff 0 b = 0 := by
        simpa [ha] using congrArg (eval ![(1 : ℤ), 1]) htop
      omega
    have hne : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => zero_ne_one (X_injective h))
    apply mul_right_cancel₀ hne
    rw [hgeom, ← htop, ha, hb]
    simp [sub_eq_add_neg]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [← geom_sum₂_succ_eq]
      apply IsHomogeneous.sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hdeg : 1 * i + 1 * (n - i) = n := by omega
      have hp := ((isHomogeneous_X ℤ (0 : Fin 2)).pow i).mul
        ((isHomogeneous_X ℤ (1 : Fin 2)).pow (n - i))
      rw [hdeg] at hp
      exact hp
    · simp
    · rw [hgeom, Ideal.mem_span_pair]
      exact ⟨1, -1, by simp [sub_eq_add_neg]⟩

-- 负次数齐次全纯映射沿避开原点的仿射直线趋于零，故由 Liouville 定理恒为零。
private lemma vanish {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (hdim : 1 < Module.finrank ℂ E)
    {q : ℕ} (hq : 0 < q) {f : E → F} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hscale : ∀ z : E, z ≠ 0 → ∀ c : ℂ, c ≠ 0 → c ^ q • f (c • z) = f z)
    (x : E) (hx : x ≠ 0) : f x = 0 := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hdim hx
  obtain ⟨hy0, hxy⟩ := linearIndependent_fin2.mp hy
  have hline (t : ℂ) : t • y + x ≠ 0 := by
    intro h
    apply hxy (-t)
    change (-t) • y = x
    rw [neg_smul, eq_neg_of_add_eq_zero_left h, neg_neg]
  have hd (z : E) (hz : z ≠ 0) : DifferentiableAt ℂ f z :=
    hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz)
  have hg : Differentiable ℂ (fun t : ℂ => f (t • y + x)) := by
    intro t
    exact (hd _ (hline t)).comp t ((differentiableAt_id.smul_const y).add_const x)
  have hi : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hu : Tendsto (fun t : ℂ => y + t⁻¹ • x) (cocompact ℂ) (𝓝 y) := by
    simpa using (hi.smul_const x).const_add y
  have hlim : Tendsto (fun t : ℂ => f (t • y + x)) (cocompact ℂ) (𝓝 0) := by
    have hv : Tendsto (fun t : ℂ => (t⁻¹) ^ q • f (y + t⁻¹ • x))
        (cocompact ℂ) (𝓝 0) := by
      simpa [Function.comp_def, zero_pow hq.ne'] using
        (hi.pow q).smul ((hd y hy0).continuousAt.tendsto.comp hu)
    apply hv.congr'
    have hne : ∀ᶠ t : ℂ in cocompact ℂ, t ≠ 0 :=
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [hne] with t ht
    simpa only [smul_add, inv_smul_smul₀ ht] using
      hscale _ (hline t) t⁻¹ (inv_ne_zero ht)
  simpa using hg.apply_eq_of_tendsto_cocompact 0 hlim

end ProjectiveBalance

open ProjectiveBalance

theorem OMA.solution : type_of% @OMA.S_balancing_conjecture_holomorphic_forms.main := by
  intro n hn
  refine ⟨diagonal n, ?_⟩
  intro E q hq ω hω hinv
  refine vanish ?_ hq hω ?_
  · simp [E, hn]
  · intro z hz c hc
    apply ContinuousAlternatingMap.ext
    intro v
    have h := hinv z hz c hc v
    rw [ContinuousAlternatingMap.map_smul_univ _ (fun _ => c) v] at h
    simpa [ContinuousAlternatingMap.smul_apply] using h

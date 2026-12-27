import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @longvvy

-- Credit: @bigdegenenergy

namespace OMA.P_mo_485683_R1_H2

open OMA.S_mo_485683
open scoped ENNReal InnerProductSpace

private lemma starAlgEquiv_star_mul_self {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (S : StarSubalgebra ℂ R) (e : S ≃⋆ₐ[ℂ] S) (x : S) :
    star (e x : R) * (e x : R) = (e (star x * x) : R) := by
  have h : e (star x * x) = star (e x) * e x := by
    rw [map_mul, map_star]
  simpa using congrArg Subtype.val h.symm

private lemma exists_finset_approx {G : Type} (ξ : H G ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (G × ℕ), ‖ξ - ∑ v ∈ s, ξ v • basisVector v‖ < r := by
  classical
  have hsingle : ∀ v : G × ℕ,
      lp.single (E := fun _ : G × ℕ => ℂ) (2 : ℝ≥0∞) v (ξ v) = ξ v • basisVector v := by
    intro v
    ext x
    simp only [basisVector, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases h : x = v <;> simp [h]
  have hsum : HasSum (fun v : G × ℕ => ξ v • basisVector v) ξ := by
    simpa only [hsingle] using
      lp.hasSum_single (E := fun _ : G × ℕ => ℂ) ENNReal.ofNat_ne_top ξ
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum r hr).exists
  refine ⟨s, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hs

private lemma hilbert_sot_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (ξ : E) :
    ‖A ξ - B ξ‖ ^ 2 =
      (⟪ξ, (star A * A) ξ⟫_ℂ).re + (⟪ξ, (star B * B) ξ⟫_ℂ).re -
        2 * (⟪B ξ, A ξ⟫_ℂ).re := by
  have h1 : ‖A ξ - B ξ‖ ^ 2 = (⟪A ξ - B ξ, A ξ - B ξ⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.sub_re]
  have hAA : ⟪A ξ, A ξ⟫_ℂ = ⟪ξ, (star A * A) ξ⟫_ℂ := by
    have hmul : (star A * A) ξ = ContinuousLinearMap.adjoint A (A ξ) := rfl
    rw [hmul, ContinuousLinearMap.adjoint_inner_right]
  have hBB : ⟪B ξ, B ξ⟫_ℂ = ⟪ξ, (star B * B) ξ⟫_ℂ := by
    have hmul : (star B * B) ξ = ContinuousLinearMap.adjoint B (B ξ) := rfl
    rw [hmul, ContinuousLinearMap.adjoint_inner_right]
  have hAB : (⟪A ξ, B ξ⟫_ℂ).re = (⟪B ξ, A ξ⟫_ℂ).re := by
    rw [← inner_conj_symm (B ξ) (A ξ)]
    exact Complex.conj_re _
  rw [hAA, hBB, hAB]
  ring

private lemma wot_basis_to_all {G : Type} (F : ℝ → Op G ℕ) (T₀ : Op G ℕ)
    (hbound : ∀ t : ℝ, ‖F t‖ ≤ ‖T₀‖)
    (hwot_basis : ∀ v w : G × ℕ,
      Filter.Tendsto
        (fun t => ⟪basisVector v, F t (basisVector w)⟫_ℂ)
        (nhds 0)
        (nhds ⟪basisVector v, T₀ (basisVector w)⟫_ℂ))
    (ξ η : H G ℕ) :
    Filter.Tendsto
      (fun t => ⟪η, F t ξ⟫_ℂ)
      (nhds 0)
      (nhds ⟪η, T₀ ξ⟫_ℂ) := by
  have hwot_finset : ∀ (s₁ s₂ : Finset (G × ℕ)) (c₁ c₂ : G × ℕ → ℂ),
      Filter.Tendsto
        (fun t => ⟪∑ v ∈ s₁, c₁ v • basisVector v,
          F t (∑ w ∈ s₂, c₂ w • basisVector w)⟫_ℂ)
        (nhds 0)
        (nhds ⟪∑ v ∈ s₁, c₁ v • basisVector v,
          T₀ (∑ w ∈ s₂, c₂ w • basisVector w)⟫_ℂ) := by
    intro s₁ s₂ c₁ c₂
    have hfun : ∀ (S : Op G ℕ),
        ⟪∑ v ∈ s₁, c₁ v • basisVector v, S (∑ w ∈ s₂, c₂ w • basisVector w)⟫_ℂ =
          ∑ w ∈ s₂, c₂ w *
            ∑ v ∈ s₁, starRingEnd ℂ (c₁ v) * ⟪basisVector v, S (basisVector w)⟫_ℂ := by
      intro S
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, sum_inner, inner_smul_left]
    simp only [hfun]
    refine tendsto_finsetSum s₂ fun w _ => ?_
    exact (tendsto_finsetSum s₁ fun v _ =>
      (hwot_basis v w).const_mul (starRingEnd ℂ (c₁ v))).const_mul (c₂ w)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := 2 * ‖T₀‖ + 1
  have hMpos : 0 < M := by positivity
  have hD_le : ∀ t : ℝ, ‖F t - T₀‖ ≤ M := by
    intro t
    have h1 : ‖F t - T₀‖ ≤ ‖F t‖ + ‖T₀‖ := norm_sub_le (F t) T₀
    have h2 : ‖F t‖ ≤ ‖T₀‖ := hbound t
    linarith [h1, h2]
  have hr1 : 0 < ε / (3 * M * (‖ξ‖ + 1)) := by positivity
  obtain ⟨s₁, hs₁⟩ := exists_finset_approx η hr1
  let η₀ : H G ℕ := ∑ v ∈ s₁, η v • basisVector v
  have hr2 : 0 < ε / (3 * M * (‖η₀‖ + 1)) := by positivity
  obtain ⟨s₂, hs₂⟩ := exists_finset_approx ξ hr2
  let ξ₀ : H G ℕ := ∑ w ∈ s₂, ξ w • basisVector w
  have hfin := Metric.tendsto_nhds.mp (hwot_finset s₁ s₂ (fun v => η v) (fun w => ξ w))
    (ε / 3) (by positivity)
  filter_upwards [hfin] with t ht
  rw [dist_eq_norm] at ht ⊢
  let D : Op G ℕ := F t - T₀
  have hsplit : ⟪η, F t ξ⟫_ℂ - ⟪η, T₀ ξ⟫_ℂ =
      ⟪η - η₀, D ξ⟫_ℂ + ⟪η₀, D (ξ - ξ₀)⟫_ℂ + (⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ) := by
    simp only [D, sub_apply, inner_sub_left, inner_sub_right, map_sub]
    ring
  rw [hsplit]
  have hterm1 : ‖⟪η - η₀, D ξ⟫_ℂ‖ < ε / 3 := by
    calc ‖⟪η - η₀, D ξ⟫_ℂ‖
        ≤ ‖η - η₀‖ * ‖D ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η - η₀‖ * (‖D‖ * ‖ξ‖) := by
          gcongr
          exact D.le_opNorm ξ
      _ ≤ ‖η - η₀‖ * (M * (‖ξ‖ + 1)) := by
          have h1' : ‖D‖ * ‖ξ‖ ≤ M * (‖ξ‖ + 1) := by
            nlinarith [hD_le t, norm_nonneg D, norm_nonneg ξ]
          exact mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
      _ < (ε / (3 * M * (‖ξ‖ + 1))) * (M * (‖ξ‖ + 1)) := by
          exact mul_lt_mul_of_pos_right hs₁ (by positivity)
      _ = ε / 3 := by
          have hden : M * (‖ξ‖ + 1) ≠ 0 := by positivity
          field_simp [hden]
  have hterm2 : ‖⟪η₀, D (ξ - ξ₀)⟫_ℂ‖ < ε / 3 := by
    calc ‖⟪η₀, D (ξ - ξ₀)⟫_ℂ‖
        ≤ ‖η₀‖ * ‖D (ξ - ξ₀)‖ := norm_inner_le_norm _ _
      _ ≤ ‖η₀‖ * (‖D‖ * ‖ξ - ξ₀‖) := by
          gcongr
          exact D.le_opNorm (ξ - ξ₀)
      _ ≤ (‖η₀‖ + 1) * (M * ‖ξ - ξ₀‖) := by
          have h1' : ‖D‖ * ‖ξ - ξ₀‖ ≤ M * ‖ξ - ξ₀‖ :=
            mul_le_mul_of_nonneg_right (hD_le t) (norm_nonneg _)
          have h2' : ‖η₀‖ * (‖D‖ * ‖ξ - ξ₀‖) ≤ ‖η₀‖ * (M * ‖ξ - ξ₀‖) :=
            mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
          nlinarith [norm_nonneg (ξ - ξ₀), hMpos]
      _ < (‖η₀‖ + 1) * (M * (ε / (3 * M * (‖η₀‖ + 1)))) := by
          have h3' : M * ‖ξ - ξ₀‖ < M * (ε / (3 * M * (‖η₀‖ + 1))) :=
            mul_lt_mul_of_pos_left hs₂ hMpos
          exact mul_lt_mul_of_pos_left h3' (by positivity)
      _ = ε / 3 := by
          have hden : M * (‖η₀‖ + 1) ≠ 0 := by positivity
          field_simp [hden]
  calc ‖⟪η - η₀, D ξ⟫_ℂ + ⟪η₀, D (ξ - ξ₀)⟫_ℂ + (⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ)‖
      ≤ ‖⟪η - η₀, D ξ⟫_ℂ + ⟪η₀, D (ξ - ξ₀)⟫_ℂ‖ + ‖⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ ‖⟪η - η₀, D ξ⟫_ℂ‖ + ‖⟪η₀, D (ξ - ξ₀)⟫_ℂ‖ + ‖⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ‖ := by
        linarith [norm_add_le ⟪η - η₀, D ξ⟫_ℂ ⟪η₀, D (ξ - ξ₀)⟫_ℂ]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma wot_zero_to_sot_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A A2 : ℝ → (E →L[ℂ] E)) (B : E →L[ℂ] E) (ξ : E)
    (hstar : ∀ h : ℝ, star (A h) * A h = A2 h)
    (ht1 : Filter.Tendsto (fun h : ℝ => ⟪ξ, A2 h ξ⟫_ℂ) (nhds 0) (nhds ⟪ξ, (star B * B) ξ⟫_ℂ))
    (ht2 : Filter.Tendsto (fun h : ℝ => ⟪B ξ, A h ξ⟫_ℂ) (nhds 0) (nhds ⟪B ξ, B ξ⟫_ℂ)) :
    Filter.Tendsto (fun h : ℝ => A h ξ) (nhds 0) (nhds (B ξ)) := by
  have hr1 : Filter.Tendsto (fun h : ℝ => (⟪ξ, A2 h ξ⟫_ℂ).re) (nhds 0)
      (nhds (⟪ξ, (star B * B) ξ⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ht1
  have hr2 : Filter.Tendsto (fun h : ℝ => (⟪B ξ, A h ξ⟫_ℂ).re) (nhds 0)
      (nhds (⟪B ξ, B ξ⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ht2
  have hsq : Filter.Tendsto (fun h : ℝ => ‖A h ξ - B ξ‖ ^ 2) (nhds 0) (nhds 0) := by
    have hcomb := (hr1.add (tendsto_const_nhds (x := (⟪ξ, (star B * B) ξ⟫_ℂ).re))).sub
      (hr2.const_mul 2)
    have hzero : (⟪ξ, (star B * B) ξ⟫_ℂ).re + (⟪ξ, (star B * B) ξ⟫_ℂ).re -
        2 * (⟪B ξ, B ξ⟫_ℂ).re = 0 := by
      have hBB : ⟪B ξ, B ξ⟫_ℂ = ⟪ξ, (star B * B) ξ⟫_ℂ := by
        have hmul : (star B * B) ξ = ContinuousLinearMap.adjoint B (B ξ) := rfl
        rw [hmul, ContinuousLinearMap.adjoint_inner_right]
      rw [hBB]
      ring
    rw [hzero] at hcomb
    refine hcomb.congr fun h => ?_
    rw [hilbert_sot_identity (A h) B ξ, hstar h]
  have hnorm : Filter.Tendsto (fun h : ℝ => ‖A h ξ - B ξ‖) (nhds 0) (nhds 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun h => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

private lemma extend {M : Type*} [Monoid M] {δ : ℝ} (hδ : 0 < δ) (b : ℝ → M) (P : M → ℝ → Prop)
    (h0 : b 0 = 1) (hb : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → b (s + t) = b s * b t)
    (hP : ∀ x, |x| < δ → P (b x) x) (hPm : ∀ α β r s, P α r → P β s → P (α * β) (r + s)) :
    ∃ a : ℝ → M, a 0 = 1 ∧ (∀ s t, a (s + t) = a s * a t) ∧ (∀ t, P (a t) t) ∧
      ∀ t, |t| < δ → a t = b t := by
  have key : ∀ (k : ℕ) u, k * |u| < δ → b u ^ k = b (k * u) := by
    intro k u hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have := abs_nonneg u
      have : (0 : ℝ) ≤ k * |u| := by positivity
      have e : |(k : ℝ) * u| = k * |u| := by rw [abs_mul, Nat.abs_cast]
      push_cast at hk
      rw [pow_succ', ih (by linarith), ← hb u (k * u) (by linarith) (by linarith)
        ((abs_add_le _ _).trans_lt (by linarith))]
      congr 1
      push_cast
      ring
  have keyD : ∀ x (k : ℕ), (0 : ℝ) < k → |x| < δ → b (x / k) ^ k = b x := by
    intro x k hk hx
    rw [key k (x / k) (by rwa [abs_div, Nat.abs_cast, mul_div_cancel₀ _ hk.ne']),
      mul_div_cancel₀ _ hk.ne']
  have hd : ∀ x (m : ℕ), |x| < m * δ → (0 : ℝ) < m ∧ |x / m| < δ := by
    intro x m h
    have hm : (0 : ℝ) < m := by nlinarith [abs_nonneg x]
    refine ⟨hm, ?_⟩
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hm]
    linarith
  have hA : ∀ t (m m' : ℕ), |t| < m * δ → |t| < m' * δ → b (t / m) ^ m = b (t / m') ^ m' := by
    intro t m m' h h'
    obtain ⟨p, hp⟩ := hd t m h
    obtain ⟨p', hp'⟩ := hd t m' h'
    rw [← keyD _ m' p' hp, ← keyD _ m p hp', ← pow_mul, ← pow_mul, div_right_comm, mul_comm]
  have hPk : ∀ (k : ℕ) x, |x| < δ → P (b x ^ k) (k * x) := fun k x hx => by
    induction k with
    | zero => simpa [h0] using hP 0 (by simpa)
    | succ k ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact hPm _ _ _ _ ih (hP x hx)
  choose n hn using fun t => exists_nat_gt (|t| / δ)
  simp only [div_lt_iff₀ hδ] at hn
  refine ⟨fun t => b (t / n t) ^ n t, by simp [h0], fun s t => ?_, fun t => ?_,
    fun t h => (hA t _ 1 (hn t) (by simpa)).trans (by simp)⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt ((|s| + |t|) / δ)
    rw [div_lt_iff₀ hδ] at hm
    have h1 : |s| < m * δ := by linarith [abs_nonneg t]
    have h2 : |t| < m * δ := by linarith [abs_nonneg s]
    have h3 : |s + t| < m * δ := by linarith [abs_add_le s t]
    have p1 := (hd s m h1).2
    have p2 := (hd t m h2).2
    have p3 := (hd _ m h3).2
    rw [add_div] at p3
    have hc : Commute (b (s / m)) (b (t / m)) := by
      rw [Commute, SemiconjBy, ← hb _ _ p1 p2 p3, ← hb _ _ p2 p1 (by rwa [add_comm]), add_comm]
    dsimp only
    rw [hA _ _ m (hn _) h3, hA s _ m (hn s) h1, hA t _ m (hn t) h2, add_div, hb _ _ p1 p2 p3,
      hc.mul_pow]
  · obtain ⟨p, hp⟩ := hd t _ (hn t)
    have := hPk (n t) _ hp
    rwa [mul_div_cancel₀ _ p.ne'] at this

theorem main : OMA.R_mo_485683_R1.H2 := by
  intro G _ N h1 δ hδ b hb0 hbadd hbscale hbwot
  obtain ⟨a, ha0, hadd, hsc, hloc⟩ := extend hδ b (fun α r => ScalesTrace α (Real.exp r))
    (StarAlgEquiv.ext hb0) (fun s t h h' h'' => StarAlgEquiv.ext (hbadd s t h h' h'')) hbscale
    fun α β r s hα hβ T hT => by
      rw [StarAlgEquiv.mul_apply, hα _ ((h1 β T).1 hT), hβ T hT, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos r).le, ← Real.exp_add]
  have hadd' : ∀ s t T, a (s + t) T = a s (a t T) := fun s t => DFunLike.congr_fun (hadd s t)
  refine ⟨a, DFunLike.congr_fun ha0, hadd', hsc, fun T ξ => ?_⟩
  have ha_wot : ∀ (X : N.toStarSubalgebra) (u w : H G ℕ),
      Filter.Tendsto (fun t => ⟪w, (a t X : Op G ℕ) u⟫_ℂ) (nhds 0)
        (nhds ⟪w, (X : Op G ℕ) u⟫_ℂ) := by
    intro X u w
    refine wot_basis_to_all (fun t => (a t X : Op G ℕ)) X
      (fun t => (h1 _ X).2) (fun v₁ v₂ => (hbwot X v₁ v₂).congr' ?_) u w
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [hloc t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)]
  rw [continuous_iff_continuousAt]
  intro s
  let S := a s T
  refine ((wot_zero_to_sot_tendsto (fun h => (a h S : Op G ℕ))
    (fun h => (a h (star S * S) : Op G ℕ)) S ξ
    (fun h => starAlgEquiv_star_mul_self _ (a h) S)
    (ha_wot (star S * S) ξ ξ) (ha_wot S ξ ((S : Op G ℕ) ξ))).comp
    ((continuous_sub_right s).tendsto' s 0 (sub_self s))).congr fun t => ?_
  simp only [Function.comp_apply, S, ← hadd', sub_add_cancel]

end OMA.P_mo_485683_R1_H2

theorem OMA.solution : OMA.R_mo_485683_R1.H2 := OMA.P_mo_485683_R1_H2.main

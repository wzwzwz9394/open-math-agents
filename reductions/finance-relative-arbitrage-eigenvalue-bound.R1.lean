import OMAStatements.S_finance_relative_arbitrage_eigenvalue_bound

/-! Credit: @bigdegenenergy -/

namespace OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1

open OMA.S_finance_relative_arbitrage_eigenvalue_bound (IsViscSol pdeFLower pdeFUpper grad hess uUpper uLower)
open Set Filter
open scoped Topology

/-- The explicit quadratic profile on every positive-radius Euclidean ball.
Write `d = n-k` and `q(x) = (R² - ‖x-c‖₂²)/d`. For `λ > 0`, the Hessian of
`λ q` is `(-2λ/d) I`. The rank condition and positive semidefiniteness give
`tr(a) ≥ d`: sum the quadratic form over an orthonormal basis of the witness
subspace and extend it to a basis of the ambient space. Since `d ≤ n-1`, a
rank-`d` orthogonal projection with range in `pᗮ` attains this trace for every `p`.
It is admissible even for cap one. Hence `F_L(p, (-2λ/d) I) = λ`, uniformly in `p`.
The cap bounds each entry of `a` in absolute value by `L`, so perturbing the
Hessian by at most `ε` per entry perturbs this infimum by at most `n²Lε/2`.
Both envelopes therefore have value `λ` at this Hessian.

For `λ > 1`, a positive maximum of `uUpper - λ q` would give an upper test,
contradicting the subsolution inequality. For `0 < λ < 1`, a negative minimum
of `uLower - λ q` would give a lower test, contradicting the supersolution
inequality. These extrema exist by semicontinuity and compactness. On the
frontier `q = 0`, so the signs of the extrema trigger the respective boundary
tests. Let `λ` tend to one from the two sides and use `uLower ≤ u = uUpper`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
    ∀ (L : ℝ), 1 ≤ L → ∀ (c : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ u : (Fin n → ℝ) → ℝ,
        IsViscSol n k L {y | dotProduct (y - c) (y - c) ≤ R ^ 2} u →
        ∀ x, dotProduct (x - c) (x - c) ≤ R ^ 2 →
          u x = (R ^ 2 - dotProduct (x - c) (x - c)) / ((n - k : ℕ) : ℝ)

/-- Off balls, the lower envelope of the unit-cap solution has convex interior
superlevel sets and is nonnegative, including at the boundary. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k → k ≤ n - 2 →
    ∀ (K : Set (Fin n → ℝ)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (¬ ∃ (c : Fin n → ℝ) (R : ℝ), 0 < R ∧
          K = {y | dotProduct (y - c) (y - c) ≤ R ^ 2}) →
      ∀ u : (Fin n → ℝ) → ℝ, IsViscSol n k 1 K u →
        (∀ x ∈ K, 0 ≤ uLower K u x) ∧ QuasiconcaveOn ℝ (interior K) (uLower K u)

/-- Uniqueness for one fixed volatility cap on the complementary class of bodies. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k → k ≤ n - 2 → ∀ (L : ℝ), 1 ≤ L →
    ∀ (K : Set (Fin n → ℝ)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (¬ ∃ (c : Fin n → ℝ) (R : ℝ), 0 < R ∧
          K = {y | dotProduct (y - c) (y - c) ≤ R ^ 2}) →
      ∀ u v : (Fin n → ℝ) → ℝ,
        IsViscSol n k L K u → IsViscSol n k L K v → Set.EqOn u v K

/-- Operator transfer for the nonball argument, independent of the domain and solutions.
The lower inequality is from admissible-set inclusion. For the upper equality one
compresses a covariance to a rank `n-k` projection onto eigenvectors with eigenvalue
at least one. On the tangent space this does not increase the objective for a
nonpositive Hessian. Passing to the upper envelope requires control of the small
positive part on the nearby tangent spaces, including when `p = 0`. -/
def H4 : Prop :=
  ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k → k ≤ n - 2 → ∀ (L : ℝ), 1 ≤ L →
    ∀ (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ), M.transpose = M →
      pdeFLower n k L p M ≤ pdeFLower n k 1 p M ∧
      ((∀ v : Fin n → ℝ, dotProduct v p = 0 → dotProduct v (M.mulVec v) ≤ 0) →
        pdeFUpper n k L p M = pdeFUpper n k 1 p M)

theorem coord_sum {n : ℕ} (v : Fin n → ℝ) :
    (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
  classical
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · simp

private theorem fderiv_eq_dot {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ φ x v = dotProduct v (grad φ x) := by
  conv_lhs => rw [← coord_sum v]
  simp [dotProduct, grad]

private theorem smooth_fderiv {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (fderiv ℝ φ) := by
  exact hφ.fderiv_right (by norm_num)

private theorem hess_symm {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : Fin n → ℝ) : (hess φ x).transpose = hess φ x := by
  have hs := hφ.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  have hd := (smooth_fderiv hφ).differentiable (by norm_num) x
  ext i j
  change fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x (Pi.single j 1) =
    fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single i 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs (Pi.single j 1) (Pi.single i 1)

private theorem second_on_line {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x v : Fin n → ℝ) :
    deriv (deriv (fun t : ℝ => φ (x + t • v))) 0 = dotProduct v ((hess φ x).mulVec v) := by
  have hd := hφ.differentiable (by norm_num)
  have hf := (smooth_fderiv hφ).differentiable (by norm_num)
  have hl : deriv (fun t : ℝ => φ (x + t • v)) =
      fun t => fderiv ℝ φ (x + t • v) v := by
    funext t
    exact (hd (x + t • v)).deriv_comp_add_smul
  rw [hl, DifferentiableAt.deriv_comp_add_smul ((hf (x + (0 : ℝ) • v)).clm_apply (differentiableAt_const v))]
  simp only [zero_smul, add_zero]
  rw [fderiv_clm_apply (hf x) (differentiableAt_const v)]
  let D := fderiv ℝ (fderiv ℝ φ) x
  have he (i j : Fin n) : hess φ x i j = D (Pi.single i 1) (Pi.single j 1) := by
    change fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single i 1) = _
    rw [fderiv_clm_apply (hf x) (differentiableAt_const (Pi.single j 1))]
    simp [D]
  have hD : (fderiv ℝ φ x ∘SL fderiv ℝ (fun _ : Fin n → ℝ => v) x + D.flip v) v = D v v := by
    simp
  rw [hD]
  conv_lhs => rw [← coord_sum v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, he]
  have hs (i j : Fin n) : hess φ x j i = hess φ x i j :=
    congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) (hess_symm hφ x)
  refine Finset.sum_congr rfl fun i _ => congrArg (fun b : ℝ => v i * b) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (v j), ← he j i, ← he i j]
  exact congrArg (· * v j) (hs i j)

private theorem tangent_nonpos {n : ℕ} {K : Set (Fin n → ℝ)} {f φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ interior K) (hq : QuasiconcaveOn ℝ (interior K) f)
    (hφ : ContDiff ℝ 2 φ) (ht : ∀ y ∈ K, f x - φ x ≤ f y - φ y)
    (v : Fin n → ℝ) (hv : dotProduct v (grad φ x) = 0) :
    dotProduct v ((hess φ x).mulVec v) ≤ 0 := by
  by_contra! hp
  let g : ℝ → ℝ := fun t => φ (x + t • v)
  have hg : ContDiff ℝ 2 g := hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg' : deriv g 0 = 0 := by
    change deriv (fun t : ℝ => φ (x + t • v)) 0 = 0
    rw [DifferentiableAt.deriv_comp_add_smul (hφ.differentiable (by norm_num) _)]
    simpa [fderiv_eq_dot] using hv
  have hg'' : 0 < deriv (deriv g) 0 := (second_on_line hφ x v).symm ▸ hp
  let a : ℝ := deriv (deriv g) 0 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hpoly (t : ℝ) : HasDerivAt (fun s : ℝ => a * s ^ 2) (2 * a * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul a) using 1 <;> (try rfl) <;> simp [id, Pi.pow_apply] <;> ring
  have hsub : deriv (fun t => g t - a * t ^ 2) = fun t => deriv g t - 2 * a * t := by
    funext t
    exact (((hg.differentiable (by norm_num) t).hasDerivAt).sub (hpoly t)).deriv
  have hmin : IsLocalMin (fun t => g t - a * t ^ 2) 0 := by
    apply isLocalMin_of_deriv_deriv_pos
    · have hlin : HasDerivAt (fun t : ℝ => 2 * a * t) (2 * a) 0 := by
        simpa [id] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a))
      rw [hsub]
      change 0 < deriv (deriv g - (fun t : ℝ => 2 * a * t)) 0
      rw [((hg.differentiable_deriv_two 0).hasDerivAt.sub hlin).deriv]
      dsimp [a]
      linarith
    · simp [hsub, hg']
    · exact (hg.continuous.sub (by fun_prop)).continuousAt
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → g 0 < g t := by
    filter_upwards [hmin] with t ht' hne
    change g 0 - a * (0 : ℝ) ^ 2 ≤ g t - a * t ^ 2 at ht'
    have : 0 < a * t ^ 2 := mul_pos ha (sq_pos_of_ne_zero hne)
    linarith
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ interior K := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    exact hc.continuousAt (isOpen_interior.mem_nhds (by simpa using hx))
  have hboth : ∀ᶠ t : ℝ in 𝓝 0,
      (t ≠ 0 → g 0 < g t) ∧ (t ≠ 0 → g 0 < g (-t)) ∧
      x + t • v ∈ interior K ∧ x + (-t) • v ∈ interior K := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [hlt, hneg.eventually hlt, hmem, hneg.eventually hmem] with t h₁ h₂ h₃ h₄
    exact ⟨h₁, fun hn => h₂ (neg_ne_zero.mpr hn), h₃, h₄⟩
  obtain ⟨t, htn, ht₁, ht₂, ht₃, ht₄⟩ : ∃ t : ℝ, t ≠ 0 ∧
      (t ≠ 0 → g 0 < g t) ∧ (t ≠ 0 → g 0 < g (-t)) ∧
      x + t • v ∈ interior K ∧ x + (-t) • v ∈ interior K := by
    have hpunc : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    exact (hpunc.and (hboth.filter_mono nhdsWithin_le_nhds)).exists
  have hmid : (1 / 2 : ℝ) • (x + t • v) + (1 / 2 : ℝ) • (x + (-t) • v) = x := by
    module
  have hseg := (quasiconcaveOn_iff_min_le.mp hq).2
  have hqc := hseg ht₃ ht₄
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [hmid] at hqc
  have hleft := ht _ (interior_subset ht₃)
  have hright := ht _ (interior_subset ht₄)
  have hc₁ := ht₁ htn
  have hc₂ := ht₂ htn
  simp only [g, zero_smul, add_zero] at hc₁ hc₂
  exact (not_lt_of_ge hqc) (lt_min (by linarith) (by linarith))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_finance_relative_arbitrage_eigenvalue_bound.main := by
  intro hball hshape huniq hop n k hn hk hnk L hL K hK hconv hint vL v1 hvL hv1 x hx
  by_cases hb : ∃ (c : Fin n → ℝ) (R : ℝ), 0 < R ∧
      K = {y | dotProduct (y - c) (y - c) ≤ R ^ 2}
  · obtain ⟨c, R, hR, rfl⟩ := hb
    exact (hball n k hn hk hnk L hL c R hR vL hvL x hx).trans
      (hball n k hn hk hnk 1 le_rfl c R hR v1 hv1 x hx).symm
  · obtain ⟨hnonneg, hqc⟩ := hshape n k hn hk hnk K hK hconv hint hb v1 hv1
    have hv1L : IsViscSol n k L K v1 := by
      refine ⟨hv1.1, hv1.2.1, ?_, ?_⟩
      · intro z hz htrigger φ hφ htest
        exact (hop n k hn hk hnk L hL (grad φ z) (hess φ z) (hess_symm hφ z)).1.trans
          (hv1.2.2.1 z hz htrigger φ hφ htest)
      · intro z hz htrigger φ hφ htest
        have hzint : z ∈ interior K := htrigger.resolve_right
          (fun h => (not_lt_of_ge (hnonneg z hz)) h.2)
        have htan := tangent_nonpos hzint hqc hφ htest
        rw [(hop n k hn hk hnk L hL (grad φ z) (hess φ z) (hess_symm hφ z)).2 htan]
        exact hv1.2.2.2 z hz (Or.inl hzint) φ hφ htest
    exact huniq n k hn hk hnk L hL K hK hconv hint hb vL v1 hvL hv1L hx

end OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1

import OMAStatements.S_finance_relative_arbitrage_eigenvalue_bound

/-!
# The critical horizon depends on the eigenvalue cap

Source: https://arxiv.org/abs/2512.17702 (Lai, Shkolnikov and Soner, Remark 1.1(d))
Credit: @Cameron-Lyons

Take n = 46, k = 36 and four eleven-dimensional balls with radii
1 ± s/10 and 1 ± t/10 over a plane with coordinates (s,t).
The body is convex. Write H for the sum of squared radii minus
the sum of squares of the ball coordinates.

A direct Perron construction gives bounded upper semicontinuous
solutions with the relaxed boundary conditions in the statement.
For cap one, a strict upper barrier (16/125)H gives at most 64/125
at the origin. In both cases H/10 is a subsolution, by moving in a
single ball having slack. For the larger cap it can be raised in
the interior by a quadratic convex along the plane. A direction in
the plane perpendicular to the gradient can carry an extra 5000000
units of variance. This gives at least 13/25 at the origin.
-/

/-! ## Differentiation along lines and contact tests -/

namespace CapHorizon
open Filter Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
open scoped Topology BigOperators
noncomputable section
variable {n k : ℕ}

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev axis (i : Fin n) : V n := Pi.single i (1 : ℝ)
def quad (M : Mat n) (v : V n) : ℝ := dotProduct v (M.mulVec v)
def sq (v : V n) : ℝ := dotProduct v v

variable {φ ψ : V n → ℝ} {x v : V n}

lemma real_second_nonneg {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hc : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! h
  have hM := isLocalMax_of_deriv_deriv_neg h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hm,
      show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from hM] with t ht hu
    exact le_antisymm hu ht
  rw [he.deriv.deriv_eq] at h
  simp at h

lemma axis_sum (v : V n) : ∑ i, v i • axis i = v := by
  ext j
  simp [axis, Finset.sum_apply, Pi.single_apply]

lemma grad_dot (φ : V n → ℝ) (x v : V n) :
    dotProduct v (grad φ x) = fderiv ℝ φ x v := by
  calc
    _ = fderiv ℝ φ x (∑ i, v i • axis i) := by
      rw [map_sum]
      simp [dotProduct, grad, axis]
    _ = _ := by rw [axis_sum]

lemma dφ₂ (h : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (fderiv ℝ φ) :=
  h.fderiv_right (by norm_num)

lemma hess_entry (h : ContDiff ℝ 2 φ) (x : V n) (i j : Fin n) :
    hess φ x i j = fderiv ℝ (fderiv ℝ φ) x (axis i) (axis j) := by
  have hd := ((dφ₂ h).differentiable (by norm_num) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (axis j) x)
  unfold hess grad
  change fderiv ℝ (fun y => fderiv ℝ φ y (axis j)) x (axis i) = _
  rw [hd.fderiv]
  simp

lemma hess_symm (h : ContDiff ℝ 2 φ) (x : V n) :
    (hess φ x).transpose = hess φ x := by
  ext i j
  rw [Matrix.transpose_apply, hess_entry h, hess_entry h]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

lemma grad_cont (h : ContDiff ℝ 2 φ) : Continuous (grad φ) := by
  refine continuous_pi fun i => ?_
  exact (dφ₂ h).continuous.clm_apply continuous_const

lemma hess_cont (h : ContDiff ℝ 2 φ) : Continuous (hess φ) := by
  refine continuous_matrix fun i j => ?_
  simp only [hess_entry h]
  exact (((dφ₂ h).continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
    continuous_const

lemma quad_hess (h : ContDiff ℝ 2 φ) (x v : V n) :
    quad (hess φ x) v = fderiv ℝ (fderiv ℝ φ) x v v := by
  let T := fderiv ℝ (fderiv ℝ φ) x
  calc
    _ = T (∑ i, v i • axis i) (∑ i, v i • axis i) := by
      simp only [quad, Matrix.mulVec, dotProduct, hess_entry h, map_sum, map_smul,
        sum_apply, smul_apply, smul_eq_mul, T]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_left_comm, mul_comm]
    _ = _ := by rw [axis_sum]

lemma line_deriv (h : ContDiff ℝ 2 φ) (x v : V n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • v)) (fderiv ℝ φ (x + t • v) v) t := by
  have ha : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact ((h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t ha)

lemma line_deriv₂ (h : ContDiff ℝ 2 φ) (x v : V n) :
    HasDerivAt (deriv (fun s : ℝ => φ (x + s • v))) (quad (hess φ x) v) 0 := by
  rw [show deriv (fun s : ℝ => φ (x + s • v)) = _ from
    funext fun t => (line_deriv h x v t).deriv, quad_hess h]
  have ha : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hb := ((dφ₂ h).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 ha
  simpa [Function.comp_def] using hb.clm_apply (hasDerivAt_const (0 : ℝ) v)

lemma contact (h : ContDiff ℝ 2 φ) (g : ContDiff ℝ 2 ψ)
    (hf : ∀ᶠ s : ℝ in 𝓝 0, φ x - ψ x ≤ φ (x + s • v) - ψ (x + s • v)) :
    dotProduct v (grad φ x) = dotProduct v (grad ψ x) ∧
      quad (hess ψ x) v ≤ quad (hess φ x) v := by
  let f := fun s : ℝ => φ (x + s • v)
  let r := fun s : ℝ => ψ (x + s • v)
  have hm : IsLocalMin (f - r) 0 := by
    change ∀ᶠ s in 𝓝 0, (f - r) 0 ≤ (f - r) s
    simpa [f, r] using hf
  have hd := (line_deriv h x v 0).sub (line_deriv g x v 0)
  constructor
  · rw [grad_dot, grad_dot]
    exact sub_eq_zero.mp (by simpa using hm.hasDerivAt_eq_zero hd)
  · have hn := real_second_nonneg hm hd.continuousAt
    have he : deriv (f - r) = deriv f - deriv r := by
      ext t
      exact deriv_sub (line_deriv h x v t).differentiableAt
        (line_deriv g x v t).differentiableAt
    rw [he, ((line_deriv₂ h x v).sub (line_deriv₂ g x v)).deriv] at hn
    exact sub_nonneg.mp hn

/-- A diagonal quadratic with center z. -/
def parab (c : ℝ) (d z x : V n) : ℝ := c + ∑ i, d i * (x i - z i)^2

lemma parab_C (c : ℝ) (d z : V n) : ContDiff ℝ 2 (parab c d z) := by
  unfold parab
  fun_prop

lemma parab_grad (c : ℝ) (d z x : V n) (j : Fin n) :
    grad (parab c d z) x j = (2*d j) * (x j - z j) := by
  have hd (i : Fin n) := ((((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (z i)).pow 2).fun_const_smul (d i))
  have hh := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).const_add c
  change fderiv ℝ (fun y => c + ∑ i, d i • (y i - z i)^2) x (axis j) = _
  rw [hh.fderiv]
  simp [sum_apply, smul_apply, axis, Pi.single_apply]
  ring

lemma parab_hess (c : ℝ) (d z x : V n) :
    hess (parab c d z) x = Matrix.diagonal (fun i => 2*d i) := by
  ext i j
  simp only [hess, parab_grad]
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (z j)).fun_const_smul (2*d j)
  change fderiv ℝ (fun y => (2*d j) • (y j - z j)) x (axis i) = _
  rw [hd.fderiv]
  by_cases hij : i = j
  · subst i; simp [axis]
  · simp [smul_apply, axis, hij, Ne.symm hij]

lemma C_grad (h : ContDiff ℝ 2 φ) (i : Fin n) :
    ContDiff ℝ 1 (fun y => grad φ y i) :=
  (dφ₂ h).clm_apply contDiff_const

lemma grad_add (h : ContDiff ℝ 2 φ) (g : ContDiff ℝ 2 ψ) (x : V n) :
    grad (fun y => φ y + ψ y) x = grad φ x + grad ψ x := by
  ext i
  simp [grad, fderiv_fun_add (h.differentiable (by norm_num) x)
    (g.differentiable (by norm_num) x)]

lemma hess_add (h : ContDiff ℝ 2 φ) (g : ContDiff ℝ 2 ψ) (x : V n) :
    hess (fun y => φ y + ψ y) x = hess φ x + hess ψ x := by
  ext i j
  simp only [hess, grad_add h g, Pi.add_apply, Matrix.add_apply]
  rw [fderiv_fun_add ((C_grad h j).differentiable (by norm_num) x)
    ((C_grad g j).differentiable (by norm_num) x)]
  rfl

lemma contact_at (h : ContDiff ℝ 2 φ) (g : ContDiff ℝ 2 ψ)
    (hf : ∀ᶠ y in 𝓝 x, φ x - ψ x ≤ φ y - ψ y) :
    grad φ x = grad ψ x ∧ ∀ v, quad (hess ψ x) v ≤ quad (hess φ x) v := by
  have allv (v : V n) :=
    contact (x := x) (v := v) h g (by
      have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
      exact ht.eventually hf)
  refine ⟨?_, fun v => (allv v).2⟩
  ext i
  simpa [axis, dotProduct, Pi.single_apply] using (allv (axis i)).1

lemma sq_sum (x : V n) : sq x = ∑ i, (x i)^2 := by simp [sq, dotProduct, pow_two]
lemma sq_nonnegV (x : V n) : 0 ≤ sq x := by rw [sq_sum]; positivity
lemma coord_le_sq (x : V n) (i : Fin n) : (x i)^2 ≤ sq x := by
  rw [sq_sum]
  exact Finset.single_le_sum (f := fun j => (x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
lemma sq_posV {x : V n} (hx : x ≠ 0) : 0 < sq x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (coord_le_sq x i)
lemma sq_cont : Continuous (sq (n := n)) := by
  simp only [funext sq_sum]
  fun_prop

/-- Perturbing a test function at a contact point. -/
def bend (φ : V n → ℝ) (z : V n) (a c : ℝ) (x : V n) :=
  φ x + parab c (fun _ => a) z x

lemma bend_eq (φ : V n → ℝ) (z : V n) (a c : ℝ) (x : V n) :
    bend φ z a c x = φ x + (c + a * sq (x - z)) := by
  simp [bend, parab, sq_sum, Finset.mul_sum]

lemma bend_C (h : ContDiff ℝ 2 φ) (z : V n) (a c : ℝ) :
    ContDiff ℝ 2 (bend φ z a c) := h.add (parab_C _ _ _)

lemma bend_grad (h : ContDiff ℝ 2 φ) (z : V n) (a c : ℝ) (x : V n) (i : Fin n) :
    grad (bend φ z a c) x i = grad φ x i + (2*a)*(x i - z i) := by
  unfold bend
  rw [grad_add h (parab_C _ _ _), Pi.add_apply, parab_grad]

lemma bend_hess (h : ContDiff ℝ 2 φ) (z : V n) (a c : ℝ) (x : V n) :
    hess (bend φ z a c) x = hess φ x + Matrix.diagonal (fun _ => 2*a) := by
  unfold bend
  rw [hess_add h (parab_C _ _ _), parab_hess]

lemma bend_near (h : ContDiff ℝ 2 φ) (x : V n) {P : V n → Mat n → Prop}
    (hp : ∀ᶠ w in 𝓝 (grad φ x, hess φ x), P w.1 w.2) :
    ∀ᶠ w : ℝ × V n in 𝓝 (0,x), ∀ c : ℝ,
      P (grad (bend φ x w.1 c) w.2) (hess (bend φ x w.1 c) w.2) := by
  let J : ℝ × V n → V n × Mat n := fun w =>
    (fun i => grad φ w.2 i + (2*w.1)*(w.2 i - x i),
      hess φ w.2 + Matrix.diagonal (fun _ => 2*w.1))
  have hJ : Continuous J := by
    refine Continuous.prodMk (continuous_pi fun i => ?_)
      (((hess_cont h).comp continuous_snd).add (continuous_matrix fun i j => ?_))
    · have hg := (continuous_apply i).comp ((grad_cont h).comp
        (continuous_snd (X := ℝ) (Y := V n)))
      exact hg.add (by fun_prop)
    · simp only [Matrix.diagonal_apply]
      split_ifs <;> fun_prop
  have e : J (0,x) = (grad φ x, hess φ x) := by
    simp [J, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl]
  rw [← e] at hp
  filter_upwards [(hJ.tendsto _).eventually hp] with w hw c
  rw [bend_hess h, show grad (bend φ x w.1 c) w.2 =
      (fun i => grad φ w.2 i + (2*w.1)*(w.2 i - x i)) from
    funext fun i => bend_grad h _ _ _ _ _]
  exact hw

lemma bend_choose (h : ContDiff ℝ 2 φ) (x : V n) {P : V n → Mat n → Prop}
    (hp : ∀ᶠ w in 𝓝 (grad φ x, hess φ x), P w.1 w.2) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ y in 𝓝 x, ∀ c : ℝ,
      P (grad (bend φ x a c) y) (hess (bend φ x a c) y) ∧
      P (grad (bend φ x (-a) c) y) (hess (bend φ x (-a) c) y) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (bend_near h x hp)
  refine ⟨δ/2, by linarith, Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun y hy c => ?_⟩⟩
  have ha : |δ| / 2 < δ := by rw [abs_of_pos hδ]; linarith
  exact ⟨hs (y := (δ/2,y)) (by simpa [Prod.dist_eq, Real.dist_eq] using And.intro ha hy) c,
    hs (y := (-(δ/2),y)) (by simpa [Prod.dist_eq, Real.dist_eq] using And.intro ha hy) c⟩

end
end CapHorizon

/-! ## Covariances and orthogonal frames -/

namespace CapHorizon
open Filter Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
open scoped Topology BigOperators
noncomputable section
variable {n k : ℕ}

open scoped MatrixOrder
open Matrix
variable {r : ℕ} {A M : Mat n} {L : ℝ} {p : V n}

structure Feasible (n k : ℕ) (L : ℝ) (p : V n) (A : Mat n) : Prop where
  symm : A.transpose = A
  pos : ∀ v, 0 ≤ quad A v
  flat : A.mulVec p = 0
  many : ∃ W : Submodule ℝ (V n), Module.finrank ℝ W = n-k ∧
    ∀ v ∈ W, sq v ≤ quad A v
  cap : ∀ v, quad A v ≤ L * sq v

lemma psd (hs : A.transpose = A) (hq : ∀ v, 0 ≤ quad A v) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨by simpa [Matrix.IsHermitian] using hs, fun x => by simpa [quad] using hq x⟩

lemma tr_product (ha : A.PosSemidef) (hm : M.PosSemidef) :
    0 ≤ (M * A).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose]
  exact (hm.mul_mul_conjTranspose_same B).trace_nonneg

def ON (b : Fin r → V n) : Prop := ∀ i j, dotProduct (b i) (b j) = if i = j then 1 else 0

lemma frame_exists (W : Submodule ℝ (V n)) (hr : r ≤ Module.finrank ℝ W) :
    ∃ b : Fin r → V n, ON b ∧ ∀ i, b i ∈ W := by
  let e := WithLp.linearEquiv 2 ℝ (V n)
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.symm.toLinearMap
  have ht : r ≤ Module.finrank ℝ T := by
    rw [show Module.finrank ℝ T = Module.finrank ℝ W from e.symm.finrank_map_eq W]
    exact hr
  let B := stdOrthonormalBasis ℝ T
  let j := Fin.castLEEmb ht
  refine ⟨fun i => (B (j i)).val.ofLp, ?_, ?_⟩
  · intro i k
    have h := orthonormal_iff_ite.mp B.orthonormal (j k) (j i)
    change inner ℝ (B (j k)).val (B (j i)).val = _ at h
    simpa [EuclideanSpace.inner_eq_star_dotProduct, eq_comm] using h
  · intro i
    obtain ⟨w, hw, he⟩ := (B (j i)).property
    change e (B (j i)).val ∈ W
    rw [← he]
    simpa using hw

variable {b : Fin r → V n}

lemma ON.indep (hb : ON b) : LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have ht := congrArg (fun v => dotProduct (b i) v) hg
  unfold ON at hb
  simpa [dotProduct_sum, dotProduct_smul, hb] using ht

def proj (b : Fin r → V n) : Mat n := ∑ i, Matrix.vecMulVec (b i) (b i)

lemma proj_symm (b : Fin r → V n) : (proj b).transpose = proj b := by
  ext i j
  simp [proj, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

lemma proj_mul (b : Fin r → V n) (v : V n) :
    (proj b).mulVec v = ∑ i, dotProduct (b i) v • b i := by
  rw [proj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.vecMulVec_mulVec]
  ext j
  exact mul_comm _ _

lemma ON.unit (hb : ON b) (i) : sq (b i) = 1 := by simpa [sq] using hb i i

lemma ON.fixes (hb : ON b) (v : V n) (hv : v ∈ Submodule.span ℝ (Set.range b)) :
    (proj b).mulVec v = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    unfold ON at hb
    simp [proj_mul, hb, ite_smul]
  | zero => simp
  | add u v _ _ hu hv => rw [Matrix.mulVec_add, hu, hv]
  | smul a v _ hv => rw [Matrix.mulVec_smul, hv]

lemma ON.quad_proj (hb : ON b) (v : V n) :
    quad (proj b) v = sq ((proj b).mulVec v) := by
  have hm : (proj b).mulVec v ∈ Submodule.span ℝ (Set.range b) := by
    rw [proj_mul]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have he : v ᵥ* proj b = (proj b).mulVec v := by
    simpa only [proj_symm] using Matrix.vecMul_transpose (proj b) v
  unfold sq quad
  conv => rhs; lhs; rw [← he]
  rw [← Matrix.dotProduct_mulVec, hb.fixes _ hm]

lemma ON.proj_le (hb : ON b) (v : V n) : quad (proj b) v ≤ sq v := by
  have h := sq_nonnegV (v - (proj b).mulVec v)
  unfold sq at h
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm ((proj b).mulVec v) v] at h
  have e := hb.quad_proj v
  unfold quad sq at *
  linarith

lemma ON.feasible (hb : ON b) (hr : r = n-k) (hL : 1 ≤ L)
    (hp : ∀ i, dotProduct (b i) p = 0) : Feasible n k L p (proj b) where
  symm := proj_symm _
  pos v := by rw [hb.quad_proj]; apply sq_nonnegV
  flat := by simp [proj_mul, hp]
  many := by
    refine ⟨Submodule.span ℝ (Set.range b), ?_, fun v hv => ?_⟩
    · simpa [hr] using finrank_span_eq_card hb.indep
    · rw [quad, hb.fixes _ hv]; exact le_rfl
  cap v := (hb.proj_le v).trans (le_mul_of_one_le_left (sq_nonnegV v) hL)

lemma trace_proj (M : Mat n) (b : Fin r → V n) :
    (M * proj b).trace = ∑ i, quad M (b i) := by
  rw [proj, Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]; rfl

lemma Feasible.trace_lb (h : Feasible n k L p A) : ((n-k : ℕ) : ℝ) ≤ A.trace := by
  obtain ⟨W,he,hw⟩ := h.many
  obtain ⟨b,hb,hm⟩ := frame_exists W he.ge
  have hn : ((n-k : ℕ) : ℝ) ≤ (A * proj b).trace := by
    rw [trace_proj]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (1 : ℝ) ≤ quad A (b i) from (hb.unit i) ▸ hw _ (hm i))
  have ht : (1 - proj b).PosSemidef := by
    refine psd (by rw [Matrix.transpose_sub, Matrix.transpose_one, proj_symm]) (fun v => ?_)
    rw [quad, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    exact sub_nonneg.mpr (hb.proj_le v)
  have hu := tr_product ht (psd h.symm h.pos)
  rw [mul_sub, mul_one, Matrix.trace_sub] at hu
  exact hn.trans (sub_nonneg.mp hu)

lemma Feasible.boost (h : Feasible n k 1 p A)
    {C : Mat n} {l : ℕ} (hc : Feasible n l 1 p C)
    {d : ℝ} (hd : 0 ≤ d) : Feasible n k (1+d) p (A + d • C) := by
  have e (v : V n) : quad (A + d • C) v = quad A v + d * quad C v := by
    simp [quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  refine ⟨by simp [h.symm,hc.symm], fun v => ?_, ?_, ?_, fun v => ?_⟩
  · rw [e]; exact add_nonneg (h.pos v) (mul_nonneg hd (hc.pos v))
  · simp [Matrix.add_mulVec, Matrix.smul_mulVec, h.flat,hc.flat]
  · obtain ⟨W,he,hw⟩ := h.many
    refine ⟨W,he,fun v hv => ?_⟩
    rw [e]
    exact (hw v hv).trans (le_add_of_nonneg_right (mul_nonneg hd (hc.pos v)))
  · rw [e, add_mul]
    exact add_le_add (h.cap v) (mul_le_mul_of_nonneg_left (by simpa using hc.cap v) hd)

lemma tangent_frame (p : V n) (W : Submodule ℝ (V n))
    (hr : r + 1 ≤ Module.finrank ℝ W) :
    ∃ b : Fin r → V n, ON b ∧ (∀ i, dotProduct (b i) p = 0) ∧ ∀ i, b i ∈ W := by
  let f : W →ₗ[ℝ] ℝ := {
    toFun := fun x => dotProduct x.val p
    map_add' := fun _ _ => by simp [add_dotProduct]
    map_smul' := fun _ _ => by simp [smul_dotProduct] }
  have h := f.finrank_range_add_finrank_ker
  have hl := f.range.finrank_le
  rw [Module.finrank_self] at hl
  have he : r ≤ Module.finrank ℝ (f.ker.map W.subtype) := by
    rw [Submodule.finrank_map_subtype_eq]
    omega
  obtain ⟨b,hb,hm⟩ := frame_exists _ he
  refine ⟨b,hb,fun i => ?_,fun i => ?_⟩
  · obtain ⟨w,hw,e⟩ := hm i
    rw [← e]
    exact hw
  · obtain ⟨w,_,e⟩ := hm i
    rw [← e]
    exact w.property

def Supported {d : ℕ} (e : Fin d ↪ Fin n) (v : V n) : Prop :=
  ∀ j, j ∉ Set.range e → v j = 0

lemma block_frame {d : ℕ} (p : V n) (e : Fin d ↪ Fin n) (hr : r < d) :
    ∃ b : Fin r → V n, ON b ∧ (∀ i, dotProduct (b i) p = 0) ∧
      ∀ i, Supported e (b i) := by
  let a : Fin d → V n := fun j => axis (e j)
  have ha : ON a := by
    intro i j
    simp [a, dotProduct, axis, Pi.single_apply, eq_comm]
  have hdim := finrank_span_eq_card ha.indep
  rw [Fintype.card_fin] at hdim
  obtain ⟨b,hb,hp,hm⟩ := tangent_frame (r := r) p _ (by exact (Nat.succ_le_of_lt hr).trans hdim.ge)
  refine ⟨b,hb,hp,fun i j hj => ?_⟩
  have aux (v : V n) (hv : v ∈ Submodule.span ℝ (Set.range a)) : v j = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k,rfl⟩ := hv
      have hn : j ≠ e k := fun ht => hj ⟨k,ht.symm⟩
      simp [a, axis, hn]
    | zero => rfl
    | add _ _ _ _ hu hv => simp [hu,hv]
    | smul _ _ _ hv => simp [hv]
  exact aux _ (hm i)

structure RangeOK (n k : ℕ) (L : ℝ) : Prop where
  dims : 0 < k ∧ k < n
  large : 1 ≤ L

lemma RangeOK.witness (h : RangeOK n k L) (p : V n) :
    ∃ A, Feasible n k L p A := by
  have hd : n-k + 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (V n)) := by
    simp [V]
    have := h.dims
    omega
  obtain ⟨b,hb,hp,_⟩ := tangent_frame p _ hd
  exact ⟨_,hb.feasible rfl h.large hp⟩

lemma Feasible.entry (h : Feasible n k L p A) (i : Fin n) : 0 ≤ A i i ∧ A i i ≤ L := by
  have e : quad A (axis i) = A i i := by
    simp [quad,axis,Matrix.mulVec,dotProduct,Pi.single_apply]
  have hs : sq (axis i) = 1 := by simp [sq,axis,dotProduct,Pi.single_apply]
  simpa only [e,hs,mul_one] using And.intro (h.pos (axis i)) (h.cap (axis i))

lemma Feasible.entry_abs (h : Feasible n k L p A) (i j : Fin n) : |A i j| ≤ L := by
  have he (s t : Fin n) : dotProduct (axis s) (A.mulVec (axis t)) = A s t := by
    simp [axis,Matrix.mulVec,dotProduct,Pi.single_apply]
  have es : A j i = A i j := by change A.transpose i j = _; rw [h.symm]
  have h₁ := h.pos (axis i + axis j)
  have h₂ := h.pos (axis i - axis j)
  simp only [quad, Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,he,es] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [(h.entry i).2,(h.entry j).2]

def cost (M A : Mat n) : ℝ := -(1/2 : ℝ) * (M * A).trace

lemma cost_bound (h : Feasible n k L p A) {b : ℝ} (hm : ∀ i j, |M i j| ≤ b) :
    |cost M A| ≤ ((n : ℝ)*n*L/2)*b := by
  have ht : |(M*A).trace| ≤ ∑ _ : Fin n, ∑ _ : Fin n, b*L := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_mul (hm i j) (h.entry_abs j i) (abs_nonneg _) ((abs_nonneg _).trans (hm i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [cost,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith

lemma entryBound (M : Mat n) :
    ∃ b : ℝ, ∀ i j, |M i j| ≤ b := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun u : Fin n × Fin n => |M u.1 u.2|)).bddAbove
  exact ⟨b,fun i j => hb ⟨(i,j),rfl⟩⟩

def Costs (n k : ℕ) (L : ℝ) (p : V n) (M : Mat n) :=
  {z : ℝ | ∃ A, Feasible n k L p A ∧ z = cost M A}

lemma F_eq (n k : ℕ) (L : ℝ) (p : V n) (M : Mat n) :
    pdeF n k L p M = sInf (Costs n k L p M) := by
  unfold pdeF
  congr 1
  ext t
  constructor
  · rintro ⟨A,hs,hp,hf,hm,hc,rfl⟩
    exact ⟨A,⟨hs,hp,hf,hm,hc⟩,rfl⟩
  · rintro ⟨A,ha,rfl⟩
    exact ⟨A,ha.symm,ha.pos,ha.flat,ha.many,ha.cap,rfl⟩

lemma F_le (h : Feasible n k L p A) (M : Mat n) :
    pdeF n k L p M ≤ cost M A := by
  rw [F_eq]
  refine csInf_le ?_ ⟨A,h,rfl⟩
  obtain ⟨b,hb⟩ := entryBound M
  refine ⟨-(((n : ℝ)*n*L/2)*b), ?_⟩
  rintro _ ⟨C,hc,rfl⟩
  exact (abs_le.mp (cost_bound hc hb)).1

lemma le_F (hk : RangeOK n k L) {b : ℝ}
    (h : ∀ A, Feasible n k L p A → b ≤ cost M A) : b ≤ pdeF n k L p M := by
  rw [F_eq]
  obtain ⟨A,ha⟩ := hk.witness p
  refine le_csInf ⟨cost M A,A,ha,rfl⟩ ?_
  rintro _ ⟨A,hA,rfl⟩
  exact h _ hA

lemma cost_anti {N : Mat n} (h : Feasible n k L p A) (hs : M.transpose = M)
    (ht : N.transpose = N) (hh : ∀ v, quad N v ≤ quad M v) :
    cost M A ≤ cost N A := by
  have hd : (M-N).PosSemidef := by
    refine psd (by rw [Matrix.transpose_sub,hs,ht]) (fun v => ?_)
    rw [quad, Matrix.sub_mulVec,dotProduct_sub]
    exact sub_nonneg.mpr (hh v)
  have hu := tr_product (psd h.symm h.pos) hd
  rw [sub_mul, Matrix.trace_sub] at hu
  unfold cost
  linarith

lemma F_anti (hk : RangeOK n k L) {N : Mat n} (hs : M.transpose = M)
    (ht : N.transpose = N) (hh : ∀ v, quad N v ≤ quad M v) :
    pdeF n k L p M ≤ pdeF n k L p N :=
  le_F hk fun _ h => (F_le h M).trans (cost_anti h hs ht hh)

/-! The semicontinuous envelopes. We only need open strict inequalities. -/

def Close (p : V n) (M : Mat n) (q : V n) (N : Mat n) (d : ℝ) : Prop :=
  (∀ i, |q i - p i| < d) ∧ ∀ i j, |N i j - M i j| < d

def samples (n k : ℕ) (L : ℝ) (p : V n) (M : Mat n) (d : ℝ) :=
  {z : ℝ | ∃ q N, N.transpose = N ∧ Close p M q N d ∧ z = pdeF n k L q N}

lemma FL_eq (n k : ℕ) (L : ℝ) (p : V n) (M : Mat n) :
    pdeFLower n k L p M =
      sSup {v : ℝ | ∃ d > (0 : ℝ), v = sInf (samples n k L p M d)} := by
  simp only [pdeFLower,samples,Close,and_assoc]

lemma FU_eq (n k : ℕ) (L : ℝ) (p : V n) (M : Mat n) :
    pdeFUpper n k L p M =
      sInf {v : ℝ | ∃ d > (0 : ℝ), v = sSup (samples n k L p M d)} := by
  simp only [pdeFUpper,samples,Close,and_assoc]

lemma center_sample {d : ℝ} (hs : M.transpose = M) (hd : 0 < d) :
    pdeF n k L p M ∈ samples n k L p M d :=
  ⟨p,M,hs,by simp [Close,hd],rfl⟩

lemma sample_bounds (hk : RangeOK n k L) (p : V n) (M : Mat n) (d : ℝ) :
    BddBelow (samples n k L p M d) ∧ BddAbove (samples n k L p M d) := by
  obtain ⟨b,hb⟩ := entryBound M
  let B : ℝ := ((n : ℝ)*n*L/2)*(b+d)
  have aux (z : ℝ) (hz : z ∈ samples n k L p M d) : -B ≤ z ∧ z ≤ B := by
    obtain ⟨q,N,_,hc,rfl⟩ := hz
    have ht (i j) : |N i j| ≤ b+d := by
      have ha := abs_add_le (N i j - M i j) (M i j)
      rw [sub_add_cancel] at ha
      exact ha.trans (by linarith [(hc.2 i j),hb i j])
    obtain ⟨A,ha⟩ := hk.witness q
    exact ⟨le_F hk fun _ h => (abs_le.mp (cost_bound h ht)).1,
      (F_le ha _).trans (abs_le.mp (cost_bound ha ht)).2⟩
  exact ⟨⟨-B, fun z hz => (aux z hz).1⟩,⟨B,fun z hz => (aux z hz).2⟩⟩

lemma lower_le_F (hk : RangeOK n k L) (p : V n) (hs : M.transpose = M) :
    pdeFLower n k L p M ≤ pdeF n k L p M := by
  rw [FL_eq]
  refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact csInf_le (sample_bounds hk p M d).1 (center_sample hs hd)

lemma sample_lower (hk : RangeOK n k L) (p : V n) (hs : M.transpose = M)
    {d : ℝ} (hd : 0 < d) : sInf (samples n k L p M d) ≤ pdeFLower n k L p M := by
  rw [FL_eq]
  refine le_csSup ⟨pdeF n k L p M, ?_⟩ ⟨d,hd,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact csInf_le (sample_bounds hk p M e).1 (center_sample hs he)

lemma close_near (p : V n) (M : Mat n) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ w : V n × Mat n in 𝓝 (p,M), Close p M w.1 w.2 d := by
  simp only [Close, eventually_and, eventually_all]
  constructor
  · intro i
    exact (show Continuous (fun w : V n × Mat n => |w.1 i - p i|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  · intro i j
    have h : Continuous (fun w : V n × Mat n => w.2 i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (h.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds (by simpa))

lemma lower_near (hk : RangeOK n k L)
    (h : 1 < pdeFLower n k L p M) :
    ∀ᶠ w : V n × Mat n in 𝓝 (p,M),
      w.2.transpose = w.2 → 1 < pdeFLower n k L w.1 w.2 := by
  rw [FL_eq] at h
  obtain ⟨_,⟨d,hd,rfl⟩,hh⟩ := exists_lt_of_lt_csSup (by exact ⟨_,1,one_pos,rfl⟩) h
  filter_upwards [close_near p M (half_pos hd)] with w hw ht
  refine lt_of_lt_of_le hh (le_trans ?_ (sample_lower hk w.1 ht (half_pos hd)))
  refine le_csInf ⟨_,center_sample ht (half_pos hd)⟩ ?_
  rintro _ ⟨q,N,hN,hc,rfl⟩
  have aux {a b c : ℝ} (h₁ : |a-b| < d/2) (h₂ : |b-c| < d/2) : |a-c| < d :=
    lt_of_le_of_lt (abs_sub_le a b c) (by linarith)
  exact csInf_le (sample_bounds hk p M d).1 ⟨q,N,hN,
    ⟨fun i => aux (hc.1 i) (hw.1 i),fun i j => aux (hc.2 i j) (hw.2 i j)⟩,rfl⟩

lemma upper_near (hk : RangeOK n k L) (h : pdeFUpper n k L p M < 1) :
    ∀ᶠ w : V n × Mat n in 𝓝 (p,M),
      w.2.transpose = w.2 → pdeF n k L w.1 w.2 < 1 := by
  rw [FU_eq] at h
  obtain ⟨_,⟨d,hd,rfl⟩,hh⟩ := exists_lt_of_csInf_lt (by exact ⟨_,1,one_pos,rfl⟩) h
  filter_upwards [close_near p M hd] with w hw ht
  exact lt_of_le_of_lt (le_csSup (sample_bounds hk p M d).2 ⟨w.1,w.2,ht,hw,rfl⟩) hh

-- Strict uniform separation of all costs survives the lower envelope.
lemma lower_strict (hk : RangeOK n k L) (p : V n) (hs : M.transpose = M)
    {c : ℝ} (hc : 1 < c)
    (h : ∀ (q : V n) (A : Mat n), Feasible n k L q A → c ≤ cost M A) :
    1 < pdeFLower n k L p M := by
  let R := ((n : ℝ)*n*L/2)
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hk.large
  have hn : 0 < n := hk.dims.1.trans hk.dims.2
  have hr : 0 < R := by unfold R; positivity
  let d := (c-1)/2/R
  have hd : 0 < d := div_pos (half_pos (sub_pos.mpr hc)) hr
  have hd' : R*d = (c-1)/2 := mul_div_cancel₀ _ hr.ne'
  refine lt_of_lt_of_le (show 1 < c-R*d by linarith) (le_trans ?_ (sample_lower hk p hs hd))
  refine le_csInf ⟨_,center_sample hs hd⟩ ?_
  rintro _ ⟨q,N,_,hh,rfl⟩
  refine le_F hk (fun A ha => ?_)
  have hB : cost (N-M) A ≥ -(R*d) :=
    (abs_le.mp (cost_bound (M := N-M) ha (b := d) (fun i j => (hh.2 i j).le))).1
  have e : cost (N-M) A = cost N A - cost M A := by
    rw [cost,sub_mul,Matrix.trace_sub,mul_sub]; rfl
  linarith [h q A ha]

lemma diagonal_cost (d : V n) (A : Mat n) :
    cost (Matrix.diagonal (fun i => 2*d i)) A = - ∑ i, d i * A i i := by
  simp only [cost, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma quad_diagonal (d v : V n) :
    quad (Matrix.diagonal (fun i => 2*d i)) v = ∑ i, 2*d i * (v i)^2 := by
  simp only [quad, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end CapHorizon

/-! ## The maximal subsolution -/

namespace CapHorizon
open Filter Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
open scoped Topology BigOperators
noncomputable section
variable {n k : ℕ}

variable {K : Set (V n)} {L : ℝ} {x : V n} {d : ℝ}
  {u φ ψ : V n → ℝ}

structure Sub (n k : ℕ) (L : ℝ) (K : Set (V n)) (u : V n → ℝ) : Prop where
  pos : ∀ x ∈ K, 0 ≤ u x
  usc : UpperSemicontinuousOn u K
  test : ∀ x ∈ K, (x ∈ interior K ∨ 0 < u x) →
    ∀ φ : V n → ℝ, ContDiff ℝ 2 φ → (∀ y ∈ K, u y - φ y ≤ u x - φ x) →
      pdeFLower n k L (grad φ x) (hess φ x) ≤ 1

lemma sub_max (hc : IsCompact K) (hne : K.Nonempty) (hu : UpperSemicontinuousOn u K)
    (hf : Continuous φ) : ∃ x ∈ K, ∀ y ∈ K, u y - φ y ≤ u x - φ x := by
  obtain ⟨x,hx,h⟩ := (hu.add (hf.neg.continuousOn.upperSemicontinuousOn)).exists_isMaxOn hne hc
  exact ⟨x,hx,fun y hy => by simpa [sub_eq_add_neg] using (show u y + (-φ) y ≤ u x + (-φ) x from h hy)⟩

lemma Sub.compare (h : Sub n k L K u) (hc : IsCompact K) (hf : ContDiff ℝ 2 φ)
    (hpos : ∀ y ∈ K, 0 ≤ φ y)
    (hb : ∀ y ∈ K, 1 < pdeFLower n k L (grad φ y) (hess φ y))
    (hx : x ∈ K) : u x ≤ φ x := by
  by_contra! hn
  obtain ⟨y,hy,hm⟩ := sub_max hc ⟨x,hx⟩ h.usc hf.continuous
  have hp : 0 < u y := by linarith [hpos y hy,hm x hx]
  exact (hb y hy).not_ge (h.test y hy (Or.inr hp) φ hf hm)

lemma global_bound (hk : RangeOK n k L) (hc : IsCompact K) :
    ∃ B : ℝ, ∀ u, Sub n k L K u → ∀ x ∈ K, u x ≤ B := by
  obtain ⟨b,hb⟩ := (hc.image sq_cont).bddAbove
  let f := parab (2*b) (fun _ : Fin n => -2) 0
  have he (y : V n) : f y = 2*b - 2*sq y := by
    simp [f,parab,sq_sum,Finset.mul_sum,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hn (y : V n) (hy : y ∈ K) : 0 ≤ f y := by
    rw [he]
    linarith [show sq y ≤ b from hb ⟨y,hy,rfl⟩]
  have ht (y : V n) (_ : y ∈ K) : 1 < pdeFLower n k L (grad f y) (hess f y) := by
    refine lower_strict hk _ (hess_symm (parab_C _ _ _) _) (c := 2) (by norm_num) ?_
    intro p A hA
    rw [parab_hess,diagonal_cost,← Finset.mul_sum]
    have h₁ : (1 : ℝ) ≤ (↑(n-k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk.dims.2
    have h₂ : (↑(n-k : ℕ) : ℝ) ≤ ∑ i, A i i := hA.trace_lb
    linarith
  refine ⟨2*b,fun v hv y hy => ?_⟩
  have hcmp := hv.compare hc (parab_C _ _ _) hn ht hy
  change v y ≤ f y at hcmp
  rw [he] at hcmp
  linarith [sq_nonnegV y]

def around (n k : ℕ) (L : ℝ) (K : Set (V n)) (x : V n) (d : ℝ) :=
  {a : ℝ | ∃ (u : V n → ℝ), Sub n k L K u ∧ ∃ y ∈ K, dist y x < d ∧ a = u y}

def perron (n k : ℕ) (L : ℝ) (K : Set (V n)) (x : V n) :=
  sInf {v : ℝ | ∃ d > (0 : ℝ), v = sSup (around n k L K x d)}

lemma around_bdd (hk : RangeOK n k L) (hc : IsCompact K) (x : V n) (d : ℝ) :
    BddAbove (around n k L K x d) := by
  obtain ⟨B,hB⟩ := global_bound hk hc
  refine ⟨B, ?_⟩
  rintro _ ⟨v,hv,y,hy,_,rfl⟩
  exact hB v hv y hy

lemma Sub.le_perron (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K)
    (hx : x ∈ K) : u x ≤ perron n k L K x := by
  unfold perron
  refine le_csInf ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact le_csSup (around_bdd hk hc _ _) ⟨u,h,x,hx,by simpa,rfl⟩

lemma perron_le (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K)
    (hx : x ∈ K) (hd : 0 < d) :
    perron n k L K x ≤ sSup (around n k L K x d) := by
  unfold perron
  refine csInf_le ⟨u x,?_⟩ ⟨d,hd,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact le_csSup (around_bdd hk hc _ _) ⟨u,h,x,hx,by simpa,rfl⟩

lemma perron_usc (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K) :
    UpperSemicontinuousOn (perron n k L K) K := by
  intro x hx t ht
  unfold perron at ht
  obtain ⟨_,⟨d,hd,rfl⟩,hd'⟩ := exists_lt_of_csInf_lt (by exact ⟨_,1,one_pos,rfl⟩) ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hd)),
    self_mem_nhdsWithin] with y hdy hy
  apply lt_of_le_of_lt (perron_le h hk hc hy (half_pos hd)) (lt_of_le_of_lt _ hd')
  refine csSup_le ⟨_,u,h,y,hy,by simpa using half_pos hd,rfl⟩ ?_
  rintro _ ⟨f,hf,z,hz,hdz,rfl⟩
  apply le_csSup (around_bdd hk hc _ _)
  exact ⟨f,hf,z,hz,by linarith [dist_triangle z y x,Metric.mem_ball.mp hdy],rfl⟩

lemma sq_small {x y : V n} (hd : 0 < d) (h : sq (y-x) < d^2) :
    dist y x < d := by
  rw [dist_pi_lt_iff hd]
  intro i
  have ht := (coord_le_sq (y-x) i).trans_lt h
  rw [Real.dist_eq,abs_lt]
  simp only [Pi.sub_apply] at ht
  constructor <;> nlinarith

lemma perron_approx (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K)
    (hx : x ∈ K) (hf : Continuous φ) {t : ℝ} (ht : t < perron n k L K x - φ x) :
    ∃ (v : V n → ℝ), Sub n k L K v ∧ ∃ y ∈ K, t < v y - φ y := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show t + φ x < perron n k L K x by linarith)
  have hn : ∀ᶠ y in 𝓝 x, t + φ y < b :=
    (continuous_const.add hf).continuousAt.eventually (gt_mem_nhds hb)
  obtain ⟨d,hd,hf'⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨_,⟨v,hv,y,hy,hd',rfl⟩,hu⟩ := exists_lt_of_lt_csSup
    (by exact ⟨_,u,h,x,hx,by simpa,rfl⟩) (hb'.trans_le (perron_le h hk hc hx hd))
  exact ⟨v,hv,y,hy,by linarith [hf' hd']⟩

-- Perturb the upper test to localize a maximum for an approximating subsolution.
lemma perron_sub (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K) :
    Sub n k L K (perron n k L K) := by
  refine ⟨fun x hx => (h.pos x hx).trans (h.le_perron hk hc hx), perron_usc h hk hc, ?_⟩
  intro x hx ha φ hφ hm
  by_contra! hn
  let P := perron n k L K
  obtain ⟨a,ham,hj⟩ := bend_choose hφ x
    (P := fun p M => M.transpose = M → 1 < pdeFLower n k L p M)
    (lower_near hk hn)
  let f := bend φ x a 0
  have hf : ContDiff ℝ 2 f := bend_C hφ _ _ _
  have he : f x = φ x := by simp [f,bend_eq,sq]
  have hnear : ∀ᶠ y in 𝓝 x, 1 < pdeFLower n k L (grad f y) (hess f y) := by
    filter_upwards [hj] with y hy
    exact (hy 0).1 (hess_symm hf y)
  have hgap : ∃ s : ℝ, 0 < s ∧ ∀ᶠ y in 𝓝 x,
      y ∈ interior K ∨ s < P x - f x + f y := by
    rcases ha with ha|ha
    · exact ⟨1,one_pos,(isOpen_interior.eventually_mem ha).mono fun _ hy => Or.inl hy⟩
    · change 0 < P x at ha
      refine ⟨P x/2,half_pos ha,?_⟩
      have ht : P x/2 < P x - f x + f x := by linarith
      exact ((continuous_const.add hf.continuous).continuousAt.eventually
        (lt_mem_nhds ht)).mono fun _ hy => Or.inr hy
  obtain ⟨s,hs,hop⟩ := hgap
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (hnear.and hop)
  let t := min s (a*d^2)
  have ht : 0 < t := lt_min hs (by positivity)
  obtain ⟨v,hv,y,hy,hty⟩ := perron_approx h hk hc hx hf.continuous
    (show P x - f x - t < P x - f x by linarith)
  obtain ⟨z,hz,hz'⟩ := sub_max hc ⟨x,hx⟩ hv.usc hf.continuous
  have hzv : P x - f x - t < v z - f z := hty.trans_le (hz' y hy)
  have hdist : dist z x < d := by
    have ht' : t ≤ a*d^2 := min_le_right _ _
    have hh : v z ≤ P z := hv.le_perron hk hc hz
    have hfz : f z = φ z + (0 + a * sq (z-x)) := bend_eq _ _ _ _ _
    have hmz : P z - φ z ≤ P x - φ x := hm z hz
    apply sq_small hd
    apply lt_of_mul_lt_mul_left _ ham.le
    linarith
  obtain ⟨hhigh,hwhere⟩ := hd' hdist
  apply hhigh.not_ge (hv.test z hz ?_ f hf hz')
  exact hwhere.imp_right fun hh => by linarith [show t ≤ s from min_le_left _ _]

def nearValues (K : Set (V n)) (u : V n → ℝ) (x : V n) (d : ℝ) : Set ℝ :=
  {r | ∃ y ∈ K, (∀ i, |y i - x i| < d) ∧ r = u y}

lemma val_center (u : V n → ℝ) (hx : x ∈ K) (hd : 0 < d) :
    u x ∈ nearValues K u x d := ⟨x,hx,by simp [hd],rfl⟩

lemma val_close {y : V n} (hd : 0 < d) (h : ∀ i, |y i - x i| < d) :
    dist y x < d := by
  simpa [dist_pi_lt_iff hd, Real.dist_eq] using h

lemma Sub.val_below (h : Sub n k L K u) (x : V n) (d : ℝ) : BddBelow (nearValues K u x d) := by
  refine ⟨0,?_⟩
  rintro _ ⟨y,hy,_,rfl⟩
  exact h.pos y hy

lemma Sub.val_above (h : Sub n k L K u) (hc : IsCompact K) (hx : x ∈ K) (d : ℝ) :
    BddAbove (nearValues K u x d) := by
  obtain ⟨m,hm,hmax⟩ := h.usc.exists_isMaxOn ⟨x,hx⟩ hc
  refine ⟨u m,?_⟩
  rintro _ ⟨y,hy,_,rfl⟩
  exact hmax hy

lemma Sub.upper (h : Sub n k L K u) (hc : IsCompact K) (hx : x ∈ K) :
    uUpper K u x = u x := by
  change sInf {v | ∃ d > (0 : ℝ), v = sSup (nearValues K u x d)} = u x
  have hlow : ∀ z ∈ {v | ∃ d > (0 : ℝ), v = sSup (nearValues K u x d)}, u x ≤ z := by
    rintro _ ⟨d,hd,rfl⟩
    exact le_csSup (h.val_above hc hx d) (val_center u hx hd)
  refine le_antisymm ?_ (le_csInf ⟨_,1,one_pos,rfl⟩ hlow)
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := exists_between hn
  have hn' : ∀ᶠ y in 𝓝[K] x, u y < b := h.usc x hx _ hb
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hn')
  apply hb'.not_ge
  refine (csInf_le ⟨u x,hlow⟩ ⟨d,hd,rfl⟩).trans (csSup_le ⟨_,val_center u hx hd⟩ ?_)
  rintro _ ⟨y,hy,hdy,rfl⟩
  exact (ht (val_close hd hdy) hy).le

lemma Sub.lower (h : Sub n k L K u) (hx : x ∈ K) : uLower K u x ≤ u x := by
  change sSup {v | ∃ d > (0 : ℝ), v = sInf (nearValues K u x d)} ≤ u x
  refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact csInf_le (h.val_below x d) (val_center u hx hd)

lemma Sub.le_lower (h : Sub n k L K u) (hx : x ∈ K) (hφ : Continuous φ)
    (hm : ∀ y ∈ K, φ y ≤ u y) : φ x ≤ uLower K u x := by
  change φ x ≤ sSup {v | ∃ d > (0 : ℝ), v = sInf (nearValues K u x d)}
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := exists_between hn
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ y in 𝓝 x, b < φ y from hφ.continuousAt.eventually (lt_mem_nhds hb'))
  apply hb.not_ge
  refine le_trans ?_ (le_csSup ⟨u x,?_⟩ ⟨d,hd,rfl⟩)
  · refine le_csInf ⟨_,val_center u hx hd⟩ ?_
    rintro _ ⟨y,hy,hdy,rfl⟩
    exact (ht (val_close hd hdy)).le.trans (hm y hy)
  · rintro _ ⟨e,he,rfl⟩
    exact csInf_le (h.val_below x e) (val_center u hx he)

lemma Sub.raise (h : Sub n k L K u) (hk : RangeOK n k L) (hf : ContDiff ℝ 2 φ)
    (hbar : ∀ y ∈ K, u y < φ y →
      y ∈ interior K ∧ pdeF n k L (grad φ y) (hess φ y) ≤ 1) :
    Sub n k L K (fun y => max (u y) (φ y)) := by
  refine ⟨fun y hy => (h.pos y hy).trans (le_max_left _ _),
    h.usc.sup hf.continuous.continuousOn.upperSemicontinuousOn, ?_⟩
  intro y hy ho ψ hg hm
  rcases le_or_gt (φ y) (u y) with h₁|h₁
  · rw [max_eq_left h₁] at ho
    refine h.test y hy ho ψ hg fun z hz => ?_
    have ht := hm z hz
    rw [max_eq_left h₁] at ht
    exact (sub_le_sub (le_max_left (u z) (φ z)) le_rfl).trans ht
  · obtain ⟨hi,hsmall⟩ := hbar y hy h₁
    have ht : ∀ᶠ z in 𝓝 y, ψ y - φ y ≤ ψ z - φ z := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz
      have hm' := hm z hz
      rw [max_eq_right h₁.le] at hm'
      linarith [le_max_right (u z) (φ z)]
    obtain ⟨he,hq⟩ := contact_at hg hf ht
    refine (lower_le_F hk _ (hess_symm hg y)).trans ?_
    rw [he]
    exact (F_anti hk (hess_symm hg y) (hess_symm hf y) hq).trans hsmall

/-- A failure of the supersolution test would let us increase the maximal subsolution. -/
lemma perron_super (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K)
    (hx : x ∈ K) (hi : x ∈ interior K)
    (hφ : ContDiff ℝ 2 φ) (hm : ∀ y ∈ K,
      uLower K (perron n k L K) x - φ x ≤ uLower K (perron n k L K) y - φ y) :
    1 ≤ pdeFUpper n k L (grad φ x) (hess φ x) := by
  by_contra! hn
  let P := perron n k L K
  have hP : Sub n k L K P := perron_sub h hk hc
  obtain ⟨a,ha,hj⟩ := bend_choose hφ x
    (P := fun p M => M.transpose = M → pdeF n k L p M < 1) (upper_near hk hn)
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp
    (hj.and (isOpen_interior.eventually_mem hi))
  let c := uLower K P x - φ x + a*d^2
  let f := bend φ x (-a) c
  have hf : ContDiff ℝ 2 f := bend_C hφ _ _ _
  have hmax : Sub n k L K (fun z => max (P z) (f z)) := by
    refine hP.raise hk hf (fun y hy hlt => ?_)
    have hdist : dist y x < d := by
      have hv := hP.lower hy
      have hm' : uLower K P x - φ x ≤ uLower K P y - φ y := hm y hy
      rw [show f y = φ y + (c + -a * sq (y-x)) from bend_eq _ _ _ _ _] at hlt
      unfold c at hlt
      apply sq_small hd
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith
    obtain ⟨hp,hin⟩ := ht hdist
    exact ⟨hin,((hp c).2 (hess_symm hf y)).le⟩
  have hl : f x ≤ uLower K P x :=
    hP.le_lower hx hf.continuous fun y hy =>
      (le_max_right _ _).trans (hmax.le_perron hk hc hy)
  have he : f x = uLower K P x + a*d^2 := by
    rw [show f x = _ from bend_eq φ x (-a) c x]
    simp [c,sq]
    ring
  linarith [show 0 < a*d^2 by positivity]

theorem perron_solution (h : Sub n k L K u) (hk : RangeOK n k L) (hc : IsCompact K) :
    IsViscSol n k L K (perron n k L K) := by
  have hP := perron_sub h hk hc
  obtain ⟨B,hB⟩ := global_bound hk hc
  refine ⟨⟨B,fun x hx => ?_⟩,fun _ hx => hP.upper hc hx,?_,?_⟩
  · rw [abs_of_nonneg (hP.pos x hx)]
    exact hB _ hP x hx
  · intro x hx ha φ hφ hm
    rw [hP.upper hc hx] at ha
    refine hP.test x hx (ha.imp_right And.right) φ hφ (fun y hy => ?_)
    simpa only [hP.upper hc hx, hP.upper hc hy] using hm y hy
  · intro x hx ha φ hφ hm
    rcases ha with hi|hi
    · exact perron_super h hk hc hx hi hφ hm
    · exact False.elim (hi.2.not_ge
        (hP.le_lower hx (φ := fun _ => 0) continuous_const hP.pos))

end
end CapHorizon

/-! ## The convex example -/

namespace CapHorizon
open Filter Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
open scoped Topology BigOperators
noncomputable section
variable {n k : ℕ}

abbrev Layout (n : ℕ) := (Fin 2 ⊕ Fin 4 × Fin 11) ≃ Fin n
variable (e : Layout n)

def plane : Fin 2 ↪ Fin n where
  toFun i := e (.inl i)
  inj' := fun _ _ h => Sum.inl.inj (e.injective h)

def block (i : Fin 4) : Fin 11 ↪ Fin n where
  toFun j := e (.inr (i,j))
  inj' := fun _ _ h => (Prod.mk.inj (Sum.inr.inj (e.injective h))).2

def q (x : V n) : V 2 := x ∘ plane e
def part (i : Fin 4) (x : V n) : V 11 := x ∘ block e i
def D (x : V n) : ℝ := ∑ i, sq (part e i x)
def H (x : V n) : ℝ := 4 + sq (q e x)/50 - D e x

lemma split_sum (f : Fin n → ℝ) :
    ∑ i, f i = ∑ j, f (plane e j) + ∑ i, ∑ j, f (block e i j) := by
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

lemma sq_split (x : V n) : sq x = sq (q e x) + D e x := by
  simp only [sq_sum,D]
  exact split_sum e (fun i => (x i)^2)

lemma D_nonneg (x : V n) : 0 ≤ D e x :=
  Finset.sum_nonneg fun _ _ => sq_nonnegV _

lemma part_le_D (x : V n) (i : Fin 4) : sq (part e i x) ≤ D e x :=
  Finset.single_le_sum (f := fun j => sq (part e j x)) (fun _ _ => sq_nonnegV _)
    (Finset.mem_univ i)

def rad (x : V n) : V 4 :=
  ![1 + q e x 0 / 10, 1 - q e x 0 / 10, 1 + q e x 1 / 10, 1 - q e x 1 / 10]

lemma rad_sq (x : V n) : sq (rad e x) = 4 + sq (q e x)/50 := by
  simp [sq_sum,rad,Fin.sum_univ_succ]
  ring

def disk (i : Fin 4) (x : V n) : EuclideanSpace ℝ (Fin 11) :=
  WithLp.toLp 2 (part e i x)

lemma disk_sq (i : Fin 4) (x : V n) : ‖disk e i x‖^2 = sq (part e i x) := by
  rw [EuclideanSpace.real_norm_sq_eq, sq_sum]
  rfl

lemma disk_cont (i : Fin 4) : Continuous (disk e i) := by
  unfold disk part
  fun_prop

lemma rad_cont (i : Fin 4) : Continuous (fun x => rad e x i) := by
  fin_cases i <;> simp [rad,q] <;> fun_prop

def body := {x : V n | ∀ i, ‖disk e i x‖ ≤ rad e x i}

lemma body_closed : IsClosed (body e) := by
  rw [body, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (disk_cont e i).norm (rad_cont e i)

lemma body_interior (x : V n) (h : ∀ i, ‖disk e i x‖ < rad e x i) :
    x ∈ interior (body e) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  change ∀ᶠ y in 𝓝 x, ∀ i, ‖disk e i y‖ ≤ rad e y i
  rw [eventually_all]
  intro i
  exact (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, ‖disk e i y‖ < rad e y i from
    (isOpen_lt (disk_cont e i).norm (rad_cont e i)).eventually_mem (h i)) fun _ hh => hh.le)

lemma disk_zero (i : Fin 4) : disk e i 0 = 0 := by
  ext j; rfl

lemma origin : 0 ∈ interior (body e) := by
  apply body_interior
  intro i
  rw [disk_zero,norm_zero]
  fin_cases i <;> norm_num [rad,q]

lemma rad_affine (x y : V n) (a b : ℝ) (he : a+b = 1) (i : Fin 4) :
    rad e (a • x + b • y) i = a * rad e x i + b * rad e y i := by
  fin_cases i <;> simp [rad,q] <;> linarith

lemma body_convex : Convex ℝ (body e) := by
  intro x hx y hy a b ha hb hab i
  have he : disk e i (a • x + b • y) = a • disk e i x + b • disk e i y := by
    ext; rfl
  rw [he,rad_affine e x y a b hab]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)

lemma H_sum (x : V n) :
    H e x = ∑ i, ((rad e x i)^2 - ‖disk e i x‖^2) := by
  rw [H, ← rad_sq, sq_sum (rad e x), Finset.sum_sub_distrib]
  simp only [disk_sq,D]

lemma H_nonneg {x : V n} (hx : x ∈ body e) : 0 ≤ H e x := by
  rw [H_sum]
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hx i) _)

lemma H_slack {x : V n} (hx : x ∈ body e) (hh : 0 < H e x) :
    ∃ i, ‖disk e i x‖ < rad e x i := by
  by_contra! hn
  rw [H_sum,Finset.sum_eq_zero (fun i _ => by rw [le_antisymm (hx i) (hn i),sub_self])] at hh
  exact (lt_irrefl _ hh)

lemma body_compact : IsCompact (body e) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨body_closed e, isBounded_iff_forall_norm_le.mpr ⟨20, fun x hx => ?_⟩⟩
  have h (i : Fin 4) : 0 ≤ rad e x i := (norm_nonneg _).trans (hx i)
  have hs : (q e x 0)^2 ≤ 100 := by
    have h0 : 0 ≤ 1 + q e x 0 / 10 := h 0
    have h1 : 0 ≤ 1 - q e x 0 / 10 := h 1
    nlinarith
  have ht : (q e x 1)^2 ≤ 100 := by
    have h0 : 0 ≤ 1 + q e x 1 / 10 := h 2
    have h1 : 0 ≤ 1 - q e x 1 / 10 := h 3
    nlinarith
  have hq : sq (q e x) ≤ 200 := by
    rw [sq_sum,Fin.sum_univ_two]; linarith
  have hd := H_nonneg e hx
  unfold H at hd
  have he := sq_split e x
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [coord_le_sq x i]

def weights (a b : ℝ) : V n := fun j => Sum.elim (fun _ => a) (fun _ => b) (e.symm j)

lemma weights_plane (a b : ℝ) (j : Fin 2) : weights e a b (plane e j) = a := by
  change Sum.elim (fun _ => a) (fun _ => b) (e.symm (e (.inl j))) = _
  rw [Equiv.symm_apply_apply]; rfl

lemma weights_block (a b : ℝ) (i : Fin 4) (j : Fin 11) :
    weights e a b (block e i j) = b := by
  change Sum.elim (fun _ => a) (fun _ => b) (e.symm (e (.inr (i,j)))) = _
  rw [Equiv.symm_apply_apply]; rfl

lemma weights_sum (a b : ℝ) (v : V n) :
    ∑ i, weights e a b i * (v i)^2 = a * sq (q e v) + b * D e v := by
  rw [split_sum e]
  simp only [q,D,part,sq_sum,weights_plane,weights_block,Finset.mul_sum,Function.comp_apply]

lemma H_parab (a : ℝ) : (fun x => a*H e x) =
    parab (4*a) (weights e (a/50) (-a)) 0 := by
  ext x
  simp only [parab,Pi.zero_apply,sub_zero,weights_sum,H]
  ring

lemma H_C (a : ℝ) : ContDiff ℝ 2 (fun x => a*H e x) := by
  rw [H_parab]
  exact parab_C _ _ _

lemma H_hess (a : ℝ) (x : V n) :
    hess (fun y => a*H e y) x = Matrix.diagonal (fun i => 2*weights e (a/50) (-a) i) := by
  rw [H_parab,parab_hess]

lemma plane_block_disj (i : Fin 4) (j : Fin 2) :
    plane e j ∉ Set.range (block e i) := by
  rintro ⟨k,h⟩
  exact Sum.inr_ne_inl (e.injective h)

lemma off_block {i i' : Fin 4} (h : i' ≠ i) (j : Fin 11) :
    block e i' j ∉ Set.range (block e i) := by
  rintro ⟨k,hk⟩
  exact h (Prod.mk.inj (Sum.inr.inj (e.injective hk))).1.symm

lemma no_plane {v : V n} {i : Fin 4} (h : Supported (block e i) v) :
    q e v = 0 := funext fun j => h _ (plane_block_disj e i j)

lemma plane_only {v : V n} (h : Supported (plane e) v) : D e v = 0 := by
  have hz (i : Fin 4) : part e i v = 0 := by
    ext j
    exact h (block e i j) (by
      rintro ⟨k,hk⟩
      exact Sum.inl_ne_inr (e.injective hk))
  simp [D,hz,sq]

lemma stay_in_block {x : V n} {i : Fin 4} (hx : x ∈ body e)
    (ha : x ∈ interior (body e) ∨ ‖disk e i x‖ < rad e x i)
    (v : V n) (hv : Supported (block e i) v) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ body e := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  rcases ha with ha|ha
  · exact ht (mem_interior_iff_mem_nhds.mp ha)
  · have hh := (isOpen_lt (disk_cont e i).norm (rad_cont e i)).eventually_mem ha
    filter_upwards [ht.eventually hh] with t h k
    by_cases hie : k = i
    · subst k; exact le_of_lt h
    have hq : q e (x + t • v) = q e x := by
      ext j
      simp [q,hv _ (plane_block_disj e i j)]
    have hr : rad e (x + t • v) = rad e x := by unfold rad; rw [hq]
    have he : disk e k (x + t • v) = disk e k x := by
      ext j
      change (x + t • v) (block e k j) = x (block e k j)
      simp [hv _ (off_block e hie j)]
    rw [hr,he]
    exact hx k

def base (x : V n) := (1/10 : ℝ) * H e x

lemma base_C : ContDiff ℝ 2 (base e) := H_C e _

lemma base_quad {i : Fin 4} (x v : V n) (hv : Supported (block e i) v)
    (hu : sq v = 1) : quad (hess (base e) x) v = -1/5 := by
  have hq : sq (q e v) = 0 := by simp [no_plane e hv, sq]
  have hd : D e v = 1 := by linarith [sq_split e v]
  unfold base
  rw [H_hess,quad_diagonal]
  simp only [mul_assoc,← Finset.mul_sum, weights_sum,hq,hd]
  norm_num

-- At a positive boundary value, at least one ball is free to move.
lemma base_sub {L : ℝ} (hn : n = 46) (hL : 1 ≤ L) :
    Sub n 36 L (body e) (base e) := by
  have hk : RangeOK n 36 L := ⟨by omega,hL⟩
  refine ⟨fun x hx => mul_nonneg (by norm_num) (H_nonneg e hx),
    (base_C e).continuous.continuousOn.upperSemicontinuousOn, ?_⟩
  intro x hx ha φ hφ hm
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, x ∈ interior (body e) ∨ ‖disk e i x‖ < rad e x i := by
    rcases ha with ha|ha
    · exact ⟨0, Or.inl ha⟩
    · unfold base at ha
      obtain ⟨i,hi⟩ := H_slack e hx (by linarith)
      exact ⟨i,Or.inr hi⟩
  obtain ⟨b,hb,hp,hs⟩ := block_frame (grad φ x) (block e i) (show 10 < 11 by norm_num)
  have hf := hb.feasible (k := 36) (by omega) hL hp
  apply (lower_le_F hk _ (hess_symm hφ _)).trans
  apply (F_le hf _).trans
  have hu (j : Fin 10) : -1/5 ≤ quad (hess φ x) (b j) := by
    rw [← base_quad e x (b j) (hs j) (hb.unit j)]
    refine (contact hφ (base_C e) ?_).2
    filter_upwards [stay_in_block e hx hi (b j) (hs j)] with t ht
    linarith [hm _ ht]
  have hd : (∑ _ : Fin 10, (-1/5:ℝ)) ≤ ∑ j, quad (hess φ x) (b j) :=
    Finset.sum_le_sum fun j _ => hu j
  rw [cost,trace_proj]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
  norm_num at hd
  linarith

def planeTr (A : Mat n) : ℝ := ∑ i, A (plane e i) (plane e i)

lemma H_cost (a : ℝ) (x : V n) (A : Mat n) :
    cost (hess (fun y => a*H e y) x) A =
    a * (A.trace - planeTr e A - planeTr e A / 50) := by
  rw [H_hess,diagonal_cost,split_sum e]
  have ht : A.trace = ∑ i, A i i := rfl
  rw [ht,split_sum e]
  simp only [weights_plane,weights_block,← Finset.mul_sum,planeTr]
  ring

lemma H_zero : H e 0 = 4 := by simp [H,q,D,part,sq,dotProduct]

-- A cap of one permits at most two units of trace in the plane.
lemma small_bound (hn : n = 46) {u : V n → ℝ} (hu : Sub n 36 1 (body e) u) :
    u 0 ≤ 64/125 := by
  have hk : RangeOK n 36 1 := ⟨by omega,le_rfl⟩
  have ht (y : V n) (_ : y ∈ body e) :
      1 < pdeFLower n 36 1 (grad (fun x => 16/125*H e x) y)
        (hess (fun x => 16/125*H e x) y) := by
    refine lower_strict hk _ (hess_symm (H_C e _) _) (c := 101/100) (by norm_num) ?_
    intro p A hA
    have hp : planeTr e A ≤ 2 := by
      rw [planeTr,Fin.sum_univ_two]
      linarith [(hA.entry (plane e 0)).2, (hA.entry (plane e 1)).2]
    have htr := hA.trace_lb
    rw [show n-36 = 10 by omega] at htr
    rw [H_cost]
    norm_num at htr
    linarith
  have hc := hu.compare (body_compact e) (H_C e (16/125))
    (fun y hy => mul_nonneg (by norm_num) (H_nonneg e hy)) ht (interior_subset (origin e))
  rw [H_zero] at hc
  linarith

def liftFn (x : V n) := 13/25 + sq (q e x)/10000 - 10*D e x

lemma lift_parab :
    liftFn e = parab (13/25) (weights e (1/10000) (-10)) 0 := by
  ext x
  simp only [liftFn,parab,Pi.zero_apply,sub_zero,weights_sum]
  ring

lemma lift_C : ContDiff ℝ 2 (liftFn e) := by
  rw [lift_parab]
  exact parab_C _ _ _

-- The extra quadratic improves the base only where all constraints are strict.
lemma lift_inside {x : V n} (h : base e x < liftFn e x) :
    x ∈ interior (body e) := by
  unfold base liftFn H at h
  have hq : sq (q e x) < 64 := by linarith [D_nonneg e x]
  have hd : D e x < 1/25 := by linarith [sq_nonnegV (q e x)]
  have hs (i : Fin 2) : -8 < q e x i ∧ q e x i < 8 := by
    constructor <;> nlinarith [coord_le_sq (q e x) i]
  apply body_interior e
  intro i
  have hr : 1/5 < rad e x i := by
    fin_cases i <;> simp [rad] <;> linarith [(hs 0).1,(hs 0).2,(hs 1).1,(hs 1).2]
  have hb := (part_le_D e x i).trans_lt hd
  rw [← disk_sq] at hb
  nlinarith

lemma lift_quad (x v : V n) :
    quad (hess (liftFn e) x) v = 2*((1/10000)*sq (q e v) + (-10)*D e v) := by
  rw [lift_parab,parab_hess,quad_diagonal]
  simp only [mul_assoc,← Finset.mul_sum,weights_sum]

lemma lift_quad_lo (x v : V n) (hv : sq v = 1) :
    -20 ≤ quad (hess (liftFn e) x) v := by
  rw [lift_quad]
  linarith [sq_split e v,sq_nonnegV (q e v)]

lemma lift_quad_plane (x v : V n) (hv : sq v = 1) (hs : Supported (plane e) v) :
    quad (hess (liftFn e) x) v = 1/5000 := by
  rw [lift_quad]
  linarith [plane_only e hs,sq_split e v]

/-- One direction in the plane raises the trace of the Hessian against
the covariance. It remains available even after imposing the gradient constraint. -/
lemma lift_F (hn : n = 46) (p x : V n) :
    pdeF n 36 5000001 p (hess (liftFn e) x) ≤ 1 := by
  obtain ⟨b,hb,hp,_⟩ := block_frame p (block e 0) (show 10 < 11 by norm_num)
  obtain ⟨v,hv,hp',hs⟩ := block_frame p (plane e) (show 1 < 2 by norm_num)
  have ha := hb.feasible (k := 36) (by omega) le_rfl hp
  have hc := hv.feasible (k := 45) (by omega) le_rfl hp'
  have hf := ha.boost hc (show (0 : ℝ) ≤ 5000000 by norm_num)
  rw [show (1 : ℝ) + 5000000 = 5000001 by norm_num] at hf
  refine (F_le hf _).trans ?_
  let M := hess (liftFn e) x
  have hl : (∑ _ : Fin 10, (-20 : ℝ)) ≤ ∑ i, quad M (b i) :=
    Finset.sum_le_sum fun i _ => lift_quad_lo e x _ (hb.unit i)
  have hu : (∑ i, quad M (v i)) = 1/5000 := by
    rw [Fin.sum_univ_one]
    exact lift_quad_plane e x _ (hv.unit _) (hs _)
  change cost M _ ≤ 1
  rw [cost,mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    trace_proj,trace_proj,smul_eq_mul,hu]
  norm_num at hl
  linarith

lemma large_bound (hn : n = 46) :
    13/25 ≤ perron n 36 5000001 (body e) 0 := by
  have hL : (1 : ℝ) ≤ 5000001 := by norm_num
  have hk : RangeOK n 36 5000001 := ⟨by omega,hL⟩
  have h := (base_sub e hn hL).raise hk (lift_C e)
    (fun x _ hx => ⟨lift_inside e hx,lift_F e hn _ x⟩)
  have ht := h.le_perron hk (body_compact e) (interior_subset (origin e))
  have hu : liftFn e 0 = 13/25 := by simp [liftFn,q,D,part,sq,dotProduct]
  rw [← hu]
  exact (le_max_right _ _).trans ht

theorem separation (hn : n = 46) :
    ∃ (u v : V n → ℝ), IsViscSol n 36 5000001 (body e) u ∧
      IsViscSol n 36 1 (body e) v ∧ 1/125 ≤ u 0 - v 0 := by
  have hC := body_compact e
  have hL : (1 : ℝ) ≤ 5000001 := by norm_num
  have hk : RangeOK n 36 5000001 := ⟨by omega,hL⟩
  have h1 : RangeOK n 36 1 := ⟨by omega,le_rfl⟩
  have hlo := base_sub e hn (le_refl (1:ℝ))
  refine ⟨_,_,perron_solution (base_sub e hn hL) hk hC, perron_solution hlo h1 hC,?_⟩
  linarith [large_bound e hn, small_bound e hn (perron_sub hlo h1 hC)]

end
end CapHorizon

open CapHorizon OMA.S_finance_relative_arbitrage_eigenvalue_bound

theorem OMA.disproof : ¬ (type_of% @OMA.S_finance_relative_arbitrage_eigenvalue_bound.main) := by
  intro h
  let e : Layout 46 := Fintype.equivOfCardEq (by simp)
  obtain ⟨u,v,hu,hv,hs⟩ := separation e rfl
  have he := h 46 36 (by decide) (by decide) (by decide) 5000001 (by norm_num)
    (body e) (body_compact e) (body_convex e) ⟨0,origin e⟩ u v hu hv 0
    (interior_subset (origin e))
  linarith

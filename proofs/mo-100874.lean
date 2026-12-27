import OMAStatements.S_mo_100874
import Mathlib

-- Problem: On $\pi_1$ of surface of general type
-- Upstream: formal-conjectures statements/mo-100874.lean:0 (declaration OMA.S_mo_100874.main)
-- Credit: @magician-blue
-- Original disproof and Lean formalization by @magician-blue (Apache-2.0).
-- https://github.com/lefttosolve2/open-math-agents/pull/335652
-- https://github.com/magician-blue/open-math-agents/blob/a42b6e7bf0eb0d3d996ec1815efbd5192ee3d97e/proofs/mo-100874.lean
-- Reproduced for verification. Only these provenance comments have been added.

/-!
Counterexample. `P` is a sextic with six positive real roots, `X = C1 x C2` with
`C1 : v^2 = x P(x)` (genus 3) and `C2 : y^2 = P(x')` (genus 2). The surface `S` is a smoothing of
`{x' = conj x}` together with the six fibres `P(x) = 0`; it represents the canonical class and is
symplectic for `4 w1 + w2`. The function `sqrt x` has a continuous branch on `S` but not on `C1`, so
the loops of `S` lie in a subgroup of index two of the fundamental group of `X`.
-/

namespace D100874
open OMA.S_mo_100874 ComplexConjugate

/-- jacobian matrix of a pair of real linear maps in the frame `v w a b`. -/
noncomputable def pairDet (D E : Plane → ℂ) (v w a b : Plane) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 4 =>
    ![(D (![v, w, a, b] j)).re, (D (![v, w, a, b] j)).im,
      (E (![v, w, a, b] j)).re, (E (![v, w, a, b] j)).im] i)

/-- `|p|^2 - |q|^2`, the real jacobian of `z ↦ p z + q z̄`. -/
noncomputable def jac (p q : ℂ) : ℝ := Complex.normSq p - Complex.normSq q

lemma solve_lin {p q : ℂ} (h : jac p q ≠ 0) (c : ℂ) :
    p * ((conj p * c - q * conj c) / (jac p q : ℂ)) +
      q * conj ((conj p * c - q * conj c) / (jac p q : ℂ)) = c := by
  have h' : (jac p q : ℂ) ≠ 0 := by exact_mod_cast h
  have e : (jac p q : ℂ) = p * conj p - q * conj q := by
    simp [jac, Complex.mul_conj]
  simp only [map_div₀, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  field_simp
  rw [e]; ring

/-- Transversality plus symplectic orientation, from the two partial jacobians. -/
lemma frame_exists {D : Plane → ℂ} {α α' β β' : ℂ} {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂)
    (hD : ∀ v, D v = α * v 0 + α' * conj (v 0) + β * v 1 + β' * conj (v 1))
    (hpos : 0 < l₁ * jac β β' + l₂ * jac α α') :
    ∃ v w a b : Plane, D v = 0 ∧ D w = 0 ∧ D a = 1 ∧ D b = Complex.I ∧
      PositiveFrame v w a b ∧
      0 < l₁ * (conj (v 0) * w 0).im + l₂ * (conj (v 1) * w 1).im := by
  by_cases hJ : 0 < jac β β'
  · have hJ0 := hJ.ne'
    set sol : ℂ → ℂ := fun c => (conj β * c - β' * conj c) / (jac β β' : ℂ) with hsol
    have hs : ∀ c, β * sol c + β' * conj (sol c) = c := fun c => solve_lin hJ0 c
    refine ⟨![1, sol (-(α + α'))], ![Complex.I, sol (-(α * Complex.I - α' * Complex.I))],
      ![0, sol 1], ![0, sol Complex.I], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hD]; have := hs (-(α + α'));
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · rw [hD]; have := hs (-(α * Complex.I - α' * Complex.I));
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · rw [hD]; have := hs 1;
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · rw [hD]; have := hs Complex.I;
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · have hd : (sol 1).re * (sol Complex.I).im - (sol 1).im * (sol Complex.I).re
          = 1 / jac β β' := by
        simp only [hsol, Complex.div_ofReal_re, Complex.div_ofReal_im]
        field_simp
        simp [jac, Complex.normSq_apply]; ring
      have : 0 < (sol 1).re * (sol Complex.I).im - (sol 1).im * (sol Complex.I).re := by
        rw [hd]; positivity
      simp only [PositiveFrame, realCoords, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [Fin.succAbove]
      linarith
    · have hd : (conj (sol (-(α + α'))) * sol (-(α * Complex.I - α' * Complex.I))).im
          = jac α α' / jac β β' := by
        simp only [hsol, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
          Complex.div_ofReal_im]
        field_simp
        simp [jac, Complex.normSq_apply]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hd]
      have : l₁ * jac β β' / jac β β' = l₁ := by field_simp
      have h3 : 0 < (l₁ * jac β β' + l₂ * jac α α') / jac β β' := div_pos hpos hJ
      have h4 : (l₁ * jac β β' + l₂ * jac α α') / jac β β' = l₁ + l₂ * (jac α α' / jac β β') := by
        field_simp
      simp; linarith
  · have hJ1 : 0 < jac α α' := by
      push Not at hJ
      by_contra h; push Not at h
      nlinarith [mul_nonneg h₁.le (neg_nonneg.2 hJ), mul_nonneg h₂.le (neg_nonneg.2 h)]
    have hJ0 := hJ1.ne'
    set sol : ℂ → ℂ := fun c => (conj α * c - α' * conj c) / (jac α α' : ℂ) with hsol
    have hs : ∀ c, α * sol c + α' * conj (sol c) = c := fun c => solve_lin hJ0 c
    refine ⟨![sol (-(β + β')), 1], ![sol (-(β * Complex.I - β' * Complex.I)), Complex.I],
      ![sol 1, 0], ![sol Complex.I, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hD]; have := hs (-(β + β'));
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · rw [hD]; have := hs (-(β * Complex.I - β' * Complex.I));
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · rw [hD]; have := hs 1;
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · rw [hD]; have := hs Complex.I;
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, Complex.conj_I]
      linear_combination this
    · have hd : (sol 1).re * (sol Complex.I).im - (sol 1).im * (sol Complex.I).re
          = 1 / jac α α' := by
        simp only [hsol, Complex.div_ofReal_re, Complex.div_ofReal_im]
        field_simp
        simp [jac, Complex.normSq_apply]; ring
      have : 0 < (sol 1).re * (sol Complex.I).im - (sol 1).im * (sol Complex.I).re := by
        rw [hd]; positivity
      simp only [PositiveFrame, realCoords, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [Fin.succAbove]
      linarith
    · have hd : (conj (sol (-(β + β'))) * sol (-(β * Complex.I - β' * Complex.I))).im
          = jac β β' / jac α α' := by
        simp only [hsol, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
          Complex.div_ofReal_im]
        field_simp
        simp [jac, Complex.normSq_apply]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hd]
      have h3 : 0 < (l₁ * jac β β' + l₂ * jac α α') / jac α α' := div_pos hpos hJ1
      have h4 : (l₁ * jac β β' + l₂ * jac α α') / jac α α' = l₁ * (jac β β' / jac α α') + l₂ := by
        field_simp
      simp; linarith

/-- If a double (or any) covering has a section over `S`, loops of `X` that lift to open paths
are not homotopic to loops in `S`. -/
lemma not_loop_in {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {p : X' → X}
    (hp : IsCoveringMap p) {S : Set X} (σ : S → X') (hσ : Continuous σ)
    (hpσ : ∀ y, p (σ y) = y) (x : S) {e : X'} (γ' : Path (σ x) e) (_he : p e = x)
    (hne : e ≠ σ x) (γ : Path (x : X) (x : X)) (hγ : ∀ t, γ t = p (γ' t)) :
    ¬ ∃ δ : Path x x, γ.Homotopic (δ.map continuous_subtype_val) := by
  rintro ⟨δ, hδ⟩
  have h := hp.liftPath_apply_one_eq_of_homotopicRel (γ₀ := γ.toContinuousMap)
    (γ₁ := (δ.map continuous_subtype_val).toContinuousMap) hδ (σ x)
    (by simpa using (hpσ x).symm) (by simpa using (hpσ x).symm)
  have h0 : γ'.toContinuousMap = hp.liftPath γ.toContinuousMap (σ x) (by simpa using (hpσ x).symm) := by
    rw [hp.eq_liftPath_iff']
    exact ⟨by ext t; exact (hγ t).symm, by simp⟩
  have h1 : (δ.map hσ).toContinuousMap = hp.liftPath (δ.map continuous_subtype_val).toContinuousMap
      (σ x) (by simpa using (hpσ x).symm) := by
    rw [hp.eq_liftPath_iff']
    exact ⟨by ext t; exact hpσ _, by simp⟩
  rw [← h0, ← h1] at h
  apply hne
  simpa using h

end D100874

namespace D100874
open Set Filter Topology

/-- the affine curve `v^2 = q x`. -/
abbrev Aff (q : ℂ → ℂ) : Type := {p : ℂ × ℂ // p.2 ^ 2 = q p.1}

/-- the branch of the square root of `q` near `x₀` with value `v₀` there. -/
noncomputable def br (q : ℂ → ℂ) (x₀ v₀ x : ℂ) : ℂ := v₀ * (q x / q x₀) ^ (1 / 2 : ℂ)

lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_nat_mul]; norm_num

lemma re_cpow_half_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have h0 := Complex.slitPlane_ne_zero hz
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have h1 := Complex.mem_slitPlane_iff_arg.1 hz
  have h2 := Complex.neg_pi_lt_arg z
  have h3 := lt_of_le_of_ne (Complex.arg_le_pi z) h1.1
  have e : (Complex.log z * (1 / 2)).im = z.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [e]
  constructor <;> linarith

/-- chart `(x, v) ↦ x` near a point with `v₀ ≠ 0`. -/
noncomputable def chX (q : ℂ → ℂ) (hq : Continuous q) (x₀ v₀ : ℂ) (h : v₀ ^ 2 = q x₀)
    (h0 : v₀ ≠ 0) : OpenPartialHomeomorph (Aff q) ℂ where
  toFun p := p.1.1
  invFun x := if hx : (br q x₀ v₀ x) ^ 2 = q x then ⟨(x, br q x₀ v₀ x), hx⟩ else ⟨(x₀, v₀), h⟩
  source := {p | q p.1.1 / q x₀ ∈ Complex.slitPlane ∧ 0 < (p.1.2 / v₀).re}
  target := {x | q x / q x₀ ∈ Complex.slitPlane}
  map_source' p hp := hp.1
  map_target' x hx := by
    have hq0 : q x₀ ≠ 0 := by rw [← h]; exact pow_ne_zero _ h0
    have hb : (br q x₀ v₀ x) ^ 2 = q x := by
      rw [br, mul_pow, cpow_half_sq, h]; field_simp
    simp only [hb, dite_true, mem_ofPred_eq]
    refine ⟨hx, ?_⟩
    rw [br, mul_div_cancel_left₀ _ h0]
    exact re_cpow_half_pos hx
  left_inv' p hp := by
    obtain ⟨⟨x, v⟩, hv⟩ := p
    have hq0 : q x₀ ≠ 0 := by rw [← h]; exact pow_ne_zero _ h0
    simp only at hv
    have hb : (br q x₀ v₀ x) ^ 2 = q x := by
      rw [br, mul_pow, cpow_half_sq, h]; field_simp
    simp only [hb, dite_true]
    have hs := re_cpow_half_pos hp.1
    have hp2 : 0 < (v / v₀).re := hp.2
    have : br q x₀ v₀ x = v := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hb.trans hv.symm) with h1 | h1
      · exact h1
      · exfalso
        have : v / v₀ = -((q x / q x₀) ^ (1 / 2 : ℂ)) := by
          rw [← neg_eq_iff_eq_neg] at h1
          rw [← h1, br]; field_simp
        rw [this, Complex.neg_re] at hp2
        simp only at hs
        linarith
    simp [this]
  right_inv' x hx := by
    have hq0 : q x₀ ≠ 0 := by rw [← h]; exact pow_ne_zero _ h0
    have hb : (br q x₀ v₀ x) ^ 2 = q x := by
      rw [br, mul_pow, cpow_half_sq, h]; field_simp
    simp only [hb, dite_true]
  open_source := by
    apply IsOpen.inter
    · exact Complex.isOpen_slitPlane.preimage (by fun_prop)
    · have : Continuous fun p : Aff q => (p.1.2 / v₀).re :=
        Complex.continuous_re.comp (continuous_subtype_val.snd.div_const v₀)
      exact isOpen_lt continuous_const this
  open_target := Complex.isOpen_slitPlane.preimage (by fun_prop)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by
    have hq0 : q x₀ ≠ 0 := by rw [← h]; exact pow_ne_zero _ h0
    have hb : ∀ x, (br q x₀ v₀ x) ^ 2 = q x := fun x => by
      rw [br, mul_pow, cpow_half_sq, h]; field_simp
    refine (Topology.IsEmbedding.subtypeVal (p := fun p : ℂ × ℂ => p.2 ^ 2 = q p.1)).isInducing.continuousOn_iff.2 ?_
    have : ContinuousOn (fun x => (x, br q x₀ v₀ x)) {x | q x / q x₀ ∈ Complex.slitPlane} := by
      refine continuousOn_id.prodMk (continuousOn_const.mul ?_)
      exact ContinuousOn.cpow (by fun_prop) continuousOn_const (fun x hx => hx)
    refine this.congr fun x _ => ?_
    simp [hb]

/-- chart `(x, v) ↦ v` near a branch point; `e` is a local inverse chart of `q`. -/
noncomputable def chV (q : ℂ → ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (he : ∀ x, e x = q x)
    (p₀ : Aff q) : OpenPartialHomeomorph (Aff q) ℂ where
  toFun p := p.1.2
  invFun v := if hv : v ^ 2 = q (e.symm (v ^ 2)) then ⟨(e.symm (v ^ 2), v), hv⟩ else p₀
  source := {p | p.1.1 ∈ e.source}
  target := {v | v ^ 2 ∈ e.target}
  map_source' p hp := by
    show p.1.2 ^ 2 ∈ e.target
    rw [p.2, ← he]; exact e.map_source hp
  map_target' v hv := by
    have : v ^ 2 = q (e.symm (v ^ 2)) := by rw [← he, e.right_inv hv]
    simp only [← this, dite_true, mem_ofPred_eq]
    exact e.map_target hv
  left_inv' p hp := by
    obtain ⟨⟨x, v⟩, hv⟩ := p
    simp only at hv
    have h1 : e.symm (q x) = x := by rw [← he]; exact e.left_inv hp
    simp only [hv, h1, dite_true]
  right_inv' v hv := by
    have : v ^ 2 = q (e.symm (v ^ 2)) := by rw [← he, e.right_inv hv]
    simp only [← this, dite_true]
  open_source := e.open_source.preimage (by fun_prop)
  open_target := e.open_target.preimage (by fun_prop)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by
    refine (Topology.IsEmbedding.subtypeVal (p := fun p : ℂ × ℂ => p.2 ^ 2 = q p.1)).isInducing.continuousOn_iff.2 ?_
    have : ContinuousOn (fun v : ℂ => (e.symm (v ^ 2), v)) {v | v ^ 2 ∈ e.target} :=
      (e.continuousOn_symm.comp (f := fun v : ℂ => v ^ 2) (by fun_prop) (fun v hv => hv)).prodMk
        continuousOn_id
    refine this.congr fun v hv => ?_
    have h2 : v ^ 2 = q (e.symm (v ^ 2)) := by rw [← he, e.right_inv hv]
    simp only [Function.comp, ← h2, dite_true]

lemma chX_symm (q : ℂ → ℂ) (hq : Continuous q) (x₀ v₀ : ℂ) (h : v₀ ^ 2 = q x₀) (h0 : v₀ ≠ 0)
    (x : ℂ) : ((chX q hq x₀ v₀ h h0).symm x).1 = (x, br q x₀ v₀ x) := by
  have hq0 : q x₀ ≠ 0 := by rw [← h]; exact pow_ne_zero _ h0
  have hb : (br q x₀ v₀ x) ^ 2 = q x := by
    rw [br, mul_pow, cpow_half_sq, h]; field_simp
  show (if hx : (br q x₀ v₀ x) ^ 2 = q x then (⟨(x, br q x₀ v₀ x), hx⟩ : Aff q)
    else ⟨(x₀, v₀), h⟩).1 = _
  simp only [hb, dite_true]

lemma chV_symm (q : ℂ → ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (he : ∀ x, e x = q x)
    (p₀ : Aff q) {v : ℂ} (hv : v ^ 2 ∈ e.target) :
    ((chV q e he p₀).symm v).1 = (e.symm (v ^ 2), v) := by
  have h2 : v ^ 2 = q (e.symm (v ^ 2)) := by rw [← he, e.right_inv hv]
  show (if hv : v ^ 2 = q (e.symm (v ^ 2)) then (⟨(e.symm (v ^ 2), v), hv⟩ : Aff q) else p₀).1 = _
  simp only [← h2, dite_true]

/-- A coordinate chart of the affine curve: both `x` and `v` are holomorphic in it, it is
one of them, and `(dx, dv)` does not vanish. -/
structure GoodChart (q : ℂ → ℂ) (c : OpenPartialHomeomorph (Aff q) ℂ) : Prop where
  dx : DifferentiableOn ℂ (fun z => (c.symm z).1.1) c.target
  dv : DifferentiableOn ℂ (fun z => (c.symm z).1.2) c.target
  or : (∀ p, c p = p.1.1) ∨ ∀ p, c p = p.1.2

lemma good_chX (q : ℂ → ℂ) (hq : Differentiable ℂ q) (x₀ v₀ : ℂ) (h : v₀ ^ 2 = q x₀)
    (h0 : v₀ ≠ 0) : GoodChart q (chX q hq.continuous x₀ v₀ h h0) where
  dx := by simp only [chX_symm]; exact differentiableOn_id
  dv := by
    simp only [chX_symm, br]
    have h1 : DifferentiableOn ℂ (fun z => q z / q x₀) (chX q hq.continuous x₀ v₀ h h0).target :=
      (hq.div_const _).differentiableOn
    exact (h1.cpow (differentiableOn_const _) (fun x hx => hx)).const_mul _
  or := Or.inl fun _ => rfl

lemma good_chV (q : ℂ → ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (he : ∀ x, e x = q x)
    (hes : DifferentiableOn ℂ e.symm e.target) (p₀ : Aff q) : GoodChart q (chV q e he p₀) where
  dx := by
    have : DifferentiableOn ℂ (fun v : ℂ => e.symm (v ^ 2)) (chV q e he p₀).target :=
      hes.comp (f := fun v : ℂ => v ^ 2) (by fun_prop) (fun v hv => hv)
    exact this.congr fun v hv => by rw [chV_symm q e he p₀ hv]
  dv := differentiableOn_id.congr fun v hv => by rw [chV_symm q e he p₀ hv]; rfl
  or := Or.inr fun _ => rfl

/-- a holomorphic local inverse chart of `q` at a simple point. -/
lemma exists_inv_chart (q : ℂ → ℂ) (hq : Differentiable ℂ q) (x₀ : ℂ) (h : deriv q x₀ ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (∀ x, e x = q x) ∧ x₀ ∈ e.source ∧
      DifferentiableOn ℂ e.symm e.target := by
  have hc : ContDiff ℂ 1 q := hq.contDiff
  have hd : ContDiffAt ℂ 1 q x₀ := hc.contDiffAt
  have hs : HasStrictDerivAt q (deriv q x₀) x₀ := hd.hasStrictDerivAt one_ne_zero
  let e₀ := (hs.hasStrictFDerivAt_equiv h).toOpenPartialHomeomorph q
  have h0 : x₀ ∈ e₀.source := (hs.hasStrictFDerivAt_equiv h).mem_toOpenPartialHomeomorph_source
  have hdc : Continuous (deriv q) := hc.continuous_deriv le_rfl
  have ho : IsOpen {x | deriv q x ≠ 0} := isOpen_ne_fun hdc continuous_const
  let e := e₀.restrOpen _ ho
  refine ⟨e, fun x => rfl, ⟨h0, h⟩, fun y hy => ?_⟩
  have hx := e.map_target hy
  have h1 : HasDerivAt e (deriv q (e.symm y)) (e.symm y) := (hq _).hasDerivAt
  exact (e.hasDerivAt_symm hy hx.2 h1).differentiableAt.differentiableWithinAt

lemma exists_goodChart (q : ℂ → ℂ) (hq : Differentiable ℂ q)
    (hs : ∀ x, q x = 0 → deriv q x ≠ 0) (p : Aff q) :
    ∃ c : OpenPartialHomeomorph (Aff q) ℂ, GoodChart q c ∧ p ∈ c.source := by
  obtain ⟨⟨x, v⟩, h⟩ := p
  by_cases h0 : v = 0
  · subst h0
    have hx : q x = 0 := by simpa using h.symm
    obtain ⟨e, he, hxe, hes⟩ := exists_inv_chart q hq x (hs x hx)
    exact ⟨_, good_chV q e he hes ⟨(x, 0), h⟩, hxe⟩
  · refine ⟨_, good_chX q hq x v h h0, ?_, ?_⟩
    · have hq0 : q x ≠ 0 := by rw [← h]; exact pow_ne_zero _ h0
      simp [div_self hq0]
    · simp [div_self h0]

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate

/-- hyperelliptic data: `q` and its reversal `r x = x^(2n) q (1/x)`, with simple zeros. -/
structure Dat where
  n : ℕ
  q : ℂ → ℂ
  r : ℂ → ℂ
  hq : Differentiable ℂ q
  hr : Differentiable ℂ r
  sq : ∀ x, q x = 0 → deriv q x ≠ 0
  sr : ∀ x, r x = 0 → deriv r x ≠ 0
  rev : ∀ x, x ≠ 0 → r x⁻¹ * x ^ (2 * n) = q x

/-- the other patch. -/
def Dat.swap (D : Dat) : Dat where
  n := D.n
  q := D.r
  r := D.q
  hq := D.hr
  hr := D.hq
  sq := D.sr
  sr := D.sq
  rev x hx := by
    have := D.rev x⁻¹ (inv_ne_zero hx)
    rw [inv_inv] at this
    rw [← this, inv_pow]; field_simp

abbrev Amb : Type := ℝ × ℂ × ℂ × ℂ

/-- U(1)-invariants of the point `(x : 1 : v)`. -/
noncomputable def io (n : ℕ) (p : ℂ × ℂ) : Amb :=
  ((Complex.normSq p.1 - 1) / (1 + Complex.normSq p.1), p.1 / (1 + Complex.normSq p.1 : ℝ),
    p.2 * conj p.1 ^ n / (1 + Complex.normSq p.1 : ℝ) ^ n, p.2 / (1 + Complex.normSq p.1 : ℝ) ^ n)

noncomputable def fl (a : Amb) : Amb := (-a.1, conj a.2.1, a.2.2.2, a.2.2.1)

/-- inverse of `io`. -/
noncomputable def ps (n : ℕ) (a : Amb) : ℂ × ℂ :=
  (2 * a.2.1 / (1 - a.1 : ℝ), a.2.2.2 * (2 / (1 - a.1 : ℝ)) ^ n)

lemma one_add_pos (x : ℂ) : 0 < 1 + Complex.normSq x := by
  have := Complex.normSq_nonneg x; linarith

lemma fl_fl (a : Amb) : fl (fl a) = a := by simp [fl]

lemma cont_fl : Continuous fl := by unfold fl; fun_prop

lemma cont_io (n : ℕ) : Continuous (io n) := by
  have h : ∀ p : ℂ × ℂ, 1 + Complex.normSq p.1 ≠ 0 := fun p => (one_add_pos _).ne'
  have hN : Continuous fun p : ℂ × ℂ => Complex.normSq p.1 :=
    Complex.continuous_normSq.comp continuous_fst
  have hR : Continuous fun p : ℂ × ℂ => ((1 + Complex.normSq p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.add hN)
  have h' : ∀ p : ℂ × ℂ, ((1 + Complex.normSq p.1 : ℝ) : ℂ) ≠ 0 := fun p => by exact_mod_cast h p
  unfold io
  refine (((hN.sub continuous_const).div (continuous_const.add hN) h)).prodMk
    ((continuous_fst.div hR h').prodMk (Continuous.prodMk ?_ ?_))
  · exact (continuous_snd.mul ((Complex.continuous_conj.comp continuous_fst).pow n)).div
      (hR.pow n) (fun p => pow_ne_zero _ (h' p))
  · exact continuous_snd.div (hR.pow n) (fun p => pow_ne_zero _ (h' p))

lemma io_one_sub (n : ℕ) (p : ℂ × ℂ) : 1 - (io n p).1 = 2 / (1 + Complex.normSq p.1) := by
  have := (one_add_pos p.1).ne'
  simp only [io]; field_simp; ring

lemma io_ne (n : ℕ) (p : ℂ × ℂ) : (io n p).1 ≠ 1 := by
  intro h
  have := io_one_sub n p
  rw [h, sub_self] at this
  have h2 : 0 < 2 / (1 + Complex.normSq p.1) := div_pos two_pos (one_add_pos _)
  linarith

lemma ps_io (n : ℕ) (p : ℂ × ℂ) : ps n (io n p) = p := by
  have h : ((1 + Complex.normSq p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (one_add_pos p.1).ne'
  have e : ((1 - (io n p).1 : ℝ) : ℂ) = 2 / ((1 + Complex.normSq p.1 : ℝ) : ℂ) := by
    rw [io_one_sub]; push_cast; rfl
  unfold ps
  rw [e]
  have e2 : (2 : ℂ) / (2 / ((1 + Complex.normSq p.1 : ℝ) : ℂ))
      = ((1 + Complex.normSq p.1 : ℝ) : ℂ) := by field_simp
  ext1
  · simp only [io]; field_simp
  · simp only [io, e2]; exact div_mul_cancel₀ _ (pow_ne_zero _ h)

/-- the two patches agree where they overlap. -/
lemma io_flip (n : ℕ) (x v : ℂ) (hx : x ≠ 0) :
    fl (io n (x⁻¹, v / x ^ n)) = io n (x, v) := by
  have hN : (Complex.normSq x : ℂ) = x * conj x := (Complex.mul_conj x).symm
  have hN0 : Complex.normSq x ≠ 0 := by simpa using hx
  have hc : conj x ≠ 0 := by simpa using hx
  have h1 := (one_add_pos x).ne'
  have h1c : (1 + x * conj x : ℂ) ≠ 0 := by rw [← hN]; exact_mod_cast h1
  have h2c : (x * conj x + 1 : ℂ) ≠ 0 := by rwa [add_comm]
  have e : ((1 + (Complex.normSq x)⁻¹ : ℝ) : ℂ) = (1 + x * conj x) / (x * conj x) := by
    push_cast; rw [hN]; field_simp; ring
  have eR : 1 + (Complex.normSq x)⁻¹ = (1 + Complex.normSq x) / Complex.normSq x := by
    field_simp; ring
  have e' : ((1 + Complex.normSq x : ℝ) : ℂ) = 1 + x * conj x := by push_cast; rw [hN]
  have ec : conj ((1 + x * conj x) / (x * conj x)) = (1 + x * conj x) / (x * conj x) := by
    simp only [map_div₀, map_add, map_mul, map_one, Complex.conj_conj]; ring
  simp only [io, fl, map_inv₀, e, e', map_div₀, ec]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [eR]; field_simp; ring
  · simp only [map_add, map_mul, map_one, Complex.conj_conj]; field_simp
  · simp only [div_pow, mul_pow]; field_simp
  · simp only [div_pow, mul_pow, inv_pow]; field_simp

/-- the compact curve `V^2 = Q(X, Z)`, realised by its U(1)-invariants. -/
def Dat.C (D : Dat) : Set Amb :=
  {a | (∃ p : ℂ × ℂ, p.2 ^ 2 = D.q p.1 ∧ io D.n p = a) ∨
    ∃ p : ℂ × ℂ, p.2 ^ 2 = D.r p.1 ∧ fl (io D.n p) = a}

lemma Dat.swap_mem (D : Dat) {a : Amb} (h : a ∈ D.C) : fl a ∈ D.swap.C := by
  rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Or.inr ⟨p, hp, rfl⟩
  · exact Or.inl ⟨p, hp, (fl_fl _).symm⟩

/-- a point of `r`-curve away from `0` comes from the `q`-curve. -/
lemma Dat.transfer (D : Dat) {z w : ℂ} (hz : z ≠ 0) (h : w ^ 2 = D.r z) :
    (w / z ^ D.n) ^ 2 = D.q z⁻¹ ∧ io D.n (z⁻¹, w / z ^ D.n) = fl (io D.n (z, w)) := by
  constructor
  · rw [← D.rev _ (inv_ne_zero hz), inv_inv, div_pow, h, inv_pow, ← pow_mul, mul_comm D.n 2]
    rfl
  · have := congrArg fl (io_flip D.n z w hz)
    rwa [fl_fl] at this

lemma Dat.mem_ne (D : Dat) {a : Amb} (h : a ∈ D.C) (ha : a.1 ≠ 1) :
    ∃ p : ℂ × ℂ, p.2 ^ 2 = D.q p.1 ∧ io D.n p = a := by
  rcases h with h | ⟨⟨z, w⟩, hp, rfl⟩
  · exact h
  · have hz : z ≠ 0 := by
      rintro rfl; apply ha; simp [fl, io]
    obtain ⟨h1, h2⟩ := D.transfer hz hp
    exact ⟨_, h1, h2⟩

lemma compact_part (q : ℂ → ℂ) (hq : Continuous q) :
    IsCompact {p : ℂ × ℂ | ‖p.1‖ ≤ 1 ∧ p.2 ^ 2 = q p.1} := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hq.continuousOn
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c1 : Continuous fun p : ℂ × ℂ => ‖p.1‖ := by fun_prop
    have c2 : Continuous fun p : ℂ × ℂ => p.2 ^ 2 := by fun_prop
    have c3 : Continuous fun p : ℂ × ℂ => q p.1 := hq.comp continuous_fst
    exact (isClosed_le c1 continuous_const).inter (isClosed_eq c2 c3)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := M + 1)).subset ?_
    rintro ⟨x, v⟩ ⟨h1, h2⟩
    have hb := hM x (by simpa using h1)
    simp only at h1 h2
    rw [← h2, norm_pow] at hb
    have h0 : 0 ≤ M := (sq_nonneg _).trans hb
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨by simp only; linarith, by simp only; nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]⟩

lemma Dat.isCompact_C (D : Dat) : IsCompact D.C := by
  have h : D.C = io D.n '' {p | ‖p.1‖ ≤ 1 ∧ p.2 ^ 2 = D.q p.1} ∪
      (fun p => fl (io D.n p)) '' {p | ‖p.1‖ ≤ 1 ∧ p.2 ^ 2 = D.r p.1} := by
    ext a
    constructor
    · rintro (⟨⟨x, v⟩, hp, rfl⟩ | ⟨⟨x, v⟩, hp, rfl⟩)
      · by_cases hx : ‖x‖ ≤ 1
        · exact Or.inl ⟨_, ⟨hx, hp⟩, rfl⟩
        · push Not at hx
          have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
          refine Or.inr ⟨_, ⟨?_, ?_⟩, io_flip D.n x v hx0⟩
          · simp only [norm_inv]; exact inv_le_one_of_one_le₀ hx.le
          · exact (D.swap.transfer hx0 hp).1
      · by_cases hx : ‖x‖ ≤ 1
        · exact Or.inr ⟨_, ⟨hx, hp⟩, rfl⟩
        · push Not at hx
          have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
          obtain ⟨h1, h2⟩ := D.transfer hx0 hp
          refine Or.inl ⟨_, ⟨?_, h1⟩, h2⟩
          simp only [norm_inv]; exact inv_le_one_of_one_le₀ hx.le
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨p, hp.2, rfl⟩
      · exact Or.inr ⟨p, hp.2, rfl⟩
  rw [h]
  exact ((compact_part _ D.hq.continuous).image (cont_io _)).union
    ((compact_part _ D.hr.continuous).image (cont_fl.comp (cont_io _)))

instance (D : Dat) : CompactSpace D.C := isCompact_iff_compactSpace.1 D.isCompact_C

lemma cont_ps (n : ℕ) : ContinuousOn (ps n) {a | a.1 ≠ 1} := by
  have h : ∀ a ∈ {a : Amb | a.1 ≠ 1}, ((1 - a.1 : ℝ) : ℂ) ≠ 0 := fun a ha => by
    exact_mod_cast sub_ne_zero.2 (Ne.symm ha)
  have hc : ContinuousOn (fun a : Amb => ((1 - a.1 : ℝ) : ℂ)) {a | a.1 ≠ 1} := by fun_prop
  unfold ps
  refine ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) hc h) ?_
  exact ContinuousOn.mul (by fun_prop) ((continuousOn_const.div hc h).pow n)

/-- the affine patch `Z ≠ 0`. -/
noncomputable def Dat.P0 (D : Dat) : OpenPartialHomeomorph D.C (Aff D.q) where
  toFun a := if h : (ps D.n a.1).2 ^ 2 = D.q (ps D.n a.1).1 then ⟨ps D.n a.1, h⟩
    else ⟨(0, D.q 0 ^ (1 / 2 : ℂ)), cpow_half_sq _⟩
  invFun p := ⟨io D.n p.1, Or.inl ⟨p.1, p.2, rfl⟩⟩
  source := {a | a.1.1 ≠ 1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := io_ne _ _
  left_inv' a ha := by
    obtain ⟨p, hp, h⟩ := D.mem_ne a.2 ha
    apply Subtype.ext
    simp only [← h, ps_io, hp, dite_true]
  right_inv' p _ := by
    apply Subtype.ext
    simp only [ps_io, p.2, dite_true]
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (Topology.IsEmbedding.subtypeVal
      (p := fun p : ℂ × ℂ => p.2 ^ 2 = D.q p.1)).isInducing.continuousOn_iff.2 ?_
    have : ContinuousOn (fun a : D.C => ps D.n a.1) {a | a.1.1 ≠ 1} :=
      (cont_ps D.n).comp continuous_subtype_val.continuousOn (fun a ha => ha)
    refine this.congr fun a ha => ?_
    obtain ⟨p, hp, h⟩ := D.mem_ne a.2 ha
    simp only [Function.comp, ← h, ps_io, hp, dite_true]
  continuousOn_invFun :=
    (((cont_io D.n).comp continuous_subtype_val).subtype_mk _).continuousOn

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate
open scoped ContDiff Manifold

/-- exchange of the two patches. -/
noncomputable def Dat.flH (D : Dat) : D.C ≃ₜ D.swap.C where
  toFun a := ⟨fl a.1, D.swap_mem a.2⟩
  invFun a := ⟨fl a.1, D.swap.swap_mem a.2⟩
  left_inv a := Subtype.ext (fl_fl _)
  right_inv a := Subtype.ext (fl_fl _)
  continuous_toFun := (cont_fl.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (cont_fl.comp continuous_subtype_val).subtype_mk _

/-- affine coordinates `x, v` and the coordinates `z = 1/x, w = v/x^n` at infinity. -/
noncomputable def Dat.xc (D : Dat) (a : D.C) : ℂ := (ps D.n a.1).1
noncomputable def Dat.vc (D : Dat) (a : D.C) : ℂ := (ps D.n a.1).2
noncomputable def Dat.zc (D : Dat) (a : D.C) : ℂ := (ps D.n (fl a.1)).1
noncomputable def Dat.wc (D : Dat) (a : D.C) : ℂ := (ps D.n (fl a.1)).2

lemma Dat.pt (D : Dat) (a : D.C) (h : a.1.1 ≠ 1) :
    D.vc a ^ 2 = D.q (D.xc a) ∧ io D.n (D.xc a, D.vc a) = a.1 := by
  obtain ⟨p, hp, e⟩ := D.mem_ne a.2 h
  have : ps D.n a.1 = p := by rw [← e, ps_io]
  simp only [Dat.vc, Dat.xc, this]
  exact ⟨hp, e⟩

lemma Dat.overlap (D : Dat) (a : D.C) (h : a.1.1 ≠ 1) (h' : a.1.1 ≠ -1) :
    D.xc a ≠ 0 ∧ D.zc a = (D.xc a)⁻¹ ∧ D.wc a = D.vc a / D.xc a ^ D.n := by
  obtain ⟨_, e⟩ := D.pt a h
  have hx : D.xc a ≠ 0 := by
    intro h0; apply h'; rw [← e, h0]; simp [io]
  have := congrArg fl (io_flip D.n _ (D.vc a) hx)
  rw [fl_fl, e] at this
  refine ⟨hx, ?_, ?_⟩
  · rw [Dat.zc, ← this, ps_io]
  · rw [Dat.wc, ← this, ps_io]

/-- holomorphic charts of the compact curve. -/
structure Dat.IsCh (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) : Prop where
  hx : DifferentiableOn ℂ (fun t => D.xc (c.symm t)) (c.target ∩ c.symm ⁻¹' {a | a.1.1 ≠ 1})
  hv : DifferentiableOn ℂ (fun t => D.vc (c.symm t)) (c.target ∩ c.symm ⁻¹' {a | a.1.1 ≠ 1})
  hz : DifferentiableOn ℂ (fun t => D.zc (c.symm t)) (c.target ∩ c.symm ⁻¹' {a | a.1.1 ≠ -1})
  hw : DifferentiableOn ℂ (fun t => D.wc (c.symm t)) (c.target ∩ c.symm ⁻¹' {a | a.1.1 ≠ -1})
  val : (c.source ⊆ {a | a.1.1 ≠ 1} ∧
      ((∀ a ∈ c.source, c a = D.xc a) ∨ ∀ a ∈ c.source, c a = D.vc a)) ∨
    (c.source ⊆ {a | a.1.1 ≠ -1} ∧
      ((∀ a ∈ c.source, c a = D.zc a) ∨ ∀ a ∈ c.source, c a = D.wc a))

lemma Dat.isCh_P0 (D : Dat) {c : OpenPartialHomeomorph (Aff D.q) ℂ} (hc : GoodChart D.q c) :
    D.IsCh (D.P0.trans c) := by
  have ht : ∀ t ∈ (D.P0.trans c).target, t ∈ c.target := fun t h => h.1
  have hsx : ∀ t, D.xc ((D.P0.trans c).symm t) = (c.symm t).1.1 := fun t => by
    show (ps D.n (io D.n (c.symm t).1)).1 = _
    rw [ps_io]
  have hsv : ∀ t, D.vc ((D.P0.trans c).symm t) = (c.symm t).1.2 := fun t => by
    show (ps D.n (io D.n (c.symm t).1)).2 = _
    rw [ps_io]
  have hne : ∀ t, ((D.P0.trans c).symm t).1.1 ≠ 1 := fun t => io_ne _ _
  have hX : DifferentiableOn ℂ (fun t => D.xc ((D.P0.trans c).symm t)) (D.P0.trans c).target := by
    simp only [hsx]; exact hc.dx.mono ht
  have hV : DifferentiableOn ℂ (fun t => D.vc ((D.P0.trans c).symm t)) (D.P0.trans c).target := by
    simp only [hsv]; exact hc.dv.mono ht
  refine ⟨hX.mono inter_subset_left, hV.mono inter_subset_left, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · refine ((hX.mono inter_subset_left).inv fun t h => ?_).congr fun t h => ?_
    · exact (D.overlap _ (hne t) h.2).1
    · exact (D.overlap _ (hne t) h.2).2.1
  · refine ((hV.mono inter_subset_left).div ((hX.mono inter_subset_left).pow D.n)
      fun t h => ?_).congr fun t h => ?_
    · exact pow_ne_zero _ (D.overlap _ (hne t) h.2).1
    · exact (D.overlap _ (hne t) h.2).2.2
  · exact fun a ha => ha.1
  · have key : ∀ a ∈ (D.P0.trans c).source, (D.P0 a).1 = ps D.n a.1 := fun a ha => by
      obtain ⟨p, hp, e⟩ := D.mem_ne a.2 ha.1
      show (if h : (ps D.n a.1).2 ^ 2 = D.q (ps D.n a.1).1 then (⟨ps D.n a.1, h⟩ : Aff D.q)
        else ⟨(0, D.q 0 ^ (1 / 2 : ℂ)), cpow_half_sq _⟩).1 = _
      simp only [← e, ps_io, hp, dite_true]
    rcases hc.or with h | h
    · left; intro a ha
      show c (D.P0 a) = _
      rw [h, key a ha]; rfl
    · right; intro a ha
      show c (D.P0 a) = _
      rw [h, key a ha]; rfl

lemma Dat.isCh_swap (D : Dat) {c : OpenPartialHomeomorph D.swap.C ℂ} (hc : D.swap.IsCh c) :
    D.IsCh (D.flH.toOpenPartialHomeomorph.trans c) := by
  have ht : ∀ t ∈ (D.flH.toOpenPartialHomeomorph.trans c).target, t ∈ c.target := fun t h => h.1
  have hs : ∀ t, ((D.flH.toOpenPartialHomeomorph.trans c).symm t).1 = fl (c.symm t).1 :=
    fun t => rfl
  have hz : ∀ t, D.xc ((D.flH.toOpenPartialHomeomorph.trans c).symm t) = D.swap.zc (c.symm t) :=
    fun t => rfl
  have hw : ∀ t, D.vc ((D.flH.toOpenPartialHomeomorph.trans c).symm t) = D.swap.wc (c.symm t) :=
    fun t => rfl
  have hx : ∀ t, D.zc ((D.flH.toOpenPartialHomeomorph.trans c).symm t) = D.swap.xc (c.symm t) :=
    fun t => by simp only [Dat.zc, hs, fl_fl]; rfl
  have hv : ∀ t, D.wc ((D.flH.toOpenPartialHomeomorph.trans c).symm t) = D.swap.vc (c.symm t) :=
    fun t => by simp only [Dat.wc, hs, fl_fl]; rfl
  have m1 : ∀ t, ((D.flH.toOpenPartialHomeomorph.trans c).symm t).1.1 ≠ 1 →
      (c.symm t).1.1 ≠ -1 := fun t h h' => h (by rw [hs]; simp [fl, h'])
  have m2 : ∀ t, ((D.flH.toOpenPartialHomeomorph.trans c).symm t).1.1 ≠ -1 →
      (c.symm t).1.1 ≠ 1 := fun t h h' => h (by rw [hs]; simp [fl, h'])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hz]; exact hc.hz.mono fun t h => ⟨ht t h.1, m1 t h.2⟩
  · simp only [hw]; exact hc.hw.mono fun t h => ⟨ht t h.1, m1 t h.2⟩
  · simp only [hx]; exact hc.hx.mono fun t h => ⟨ht t h.1, m2 t h.2⟩
  · simp only [hv]; exact hc.hv.mono fun t h => ⟨ht t h.1, m2 t h.2⟩
  · have hsrc : ∀ a ∈ (D.flH.toOpenPartialHomeomorph.trans c).source, D.flH a ∈ c.source :=
      fun a h => h.2
    rcases hc.val with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨fun a ha h => h1 (hsrc a ha) (by show -a.1.1 = 1; rw [h]; simp), ?_⟩
      exact h2.imp (fun h a ha => h _ (hsrc a ha)) (fun h a ha => h _ (hsrc a ha))
    · left
      refine ⟨fun a ha h => h1 (hsrc a ha) (by show -a.1.1 = -1; rw [h]), ?_⟩
      have e : ∀ a : D.C, fl (D.flH a).1 = a.1 := fun a => fl_fl _
      refine h2.imp (fun h a ha => ?_) (fun h a ha => ?_)
      · refine (h _ (hsrc a ha)).trans ?_
        simp only [Dat.zc, e]; rfl
      · refine (h _ (hsrc a ha)).trans ?_
        simp only [Dat.wc, e]; rfl

lemma Dat.exists_ch (D : Dat) (a : D.C) : ∃ c, D.IsCh c ∧ a ∈ c.source := by
  by_cases h : a.1.1 = 1
  · have h1 : (D.flH a).1.1 ≠ 1 := by show -a.1.1 ≠ 1; rw [h]; norm_num
    obtain ⟨c, hc, ha⟩ := exists_goodChart D.swap.q D.swap.hq D.swap.sq (D.swap.P0 (D.flH a))
    exact ⟨_, D.isCh_swap (D.swap.isCh_P0 hc), ⟨mem_univ _, h1, ha⟩⟩
  · obtain ⟨c, hc, ha⟩ := exists_goodChart D.q D.hq D.sq (D.P0 a)
    exact ⟨_, D.isCh_P0 hc, ⟨h, ha⟩⟩

noncomputable instance Dat.charted (D : Dat) : ChartedSpace ℂ D.C where
  atlas := {c | D.IsCh c}
  chartAt a := (D.exists_ch a).choose
  mem_chart_source a := (D.exists_ch a).choose_spec.2
  chart_mem_atlas a := (D.exists_ch a).choose_spec.1

/-- transition maps are holomorphic. -/
lemma Dat.trans_diff (D : Dat) {c c' : OpenPartialHomeomorph D.C ℂ} (h : D.IsCh c)
    (h' : D.IsCh c') :
    DifferentiableOn ℂ (fun t => c' (c.symm t)) (c.target ∩ c.symm ⁻¹' c'.source) := by
  rcases h'.val with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact (h.hx.mono fun t ht => ⟨ht.1, h1 ht.2⟩).congr fun t ht => h2 _ ht.2
  · exact (h.hv.mono fun t ht => ⟨ht.1, h1 ht.2⟩).congr fun t ht => h2 _ ht.2
  · exact (h.hz.mono fun t ht => ⟨ht.1, h1 ht.2⟩).congr fun t ht => h2 _ ht.2
  · exact (h.hw.mono fun t ht => ⟨ht.1, h1 ht.2⟩).congr fun t ht => h2 _ ht.2

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the surface. -/
abbrev Srf (A B : Dat) : Type := A.C × B.C

/-- product chart with values in `Plane`. -/
noncomputable def pch {A B : Dat} (c : OpenPartialHomeomorph A.C ℂ)
    (d : OpenPartialHomeomorph B.C ℂ) : OpenPartialHomeomorph (Srf A B) Plane :=
  (c.prod d).trans (Homeomorph.finTwoArrow (X := ℂ)).symm.toOpenPartialHomeomorph

lemma pch_apply {A B : Dat} (c : OpenPartialHomeomorph A.C ℂ) (d : OpenPartialHomeomorph B.C ℂ)
    (p : Srf A B) : pch c d p = ![c p.1, d p.2] := rfl

lemma pch_symm {A B : Dat} (c : OpenPartialHomeomorph A.C ℂ) (d : OpenPartialHomeomorph B.C ℂ)
    (z : Plane) : (pch c d).symm z = (c.symm (z 0), d.symm (z 1)) := rfl

lemma mem_pch_source {A B : Dat} {c : OpenPartialHomeomorph A.C ℂ}
    {d : OpenPartialHomeomorph B.C ℂ} {p : Srf A B} :
    p ∈ (pch c d).source ↔ p.1 ∈ c.source ∧ p.2 ∈ d.source := by
  simp [pch]

lemma mem_pch_target {A B : Dat} {c : OpenPartialHomeomorph A.C ℂ}
    {d : OpenPartialHomeomorph B.C ℂ} {z : Plane} :
    z ∈ (pch c d).target ↔ z 0 ∈ c.target ∧ z 1 ∈ d.target := by
  simp only [pch, OpenPartialHomeomorph.trans_target, mem_inter_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- the charted space on the product (a plain def: `A.C × B.C` also carries `ℂ × ℂ` charts). -/
noncomputable instance srfCharted (A B : Dat) : ChartedSpace Plane (Srf A B) where
  atlas := {e | ∃ c d, A.IsCh c ∧ B.IsCh d ∧ e = pch c d}
  chartAt p := pch (chartAt ℂ p.1) (chartAt ℂ p.2)
  mem_chart_source p := mem_pch_source.2 ⟨mem_chart_source ℂ p.1, mem_chart_source ℂ p.2⟩
  chart_mem_atlas p := ⟨_, _, chart_mem_atlas ℂ p.1, chart_mem_atlas ℂ p.2, rfl⟩

lemma isCh_chartAt (D : Dat) (a : D.C) : D.IsCh (chartAt ℂ a) := chart_mem_atlas ℂ a

lemma chartAt_srf {A B : Dat} (p : Srf A B) :
    chartAt Plane p = pch (chartAt ℂ p.1) (chartAt ℂ p.2) := rfl

/-- one-variable transition function. -/
noncomputable def Dat.tr (D : Dat) (a b : D.C) (t : ℂ) : ℂ :=
  chartAt ℂ b ((chartAt ℂ a).symm t)

lemma transition_srf {A B : Dat} (i j : Srf A B) (z : Plane) :
    transition i j z = ![A.tr i.1 j.1 (z 0), B.tr i.2 j.2 (z 1)] := rfl

lemma open_ov {D : Dat} (c c' : OpenPartialHomeomorph D.C ℂ) :
    IsOpen (c.target ∩ c.symm ⁻¹' c'.source) :=
  c.isOpen_inter_preimage_symm c'.open_source

lemma Dat.tr_diffAt (D : Dat) (a b : D.C) {x : D.C} (ha : x ∈ (chartAt ℂ a).source)
    (hb : x ∈ (chartAt ℂ b).source) : DifferentiableAt ℂ (D.tr a b) (chartAt ℂ a x) := by
  have h := D.trans_diff (isCh_chartAt D a) (isCh_chartAt D b)
  refine (h.differentiableAt ((open_ov _ _).mem_nhds ⟨(chartAt ℂ a).map_source ha, ?_⟩))
  show (chartAt ℂ a).symm (chartAt ℂ a x) ∈ (chartAt ℂ b).source
  rwa [(chartAt ℂ a).left_inv ha]

instance srfManifold (A B : Dat) : IsManifold 𝓘(ℂ, Plane) ∞ (Srf A B) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨c, d, hc, hd, rfl⟩ ⟨c', d', hc', hd', rfl⟩
  have e : ∀ z : Plane, ((pch c d).symm.trans (pch c' d')) z =
      ![c' (c.symm (z 0)), d' (d.symm (z 1))] := fun z => rfl
  have hs : ∀ z ∈ ((pch c d).symm.trans (pch c' d')).source,
      z 0 ∈ c.target ∩ c.symm ⁻¹' c'.source ∧ z 1 ∈ d.target ∩ d.symm ⁻¹' d'.source := by
    intro z hz
    have h1 := mem_pch_target.1 hz.1
    have h2 := mem_pch_source.1 hz.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have k1 : ContDiffOn ℂ ∞ (fun t => c' (c.symm t)) (c.target ∩ c.symm ⁻¹' c'.source) :=
    (A.trans_diff hc hc').contDiffOn (open_ov _ _)
  have k2 : ContDiffOn ℂ ∞ (fun t => d' (d.symm t)) (d.target ∩ d.symm ⁻¹' d'.source) :=
    (B.trans_diff hd hd').contDiffOn (open_ov _ _)
  have : ContDiffOn ℂ ∞ ((pch c d).symm.trans (pch c' d'))
      ((pch c d).symm.trans (pch c' d')).source := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact k1.comp (f := fun z : Plane => z 0) (by fun_prop) (fun z hz => (hs z hz).1)
    · exact k2.comp (f := fun z : Plane => z 1) (by fun_prop) (fun z hz => (hs z hz).2)
  simpa using this

/-- the determinant of the transition is the product of the one-variable derivatives. -/
lemma det_transition {A B : Dat} (i j x : Srf A B) (hi : x ∈ (chartAt Plane i).source)
    (hj : x ∈ (chartAt Plane j).source) :
    LinearMap.det (fderiv ℂ (transition i j) (chartAt Plane i x)).toLinearMap =
      deriv (A.tr i.1 j.1) (chartAt ℂ i.1 x.1) * deriv (B.tr i.2 j.2) (chartAt ℂ i.2 x.2) := by
  have h1 := (A.tr_diffAt i.1 j.1 (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1).hasDerivAt
  have h2 := (B.tr_diffAt i.2 j.2 (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2).hasDerivAt
  set z : Plane := chartAt Plane i x with hz
  have p0 : HasFDerivAt (fun z : Plane => z 0) (ContinuousLinearMap.proj (R := ℂ) 0) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
  have p1 : HasFDerivAt (fun z : Plane => z 1) (ContinuousLinearMap.proj (R := ℂ) 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
  have k1 := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 0) z h1 p0
  have k2 := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 1) z h2 p1
  have k : HasFDerivAt (transition i j) (ContinuousLinearMap.pi
      ![deriv (A.tr i.1 j.1) (chartAt ℂ i.1 x.1) • ContinuousLinearMap.proj (R := ℂ) 0,
        deriv (B.tr i.2 j.2) (chartAt ℂ i.2 x.2) • ContinuousLinearMap.proj (R := ℂ) 1]) z := by
    rw [hasFDerivAt_pi']
    intro l
    fin_cases l
    · exact k1
    · exact k2
  rw [k.fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate
open scoped ContDiff Manifold

/-- coordinates read in the chart `c`. -/
noncomputable def Dat.X (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) (t : ℂ) : ℂ := D.xc (c.symm t)
noncomputable def Dat.V (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) (t : ℂ) : ℂ := D.vc (c.symm t)

/-- the part of the chart in the patch `Z ≠ 0`. -/
def Dat.U (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) : Set ℂ :=
  c.target ∩ c.symm ⁻¹' {a | a.1.1 ≠ 1}

lemma Dat.isOpen_U (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) : IsOpen (D.U c) :=
  c.isOpen_inter_preimage_symm (isOpen_ne_fun (by fun_prop) continuous_const)

/-- coefficient of the holomorphic form `dx / v` in the chart `c`. -/
noncomputable def Dat.e0 (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) (t : ℂ) : ℂ :=
  if D.V c t = 0 then 2 * deriv (D.V c) t / deriv D.q (D.X c t) else deriv (D.X c) t / D.V c t

variable {D : Dat} {c c' : OpenPartialHomeomorph D.C ℂ}

lemma Dat.IsCh.dX (h : D.IsCh c) {t : ℂ} (ht : t ∈ D.U c) : DifferentiableAt ℂ (D.X c) t :=
  h.hx.differentiableAt ((D.isOpen_U c).mem_nhds ht)

lemma Dat.IsCh.dV (h : D.IsCh c) {t : ℂ} (ht : t ∈ D.U c) : DifferentiableAt ℂ (D.V c) t :=
  h.hv.differentiableAt ((D.isOpen_U c).mem_nhds ht)

lemma Dat.eqn {t : ℂ} (ht : t ∈ D.U c) : D.V c t ^ 2 = D.q (D.X c t) := (D.pt _ ht.2).1

/-- `2 v dv = q'(x) dx`. -/
lemma Dat.IsCh.rel (h : D.IsCh c) {t : ℂ} (ht : t ∈ D.U c) :
    2 * D.V c t * deriv (D.V c) t = deriv D.q (D.X c t) * deriv (D.X c) t := by
  have h1 : HasDerivAt (fun t => D.V c t ^ 2) (2 * D.V c t * deriv (D.V c) t) t := by
    simpa using (h.dV ht).hasDerivAt.fun_pow 2
  have h2 : HasDerivAt (fun t => D.q (D.X c t)) (deriv D.q (D.X c t) * deriv (D.X c) t) t :=
    (D.hq _).hasDerivAt.comp t (h.dX ht).hasDerivAt
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [(D.isOpen_U c).mem_nhds ht] with s hs using Dat.eqn hs

/-- away from the zeros of `q'` the second formula is always valid. -/
lemma Dat.IsCh.e0_eq (h : D.IsCh c) {t : ℂ} (ht : t ∈ D.U c) (hq : deriv D.q (D.X c t) ≠ 0) :
    D.e0 c t = 2 * deriv (D.V c) t / deriv D.q (D.X c t) := by
  unfold Dat.e0
  split_ifs with h0
  · rfl
  · rw [div_eq_div_iff h0 hq]; linear_combination -h.rel ht

lemma Dat.q'_ne {t : ℂ} (ht : t ∈ D.U c) (h0 : D.V c t = 0) : deriv D.q (D.X c t) ≠ 0 :=
  D.sq _ (by rw [← Dat.eqn ht, h0]; simp)

lemma Dat.IsCh.e0_diff (h : D.IsCh c) : DifferentiableOn ℂ (D.e0 c) (D.U c) := by
  intro t ht
  have ho := (D.isOpen_U c).mem_nhds ht
  have hX' : DifferentiableAt ℂ (deriv (D.X c)) t := (h.hx.deriv (D.isOpen_U c)).differentiableAt ho
  have hV' : DifferentiableAt ℂ (deriv (D.V c)) t := (h.hv.deriv (D.isOpen_U c)).differentiableAt ho
  apply DifferentiableAt.differentiableWithinAt
  by_cases h0 : D.V c t = 0
  · have hq0 := Dat.q'_ne ht h0
    have hq' : DifferentiableAt ℂ (fun t => deriv D.q (D.X c t)) t :=
      ((D.hq.deriv) _).comp t (h.dX ht)
    refine ((hV'.const_mul 2).div hq' hq0).congr_of_eventuallyEq ?_
    filter_upwards [ho, hq'.continuousAt.eventually_ne hq0] with s hs hs' using h.e0_eq hs hs'
  · refine (hX'.div (h.dV ht) h0).congr_of_eventuallyEq ?_
    filter_upwards [(h.dV ht).continuousAt.eventually_ne h0] with s hs
    simp only [Dat.e0, hs, if_false]; rfl

/-- change of chart. -/
lemma Dat.IsCh.e0_trans (h : D.IsCh c) (h' : D.IsCh c') {a : D.C} (ha : a ∈ c.source)
    (ha' : a ∈ c'.source) (h1 : a.1.1 ≠ 1) :
    D.e0 c (c a) = D.e0 c' (c' a) * deriv (fun t => c' (c.symm t)) (c a) := by
  have hs : c.symm (c a) = a := c.left_inv ha
  have hs' : c'.symm (c' a) = a := c'.left_inv ha'
  have hU : c a ∈ D.U c := ⟨c.map_source ha, by show (c.symm (c a)).1.1 ≠ 1; rwa [hs]⟩
  have hU' : c' a ∈ D.U c' := ⟨c'.map_source ha', by show (c'.symm (c' a)).1.1 ≠ 1; rwa [hs']⟩
  have hO : c.target ∩ c.symm ⁻¹' c'.source ∈ 𝓝 (c a) :=
    (c.isOpen_inter_preimage_symm c'.open_source).mem_nhds
      ⟨c.map_source ha, by show c.symm (c a) ∈ c'.source; rwa [hs]⟩
  have hd := ((D.trans_diff h h').differentiableAt hO).hasDerivAt
  have eX : D.X c =ᶠ[𝓝 (c a)] fun t => D.X c' (c' (c.symm t)) := by
    filter_upwards [hO] with t ht
    simp only [Dat.X, c'.left_inv ht.2]
  have eV : D.V c =ᶠ[𝓝 (c a)] fun t => D.V c' (c' (c.symm t)) := by
    filter_upwards [hO] with t ht
    simp only [Dat.V, c'.left_inv ht.2]
  have x0 : D.X c (c a) = D.X c' (c' a) := by simp only [Dat.X, hs, hs']
  have v0 : D.V c (c a) = D.V c' (c' a) := by simp only [Dat.V, hs, hs']
  have dX : deriv (D.X c) (c a) = deriv (D.X c') (c' a) * deriv (fun t => c' (c.symm t)) (c a) := by
    rw [eX.deriv_eq]
    exact (HasDerivAt.comp (h₂ := D.X c') (c a) (by rw [hs]; exact (h'.dX hU').hasDerivAt) hd).deriv
  have dV : deriv (D.V c) (c a) = deriv (D.V c') (c' a) * deriv (fun t => c' (c.symm t)) (c a) := by
    rw [eV.deriv_eq]
    exact (HasDerivAt.comp (h₂ := D.V c') (c a) (by rw [hs]; exact (h'.dV hU').hasDerivAt) hd).deriv
  unfold Dat.e0
  rw [v0, x0, dX, dV]
  split_ifs <;> ring

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate
open scoped ContDiff Manifold

variable {D : Dat} {c c' : OpenPartialHomeomorph D.C ℂ}

/-- the same chart, seen on the swapped curve. -/
noncomputable def Dat.sw (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) :
    OpenPartialHomeomorph D.swap.C ℂ :=
  D.swap.flH.toOpenPartialHomeomorph.trans (show OpenPartialHomeomorph D.swap.swap.C ℂ from c)

lemma Dat.IsCh.sw (h : D.IsCh c) : D.swap.IsCh (D.sw c) := D.swap.isCh_swap h

lemma Dat.sw_symm (t : ℂ) : ((D.sw c).symm t).1 = fl (c.symm t).1 := rfl

lemma Dat.sw_target : (D.sw c).target = c.target := by
  show c.target ∩ _ ⁻¹' univ = _
  simp

lemma Dat.sw_apply (a : D.C) : D.sw c (D.flH a) = c a := by
  show c ⟨fl (fl a.1), _⟩ = c a
  congr 1; exact Subtype.ext (fl_fl _)

lemma Dat.sw_source {a : D.C} (h : a ∈ c.source) : D.flH a ∈ (D.sw c).source := by
  refine ⟨mem_univ _, ?_⟩
  show (⟨fl (fl a.1), _⟩ : D.C) ∈ c.source
  have e : (⟨fl (fl a.1), D.swap.swap_mem (D.swap_mem a.2)⟩ : D.C) = a := Subtype.ext (fl_fl _)
  exact (congrArg (· ∈ c.source) e).mpr h

lemma Dat.mem_U_sw {t : ℂ} (ht : t ∈ c.target) (h : (c.symm t).1.1 ≠ -1) :
    t ∈ D.swap.U (D.sw c) :=
  ⟨by rw [Dat.sw_target]; exact ht, by
    show ((D.sw c).symm t).1.1 ≠ 1
    rw [Dat.sw_symm]; intro h'; apply h
    have : -(c.symm t).1.1 = 1 := h'
    linarith⟩

lemma Dat.XV_sw {t : ℂ} (h1 : (c.symm t).1.1 ≠ 1) (h2 : (c.symm t).1.1 ≠ -1) :
    D.X c t ≠ 0 ∧ D.swap.X (D.sw c) t = (D.X c t)⁻¹ ∧
      D.swap.V (D.sw c) t = D.V c t / D.X c t ^ D.n := D.overlap _ h1 h2

/-- `dx / v = - z^(n-2) dz / w`. -/
lemma Dat.IsCh.e0_e1 (hn : 2 ≤ D.n) (h : D.IsCh c) {t : ℂ} (ht : t ∈ c.target)
    (h1 : (c.symm t).1.1 ≠ 1) (h2 : (c.symm t).1.1 ≠ -1) :
    D.swap.e0 (D.sw c) t = -D.X c t ^ (D.n - 2) * D.e0 c t := by
  have hU : t ∈ D.U c := ⟨ht, h1⟩
  have hU' := Dat.mem_U_sw ht h2
  obtain ⟨hx, eZ, eW⟩ := Dat.XV_sw h1 h2
  have ho : ∀ᶠ s in 𝓝 t, s ∈ D.U c ∧ s ∈ D.swap.U (D.sw c) :=
    Filter.Eventually.and ((D.isOpen_U c).mem_nhds hU) ((D.swap.isOpen_U _).mem_nhds hU')
  have ho' : ∀ᶠ s in 𝓝 t, D.swap.X (D.sw c) s = (D.X c s)⁻¹ ∧
      D.swap.V (D.sw c) s = D.V c s / D.X c s ^ D.n := by
    filter_upwards [ho] with s hs
    refine (Dat.XV_sw hs.1.2 ?_).2
    intro h'
    apply hs.2.2
    show -(c.symm s).1.1 = 1
    rw [h']; norm_num
  have dX := (h.dX hU).hasDerivAt
  have dV := (h.dV hU).hasDerivAt
  have dZ : deriv (D.swap.X (D.sw c)) t = -deriv (D.X c) t / D.X c t ^ 2 := by
    have e : D.swap.X (D.sw c) =ᶠ[𝓝 t] fun s => (D.X c s)⁻¹ := ho'.mono fun s hs => hs.1
    rw [e.deriv_eq]
    exact (dX.fun_inv hx).deriv
  obtain ⟨m, hm⟩ : ∃ m, D.n = m + 2 := ⟨D.n - 2, by omega⟩
  unfold Dat.e0
  by_cases h0 : D.V c t = 0
  · have w0 : D.swap.V (D.sw c) t = 0 := by rw [eW, h0, zero_div]
    rw [if_pos w0, if_pos h0]
    have dW : deriv (D.swap.V (D.sw c)) t = deriv (D.V c) t / D.X c t ^ D.n := by
      have e : D.swap.V (D.sw c) =ᶠ[𝓝 t] fun s => D.V c s / D.X c s ^ D.n :=
        ho'.mono fun s hs => hs.2
      rw [e.deriv_eq]
      have := (dV.fun_div (dX.fun_pow D.n) (pow_ne_zero _ hx)).deriv
      rw [this, h0]; field_simp; ring
    have hq0 : deriv D.q (D.X c t) ≠ 0 := Dat.q'_ne hU h0
    have hr0 : deriv D.r (D.X c t)⁻¹ ≠ 0 := by
      have := Dat.q'_ne hU' w0
      rwa [eZ] at this
    have hrz : D.r (D.X c t)⁻¹ = 0 := by
      have := Dat.eqn hU'
      rw [w0, eZ] at this
      exact this.symm.trans (by norm_num)
    have hq : deriv D.q (D.X c t) = -deriv D.r (D.X c t)⁻¹ * D.X c t ^ (2 * D.n) / D.X c t ^ 2 := by
      have e : D.q =ᶠ[𝓝 (D.X c t)] fun x => D.r x⁻¹ * x ^ (2 * D.n) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with x hx' using (D.rev x hx').symm
      rw [e.deriv_eq]
      have k1 : HasDerivAt (fun x : ℂ => D.r x⁻¹) (deriv D.r (D.X c t)⁻¹ *
          (-(D.X c t ^ 2)⁻¹)) (D.X c t) :=
        (D.hr _).hasDerivAt.comp (D.X c t) (hasDerivAt_inv hx)
      rw [(k1.fun_mul (hasDerivAt_pow (2 * D.n) (D.X c t))).deriv, hrz]
      field_simp; ring
    show 2 * deriv (D.swap.V (D.sw c)) t / deriv D.r (D.swap.X (D.sw c) t) = _
    rw [eZ, dW, hq, hm]
    simp only [Nat.add_sub_cancel]
    field_simp; ring
  · have w0 : D.swap.V (D.sw c) t ≠ 0 := by
      rw [eW]; exact div_ne_zero h0 (pow_ne_zero _ hx)
    rw [if_neg w0, if_neg h0, dZ, eW, hm]
    simp only [Nat.add_sub_cancel]
    field_simp; ring

/-- coefficient of the holomorphic form `x^k dx / v` in the chart `c`, for `k ≤ n - 2`. -/
noncomputable def Dat.om (D : Dat) (k : ℕ) (c : OpenPartialHomeomorph D.C ℂ) (t : ℂ) : ℂ :=
  if (c.symm t).1.1 = 1 then -D.swap.X (D.sw c) t ^ (D.n - 2 - k) * D.swap.e0 (D.sw c) t
  else D.X c t ^ k * D.e0 c t

lemma Dat.IsCh.om_eq (h : D.IsCh c) {k : ℕ} (hk : k + 2 ≤ D.n) {t : ℂ} (ht : t ∈ c.target)
    (h2 : (c.symm t).1.1 ≠ -1) :
    D.om k c t = -D.swap.X (D.sw c) t ^ (D.n - 2 - k) * D.swap.e0 (D.sw c) t := by
  unfold Dat.om
  split_ifs with h1
  · rfl
  · obtain ⟨hx, eZ, _⟩ := Dat.XV_sw h1 h2
    rw [h.e0_e1 (by omega) ht h1 h2, eZ]
    have : D.X c t ^ (D.n - 2) = D.X c t ^ (D.n - 2 - k) * D.X c t ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [this, inv_pow]; field_simp

lemma Dat.IsCh.om_diff (h : D.IsCh c) {k : ℕ} (hk : k + 2 ≤ D.n) :
    DifferentiableOn ℂ (D.om k c) c.target := by
  intro t ht
  apply DifferentiableAt.differentiableWithinAt
  by_cases h1 : (c.symm t).1.1 = 1
  · have hU : t ∈ D.swap.U (D.sw c) := Dat.mem_U_sw ht (by rw [h1]; norm_num)
    have ho := (D.swap.isOpen_U (D.sw c)).mem_nhds hU
    refine ((((h.sw.dX hU).pow (D.n - 2 - k)).neg).mul
      (h.sw.e0_diff.differentiableAt ho)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with s hs
    refine h.om_eq hk (by rw [← Dat.sw_target]; exact hs.1) ?_
    intro h'; apply hs.2
    show -(c.symm s).1.1 = 1
    rw [h']; norm_num
  · have hU : t ∈ D.U c := ⟨ht, h1⟩
    have ho := (D.isOpen_U c).mem_nhds hU
    refine (((h.dX hU).pow k).mul (h.e0_diff.differentiableAt ho)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with s hs
    have : (c.symm s).1.1 ≠ 1 := hs.2
    simp only [Dat.om, this, if_false]; rfl

lemma Dat.IsCh.om_trans (h : D.IsCh c) (h' : D.IsCh c') {k : ℕ} {a : D.C}
    (ha : a ∈ c.source) (ha' : a ∈ c'.source) :
    D.om k c (c a) = D.om k c' (c' a) * deriv (fun t => c' (c.symm t)) (c a) := by
  have hs : c.symm (c a) = a := c.left_inv ha
  have hs' : c'.symm (c' a) = a := c'.left_inv ha'
  unfold Dat.om
  rw [hs, hs']
  split_ifs with h1
  · have := h.sw.e0_trans h'.sw (Dat.sw_source ha) (Dat.sw_source ha')
      (by show -a.1.1 ≠ 1; rw [h1]; norm_num)
    rw [Dat.sw_apply, Dat.sw_apply] at this
    have e : (fun t => D.sw c' ((D.sw c).symm t)) = fun t => c' (c.symm t) := by
      funext t; exact Dat.sw_apply _
    rw [e] at this
    have x0 : D.swap.X (D.sw c) (c a) = D.swap.X (D.sw c') (c' a) := by
      show D.zc (c.symm (c a)) = D.zc (c'.symm (c' a))
      rw [hs, hs']
    rw [this, x0]; ring
  · have x0 : D.X c (c a) = D.X c' (c' a) := by simp only [Dat.X, hs, hs']
    rw [h.e0_trans h' ha ha' h1, x0]; ring

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

lemma Dat.IsCh.e0_ne {D : Dat} {c : OpenPartialHomeomorph D.C ℂ} (h : D.IsCh c) {t : ℂ}
    (ht : t ∈ D.U c) : D.e0 c t ≠ 0 := by
  set a := c.symm t with ha
  have h1 : a.1.1 ≠ 1 := ht.2
  obtain ⟨g, hg, hga⟩ := exists_goodChart D.q D.hq D.sq (D.P0 a)
  set c' := D.P0.trans g with hc'
  have h' : D.IsCh c' := D.isCh_P0 hg
  have ha' : a ∈ c'.source := ⟨h1, hga⟩
  have hs' : c'.symm (c' a) = a := c'.left_inv ha'
  have hU' : c' a ∈ D.U c' :=
    ⟨c'.map_source ha', by show (c'.symm (c' a)).1.1 ≠ 1; rwa [hs']⟩
  have hsx : ∀ t, D.X c' t = (g.symm t).1.1 := fun t => by
    show (ps D.n (io D.n (g.symm t).1)).1 = _
    rw [ps_io]
  have hsv : ∀ t, D.V c' t = (g.symm t).1.2 := fun t => by
    show (ps D.n (io D.n (g.symm t).1)).2 = _
    rw [ps_io]
  have hgt : ∀ s ∈ D.U c', s ∈ g.target := fun s hs => hs.1.1
  have key : D.e0 c' (c' a) ≠ 0 := by
    have hrel := h'.rel hU'
    have hev := (D.isOpen_U c').mem_nhds hU'
    rcases hg.or with hor | hor
    · have e : D.X c' =ᶠ[𝓝 (c' a)] id := by
        filter_upwards [hev] with s hs
        rw [hsx, ← hor, g.right_inv (hgt s hs)]; rfl
      have d : deriv (D.X c') (c' a) = 1 := by rw [e.deriv_eq]; exact deriv_id _
      rw [d, mul_one] at hrel
      unfold Dat.e0
      split_ifs with h0
      · exact absurd (by rw [← hrel, h0]; ring) (Dat.q'_ne hU' h0)
      · rw [d]; exact one_div_ne_zero h0
    · have e : D.V c' =ᶠ[𝓝 (c' a)] id := by
        filter_upwards [hev] with s hs
        rw [hsv, ← hor, g.right_inv (hgt s hs)]; rfl
      have d : deriv (D.V c') (c' a) = 1 := by rw [e.deriv_eq]; exact deriv_id _
      rw [d, mul_one] at hrel
      unfold Dat.e0
      split_ifs with h0
      · rw [d]; exact div_ne_zero (by norm_num) (Dat.q'_ne hU' h0)
      · refine div_ne_zero (fun h2 => ?_) h0
        rw [h2, mul_zero] at hrel
        exact h0 (by simpa using hrel)
  have ha0 : a ∈ c.source := c.map_target ht.1
  have := h'.e0_trans h ha' ha0 h1
  rw [this] at key
  have hca : c a = t := c.right_inv ht.1
  rw [hca] at key
  exact left_ne_zero_of_mul key

lemma diag_fderiv {f g : ℂ → ℂ} {f' g' : ℂ} {z : Plane} (h1 : HasDerivAt f f' (z 0))
    (h2 : HasDerivAt g g' (z 1)) :
    LinearMap.det (fderiv ℂ (fun w : Plane => ![f (w 0), g (w 1)]) z).toLinearMap = f' * g' := by
  have p0 : HasFDerivAt (fun z : Plane => z 0) (ContinuousLinearMap.proj (R := ℂ) 0) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
  have p1 : HasFDerivAt (fun z : Plane => z 1) (ContinuousLinearMap.proj (R := ℂ) 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
  have k1 := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 0) z h1 p0
  have k2 := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 1) z h2 p1
  have k : HasFDerivAt (fun w : Plane => ![f (w 0), g (w 1)]) (ContinuousLinearMap.pi
      ![f' • ContinuousLinearMap.proj (R := ℂ) 0, g' • ContinuousLinearMap.proj (R := ℂ) 1]) z := by
    rw [hasFDerivAt_pi']
    intro l
    fin_cases l
    · exact k1
    · exact k2
  rw [k.fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]

/-- the holomorphic 2-form `x^k dx/v ∧ x'^l dx'/v'`. -/
noncomputable def ff (A B : Dat) (k l : ℕ) (i : Srf A B) (z : Plane) : ℂ :=
  A.om k (chartAt ℂ i.1) (z 0) * B.om l (chartAt ℂ i.2) (z 1)

lemma pluri_ff {A B : Dat} {k l : ℕ} (hk : k + 2 ≤ A.n) (hl : l + 2 ≤ B.n) :
    Pluricanonical 1 (ff A B k l) := by
  refine ⟨fun i => ?_, fun i j x hi hj => ?_⟩
  · refine DifferentiableOn.mul ?_ ?_
    · exact ((isCh_chartAt A i.1).om_diff hk).comp (f := fun z : Plane => z 0) (by fun_prop)
        (fun z hz => (mem_pch_target.1 hz).1)
    · exact ((isCh_chartAt B i.2).om_diff hl).comp (f := fun z : Plane => z 1) (by fun_prop)
        (fun z hz => (mem_pch_target.1 hz).2)
  · rw [det_transition i j x hi hj, pow_one]
    have h1 := (isCh_chartAt A i.1).om_trans (isCh_chartAt A j.1) (k := k)
      (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1
    have h2 := (isCh_chartAt B i.2).om_trans (isCh_chartAt B j.2) (k := l)
      (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2
    show A.om k _ (chartAt ℂ i.1 x.1) * B.om l _ (chartAt ℂ i.2 x.2) =
      A.om k _ (chartAt ℂ j.1 x.1) * B.om l _ (chartAt ℂ j.2 x.2) * _
    rw [h1, h2]
    show _ = _ * (deriv (fun t => chartAt ℂ j.1 ((chartAt ℂ i.1).symm t)) _ *
      deriv (fun t => chartAt ℂ j.2 ((chartAt ℂ i.2).symm t)) _)
    ring

/-- a point of the affine part with `v ≠ 0`, read in its chart. -/
lemma Dat.nice_pt (D : Dat) {x₀ : ℂ} (h : D.q x₀ ≠ 0) : ∃ a : D.C,
    chartAt ℂ a a ∈ D.U (chartAt ℂ a) ∧ D.V (chartAt ℂ a) (chartAt ℂ a a) ≠ 0 := by
  let a : D.C := ⟨io D.n (x₀, D.q x₀ ^ (1 / 2 : ℂ)), Or.inl ⟨_, cpow_half_sq _, rfl⟩⟩
  have hs : (chartAt ℂ a).symm (chartAt ℂ a a) = a :=
    (chartAt ℂ a).left_inv (mem_chart_source ℂ a)
  refine ⟨a, ⟨mem_chart_target ℂ a, ?_⟩, ?_⟩
  · show ((chartAt ℂ a).symm (chartAt ℂ a a)).1.1 ≠ 1
    rw [hs]
    exact io_ne _ _
  · show (ps D.n ((chartAt ℂ a).symm (chartAt ℂ a a)).1).2 ≠ 0
    rw [hs, ps_io]
    intro h0
    apply h
    have := cpow_half_sq (D.q x₀)
    simp only at h0
    rw [← this, h0]; ring

lemma generalType_srf {A B : Dat} (hA : 3 ≤ A.n) (hB : 3 ≤ B.n) {x₀ y₀ : ℂ}
    (hx : A.q x₀ ≠ 0) (hy : B.q y₀ ≠ 0) : GeneralType (Srf A B) := by
  obtain ⟨a, ha, hav⟩ := A.nice_pt hx
  obtain ⟨b, hb, hbv⟩ := B.nice_pt hy
  have cA := isCh_chartAt A a
  have cB := isCh_chartAt B b
  refine ⟨1, ff A B 0 0, ![ff A B 1 0, ff A B 0 1], one_pos, pluri_ff (by omega) (by omega), ?_,
    (a, b), ![chartAt ℂ a a, chartAt ℂ b b], ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact pluri_ff (by omega) (by omega)
    · exact pluri_ff (by omega) (by omega)
  · exact mem_pch_target.2 ⟨ha.1, hb.1⟩
  · have o1 : A.om 0 (chartAt ℂ a) (chartAt ℂ a a) = A.e0 (chartAt ℂ a) (chartAt ℂ a a) := by
      have : ((chartAt ℂ a).symm (chartAt ℂ a a)).1.1 ≠ 1 := ha.2
      rw [Dat.om, if_neg this, pow_zero, one_mul]
    have o2 : B.om 0 (chartAt ℂ b) (chartAt ℂ b b) = B.e0 (chartAt ℂ b) (chartAt ℂ b b) := by
      have : ((chartAt ℂ b).symm (chartAt ℂ b b)).1.1 ≠ 1 := hb.2
      rw [Dat.om, if_neg this, pow_zero, one_mul]
    show A.om 0 (chartAt ℂ a) (chartAt ℂ a a) * B.om 0 (chartAt ℂ b) (chartAt ℂ b b) ≠ 0
    rw [o1, o2]
    exact mul_ne_zero (cA.e0_ne ha) (cB.e0_ne hb)
  · set z : Plane := ![chartAt ℂ a a, chartAt ℂ b b] with hz
    have n1 : ∀ᶠ w : Plane in 𝓝 z, w 0 ∈ A.U (chartAt ℂ a) :=
      (continuous_apply 0).continuousAt.eventually_mem ((A.isOpen_U _).mem_nhds ha)
    have n2 : ∀ᶠ w : Plane in 𝓝 z, w 1 ∈ B.U (chartAt ℂ b) :=
      (continuous_apply 1).continuousAt.eventually_mem ((B.isOpen_U _).mem_nhds hb)
    have e : (fun w : Plane => fun j : Fin 2 =>
        (![ff A B 1 0, ff A B 0 1] : Fin 2 → Srf A B → Plane → ℂ) j (a, b) w / ff A B 0 0 (a, b) w)
        =ᶠ[𝓝 z] fun w => ![A.X (chartAt ℂ a) (w 0), B.X (chartAt ℂ b) (w 1)] := by
      filter_upwards [n1, n2] with w h1 h2
      have e1 := cA.e0_ne h1
      have e2 := cB.e0_ne h2
      have q1 : ((chartAt ℂ a).symm (w 0)).1.1 ≠ 1 := h1.2
      have q2 : ((chartAt ℂ b).symm (w 1)).1.1 ≠ 1 := h2.2
      funext j; fin_cases j
      · simp [ff, Dat.om, q1, q2]; field_simp
      · simp [ff, Dat.om, q1, q2]; field_simp
    rw [e.fderiv_eq, diag_fderiv (f := A.X (chartAt ℂ a)) (g := B.X (chartAt ℂ b)) (z := z)
      (cA.dX ha).hasDerivAt (cB.dX hb).hasDerivAt]
    have d1 := cA.e0_ne ha
    have d2 := cB.e0_ne hb
    unfold Dat.e0 at d1 d2
    rw [if_neg hav] at d1
    rw [if_neg hbv] at d2
    exact mul_ne_zero (fun h => d1 (by rw [h, zero_div])) (fun h => d2 (by rw [h, zero_div]))

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the area form of the `k`-th coordinate line. -/
noncomputable def dA (k : Fin 2) : TwoForm where
  toFun m := (conj (m 0 k) * m 1 k).im
  map_update_add' m i x y := by
    fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' m i c x := by
    fin_cases i <;> simp [Function.update] <;> ring
  map_eq_zero_of_eq' v i j h hij := by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    simp only [h01]
    simp [mul_comm]
  cont := by fun_prop

lemma dA_apply (k : Fin 2) (m : Fin 2 → Plane) : dA k m = (conj (m 0 k) * m 1 k).im := rfl

/-- density of the Kahler form of a curve. -/
noncomputable def Dat.la (D : Dat) (c : OpenPartialHomeomorph D.C ℂ) (t : ℂ) : ℝ :=
  Complex.normSq (D.om 0 c t) + Complex.normSq (D.om (D.n - 2) c t)

lemma Dat.IsCh.la_pos {D : Dat} {c : OpenPartialHomeomorph D.C ℂ} (h : D.IsCh c) {t : ℂ}
    (ht : t ∈ c.target) : 0 < D.la c t := by
  unfold Dat.la
  by_cases h1 : (c.symm t).1.1 = 1
  · refine add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 ?_)
    rw [Dat.om, if_pos h1, Nat.sub_self, pow_zero]
    have := h.sw.e0_ne (Dat.mem_U_sw ht (by rw [h1]; norm_num))
    simpa using this
  · refine add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 ?_) (Complex.normSq_nonneg _)
    rw [Dat.om, if_neg h1, pow_zero, one_mul]
    exact h.e0_ne ⟨ht, h1⟩

lemma Dat.IsCh.la_smooth {D : Dat} (hn : 2 ≤ D.n) {c : OpenPartialHomeomorph D.C ℂ}
    (h : D.IsCh c) : ContDiffOn ℝ ∞ (D.la c) c.target := by
  have k : ∀ k, k + 2 ≤ D.n → ContDiffOn ℝ ∞ (fun t => Complex.normSq (D.om k c t)) c.target := by
    intro k hk
    have h1 : ContDiffOn ℂ ∞ (D.om k c) c.target := (h.om_diff hk).contDiffOn c.open_target
    have h2 := h1.restrict_scalars ℝ
    have h3 : ContDiffOn ℝ ∞ (fun t => (D.om k c t).re ^ 2 + (D.om k c t).im ^ 2) c.target :=
      ((Complex.reCLM.contDiff.comp_contDiffOn h2).pow 2).add
        ((Complex.imCLM.contDiff.comp_contDiffOn h2).pow 2)
    refine h3.congr fun t _ => ?_
    rw [Complex.normSq_apply]; ring
  exact (k 0 (by omega)).add (k (D.n - 2) (by omega))

lemma Dat.IsCh.la_trans {D : Dat} {c c' : OpenPartialHomeomorph D.C ℂ} (h : D.IsCh c)
    (h' : D.IsCh c') {a : D.C} (ha : a ∈ c.source) (ha' : a ∈ c'.source) :
    D.la c (c a) = D.la c' (c' a) * Complex.normSq (deriv (fun t => c' (c.symm t)) (c a)) := by
  unfold Dat.la
  rw [h.om_trans h' ha ha', h.om_trans h' (k := D.n - 2) ha ha', Complex.normSq_mul,
    Complex.normSq_mul]
  ring

/-- the Kahler form `N ω_A + ω_B`. -/
noncomputable def WW (A B : Dat) (N : ℝ) (i : Srf A B) (z : Plane) : TwoForm :=
  (N * A.la (chartAt ℂ i.1) (z 0)) • dA 0 + B.la (chartAt ℂ i.2) (z 1) • dA 1

lemma WW_apply (A B : Dat) (N : ℝ) (i : Srf A B) (z v w : Plane) :
    WW A B N i z ![v, w] = N * A.la (chartAt ℂ i.1) (z 0) * (conj (v 0) * w 0).im +
      B.la (chartAt ℂ i.2) (z 1) * (conj (v 1) * w 1).im := rfl

/-- a density depending on one coordinate only gives a closed form. -/
lemma closed_part (k : Fin 2) (f : ℂ → ℝ) (z : Plane) (hf : DifferentiableAt ℝ f (z k)) :
    HasFDerivAt (fun z : Plane => f (z k) • dA k)
      (((fderiv ℝ f (z k)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k)).smulRight
        (dA k)) z ∧
    ContinuousAlternatingMap.alternatizeUncurryFin
      (((fderiv ℝ f (z k)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k)).smulRight
        (dA k)) = 0 := by
  constructor
  · have p : HasFDerivAt (fun z : Plane => z k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).hasFDerivAt
    exact (hf.hasFDerivAt.comp z p).smul_const (dA k)
  · ext v
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hl : ∀ u : ℂ, fderiv ℝ f (z k) u =
        u.re * fderiv ℝ f (z k) 1 + u.im * fderiv ℝ f (z k) Complex.I := by
      intro u
      conv_lhs => rw [← Complex.re_add_im u]
      have : ((u.re : ℂ) + u.im * Complex.I) = u.re • (1 : ℂ) + u.im • Complex.I := by simp
      rw [this, map_add, map_smul, map_smul]; rfl
    refine (Fin.sum_univ_three _).trans ?_
    simp only [ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply, dA_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fin.removeNth]
    rw [hl (v 0 k), hl (v 1 k), hl (v 2 k)]
    simp [Fin.succAbove]
    ring

lemma kahler_srf {A B : Dat} (hA : 2 ≤ A.n) (hB : 2 ≤ B.n) {N : ℝ} (hN : 0 < N) :
    Kahler (WW A B N) := by
  have cA := fun i : Srf A B => isCh_chartAt A i.1
  have cB := fun i : Srf A B => isCh_chartAt B i.2
  refine ⟨fun i => ?_, fun i j x hi hj => ?_, fun i z hz => ⟨?_, ?_, ?_⟩⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : Plane => A.la (chartAt ℂ i.1) (z 0)) (chartAt Plane i).target :=
      ((cA i).la_smooth hA).comp (f := fun z : Plane => z 0) (by fun_prop)
        (fun z hz => (mem_pch_target.1 hz).1)
    have h2 : ContDiffOn ℝ ∞ (fun z : Plane => B.la (chartAt ℂ i.2) (z 1)) (chartAt Plane i).target :=
      ((cB i).la_smooth hB).comp (f := fun z : Plane => z 1) (by fun_prop)
        (fun z hz => (mem_pch_target.1 hz).2)
    exact ((contDiffOn_const.mul h1).smul contDiffOn_const).add (h2.smul contDiffOn_const)
  · have h1 := (A.tr_diffAt i.1 j.1 (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1).hasDerivAt
    have h2 := (B.tr_diffAt i.2 j.2 (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2).hasDerivAt
    set z : Plane := chartAt Plane i x with hz
    have p0 : HasFDerivAt (fun z : Plane => z 0) (ContinuousLinearMap.proj (R := ℂ) 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
    have p1 : HasFDerivAt (fun z : Plane => z 1) (ContinuousLinearMap.proj (R := ℂ) 1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
    have k1 := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 0) z h1 p0
    have k2 := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 1) z h2 p1
    have k : HasFDerivAt (transition i j) (ContinuousLinearMap.pi
        ![deriv (A.tr i.1 j.1) (chartAt ℂ i.1 x.1) • ContinuousLinearMap.proj (R := ℂ) 0,
          deriv (B.tr i.2 j.2) (chartAt ℂ i.2 x.2) • ContinuousLinearMap.proj (R := ℂ) 1]) z := by
      rw [hasFDerivAt_pi']
      intro l
      fin_cases l
      · exact k1
      · exact k2
    rw [(k.restrictScalars ℝ).fderiv]
    have l1 := (cA i).la_trans (cA j) (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1
    have l2 := (cB i).la_trans (cB j) (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2
    ext m
    show N * A.la _ (chartAt ℂ i.1 x.1) * (conj (m 0 0) * m 1 0).im +
        B.la _ (chartAt ℂ i.2 x.2) * (conj (m 0 1) * m 1 1).im =
      N * A.la _ (chartAt ℂ j.1 x.1) * (conj (deriv (A.tr i.1 j.1) (chartAt ℂ i.1 x.1) * m 0 0) *
          (deriv (A.tr i.1 j.1) (chartAt ℂ i.1 x.1) * m 1 0)).im +
        B.la _ (chartAt ℂ j.2 x.2) * (conj (deriv (B.tr i.2 j.2) (chartAt ℂ i.2 x.2) * m 0 1) *
          (deriv (B.tr i.2 j.2) (chartAt ℂ i.2 x.2) * m 1 1)).im
    have aux : ∀ d u v : ℂ, (conj (d * u) * (d * v)).im = Complex.normSq d * (conj u * v).im := by
      intro d u v
      simp [Complex.normSq_apply]; ring
    rw [aux, aux, l1, l2]
    show _ = N * _ * (Complex.normSq (deriv (fun t => chartAt ℂ j.1 ((chartAt ℂ i.1).symm t)) _) * _)
      + _ * (Complex.normSq (deriv (fun t => chartAt ℂ j.2 ((chartAt ℂ i.2).symm t)) _) * _)
    ring
  · have t0 := (mem_pch_target.1 hz).1
    have t1 := (mem_pch_target.1 hz).2
    have d0 : DifferentiableAt ℝ (fun t => N * A.la (chartAt ℂ i.1) t) (z 0) :=
      ((((cA i).la_smooth hA).differentiableOn (by simp)).differentiableAt
        ((chartAt ℂ i.1).open_target.mem_nhds t0)).const_mul N
    have d1 : DifferentiableAt ℝ (B.la (chartAt ℂ i.2)) (z 1) :=
      (((cB i).la_smooth hB).differentiableOn (by simp)).differentiableAt
        ((chartAt ℂ i.2).open_target.mem_nhds t1)
    obtain ⟨a1, a2⟩ := closed_part 0 _ z d0
    obtain ⟨b1, b2⟩ := closed_part 1 _ z d1
    have : HasFDerivAt (WW A B N i) _ z := a1.add b1
    rw [extDeriv, this.fderiv]
    have hadd := map_add (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Plane ℝ (n := 2))
      (((fderiv ℝ (fun t => N * A.la (chartAt ℂ i.1) t) (z 0)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0)).smulRight (dA 0))
      (((fderiv ℝ (B.la (chartAt ℂ i.2)) (z 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1)).smulRight (dA 1))
    exact hadd.trans ((congrArg₂ (· + ·) a2 b2).trans (add_zero _))
  · intro v w
    rw [WW_apply, WW_apply]
    have aux : ∀ u v : ℂ, (conj (Complex.I * u) * (Complex.I * v)).im = (conj u * v).im := by
      intro u v; simp
    simp only [Pi.smul_apply, smul_eq_mul, aux]
  · intro v hv
    rw [WW_apply]
    have aux : ∀ u : ℂ, (conj u * (Complex.I * u)).im = Complex.normSq u := by
      intro u; simp [Complex.normSq_apply]
    simp only [Pi.smul_apply, smul_eq_mul, aux]
    have p0 := mul_pos hN ((cA i).la_pos (mem_pch_target.1 hz).1)
    have p1 := (cB i).la_pos (mem_pch_target.1 hz).2
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; funext l; fin_cases l
        · exact h0
        · exact h1
      have := mul_pos p1 (Complex.normSq_pos.2 h1)
      have := mul_nonneg p0.le (Complex.normSq_nonneg (v 0))
      linarith
    · have := mul_pos p0 (Complex.normSq_pos.2 h0)
      have := mul_nonneg p1.le (Complex.normSq_nonneg (v 1))
      linarith

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

lemma Dat.tr_comp (D : Dat) (a b c : D.C) {x : D.C} (ha : x ∈ (chartAt ℂ a).source)
    (hb : x ∈ (chartAt ℂ b).source) (hc : x ∈ (chartAt ℂ c).source) :
    deriv (D.tr a b) (chartAt ℂ a x) * deriv (D.tr b c) (chartAt ℂ b x) =
      deriv (D.tr a c) (chartAt ℂ a x) := by
  have hs : (chartAt ℂ a).symm (chartAt ℂ a x) = x := (chartAt ℂ a).left_inv ha
  have h1 := (D.tr_diffAt a b ha hb).hasDerivAt
  have h2 := (D.tr_diffAt b c hb hc).hasDerivAt
  have e0 : D.tr a b (chartAt ℂ a x) = chartAt ℂ b x := by rw [Dat.tr, hs]
  have hO : (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' (chartAt ℂ b).source ∈
      𝓝 (chartAt ℂ a x) :=
    (open_ov _ _).mem_nhds ⟨(chartAt ℂ a).map_source ha, by
      show (chartAt ℂ a).symm (chartAt ℂ a x) ∈ (chartAt ℂ b).source; rwa [hs]⟩
  have e : D.tr a c =ᶠ[𝓝 (chartAt ℂ a x)] fun t => D.tr b c (D.tr a b t) := by
    filter_upwards [hO] with t ht
    simp only [Dat.tr, (chartAt ℂ b).left_inv ht.2]
  rw [e.deriv_eq, mul_comm]
  exact (HasDerivAt.comp (h₂ := D.tr b c) (chartAt ℂ a x) (by rw [e0]; exact h2) h1).deriv.symm

lemma Dat.tr_self (D : Dat) (a : D.C) {x : D.C} (ha : x ∈ (chartAt ℂ a).source) :
    deriv (D.tr a a) (chartAt ℂ a x) = 1 := by
  have e : D.tr a a =ᶠ[𝓝 (chartAt ℂ a x)] id := by
    filter_upwards [(chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha)] with t ht
    simp only [Dat.tr, (chartAt ℂ a).right_inv ht, id]
  rw [e.deriv_eq]; exact deriv_id _

lemma Dat.tr_ne (D : Dat) (a b : D.C) {x : D.C} (ha : x ∈ (chartAt ℂ a).source)
    (hb : x ∈ (chartAt ℂ b).source) : deriv (D.tr a b) (chartAt ℂ a x) ≠ 0 := by
  have := D.tr_comp a b a ha hb ha
  rw [D.tr_self a ha] at this
  exact left_ne_zero_of_mul_eq_one this

/-- the canonical bundle. -/
noncomputable def gK (A B : Dat) : Gluing (Srf A B) := fun i j x =>
  LinearMap.det (fderiv ℂ (transition i j) (chartAt Plane i x)).toLinearMap

lemma lineAtlas_gK (A B : Dat) : LineAtlas (gK A B) := by
  refine ⟨fun i j => ?_, fun i j x hi hj => ⟨?_, fun k hk => ?_⟩⟩
  · have k1 : ContDiffOn ℂ ∞ (deriv (A.tr i.1 j.1)) ((chartAt ℂ i.1).target ∩
        (chartAt ℂ i.1).symm ⁻¹' (chartAt ℂ j.1).source) :=
      ((A.trans_diff (isCh_chartAt A i.1) (isCh_chartAt A j.1)).deriv (open_ov _ _)).contDiffOn
        (open_ov _ _)
    have k2 : ContDiffOn ℂ ∞ (deriv (B.tr i.2 j.2)) ((chartAt ℂ i.2).target ∩
        (chartAt ℂ i.2).symm ⁻¹' (chartAt ℂ j.2).source) :=
      ((B.trans_diff (isCh_chartAt B i.2) (isCh_chartAt B j.2)).deriv (open_ov _ _)).contDiffOn
        (open_ov _ _)
    have hs : ∀ z ∈ (chartAt Plane i).target ∩ (chartAt Plane i).symm ⁻¹' (chartAt Plane j).source,
        z 0 ∈ (chartAt ℂ i.1).target ∩ (chartAt ℂ i.1).symm ⁻¹' (chartAt ℂ j.1).source ∧
        z 1 ∈ (chartAt ℂ i.2).target ∩ (chartAt ℂ i.2).symm ⁻¹' (chartAt ℂ j.2).source := by
      intro z hz
      have h1 := mem_pch_target.1 hz.1
      have h2 := mem_pch_source.1 hz.2
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
    have m1 := (k1.restrict_scalars ℝ).comp (f := fun z : Plane => z 0)
      (s := (chartAt Plane i).target ∩ (chartAt Plane i).symm ⁻¹' (chartAt Plane j).source)
      (by fun_prop) (fun z hz => (hs z hz).1)
    have m2 := (k2.restrict_scalars ℝ).comp (f := fun z : Plane => z 1)
      (s := (chartAt Plane i).target ∩ (chartAt Plane i).symm ⁻¹' (chartAt Plane j).source)
      (by fun_prop) (fun z hz => (hs z hz).2)
    refine (m1.mul m2).congr fun z hz => ?_
    have hx := (chartAt Plane i).map_target hz.1
    have := det_transition i j ((chartAt Plane i).symm z) hx hz.2
    refine this.trans ?_
    have e1 : chartAt ℂ i.1 ((chartAt Plane i).symm z).1 = z 0 :=
      (chartAt ℂ i.1).right_inv (hs z hz).1.1
    have e2 : chartAt ℂ i.2 ((chartAt Plane i).symm z).2 = z 1 :=
      (chartAt ℂ i.2).right_inv (hs z hz).2.1
    rw [e1, e2]; rfl
  · rw [gK, det_transition i j x hi hj]
    exact mul_ne_zero (A.tr_ne _ _ (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1)
      (B.tr_ne _ _ (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2)
  · rw [gK, gK, gK, det_transition i j x hi hj, det_transition j k x hj hk,
      det_transition i k x hi hk,
      ← A.tr_comp i.1 j.1 k.1 (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1
        (mem_pch_source.1 hk).1,
      ← B.tr_comp i.2 j.2 k.2 (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2
        (mem_pch_source.1 hk).2]
    ring

lemma canonical_gK (A B : Dat) : CanonicalMultiple (gK A B) :=
  ⟨1, fun _ _ => 1, fun _ => ⟨continuousOn_const, fun _ _ => one_ne_zero⟩, fun i j x _ _ => by
    simp [gK]⟩

/-- What is left: a symplectic surface `S` in class `K` and a loop that does not come from `S`. -/
lemma not_main_of {A B : Dat} (hA : 3 ≤ A.n) (hB : 3 ≤ B.n) {x₀ y₀ : ℂ}
    (hx : A.q x₀ ≠ 0) (hy : B.q y₀ ≠ 0) [ConnectedSpace (Srf A B)] {N : ℝ} (hN : 0 < N)
    {S : Set (Srf A B)} (hS : IsPathConnected S) (hR : Represents (WW A B N) (gK A B) S)
    (x : S) (γ : Path (x : Srf A B) (x : Srf A B))
    (hγ : ¬ ∃ δ : Path x x, γ.Homotopic (δ.map continuous_subtype_val)) :
    ¬ (type_of% @OMA.S_mo_100874.main) := fun h =>
  hγ (h (Srf A B) (generalType_srf hA hB hx hy) (WW A B N) (gK A B) S
    (kahler_srf (by omega) (by omega) hN) (lineAtlas_gK A B) (canonical_gK A B) hS hR x γ)

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate

/-- palindromic sextic with roots in close pairs around `1`, `2`, `1/2`. -/
noncomputable def P (x : ℂ) : ℂ :=
  (x ^ 2 - 221 / 110 * x + 1) * (x ^ 2 - 221 / 55 * x + 4) * (x ^ 2 - 221 / 220 * x + 1 / 4)

noncomputable def P' (x : ℂ) : ℂ :=
  (2 * x - 221 / 110) * (x ^ 2 - 221 / 55 * x + 4) * (x ^ 2 - 221 / 220 * x + 1 / 4) +
  (x ^ 2 - 221 / 110 * x + 1) * (2 * x - 221 / 55) * (x ^ 2 - 221 / 220 * x + 1 / 4) +
  (x ^ 2 - 221 / 110 * x + 1) * (x ^ 2 - 221 / 55 * x + 4) * (2 * x - 221 / 220)

lemma quad_der (b c x : ℂ) : HasDerivAt (fun x : ℂ => x ^ 2 - b * x + c) (2 * x - b) x := by
  simpa using (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul b)).add_const c)

lemma P_der (x : ℂ) : HasDerivAt P (P' x) x := by
  have := ((quad_der (221 / 110) 1 x).fun_mul (quad_der (221 / 55) 4 x)).fun_mul
    (quad_der (221 / 220) (1 / 4) x)
  unfold P'
  refine (this.congr_deriv ?_)
  ring

lemma P_roots {x : ℂ} (h : P x = 0) : x = 11 / 10 ∨ x = 10 / 11 ∨ x = 11 / 5 ∨ x = 20 / 11 ∨
    x = 11 / 20 ∨ x = 5 / 11 := by
  have e : P x = (x - 11 / 10) * (x - 10 / 11) * ((x - 11 / 5) * (x - 20 / 11)) *
      ((x - 11 / 20) * (x - 5 / 11)) := by unfold P; ring
  rw [e] at h
  simp only [mul_eq_zero, sub_eq_zero] at h
  tauto

lemma P_simple {x : ℂ} (h : P x = 0) : P' x ≠ 0 := by
  rcases P_roots h with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold P'; norm_num)

lemma P_zero : P 0 = 1 := by unfold P; norm_num

lemma P_rev {x : ℂ} (hx : x ≠ 0) : P x⁻¹ * x ^ 6 = P x := by
  unfold P; field_simp; ring

lemma P_diff : Differentiable ℂ P := fun x => (P_der x).differentiableAt

/-- genus 3: `v^2 = x P(x)`. -/
noncomputable def D1 : Dat where
  n := 4
  q x := x * P x
  r x := x * P x
  hq := differentiable_id.mul P_diff
  hr := differentiable_id.mul P_diff
  sq x h := simple1 x h
  sr x h := simple1 x h
  rev x hx := by rw [← P_rev hx]; field_simp; ring
where
  simple1 (x : ℂ) (h : x * P x = 0) : deriv (fun x => x * P x) x ≠ 0 := by
    have d : HasDerivAt (fun x => x * P x) (1 * P x + x * P' x) x :=
      (hasDerivAt_id x).fun_mul (P_der x)
    rw [d.deriv]
    by_cases h0 : x = 0
    · rw [h0, P_zero]; simp
    · have hP : P x = 0 := (mul_eq_zero.1 h).resolve_left h0
      rw [hP, mul_zero, zero_add]
      exact mul_ne_zero h0 (P_simple hP)

/-- genus 2: `y^2 = P(x)`. -/
noncomputable def D2 : Dat where
  n := 3
  q := P
  r := P
  hq := P_diff
  hr := P_diff
  sq x h := by rw [(P_der x).deriv]; exact P_simple h
  sr x h := by rw [(P_der x).deriv]; exact P_simple h
  rev x hx := P_rev hx

/-- genus 5, the unramified double cover `u^2 = x` of `D1`: `Y^2 = P(u^2)`. -/
noncomputable def D3 : Dat where
  n := 6
  q u := P (u ^ 2)
  r u := P (u ^ 2)
  hq := P_diff.comp (differentiable_id.pow 2)
  hr := P_diff.comp (differentiable_id.pow 2)
  sq x h := simple3 x h
  sr x h := simple3 x h
  rev x hx := by rw [← P_rev (pow_ne_zero 2 hx), inv_pow]; ring
where
  simple3 (x : ℂ) (h : P (x ^ 2) = 0) : deriv (fun u => P (u ^ 2)) x ≠ 0 := by
    have d : HasDerivAt (fun u : ℂ => P (u ^ 2)) (P' (x ^ 2) * (2 * x)) x :=
      (HasDerivAt.comp (h₂ := P) (h := fun u : ℂ => u ^ 2) x (P_der (x ^ 2))
        (hasDerivAt_pow 2 x)).congr_deriv (by simp)
    rw [d.deriv]
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, P_zero] at h
      exact one_ne_zero h
    exact mul_ne_zero (P_simple h) (mul_ne_zero two_ne_zero h0)

/-- `A^2` is close to `P`. -/
noncomputable def Aq (x : ℂ) : ℂ := (x - 1) * (x - 2) * (x - 1 / 2)

lemma normSq_sub_ge {x : ℂ} (hx : x.re ≤ 0) {w : ℝ} (hw : 0 < w) :
    Complex.normSq x + w ^ 2 ≤ Complex.normSq (x - w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith [mul_nonneg (neg_nonneg.2 hx) hw.le]

/-- the left half plane: the first term dominates. -/
lemma E_left {x : ℂ} (hx : x.re ≤ 0) : ‖1 / 64 * (x * (1 + conj x) ^ 2) *
    ((1 + Complex.normSq x : ℝ) : ℂ) ^ 4‖ < ‖P x * conj (Aq x) ^ 2‖ := by
  set n := Complex.normSq x with hn
  have hn0 : 0 ≤ n := Complex.normSq_nonneg x
  have ha : ‖x‖ ^ 2 = n := (Complex.normSq_eq_norm_sq x).symm
  have hu : ‖1 + conj x‖ ≤ 1 + ‖x‖ := (norm_add_le _ _).trans (by simp)
  have h2 : ‖1 / 64 * (x * (1 + conj x) ^ 2) * ((1 + n : ℝ) : ℂ) ^ 4‖ ≤ 1 / 64 * (1 + n) ^ 6 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 + n)]
    have e1 : ‖(1 / 64 : ℂ)‖ = 1 / 64 := by norm_num
    rw [e1]
    have h3 : ‖1 + conj x‖ ^ 2 ≤ 2 * (1 + n) := by
      nlinarith [norm_nonneg (1 + conj x), sq_nonneg (1 - ‖x‖), norm_nonneg x]
    have h4 : ‖x‖ ≤ (1 + n) / 2 := by nlinarith [sq_nonneg (1 - ‖x‖)]
    have h5 : ‖x‖ * ‖1 + conj x‖ ^ 2 ≤ (1 + n) / 2 * (2 * (1 + n)) :=
      mul_le_mul h4 h3 (by positivity) (by positivity)
    calc 1 / 64 * (‖x‖ * ‖1 + conj x‖ ^ 2) * (1 + n) ^ 4
        ≤ 1 / 64 * ((1 + n) / 2 * (2 * (1 + n))) * (1 + n) ^ 4 := by gcongr
      _ = _ := by ring
  have g : ∀ w : ℝ, 0 < w → n + w ^ 2 ≤ Complex.normSq (x - w) := fun w hw => normSq_sub_ge hx hw
  have cs : ∀ u v : ℝ, (n + u * v) ^ 2 ≤ (n + u ^ 2) * (n + v ^ 2) := fun u v => by
    nlinarith [mul_nonneg hn0 (sq_nonneg (u - v))]
  have pr : ∀ u v : ℝ, 0 < u → 0 < v → (n + u * v) ^ 2 ≤
      Complex.normSq (x - u) * Complex.normSq (x - v) := fun u v hu hv =>
    (cs u v).trans (mul_le_mul (g u hu) (g v hv) (by positivity) (Complex.normSq_nonneg _))
  have eP : Complex.normSq (P x) =
      (Complex.normSq (x - (11 / 10 : ℝ)) * Complex.normSq (x - (10 / 11 : ℝ))) *
      (Complex.normSq (x - (11 / 5 : ℝ)) * Complex.normSq (x - (20 / 11 : ℝ))) *
      (Complex.normSq (x - (11 / 20 : ℝ)) * Complex.normSq (x - (5 / 11 : ℝ))) := by
    simp only [← Complex.normSq_mul]
    congr 1; unfold P; push_cast; ring
  have eA : Complex.normSq (Aq x) = Complex.normSq (x - (1 : ℝ)) * Complex.normSq (x - (2 : ℝ)) *
      Complex.normSq (x - (1 / 2 : ℝ)) := by
    simp only [← Complex.normSq_mul]
    congr 1; unfold Aq; push_cast; ring
  have lA : (1 + n) ^ 3 ≤ Complex.normSq (Aq x) := by
    rw [eA]
    calc (1 + n) ^ 3 ≤ (n + 1 ^ 2) * (n + 2 ^ 2) * (n + (1 / 2) ^ 2) := by nlinarith [mul_nonneg hn0 hn0]
      _ ≤ _ := by
        have := g 1 (by norm_num); have := g 2 (by norm_num); have := g (1 / 2) (by norm_num)
        gcongr
        all_goals repeat' first | exact Complex.normSq_nonneg _ | apply mul_nonneg
  have lP : ((1 + n) ^ 3) ^ 2 ≤ Complex.normSq (P x) := by
    rw [eP]
    calc ((1 + n) ^ 3) ^ 2 ≤ ((n + 1) * (n + 4) * (n + 1 / 4)) ^ 2 := by
          have : (1 + n) ^ 3 ≤ (n + 1) * (n + 4) * (n + 1 / 4) := by nlinarith [mul_nonneg hn0 hn0]
          exact pow_le_pow_left₀ (by positivity) this 2
      _ = (n + 11 / 10 * (10 / 11)) ^ 2 * (n + 11 / 5 * (20 / 11)) ^ 2 *
          (n + 11 / 20 * (5 / 11)) ^ 2 := by ring
      _ ≤ _ := by
        have := pr (11 / 10) (10 / 11) (by norm_num) (by norm_num)
        have := pr (11 / 5) (20 / 11) (by norm_num) (by norm_num)
        have := pr (11 / 20) (5 / 11) (by norm_num) (by norm_num)
        gcongr
        all_goals repeat' first | exact Complex.normSq_nonneg _ | apply mul_nonneg
  have lP' : (1 + n) ^ 3 ≤ ‖P x‖ := by
    rw [Complex.normSq_eq_norm_sq] at lP
    exact le_of_sq_le_sq lP (norm_nonneg _)
  have h1 : (1 + n) ^ 6 ≤ ‖P x * conj (Aq x) ^ 2‖ := by
    rw [norm_mul, norm_pow, RCLike.norm_conj, ← Complex.normSq_eq_norm_sq]
    calc (1 + n) ^ 6 = (1 + n) ^ 3 * (1 + n) ^ 3 := by ring
      _ ≤ _ := mul_le_mul lP' lA (by positivity) (norm_nonneg _)
  have : 0 < (1 + n) ^ 6 := by positivity
  linarith

lemma P_sub (x : ℂ) : P x - Aq x ^ 2 = -(1 / 110) * x *
    (((x - 2) * (x - 1 / 2)) ^ 2 + 2 * ((x - 1) * (x - 1 / 2)) ^ 2 +
      1 / 2 * ((x - 1) * (x - 2)) ^ 2 -
      1 / 110 * x * (2 * (x - 1 / 2) ^ 2 + 1 / 2 * (x - 2) ^ 2 + (x - 1) ^ 2) +
      (1 / 110 * x) ^ 2) := by
  unfold P Aq; ring

lemma P_sub_le (x : ℂ) : ‖P x - Aq x ^ 2‖ ≤ 1 / 4 * ‖x‖ * (1 + ‖x‖ ^ 2) ^ 2 := by
  set a := ‖x‖ with ha
  have a0 : 0 ≤ a := norm_nonneg x
  have b1 : ‖x - 1‖ ≤ a + 1 := (norm_sub_le _ _).trans (by simp [ha])
  have b2 : ‖x - 2‖ ≤ a + 2 := (norm_sub_le _ _).trans (by simp [ha])
  have b3 : ‖x - 1 / 2‖ ≤ a + 1 / 2 := (norm_sub_le _ _).trans (by simp [ha])
  have hR : ‖((x - 2) * (x - 1 / 2)) ^ 2 + 2 * ((x - 1) * (x - 1 / 2)) ^ 2 +
      1 / 2 * ((x - 1) * (x - 2)) ^ 2 -
      1 / 110 * x * (2 * (x - 1 / 2) ^ 2 + 1 / 2 * (x - 2) ^ 2 + (x - 1) ^ 2) +
      (1 / 110 * x) ^ 2‖ ≤ ((a + 2) * (a + 1 / 2)) ^ 2 + 2 * ((a + 1) * (a + 1 / 2)) ^ 2 +
      1 / 2 * ((a + 1) * (a + 2)) ^ 2 +
      1 / 110 * a * (2 * (a + 1 / 2) ^ 2 + 1 / 2 * (a + 2) ^ 2 + (a + 1) ^ 2) +
      (1 / 110 * a) ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    · rw [norm_pow, norm_mul]; gcongr
    · rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat]; gcongr
    · rw [norm_mul, norm_pow, norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]; gcongr
    · rw [norm_mul, norm_mul]
      have e : ‖(1 / 110 : ℂ)‖ = 1 / 110 := by norm_num
      have e2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, norm_pow, Complex.norm_ofNat]; gcongr
      · rw [norm_mul, norm_pow, e2]; gcongr
      · rw [norm_pow]; gcongr
    · rw [norm_pow, norm_mul]
      have e : ‖(1 / 110 : ℂ)‖ = 1 / 110 := by norm_num
      rw [e]
  rw [P_sub, norm_mul, norm_mul]
  have e : ‖(-(1 / 110) : ℂ)‖ = 1 / 110 := by rw [norm_neg]; norm_num
  rw [e]
  have s : 0 ≤ (a - 1) ^ 2 := sq_nonneg _
  have c1 : ((a + 2) * (a + 1 / 2)) ^ 2 ≤ (9 / 4 * (1 + a ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have c2 : ((a + 1) * (a + 1 / 2)) ^ 2 ≤ (7 / 4 * (1 + a ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have c3 : ((a + 1) * (a + 2)) ^ 2 ≤ (7 / 2 * (1 + a ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have c4 : a * (2 * (a + 1 / 2) ^ 2 + 1 / 2 * (a + 2) ^ 2 + (a + 1) ^ 2) ≤
      (1 + a ^ 2) / 2 * (10 * (1 + a ^ 2)) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have c5 : a ^ 2 ≤ (1 + a ^ 2) ^ 2 := by nlinarith [sq_nonneg (a ^ 2)]
  calc 1 / 110 * a * _ ≤ 1 / 110 * a * (55 / 2 * (1 + a ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hR.trans ?_) (by positivity)
        nlinarith
    _ = _ := by ring

/-- The non-vanishing behind the smooth isomorphism `O(S) ≅ K`. -/
lemma E_ne (x : ℂ) : P x * conj (Aq x) ^ 2 +
    1 / 64 * (x * (1 + conj x) ^ 2) * ((1 + Complex.normSq x : ℝ) : ℂ) ^ 4 ≠ 0 := by
  intro h
  rcases le_total x.re 0 with hx | hx
  · have h1 := E_left hx
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
    exact lt_irrefl _ h1
  · by_cases h0 : x = 0
    · subst h0; simp [P_zero, Aq] at h
    have hn0 : 0 < Complex.normSq x := Complex.normSq_pos.2 h0
    have hd := P_sub_le x
    rw [← Complex.normSq_eq_norm_sq] at hd
    have ha : ‖x‖ ^ 2 = Complex.normSq x := (Complex.normSq_eq_norm_sq x).symm
    set n := Complex.normSq x with hn
    set a := Complex.normSq (Aq x) with haa
    set d := ‖P x - Aq x ^ 2‖ with hdd
    have ea : (a : ℂ) = Aq x * conj (Aq x) := (Complex.mul_conj _).symm
    have e1 : P x * conj (Aq x) ^ 2 = ((a ^ 2 : ℝ) : ℂ) + (P x - Aq x ^ 2) * conj (Aq x) ^ 2 := by
      push_cast; rw [ea]; ring
    have b1 : -(d * a) ≤ ((P x - Aq x ^ 2) * conj (Aq x) ^ 2).re := by
      have := (abs_le.1 (Complex.abs_re_le_norm ((P x - Aq x ^ 2) * conj (Aq x) ^ 2))).1
      rwa [norm_mul, norm_pow, RCLike.norm_conj, ← Complex.normSq_eq_norm_sq] at this
    have e2 : (1 / 64 * (x * (1 + conj x) ^ 2) * ((1 + n : ℝ) : ℂ) ^ 4).re =
        1 / 64 * (x.re * (1 + n) + 2 * n) * (1 + n) ^ 4 := by
      have : (1 / 64 * (x * (1 + conj x) ^ 2) * ((1 + n : ℝ) : ℂ) ^ 4) =
          ((1 / 64 * (1 + n) ^ 4 : ℝ) : ℂ) * (x * (1 + conj x) ^ 2) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      have : (x * (1 + conj x) ^ 2).re = x.re * (1 + n) + 2 * n := by
        simp [hn, Complex.normSq_apply, pow_two]; ring
      rw [this]; ring
    have hre := congrArg Complex.re h
    rw [e1, Complex.add_re, Complex.add_re, Complex.ofReal_re, e2, Complex.zero_re] at hre
    have hd0 : 0 ≤ d := norm_nonneg _
    have hd2 : d ^ 2 ≤ 1 / 16 * n * (1 + n) ^ 4 := by
      calc d ^ 2 ≤ (1 / 4 * ‖x‖ * (1 + n) ^ 2) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        _ = 1 / 16 * ‖x‖ ^ 2 * (1 + n) ^ 4 := by ring
        _ = _ := by rw [ha]
    have p4 : 0 < n * (1 + n) ^ 4 := by positivity
    have p5 : 0 ≤ x.re * (1 + n) * (1 + n) ^ 4 := by positivity
    nlinarith [sq_nonneg (a - d / 2)]

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate

/-- monic polynomial function with the given roots. -/
noncomputable def qw {m : ℕ} (w : Fin m → ℝ) (x : ℂ) : ℂ := ∏ j, (x - w j)

/-- lift of a segment of the `x`-line to the curve `v^2 = q x`. -/
lemma seg_lift {m : ℕ} (w : Fin m → ℝ) (x y v : ℂ) (hv : v ^ 2 = qw w x)
    (h0 : ∀ j, x - w j ≠ 0)
    (h : ∀ j, ∀ t : unitInterval, 0 ≤ (1 + (t : ℝ) * ((y - x) / (x - w j))).re ∨
      (1 + (t : ℝ) * ((y - x) / (x - w j))).im ≠ 0) :
    ∃ v', ∃ hv' : v' ^ 2 = qw w y,
      Joined (⟨(x, v), hv⟩ : Aff (qw w)) ⟨(y, v'), hv'⟩ := by
  let f : ℝ → ℂ := fun t => v * ∏ j, (1 + (t : ℂ) * ((y - x) / (x - w j))) ^ (1 / 2 : ℂ)
  have hf : ∀ t : ℝ, f t ^ 2 = qw w (x + t * (y - x)) := by
    intro t
    simp only [f, mul_pow, ← Finset.prod_pow, cpow_half_sq, hv, qw, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := h0 j
    field_simp; ring
  have hc : Continuous fun t : unitInterval => f t := by
    refine continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
    rw [continuous_iff_continuousAt]
    intro t
    have hg : Continuous fun t : unitInterval => 1 + ((t : ℝ) : ℂ) * ((y - x) / (x - w j)) := by
      fun_prop
    exact (Complex.continuousAt_cpow_const_of_re_pos (h j t) (by norm_num)).comp
      (f := fun t : unitInterval => 1 + ((t : ℝ) : ℂ) * ((y - x) / (x - w j))) hg.continuousAt
  have h1 : f 1 ^ 2 = qw w y := by rw [hf]; congr 1; push_cast; ring
  refine ⟨f 1, h1, ⟨⟨⟨fun t => ⟨(x + (t : ℝ) * (y - x), f t), hf t⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop) hc) _
  · apply Subtype.ext; simp [f]
  · apply Subtype.ext; simp

lemma root_eq {m : ℕ} (w : Fin m → ℝ) (k : Fin m) : qw w (w k) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)

/-- a non-real point is joined to every branch point. -/
lemma to_root {m : ℕ} (w : Fin m → ℝ) (k : Fin m) (p : Aff (qw w)) (hx : p.1.1.im ≠ 0) :
    Joined p ⟨((w k : ℂ), 0), by rw [root_eq]; simp⟩ := by
  obtain ⟨⟨x, v⟩, hv⟩ := p
  simp only at hx hv
  have h0 : ∀ j, x - w j ≠ 0 := fun j h => hx (by
    have := congrArg Complex.im h; simpa using this)
  obtain ⟨v', hv', hj⟩ := seg_lift w x (w k) v hv h0 (fun j t => by
    have e : 1 + ((t : ℝ) : ℂ) * (((w k : ℂ) - x) / (x - w j)) =
        ((1 - t : ℝ) : ℂ) + ((t * (w k - w j) : ℝ) : ℂ) * (x - w j)⁻¹ := by
      have := h0 j; push_cast; field_simp; ring
    rw [e]
    by_cases ht : (t : ℝ) * (w k - w j) = 0
    · left; rw [ht]; simp [t.2.2]
    · right
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.inv_im]
      refine mul_ne_zero ht (div_ne_zero ?_ (Complex.normSq_pos.2 (h0 j)).ne')
      simpa using hx)
  have : v' = 0 := by rw [root_eq] at hv'; simpa using hv'
  subst this
  exact hj

lemma aff_joined {m : ℕ} (w : Fin m → ℝ) (k : Fin m) (p : Aff (qw w)) :
    Joined p ⟨((w k : ℂ), 0), by rw [root_eq]; simp⟩ := by
  by_cases hx : p.1.1.im ≠ 0
  · exact to_root w k p hx
  · push Not at hx
    by_cases hr : ∃ j, p.1.1 = w j
    · obtain ⟨j, hj⟩ := hr
      have hp : p = ⟨((w j : ℂ), 0), by rw [root_eq]; simp⟩ := by
        apply Subtype.ext
        refine Prod.ext hj ?_
        have := p.2; rw [hj, root_eq] at this
        simpa using this
      rw [hp]
      let s : Aff (qw w) := ⟨(Complex.I, qw w Complex.I ^ (1 / 2 : ℂ)), cpow_half_sq _⟩
      exact (to_root w j s (by simp [s])).symm.trans (to_root w k s (by simp [s]))
    · push Not at hr
      obtain ⟨⟨x, v⟩, hv⟩ := p
      simp only at hx hv hr
      have h0 : ∀ j, x - w j ≠ 0 := fun j => sub_ne_zero.2 (hr j)
      obtain ⟨v', hv', hj⟩ := seg_lift w x (x + Complex.I) v hv h0 (fun j t => by
        left
        have e : x - w j = ((x.re - w j : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hx]
        rw [e, add_sub_cancel_left, mul_div_assoc', Complex.add_re, Complex.div_ofReal_re]
        simp)
      exact hj.trans (to_root w k _ (by simp [hx]))

/-- the compact curve is path connected when all branch points are real. -/
lemma Dat.pathConn (D : Dat) {m : ℕ} (w : Fin m → ℝ) (k : Fin m) (hq : D.q = qw w)
    (hr : D.r = qw w) : PathConnectedSpace D.C := by
  let i0 : Aff (qw w) → D.C := fun p => ⟨io D.n p.1, Or.inl ⟨p.1, by rw [hq]; exact p.2, rfl⟩⟩
  let i1 : Aff (qw w) → D.C := fun p => ⟨fl (io D.n p.1), Or.inr ⟨p.1, by rw [hr]; exact p.2, rfl⟩⟩
  have c0 : Continuous i0 := ((cont_io D.n).comp continuous_subtype_val).subtype_mk _
  have c1 : Continuous i1 := (cont_fl.comp ((cont_io D.n).comp continuous_subtype_val)).subtype_mk _
  let b : Aff (qw w) := ⟨((w k : ℂ), 0), by rw [root_eq]; simp⟩
  have j0 : ∀ p, Joined (i0 p) (i0 b) := fun p => (aff_joined w k p).map c0
  have j1 : ∀ p, Joined (i1 p) (i1 b) := fun p => (aff_joined w k p).map c1
  have hov : Joined (i1 b) (i0 b) := by
    let s : Aff (qw w) := ⟨(1, qw w 1 ^ (1 / 2 : ℂ)), cpow_half_sq _⟩
    have : i1 s = i0 s := by
      apply Subtype.ext
      have := io_flip D.n 1 (qw w 1 ^ (1 / 2 : ℂ)) one_ne_zero
      rw [inv_one, one_pow, div_one] at this
      exact this
    exact (j1 s).symm.trans (this ▸ j0 s)
  have key : ∀ a : D.C, Joined a (i0 b) := by
    rintro ⟨a, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
    · exact j0 ⟨p, by rw [← hq]; exact hp⟩
    · exact (j1 ⟨p, by rw [← hr]; exact hp⟩).trans hov
  exact ⟨⟨i0 b⟩, fun a c => (key a).trans (key c).symm⟩

instance : PathConnectedSpace D1.C := by
  refine D1.pathConn ![0, 11 / 10, 10 / 11, 11 / 5, 20 / 11, 11 / 20, 5 / 11] 0 ?_ ?_ <;>
  · funext x
    show x * P x = _
    simp only [qw, Fin.prod_univ_succ, P]
    simp; left; ring

instance : PathConnectedSpace D2.C := by
  refine D2.pathConn ![11 / 10, 10 / 11, 11 / 5, 20 / 11, 11 / 20, 5 / 11] 0 ?_ ?_ <;>
  · funext x
    show P x = _
    simp only [qw, Fin.prod_univ_succ, P]
    simp; ring

instance : PathConnectedSpace D3.C := by
  refine D3.pathConn ![√(11 / 10), -√(11 / 10), √(10 / 11), -√(10 / 11), √(11 / 5), -√(11 / 5),
    √(20 / 11), -√(20 / 11), √(11 / 20), -√(11 / 20), √(5 / 11), -√(5 / 11)] 0 ?_ ?_ <;>
  · funext x
    show P (x ^ 2) = _
    have k : ∀ a : ℝ, 0 ≤ a → (x - (√a : ℝ)) * (x + (√a : ℝ)) = x ^ 2 - (a : ℂ) := by
      intro a ha
      have : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← Complex.ofReal_pow, Real.sq_sqrt ha]
      linear_combination -this
    have e : qw ![√(11 / 10), -√(11 / 10), √(10 / 11), -√(10 / 11), √(11 / 5), -√(11 / 5),
        √(20 / 11), -√(20 / 11), √(11 / 20), -√(11 / 20), √(5 / 11), -√(5 / 11)] x =
        ((x - (√(11 / 10) : ℝ)) * (x + (√(11 / 10) : ℝ))) *
        ((x - (√(10 / 11) : ℝ)) * (x + (√(10 / 11) : ℝ))) *
        ((x - (√(11 / 5) : ℝ)) * (x + (√(11 / 5) : ℝ))) *
        ((x - (√(20 / 11) : ℝ)) * (x + (√(20 / 11) : ℝ))) *
        ((x - (√(11 / 20) : ℝ)) * (x + (√(11 / 20) : ℝ))) *
        ((x - (√(5 / 11) : ℝ)) * (x + (√(5 / 11) : ℝ))) := by
      generalize √(11 / 10) = a1
      generalize √(10 / 11) = a2
      generalize √(11 / 5) = a3
      generalize √(20 / 11) = a4
      generalize √(11 / 20) = a5
      generalize √(5 / 11) = a6
      simp only [qw, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.ofReal_neg, sub_neg_eq_add]
      ring
    rw [e, k _ (by norm_num), k _ (by norm_num), k _ (by norm_num), k _ (by norm_num),
      k _ (by norm_num), k _ (by norm_num)]
    unfold P; push_cast; ring

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- The disproof, given the symplectic surface `S`, a lift `σ` of `S` to a covering of `X`, and
a path in the covering between two points over the same point of `S`. -/
lemma disproof_of {N : ℝ} (hN : 0 < N) {S : Set (Srf D1 D2)} (hS : IsPathConnected S)
    (hR : Represents (WW D1 D2 N) (gK D1 D2) S)
    {p : Srf D3 D2 → Srf D1 D2} (hp : IsCoveringMap p) (σ : S → Srf D3 D2) (hσ : Continuous σ)
    (hpσ : ∀ y, p (σ y) = y) {e : Srf D3 D2} (x : S) (he : p e = x) (hne : e ≠ σ x) :
    ¬ (type_of% @OMA.S_mo_100874.main) := by
  have h1 : D1.q 1 ≠ 0 := by show (1 : ℂ) * P 1 ≠ 0; unfold P; norm_num
  have h2 : D2.q 1 ≠ 0 := by show P 1 ≠ 0; unfold P; norm_num
  let γ' : Path (σ x) e := (PathConnectedSpace.joined (σ x) e).somePath
  let γ : Path (x : Srf D1 D2) (x : Srf D1 D2) :=
    (γ'.map hp.continuous).cast (hpσ x).symm he.symm
  exact not_main_of (A := D1) (B := D2) (by decide) (by decide) h1 h2 hN hS hR x γ
    (not_loop_in hp σ hσ hpσ x γ' he hne γ fun t => rfl)

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate

/-- the double cover `(u, Y) ↦ (u^2, u Y)`, also valid at infinity. -/
noncomputable def kap0 (a : D3.C) : Amb :=
  if a.1.1 = 1 then fl (io 4 (D3.zc a ^ 2, D3.zc a * D3.wc a))
  else io 4 (D3.xc a ^ 2, D3.xc a * D3.vc a)

lemma kap0_fin {a : D3.C} (h : a.1.1 ≠ 1) : kap0 a = io 4 (D3.xc a ^ 2, D3.xc a * D3.vc a) :=
  if_neg h

lemma kap0_inf {a : D3.C} (h : a.1.1 ≠ -1) :
    kap0 a = fl (io 4 (D3.zc a ^ 2, D3.zc a * D3.wc a)) := by
  by_cases h1 : a.1.1 = 1
  · exact if_pos h1
  · rw [kap0_fin h1]
    obtain ⟨hx, ez, ew⟩ := D3.overlap a h1 h
    have hn : D3.n = 6 := rfl
    have := io_flip 4 (D3.xc a ^ 2) (D3.xc a * D3.vc a) (pow_ne_zero 2 hx)
    rw [← this, ez, ew, hn]
    congr 3
    · rw [inv_pow]
    · field_simp

lemma kap0_mem (a : D3.C) : kap0 a ∈ D1.C := by
  by_cases h : a.1.1 = 1
  · have h' : (D3.flH a).1.1 ≠ 1 := by show -a.1.1 ≠ 1; rw [h]; norm_num
    have e : D3.wc a ^ 2 = P (D3.zc a ^ 2) := (D3.swap.pt (D3.flH a) h').1
    refine Or.inr ⟨(D3.zc a ^ 2, D3.zc a * D3.wc a), ?_, (if_pos h).symm⟩
    show (D3.zc a * D3.wc a) ^ 2 = D3.zc a ^ 2 * P (D3.zc a ^ 2)
    rw [mul_pow, e]
  · have e : D3.vc a ^ 2 = P (D3.xc a ^ 2) := (D3.pt a h).1
    refine Or.inl ⟨(D3.xc a ^ 2, D3.xc a * D3.vc a), ?_, (if_neg h).symm⟩
    show (D3.xc a * D3.vc a) ^ 2 = D3.xc a ^ 2 * P (D3.xc a ^ 2)
    rw [mul_pow, e]

lemma kap0_cont : Continuous kap0 := by
  rw [continuous_iff_continuousAt]
  intro a
  have o1 : IsOpen {a : D3.C | a.1.1 ≠ 1} := isOpen_ne_fun (by fun_prop) continuous_const
  have o2 : IsOpen {a : D3.C | a.1.1 ≠ -1} := isOpen_ne_fun (by fun_prop) continuous_const
  by_cases h : a.1.1 = 1
  · have h2 : a.1.1 ≠ -1 := by rw [h]; norm_num
    have c : ContinuousOn (fun a : D3.C => ps D3.n (fl a.1)) {a | a.1.1 ≠ -1} :=
      (cont_ps D3.n).comp (cont_fl.comp continuous_subtype_val).continuousOn
        (fun a ha h => ha (by have h' : -a.1.1 = 1 := h; linarith))
    have c' := c.continuousAt (o2.mem_nhds h2)
    have k : ContinuousAt (fun a : D3.C => fl (io 4 (D3.zc a ^ 2, D3.zc a * D3.wc a))) a :=
      (cont_fl.comp (cont_io 4)).continuousAt.comp
        ((c'.fst.pow 2).prodMk (c'.fst.mul c'.snd))
    refine k.congr ?_
    filter_upwards [o2.mem_nhds h2] with b hb using (kap0_inf hb).symm
  · have c : ContinuousOn (fun a : D3.C => ps D3.n a.1) {a | a.1.1 ≠ 1} :=
      (cont_ps D3.n).comp continuous_subtype_val.continuousOn (fun a ha => ha)
    have c' := c.continuousAt (o1.mem_nhds h)
    have k : ContinuousAt (fun a : D3.C => io 4 (D3.xc a ^ 2, D3.xc a * D3.vc a)) a :=
      (cont_io 4).continuousAt.comp ((c'.fst.pow 2).prodMk (c'.fst.mul c'.snd))
    refine k.congr ?_
    filter_upwards [o1.mem_nhds h] with b hb using (kap0_fin hb).symm

/-- the double cover `D3.C → D1.C`. -/
noncomputable def kap (a : D3.C) : D1.C := ⟨kap0 a, kap0_mem a⟩

lemma kap_cont : Continuous kap := kap0_cont.subtype_mk _

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate

/-- the free involution `(u, Y) ↦ (-u, -Y)`. -/
def ta0 (a : Amb) : Amb := (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

lemma ta0_io (p : ℂ × ℂ) : ta0 (io 6 p) = io 6 (-p.1, -p.2) := by
  simp only [ta0, io, Complex.normSq_neg, map_neg, neg_div]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only; rw [show (-conj p.1) ^ 6 = conj p.1 ^ 6 by ring]; ring

lemma ta0_fl (a : Amb) : ta0 (fl a) = fl (ta0 a) := by simp [ta0, fl]

lemma ta0_mem {a : Amb} (h : a ∈ D3.C) : ta0 a ∈ D3.C := by
  have e : ∀ p : ℂ × ℂ, p.2 ^ 2 = P (p.1 ^ 2) → (-p.2) ^ 2 = P ((-p.1) ^ 2) := by
    intro p hp; rw [neg_sq, neg_sq, hp]
  rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Or.inl ⟨(-p.1, -p.2), e p hp, (ta0_io p).symm⟩
  · exact Or.inr ⟨(-p.1, -p.2), e p hp, by
      rw [show D3.n = 6 from rfl, ← ta0_io p, ← ta0_fl]⟩

def ta (a : D3.C) : D3.C := ⟨ta0 a.1, ta0_mem a.2⟩

lemma ta_cont : Continuous ta := by
  refine Continuous.subtype_mk ?_ _
  unfold ta0; fun_prop

lemma ta_ta (a : D3.C) : ta (ta a) = a := Subtype.ext (by simp [ta, ta0])

lemma ta_ne (a : D3.C) : ta a ≠ a := by
  have key : ∀ p : ℂ × ℂ, p.2 ^ 2 = P (p.1 ^ 2) → (-p.1, -p.2) ≠ p := by
    intro p hp h
    have h1 : -p.1 = p.1 := congrArg Prod.fst h
    have h2 : -p.2 = p.2 := congrArg Prod.snd h
    have h1' : p.1 = 0 := by linear_combination (-1 / 2 : ℂ) * h1
    have h2' : p.2 = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    rw [h1', h2', zero_pow two_ne_zero, P_zero] at hp
    exact one_ne_zero hp.symm
  intro h
  have h' : ta0 a.1 = a.1 := congrArg Subtype.val h
  rcases a.2 with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
  · rw [← e, show D3.n = 6 from rfl, ta0_io] at h'
    have := congrArg (ps 6) h'
    rw [ps_io, ps_io] at this
    exact key p hp this
  · rw [← e, show D3.n = 6 from rfl, ta0_fl, ta0_io] at h'
    have := congrArg (fun a => ps 6 (fl a)) h'
    simp only [fl_fl, ps_io] at this
    exact key p hp this

lemma sq_pair {u y u' y' : ℂ} (h : y ^ 2 = P (u ^ 2)) (h' : y' ^ 2 = P (u' ^ 2))
    (e1 : u ^ 2 = u' ^ 2) (e2 : u * y = u' * y') : (u', y') = (u, y) ∨ (u', y') = (-u, -y) := by
  by_cases h0 : u = 0
  · subst h0
    have : u' = 0 := by simpa using e1.symm
    subst this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h'.trans h.symm) with r | r
    · left; rw [r]
    · right; rw [r, neg_zero]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with r | r
    · left; subst r; rw [mul_left_cancel₀ h0 e2]
    · right
      have h0' : u' ≠ 0 := by rintro rfl; simp at r; exact h0 r
      subst r
      have : y' = -y := mul_left_cancel₀ h0' (by linear_combination -e2)
      rw [this, neg_neg]

lemma D3_inf {a : D3.C} (h : a.1.1 ≠ -1) :
    D3.wc a ^ 2 = P (D3.zc a ^ 2) ∧ a.1 = fl (io 6 (D3.zc a, D3.wc a)) := by
  have := D3.swap.pt (D3.flH a) (by show -a.1.1 ≠ 1; intro h'; apply h; linarith)
  exact ⟨this.1, by rw [← fl_fl a.1]; exact congrArg fl this.2.symm⟩

lemma kap_eq {a b : D3.C} (h : kap a = kap b) : b = a ∨ b = ta a := by
  have h0 : kap0 a = kap0 b := congrArg Subtype.val h
  by_cases ha : a.1.1 = 1
  · have ha' : a.1.1 ≠ -1 := by rw [ha]; norm_num
    by_cases hb : b.1.1 = -1
    · exfalso
      have hb' : b.1.1 ≠ 1 := by rw [hb]; norm_num
      rw [kap0_inf ha', kap0_fin hb'] at h0
      have xb : D3.xc b = 0 := by
        have e := congrArg Prod.fst (D3.pt b hb').2
        rw [hb] at e
        simp only [io] at e
        have := (one_add_pos (D3.xc b)).ne'
        field_simp at e
        exact Complex.normSq_eq_zero.1 (by linarith)
      have za : D3.zc a = 0 := by
        have e := congrArg Prod.fst (D3_inf ha').2
        rw [ha] at e
        simp only [io, fl] at e
        have := (one_add_pos (D3.zc a)).ne'
        field_simp at e
        exact Complex.normSq_eq_zero.1 (by linarith)
      rw [xb, za] at h0
      have := congrArg Prod.fst h0
      simp [io, fl] at this
      norm_num at this
    · rw [kap0_inf ha', kap0_inf hb] at h0
      have h1 := congrArg (fun a => ps 4 (fl a)) h0
      simp only [fl_fl, ps_io, Prod.mk.injEq] at h1
      rcases sq_pair (D3_inf ha').1 (D3_inf hb).1 h1.1 h1.2 with r | r
      · left; apply Subtype.ext; rw [(D3_inf ha').2, (D3_inf hb).2, r]
      · right; apply Subtype.ext
        show b.1 = ta0 a.1
        rw [(D3_inf ha').2, (D3_inf hb).2, r, ta0_fl, ta0_io]
  · by_cases hb : b.1.1 = 1
    · have hb' : b.1.1 ≠ -1 := by rw [hb]; norm_num
      by_cases ha' : a.1.1 = -1
      · exfalso
        rw [kap0_inf hb', kap0_fin ha] at h0
        have xb : D3.xc a = 0 := by
          have e := congrArg Prod.fst (D3.pt a ha).2
          rw [ha'] at e
          simp only [io] at e
          have := (one_add_pos (D3.xc a)).ne'
          field_simp at e
          exact Complex.normSq_eq_zero.1 (by linarith)
        have za : D3.zc b = 0 := by
          have e := congrArg Prod.fst (D3_inf hb').2
          rw [hb] at e
          simp only [io, fl] at e
          have := (one_add_pos (D3.zc b)).ne'
          field_simp at e
          exact Complex.normSq_eq_zero.1 (by linarith)
        rw [xb, za] at h0
        have := congrArg Prod.fst h0
        simp [io, fl] at this
        norm_num at this
      · rw [kap0_inf ha', kap0_inf hb'] at h0
        have h1 := congrArg (fun a => ps 4 (fl a)) h0
        simp only [fl_fl, ps_io, Prod.mk.injEq] at h1
        rcases sq_pair (D3_inf ha').1 (D3_inf hb').1 h1.1 h1.2 with r | r
        · left; apply Subtype.ext; rw [(D3_inf ha').2, (D3_inf hb').2, r]
        · right; apply Subtype.ext
          show b.1 = ta0 a.1
          rw [(D3_inf ha').2, (D3_inf hb').2, r, ta0_fl, ta0_io]
    · rw [kap0_fin ha, kap0_fin hb] at h0
      have h1 := congrArg (ps 4) h0
      simp only [ps_io, Prod.mk.injEq] at h1
      have pa := D3.pt a ha
      have pb := D3.pt b hb
      rcases sq_pair pa.1 pb.1 h1.1 h1.2 with r | r
      · left; apply Subtype.ext; rw [← pa.2, ← pb.2, r]
      · right; apply Subtype.ext
        show b.1 = ta0 a.1
        rw [← pa.2, ← pb.2, r, show D3.n = 6 from rfl, ta0_io]

lemma kap_ta (a : D3.C) : kap (ta a) = kap a := by
  apply Subtype.ext
  show kap0 (ta a) = kap0 a
  by_cases h : a.1.1 = 1
  · have e : (ta a).1 = ta0 a.1 := rfl
    have e2 : D3.zc (ta a) = -D3.zc a ∧ D3.wc (ta a) = -D3.wc a := by
      constructor <;> simp [Dat.zc, Dat.wc, e, ta0, fl, ps, neg_div]
    rw [kap0, kap0, if_pos h, if_pos (show (ta a).1.1 = 1 from h), e2.1, e2.2, neg_sq, neg_mul_neg]
  · have e : (ta a).1 = ta0 a.1 := rfl
    have e2 : D3.xc (ta a) = -D3.xc a ∧ D3.vc (ta a) = -D3.vc a := by
      constructor <;> simp [Dat.xc, Dat.vc, e, ta0, ps, neg_div]
    rw [kap0, kap0, if_neg h, if_neg (show ¬ (ta a).1.1 = 1 from h), e2.1, e2.2, neg_sq, neg_mul_neg]

lemma lift_aff {x v : ℂ} (h : v ^ 2 = x * P x) : ∃ u y, y ^ 2 = P (u ^ 2) ∧ u ^ 2 = x ∧ u * y = v := by
  by_cases h0 : x = 0
  · subst h0
    refine ⟨0, 1, by simp [P_zero], by simp, ?_⟩
    have : v = 0 := by simpa using h
    simp [this]
  · have e := cpow_half_sq x
    have hu : x ^ (1 / 2 : ℂ) ≠ 0 := by intro h1; rw [h1] at e; apply h0; rw [← e]; simp
    refine ⟨x ^ (1 / 2 : ℂ), v / x ^ (1 / 2 : ℂ), ?_, e, by field_simp⟩
    rw [e, div_pow, e, h]; field_simp

lemma kap_surj : Function.Surjective kap := by
  intro c
  rcases c.2 with ⟨⟨x, v⟩, hp, e⟩ | ⟨⟨x, v⟩, hp, e⟩
  · obtain ⟨u, y, h1, h2, h3⟩ := lift_aff hp
    refine ⟨⟨io 6 (u, y), Or.inl ⟨(u, y), h1, rfl⟩⟩, Subtype.ext ?_⟩
    show kap0 _ = _
    rw [kap0_fin (io_ne _ _), ← e]
    simp only [Dat.xc, Dat.vc, show D3.n = 6 from rfl, ps_io, h2, h3]; rfl
  · obtain ⟨u, y, h1, h2, h3⟩ := lift_aff hp
    refine ⟨⟨fl (io 6 (u, y)), Or.inr ⟨(u, y), h1, rfl⟩⟩, Subtype.ext ?_⟩
    show kap0 _ = _
    rw [kap0_inf (by intro h; apply io_ne 6 (u, y); have : -(io 6 (u, y)).1 = -1 := h; linarith),
      ← e]
    simp only [Dat.zc, Dat.wc, fl_fl, show D3.n = 6 from rfl, ps_io, h2, h3]; rfl

lemma kap_covering : IsCoveringMap kap := by
  have hq : IsQuotientMap kap := (kap_cont.isClosedMap).isQuotientMap kap_cont kap_surj
  have ho : IsOpenMap kap := by
    intro U hU
    rw [← hq.isOpen_preimage]
    have : kap ⁻¹' (kap '' U) = U ∪ ta ⁻¹' U := by
      ext b
      constructor
      · rintro ⟨a, ha, h⟩
        rcases kap_eq h with rfl | rfl
        · exact Or.inl ha
        · right; show ta (ta a) ∈ U; rwa [ta_ta]
      · rintro (h | h)
        · exact ⟨b, h, rfl⟩
        · exact ⟨ta b, h, kap_ta b⟩
    rw [this]; exact hU.union (hU.preimage ta_cont)
  have hl : IsLocalHomeomorph kap := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro a
    obtain ⟨V, W, hV, hW, h1, h2, h3⟩ := t2_separation (ta_ne a).symm
    have hU : IsOpen (V ∩ ta ⁻¹' W) := hV.inter (hW.preimage ta_cont)
    refine ⟨V ∩ ta ⁻¹' W, hU.mem_nhds ⟨h1, h2⟩, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (kap_cont.comp continuous_subtype_val) ?_ (ho.restrict hU)
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    rcases kap_eq (show kap x = kap y from h) with r | r
    · exact Subtype.ext r.symm
    · exfalso
      exact disjoint_left.1 h3 hy.1 (by rw [r]; exact hx.2)
  have hp : IsProperMap kap := kap_cont.isProperMap
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ hl.isLocalHomeomorphOn
  intro x _
  exact (hp.isCompact_preimage isCompact_singleton).finite <|
    hl.isLocalHomeomorphOn.isDiscrete_of_image
      (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete

/-- the covering `D3.C × D2.C → D1.C × D2.C`. -/
noncomputable def kk (p : Srf D3 D2) : Srf D1 D2 := (kap p.1, p.2)

lemma kk_covering : IsCoveringMap kk := by
  have h1 : IsLocalHomeomorph kk := by
    intro p
    obtain ⟨e, he, h⟩ := kap_covering.isLocalHomeomorph p.1
    refine ⟨e.prod (OpenPartialHomeomorph.refl _), ⟨he, mem_univ _⟩, ?_⟩
    funext q
    show (kap q.1, q.2) = (e q.1, q.2)
    rw [h]
  have hp : IsProperMap kk := h1.continuous.isProperMap
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ h1.isLocalHomeomorphOn
  intro x _
  exact (hp.isCompact_preimage isCompact_singleton).finite <|
    h1.isLocalHomeomorphOn.isDiscrete_of_image
      (subsingleton_singleton.anti (image_preimage_subset _ _)).isDiscrete

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- `f` and `g` are the two affine expressions of one smooth `(1,0)`-form. -/
def Compat (D : Dat) (f g : ℂ → ℂ → ℂ) : Prop :=
  ∀ x v, x ≠ 0 → v ^ 2 = D.q x → g x⁻¹ (v / x ^ D.n) * (-x ^ (D.n - 2)) = f x v

/-- the form `f dx/v` (finite part), `g dz/w` (infinite part), in the chart `c`. -/
noncomputable def glue (D : Dat) (f g : ℂ → ℂ → ℂ) (c : OpenPartialHomeomorph D.C ℂ) (t : ℂ) : ℂ :=
  if (c.symm t).1.1 = 1 then g (D.swap.X (D.sw c) t) (D.swap.V (D.sw c) t) * D.swap.e0 (D.sw c) t
  else f (D.X c t) (D.V c t) * D.e0 c t

variable {D : Dat} {c c' : OpenPartialHomeomorph D.C ℂ} {f g : ℂ → ℂ → ℂ}

lemma glue_fin {t : ℂ} (h1 : (c.symm t).1.1 ≠ 1) :
    glue D f g c t = f (D.X c t) (D.V c t) * D.e0 c t := if_neg h1

lemma glue_inf (hn : 2 ≤ D.n) (H : Compat D f g) (h : D.IsCh c) {t : ℂ} (ht : t ∈ c.target)
    (h2 : (c.symm t).1.1 ≠ -1) :
    glue D f g c t = g (D.swap.X (D.sw c) t) (D.swap.V (D.sw c) t) * D.swap.e0 (D.sw c) t := by
  by_cases h1 : (c.symm t).1.1 = 1
  · exact if_pos h1
  · obtain ⟨hx, eZ, eW⟩ := Dat.XV_sw h1 h2
    rw [glue_fin h1, h.e0_e1 hn ht h1 h2, eZ, eW, ← H _ _ hx (Dat.eqn ⟨ht, h1⟩)]
    ring

lemma Dat.IsCh.smX (h : D.IsCh c) : ContDiffOn ℝ ∞ (D.X c) (D.U c) :=
  (DifferentiableOn.contDiffOn (n := ∞) (fun t ht => (h.dX ht).differentiableWithinAt)
    (D.isOpen_U c)).restrict_scalars ℝ
lemma Dat.IsCh.smV (h : D.IsCh c) : ContDiffOn ℝ ∞ (D.V c) (D.U c) :=
  (DifferentiableOn.contDiffOn (n := ∞) (fun t ht => (h.dV ht).differentiableWithinAt)
    (D.isOpen_U c)).restrict_scalars ℝ
lemma Dat.IsCh.smE (h : D.IsCh c) : ContDiffOn ℝ ∞ (D.e0 c) (D.U c) :=
  (h.e0_diff.contDiffOn (n := ∞) (D.isOpen_U c)).restrict_scalars ℝ

lemma glue_smooth (hn : 2 ≤ D.n) (H : Compat D f g) (hf : ContDiff ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2))
    (hg : ContDiff ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2)) (h : D.IsCh c) :
    ContDiffOn ℝ ∞ (glue D f g c) c.target := by
  intro t ht
  apply ContDiffAt.contDiffWithinAt
  by_cases h1 : (c.symm t).1.1 = 1
  · have hU : t ∈ D.swap.U (D.sw c) := Dat.mem_U_sw ht (by rw [h1]; norm_num)
    have ho := (D.swap.isOpen_U (D.sw c)).mem_nhds hU
    have k := (hg.contDiffAt.comp t ((h.sw.smX.contDiffAt ho).prodMk (h.sw.smV.contDiffAt ho))).mul
      (h.sw.smE.contDiffAt ho)
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [ho] with s hs
    refine glue_inf hn H h (by rw [← Dat.sw_target]; exact hs.1) ?_
    intro h'; apply hs.2
    show -(c.symm s).1.1 = 1
    rw [h']; norm_num
  · have hU : t ∈ D.U c := ⟨ht, h1⟩
    have ho := (D.isOpen_U c).mem_nhds hU
    have k := (hf.contDiffAt.comp t ((h.smX.contDiffAt ho).prodMk (h.smV.contDiffAt ho))).mul
      (h.smE.contDiffAt ho)
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [ho] with s hs using glue_fin hs.2

lemma glue_trans (h : D.IsCh c) (h' : D.IsCh c') {a : D.C} (ha : a ∈ c.source)
    (ha' : a ∈ c'.source) :
    glue D f g c (c a) = glue D f g c' (c' a) * deriv (fun t => c' (c.symm t)) (c a) := by
  have hs : c.symm (c a) = a := c.left_inv ha
  have hs' : c'.symm (c' a) = a := c'.left_inv ha'
  unfold glue
  rw [hs, hs']
  split_ifs with h1
  · have := h.sw.e0_trans h'.sw (Dat.sw_source ha) (Dat.sw_source ha')
      (by show -a.1.1 ≠ 1; rw [h1]; norm_num)
    rw [Dat.sw_apply, Dat.sw_apply] at this
    have e : (fun t => D.sw c' ((D.sw c).symm t)) = fun t => c' (c.symm t) := by
      funext t; exact Dat.sw_apply _
    rw [e] at this
    have x0 : D.swap.X (D.sw c) (c a) = D.swap.X (D.sw c') (c' a) := by
      show D.zc (c.symm (c a)) = D.zc (c'.symm (c' a))
      rw [hs, hs']
    have v0 : D.swap.V (D.sw c) (c a) = D.swap.V (D.sw c') (c' a) := by
      show D.wc (c.symm (c a)) = D.wc (c'.symm (c' a))
      rw [hs, hs']
    rw [this, x0, v0]; ring
  · have x0 : D.X c (c a) = D.X c' (c' a) := by simp only [Dat.X, hs, hs']
    have v0 : D.V c (c a) = D.V c' (c' a) := by simp only [Dat.V, hs, hs']
    rw [h.e0_trans h' ha ha' h1, x0, v0]; ring

/-- product of two forms, as a section of the canonical bundle. -/
noncomputable def pr {A B : Dat} (α : (c : OpenPartialHomeomorph A.C ℂ) → ℂ → ℂ)
    (β : (d : OpenPartialHomeomorph B.C ℂ) → ℂ → ℂ) (i : Srf A B) (z : Plane) : ℂ :=
  α (chartAt ℂ i.1) (z 0) * β (chartAt ℂ i.2) (z 1)

lemma pr_section {A B : Dat} (hA : 2 ≤ A.n) (hB : 2 ≤ B.n) {f g f' g' : ℂ → ℂ → ℂ}
    (H : Compat A f g) (H' : Compat B f' g')
    (hf : ContDiff ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2)) (hg : ContDiff ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2))
    (hf' : ContDiff ℝ ∞ (fun p : ℂ × ℂ => f' p.1 p.2))
    (hg' : ContDiff ℝ ∞ (fun p : ℂ × ℂ => g' p.1 p.2)) :
    SmoothSection (gK A B) (pr (glue A f g) (glue B f' g')) := by
  refine ⟨fun i => ?_, fun i j x hi hj => ?_⟩
  · refine ContDiffOn.mul ?_ ?_
    · exact (glue_smooth hA H hf hg (isCh_chartAt A i.1)).comp (f := fun z : Plane => z 0)
        (by fun_prop) (fun z hz => (mem_pch_target.1 hz).1)
    · exact (glue_smooth hB H' hf' hg' (isCh_chartAt B i.2)).comp (f := fun z : Plane => z 1)
        (by fun_prop) (fun z hz => (mem_pch_target.1 hz).2)
  · rw [gK, det_transition i j x hi hj]
    have h1 := glue_trans (f := f) (g := g) (isCh_chartAt A i.1) (isCh_chartAt A j.1)
      (mem_pch_source.1 hi).1 (mem_pch_source.1 hj).1
    have h2 := glue_trans (f := f') (g := g') (isCh_chartAt B i.2) (isCh_chartAt B j.2)
      (mem_pch_source.1 hi).2 (mem_pch_source.1 hj).2
    show glue A f g _ (chartAt ℂ i.1 x.1) * glue B f' g' _ (chartAt ℂ i.2 x.2) =
      _ * (glue A f g _ (chartAt ℂ j.1 x.1) * glue B f' g' _ (chartAt ℂ j.2 x.2))
    rw [h1, h2]
    show _ = (deriv (fun t => chartAt ℂ j.1 ((chartAt ℂ i.1).symm t)) _ *
      deriv (fun t => chartAt ℂ j.2 ((chartAt ℂ i.2).symm t)) _) * _
    ring

lemma section_add {A B : Dat} {s t : Srf A B → Plane → ℂ} (hs : SmoothSection (gK A B) s)
    (ht : SmoothSection (gK A B) t) : SmoothSection (gK A B) (fun i z => s i z + t i z) :=
  ⟨fun i => (hs.1 i).add (ht.1 i), fun i j x hi hj => by
    simp only [hs.2 i j x hi hj, ht.2 i j x hi hj, mul_add]⟩

lemma section_smul {A B : Dat} {s : Srf A B → Plane → ℂ} (hs : SmoothSection (gK A B) s)
    (k : ℂ) : SmoothSection (gK A B) (fun i z => k * s i z) :=
  ⟨fun i => contDiffOn_const.mul (hs.1 i), fun i j x hi hj => by
    simp only [hs.2 i j x hi hj]; ring⟩

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- `1 + |x|^2` as a complex number. -/
noncomputable def rh (x : ℂ) : ℂ := 1 + x * conj x

lemma rh_eq (x : ℂ) : rh x = ((1 + Complex.normSq x : ℝ) : ℂ) := by
  rw [rh, Complex.mul_conj]; push_cast; rfl

lemma rh_ne (x : ℂ) : rh x ≠ 0 := by
  rw [rh_eq]; exact_mod_cast (one_add_pos x).ne'

lemma rh_inv {x : ℂ} (hx : x ≠ 0) : rh x⁻¹ = rh x / (x * conj x) := by
  have : conj x ≠ 0 := by simpa using hx
  simp only [rh, map_inv₀]; field_simp; ring

noncomputable def Ee (x : ℂ) : ℂ :=
  P x * conj (Aq x) ^ 2 + 1 / 64 * (x * (1 + conj x) ^ 2) * rh x ^ 4

lemma Ee_ne (x : ℂ) : Ee x ≠ 0 := by unfold Ee; rw [rh_eq]; exact E_ne x

/-- the multiplier: zero exactly at the six points `v = 0`, `P = 0`. -/
noncomputable def Mf (x v : ℂ) : ℂ :=
  rh x ^ 2 * (P x * conj (Aq x) - Complex.I / 8 * v * (1 + conj x) * rh x ^ 2) / Ee x

lemma P_inv {x : ℂ} (hx : x ≠ 0) : P x⁻¹ = P x / x ^ 6 := by
  rw [← P_rev hx]; field_simp

lemma Aq_inv {x : ℂ} (hx : x ≠ 0) : Aq x⁻¹ = -Aq x / x ^ 3 := by
  unfold Aq; field_simp; ring

lemma Ee_inv {x : ℂ} (hx : x ≠ 0) : Ee x⁻¹ = Ee x / (x * conj x) ^ 6 := by
  have h : conj x ≠ 0 := by simpa using hx
  unfold Ee
  rw [P_inv hx, Aq_inv hx, rh_inv hx]
  simp only [map_div₀, map_neg, map_pow, map_inv₀]
  field_simp; ring

lemma Mf_inv {x : ℂ} (hx : x ≠ 0) (v : ℂ) :
    Mf x⁻¹ (-(v / x ^ 4)) * (-x ^ 2) = conj x * Mf x v := by
  have h : conj x ≠ 0 := by simpa using hx
  have hE := Ee_ne x
  unfold Mf
  rw [Ee_inv hx, P_inv hx, Aq_inv hx, rh_inv hx]
  simp only [map_div₀, map_neg, map_pow, map_inv₀]
  field_simp; ring

lemma Mf_zero {x v : ℂ} (h : v ^ 2 = x * P x) : Mf x v = 0 ↔ P x = 0 := by
  constructor
  · intro h0
    have h1 : P x * conj (Aq x) - Complex.I / 8 * v * (1 + conj x) * rh x ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 h0 with h2 | h2
      · exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (rh_ne x))
      · exact absurd h2 (Ee_ne x)
    have h2 : P x * Ee x = 0 := by
      unfold Ee
      linear_combination (P x * conj (Aq x) + Complex.I / 8 * v * (1 + conj x) * rh x ^ 2) * h1 +
        (-1 / 64 * (1 + conj x) ^ 2 * rh x ^ 4) * h +
        (1 / 64 * v ^ 2 * (1 + conj x) ^ 2 * rh x ^ 4) * Complex.I_sq
    exact (mul_eq_zero.1 h2).resolve_right (Ee_ne x)
  · intro h0
    have hv : v = 0 := by rw [h0, mul_zero] at h; exact pow_eq_zero_iff two_ne_zero |>.1 h
    simp [Mf, h0, hv]

lemma smooth_conj : ContDiff ℝ ∞ (fun x : ℂ => conj x) := Complex.conjCLE.contDiff

lemma smooth_P : ContDiff ℝ ∞ P := by unfold P; fun_prop
lemma smooth_Aq : ContDiff ℝ ∞ Aq := by unfold Aq; fun_prop
lemma smooth_rh : ContDiff ℝ ∞ rh := by
  unfold rh; exact contDiff_const.add (contDiff_id.mul smooth_conj)
lemma smooth_Ee : ContDiff ℝ ∞ Ee := by
  unfold Ee
  exact (smooth_P.mul ((smooth_conj.comp smooth_Aq).pow 2)).add
    ((contDiff_const.mul (contDiff_id.mul ((contDiff_const.add smooth_conj).pow 2))).mul
      (smooth_rh.pow 4))

lemma smooth_Mf : ContDiff ℝ ∞ (fun p : ℂ × ℂ => Mf p.1 p.2) := by
  have f1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  have f2 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2) := contDiff_snd
  unfold Mf
  simp only [div_eq_mul_inv _ (Ee _)]
  refine ContDiff.mul ?_ ((smooth_Ee.comp f1).inv (fun p => Ee_ne _))
  exact ((smooth_rh.comp f1).pow 2).mul (((smooth_P.comp f1).mul
    ((smooth_conj.comp smooth_Aq).comp f1)).sub (((contDiff_const.mul f2).mul
      (contDiff_const.add (smooth_conj.comp f1))).mul ((smooth_rh.comp f1).pow 2)))

/-- the forms `x̄ M dx/v` and `M dx/v` on `D1`. -/
noncomputable def al0 := glue D1 (fun x v => conj x * Mf x v) (fun z w => Mf z (-w))
noncomputable def al1 := glue D1 (fun x v => Mf x v) (fun z w => conj z * Mf z (-w))
/-- the forms `dx/y` and `x dx/y` on `D2`. -/
noncomputable def be0 := glue D2 (fun _ _ => 1) (fun z _ => -z)
noncomputable def be1 := glue D2 (fun x _ => x) (fun _ _ => -1)

lemma compat_al0 : Compat D1 (fun x v => conj x * Mf x v) (fun z w => Mf z (-w)) :=
  fun x v hx _ => Mf_inv hx v
lemma compat_al1 : Compat D1 (fun x v => Mf x v) (fun z w => conj z * Mf z (-w)) := by
  intro x v hx _
  have h : conj x ≠ 0 := by simpa using hx
  have := Mf_inv hx v
  show conj x⁻¹ * Mf x⁻¹ (-(v / x ^ 4)) * (-x ^ 2) = Mf x v
  rw [mul_assoc, this, map_inv₀]; field_simp
lemma compat_be0 : Compat D2 (fun _ _ => 1) (fun z _ => -z) := by
  intro x v hx _
  show -x⁻¹ * -x ^ 1 = 1
  field_simp
lemma compat_be1 : Compat D2 (fun x _ => x) (fun _ _ => -1) := by
  intro x v hx _
  show -1 * -x ^ 1 = x
  ring

/-- the section `M (x' - x̄) dx/v ∧ dx'/y`. -/
noncomputable def ss (i : Srf D1 D2) (z : Plane) : ℂ := pr al1 be1 i z + (-1) * pr al0 be0 i z

lemma ss_section : SmoothSection (gK D1 D2) ss := by
  have f1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  have f2 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2) := contDiff_snd
  have m := smooth_Mf
  have m' : ContDiff ℝ ∞ (fun p : ℂ × ℂ => Mf p.1 (-p.2)) := smooth_Mf.comp (f1.prodMk f2.neg)
  exact section_add
    (pr_section (by decide) (by decide) compat_al1 compat_be1 m ((smooth_conj.comp f1).mul m') f1
      contDiff_const)
    (section_smul (pr_section (by decide) (by decide) compat_al0 compat_be0
      ((smooth_conj.comp f1).mul m) m' contDiff_const f1.neg) (-1))

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the real derivative of `f` at `z` is `α dz₀ + α' dz̄₀ + β dz₁ + β' dz̄₁`. -/
def RD (f : Plane → ℂ) (z : Plane) (α α' β β' : ℂ) : Prop :=
  ∃ L : Plane →L[ℝ] ℂ, HasFDerivAt f L z ∧
    ∀ v, L v = α * v 0 + α' * conj (v 0) + β * v 1 + β' * conj (v 1)

variable {f g : Plane → ℂ} {z : Plane} {α α' β β' a a' b b' : ℂ}

lemma RD.apply (h : RD f z α α' β β') (v : Plane) :
    fderiv ℝ f z v = α * v 0 + α' * conj (v 0) + β * v 1 + β' * conj (v 1) := by
  obtain ⟨L, h1, h2⟩ := h
  rw [h1.fderiv, h2]

lemma RD.congr (h : RD f z α α' β β') (e : g =ᶠ[𝓝 z] f) : RD g z α α' β β' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1.congr_of_eventuallyEq e, h2⟩

lemma RD.of_eq (h : RD f z α α' β β') (h1 : α = a) (h2 : α' = a') (h3 : β = b) (h4 : β' = b') :
    RD f z a a' b b' := by subst h1 h2 h3 h4; exact h

lemma RD.add (h : RD f z α α' β β') (k : RD g z a a' b b') :
    RD (fun w => f w + g w) z (α + a) (α' + a') (β + b) (β' + b') := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨M, k1, k2⟩ := k
  exact ⟨L + M, h1.add k1, fun v => by rw [ContinuousLinearMap.add_apply, h2, k2]; ring⟩

lemma RD.sub (h : RD f z α α' β β') (k : RD g z a a' b b') :
    RD (fun w => f w - g w) z (α - a) (α' - a') (β - b) (β' - b') := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨M, k1, k2⟩ := k
  exact ⟨L - M, h1.sub k1, fun v => by rw [ContinuousLinearMap.sub_apply, h2, k2]; ring⟩

lemma RD.mul (h : RD f z α α' β β') (k : RD g z a a' b b') :
    RD (fun w => f w * g w) z (f z * a + g z * α) (f z * a' + g z * α') (f z * b + g z * β)
      (f z * b' + g z * β') := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨M, k1, k2⟩ := k
  refine ⟨f z • M + g z • L, h1.mul k1, fun v => ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h2, k2, smul_eq_mul]
  ring

lemma RD.conj (h : RD f z α α' β β') :
    RD (fun w => conj (f w)) z (conj α') (conj α) (conj β') (conj β) := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp L,
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h1, fun v => ?_⟩
  show conj (L v) = _
  rw [h2]; simp only [map_add, map_mul, Complex.conj_conj]; ring

/-- at a zero of `g` only the value of the other factor matters. -/
lemma RD.mul_zero (hf : DifferentiableAt ℝ f z) (k : RD g z a a' b b') (h0 : g z = 0) :
    RD (fun w => f w * g w) z (f z * a) (f z * a') (f z * b) (f z * b') := by
  obtain ⟨M, k1, k2⟩ := k
  refine ⟨f z • M + g z • fderiv ℝ f z, hf.hasFDerivAt.mul k1, fun v => ?_⟩
  simp only [h0, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, k2, smul_eq_mul]
  ring

lemma RD.fst {u : ℂ → ℂ} {u' : ℂ} (h : HasDerivAt u u' (z 0)) :
    RD (fun w => u (w 0)) z u' 0 0 0 := by
  have p0 : HasFDerivAt (fun z : Plane => z 0) (ContinuousLinearMap.proj (R := ℂ) 0) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
  have k := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 0) z h p0
  exact ⟨_, k.restrictScalars ℝ, fun v => by simp⟩

lemma RD.snd {u : ℂ → ℂ} {u' : ℂ} (h : HasDerivAt u u' (z 1)) :
    RD (fun w => u (w 1)) z 0 0 u' 0 := by
  have p0 : HasFDerivAt (fun z : Plane => z 1) (ContinuousLinearMap.proj (R := ℂ) 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
  have k := HasDerivAt.comp_hasFDerivAt (f := fun z : Plane => z 1) z h p0
  exact ⟨_, k.restrictScalars ℝ, fun v => by simp⟩

lemma jac_mul (h p q : ℂ) : jac (h * p) (h * q) = Complex.normSq h * jac p q := by
  simp only [jac, Complex.normSq_mul]; ring

/-- densities in the finite part. -/
lemma Dat.la_fin {D : Dat} {c : OpenPartialHomeomorph D.C ℂ} {t : ℂ} (h : (c.symm t).1.1 ≠ 1) :
    D.la c t = Complex.normSq (D.e0 c t) * (1 + Complex.normSq (D.X c t) ^ (D.n - 2)) := by
  unfold Dat.la Dat.om
  rw [if_neg h, if_neg h, Complex.normSq_mul, Complex.normSq_mul, pow_zero, map_one, map_pow]
  ring

lemma Dat.la_sw {D : Dat} (hn : 2 ≤ D.n) {c : OpenPartialHomeomorph D.C ℂ} (hc : D.IsCh c) {t : ℂ}
    (ht : t ∈ c.target) (h : (c.symm t).1.1 ≠ -1) :
    D.la c t = D.swap.la (D.sw c) t := by
  have hU := Dat.mem_U_sw ht h
  rw [Dat.la_fin (D := D.swap) hU.2]
  unfold Dat.la
  rw [hc.om_eq (by omega) ht h, hc.om_eq (by omega) ht h]
  show _ = _ * (1 + _ ^ (D.n - 2))
  simp only [Complex.normSq_mul, Complex.normSq_neg, map_pow, Nat.sub_zero, Nat.sub_self, pow_zero,
    map_one]
  ring

/-- `dx = v * (dx/v)`. -/
lemma Dat.IsCh.dX_eq {D : Dat} {c : OpenPartialHomeomorph D.C ℂ} (h : D.IsCh c) {t : ℂ}
    (ht : t ∈ D.U c) : deriv (D.X c) t = D.V c t * D.e0 c t := by
  by_cases h0 : D.V c t = 0
  · have := h.rel ht
    rw [h0, mul_zero, zero_mul] at this
    rw [h0, zero_mul]
    exact (mul_eq_zero.1 this.symm).resolve_left (Dat.q'_ne ht h0)
  · unfold Dat.e0; rw [if_neg h0]; field_simp

/-- the inequality along `x' = x̄`. -/
lemma ineq_S0 {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) :
    (1 + n) * (Real.sqrt n * p) < 4 * ((1 + n ^ 2) * p) := by
  have h1 := Real.sq_sqrt hn
  have h2 := Real.sqrt_nonneg n
  set r := Real.sqrt n
  rw [← h1]
  have : (1 + r ^ 2) * r < 4 * (1 + (r ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (r - 1), sq_nonneg (r ^ 2 - r), sq_nonneg (r ^ 2 - 1), sq_nonneg r]
  nlinarith

lemma P_conj (x : ℂ) : P (conj x) = conj (P x) := by
  have e : ∀ r : ℝ, conj (r : ℂ) = r := Complex.conj_ofReal
  have k1 : conj (221 / 110 : ℂ) = 221 / 110 := by have := e (221 / 110); push_cast at this; exact this
  have k2 : conj (221 / 55 : ℂ) = 221 / 55 := by have := e (221 / 55); push_cast at this; exact this
  have k3 : conj (221 / 220 : ℂ) = 221 / 220 := by have := e (221 / 220); push_cast at this; exact this
  have k4 : conj (4 : ℂ) = 4 := by have := e 4; push_cast at this; exact this
  have k5 : conj (1 / 4 : ℂ) = 1 / 4 := by have := e (1 / 4); push_cast at this; exact this
  unfold P
  simp only [map_mul, map_add, map_sub, map_pow, map_one, k1, k2, k3, k4, k5]

/-- Symplectic and transverse along `x' = x̄`, wherever the multiplier `H` does not vanish. -/
lemma zoneA {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ}
    (hc : D1.IsCh c) (hd : D2.IsCh d) {z : Plane} (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d)
    {H F : Plane → ℂ} (hH : DifferentiableAt ℝ H z) (hHz : H z ≠ 0)
    (hF : F =ᶠ[𝓝 z] fun w => H w * (D2.X d (w 1) - conj (D1.X c (w 0))))
    (hx : D2.X d (z 1) = conj (D1.X c (z 0))) (hP : P (D1.X c (z 0)) ≠ 0) :
    ∃ α α' β β', RD F z α α' β β' ∧
      α = 0 ∧ β' = 0 ∧ α' = -H z * conj (deriv (D1.X c) (z 0)) ∧ β = H z * deriv (D2.X d) (z 1) ∧
      0 < (4 * D1.la c (z 0)) * jac β β' + D2.la d (z 1) * jac α α' := by
  have r1 := (RD.fst (z := z) (hc.dX h0).hasDerivAt).conj
  have r2 := RD.snd (z := z) (hd.dX h1).hasDerivAt
  have r := (RD.mul_zero hH (r2.sub r1) (by rw [hx, sub_self])).congr hF
  refine ⟨_, _, _, _, r, by simp, by simp, by ring, by simp, ?_⟩
  simp only [map_zero, sub_zero, zero_sub, mul_zero, neg_zero]
  rw [Dat.la_fin h0.2, Dat.la_fin h1.2, hc.dX_eq h0, hd.dX_eq h1]
  have e1 := Dat.eqn h0
  have e2 := Dat.eqn h1
  have n1 : Complex.normSq (D1.V c (z 0)) =
      Real.sqrt (Complex.normSq (D1.X c (z 0))) * ‖P (D1.X c (z 0))‖ := by
    have : D1.V c (z 0) ^ 2 = D1.X c (z 0) * P (D1.X c (z 0)) := e1
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, this, norm_mul, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have n2 : Complex.normSq (D2.V d (z 1)) = ‖P (D1.X c (z 0))‖ := by
    have : D2.V d (z 1) ^ 2 = P (D2.X d (z 1)) := e2
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, this, hx, P_conj, RCLike.norm_conj]
  have n3 : Complex.normSq (D2.X d (z 1)) = Complex.normSq (D1.X c (z 0)) := by
    rw [hx, Complex.normSq_conj]
  have hh := Complex.normSq_pos.2 hHz
  have k1 := Complex.normSq_pos.2 (hc.e0_ne h0)
  have k2 := Complex.normSq_pos.2 (hd.e0_ne h1)
  have key := ineq_S0 (Complex.normSq_nonneg (D1.X c (z 0))) (norm_pos_iff.2 hP)
  simp only [jac, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_conj, map_zero, n1, n2, n3,
    map_mul, sub_zero, zero_sub]
  show 0 < 4 * (_ * (1 + _ ^ 2)) * _ + _ * (1 + _ ^ 1) * _
  have := mul_pos (mul_pos hh (mul_pos k1 k2)) (sub_pos.2 key)
  linarith

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the inequality on the smoothed sheet `a (b - ā) = ε χ`; no smallness of `ε` is needed,
because the cut-off decreases in `|a|` and in `|b|`. -/
lemma sheet2_alg {a b : ℂ} {p q χ ε LA LB : ℝ} (hε : 0 < ε) (hp : p ≤ 0) (hq : q ≤ 0) (hχ : 0 ≤ χ)
    (h1 : a = 0 → b = 0 → χ ≠ 0) (hG : a * (b - conj a) = ε * χ) (hB : 0 < LB) (hAB : 2 * LB ≤ LA) :
    0 < LA * jac (a - ε * (q * conj b)) (-(ε * (q * b))) +
      LB * jac ((b - conj a) - ε * (p * conj a)) (-a - ε * (p * a)) := by
  have e : a * b = ((Complex.normSq a + ε * χ : ℝ) : ℂ) := by
    push_cast; rw [← Complex.mul_conj]; linear_combination hG
  have er := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.ofReal_re] at er
  have jb : jac (a - ε * (q * conj b)) (-(ε * (q * b))) =
      Complex.normSq a - 2 * ε * q * (Complex.normSq a + ε * χ) := by
    rw [← er]; simp [jac, Complex.normSq_apply]; ring
  have ja : jac ((b - conj a) - ε * (p * conj a)) (-a - ε * (p * a)) =
      Complex.normSq (b - conj a) - Complex.normSq a - 2 * ε * p * (Complex.normSq a + ε * χ) := by
    have : (Complex.normSq a + ε * χ) = a.re * b.re - a.im * b.im := er.symm
    rw [this]; simp [jac, Complex.normSq_apply]; ring
  rw [jb, ja]
  have m0 : 0 ≤ Complex.normSq a + ε * χ := add_nonneg (Complex.normSq_nonneg _) (by positivity)
  have t1 : 0 ≤ -(2 * ε * q * (Complex.normSq a + ε * χ)) := by
    have := mul_nonneg (mul_nonneg hε.le (neg_nonneg.2 hq)) m0; linarith
  have t2 : 0 ≤ -(2 * ε * p * (Complex.normSq a + ε * χ)) := by
    have := mul_nonneg (mul_nonneg hε.le (neg_nonneg.2 hp)) m0; linarith
  have na := Complex.normSq_nonneg a
  have nb := Complex.normSq_nonneg (b - conj a)
  have pos : 0 < Complex.normSq a + Complex.normSq (b - conj a) := by
    rcases eq_or_ne a 0 with ha | ha
    · subst ha
      have hb : b ≠ 0 := by
        intro hb
        have : (ε : ℂ) * χ = 0 := by rw [← hG]; simp
        have : ε * χ = 0 := by exact_mod_cast this
        rcases mul_eq_zero.1 this with h | h
        · exact hε.ne' h
        · exact h1 rfl hb h
      have : 0 < Complex.normSq (b - conj 0) := Complex.normSq_pos.2 (by simpa using hb)
      linarith
    · have := Complex.normSq_pos.2 ha; linarith
  have hA : 0 < LA := by linarith
  have s1 : 2 * LB * Complex.normSq a ≤ LA * (Complex.normSq a -
      2 * ε * q * (Complex.normSq a + ε * χ)) := by
    nlinarith [mul_nonneg hA.le t1, mul_le_mul_of_nonneg_right hAB na]
  have s2 : LB * (Complex.normSq (b - conj a) - Complex.normSq a) ≤ LB * (Complex.normSq (b - conj a)
      - Complex.normSq a - 2 * ε * p * (Complex.normSq a + ε * χ)) := by
    nlinarith [mul_nonneg hB.le t2]
  nlinarith [mul_pos hB pos]

/-- Symplectic and transverse in the smoothing region. -/
lemma zoneC {z : Plane} {A B : ℂ → ℂ} {A' B' : ℂ} (hA : HasDerivAt A A' (z 0))
    (hB : HasDerivAt B B' (z 1)) (hA' : A' ≠ 0) {χ Q F : Plane → ℂ} {p q x0 ε LA LB : ℝ}
    (hε : 0 < ε) (hp : p ≤ 0) (hq : q ≤ 0) (hx0 : 0 ≤ x0) (hχz : χ z = x0)
    (hχ : RD χ z (p * conj (A (z 0)) * A') (p * A (z 0) * conj A') (q * conj (B (z 1)) * B')
      (q * B (z 1) * conj B'))
    (h1 : A (z 0) = 0 → B (z 1) = 0 → x0 ≠ 0)
    (hQ : DifferentiableAt ℝ Q z) (hQz : Q z ≠ 0)
    (hF : F =ᶠ[𝓝 z] fun w => Q w * ((B (w 1) + conj (A (w 0))) *
      (A (w 0) * (B (w 1) - conj (A (w 0))) - ε * χ w)))
    (hz : F z = 0) (hLB : 0 < LB)
    (hAB : 2 * (LB * Complex.normSq A') ≤ LA * Complex.normSq B') :
    ∃ α α' β β', RD F z α α' β β' ∧ 0 < LA * jac β β' + LB * jac α α' := by
  set a := A (z 0) with ha
  set b := B (z 1) with hb
  have rA := RD.fst (z := z) hA
  have rB := RD.snd (z := z) hB
  have rs := rB.add rA.conj
  have rc : RD (fun _ : Plane => (ε : ℂ)) z 0 0 0 0 :=
    ⟨0, hasFDerivAt_const _ _, fun v => by simp⟩
  have rG := (rA.mul (rB.sub rA.conj)).sub (rc.mul hχ)
  have hz' : (b + conj a) * (a * (b - conj a) - ε * x0) = 0 := by
    have := hF.eq_of_nhds
    rw [hz] at this
    have h2 := (mul_eq_zero.1 this.symm).resolve_left hQz
    rw [hχz] at h2; exact h2
  have r := (RD.mul_zero hQ (rs.mul rG) (by rw [hχz]; exact hz')).congr hF
  refine ⟨_, _, _, _, r, ?_⟩
  have hA2 := Complex.normSq_pos.2 hA'
  have hLB' := mul_pos hLB hA2
  have hq0 := Complex.normSq_pos.2 hQz
  simp only [← ha, ← hb, hχz, map_zero]
  rcases mul_eq_zero.1 hz' with h | h
  · -- the sheet `b = -ā`
    have hbb : b = -conj a := eq_neg_of_add_eq_zero_left h
    set G : ℂ := a * (b - conj a) - ε * x0 with hG
    have hG0 : G ≠ 0 := by
      have e : G = ((-(2 * Complex.normSq a + ε * x0) : ℝ) : ℂ) := by
        rw [hG, hbb]; push_cast; rw [← Complex.mul_conj]; ring
      rw [e]
      have : 0 < 2 * Complex.normSq a + ε * x0 := by
        rcases eq_or_ne a 0 with h0 | h0
        · have hx1 : 0 < x0 := lt_of_le_of_ne hx0 (Ne.symm (h1 h0 (by rw [hbb, h0]; simp)))
          have := Complex.normSq_nonneg a; positivity
        · have := Complex.normSq_pos.2 h0; positivity
      exact_mod_cast (neg_lt_zero.2 this).ne
    simp only [h, zero_mul, zero_add, add_zero, mul_zero]
    have e1 : jac (Q z * (G * B')) 0 = Complex.normSq (Q z) * Complex.normSq G * Complex.normSq B' := by
      simp [jac, Complex.normSq_mul]; ring
    have e2 : jac 0 (Q z * (G * conj A')) =
        -(Complex.normSq (Q z) * Complex.normSq G * Complex.normSq A') := by
      simp [jac, Complex.normSq_mul, Complex.normSq_conj]; ring
    rw [e1, e2]
    have := mul_pos hq0 (Complex.normSq_pos.2 hG0)
    nlinarith [mul_pos this hLB', mul_le_mul_of_nonneg_left hAB this.le]
  · -- the sheet `G = 0`
    have hG : a * (b - conj a) = ε * x0 := sub_eq_zero.1 h
    have hs : b + conj a ≠ 0 := by
      intro h'
      have hbb : b = -conj a := eq_neg_of_add_eq_zero_left h'
      have e : ((-(2 * Complex.normSq a) : ℝ) : ℂ) = ((ε * x0 : ℝ) : ℂ) := by
        push_cast; rw [← hG, hbb, ← Complex.mul_conj]; ring
      have e' : -(2 * Complex.normSq a) = ε * x0 := by exact_mod_cast e
      have n := Complex.normSq_nonneg a
      have m : 0 ≤ ε * x0 := by positivity
      have a0 : a = 0 := Complex.normSq_eq_zero.1 (by linarith)
      have x00 : x0 = 0 := by
        rcases mul_eq_zero.1 (show ε * x0 = 0 by linarith) with h | h
        · exact absurd h hε.ne'
        · exact h
      exact h1 a0 (by rw [hbb, a0]; simp) x00
    have key := sheet2_alg (LA := LA * Complex.normSq B') (LB := LB * Complex.normSq A') hε hp hq hx0
      h1 hG hLB' (by linarith)
    simp only [h, zero_mul, add_zero, zero_add, mul_zero, zero_sub, sub_zero]
    have e1 : jac (Q z * ((b + conj a) * (a * B' - ε * (q * conj b * B'))))
        (Q z * ((b + conj a) * -(ε * (q * b * conj B')))) =
        Complex.normSq (Q z) * Complex.normSq (b + conj a) * Complex.normSq B' *
          jac (a - ε * (q * conj b)) (-(ε * (q * b))) := by
      rw [show Q z * ((b + conj a) * (a * B' - ε * (q * conj b * B'))) =
          (Q z * (b + conj a) * B') * (a - ε * (q * conj b)) by ring,
        show Q z * ((b + conj a) * -(ε * (q * b * conj B'))) =
          (Q z * (b + conj a) * conj B') * (-(ε * (q * b))) by ring]
      simp only [jac, Complex.normSq_mul, Complex.normSq_conj]; ring
    have e2 : jac (Q z * ((b + conj a) * ((b - conj a) * A' - ε * (p * conj a * A'))))
        (Q z * ((b + conj a) * (a * -conj A' - ε * (p * a * conj A')))) =
        Complex.normSq (Q z) * Complex.normSq (b + conj a) * Complex.normSq A' *
          jac ((b - conj a) - ε * (p * conj a)) (-a - ε * (p * a)) := by
      rw [show Q z * ((b + conj a) * ((b - conj a) * A' - ε * (p * conj a * A'))) =
          (Q z * (b + conj a) * A') * ((b - conj a) - ε * (p * conj a)) by ring,
        show Q z * ((b + conj a) * (a * -conj A' - ε * (p * a * conj A'))) =
          (Q z * (b + conj a) * conj A') * (-a - ε * (p * a)) by ring]
      simp only [jac, Complex.normSq_mul, Complex.normSq_conj]; ring
    rw [e1, e2]
    have := mul_pos (mul_pos hq0 (Complex.normSq_pos.2 hs)) key
    linarith

/-- Transverse along the fibres over the zeros of `P`. -/
lemma zoneB {c : OpenPartialHomeomorph D1.C ℂ} (hc : D1.IsCh c) {z : Plane} (h0 : z 0 ∈ D1.U c)
    (hP : P (D1.X c (z 0)) = 0) {H F : Plane → ℂ} (hH : DifferentiableAt ℝ H z) (hHz : H z ≠ 0)
    (hF : F =ᶠ[𝓝 z] fun w => H w * Mf (D1.X c (w 0)) (D1.V c (w 0))) :
    ∃ α, RD F z α 0 0 0 ∧ α ≠ 0 := by
  set x := D1.X c (z 0) with hx
  have hV : D1.V c (z 0) = 0 := by
    have : D1.V c (z 0) ^ 2 = x * P x := Dat.eqn h0
    rw [hP, mul_zero] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hX' : deriv (D1.X c) (z 0) = 0 := by rw [hc.dX_eq h0, hV, zero_mul]
  have hV' : deriv (D1.V c) (z 0) ≠ 0 := by
    have := hc.e0_ne h0
    unfold Dat.e0 at this
    rw [if_pos hV] at this
    intro h; rw [h] at this; simp at this
  have dX : DifferentiableAt ℝ (fun w : Plane => D1.X c (w 0)) z :=
    ((RD.fst (z := z) (hc.dX h0).hasDerivAt)).choose_spec.1.differentiableAt
  have sm : ∀ {u : ℂ → ℂ}, ContDiff ℝ ∞ u → DifferentiableAt ℝ (fun w : Plane => u (D1.X c (w 0))) z :=
    fun hu => (hu.differentiable (by simp) _).comp z dX
  have rP : RD (fun w : Plane => P (D1.X c (w 0))) z 0 0 0 0 := by
    have := RD.fst (z := z) ((P_der x).comp (z 0) (hc.dX h0).hasDerivAt)
    rw [hX', mul_zero] at this; exact this
  have rV := RD.fst (z := z) (hc.dV h0).hasDerivAt
  have s1 := RD.mul_zero (sm (smooth_conj.comp smooth_Aq)) rP hP
  have hb : ContDiff ℝ ∞ (fun x : ℂ => Complex.I / 8 * (1 + conj x) * rh x ^ 2) :=
    (contDiff_const.mul (contDiff_const.add smooth_conj)).mul (smooth_rh.pow 2)
  have s2 := RD.mul_zero (sm hb) rV hV
  have hk : ContDiff ℝ ∞ (fun x : ℂ => rh x ^ 2 * (Ee x)⁻¹) :=
    (smooth_rh.pow 2).mul (smooth_Ee.inv Ee_ne)
  have r := (RD.mul_zero (hH.mul (sm hk)) (s1.sub s2)
    (by show _ * P x - _ * D1.V c (z 0) = 0; rw [hP, hV]; ring)).congr
      (g := F) (hF.trans (Eventually.of_forall fun w => by
        show H w * Mf (D1.X c (w 0)) (D1.V c (w 0)) = _
        simp only [Mf, Function.comp, Pi.mul_apply]; ring))
  refine ⟨_, r.of_eq rfl (by simp) (by simp) (by simp), ?_⟩
  have hx1 : 1 + conj x ≠ 0 := by
    intro h
    have : x = -1 := by
      have := congrArg conj (eq_neg_of_add_eq_zero_right h)
      simpa using this
    rw [this] at hP; unfold P at hP; norm_num at hP
  simp only [mul_zero, zero_sub, Pi.mul_apply]
  refine mul_ne_zero (mul_ne_zero hHz (mul_ne_zero (pow_ne_zero _ (rh_ne _)) (inv_ne_zero (Ee_ne _))))
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hx1) (pow_ne_zero _ (rh_ne _))) hV'))
  exact div_ne_zero Complex.I_ne_zero (by norm_num)

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- `(P y - P x)/(y - x)`. -/
noncomputable def Hh (x y : ℂ) : ℂ :=
  (y + x - 221 / 110) * (y ^ 2 - 221 / 55 * y + 4) * (y ^ 2 - 221 / 220 * y + 1 / 4) +
  (x ^ 2 - 221 / 110 * x + 1) * (y + x - 221 / 55) * (y ^ 2 - 221 / 220 * y + 1 / 4) +
  (x ^ 2 - 221 / 110 * x + 1) * (x ^ 2 - 221 / 55 * x + 4) * (y + x - 221 / 220)

lemma Hh_eq (x y : ℂ) : (y - x) * Hh x y = P y - P x := by unfold Hh P; ring
lemma Hh_diag (x : ℂ) : Hh x x = P' x := by unfold Hh P'; ring

lemma P_fact (x : ℂ) : P x = (x - 11 / 10) * (x - 10 / 11) * ((x - 11 / 5) * (x - 20 / 11)) *
    ((x - 11 / 20) * (x - 5 / 11)) := by unfold P; ring

lemma P_real {w : ℂ} (h : P w = 0) : ∃ r : ℝ, (r : ℂ) = w ∧ 2 / 5 < r ∧ r < 5 / 2 := by
  rcases P_roots h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨11 / 10, by push_cast; rfl, by norm_num, by norm_num⟩,
    ⟨10 / 11, by push_cast; rfl, by norm_num, by norm_num⟩,
    ⟨11 / 5, by push_cast; rfl, by norm_num, by norm_num⟩,
    ⟨20 / 11, by push_cast; rfl, by norm_num, by norm_num⟩,
    ⟨11 / 20, by push_cast; rfl, by norm_num, by norm_num⟩,
    ⟨5 / 11, by push_cast; rfl, by norm_num, by norm_num⟩]

/-- distinct roots are at distance `> 9/100`. -/
lemma P_sep {w w' : ℂ} (h : P w = 0) (h' : P w' = 0) (hd : ‖w - w'‖ < 9 / 100) : w = w' := by
  have key : ∀ {w : ℂ}, P w = 0 → ∃ r : ℝ, (r : ℂ) = w ∧ (r = 11 / 10 ∨ r = 10 / 11 ∨ r = 11 / 5 ∨
      r = 20 / 11 ∨ r = 11 / 20 ∨ r = 5 / 11) := by
    intro w h
    rcases P_roots h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨11 / 10, by push_cast; rfl, by simp⟩, ⟨10 / 11, by push_cast; rfl, by simp⟩,
      ⟨11 / 5, by push_cast; rfl, by simp⟩, ⟨20 / 11, by push_cast; rfl, by simp⟩,
      ⟨11 / 20, by push_cast; rfl, by simp⟩, ⟨5 / 11, by push_cast; rfl, by simp⟩]
  obtain ⟨r, rfl, hr⟩ := key h
  obtain ⟨s, rfl, hs⟩ := key h'
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hd
  congr 1
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | rfl
  | (exfalso; norm_num at hd)

/-- what is needed near a pair `(w, w)`, `w` a root of `P`. -/
def Nice (x y : ℂ) : Prop :=
  x ∈ Complex.slitPlane ∧ Hh (conj x) y ≠ 0 ∧ P' x ≠ 0 ∧ P' y ≠ 0 ∧
  (1 + Complex.normSq y) * ‖x‖ * Complex.normSq (P' x) ≤
    2 * ((1 + Complex.normSq x ^ 2) * Complex.normSq (P' y)) ∧
  0 < (conj (1 + x * y) ^ 2).re

lemma cont_P' : Continuous P' := by unfold P'; fun_prop

lemma nice_near {w : ℂ} (h : P w = 0) : ∀ᶠ p : ℂ × ℂ in 𝓝 (w, w), Nice p.1 p.2 := by
  obtain ⟨r, rfl, h1, h2⟩ := P_real h
  have hs := P_simple h
  have hn := Complex.normSq_pos.2 hs
  have cn := Complex.continuous_normSq
  have cc := Complex.continuous_conj
  have f1 : Continuous fun p : ℂ × ℂ => p.1 := continuous_fst
  have f2 : Continuous fun p : ℂ × ℂ => p.2 := continuous_snd
  have cH : Continuous fun p : ℂ × ℂ => Hh (conj p.1) p.2 := by
    have c1 : Continuous fun p : ℂ × ℂ => conj p.1 := cc.comp f1
    unfold Hh; fun_prop
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_
    (Eventually.and ?_ ?_))))
  · exact f1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (Or.inl (by show 0 < ((r : ℂ)).re; rw [Complex.ofReal_re]; linarith)))
  · refine cH.continuousAt.eventually_ne ?_
    simp only [Complex.conj_ofReal, Hh_diag]; exact hs
  · exact (cont_P'.comp f1).continuousAt.eventually_ne hs
  · exact (cont_P'.comp f2).continuousAt.eventually_ne hs
  · have c1 : Continuous fun p : ℂ × ℂ => (1 + Complex.normSq p.2) * ‖p.1‖ * Complex.normSq (P' p.1) :=
      ((continuous_const.add (cn.comp f2)).mul f1.norm).mul (cn.comp (cont_P'.comp f1))
    have c2 : Continuous fun p : ℂ × ℂ =>
        2 * ((1 + Complex.normSq p.1 ^ 2) * Complex.normSq (P' p.2)) :=
      continuous_const.mul ((continuous_const.add ((cn.comp f1).pow 2)).mul (cn.comp (cont_P'.comp f2)))
    refine (c1.continuousAt.eventually_lt c2.continuousAt ?_).mono fun p hp => hp.le
    have r0 : 0 < r := by linarith
    simp only [Complex.normSq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
    have : (1 + r * r) * r < 2 * (1 + (r * r) ^ 2) := by
      nlinarith [sq_nonneg (r - 1), sq_nonneg (r * r - r), sq_nonneg (r * r - 1), sq_nonneg r]
    nlinarith
  · have c1 : Continuous fun p : ℂ × ℂ => (conj (1 + p.1 * p.2) ^ 2).re :=
      Complex.continuous_re.comp ((cc.comp (continuous_const.add (f1.mul f2))).pow 2)
    refine c1.continuousAt.eventually_const_lt ?_
    have : (conj (1 + (r : ℂ) * r) ^ 2) = (((1 + r * r) ^ 2 : ℝ) : ℂ) := by
      push_cast; simp
    show 0 < (conj (1 + (r : ℂ) * r) ^ 2).re
    rw [this, Complex.ofReal_re]; positivity

lemma exists_del : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ w, P w = 0 → ∀ x y, ‖x - w‖ < δ → ‖y - w‖ < δ →
    Nice x y := by
  have hf : {w : ℂ | P w = 0}.Finite := by
    refine (Set.toFinite ({11 / 10, 10 / 11, 11 / 5, 20 / 11, 11 / 20, 5 / 11} : Set ℂ)).subset ?_
    intro w hw
    simpa using P_roots hw
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ w ∈ {w : ℂ | P w = 0}, ∀ x y, ‖x - w‖ < δ → ‖y - w‖ < δ →
      Nice x y := by
    rw [hf.eventually_all]
    intro w hw
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 (nice_near hw)
    filter_upwards [Ioo_mem_nhdsGT he] with δ hδ x y hx hy
    refine @h (x, y) ?_
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hx.trans hδ.2, hy.trans hδ.2⟩
  obtain ⟨δ, h, h2⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 100 by norm_num))).exists
  exact ⟨δ, h2.1, h2.2.le, h⟩

noncomputable def del : ℝ := exists_del.choose
lemma del_pos : 0 < del := exists_del.choose_spec.1
lemma del_le : del ≤ 1 / 100 := exists_del.choose_spec.2.1
lemma del_nice {w x y : ℂ} (h : P w = 0) (hx : ‖x - w‖ < del) (hy : ‖y - w‖ < del) : Nice x y :=
  exists_del.choose_spec.2.2 w h x y hx hy

/-- threshold for `|P x|^2`. -/
noncomputable def ro : ℝ := (del ^ 6) ^ 2 / 2
lemma ro_pos : 0 < ro := by have := del_pos; unfold ro; positivity

lemma near_root {x : ℂ} (h : Complex.normSq (P x) < 2 * ro) : ∃ w, P w = 0 ∧ ‖x - w‖ < del := by
  by_contra hc
  push Not at hc
  have h1 := hc (11 / 10) (by rw [P_fact]; ring)
  have h2 := hc (10 / 11) (by rw [P_fact]; ring)
  have h3 := hc (11 / 5) (by rw [P_fact]; ring)
  have h4 := hc (20 / 11) (by rw [P_fact]; ring)
  have h5 := hc (11 / 20) (by rw [P_fact]; ring)
  have h6 := hc (5 / 11) (by rw [P_fact]; ring)
  have d := del_pos.le
  have k : del ^ 6 ≤ ‖P x‖ := by
    rw [P_fact]
    simp only [norm_mul]
    calc del ^ 6 = del * del * (del * del) * (del * del) := by ring
      _ ≤ _ := by gcongr
  rw [Complex.normSq_eq_norm_sq] at h
  have := pow_le_pow_left₀ (by positivity) k 2
  unfold ro at h; linarith

/-- the cut-off: `1` on `[0, ro/2]`, `0` on `[ro, ∞)`, decreasing. -/
noncomputable def gc (s : ℝ) : ℝ := Real.smoothTransition (2 - 2 / ro * s)

lemma gc_smooth : ContDiff ℝ ∞ gc :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
lemma gc_nonneg (s : ℝ) : 0 ≤ gc s := Real.smoothTransition.nonneg _
lemma gc_zero {s : ℝ} (h : ro ≤ s) : gc s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have := ro_pos
  have : 2 / ro * ro ≤ 2 / ro * s := mul_le_mul_of_nonneg_left h (by positivity)
  rw [div_mul_cancel₀ _ ro_pos.ne'] at this; linarith
lemma gc_one {s : ℝ} (h : s ≤ ro / 2) : gc s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := ro_pos
  have h2 : 2 / ro * s ≤ 2 / ro * (ro / 2) := mul_le_mul_of_nonneg_left h (by positivity)
  have : 2 / ro * (ro / 2) = 1 := by field_simp
  linarith
lemma gc_anti : Antitone gc := by
  intro s t h
  have := ro_pos
  apply Real.smoothTransition.monotone
  have h2 : 2 / ro * s ≤ 2 / ro * t := mul_le_mul_of_nonneg_left h (by positivity)
  linarith
lemma gc_deriv (s : ℝ) : deriv gc s ≤ 0 := gc_anti.deriv_nonpos

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- principal square root. -/
noncomputable def sq (x : ℂ) : ℂ := x ^ (1 / 2 : ℂ)
lemma sq_sq (x : ℂ) : sq x ^ 2 = x := cpow_half_sq x
lemma sq_ne {x : ℂ} (h : x ≠ 0) : sq x ≠ 0 := by
  intro h0; have := sq_sq x; rw [h0] at this; apply h; rw [← this]; simp
lemma sq_diffAt {x : ℂ} (h : x ∈ Complex.slitPlane) : DifferentiableAt ℂ sq x :=
  ((hasDerivAt_id x).cpow_const h).differentiableAt
lemma sq_smooth {x : ℂ} (h : x ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ sq x := by
  have : DifferentiableOn ℂ sq Complex.slitPlane := fun x hx =>
    (sq_diffAt hx).differentiableWithinAt
  exact ((this.contDiffOn (n := ∞) Complex.isOpen_slitPlane).contDiffAt
    (Complex.isOpen_slitPlane.mem_nhds h)).restrict_scalars ℝ

/-- the non-vanishing factor near the points `(w, w)`. -/
noncomputable def Qq (x a y : ℂ) : ℂ :=
  rh x ^ 2 * (a * conj (Aq x) - Complex.I / 8 * sq x * (1 + conj x) * rh x ^ 2) * (Ee x)⁻¹ *
    (Hh (conj x) y)⁻¹

noncomputable def ch (x y : ℂ) : ℝ := gc (Complex.normSq (P x)) * gc (Complex.normSq (P y))

/-- the perturbation, supported near the six points `(w, w)`. -/
noncomputable def Phi (x v x' y : ℂ) : ℂ :=
  if ‖x - x'‖ < 1 / 25 then Qq x (v / sq x) x' * (y + conj (v / sq x)) * ch x x' else 0

lemma Phi_zero1 {x v x' y : ℂ} (h : ro ≤ Complex.normSq (P x)) : Phi x v x' y = 0 := by
  unfold Phi ch; rw [gc_zero h]; simp
lemma Phi_zero2 {x v x' y : ℂ} (h : ro ≤ Complex.normSq (P x')) : Phi x v x' y = 0 := by
  unfold Phi ch; rw [gc_zero h]; simp

/-- the smoothing region. -/
def Hot (x x' : ℂ) : Prop :=
  ‖x - x'‖ < 1 / 25 ∧ Complex.normSq (P x) < 2 * ro ∧ Complex.normSq (P x') < 2 * ro

lemma Hot.nice {x x' : ℂ} (h : Hot x x') : Nice x x' := by
  obtain ⟨w, hw, h1⟩ := near_root h.2.1
  obtain ⟨w', hw', h2⟩ := near_root h.2.2
  have hd := del_le
  have : w = w' := by
    apply P_sep hw hw'
    calc ‖w - w'‖ = ‖(x - x') - (x - w) + (x' - w')‖ := by congr 1; ring
      _ ≤ ‖x - x'‖ + ‖x - w‖ + ‖x' - w'‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < 9 / 100 := by linarith [h.1]
  subst this
  exact del_nice hw h1 h2

lemma not_hot {x x' : ℂ} (h1 : Complex.normSq (P x) < 2 * ro) (h2 : Complex.normSq (P x') < 2 * ro)
    (h : 1 / 25 ≤ ‖x - x'‖) : 1 / 25 < ‖x - x'‖ := by
  obtain ⟨w, hw, k1⟩ := near_root h1
  obtain ⟨w', hw', k2⟩ := near_root h2
  have hd := del_le
  by_cases e : w = w'
  · subst e
    exfalso
    have : ‖x - x'‖ ≤ ‖x - w‖ + ‖x' - w‖ := by
      rw [show x - x' = (x - w) - (x' - w) by ring]; exact norm_sub_le _ _
    linarith
  · have : 9 / 100 ≤ ‖w - w'‖ := by
      by_contra hc; push Not at hc; exact e (P_sep hw hw' hc)
    have : ‖w - w'‖ ≤ ‖x - x'‖ + ‖x - w‖ + ‖x' - w'‖ := by
      calc ‖w - w'‖ = ‖(x - x') - (x - w) + (x' - w')‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith

/-- the factorisation near `(w, w)`. -/
lemma hot_id {x v x' y : ℂ} (h : Hot x x') (hv : v ^ 2 = x * P x) (hy : y ^ 2 = P x') :
    Mf x v * (x' - conj x) = Qq x (v / sq x) x' * ((y + conj (v / sq x)) *
      (v / sq x * (y - conj (v / sq x)))) := by
  have hn := h.nice
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hn.1
  have hs := sq_ne hx0
  set a := v / sq x with ha
  have hva : v = a * sq x := by rw [ha]; field_simp
  have hP : P x = a ^ 2 := by
    rw [ha, div_pow, sq_sq, hv]; field_simp
  have hH := Hh_eq (conj x) x'
  rw [P_conj, hP, ← hy, map_pow] at hH
  have hE := Ee_ne x
  have hM : Mf x v = a * (rh x ^ 2 * (a * conj (Aq x) - Complex.I / 8 * sq x * (1 + conj x) *
      rh x ^ 2) * (Ee x)⁻¹) := by
    unfold Mf; rw [hP, hva, div_eq_mul_inv]; ring
  have hX : x' - conj x = (y ^ 2 - conj a ^ 2) * (Hh (conj x) x')⁻¹ := by
    rw [← hH]; field_simp [hn.2.1]
  rw [hM, hX]; unfold Qq; ring

lemma Qq_ne {x v x' : ℂ} (h : Hot x x') (hv : v ^ 2 = x * P x) : Qq x (v / sq x) x' ≠ 0 := by
  have hn := h.nice
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hn.1
  have hs := sq_ne hx0
  have hE := Ee_ne x
  refine mul_ne_zero ?_ (inv_ne_zero hn.2.1)
  by_cases h0 : v = 0
  · rw [h0, zero_div]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (rh_ne _)) ?_) (inv_ne_zero hE)
    rw [zero_mul, zero_sub, neg_ne_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num)) hs) ?_)
      (pow_ne_zero _ (rh_ne _))
    intro h1
    have : x = -1 := by
      have := congrArg conj (eq_neg_of_add_eq_zero_right h1)
      simpa using this
    have h2 := hn.1
    rw [this] at h2
    rcases Complex.mem_slitPlane_iff.1 h2 with h2 | h2 <;> norm_num at h2
  · have hP : P x ≠ 0 := by intro h1; rw [h1, mul_zero] at hv; exact h0 (pow_eq_zero_iff two_ne_zero |>.1 hv)
    have hM : Mf x v ≠ 0 := fun h1 => hP ((Mf_zero hv).1 h1)
    intro h1
    apply hM
    have e : Mf x v = v / sq x * (rh x ^ 2 * (v / sq x * conj (Aq x) - Complex.I / 8 * sq x *
        (1 + conj x) * rh x ^ 2) * (Ee x)⁻¹) := by
      have hP2 : P x = (v / sq x) ^ 2 := by rw [div_pow, sq_sq, hv]; field_simp
      unfold Mf; rw [hP2, div_eq_mul_inv]
      nth_rewrite 2 [show v = v / sq x * sq x by field_simp]
      ring
    rw [e, h1, mul_zero]

/-- far out on the curve `P` is large. -/
lemma far {D : Dat} {p : D.C} (h1 : p.1.1 ≠ 1) (h : 4 / 5 < p.1.1) :
    ro ≤ Complex.normSq (P (D.xc p)) := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw, k⟩ := near_root (hc.trans (by linarith [ro_pos]))
  obtain ⟨r, rfl, r1, r2⟩ := P_real hw
  have e := congrArg Prod.fst (D.pt p h1).2
  rw [← e] at h
  simp only [io] at h
  have hp := one_add_pos (D.xc p)
  rw [lt_div_iff₀ hp] at h
  have hn : ‖D.xc p‖ < 3 := by
    calc ‖D.xc p‖ = ‖(D.xc p - r) + r‖ := by rw [sub_add_cancel]
      _ ≤ ‖D.xc p - r‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ < 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith [del_le]
  have := Complex.normSq_eq_norm_sq (D.xc p)
  nlinarith [norm_nonneg (D.xc p)]

/-- the perturbation as a section, in the charts `c`, `d`. -/
noncomputable def phc (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ :=
  if (c.symm (z 0)).1.1 = 1 ∨ (d.symm (z 1)).1.1 = 1 then 0
  else Phi (D1.X c (z 0)) (D1.V c (z 0)) (D2.X d (z 1)) (D2.V d (z 1)) * (D1.e0 c (z 0) * D2.e0 d (z 1))

section
variable {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ} {z : Plane}

lemma ev0 {s : Set ℂ} (h : s ∈ 𝓝 (z 0)) : ∀ᶠ w in 𝓝 z, w 0 ∈ s :=
  (continuous_apply 0).continuousAt.eventually h
lemma ev1 {s : Set ℂ} (h : s ∈ 𝓝 (z 1)) : ∀ᶠ w in 𝓝 z, w 1 ∈ s :=
  (continuous_apply 1).continuousAt.eventually h

lemma hot_or (h0 : z 0 ∈ c.target) (h1 : z 1 ∈ d.target) (hc : D1.IsCh c) (hd : D2.IsCh d) :
    (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ Hot (D1.X c (z 0)) (D2.X d (z 1))) ∨
      ∀ᶠ w in 𝓝 z, phc c d w = 0 := by
  by_cases a0 : 4 / 5 < (c.symm (z 0)).1.1
  · right
    have o : IsOpen (c.target ∩ c.symm ⁻¹' {a | 4 / 5 < a.1.1}) :=
      c.isOpen_inter_preimage_symm (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [ev0 (o.mem_nhds ⟨h0, a0⟩)] with w hw
    unfold phc; split_ifs with h
    · rfl
    · rw [Phi_zero1 (show ro ≤ Complex.normSq (P (D1.X c (w 0))) from
        far (fun h' => h (Or.inl h')) hw.2), zero_mul]
  by_cases a1 : 4 / 5 < (d.symm (z 1)).1.1
  · right
    have o : IsOpen (d.target ∩ d.symm ⁻¹' {a | 4 / 5 < a.1.1}) :=
      d.isOpen_inter_preimage_symm (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [ev1 (o.mem_nhds ⟨h1, a1⟩)] with w hw
    unfold phc; split_ifs with h
    · rfl
    · rw [Phi_zero2 (show ro ≤ Complex.normSq (P (D2.X d (w 1))) from
        far (fun h' => h (Or.inr h')) hw.2), zero_mul]
  have u0 : z 0 ∈ D1.U c := ⟨h0, fun h => a0 (by rw [show (c.symm (z 0)).1.1 = 1 from h]; norm_num)⟩
  have u1 : z 1 ∈ D2.U d := ⟨h1, fun h => a1 (by rw [show (d.symm (z 1)).1.1 = 1 from h]; norm_num)⟩
  have cX : ContinuousAt (fun w : Plane => D1.X c (w 0)) z :=
    (hc.dX u0).continuousAt.comp (f := fun w : Plane => w 0) (continuous_apply 0).continuousAt
  have cY : ContinuousAt (fun w : Plane => D2.X d (w 1)) z :=
    (hd.dX u1).continuousAt.comp (f := fun w : Plane => w 1) (continuous_apply 1).continuousAt
  have cP := P_diff.continuous
  have cn := Complex.continuous_normSq
  have rp := ro_pos
  by_cases b0 : Complex.normSq (P (D1.X c (z 0))) < 2 * ro
  swap
  · right
    have := ((cn.comp cP).continuousAt.comp cX).eventually_const_lt
      (show ro < Complex.normSq (P (D1.X c (z 0))) by linarith)
    filter_upwards [this] with w hw
    unfold phc; split_ifs with h
    · rfl
    · rw [Phi_zero1 (le_of_lt hw), zero_mul]
  by_cases b1 : Complex.normSq (P (D2.X d (z 1))) < 2 * ro
  swap
  · right
    have := ((cn.comp cP).continuousAt.comp cY).eventually_const_lt
      (show ro < Complex.normSq (P (D2.X d (z 1))) by linarith)
    filter_upwards [this] with w hw
    unfold phc; split_ifs with h
    · rfl
    · rw [Phi_zero2 (le_of_lt hw), zero_mul]
  by_cases b2 : ‖D1.X c (z 0) - D2.X d (z 1)‖ < 1 / 25
  · exact Or.inl ⟨u0, u1, b2, b0, b1⟩
  · right
    have := (cX.sub cY).norm.eventually_const_lt (not_hot b0 b1 (not_lt.1 b2))
    filter_upwards [this] with w hw
    unfold phc Phi; split_ifs with h h'
    · rfl
    · exact absurd h' (not_lt.2 (le_of_lt hw))
    · rw [zero_mul]

lemma hot_open (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d) (hc : D1.IsCh c) (hd : D2.IsCh d)
    (h : Hot (D1.X c (z 0)) (D2.X d (z 1))) :
    ∀ᶠ w in 𝓝 z, w 0 ∈ D1.U c ∧ w 1 ∈ D2.U d ∧ Hot (D1.X c (w 0)) (D2.X d (w 1)) := by
  have cX : ContinuousAt (fun w : Plane => D1.X c (w 0)) z :=
    (hc.dX h0).continuousAt.comp (f := fun w : Plane => w 0) (continuous_apply 0).continuousAt
  have cY : ContinuousAt (fun w : Plane => D2.X d (w 1)) z :=
    (hd.dX h1).continuousAt.comp (f := fun w : Plane => w 1) (continuous_apply 1).continuousAt
  have cP := P_diff.continuous
  have cn := Complex.continuous_normSq
  filter_upwards [ev0 ((D1.isOpen_U c).mem_nhds h0), ev1 ((D2.isOpen_U d).mem_nhds h1),
    (cX.sub cY).norm.eventually_lt_const h.1,
    ((cn.comp cP).continuousAt.comp cX).eventually_lt_const h.2.1,
    ((cn.comp cP).continuousAt.comp cY).eventually_lt_const h.2.2] with w a b c d e
  exact ⟨a, b, c, d, e⟩

lemma phc_hot (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d) (h : Hot (D1.X c (z 0)) (D2.X d (z 1))) :
    phc c d z = Qq (D1.X c (z 0)) (D1.V c (z 0) / sq (D1.X c (z 0))) (D2.X d (z 1)) *
      (D2.V d (z 1) + conj (D1.V c (z 0) / sq (D1.X c (z 0)))) *
        ch (D1.X c (z 0)) (D2.X d (z 1)) * (D1.e0 c (z 0) * D2.e0 d (z 1)) := by
  unfold phc Phi
  rw [if_neg (not_or.2 ⟨h0.2, h1.2⟩), if_pos h.1]

lemma sm0 {u : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (h : z 0 ∈ s) :
    ContDiffAt ℝ ∞ (fun w : Plane => u (w 0)) z :=
  (hu.contDiffAt (hs.mem_nhds h)).comp z (f := fun w : Plane => w 0) (by fun_prop)
lemma sm1 {u : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (h : z 1 ∈ s) :
    ContDiffAt ℝ ∞ (fun w : Plane => u (w 1)) z :=
  (hu.contDiffAt (hs.mem_nhds h)).comp z (f := fun w : Plane => w 1) (by fun_prop)

lemma cdc {u : ℂ → ℂ} {f : Plane → ℂ} (hu : ContDiffAt ℝ ∞ u (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w => u (f w)) z := ContDiffAt.comp (g := u) (f := f) z hu hf
lemma cdc2 {u : ℂ × ℂ → ℂ} {f g : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (fun w => u (f w, g w)) z :=
  ContDiffAt.comp (g := u) (f := fun w => (f w, g w)) z hu.contDiffAt (hf.prodMk hg)

lemma smooth_a (hc : D1.IsCh c) (h0 : z 0 ∈ D1.U c) (hx : D1.X c (z 0) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun w : Plane => D1.V c (w 0) / sq (D1.X c (w 0))) z := by
  have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX h0
  have V1 := sm0 (z := z) (D1.isOpen_U c) hc.smV h0
  have s1 : ContDiffAt ℝ ∞ (fun w : Plane => sq (D1.X c (w 0))) z := 
    cdc (u := sq) (f := fun w : Plane => D1.X c (w 0)) (sq_smooth hx) X1
  simp only [div_eq_mul_inv]
  exact V1.mul (s1.inv (sq_ne (Complex.slitPlane_ne_zero hx)))

lemma smooth_Q (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d)
    (h : Hot (D1.X c (z 0)) (D2.X d (z 1))) :
    ContDiffAt ℝ ∞ (fun w : Plane =>
      Qq (D1.X c (w 0)) (D1.V c (w 0) / sq (D1.X c (w 0))) (D2.X d (w 1))) z := by
  have hn := h.nice
  have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX h0
  have Y1 := sm1 (z := z) (D2.isOpen_U d) hd.smX h1
  have a1 := smooth_a hc h0 hn.1
  have s1 : ContDiffAt ℝ ∞ (fun w : Plane => sq (D1.X c (w 0))) z := 
    cdc (u := sq) (f := fun w : Plane => D1.X c (w 0)) (sq_smooth hn.1) X1
  have c1 : ContDiffAt ℝ ∞ (fun w : Plane => conj (D1.X c (w 0))) z :=
    cdc (u := fun x => conj x) (f := fun w : Plane => D1.X c (w 0)) smooth_conj.contDiffAt X1
  have r1 : ContDiffAt ℝ ∞ (fun w : Plane => rh (D1.X c (w 0))) z := 
    cdc (u := rh) (f := fun w : Plane => D1.X c (w 0)) smooth_rh.contDiffAt X1
  have A1 : ContDiffAt ℝ ∞ (fun w : Plane => conj (Aq (D1.X c (w 0)))) z :=
    cdc (u := fun x => conj (Aq x)) (f := fun w : Plane => D1.X c (w 0))
      (smooth_conj.comp smooth_Aq).contDiffAt X1
  have E1 : ContDiffAt ℝ ∞ (fun w : Plane => Ee (D1.X c (w 0))) z := 
    cdc (u := Ee) (f := fun w : Plane => D1.X c (w 0)) smooth_Ee.contDiffAt X1
  have H1 : ContDiffAt ℝ ∞ (fun w : Plane => Hh (conj (D1.X c (w 0))) (D2.X d (w 1))) z := by
    have : ContDiff ℝ ∞ (fun p : ℂ × ℂ => Hh p.1 p.2) := by unfold Hh; fun_prop
    exact cdc2 (u := fun p => Hh p.1 p.2) this c1 Y1
  have k1 : ContDiffAt ℝ ∞ (fun w : Plane => Complex.I / 8 * sq (D1.X c (w 0)) *
      (1 + conj (D1.X c (w 0))) * rh (D1.X c (w 0)) ^ 2) z :=
    ((contDiffAt_const.mul s1).mul (contDiffAt_const.add c1)).mul (r1.pow 2)
  have k2 := (a1.mul A1).sub k1
  have k3 := E1.inv (Ee_ne _)
  have k4 := H1.inv hn.2.1
  unfold Qq
  exact (((r1.pow 2).mul k2).mul k3).mul k4

lemma smooth_ch (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d) :
    ContDiffAt ℝ ∞ (fun w : Plane => ((ch (D1.X c (w 0)) (D2.X d (w 1)) : ℝ) : ℂ)) z := by
  have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX h0
  have Y1 := sm1 (z := z) (D2.isOpen_U d) hd.smX h1
  have n1 : ContDiff ℝ ∞ Complex.normSq := by
    have : ContDiff ℝ ∞ (fun x : ℂ => x.re * x.re + x.im * x.im) :=
      (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    rwa [show (fun x : ℂ => x.re * x.re + x.im * x.im) = Complex.normSq from
      funext fun x => (Complex.normSq_apply x).symm] at this
  have g1 : ContDiff ℝ ∞ (fun x : ℂ => gc (Complex.normSq (P x))) := gc_smooth.comp (n1.comp smooth_P)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((g1.contDiffAt.comp z X1).mul (g1.contDiffAt.comp z Y1))

lemma phc_smooth (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ c.target) (h1 : z 1 ∈ d.target) :
    ContDiffAt ℝ ∞ (phc c d) z := by
  rcases hot_or h0 h1 hc hd with ⟨u0, u1, h⟩ | h
  · have Y1 := sm1 (z := z) (D2.isOpen_U d) hd.smV u1
    have e1 := sm0 (z := z) (D1.isOpen_U c) hc.smE u0
    have e2 := sm1 (z := z) (D2.isOpen_U d) hd.smE u1
    refine ContDiffAt.congr_of_eventuallyEq ((((smooth_Q hc hd u0 u1 h).mul (Y1.add
      (smooth_conj.contDiffAt.comp z (smooth_a hc u0 h.nice.1)))).mul
        (smooth_ch hc hd u0 u1)).mul (e1.mul e2)) ?_
    filter_upwards [hot_open u0 u1 hc hd h] with w hw using phc_hot hw.1 hw.2.1 hw.2.2
  · exact contDiffAt_const.congr_of_eventuallyEq h

end

/-- the perturbation as a section of the canonical bundle. -/
noncomputable def ph (i : Srf D1 D2) (z : Plane) : ℂ := phc (chartAt ℂ i.1) (chartAt ℂ i.2) z

lemma ph_section : SmoothSection (gK D1 D2) ph := by
  refine ⟨fun i z hz => ?_, fun i j x hi hj => ?_⟩
  · exact (phc_smooth (isCh_chartAt D1 i.1) (isCh_chartAt D2 i.2) (mem_pch_target.1 hz).1
      (mem_pch_target.1 hz).2).contDiffWithinAt
  · rw [gK, det_transition i j x hi hj]
    have i1 := (mem_pch_source.1 hi).1
    have i2 := (mem_pch_source.1 hi).2
    have j1 := (mem_pch_source.1 hj).1
    have j2 := (mem_pch_source.1 hj).2
    show phc _ _ ![chartAt ℂ i.1 x.1, chartAt ℂ i.2 x.2] =
      _ * phc _ _ ![chartAt ℂ j.1 x.1, chartAt ℂ j.2 x.2]
    unfold phc Dat.X Dat.V
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (chartAt ℂ i.1).left_inv i1,
      (chartAt ℂ i.2).left_inv i2, (chartAt ℂ j.1).left_inv j1, (chartAt ℂ j.2).left_inv j2]
    split_ifs with h
    · rw [mul_zero]
    · rw [(isCh_chartAt D1 i.1).e0_trans (isCh_chartAt D1 j.1) i1 j1 (fun h' => h (Or.inl h')),
        (isCh_chartAt D2 i.2).e0_trans (isCh_chartAt D2 j.2) i2 j2 (fun h' => h (Or.inr h'))]
      show _ = (deriv (fun t => chartAt ℂ j.1 ((chartAt ℂ i.1).symm t)) _ *
        deriv (fun t => chartAt ℂ j.2 ((chartAt ℂ i.2).symm t)) _) * _
      ring

/-- the section cutting out `S`. -/
noncomputable def sS (i : Srf D1 D2) (z : Plane) : ℂ := ss i z + (-1) * ph i z

lemma sS_section : SmoothSection (gK D1 D2) sS :=
  section_add ss_section (section_smul ph_section (-1))

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- chain rule for a real function of a real-valued function. -/
lemma RD.real {r : Plane → ℝ} {z : Plane} {α β : ℂ}
    (h : RD (fun w => (r w : ℂ)) z α (conj α) β (conj β)) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (r z)) :
    RD (fun w => ((g (r w) : ℝ) : ℂ)) z (g' * α) (g' * conj α) (g' * β) (g' * conj β) := by
  obtain ⟨L, h1, h2⟩ := h
  have k1 : HasFDerivAt r (Complex.reCLM.comp L) z := Complex.reCLM.hasFDerivAt.comp z h1
  have k2 := hg.comp_hasFDerivAt z k1
  refine ⟨_, Complex.ofRealCLM.hasFDerivAt.comp z k2, fun v => ?_⟩
  show ((g' * (L v).re : ℝ) : ℂ) = _
  have e : (((L v).re : ℝ) : ℂ) = L v := by
    rw [Complex.re_eq_add_conj, h2]
    simp only [map_add, map_mul, Complex.conj_conj]; ring
  push_cast; rw [e, h2]; ring

variable {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ} {z : Plane}

/-- the coordinate `a = v / √x` and its derivative. -/
lemma der_a (hc : D1.IsCh c) {t : ℂ} (h : t ∈ D1.U c) (hx : D1.X c t ∈ Complex.slitPlane)
    (hP : P' (D1.X c t) ≠ 0) :
    HasDerivAt (fun t => D1.V c t / sq (D1.X c t))
      (D1.e0 c t * P' (D1.X c t) * sq (D1.X c t) / 2) t := by
  have hs := sq_ne (Complex.slitPlane_ne_zero hx)
  have hx0 := Complex.slitPlane_ne_zero hx
  have dV := (hc.dV h).hasDerivAt
  have dX := (hc.dX h).hasDerivAt
  have dS := (sq_diffAt hx).hasDerivAt.comp t dX
  have dA := dV.div dS hs
  refine dA.congr_deriv ?_
  have dq : deriv D1.q (D1.X c t) = P (D1.X c t) + D1.X c t * P' (D1.X c t) := by
    have : HasDerivAt (fun x => x * P x) (1 * P (D1.X c t) + D1.X c t * P' (D1.X c t)) (D1.X c t) :=
      (hasDerivAt_id _).fun_mul (P_der _)
    rw [one_mul] at this; exact this.deriv
  have eq1 : D1.V c t ^ 2 = D1.X c t * P (D1.X c t) := Dat.eqn h
  by_cases h0 : D1.V c t = 0
  · have hP0 : P (D1.X c t) = 0 := by
      rw [h0] at eq1
      exact (mul_eq_zero.1 (eq1.symm.trans (by norm_num))).resolve_left hx0
    have e : D1.e0 c t = 2 * deriv (D1.V c) t / (D1.X c t * P' (D1.X c t)) := by
      unfold Dat.e0; rw [if_pos h0, dq, hP0, zero_add]
    rw [e, h0]
    have := sq_sq (D1.X c t)
    simp only [Function.comp]
    field_simp
    linear_combination (-(deriv (D1.V c) t) * sq (D1.X c t)) * this
  · -- differentiate `a ^ 2 = P x`
    have k1 := dA.fun_pow 2
    have k2 := (P_der (D1.X c t)).comp t dX
    have hev : (fun t => (D1.V c t / sq (D1.X c t)) ^ 2) =ᶠ[𝓝 t] P ∘ D1.X c := by
      have : ∀ᶠ s in 𝓝 t, D1.X c s ∈ Complex.slitPlane :=
        (hc.dX h).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hx)
      filter_upwards [(D1.isOpen_U c).mem_nhds h, this] with s hs hs'
      have e : D1.V c s ^ 2 = D1.X c s * P (D1.X c s) := Dat.eqn hs
      have := Complex.slitPlane_ne_zero hs'
      show _ = P (D1.X c s)
      rw [div_pow, sq_sq, e]; field_simp
    have k3 := k1.unique (k2.congr_of_eventuallyEq hev)
    have k4 : P' (D1.X c t) * deriv (D1.X c) t = P' (D1.X c t) * (D1.V c t * D1.e0 c t) := by
      rw [hc.dX_eq h]
    have ha : D1.V c t / sq (D1.X c t) ≠ 0 := div_ne_zero h0 hs
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (Eq.trans ?_ ((k3.trans k4).trans ?_))
    · simp [Function.comp]
    · field_simp

lemma der_b (hd : D2.IsCh d) {t : ℂ} (h : t ∈ D2.U d) (hP : P' (D2.X d t) ≠ 0) :
    HasDerivAt (D2.V d) (D2.e0 d t * P' (D2.X d t) / 2) t := by
  refine (hd.dV h).hasDerivAt.congr_deriv ?_
  have dq : deriv D2.q (D2.X d t) = P' (D2.X d t) := (P_der _).deriv
  rw [hd.e0_eq h (by rw [dq]; exact hP), dq]; field_simp

/-- the section in arbitrary charts. -/
noncomputable def ssc (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ := al1 c (z 0) * be1 d (z 1) + (-1) * (al0 c (z 0) * be0 d (z 1))
noncomputable def sSc (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ := ssc c d z + (-1) * phc c d z

lemma sS_eq (i : Srf D1 D2) (z : Plane) : sS i z = sSc (chartAt ℂ i.1) (chartAt ℂ i.2) z := rfl

lemma ssc_fin (h0 : (c.symm (z 0)).1.1 ≠ 1) (h1 : (d.symm (z 1)).1.1 ≠ 1) :
    ssc c d z = Mf (D1.X c (z 0)) (D1.V c (z 0)) * (D2.X d (z 1) - conj (D1.X c (z 0))) *
      (D1.e0 c (z 0) * D2.e0 d (z 1)) := by
  unfold ssc al1 al0 be0 be1
  rw [glue_fin h0, glue_fin h0, glue_fin h1, glue_fin h1]; ring

lemma ssc_inf (hc : D1.IsCh c) (hd : D2.IsCh d) (t0 : z 0 ∈ c.target) (t1 : z 1 ∈ d.target)
    (h0 : (c.symm (z 0)).1.1 ≠ -1) (h1 : (d.symm (z 1)).1.1 ≠ -1) :
    ssc c d z = Mf (D1.swap.X (D1.sw c) (z 0)) (-D1.swap.V (D1.sw c) (z 0)) *
      (D2.swap.X (D2.sw d) (z 1) - conj (D1.swap.X (D1.sw c) (z 0))) *
      (D1.swap.e0 (D1.sw c) (z 0) * D2.swap.e0 (D2.sw d) (z 1)) := by
  unfold ssc al1 al0 be0 be1
  rw [glue_inf (by decide) compat_al1 hc t0 h0, glue_inf (by decide) compat_al0 hc t0 h0,
    glue_inf (by decide) compat_be0 hd t1 h1, glue_inf (by decide) compat_be1 hd t1 h1]
  ring

lemma swap_D1 : D1.swap = D1 := rfl
lemma swap_D2 : D2.swap = D2 := rfl

/-- positivity of `s` in the smoothing region. -/
lemma pos_hot (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d)
    (h : Hot (D1.X c (z 0)) (D2.X d (z 1))) (hz : sSc c d z = 0) :
    ∃ α α' β β', RD (sSc c d) z α α' β β' ∧
      0 < (4 * D1.la c (z 0)) * jac β β' + D2.la d (z 1) * jac α α' := by
  have hn := h.nice
  have dA := der_a hc h0 hn.1 hn.2.2.1
  have dB := der_b hd h1 hn.2.2.2.1
  have hs := sq_ne (Complex.slitPlane_ne_zero hn.1)
  have e0 := hc.e0_ne h0
  have e1 := hd.e0_ne h1
  set x := D1.X c (z 0) with hx
  set y := D2.X d (z 1) with hy
  have v1 : D1.V c (z 0) ^ 2 = x * P x := Dat.eqn h0
  have v2 : D2.V d (z 1) ^ 2 = P y := Dat.eqn h1
  have a2 : (D1.V c (z 0) / sq x) ^ 2 = P x := by
    have := Complex.slitPlane_ne_zero hn.1
    rw [div_pow, sq_sq, v1]; field_simp
  -- the derivative of the cut-off
  have rP := RD.fst (z := z) ((P_der x).comp (z 0) (hc.dX h0).hasDerivAt)
  have rP' := RD.snd (z := z) ((P_der y).comp (z 1) (hd.dX h1).hasDerivAt)
  have g1 : ∀ s, HasDerivAt gc (deriv gc s) s := fun s =>
    (gc_smooth.differentiable (by simp) s).hasDerivAt
  have dP1 : P' x * deriv (D1.X c) (z 0) = 2 * (D1.V c (z 0) / sq x) *
      (D1.e0 c (z 0) * P' x * sq x / 2) := by
    rw [hc.dX_eq h0]; field_simp
  have dP2 : P' y * deriv (D2.X d) (z 1) = 2 * D2.V d (z 1) * (D2.e0 d (z 1) * P' y / 2) := by
    rw [hd.dX_eq h1]; ring
  have n1 : RD (fun w : Plane => ((Complex.normSq (P (D1.X c (w 0))) : ℝ) : ℂ)) z
      (conj (P x) * (P' x * deriv (D1.X c) (z 0)))
      (conj (conj (P x) * (P' x * deriv (D1.X c) (z 0)))) 0 (conj 0) := by
    refine ((rP.mul rP.conj).of_eq ?_ ?_ ?_ ?_).congr (Eventually.of_forall fun w =>
      (Complex.mul_conj _).symm)
    all_goals simp [Function.comp, ← hx]
  have n2 : RD (fun w : Plane => ((Complex.normSq (P (D2.X d (w 1))) : ℝ) : ℂ)) z
      0 (conj 0) (conj (P y) * (P' y * deriv (D2.X d) (z 1)))
      (conj (conj (P y) * (P' y * deriv (D2.X d) (z 1)))) := by
    refine ((rP'.mul rP'.conj).of_eq ?_ ?_ ?_ ?_).congr (Eventually.of_forall fun w =>
      (Complex.mul_conj _).symm)
    all_goals simp [Function.comp, ← hy]
  have m1 := n1.real (g1 _)
  have m2 := n2.real (g1 _)
  have m := m1.mul m2
  set a := D1.V c (z 0) / sq x with ha
  set b := D2.V d (z 1) with hb
  set A' := D1.e0 c (z 0) * P' x * sq x / 2 with hA'
  set B' := D2.e0 d (z 1) * P' y / 2 with hB'
  have hA0 : A' ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero e0 hn.2.2.1) hs) two_ne_zero
  have ro0 := ro_pos
  have hQ : DifferentiableAt ℝ (fun w : Plane =>
      Qq (D1.X c (w 0)) (D1.V c (w 0) / sq (D1.X c (w 0))) (D2.X d (w 1)) *
        (D1.e0 c (w 0) * D2.e0 d (w 1))) z :=
    ((smooth_Q hc hd h0 h1 h).mul ((sm0 (z := z) (D1.isOpen_U c) hc.smE h0).mul
      (sm1 (z := z) (D2.isOpen_U d) hd.smE h1))).differentiableAt (by simp)
  have hLB : 0 < D2.la d (z 1) := hd.la_pos h1.1
  refine zoneC (z := z) (A := fun t => D1.V c t / sq (D1.X c t)) (B := D2.V d) (ε := 1)
    (χ := fun w => ((ch (D1.X c (w 0)) (D2.X d (w 1)) : ℝ) : ℂ)) (x0 := ch x y)
    (p := 2 * deriv gc (Complex.normSq (P x)) * Complex.normSq a * gc (Complex.normSq (P y)))
    (q := 2 * deriv gc (Complex.normSq (P y)) * Complex.normSq b * gc (Complex.normSq (P x)))
    dA dB hA0 one_pos ?_ ?_ (mul_nonneg (gc_nonneg _) (gc_nonneg _)) rfl ?_ ?_ hQ ?_ ?_ hz hLB ?_
  · have := mul_nonneg (mul_nonneg (neg_nonneg.2 (gc_deriv (Complex.normSq (P x))))
      (Complex.normSq_nonneg a)) (gc_nonneg (Complex.normSq (P y)))
    linarith
  · have := mul_nonneg (mul_nonneg (neg_nonneg.2 (gc_deriv (Complex.normSq (P y))))
      (Complex.normSq_nonneg b)) (gc_nonneg (Complex.normSq (P x)))
    linarith
  · have ea : ((Complex.normSq a : ℝ) : ℂ) = a * conj a := (Complex.mul_conj a).symm
    have eb : ((Complex.normSq b : ℝ) : ℂ) = b * conj b := (Complex.mul_conj b).symm
    have cx : conj (P x) = conj a ^ 2 := by rw [← a2, map_pow]
    have cy : conj (P y) = conj b ^ 2 := by rw [← v2, map_pow]
    refine (m.of_eq ?_ ?_ ?_ ?_).congr (Eventually.of_forall fun w => by
      simp only [ch]; push_cast; rfl)
    · simp only [← hx, ← hy, ← ha, ← hb]
      rw [dP1, cx]; push_cast; rw [ea]; ring
    · simp only [← hx, ← hy, ← ha, ← hb]
      rw [dP1, cx]; simp only [map_zero, map_mul, map_pow, Complex.conj_conj, map_ofNat]
      push_cast; rw [ea]; ring
    · simp only [← hx, ← hy, ← hb]
      rw [dP2, cy]; push_cast; rw [eb]; ring
    · simp only [← hx, ← hy, ← hb]
      rw [dP2, cy]; simp only [map_zero, map_mul, map_pow, Complex.conj_conj, map_ofNat]
      push_cast; rw [eb]; ring
  · intro ha0 hb0
    have ha0' : a = 0 := ha0
    have hb0' : b = 0 := hb0
    have p1 : P x = 0 := by rw [← a2, ha0']; ring
    have p2 : P y = 0 := by rw [← v2, hb0']; ring
    unfold ch
    rw [p1, p2, map_zero, gc_one (by linarith)]; norm_num
  · exact mul_ne_zero (Qq_ne h v1) (mul_ne_zero e0 e1)
  · filter_upwards [hot_open h0 h1 hc hd h] with w hw
    have w1 : D1.V c (w 0) ^ 2 = D1.X c (w 0) * P (D1.X c (w 0)) := Dat.eqn hw.1
    have w2 : D2.V d (w 1) ^ 2 = P (D2.X d (w 1)) := Dat.eqn hw.2.1
    unfold sSc
    rw [ssc_fin hw.1.2 hw.2.1.2, phc_hot hw.1 hw.2.1 hw.2.2, hot_id hw.2.2 w1 w2]
    push_cast; ring
  · rw [Dat.la_fin h0.2, Dat.la_fin h1.2]
    have k := hn.2.2.2.2.1
    have nA : Complex.normSq A' = Complex.normSq (D1.e0 c (z 0)) * Complex.normSq (P' x) * ‖x‖ / 4 := by
      have : Complex.normSq (sq x) = ‖x‖ := by
        rw [Complex.normSq_eq_norm_sq, ← norm_pow, sq_sq]
      rw [hA', map_div₀, map_mul, map_mul, this]; norm_num [Complex.normSq_ofNat]
    have nB : Complex.normSq B' = Complex.normSq (D2.e0 d (z 1)) * Complex.normSq (P' y) / 4 := by
      rw [hB', map_div₀, map_mul]; norm_num [Complex.normSq_ofNat]
    rw [nA, nB]
    have k0 := mul_nonneg (Complex.normSq_nonneg (D1.e0 c (z 0)))
      (Complex.normSq_nonneg (D2.e0 d (z 1)))
    have k2 := mul_le_mul_of_nonneg_left k k0
    show 2 * (_ * (1 + Complex.normSq y ^ 1) * _) ≤ 4 * (_ * (1 + Complex.normSq x ^ 2)) * _
    rw [pow_one]
    linarith

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

lemma inf_zero {D : Dat} {a : D.C} (h : a.1.1 = 1) : D.zc a = 0 := by
  have h' : (D.flH a).1.1 ≠ 1 := by show -a.1.1 ≠ 1; rw [h]; norm_num
  have e := congrArg Prod.fst (D.swap.pt (D.flH a) h').2
  have e2 : (Complex.normSq (D.zc a) - 1) / (1 + Complex.normSq (D.zc a)) = -a.1.1 := e
  have := (one_add_pos (D.zc a)).ne'
  rw [h] at e2
  field_simp at e2
  exact Complex.normSq_eq_zero.1 (by linarith)

variable {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ} {z : Plane}

lemma dZ0 {H : Plane → ℂ} (e : (d.symm (z 1)).1.1 = 1) : D2.swap.X (D2.sw d) (z 1) = 0 :=
  inf_zero e

/-- where `s` vanishes outside the smoothing region, and its derivative there. -/
lemma pos_cold (hc : D1.IsCh c) (hd : D2.IsCh d) (t0 : z 0 ∈ c.target) (t1 : z 1 ∈ d.target)
    (hev : ∀ᶠ w in 𝓝 z, phc c d w = 0) (hz : sSc c d z = 0)
    (hnh : ¬ (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ Hot (D1.X c (z 0)) (D2.X d (z 1)))) :
    (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ D2.X d (z 1) = conj (D1.X c (z 0)) ∧ P (D1.X c (z 0)) ≠ 0 ∧
      ∃ α' β, RD (sSc c d) z 0 α' β 0 ∧
        0 < (4 * D1.la c (z 0)) * jac β 0 + D2.la d (z 1) * jac 0 α' ∧
        (D1.V c (z 0) = 0 → α' = 0)) ∨
    ((c.symm (z 0)).1.1 = 1 ∧ (d.symm (z 1)).1.1 = 1 ∧ ∃ β, RD (sSc c d) z 0 0 β 0 ∧
        0 < (4 * D1.la c (z 0)) * jac β 0 + D2.la d (z 1) * jac 0 0) ∨
    (z 0 ∈ D1.U c ∧ P (D1.X c (z 0)) = 0 ∧ ∃ α, RD (sSc c d) z α 0 0 0 ∧ α ≠ 0) := by
  have hF : sSc c d =ᶠ[𝓝 z] ssc c d := by
    filter_upwards [hev] with w hw
    unfold sSc; rw [hw]; ring
  have hs0 : ssc c d z = 0 := by rw [← hF.eq_of_nhds]; exact hz
  by_cases i0 : (c.symm (z 0)).1.1 = 1
  · right; left
    have m0 : (c.symm (z 0)).1.1 ≠ -1 := by rw [i0]; norm_num
    have hZ : D1.swap.X (D1.sw c) (z 0) = 0 := inf_zero i0
    have hU := Dat.mem_U_sw t0 m0
    have hW : D1.swap.V (D1.sw c) (z 0) = 0 := by
      have : D1.swap.V (D1.sw c) (z 0) ^ 2 =
        D1.swap.X (D1.sw c) (z 0) * P (D1.swap.X (D1.sw c) (z 0)) := Dat.eqn hU
      rw [hZ, zero_mul] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
    have e1 := hc.sw.e0_ne hU
    have hM : Mf 0 (-0) ≠ 0 := by
      intro h
      have := (Mf_zero (x := 0) (v := -0) (by simp)).1 h
      rw [P_zero] at this; exact one_ne_zero this
    by_cases i1 : (d.symm (z 1)).1.1 = 1
    · refine ⟨i0, i1, ?_⟩
      have m1 : (d.symm (z 1)).1.1 ≠ -1 := by rw [i1]; norm_num
      have hU' := Dat.mem_U_sw t1 m1
      have hZ' : D2.swap.X (D2.sw d) (z 1) = 0 := inf_zero i1
      let C : OpenPartialHomeomorph D1.C ℂ := D1.sw c
      let E : OpenPartialHomeomorph D2.C ℂ := D2.sw d
      have hC : D1.IsCh C := hc.sw
      have hE : D2.IsCh E := hd.sw
      have uC : z 0 ∈ D1.U C := hU
      have uE : z 1 ∈ D2.U E := hU'
      have X1 := sm0 (z := z) (D1.isOpen_U C) hC.smX uC
      have V1 := sm0 (z := z) (D1.isOpen_U C) hC.smV uC
      have hH : ContDiffAt ℝ ∞ (fun w : Plane => Mf (D1.X C (w 0)) (-D1.V C (w 0)) *
          (D1.e0 C (w 0) * D2.e0 E (w 1))) z :=
        (cdc2 (u := fun p => Mf p.1 p.2) smooth_Mf X1 V1.neg).mul
          ((sm0 (z := z) (D1.isOpen_U C) hC.smE uC).mul (sm1 (z := z) (D2.isOpen_U E) hE.smE uE))
      have eX : D1.X C (z 0) = 0 := hZ
      have eV : D1.V C (z 0) = 0 := hW
      have eY : D2.X E (z 1) = 0 := hZ'
      obtain ⟨α, α', β, β', r, h1, h2, h3, h4, h5⟩ := zoneA hC hE uC uE
        (F := sSc c d) (hH.differentiableAt (by simp))
        (by
          show Mf (D1.X C (z 0)) (-D1.V C (z 0)) * (D1.e0 C (z 0) * D2.e0 E (z 1)) ≠ 0
          rw [eX, eV]
          exact mul_ne_zero hM (mul_ne_zero e1 (hd.sw.e0_ne hU')))
        (by
          have oc := (D1.isOpen_U C).mem_nhds uC
          have od := (D2.isOpen_U E).mem_nhds uE
          filter_upwards [hF, ev0 oc, ev1 od] with w hw k0 k1
          have k0' : w 0 ∈ c.target := by have := k0.1; rwa [← Dat.sw_target (c := c)]
          have k1' : w 1 ∈ d.target := by have := k1.1; rwa [← Dat.sw_target (c := d)]
          have j0 : (c.symm (w 0)).1.1 ≠ -1 := fun h => k0.2 (by
            show -(c.symm (w 0)).1.1 = 1; rw [h]; norm_num)
          have j1 : (d.symm (w 1)).1.1 ≠ -1 := fun h => k1.2 (by
            show -(d.symm (w 1)).1.1 = 1; rw [h]; norm_num)
          rw [hw, ssc_inf hc hd k0' k1' j0 j1]
          show Mf (D1.X C (w 0)) (-D1.V C (w 0)) * (D2.X E (w 1) - conj (D1.X C (w 0))) *
            (D1.e0 C (w 0) * D2.e0 E (w 1)) = _
          ring)
        (by rw [eX, eY, map_zero]) (by rw [eX, P_zero]; exact one_ne_zero)
      have h6 : α' = 0 := by rw [h3, hC.dX_eq uC, eV]; simp
      subst h1 h2 h6
      refine ⟨β, r, ?_⟩
      rw [Dat.la_sw (by decide) hc t0 m0, Dat.la_sw (by decide) hd t1 m1]
      exact h5
    · exfalso
      have a1 : al1 c (z 0) = 0 := by
        unfold al1; rw [glue_inf (by decide) compat_al1 hc t0 m0, hZ]; simp
      have a0 : al0 c (z 0) ≠ 0 := by
        unfold al0; rw [glue_inf (by decide) compat_al0 hc t0 m0, hZ, hW]
        exact mul_ne_zero hM e1
      have b0 : be0 d (z 1) ≠ 0 := by
        unfold be0; rw [glue_fin i1, one_mul]; exact hd.e0_ne ⟨t1, i1⟩
      unfold ssc at hs0
      rw [a1, zero_mul, zero_add] at hs0
      exact mul_ne_zero (by norm_num) (mul_ne_zero a0 b0) hs0
  · have u0 : z 0 ∈ D1.U c := ⟨t0, i0⟩
    have eq1 : D1.V c (z 0) ^ 2 = D1.X c (z 0) * P (D1.X c (z 0)) := Dat.eqn u0
    have e0 := hc.e0_ne u0
    have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX u0
    have V1 := sm0 (z := z) (D1.isOpen_U c) hc.smV u0
    have E1 := sm0 (z := z) (D1.isOpen_U c) hc.smE u0
    have cX1 : ContDiffAt ℝ ∞ (fun w : Plane => conj (D1.X c (w 0))) z :=
      cdc (u := fun x => conj x) (f := fun w : Plane => D1.X c (w 0)) smooth_conj.contDiffAt X1
    by_cases i1 : (d.symm (z 1)).1.1 = 1
    · right; right
      have m1 : (d.symm (z 1)).1.1 ≠ -1 := by rw [i1]; norm_num
      have hU' := Dat.mem_U_sw t1 m1
      have hZ' : D2.swap.X (D2.sw d) (z 1) = 0 := inf_zero i1
      have b0 : be0 d (z 1) = 0 := by
        unfold be0; rw [glue_inf (by decide) compat_be0 hd t1 m1, hZ']; simp
      have b1 : be1 d (z 1) ≠ 0 := by
        unfold be1; rw [glue_inf (by decide) compat_be1 hd t1 m1]
        exact mul_ne_zero (by norm_num) (hd.sw.e0_ne hU')
      have a1 : al1 c (z 0) = Mf (D1.X c (z 0)) (D1.V c (z 0)) * D1.e0 c (z 0) := glue_fin i0
      have hP : P (D1.X c (z 0)) = 0 := by
        rw [← Mf_zero eq1]
        unfold ssc at hs0
        rw [b0, mul_zero, mul_zero, add_zero, a1] at hs0
        exact (mul_eq_zero.1 ((mul_eq_zero.1 hs0).resolve_right b1)).resolve_right e0
      refine ⟨u0, hP, ?_⟩
      have B1 : ContDiffAt ℝ ∞ (fun w : Plane => be1 d (w 1)) z :=
        sm1 d.open_target (glue_smooth (by decide) compat_be1 contDiff_fst contDiff_const hd) t1
      have B0 : ContDiffAt ℝ ∞ (fun w : Plane => be0 d (w 1)) z :=
        sm1 d.open_target (glue_smooth (by decide) compat_be0 contDiff_const contDiff_fst.neg hd) t1
      refine zoneB hc u0 hP (H := fun w => D1.e0 c (w 0) * (be1 d (w 1) - conj (D1.X c (w 0)) *
        be0 d (w 1))) ((E1.mul (B1.sub (cX1.mul B0))).differentiableAt (by simp)) ?_ ?_
      · show D1.e0 c (z 0) * (be1 d (z 1) - conj (D1.X c (z 0)) * be0 d (z 1)) ≠ 0
        rw [b0, mul_zero, sub_zero]; exact mul_ne_zero e0 b1
      · filter_upwards [hF, ev0 ((D1.isOpen_U c).mem_nhds u0)] with w hw k0
        rw [hw]; unfold ssc al1 al0
        rw [glue_fin k0.2, glue_fin k0.2]; ring
    · have u1 : z 1 ∈ D2.U d := ⟨t1, i1⟩
      have e1 := hd.e0_ne u1
      have Y1 := sm1 (z := z) (D2.isOpen_U d) hd.smX u1
      have E2 := sm1 (z := z) (D2.isOpen_U d) hd.smE u1
      have hev2 : sSc c d =ᶠ[𝓝 z] fun w => Mf (D1.X c (w 0)) (D1.V c (w 0)) *
          (D2.X d (w 1) - conj (D1.X c (w 0))) * (D1.e0 c (w 0) * D2.e0 d (w 1)) := by
        filter_upwards [hF, ev0 ((D1.isOpen_U c).mem_nhds u0), ev1 ((D2.isOpen_U d).mem_nhds u1)]
          with w hw k0 k1
        rw [hw, ssc_fin k0.2 k1.2]
      by_cases hP : P (D1.X c (z 0)) = 0
      · right; right
        have hne : D2.X d (z 1) ≠ conj (D1.X c (z 0)) := by
          intro h
          apply hnh
          obtain ⟨r, hr, -⟩ := P_real hP
          have hcx : conj (D1.X c (z 0)) = D1.X c (z 0) := by rw [← hr, Complex.conj_ofReal]
          have := ro_pos
          refine ⟨u0, u1, ?_, ?_, ?_⟩
          · rw [h, hcx, sub_self]; norm_num
          · rw [hP]; simpa using this
          · rw [h, hcx, hP]; simpa using this
        refine ⟨u0, hP, ?_⟩
        refine zoneB hc u0 hP (H := fun w => (D2.X d (w 1) - conj (D1.X c (w 0))) *
          (D1.e0 c (w 0) * D2.e0 d (w 1))) (((Y1.sub cX1).mul (E1.mul E2)).differentiableAt (by simp))
          (mul_ne_zero (sub_ne_zero.2 hne) (mul_ne_zero e0 e1)) ?_
        exact hev2.trans (Eventually.of_forall fun w => by ring)
      · left
        have hM : Mf (D1.X c (z 0)) (D1.V c (z 0)) ≠ 0 := fun h => hP ((Mf_zero eq1).1 h)
        have hx : D2.X d (z 1) = conj (D1.X c (z 0)) := by
          rw [ssc_fin i0 i1] at hs0
          exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hs0).resolve_right
            (mul_ne_zero e0 e1))).resolve_left hM)
        refine ⟨u0, u1, hx, hP, ?_⟩
        have hH : ContDiffAt ℝ ∞ (fun w : Plane => Mf (D1.X c (w 0)) (D1.V c (w 0)) *
            (D1.e0 c (w 0) * D2.e0 d (w 1))) z :=
          (cdc2 (u := fun p => Mf p.1 p.2) smooth_Mf X1 V1).mul (E1.mul E2)
        obtain ⟨α, α', β, β', r, h1, h2, h3, h4, h5⟩ := zoneA hc hd u0 u1 (F := sSc c d)
          (hH.differentiableAt (by simp)) (mul_ne_zero hM (mul_ne_zero e0 e1))
          (hev2.trans (Eventually.of_forall fun w => by ring)) hx hP
        subst h1 h2
        refine ⟨α', β, r, h5, fun hv => ?_⟩
        rw [h3, hc.dX_eq u0, hv]; simp

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the forms `x̄^k v / ρ^2 dx/v`, `k = 0, 1, 2`: they extend over infinity. -/
noncomputable def gaf (k : ℕ) (x v : ℂ) : ℂ := v * conj x ^ k * (rh x ^ 2)⁻¹
noncomputable def gai (k : ℕ) (z w : ℂ) : ℂ := -(w * conj z ^ (2 - k) * (rh z ^ 2)⁻¹)

lemma compat_ga1 {k : ℕ} (hk : k ≤ 2) : Compat D1 (gaf k) (gai k) := by
  intro x v hx _
  have h : conj x ≠ 0 := by simpa using hx
  have hr := rh_ne x
  show gai k x⁻¹ (v / x ^ 4) * (-x ^ 2) = gaf k x v
  unfold gai gaf
  rw [rh_inv hx, map_inv₀]
  interval_cases k <;> (simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub]; field_simp)

lemma compat_ga2 {k : ℕ} (hk : k ≤ 2) : Compat D2 (gaf k) (gai k) := by
  intro x v hx _
  have h : conj x ≠ 0 := by simpa using hx
  have hr := rh_ne x
  show gai k x⁻¹ (v / x ^ 3) * (-x ^ 1) = gaf k x v
  unfold gai gaf
  rw [rh_inv hx, map_inv₀]
  interval_cases k <;> (simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub]; field_simp)

lemma smooth_gaf (k : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × ℂ => gaf k p.1 p.2) := by
  have f1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  exact (contDiff_snd.mul ((smooth_conj.comp f1).pow k)).mul
    (((smooth_rh.comp f1).pow 2).inv fun p => pow_ne_zero _ (rh_ne _))
lemma smooth_gai (k : ℕ) : ContDiff ℝ ∞ (fun p : ℂ × ℂ => gai k p.1 p.2) := by
  have f1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  exact ((contDiff_snd.mul ((smooth_conj.comp f1).pow (2 - k))).mul
    (((smooth_rh.comp f1).pow 2).inv fun p => pow_ne_zero _ (rh_ne _))).neg

/-- the section `v y conj(1 + x x')^2 / (ρ^2 ρ'^2)`. -/
noncomputable def T0 (i : Srf D1 D2) (z : Plane) : ℂ :=
  (pr (glue D1 (gaf 0) (gai 0)) (glue D2 (gaf 0) (gai 0)) i z +
    2 * pr (glue D1 (gaf 1) (gai 1)) (glue D2 (gaf 1) (gai 1)) i z) +
    pr (glue D1 (gaf 2) (gai 2)) (glue D2 (gaf 2) (gai 2)) i z

lemma T0_section : SmoothSection (gK D1 D2) T0 := by
  have k : ∀ k ≤ 2, SmoothSection (gK D1 D2)
      (pr (glue D1 (gaf k) (gai k)) (glue D2 (gaf k) (gai k))) := fun k hk =>
    pr_section (by decide) (by decide) (compat_ga1 hk) (compat_ga2 hk) (smooth_gaf k) (smooth_gai k)
      (smooth_gaf k) (smooth_gai k)
  exact section_add (section_add (k 0 (by norm_num)) (section_smul (k 1 (by norm_num)) 2))
    (k 2 le_rfl)

/-- `√x` cut off to the neighbourhoods of the roots of `P`. -/
noncomputable def ps0 (x : ℂ) : ℂ := sq x * (gc (Complex.normSq (P x)) : ℝ)

lemma smooth_gP : ContDiff ℝ ∞ (fun x : ℂ => ((gc (Complex.normSq (P x)) : ℝ) : ℂ)) := by
  have n1 : ContDiff ℝ ∞ Complex.normSq := by
    have : ContDiff ℝ ∞ (fun x : ℂ => x.re * x.re + x.im * x.im) :=
      (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    rwa [show (fun x : ℂ => x.re * x.re + x.im * x.im) = Complex.normSq from
      funext fun x => (Complex.normSq_apply x).symm] at this
  exact Complex.ofRealCLM.contDiff.comp (gc_smooth.comp (n1.comp smooth_P))

lemma root_slit {x : ℂ} (h : Complex.normSq (P x) < 2 * ro) : x ∈ Complex.slitPlane := by
  obtain ⟨w, hw, h1⟩ := near_root h
  exact (del_nice hw h1 h1).1

lemma smooth_ps0 : ContDiff ℝ ∞ ps0 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : Complex.normSq (P x) < 2 * ro
  · exact (sq_smooth (root_slit h)).mul smooth_gP.contDiffAt
  · have c : Continuous fun x : ℂ => Complex.normSq (P x) :=
      Complex.continuous_normSq.comp P_diff.continuous
    have hr := ro_pos
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.eventually_const_lt
      (show ro < Complex.normSq (P x) by linarith)] with y hy
    unfold ps0; rw [gc_zero (le_of_lt hy)]; simp

/-- the same form at infinity: it vanishes near `z = 0`. -/
noncomputable def psi1 (z : ℂ) : ℂ := ps0 z⁻¹ * -(z⁻¹ ^ 2)⁻¹

lemma compat_ps : Compat D1 (fun x _ => ps0 x) (fun z _ => psi1 z) := by
  intro x v hx _
  show ps0 x⁻¹⁻¹ * -(x⁻¹⁻¹ ^ 2)⁻¹ * (-x ^ 2) = ps0 x
  rw [inv_inv]; field_simp

lemma ps0_far {x : ℂ} (h : 3 ≤ ‖x‖) : ps0 x = 0 := by
  have : ro ≤ Complex.normSq (P x) := by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw, k⟩ := near_root (hc.trans (by linarith [ro_pos]))
    obtain ⟨r, rfl, r1, r2⟩ := P_real hw
    have : ‖x‖ ≤ ‖x - r‖ + ‖(r : ℂ)‖ := by
      simpa using norm_add_le (x - r) (r : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith [del_le]
  unfold ps0; rw [gc_zero this]; simp

lemma smooth_psi1 : ContDiff ℝ ∞ psi1 := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z = 0
  · subst h
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 3 by norm_num)] with y hy
    by_cases h0 : y = 0
    · subst h0; simp [psi1]
    · have hy' : ‖y‖ < 1 / 3 := by simpa using hy
      have : 3 ≤ ‖y⁻¹‖ := by
        rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]; linarith
      unfold psi1; rw [ps0_far this, zero_mul]
  · have i1 : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) z := contDiffAt_id.inv h
    exact (ContDiffAt.comp (g := ps0) (f := fun z : ℂ => z⁻¹) z smooth_ps0.contDiffAt i1).mul
      ((i1.pow 2).inv (pow_ne_zero _ (inv_ne_zero h))).neg

/-- the section that keeps `t` from vanishing along the fibres. -/
noncomputable def T1 : Srf D1 D2 → Plane → ℂ :=
  pr (glue D1 (fun x _ => ps0 x) (fun z _ => psi1 z)) be0

lemma T1_section : SmoothSection (gK D1 D2) T1 :=
  pr_section (by decide) (by decide) compat_ps compat_be0 (smooth_ps0.comp contDiff_fst)
    (smooth_psi1.comp contDiff_fst) contDiff_const contDiff_fst.neg

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

variable {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ} {z : Plane}

/-- every local function with a cut-off vanishes here. -/
def Cold (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ) (w : Plane) : Prop :=
  (c.symm (w 0)).1.1 = 1 ∨ (d.symm (w 1)).1.1 = 1 ∨ ro ≤ Complex.normSq (P (D1.X c (w 0))) ∨
    ro ≤ Complex.normSq (P (D2.X d (w 1))) ∨ 1 / 25 < ‖D1.X c (w 0) - D2.X d (w 1)‖

lemma hot_or_cold (h0 : z 0 ∈ c.target) (h1 : z 1 ∈ d.target) (hc : D1.IsCh c) (hd : D2.IsCh d) :
    (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ Hot (D1.X c (z 0)) (D2.X d (z 1))) ∨
      ∀ᶠ w in 𝓝 z, Cold c d w := by
  by_cases a0 : 4 / 5 < (c.symm (z 0)).1.1
  · right
    have o : IsOpen (c.target ∩ c.symm ⁻¹' {a | 4 / 5 < a.1.1}) :=
      c.isOpen_inter_preimage_symm (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [ev0 (o.mem_nhds ⟨h0, a0⟩)] with w hw
    by_cases h : (c.symm (w 0)).1.1 = 1
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (far h hw.2)))
  by_cases a1 : 4 / 5 < (d.symm (z 1)).1.1
  · right
    have o : IsOpen (d.target ∩ d.symm ⁻¹' {a | 4 / 5 < a.1.1}) :=
      d.isOpen_inter_preimage_symm (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [ev1 (o.mem_nhds ⟨h1, a1⟩)] with w hw
    by_cases h : (d.symm (w 1)).1.1 = 1
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (far h hw.2))))
  have u0 : z 0 ∈ D1.U c := ⟨h0, fun h => a0 (by rw [show (c.symm (z 0)).1.1 = 1 from h]; norm_num)⟩
  have u1 : z 1 ∈ D2.U d := ⟨h1, fun h => a1 (by rw [show (d.symm (z 1)).1.1 = 1 from h]; norm_num)⟩
  have cX : ContinuousAt (fun w : Plane => D1.X c (w 0)) z :=
    (hc.dX u0).continuousAt.comp (f := fun w : Plane => w 0) (continuous_apply 0).continuousAt
  have cY : ContinuousAt (fun w : Plane => D2.X d (w 1)) z :=
    (hd.dX u1).continuousAt.comp (f := fun w : Plane => w 1) (continuous_apply 1).continuousAt
  have cP := P_diff.continuous
  have cn := Complex.continuous_normSq
  have rp := ro_pos
  by_cases b0 : Complex.normSq (P (D1.X c (z 0))) < 2 * ro
  swap
  · right
    have := ((cn.comp cP).continuousAt.comp cX).eventually_const_lt
      (show ro < Complex.normSq (P (D1.X c (z 0))) by linarith)
    filter_upwards [this] with w hw using Or.inr (Or.inr (Or.inl (le_of_lt hw)))
  by_cases b1 : Complex.normSq (P (D2.X d (z 1))) < 2 * ro
  swap
  · right
    have := ((cn.comp cP).continuousAt.comp cY).eventually_const_lt
      (show ro < Complex.normSq (P (D2.X d (z 1))) by linarith)
    filter_upwards [this] with w hw using Or.inr (Or.inr (Or.inr (Or.inl (le_of_lt hw))))
  by_cases b2 : ‖D1.X c (z 0) - D2.X d (z 1)‖ < 1 / 25
  · exact Or.inl ⟨u0, u1, b2, b0, b1⟩
  · right
    have := (cX.sub cY).norm.eventually_const_lt (not_hot b0 b1 (not_lt.1 b2))
    filter_upwards [this] with w hw using Or.inr (Or.inr (Or.inr (Or.inr hw)))

/-- the sign flip near the six points. -/
noncomputable def Ph2 (x x' : ℂ) : ℂ :=
  if ‖x - x'‖ < 1 / 25 then ps0 x * (gc (2 * Complex.normSq (P x')) : ℝ) else 0

noncomputable def t2c (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ :=
  if (c.symm (z 0)).1.1 = 1 ∨ (d.symm (z 1)).1.1 = 1 then 0
  else Ph2 (D1.X c (z 0)) (D2.X d (z 1)) * (D1.e0 c (z 0) * D2.e0 d (z 1))

lemma t2c_cold (h : Cold c d z) : t2c c d z = 0 := by
  have hr := ro_pos
  unfold t2c
  split_ifs with h'
  · rfl
  · rcases h with h | h | h | h | h
    · exact absurd (Or.inl h) h'
    · exact absurd (Or.inr h) h'
    · unfold Ph2 ps0; rw [gc_zero h]; simp
    · unfold Ph2; rw [gc_zero (show ro ≤ 2 * Complex.normSq (P (D2.X d (z 1))) by linarith)]; simp
    · unfold Ph2; rw [if_neg (not_lt.2 h.le), zero_mul]

lemma phc_cold (h : Cold c d z) : phc c d z = 0 := by
  unfold phc
  split_ifs with h'
  · rfl
  · rcases h with h | h | h | h | h
    · exact absurd (Or.inl h) h'
    · exact absurd (Or.inr h) h'
    · rw [Phi_zero1 h, zero_mul]
    · rw [Phi_zero2 h, zero_mul]
    · unfold Phi; rw [if_neg (not_lt.2 h.le), zero_mul]

lemma t2c_hot (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d) (h : Hot (D1.X c (z 0)) (D2.X d (z 1))) :
    t2c c d z = ps0 (D1.X c (z 0)) * (gc (2 * Complex.normSq (P (D2.X d (z 1)))) : ℝ) *
      (D1.e0 c (z 0) * D2.e0 d (z 1)) := by
  unfold t2c Ph2
  rw [if_neg (not_or.2 ⟨h0.2, h1.2⟩), if_pos h.1]

lemma smooth_gP2 : ContDiff ℝ ∞ (fun x : ℂ => ((gc (2 * Complex.normSq (P x)) : ℝ) : ℂ)) := by
  have n1 : ContDiff ℝ ∞ Complex.normSq := by
    have : ContDiff ℝ ∞ (fun x : ℂ => x.re * x.re + x.im * x.im) :=
      (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    rwa [show (fun x : ℂ => x.re * x.re + x.im * x.im) = Complex.normSq from
      funext fun x => (Complex.normSq_apply x).symm] at this
  exact Complex.ofRealCLM.contDiff.comp
    (gc_smooth.comp (contDiff_const.mul (n1.comp smooth_P)))

lemma t2c_smooth (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ c.target) (h1 : z 1 ∈ d.target) :
    ContDiffAt ℝ ∞ (t2c c d) z := by
  rcases hot_or_cold h0 h1 hc hd with ⟨u0, u1, h⟩ | h
  · have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX u0
    have Y1 := sm1 (z := z) (D2.isOpen_U d) hd.smX u1
    have e1 := sm0 (z := z) (D1.isOpen_U c) hc.smE u0
    have e2 := sm1 (z := z) (D2.isOpen_U d) hd.smE u1
    have k1 : ContDiffAt ℝ ∞ (fun w : Plane => ps0 (D1.X c (w 0))) z :=
      cdc (u := ps0) (f := fun w : Plane => D1.X c (w 0)) smooth_ps0.contDiffAt X1
    have k2 : ContDiffAt ℝ ∞ (fun w : Plane =>
        ((gc (2 * Complex.normSq (P (D2.X d (w 1)))) : ℝ) : ℂ)) z :=
      cdc (u := fun x => ((gc (2 * Complex.normSq (P x)) : ℝ) : ℂ))
        (f := fun w : Plane => D2.X d (w 1)) smooth_gP2.contDiffAt Y1
    refine ContDiffAt.congr_of_eventuallyEq ((k1.mul k2).mul (e1.mul e2)) ?_
    filter_upwards [hot_open u0 u1 hc hd h] with w hw using t2c_hot hw.1 hw.2.1 hw.2.2
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (h.mono fun w hw => t2c_cold hw)

noncomputable def T2 (i : Srf D1 D2) (z : Plane) : ℂ := t2c (chartAt ℂ i.1) (chartAt ℂ i.2) z

lemma T2_section : SmoothSection (gK D1 D2) T2 := by
  refine ⟨fun i z hz => ?_, fun i j x hi hj => ?_⟩
  · exact (t2c_smooth (isCh_chartAt D1 i.1) (isCh_chartAt D2 i.2) (mem_pch_target.1 hz).1
      (mem_pch_target.1 hz).2).contDiffWithinAt
  · rw [gK, det_transition i j x hi hj]
    have i1 := (mem_pch_source.1 hi).1
    have i2 := (mem_pch_source.1 hi).2
    have j1 := (mem_pch_source.1 hj).1
    have j2 := (mem_pch_source.1 hj).2
    show t2c _ _ ![chartAt ℂ i.1 x.1, chartAt ℂ i.2 x.2] =
      _ * t2c _ _ ![chartAt ℂ j.1 x.1, chartAt ℂ j.2 x.2]
    unfold t2c Dat.X
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (chartAt ℂ i.1).left_inv i1,
      (chartAt ℂ i.2).left_inv i2, (chartAt ℂ j.1).left_inv j1, (chartAt ℂ j.2).left_inv j2]
    split_ifs with h
    · rw [mul_zero]
    · rw [(isCh_chartAt D1 i.1).e0_trans (isCh_chartAt D1 j.1) i1 j1 (fun h' => h (Or.inl h')),
        (isCh_chartAt D2 i.2).e0_trans (isCh_chartAt D2 j.2) i2 j2 (fun h' => h (Or.inr h'))]
      show _ = (deriv (fun t => chartAt ℂ j.1 ((chartAt ℂ i.1).symm t)) _ *
        deriv (fun t => chartAt ℂ j.2 ((chartAt ℂ i.2).symm t)) _) * _
      ring

/-- the second section, with a small parameter `e`. -/
noncomputable def tS (e : ℝ) (i : Srf D1 D2) (z : Plane) : ℂ :=
  T0 i z + e * (T1 i z + (-2) * T2 i z)

lemma tS_section (e : ℝ) : SmoothSection (gK D1 D2) (tS e) :=
  section_add T0_section (section_smul (section_add T1_section (section_smul T2_section (-2))) e)

/-- the symplectic surface. -/
def SS : Set (Srf D1 D2) := {p | sS p (chartAt Plane p p) = 0}

lemma mem_SS {i x : Srf D1 D2} (hi : x ∈ (chartAt Plane i).source) :
    x ∈ SS ↔ sS i (chartAt Plane i x) = 0 := by
  have hx := mem_chart_source Plane x
  show sS x (chartAt Plane x x) = 0 ↔ _
  rw [sS_section.2 i x x hi hx, mul_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left ((lineAtlas_gK D1 D2).2 i x x hi hx).1⟩

/-- `Represents`, reduced to the behaviour of the second section at its zeros on `S`. -/
lemma represents_of {t : Srf D1 D2 → Plane → ℂ} (ht : SmoothSection (gK D1 D2) t)
    (key : ∀ i x : Srf D1 D2, x ∈ (chartAt Plane i).source → sS i (chartAt Plane i x) = 0 →
      t i (chartAt Plane i x) = 0 → ∀ v w : Plane,
      fderiv ℝ (sS i) (chartAt Plane i x) v = 0 → fderiv ℝ (sS i) (chartAt Plane i x) w = 0 →
      0 < WW D1 D2 4 i (chartAt Plane i x) ![v, w] →
      0 < (fderiv ℝ (t i) (chartAt Plane i x) v).re * (fderiv ℝ (t i) (chartAt Plane i x) w).im -
        (fderiv ℝ (t i) (chartAt Plane i x) v).im * (fderiv ℝ (t i) (chartAt Plane i x) w).re) :
    Represents (WW D1 D2 4) (gK D1 D2) SS := by
  refine ⟨sS, t, sS_section, ht, fun i x hi => ?_⟩
  intro z D E
  refine ⟨mem_SS hi, fun hx => ?_⟩
  have hz : sS i z = 0 := (mem_SS hi).1 hx
  have hc := isCh_chartAt D1 i.1
  have hd := isCh_chartAt D2 i.2
  have tt := mem_pch_target.1 ((chartAt Plane i).map_source hi)
  have la1 := hc.la_pos tt.1
  have la2 := hd.la_pos tt.2
  have main : ∃ α α' β β', RD (sS i) z α α' β β' ∧
      0 < (4 * D1.la (chartAt ℂ i.1) (z 0)) * jac β β' + D2.la (chartAt ℂ i.2) (z 1) * jac α α' := by
    by_cases hh : z 0 ∈ D1.U (chartAt ℂ i.1) ∧ z 1 ∈ D2.U (chartAt ℂ i.2) ∧
        Hot (D1.X (chartAt ℂ i.1) (z 0)) (D2.X (chartAt ℂ i.2) (z 1))
    · exact pos_hot hc hd hh.1 hh.2.1 hh.2.2 hz
    · have hev := (hot_or_cold tt.1 tt.2 hc hd).resolve_left hh
      rcases pos_cold hc hd tt.1 tt.2 (hev.mono fun w hw => phc_cold hw) hz hh with
        ⟨-, -, -, -, α', β, r, h, -⟩ | ⟨-, -, β, r, h⟩ | ⟨-, -, α, r, h⟩
      · exact ⟨_, _, _, _, r, h⟩
      · exact ⟨_, _, _, _, r, h⟩
      · refine ⟨_, _, _, _, r, ?_⟩
        have : 0 < Complex.normSq α := Complex.normSq_pos.2 h
        simp only [jac, map_zero, sub_zero, mul_zero, zero_add]
        exact mul_pos la2 this
  obtain ⟨α, α', β, β', r, h⟩ := main
  obtain ⟨v, w, a, b, h1, h2, h3, h4, h5, h6⟩ :=
    frame_exists (mul_pos four_pos la1) la2 (fun v => r.apply v) h
  refine ⟨v, w, a, b, h1, h2, h3, h4, h5, h6, fun h7 => key i x hi hz h7 v w h1 h2 h6⟩

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

variable {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ} {z : Plane}

/-- the size of the second perturbation. -/
noncomputable def te : ℝ := ro / 100000
lemma te_pos : 0 < te := by have := ro_pos; unfold te; positivity
lemma ro_le : ro ≤ 1 := by
  have h1 := del_pos; have h2 := del_le
  have h3 : del ^ 6 ≤ 1 := pow_le_one₀ h1.le (by linarith)
  have h4 : (del ^ 6) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
  unfold ro; linarith

lemma ab_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  apply abs_le.1
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma xi_real {p q p' q' : ℝ} (p1 : 39 / 100 ≤ p ∧ p ≤ 251 / 100) (p2 : 39 / 100 ≤ p' ∧ p' ≤ 251 / 100)
    (q1 : |q| ≤ 1 / 100) (q2 : |q'| ≤ 1 / 100) :
    1 ≤ (1 + (p * p' - q * q')) ^ 2 - (p * q' + q * p') ^ 2 ∧
      1 + (p * p + q * q) ≤ 10 ∧ 1 + (p' * p' + q' * q') ≤ 10 := by
  have P1 : |p| ≤ 251 / 100 := abs_le.2 ⟨by linarith [p1.1], p1.2⟩
  have P2 : |p'| ≤ 251 / 100 := abs_le.2 ⟨by linarith [p2.1], p2.2⟩
  have k1 : 39 / 100 * (39 / 100) ≤ p * p' := mul_le_mul p1.1 p2.1 (by norm_num) (by linarith [p1.1])
  have k2 := ab_le q1 q2
  have k3 := ab_le P1 q2
  have k4 := ab_le q1 P2
  have k5 := ab_le P1 P1
  have k6 := ab_le q1 q1
  have k7 := ab_le P2 P2
  have k8 := ab_le q2 q2
  refine ⟨?_, by linarith [k5.2, k6.2], by linarith [k7.2, k8.2]⟩
  have m1 : 11 / 10 ≤ 1 + (p * p' - q * q') := by linarith [k2.2]
  have m2 : |p * q' + q * p'| ≤ 1 / 10 := abs_le.2 ⟨by linarith [k3.1, k4.1], by linarith [k3.2, k4.2]⟩
  have m3 : (p * q' + q * p') ^ 2 ≤ (1 / 10) ^ 2 := sq_le_sq' (abs_le.1 m2).1 (abs_le.1 m2).2
  have m4 : (11 / 10) ^ 2 ≤ (1 + (p * p' - q * q')) ^ 2 := pow_le_pow_left₀ (by norm_num) m1 2
  linarith

/-- The phase `conj (1 + x x')^2 / (ρ^2 ρ'^2)` stays near the positive axis. -/
lemma hot_xi {x x' : ℂ} (h : Hot x x') :
    1 / 10000 ≤ (conj (1 + x * x') ^ 2 * ((rh x ^ 2)⁻¹ * (rh x' ^ 2)⁻¹)).re := by
  obtain ⟨w, hw, h1⟩ := near_root h.2.1
  obtain ⟨w', hw', h2⟩ := near_root h.2.2
  have hd := del_le
  have : w = w' := by
    apply P_sep hw hw'
    calc ‖w - w'‖ = ‖(x - x') - (x - w) + (x' - w')‖ := by congr 1; ring
      _ ≤ ‖x - x'‖ + ‖x - w‖ + ‖x' - w'‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < 9 / 100 := by linarith [h.1]
  subst this
  obtain ⟨r, rfl, r1, r2⟩ := P_real hw
  have a1 := (abs_le.1 (Complex.abs_re_le_norm (x - r)))
  have a2 := (abs_le.1 (Complex.abs_im_le_norm (x - r)))
  have b1 := (abs_le.1 (Complex.abs_re_le_norm (x' - r)))
  have b2 := (abs_le.1 (Complex.abs_im_le_norm (x' - r)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at a1 a2 b1 b2
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℝ, x = ⟨p, q⟩ := ⟨_, _, rfl⟩
  obtain ⟨p', q', rfl⟩ : ∃ p q : ℝ, x' = ⟨p, q⟩ := ⟨_, _, rfl⟩
  simp only at a1 a2 b1 b2
  have p1 : 39 / 100 ≤ p ∧ p ≤ 251 / 100 := ⟨by linarith, by linarith⟩
  have p2 : 39 / 100 ≤ p' ∧ p' ≤ 251 / 100 := ⟨by linarith, by linarith⟩
  have q1 : |q| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have q2 : |q'| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨x1, x2, x3⟩ := xi_real p1 p2 q1 q2
  have e : (rh ⟨p, q⟩ ^ 2)⁻¹ * (rh ⟨p', q'⟩ ^ 2)⁻¹ =
      ((((1 + (p * p + q * q)) ^ 2)⁻¹ * ((1 + (p' * p' + q' * q')) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [rh_eq, rh_eq]; simp only [Complex.normSq_mk]; push_cast; rfl
  rw [e, mul_comm, Complex.re_ofReal_mul]
  have inv : ∀ s : ℝ, 0 ≤ s → 1 + s ≤ 10 → 1 / 100 ≤ ((1 + s) ^ 2)⁻¹ := by
    intro s h0 h1
    rw [one_div]; apply inv_anti₀ (by positivity)
    have := pow_le_pow_left₀ (show 0 ≤ 1 + s by linarith) h1 2
    linarith
  have l1 := inv _ (add_nonneg (mul_self_nonneg p) (mul_self_nonneg q)) x2
  have l2 := inv _ (add_nonneg (mul_self_nonneg p') (mul_self_nonneg q')) x3
  have l3 : (1 : ℝ) ≤ (conj (1 + (⟨p, q⟩ : ℂ) * ⟨p', q'⟩) ^ 2).re := by
    have : (conj (1 + (⟨p, q⟩ : ℂ) * ⟨p', q'⟩) ^ 2).re =
        (1 + (p * p' - q * q')) ^ 2 - (p * q' + q * p') ^ 2 := by
      simp [pow_two]; ring
    rw [this]; exact x1
  have l4 : (1 : ℝ) / 10000 ≤ ((1 + (p * p + q * q)) ^ 2)⁻¹ * ((1 + (p' * p' + q' * q')) ^ 2)⁻¹ := by
    calc (1 : ℝ) / 10000 = 1 / 100 * (1 / 100) := by norm_num
      _ ≤ _ := mul_le_mul l1 l2 (by norm_num) (by positivity)
  exact l4.trans (le_mul_of_one_le_right (by positivity) l3)

/-- On the smoothed surface the second section does not vanish near the six points. -/
lemma t_alg {a b ξ : ℂ} (hξ : 1 / 10000 ≤ ξ.re)
    (hs : (b + conj a) * (a * (b - conj a) - ((gc (Complex.normSq a ^ 2) *
      gc (Complex.normSq b ^ 2) : ℝ) : ℂ)) = 0) :
    a * b * ξ + te * ((gc (Complex.normSq a ^ 2) : ℝ) *
      (1 - 2 * (gc (2 * Complex.normSq b ^ 2) : ℝ))) ≠ 0 := by
  have hr := ro_pos
  have hr1 := ro_le
  have ht := te_pos
  have hte : te = ro / 100000 := rfl
  set m := Complex.normSq a with hm
  have m0 : 0 ≤ m := Complex.normSq_nonneg a
  have G0 := gc_nonneg (m ^ 2)
  have G1 : gc (m ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  have H0 := gc_nonneg (2 * Complex.normSq b ^ 2)
  have H1 : gc (2 * Complex.normSq b ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  have K0 := gc_nonneg (Complex.normSq b ^ 2)
  have em : (m : ℂ) = a * conj a := (Complex.mul_conj a).symm
  have re_eq : ∀ r : ℝ, a * b = r → a * b * ξ + te * ((gc (m ^ 2) : ℝ) *
      (1 - 2 * (gc (2 * Complex.normSq b ^ 2) : ℝ))) = 0 →
      r * ξ.re + te * (gc (m ^ 2) * (1 - 2 * gc (2 * Complex.normSq b ^ 2))) = 0 := by
    intro r e h
    rw [e] at h
    have := congrArg Complex.re h
    have e2 : (te * ((gc (m ^ 2) : ℝ) * (1 - 2 * (gc (2 * Complex.normSq b ^ 2) : ℝ))) : ℂ) =
        ((te * (gc (m ^ 2) * (1 - 2 * gc (2 * Complex.normSq b ^ 2))) : ℝ) : ℂ) := by push_cast; rfl
    rwa [e2, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at this
  have hpos : 0 < m + gc (m ^ 2) := by
    rcases m0.eq_or_lt with h | h
    · rw [← h, gc_one (by norm_num; linarith)]; norm_num
    · linarith
  intro h
  rcases mul_eq_zero.1 hs with h1 | h1
  · have hb : b = -conj a := eq_neg_of_add_eq_zero_left h1
    have nb : Complex.normSq b = m := by rw [hb, Complex.normSq_neg, Complex.normSq_conj]
    have k := re_eq (-m) (by rw [hb]; push_cast; rw [em]; ring) h
    rw [nb] at k
    by_cases hc : m ^ 2 ≤ ro / 4
    · rw [gc_one (show m ^ 2 ≤ ro / 2 by linarith), gc_one (show 2 * m ^ 2 ≤ ro / 2 by linarith)] at k
      nlinarith [mul_nonneg m0 (show 0 ≤ ξ.re by linarith)]
    · push Not at hc
      have : ro / 2 < m := by nlinarith
      rw [nb] at H0 H1
      have b1 : gc (m ^ 2) * (1 - 2 * gc (2 * m ^ 2)) ≤ 1 := by nlinarith [mul_nonneg G0 H0]
      have b2 := mul_le_mul_of_nonneg_left b1 ht.le
      have b3 := mul_le_mul_of_nonneg_left hξ m0
      linarith
  · have k := re_eq (m + gc (m ^ 2) * gc (Complex.normSq b ^ 2))
      (by push_cast at h1 ⊢; rw [em]; linear_combination h1) h
    have hx0 : 0 < ξ.re := by linarith
    by_cases hc : 2 * Complex.normSq b ^ 2 < ro
    · rw [gc_one (show Complex.normSq b ^ 2 ≤ ro / 2 by linarith), mul_one] at k
      have b1 : -gc (m ^ 2) ≤ gc (m ^ 2) * (1 - 2 * gc (2 * Complex.normSq b ^ 2)) := by nlinarith
      have b2 := mul_le_mul_of_nonneg_left b1 ht.le
      have b3 : te < ξ.re := by linarith
      have b4 := mul_pos hpos (sub_pos.2 b3)
      nlinarith [mul_nonneg m0 ht.le]
    · rw [gc_zero (not_lt.1 hc)] at k
      have p1 := mul_nonneg (mul_nonneg G0 K0) hx0.le
      have p2 := mul_nonneg m0 hx0.le
      have p3 := mul_nonneg ht.le G0
      have q1 : m * ξ.re = 0 := by nlinarith
      have q2 : te * gc (m ^ 2) = 0 := by nlinarith
      have q3 := (mul_eq_zero.1 q1).resolve_right hx0.ne'
      have q4 := (mul_eq_zero.1 q2).resolve_left ht.ne'
      linarith

/-- the second section in arbitrary charts. -/
noncomputable def T0c (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ :=
  (glue D1 (gaf 0) (gai 0) c (z 0) * glue D2 (gaf 0) (gai 0) d (z 1) +
    2 * (glue D1 (gaf 1) (gai 1) c (z 0) * glue D2 (gaf 1) (gai 1) d (z 1))) +
    glue D1 (gaf 2) (gai 2) c (z 0) * glue D2 (gaf 2) (gai 2) d (z 1)
noncomputable def T1c (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ := glue D1 (fun x _ => ps0 x) (fun z _ => psi1 z) c (z 0) * be0 d (z 1)
noncomputable def tSc (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (z : Plane) : ℂ := T0c c d z + te * (T1c c d z + (-2) * t2c c d z)

lemma tS_eq (i : Srf D1 D2) (z : Plane) : tS te i z = tSc (chartAt ℂ i.1) (chartAt ℂ i.2) z := rfl

lemma T0c_fin (h0 : (c.symm (z 0)).1.1 ≠ 1) (h1 : (d.symm (z 1)).1.1 ≠ 1) :
    T0c c d z = D1.V c (z 0) * D2.V d (z 1) * (conj (1 + D1.X c (z 0) * D2.X d (z 1)) ^ 2 *
      ((rh (D1.X c (z 0)) ^ 2)⁻¹ * (rh (D2.X d (z 1)) ^ 2)⁻¹)) * (D1.e0 c (z 0) * D2.e0 d (z 1)) := by
  unfold T0c
  simp only [glue_fin h0, glue_fin h1, gaf, map_add, map_mul, map_one]; ring

/-- no zero of `t` on `S` in the smoothing region. -/
lemma t_hot (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d)
    (h : Hot (D1.X c (z 0)) (D2.X d (z 1))) (hz : sSc c d z = 0) : tSc c d z ≠ 0 := by
  have hn := h.nice
  have hs := sq_ne (Complex.slitPlane_ne_zero hn.1)
  have hx0 := Complex.slitPlane_ne_zero hn.1
  have v1 : D1.V c (z 0) ^ 2 = D1.X c (z 0) * P (D1.X c (z 0)) := Dat.eqn h0
  have v2 : D2.V d (z 1) ^ 2 = P (D2.X d (z 1)) := Dat.eqn h1
  have ne : D1.e0 c (z 0) * D2.e0 d (z 1) ≠ 0 := mul_ne_zero (hc.e0_ne h0) (hd.e0_ne h1)
  have hQ := Qq_ne h v1
  have hid := hot_id h v1 v2
  unfold sSc at hz
  rw [ssc_fin h0.2 h1.2, phc_hot h0 h1 h, hid] at hz
  unfold tSc T1c be0
  rw [T0c_fin h0.2 h1.2, t2c_hot h0 h1 h, glue_fin h0.2, glue_fin h1.2]
  have hx := hot_xi h
  set x := D1.X c (z 0)
  set y := D2.X d (z 1)
  set ξ := conj (1 + x * y) ^ 2 * ((rh x ^ 2)⁻¹ * (rh y ^ 2)⁻¹)
  set a := D1.V c (z 0) / sq x with ha
  have a2 : a ^ 2 = P x := by rw [ha, div_pow, sq_sq, v1]; field_simp
  have n1 : Complex.normSq (P x) = Complex.normSq a ^ 2 := by rw [← a2, map_pow]
  have n2 : Complex.normSq (P y) = Complex.normSq (D2.V d (z 1)) ^ 2 := by rw [← v2, map_pow]
  have hz' : (D2.V d (z 1) + conj a) * (a * (D2.V d (z 1) - conj a) -
      ((gc (Complex.normSq a ^ 2) * gc (Complex.normSq (D2.V d (z 1)) ^ 2) : ℝ) : ℂ)) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hQ ne)
    rw [← hz]; unfold ch; rw [n1, n2]; ring
  have key := mul_ne_zero (mul_ne_zero (t_alg hx hz') hs) ne
  intro h'
  apply key
  rw [← h']
  have hv : D1.V c (z 0) = a * sq x := by rw [ha]; field_simp
  unfold ps0
  rw [n1, n2, hv]; ring

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

variable {c : OpenPartialHomeomorph D1.C ℂ} {d : OpenPartialHomeomorph D2.C ℂ} {z : Plane}

lemma wedge_mul (τ p q : ℂ) : (τ * p).re * (τ * q).im - (τ * p).im * (τ * q).re =
    Complex.normSq τ * (conj p * q).im := by
  simp [Complex.normSq_apply]; ring

/-- at a branch point `v` is a coordinate. -/
lemma dV_ne {D : Dat} {c : OpenPartialHomeomorph D.C ℂ} (hc : D.IsCh c) {t : ℂ} (h : t ∈ D.U c)
    (h0 : D.V c t = 0) : deriv (D.V c) t ≠ 0 := by
  have := hc.e0_ne h
  unfold Dat.e0 at this
  rw [if_pos h0] at this
  intro h'; rw [h'] at this; simp at this

/-- the affine expression of `T0`, without the factor `v`. -/
noncomputable def TG (c : OpenPartialHomeomorph D1.C ℂ) (d : OpenPartialHomeomorph D2.C ℂ)
    (w : Plane) : ℂ :=
  D2.V d (w 1) * (conj (1 + D1.X c (w 0) * D2.X d (w 1)) ^ 2 *
    ((rh (D1.X c (w 0)) ^ 2)⁻¹ * (rh (D2.X d (w 1)) ^ 2)⁻¹)) * (D1.e0 c (w 0) * D2.e0 d (w 1))

lemma TG_smooth (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d) :
    ContDiffAt ℝ ∞ (TG c d) z := by
  have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX h0
  have E1 := sm0 (z := z) (D1.isOpen_U c) hc.smE h0
  have Y1 := sm1 (z := z) (D2.isOpen_U d) hd.smX h1
  have V2 := sm1 (z := z) (D2.isOpen_U d) hd.smV h1
  have E2 := sm1 (z := z) (D2.isOpen_U d) hd.smE h1
  have k1 : ContDiffAt ℝ ∞ (fun w : Plane => conj (1 + D1.X c (w 0) * D2.X d (w 1))) z :=
    cdc (u := fun x => conj x) (f := fun w : Plane => 1 + D1.X c (w 0) * D2.X d (w 1))
      smooth_conj.contDiffAt (contDiffAt_const.add (X1.mul Y1))
  have k2 : ContDiffAt ℝ ∞ (fun w : Plane => rh (D1.X c (w 0))) z :=
    cdc (u := rh) (f := fun w : Plane => D1.X c (w 0)) smooth_rh.contDiffAt X1
  have k3 : ContDiffAt ℝ ∞ (fun w : Plane => rh (D2.X d (w 1))) z :=
    cdc (u := rh) (f := fun w : Plane => D2.X d (w 1)) smooth_rh.contDiffAt Y1
  exact (V2.mul ((k1.pow 2).mul (((k2.pow 2).inv (pow_ne_zero _ (rh_ne _))).mul
    ((k3.pow 2).inv (pow_ne_zero _ (rh_ne _)))))).mul (E1.mul E2)

lemma TG_ne (hc : D1.IsCh c) (hd : D2.IsCh d) (h0 : z 0 ∈ D1.U c) (h1 : z 1 ∈ D2.U d)
    (hx : D2.X d (z 1) = conj (D1.X c (z 0))) (hP : P (D1.X c (z 0)) ≠ 0) : TG c d z ≠ 0 := by
  have v2 : D2.V d (z 1) ^ 2 = P (D2.X d (z 1)) := Dat.eqn h1
  have hV : D2.V d (z 1) ≠ 0 := by
    intro h; rw [h, hx, P_conj] at v2
    apply hP
    have : conj (P (D1.X c (z 0))) = 0 := by rw [← v2]; norm_num
    simpa using this
  have h3 : conj (1 + D1.X c (z 0) * D2.X d (z 1)) ≠ 0 := by
    rw [hx]; have := rh_ne (D1.X c (z 0)); unfold rh at this
    simp only [map_add, map_mul, map_one, Complex.conj_conj]; rwa [mul_comm] at this
  exact mul_ne_zero (mul_ne_zero hV (mul_ne_zero (pow_ne_zero _ h3) (mul_ne_zero
    (inv_ne_zero (pow_ne_zero _ (rh_ne _))) (inv_ne_zero (pow_ne_zero _ (rh_ne _))))))
    (mul_ne_zero (hc.e0_ne h0) (hd.e0_ne h1))

lemma T0c_TG (h0 : (c.symm (z 0)).1.1 ≠ 1) (h1 : (d.symm (z 1)).1.1 ≠ 1) :
    T0c c d z = D1.V c (z 0) * TG c d z := by rw [T0c_fin h0 h1]; unfold TG; ring

lemma T0c_inf (hc : D1.IsCh c) (hd : D2.IsCh d) (t0 : z 0 ∈ c.target) (t1 : z 1 ∈ d.target)
    (h0 : (c.symm (z 0)).1.1 ≠ -1) (h1 : (d.symm (z 1)).1.1 ≠ -1) :
    T0c c d z = D1.V (D1.sw c : OpenPartialHomeomorph D1.C ℂ) (z 0) *
      TG (D1.sw c : OpenPartialHomeomorph D1.C ℂ) (D2.sw d : OpenPartialHomeomorph D2.C ℂ) z := by
  unfold T0c
  rw [glue_inf (by decide) (compat_ga1 (by norm_num)) hc t0 h0,
    glue_inf (by decide) (compat_ga1 (by norm_num)) hc t0 h0,
    glue_inf (by decide) (compat_ga1 (by norm_num)) hc t0 h0,
    glue_inf (by decide) (compat_ga2 (by norm_num)) hd t1 h1,
    glue_inf (by decide) (compat_ga2 (by norm_num)) hd t1 h1,
    glue_inf (by decide) (compat_ga2 (by norm_num)) hd t1 h1]
  show _ = D1.swap.V (D1.sw c) (z 0) * (D2.swap.V (D2.sw d) (z 1) *
    (conj (1 + D1.swap.X (D1.sw c) (z 0) * D2.swap.X (D2.sw d) (z 1)) ^ 2 *
    ((rh (D1.swap.X (D1.sw c) (z 0)) ^ 2)⁻¹ * (rh (D2.swap.X (D2.sw d) (z 1)) ^ 2)⁻¹)) *
    (D1.swap.e0 (D1.sw c) (z 0) * D2.swap.e0 (D2.sw d) (z 1)))
  simp only [gai, map_add, map_mul, map_one, Nat.sub_zero, Nat.sub_self, Nat.reduceSub]; ring

lemma ro_lt : ro < 1 := by
  have h1 := del_pos; have h2 := del_le
  have h3 : del ^ 6 ≤ 1 := pow_le_one₀ h1.le (by linarith)
  have h4 : (del ^ 6) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
  unfold ro; linarith

lemma T1c_van (h : (c.symm (z 0)).1.1 = 1 ∨ ro ≤ Complex.normSq (P (D1.X c (z 0)))) :
    T1c c d z = 0 := by
  unfold T1c
  by_cases h1 : (c.symm (z 0)).1.1 = 1
  · have hZ : D1.swap.X (D1.sw c) (z 0) = 0 := inf_zero h1
    unfold glue
    rw [if_pos h1, hZ]; simp [psi1]
  · rw [glue_fin h1]; unfold ps0
    rw [gc_zero (h.resolve_left h1)]; simp

lemma fin0 {t : Plane → ℂ} {τ β β' : ℂ} (r : RD t z τ 0 β β') (hτ : τ ≠ 0) {v w : Plane}
    (hv : v 1 = 0) (hw : w 1 = 0) {l l' : ℝ} (hl : 0 < l)
    (hW : 0 < l * (conj (v 0) * w 0).im + l' * (conj (v 1) * w 1).im) :
    0 < (fderiv ℝ t z v).re * (fderiv ℝ t z w).im - (fderiv ℝ t z v).im * (fderiv ℝ t z w).re := by
  rw [r.apply, r.apply, hv, hw]
  simp only [zero_mul, mul_zero, add_zero, map_zero]
  rw [hv, hw] at hW
  simp only [map_zero, mul_zero, Complex.zero_im, add_zero] at hW
  rw [wedge_mul]
  exact mul_pos (Complex.normSq_pos.2 hτ) ((mul_pos_iff_of_pos_left hl).1 hW)

lemma fin1 {t : Plane → ℂ} {τ α α' : ℂ} (r : RD t z α α' τ 0) (hτ : τ ≠ 0) {v w : Plane}
    (hv : v 0 = 0) (hw : w 0 = 0) {l l' : ℝ} (hl : 0 < l')
    (hW : 0 < l * (conj (v 0) * w 0).im + l' * (conj (v 1) * w 1).im) :
    0 < (fderiv ℝ t z v).re * (fderiv ℝ t z w).im - (fderiv ℝ t z v).im * (fderiv ℝ t z w).re := by
  rw [r.apply, r.apply, hv, hw]
  simp only [zero_mul, mul_zero, add_zero, zero_add, map_zero]
  rw [hv, hw] at hW
  simp only [map_zero, mul_zero, Complex.zero_im, zero_add] at hW
  rw [wedge_mul]
  exact mul_pos (Complex.normSq_pos.2 hτ) ((mul_pos_iff_of_pos_left hl).1 hW)

lemma jac_ne {β : ℂ} {l l' : ℝ} (h : 0 < l * jac β 0 + l' * jac 0 0) : β ≠ 0 := by
  rintro rfl; simp [jac] at h

/-- the zeros of `t` on `S` are positive. -/
lemma t_key (hc : D1.IsCh c) (hd : D2.IsCh d) (t0 : z 0 ∈ c.target) (t1 : z 1 ∈ d.target)
    (hz : sSc c d z = 0) (ht : tSc c d z = 0) {v w : Plane}
    (hv : fderiv ℝ (sSc c d) z v = 0) (hw : fderiv ℝ (sSc c d) z w = 0)
    (hW : 0 < 4 * D1.la c (z 0) * (conj (v 0) * w 0).im + D2.la d (z 1) * (conj (v 1) * w 1).im) :
    0 < (fderiv ℝ (tSc c d) z v).re * (fderiv ℝ (tSc c d) z w).im -
      (fderiv ℝ (tSc c d) z v).im * (fderiv ℝ (tSc c d) z w).re := by
  have hh : ¬ (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ Hot (D1.X c (z 0)) (D2.X d (z 1))) := fun h =>
    t_hot hc hd h.1 h.2.1 h.2.2 hz ht
  have hev := (hot_or_cold t0 t1 hc hd).resolve_left hh
  have l1 : 0 < 4 * D1.la c (z 0) := mul_pos four_pos (hc.la_pos t0)
  have l2 := hd.la_pos t1
  have t2 : t2c c d z = 0 := t2c_cold hev.self_of_nhds
  rcases pos_cold hc hd t0 t1 (hev.mono fun w hw => phc_cold hw) hz hh with
    ⟨u0, u1, hx, hP, α', β, r, hJ, hα⟩ | ⟨i0, i1, β, r, hJ⟩ | ⟨u0, hP, α, r, hα⟩
  · have hbig : ro ≤ Complex.normSq (P (D1.X c (z 0))) := by
      by_contra hlt
      push Not at hlt
      have hr := ro_pos
      obtain ⟨p, hp, k⟩ := near_root (hlt.trans (by linarith))
      obtain ⟨q, rfl, -⟩ := P_real hp
      apply hh
      refine ⟨u0, u1, ?_, by linarith, ?_⟩
      · rw [hx]
        have k2 : ‖conj (D1.X c (z 0)) - q‖ = ‖D1.X c (z 0) - q‖ := by
          rw [← RCLike.norm_conj (D1.X c (z 0) - q), map_sub, Complex.conj_ofReal]
        calc ‖D1.X c (z 0) - conj (D1.X c (z 0))‖ =
            ‖(D1.X c (z 0) - q) - (conj (D1.X c (z 0)) - q)‖ := by congr 1; ring
          _ ≤ ‖D1.X c (z 0) - q‖ + ‖conj (D1.X c (z 0)) - q‖ := norm_sub_le _ _
          _ < 1 / 25 := by rw [k2]; linarith [del_le]
      · rw [hx, P_conj, Complex.normSq_conj]; linarith
    have hT := TG_ne hc hd u0 u1 hx hP
    have hV : D1.V c (z 0) = 0 := by
      unfold tSc at ht
      rw [t2, T1c_van (Or.inr hbig), T0c_TG u0.2 u1.2] at ht
      simpa [hT] using ht
    have hX : D1.X c (z 0) = 0 := by
      have : D1.V c (z 0) ^ 2 = D1.X c (z 0) * P (D1.X c (z 0)) := Dat.eqn u0
      rw [hV] at this
      exact (mul_eq_zero.1 (this.symm.trans (by norm_num))).resolve_right hP
    have hα0 := hα hV
    subst hα0
    have hβ := jac_ne hJ
    have cX : ContinuousAt (fun w : Plane => D1.X c (w 0)) z :=
      (hc.dX u0).continuousAt.comp (f := fun w : Plane => w 0) (continuous_apply 0).continuousAt
    have e1 := ((Complex.continuous_normSq.comp P_diff.continuous).continuousAt.comp
      cX).eventually_const_lt (show ro < Complex.normSq (P (D1.X c (z 0))) by
        rw [hX, P_zero, map_one]; exact ro_lt)
    have ev : tSc c d =ᶠ[𝓝 z] fun w => TG c d w * D1.V c (w 0) := by
      filter_upwards [hev, e1, ev0 ((D1.isOpen_U c).mem_nhds u0), ev1 ((D2.isOpen_U d).mem_nhds u1)]
        with w h1 h2 k0 k1
      unfold tSc
      rw [t2c_cold h1, T1c_van (Or.inr (le_of_lt h2)), T0c_TG k0.2 k1.2]; ring
    have rt := ((RD.mul_zero ((TG_smooth hc hd u0 u1).differentiableAt (by simp))
      (RD.fst (z := z) (hc.dV u0).hasDerivAt) hV).congr ev).of_eq rfl (mul_zero _) rfl rfl
    rw [r.apply] at hv hw
    refine fin0 rt (mul_ne_zero hT (dV_ne hc u0 hV)) ?_ ?_ l1 hW
    · simpa [hβ] using hv
    · simpa [hβ] using hw
  · have hβ := jac_ne hJ
    have m0 : (c.symm (z 0)).1.1 ≠ -1 := by rw [i0]; norm_num
    have m1 : (d.symm (z 1)).1.1 ≠ -1 := by rw [i1]; norm_num
    let C : OpenPartialHomeomorph D1.C ℂ := D1.sw c
    let E : OpenPartialHomeomorph D2.C ℂ := D2.sw d
    have hC : D1.IsCh C := hc.sw
    have hE : D2.IsCh E := hd.sw
    have uC : z 0 ∈ D1.U C := Dat.mem_U_sw t0 m0
    have uE : z 1 ∈ D2.U E := Dat.mem_U_sw t1 m1
    have eX : D1.X C (z 0) = 0 := inf_zero i0
    have eY : D2.X E (z 1) = 0 := inf_zero i1
    have eV : D1.V C (z 0) = 0 := by
      have : D1.V C (z 0) ^ 2 = D1.X C (z 0) * P (D1.X C (z 0)) := Dat.eqn uC
      rw [eX, zero_mul] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hT : TG C E z ≠ 0 := TG_ne hC hE uC uE (by rw [eX, eY, map_zero])
      (by rw [eX, P_zero]; exact one_ne_zero)
    have o : IsOpen (c.target ∩ c.symm ⁻¹' {a | 4 / 5 < a.1.1}) :=
      c.isOpen_inter_preimage_symm (isOpen_lt continuous_const (by fun_prop))
    have o0 : z 0 ∈ c.target ∩ c.symm ⁻¹' {a | 4 / 5 < a.1.1} :=
      ⟨t0, by show 4 / 5 < (c.symm (z 0)).1.1; rw [i0]; norm_num⟩
    have ev : tSc c d =ᶠ[𝓝 z] fun w => TG C E w * D1.V C (w 0) := by
      filter_upwards [hev, ev0 (o.mem_nhds o0), ev0 ((D1.isOpen_U C).mem_nhds uC),
        ev1 ((D2.isOpen_U E).mem_nhds uE)] with w h1 h2 k0 k1
      have k1' : w 1 ∈ d.target := by have := k1.1; rwa [← Dat.sw_target (c := d)]
      have j0 : (c.symm (w 0)).1.1 ≠ -1 := fun h => k0.2 (by
        show -(c.symm (w 0)).1.1 = 1; rw [h]; norm_num)
      have j1 : (d.symm (w 1)).1.1 ≠ -1 := fun h => k1.2 (by
        show -(d.symm (w 1)).1.1 = 1; rw [h]; norm_num)
      have hT1 : T1c c d w = 0 := by
        apply T1c_van
        by_cases h : (c.symm (w 0)).1.1 = 1
        · exact Or.inl h
        · exact Or.inr (far h h2.2)
      unfold tSc
      rw [t2c_cold h1, hT1, T0c_inf hc hd h2.1 k1' j0 j1]; ring
    have rt := ((RD.mul_zero ((TG_smooth hC hE uC uE).differentiableAt (by simp))
      (RD.fst (z := z) (hC.dV uC).hasDerivAt) eV).congr ev).of_eq rfl (mul_zero _) rfl rfl
    rw [r.apply] at hv hw
    refine fin0 rt (mul_ne_zero hT (dV_ne hC uC eV)) ?_ ?_ l1 hW
    · simpa [hβ] using hv
    · simpa [hβ] using hw
  · have hV : D1.V c (z 0) = 0 := by
      have : D1.V c (z 0) ^ 2 = D1.X c (z 0) * P (D1.X c (z 0)) := Dat.eqn u0
      rw [hP, mul_zero] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hX0 : D1.X c (z 0) ≠ 0 := by intro h; rw [h, P_zero] at hP; exact one_ne_zero hP
    have hr := ro_pos
    have hte : (te : ℂ) ≠ 0 := by exact_mod_cast te_pos.ne'
    have he := hc.e0_ne u0
    have hps : ps0 (D1.X c (z 0)) ≠ 0 := by
      unfold ps0; rw [hP, map_zero, gc_one (by linarith)]; simpa using sq_ne hX0
    have g0 : ∀ k, glue D1 (gaf k) (gai k) c (z 0) = 0 := fun k => by
      rw [glue_fin u0.2]; simp [gaf, hV]
    have hT1 : T1c c d z = ps0 (D1.X c (z 0)) * D1.e0 c (z 0) * be0 d (z 1) := by
      unfold T1c; rw [glue_fin u0.2]
    have hb : be0 d (z 1) = 0 := by
      unfold tSc T0c at ht
      rw [g0, g0, g0, t2, hT1] at ht
      simpa [hte, hps, he] using ht
    have i1 : (d.symm (z 1)).1.1 = 1 := by
      by_contra h
      apply hd.e0_ne ⟨t1, h⟩
      unfold be0 at hb; rwa [glue_fin h, one_mul] at hb
    have m1 : (d.symm (z 1)).1.1 ≠ -1 := by rw [i1]; norm_num
    let E : OpenPartialHomeomorph D2.C ℂ := D2.sw d
    have hE : D2.IsCh E := hd.sw
    have uE : z 1 ∈ D2.U E := Dat.mem_U_sw t1 m1
    have eY : D2.X E (z 1) = 0 := inf_zero i1
    have hW1 : D2.V E (z 1) ≠ 0 := by
      intro h
      have : D2.V E (z 1) ^ 2 = P (D2.X E (z 1)) := Dat.eqn uE
      rw [h, eY, P_zero] at this; norm_num at this
    have hdX : deriv (D2.X E) (z 1) ≠ 0 := by
      rw [hE.dX_eq uE]; exact mul_ne_zero hW1 (hE.e0_ne uE)
    have X1 := sm0 (z := z) (D1.isOpen_U c) hc.smX u0
    have E1 := sm0 (z := z) (D1.isOpen_U c) hc.smE u0
    have E2 := sm1 (z := z) (D2.isOpen_U E) hE.smE uE
    have cX1 : ContDiffAt ℝ ∞ (fun w : Plane => conj (D1.X c (w 0))) z :=
      cdc (u := fun x => conj x) (f := fun w : Plane => D1.X c (w 0)) smooth_conj.contDiffAt X1
    have R1 : ContDiffAt ℝ ∞ (fun w : Plane => (rh (D1.X c (w 0)) ^ 2)⁻¹) z :=
      ((cdc (u := rh) (f := fun w : Plane => D1.X c (w 0)) smooth_rh.contDiffAt X1).pow 2).inv
        (pow_ne_zero _ (rh_ne _))
    have S1 : ContDiffAt ℝ ∞ (fun w : Plane => ps0 (D1.X c (w 0))) z :=
      cdc (u := ps0) (f := fun w : Plane => D1.X c (w 0)) smooth_ps0.contDiffAt X1
    have B : ∀ k ≤ 2, ContDiffAt ℝ ∞ (fun w : Plane => glue D2 (gaf k) (gai k) d (w 1)) z :=
      fun k hk => sm1 d.open_target
        (glue_smooth (by decide) (compat_ga2 hk) (smooth_gaf k) (smooth_gai k) hd) t1
    let G1 : Plane → ℂ := fun w => (rh (D1.X c (w 0)) ^ 2)⁻¹ * D1.e0 c (w 0) *
      ((glue D2 (gaf 0) (gai 0) d (w 1) + 2 * (conj (D1.X c (w 0)) * glue D2 (gaf 1) (gai 1) d (w 1))) +
        conj (D1.X c (w 0)) ^ 2 * glue D2 (gaf 2) (gai 2) d (w 1))
    let H1 : Plane → ℂ := fun w => te * -(ps0 (D1.X c (w 0)) * D1.e0 c (w 0) * D2.e0 E (w 1))
    have sG : ContDiffAt ℝ ∞ G1 z := (R1.mul E1).mul (((B 0 (by norm_num)).add
      (contDiffAt_const.mul (cX1.mul (B 1 (by norm_num))))).add ((cX1.pow 2).mul (B 2 le_rfl)))
    have sH : ContDiffAt ℝ ∞ H1 z := contDiffAt_const.mul ((S1.mul E1).mul E2).neg
    have ev : tSc c d =ᶠ[𝓝 z] fun w => G1 w * D1.V c (w 0) + H1 w * D2.X E (w 1) := by
      filter_upwards [hev, ev0 ((D1.isOpen_U c).mem_nhds u0), ev1 ((D2.isOpen_U E).mem_nhds uE)]
        with w h1 k0 k1
      have k1' : w 1 ∈ d.target := by have := k1.1; rwa [← Dat.sw_target (c := d)]
      have j1 : (d.symm (w 1)).1.1 ≠ -1 := fun h => k1.2 (by
        show -(d.symm (w 1)).1.1 = 1; rw [h]; norm_num)
      have b : be0 d (w 1) = -D2.X E (w 1) * D2.e0 E (w 1) := by
        unfold be0; rw [glue_inf (by decide) compat_be0 hd k1' j1]; rfl
      unfold tSc T0c T1c
      rw [t2c_cold h1, b, glue_fin k0.2, glue_fin k0.2, glue_fin k0.2, glue_fin k0.2]
      simp only [G1, H1, gaf]; ring
    have rt := (((RD.mul_zero (sG.differentiableAt (by simp))
      (RD.fst (z := z) (hc.dV u0).hasDerivAt) hV).add (RD.mul_zero (sH.differentiableAt (by simp))
      (RD.snd (z := z) (hE.dX uE).hasDerivAt) eY)).congr ev).of_eq rfl rfl
        (b := H1 z * deriv (D2.X E) (z 1)) (b' := 0) (by ring) (by ring)
    have hτ : H1 z * deriv (D2.X E) (z 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hte (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hps he)
        (hE.e0_ne uE)))) hdX
    rw [r.apply] at hv hw
    refine fin1 rt hτ ?_ ?_ l2 hW
    · simpa [hα] using hv
    · simpa [hα] using hw

/-- **`S` is a symplectic surface in the canonical class.** -/
theorem represents_SS : Represents (WW D1 D2 4) (gK D1 D2) SS := by
  refine represents_of (tS_section te) fun i x hi hs ht v w hv hw hW => ?_
  have tt := mem_pch_target.1 ((chartAt Plane i).map_source hi)
  exact t_key (isCh_chartAt D1 i.1) (isCh_chartAt D2 i.2) tt.1 tt.2 hs ht hv hw hW

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- an odd continuous function without zeros over `SS` selects a sheet of the double covering. -/
lemma sigma_exists {R : Srf D3 D2 → ℝ} (hR : Continuous R) (odd : ∀ a b, R (ta a, b) = -R (a, b))
    (ne : ∀ q, kk q ∈ SS → R q ≠ 0) :
    ∃ σ : SS → Srf D3 D2, Continuous σ ∧ ∀ p : SS, kk (σ p) = p := by
  have ex : ∀ p : SS, ∃ q, kk q = p ∧ 0 < R q := by
    intro p
    obtain ⟨a, ha⟩ := kap_surj p.1.1
    have h1 : kk (a, p.1.2) = p := by show (kap a, p.1.2) = p.1; rw [ha]
    have h2 : kk (ta a, p.1.2) = p := by show (kap (ta a), p.1.2) = p.1; rw [kap_ta, ha]
    rcases lt_or_gt_of_ne (ne (a, p.1.2) (by rw [h1]; exact p.2)) with h | h
    · exact ⟨_, h2, by rw [odd]; linarith⟩
    · exact ⟨_, h1, h⟩
  have uniq : ∀ q q', kk q = kk q' → 0 < R q → 0 < R q' → q' = q := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h h1 h2
    have e1 : kap a = kap a' := congrArg Prod.fst h
    have e2 : b = b' := congrArg Prod.snd h
    subst e2
    rcases kap_eq e1 with rfl | rfl
    · rfl
    · rw [odd] at h2; linarith
  choose σ h1 h2 using ex
  refine ⟨σ, continuous_iff_continuousAt.2 fun p => ?_, h1⟩
  obtain ⟨e, he, hk⟩ := kk_covering.isLocalHomeomorph (σ p)
  have ep : e (σ p) = p := by rw [← hk]; exact h1 p
  have pt : (p : Srf D1 D2) ∈ e.target := by rw [← ep]; exact e.map_source he
  have gp : e.symm p = σ p := by rw [← ep]; exact e.left_inv he
  have cg : ContinuousAt (fun p' : SS => e.symm p') p :=
    ContinuousAt.comp (g := e.symm) (f := fun p' : SS => (p' : Srf D1 D2))
      (e.continuousAt_symm pt) continuous_subtype_val.continuousAt
  refine cg.congr ?_
  have v1 : ∀ᶠ p' : SS in 𝓝 p, (p' : Srf D1 D2) ∈ e.target :=
    continuous_subtype_val.continuousAt.eventually (e.open_target.mem_nhds pt)
  have v2 : ∀ᶠ p' : SS in 𝓝 p, 0 < R (e.symm p') := by
    have := hR.continuousAt.comp (f := fun p' : SS => e.symm p') (x := p) cg
    refine this.eventually_const_lt ?_
    show 0 < R (e.symm p); rw [gp]; exact h2 p
  filter_upwards [v1, v2] with p' k1 k2
  refine (uniq _ _ ?_ k2 (h2 p')).symm
  rw [h1 p', hk]; exact e.right_inv k1

/-- **What is left**: `SS` is path connected, and a sign function on the double covering. -/
theorem disproof_of_sign (hS : IsPathConnected SS) {R : Srf D3 D2 → ℝ} (hR : Continuous R)
    (odd : ∀ a b, R (ta a, b) = -R (a, b)) (ne : ∀ q, kk q ∈ SS → R q ≠ 0) :
    ¬ (type_of% @OMA.S_mo_100874.main) := by
  obtain ⟨σ, hσ, h⟩ := sigma_exists hR odd ne
  obtain ⟨x, hx⟩ := hS.nonempty
  refine disproof_of four_pos hS represents_SS kk_covering σ hσ h (e := (ta (σ ⟨x, hx⟩).1,
    (σ ⟨x, hx⟩).2)) ⟨x, hx⟩ ?_ ?_
  · rw [← h ⟨x, hx⟩]
    show (kap (ta _), _) = (kap _, _)
    rw [kap_ta]
  · exact fun h' => ta_ne _ (congrArg Prod.fst h')

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the smoothing region, for points. -/
def HotP (p : Srf D1 D2) : Prop :=
  p.1.1.1 ≠ 1 ∧ p.2.1.1 ≠ 1 ∧ Hot (D1.xc p.1) (D2.xc p.2)

/-- every cut-off vanishes. -/
def ColdP (p : Srf D1 D2) : Prop :=
  p.1.1.1 = 1 ∨ p.2.1.1 = 1 ∨ ro ≤ Complex.normSq (P (D1.xc p.1)) ∨
    ro ≤ Complex.normSq (P (D2.xc p.2)) ∨ 1 / 25 < ‖D1.xc p.1 - D2.xc p.2‖

lemma Dat.cont_xc (D : Dat) {a : D.C} (h : a.1.1 ≠ 1) : ContinuousAt D.xc a := by
  have o1 : IsOpen {a : D.C | a.1.1 ≠ 1} := isOpen_ne_fun (by fun_prop) continuous_const
  have c : ContinuousOn (fun a : D.C => ps D.n a.1) {a | a.1.1 ≠ 1} :=
    (cont_ps D.n).comp continuous_subtype_val.continuousOn (fun a ha => ha)
  exact (c.continuousAt (o1.mem_nhds h)).fst

lemma Dat.cont_vc (D : Dat) {a : D.C} (h : a.1.1 ≠ 1) : ContinuousAt D.vc a := by
  have o1 : IsOpen {a : D.C | a.1.1 ≠ 1} := isOpen_ne_fun (by fun_prop) continuous_const
  have c : ContinuousOn (fun a : D.C => ps D.n a.1) {a | a.1.1 ≠ 1} :=
    (cont_ps D.n).comp continuous_subtype_val.continuousOn (fun a ha => ha)
  exact (c.continuousAt (o1.mem_nhds h)).snd

lemma ev_fin {D : Dat} {a : D.C} (h : a.1.1 ≠ 1) : ∀ᶠ b in 𝓝 a, b.1.1 ≠ 1 :=
  (isOpen_ne_fun (f := fun a : D.C => a.1.1) (by fun_prop) continuous_const).mem_nhds h

lemma hotP_open {p : Srf D1 D2} (h : HotP p) : ∀ᶠ q in 𝓝 p, HotP q := by
  have c1 : ContinuousAt (fun q : Srf D1 D2 => D1.xc q.1) p :=
    (D1.cont_xc h.1).comp (f := Prod.fst) continuous_fst.continuousAt
  have c2 : ContinuousAt (fun q : Srf D1 D2 => D2.xc q.2) p :=
    (D2.cont_xc h.2.1).comp (f := Prod.snd) continuous_snd.continuousAt
  have cn := Complex.continuous_normSq.comp P_diff.continuous
  filter_upwards [continuous_fst.continuousAt.eventually (ev_fin h.1),
    continuous_snd.continuousAt.eventually (ev_fin h.2.1),
    (c1.sub c2).norm.eventually_lt_const h.2.2.1,
    (cn.continuousAt.comp c1).eventually_lt_const h.2.2.2.1,
    (cn.continuousAt.comp c2).eventually_lt_const h.2.2.2.2] with q h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

lemma hotP_or (p : Srf D1 D2) : HotP p ∨ ∀ᶠ q in 𝓝 p, ColdP q := by
  have hc := isCh_chartAt D1 p.1
  have hd := isCh_chartAt D2 p.2
  have s1 := mem_chart_source ℂ p.1
  have s2 := mem_chart_source ℂ p.2
  set c := chartAt ℂ p.1
  set d := chartAt ℂ p.2
  rcases hot_or_cold (z := ![c p.1, d p.2]) (c.map_source s1) (d.map_source s2) hc hd with h | h
  · left
    simp only [Dat.U, Dat.X, Matrix.cons_val_zero, Matrix.cons_val_one, c.left_inv s1,
      d.left_inv s2, mem_inter_iff, mem_preimage, mem_setOf_eq] at h
    exact ⟨h.1.2, h.2.1.2, h.2.2⟩
  · right
    have cf : ContinuousAt (fun q : Srf D1 D2 => (![c q.1, d q.2] : Plane)) p := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact (c.continuousAt s1).comp (f := Prod.fst) continuous_fst.continuousAt
      · exact (d.continuousAt s2).comp (f := Prod.snd) continuous_snd.continuousAt
    filter_upwards [cf.eventually h, continuous_fst.continuousAt.eventually (c.open_source.mem_nhds s1),
      continuous_snd.continuousAt.eventually (d.open_source.mem_nhds s2)] with q h1 h2 h3
    simp only [Cold, Dat.X, Matrix.cons_val_zero, Matrix.cons_val_one, c.left_inv h2,
      d.left_inv h3] at h1
    exact h1

lemma kap_fin {a : D3.C} (h : a.1.1 ≠ 1) : (kap a).1.1 ≠ 1 ∧ D1.xc (kap a) = D3.xc a ^ 2 ∧
    D1.vc (kap a) = D3.xc a * D3.vc a := by
  have e : (kap a).1 = io 4 (D3.xc a ^ 2, D3.xc a * D3.vc a) := kap0_fin h
  refine ⟨by rw [e]; exact io_ne _ _, ?_, ?_⟩
  · show (ps 4 (kap a).1).1 = _
    rw [e, ps_io]
  · show (ps 4 (kap a).1).2 = _
    rw [e, ps_io]

lemma kap_inf {a : D3.C} (h : a.1.1 = 1) : (kap a).1.1 = 1 := by
  have e : (kap a).1 = fl (io 4 (D3.zc a ^ 2, D3.zc a * D3.wc a)) := if_pos h
  rw [e, inf_zero h]; simp [fl, io]

/-- `± 1`: which square root of `x` is chosen. -/
noncomputable def eps (a : D3.C) : ℝ := (sq (D3.xc a ^ 2) / D3.xc a).re

lemma eps_or {a : D3.C} (h0 : D3.xc a ≠ 0) :
    (sq (D3.xc a ^ 2) = D3.xc a ∧ eps a = 1) ∨ (sq (D3.xc a ^ 2) = -D3.xc a ∧ eps a = -1) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq_sq (D3.xc a ^ 2)) with h | h
  · left; refine ⟨h, ?_⟩; unfold eps; rw [h, div_self h0]; simp
  · right; refine ⟨h, ?_⟩; unfold eps; rw [h, neg_div, div_self h0]; simp

noncomputable def gg (a : D3.C) : ℝ :=
  if a.1.1 = 1 then 0 else eps a * gc (Complex.normSq (P (D3.xc a ^ 2)))

lemma gg_cont : Continuous gg := by
  rw [continuous_iff_continuousAt]
  intro a
  have cn := Complex.continuous_normSq.comp P_diff.continuous
  have rp := ro_pos
  by_cases h : 4 / 5 < (kap a).1.1
  · have o : IsOpen {b : D3.C | 4 / 5 < (kap b).1.1} :=
      isOpen_lt continuous_const (continuous_fst.comp (continuous_subtype_val.comp kap_cont))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [o.mem_nhds h] with b hb
    unfold gg
    split_ifs with h1
    · rfl
    · have k := kap_fin h1
      have := far k.1 hb
      rw [k.2.1] at this
      rw [gc_zero this, mul_zero]
  · have h1 : a.1.1 ≠ 1 := fun h1 => h (by rw [kap_inf h1]; norm_num)
    have cx := (D3.cont_xc h1).pow 2
    by_cases b0 : Complex.normSq (P (D3.xc a ^ 2)) < 2 * ro
    · have sl := root_slit b0
      have x0 : D3.xc a ≠ 0 := by
        intro h0; rw [h0] at sl; simp at sl
      have c1 : ContinuousAt (fun b : D3.C => (sq (D3.xc b ^ 2) / D3.xc b).re *
          gc (Complex.normSq (P (D3.xc b ^ 2)))) a := by
        refine ContinuousAt.mul ?_ ?_
        · exact Complex.continuous_re.continuousAt.comp
            (((sq_diffAt sl).continuousAt.comp (f := fun b : D3.C => D3.xc b ^ 2) cx).div
              (D3.cont_xc h1) x0)
        · exact (gc_smooth.continuous.comp cn).continuousAt.comp
            (f := fun b : D3.C => D3.xc b ^ 2) cx
      refine c1.congr ?_
      filter_upwards [ev_fin h1] with b hb
      unfold gg eps; rw [if_neg hb]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have := (cn.continuousAt.comp (f := fun b : D3.C => D3.xc b ^ 2) cx).eventually_const_lt
        (show ro < Complex.normSq (P (D3.xc a ^ 2)) by linarith)
      filter_upwards [this] with b hb
      unfold gg
      split_ifs
      · rfl
      · rw [gc_zero (show ro ≤ Complex.normSq (P (D3.xc b ^ 2)) from le_of_lt hb), mul_zero]

open Classical in
/-- `± te` near the fibres, with a sign flip in the smoothing region. -/
noncomputable def R1 (q : Srf D3 D2) : ℝ :=
  gg q.1 * (1 - 2 * if HotP (kk q) then gc (2 * Complex.normSq (P (D2.xc q.2))) else 0)

lemma kk_cont : Continuous kk := kk_covering.continuous

lemma gg_kk {a : D3.C} (h : a.1.1 ≠ 1) :
    gg a = eps a * gc (Complex.normSq (P (D1.xc (kap a)))) := by
  unfold gg; rw [if_neg h, (kap_fin h).2.1]

lemma R1_cont : Continuous R1 := by
  rw [continuous_iff_continuousAt]
  intro q
  have rp := ro_pos
  have g1 : ContinuousAt (fun q : Srf D3 D2 => gg q.1) q := (gg_cont.comp continuous_fst).continuousAt
  rcases hotP_or (kk q) with h | h
  · have c2 : ContinuousAt (fun q : Srf D3 D2 => gc (2 * Complex.normSq (P (D2.xc q.2)))) q := by
      have c1 : Continuous fun x => gc (2 * Complex.normSq (P x)) :=
        gc_smooth.continuous.comp (continuous_const.mul
          (Complex.continuous_normSq.comp P_diff.continuous))
      exact c1.continuousAt.comp (f := fun q : Srf D3 D2 => D2.xc q.2)
        (ContinuousAt.comp (x := q) (g := D2.xc) (f := fun q : Srf D3 D2 => q.2) (D2.cont_xc h.2.1)
          continuous_snd.continuousAt)
    have c3 : ContinuousAt (fun q : Srf D3 D2 =>
        gg q.1 * (1 - 2 * gc (2 * Complex.normSq (P (D2.xc q.2))))) q :=
      g1.mul (continuousAt_const.sub (continuousAt_const.mul c2))
    refine c3.congr ?_
    filter_upwards [kk_cont.continuousAt.eventually (hotP_open h)] with r hr
    unfold R1; rw [if_pos hr]
  · refine g1.congr ?_
    filter_upwards [kk_cont.continuousAt.eventually h] with r hr
    unfold R1
    split_ifs with h1
    · rcases hr with k | k | k | k | k
      · exact absurd k h1.1
      · exact absurd k h1.2.1
      · have h2 : r.1.1.1 ≠ 1 := fun h2 => h1.1 (kap_inf h2)
        rw [gg_kk h2, gc_zero (show ro ≤ Complex.normSq (P (D1.xc (kap r.1))) from k)]; ring
      · have k' : ro ≤ 2 * Complex.normSq (P (D2.xc r.2)) := by
          have : ro ≤ Complex.normSq (P (D2.xc r.2)) := k
          linarith
        rw [gc_zero k']; ring
      · exact absurd h1.2.2.1 (not_lt.2 k.le)
    · ring

lemma gg_odd (a : D3.C) : gg (ta a) = -gg a := by
  have e : (ta a).1 = ta0 a.1 := rfl
  have e2 : D3.xc (ta a) = -D3.xc a := by simp [Dat.xc, e, ta0, ps, neg_div]
  have e3 : (ta a).1.1 = a.1.1 := rfl
  unfold gg eps
  rw [e2, e3, neg_sq]
  split_ifs
  · simp
  · rw [div_neg, Complex.neg_re]; ring

/-- the sign function on the double covering, in the ambient coordinates:
`Re (Y y (..))` plus the correction `± te` near the fibres. -/
noncomputable def R0 (q : Srf D3 D2) : ℝ :=
  1000 * (q.1.1.2.2.2 * q.2.1.2.2.2 + q.1.1.2.2.1 * q.2.1.2.2.1).re

lemma R0_cont : Continuous R0 := by
  unfold R0
  exact continuous_const.mul (Complex.continuous_re.comp (by fun_prop))

lemma R0_odd (a : D3.C) (b : D2.C) : R0 (ta a, b) = -R0 (a, b) := by
  show 1000 * (-a.1.2.2.2 * b.1.2.2.2 + -a.1.2.2.1 * b.1.2.2.1).re = _
  unfold R0
  simp only [neg_mul, Complex.add_re, Complex.neg_re]; ring

noncomputable def RR (q : Srf D3 D2) : ℝ := R0 q + te * R1 q

lemma RR_cont : Continuous RR := R0_cont.add (continuous_const.mul R1_cont)

lemma RR_odd (a : D3.C) (b : D2.C) : RR (ta a, b) = -RR (a, b) := by
  have : kk (ta a, b) = kk (a, b) := by show (kap (ta a), b) = (kap a, b); rw [kap_ta]
  unfold RR R1
  rw [R0_odd, this]
  show -R0 (a, b) + te * (gg (ta a) * _) = _
  rw [gg_odd]; ring

/-- `R0` in affine coordinates. -/
lemma R0_fin {q : Srf D3 D2} (h1 : q.1.1.1 ≠ 1) (h2 : q.2.1.1 ≠ 1) :
    R0 q = (D3.vc q.1 * D2.vc q.2 * (conj (1 + (D3.xc q.1 ^ 2 * D2.xc q.2) ^ 3) *
      ((1000 / ((1 + Complex.normSq (D3.xc q.1)) ^ 6 * (1 + Complex.normSq (D2.xc q.2)) ^ 3) : ℝ) : ℂ))).re := by
  have e1 := (D3.pt q.1 h1).2
  have e2 := (D2.pt q.2 h2).2
  have p1 : ((1 + Complex.normSq (D3.xc q.1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (one_add_pos _).ne'
  have p2 : ((1 + Complex.normSq (D2.xc q.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (one_add_pos _).ne'
  unfold R0
  rw [← e1, ← e2, ← Complex.re_ofReal_mul]
  congr 1
  simp only [io, show D3.n = 6 from rfl, show D2.n = 3 from rfl]
  push_cast at p1 p2 ⊢
  simp only [map_add, map_mul, map_pow, map_one]
  field_simp

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- membership in `SS`, in the affine coordinates: the smoothing region. -/
lemma SS_hot {p : Srf D1 D2} (h : HotP p) : p ∈ SS ↔
    (D2.vc p.2 + conj (D1.vc p.1 / sq (D1.xc p.1))) *
      (D1.vc p.1 / sq (D1.xc p.1) * (D2.vc p.2 - conj (D1.vc p.1 / sq (D1.xc p.1))) -
        ((gc (Complex.normSq (D1.vc p.1 / sq (D1.xc p.1)) ^ 2) *
          gc (Complex.normSq (D2.vc p.2) ^ 2) : ℝ) : ℂ)) = 0 := by
  have hc := isCh_chartAt D1 p.1
  have hd := isCh_chartAt D2 p.2
  have s1 := mem_chart_source ℂ p.1
  have s2 := mem_chart_source ℂ p.2
  show sSc (chartAt ℂ p.1) (chartAt ℂ p.2) ![chartAt ℂ p.1 p.1, chartAt ℂ p.2 p.2] = 0 ↔ _
  set c := chartAt ℂ p.1
  set d := chartAt ℂ p.2
  set z : Plane := ![c p.1, d p.2] with hzz
  have X1 : D1.X c (z 0) = D1.xc p.1 := congrArg D1.xc (c.left_inv s1)
  have X2 : D2.X d (z 1) = D2.xc p.2 := congrArg D2.xc (d.left_inv s2)
  have V1 : D1.V c (z 0) = D1.vc p.1 := congrArg D1.vc (c.left_inv s1)
  have V2 : D2.V d (z 1) = D2.vc p.2 := congrArg D2.vc (d.left_inv s2)
  have h0 : z 0 ∈ D1.U c := ⟨c.map_source s1, by
    show (c.symm (c p.1)).1.1 ≠ 1; rw [c.left_inv s1]; exact h.1⟩
  have h1 : z 1 ∈ D2.U d := ⟨d.map_source s2, by
    show (d.symm (d p.2)).1.1 ≠ 1; rw [d.left_inv s2]; exact h.2.1⟩
  have hh : Hot (D1.X c (z 0)) (D2.X d (z 1)) := by rw [X1, X2]; exact h.2.2
  have hn := hh.nice
  have hs := sq_ne (Complex.slitPlane_ne_zero hn.1)
  have hx0 := Complex.slitPlane_ne_zero hn.1
  have v1 : D1.V c (z 0) ^ 2 = D1.X c (z 0) * P (D1.X c (z 0)) := Dat.eqn h0
  have v2 : D2.V d (z 1) ^ 2 = P (D2.X d (z 1)) := Dat.eqn h1
  have ne : D1.e0 c (z 0) * D2.e0 d (z 1) ≠ 0 := mul_ne_zero (hc.e0_ne h0) (hd.e0_ne h1)
  have hQ := Qq_ne hh v1
  unfold sSc
  rw [ssc_fin h0.2 h1.2, phc_hot h0 h1 hh, hot_id hh v1 v2]
  have a2 : (D1.V c (z 0) / sq (D1.X c (z 0))) ^ 2 = P (D1.X c (z 0)) := by
    rw [div_pow, sq_sq, v1]; field_simp
  have n1 : Complex.normSq (P (D1.X c (z 0))) =
      Complex.normSq (D1.V c (z 0) / sq (D1.X c (z 0))) ^ 2 := by rw [← a2, map_pow]
  have n2 : Complex.normSq (P (D2.X d (z 1))) = Complex.normSq (D2.V d (z 1)) ^ 2 := by
    rw [← v2, map_pow]
  rw [← X1, ← V1, ← V2]
  have key := mul_ne_zero hQ ne
  unfold ch; rw [n1, n2]
  refine ⟨fun h' => (mul_eq_zero.1 (Eq.trans ?_ h')).resolve_left key,
    fun h' => Eq.trans ?_ (mul_eq_zero_of_right (Qq (D1.X c (z 0)) (D1.V c (z 0) / sq (D1.X c (z 0)))
      (D2.X d (z 1)) * (D1.e0 c (z 0) * D2.e0 d (z 1))) h')⟩ <;> ring

/-- membership in `SS`, outside the smoothing region. -/
lemma SS_cold {p : Srf D1 D2} (h : ¬ HotP p) (hp : p ∈ SS) :
    (p.1.1.1 ≠ 1 ∧ p.2.1.1 ≠ 1 ∧ D2.xc p.2 = conj (D1.xc p.1) ∧ P (D1.xc p.1) ≠ 0) ∨
    (p.1.1.1 = 1 ∧ p.2.1.1 = 1) ∨ (p.1.1.1 ≠ 1 ∧ P (D1.xc p.1) = 0) := by
  have hc := isCh_chartAt D1 p.1
  have hd := isCh_chartAt D2 p.2
  have s1 := mem_chart_source ℂ p.1
  have s2 := mem_chart_source ℂ p.2
  have hz : sSc (chartAt ℂ p.1) (chartAt ℂ p.2) ![chartAt ℂ p.1 p.1, chartAt ℂ p.2 p.2] = 0 := hp
  set c := chartAt ℂ p.1
  set d := chartAt ℂ p.2
  set z : Plane := ![c p.1, d p.2] with hzz
  have X1 : D1.X c (z 0) = D1.xc p.1 := congrArg D1.xc (c.left_inv s1)
  have X2 : D2.X d (z 1) = D2.xc p.2 := congrArg D2.xc (d.left_inv s2)
  have e1 : c.symm (z 0) = p.1 := c.left_inv s1
  have e2 : d.symm (z 1) = p.2 := d.left_inv s2
  have t0 : z 0 ∈ c.target := c.map_source s1
  have t1 : z 1 ∈ d.target := d.map_source s2
  have u0 : z 0 ∈ D1.U c ↔ p.1.1.1 ≠ 1 :=
    ⟨fun h => by have := h.2; rwa [mem_preimage, e1] at this, fun h => ⟨t0, by rwa [mem_preimage, e1]⟩⟩
  have u1 : z 1 ∈ D2.U d ↔ p.2.1.1 ≠ 1 :=
    ⟨fun h => by have := h.2; rwa [mem_preimage, e2] at this, fun h => ⟨t1, by rwa [mem_preimage, e2]⟩⟩
  have hnh : ¬ (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ Hot (D1.X c (z 0)) (D2.X d (z 1))) := by
    rw [u0, u1, X1, X2]; exact h
  have hev := (hot_or_cold t0 t1 hc hd).resolve_left hnh
  rcases pos_cold hc hd t0 t1 (hev.mono fun w hw => phc_cold hw) hz hnh with
    ⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [X1] at h3 h4; rw [X2] at h3; exact Or.inl ⟨u0.1 h1, u1.1 h2, h3, h4⟩
  · rw [e1] at h1; rw [e2] at h2; exact Or.inr (Or.inl ⟨h1, h2⟩)
  · rw [X1] at h2; exact Or.inr (Or.inr ⟨u0.1 h1, h2⟩)

/-- the phase in the smoothing region stays near the positive axis. -/
lemma hot_xi2 {x x' : ℂ} {r : ℝ} (h : Hot x x') (hr : 0 ≤ r) (hr2 : r ^ 2 = Complex.normSq x) :
    1 / 10000 ≤ (conj (1 + (x * x') ^ 3) *
      ((1000 / ((1 + r) ^ 6 * (1 + Complex.normSq x') ^ 3) : ℝ) : ℂ)).re := by
  obtain ⟨w, hw, h1⟩ := near_root h.2.1
  obtain ⟨w', hw', h2⟩ := near_root h.2.2
  have hd := del_le
  have : w = w' := by
    apply P_sep hw hw'
    calc ‖w - w'‖ = ‖(x - x') - (x - w) + (x' - w')‖ := by congr 1; ring
      _ ≤ ‖x - x'‖ + ‖x - w‖ + ‖x' - w'‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < 9 / 100 := by linarith [h.1]
  subst this
  obtain ⟨s, rfl, r1, r2⟩ := P_real hw
  have a1 := (abs_le.1 (Complex.abs_re_le_norm (x - s)))
  have a2 := (abs_le.1 (Complex.abs_im_le_norm (x - s)))
  have b1 := (abs_le.1 (Complex.abs_re_le_norm (x' - s)))
  have b2 := (abs_le.1 (Complex.abs_im_le_norm (x' - s)))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at a1 a2 b1 b2
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℝ, x = ⟨p, q⟩ := ⟨_, _, rfl⟩
  obtain ⟨p', q', rfl⟩ : ∃ p q : ℝ, x' = ⟨p, q⟩ := ⟨_, _, rfl⟩
  simp only at a1 a2 b1 b2
  have p1 : 39 / 100 ≤ p ∧ p ≤ 251 / 100 := ⟨by linarith, by linarith⟩
  have p2 : 39 / 100 ≤ p' ∧ p' ≤ 251 / 100 := ⟨by linarith, by linarith⟩
  have q1 : |q| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have q2 : |q'| ≤ 1 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨-, x2, x3⟩ := xi_real p1 p2 q1 q2
  have P1 : |p| ≤ 251 / 100 := abs_le.2 ⟨by linarith [p1.1], p1.2⟩
  have P2 : |p'| ≤ 251 / 100 := abs_le.2 ⟨by linarith [p2.1], p2.2⟩
  have k1 : 39 / 100 * (39 / 100) ≤ p * p' := mul_le_mul p1.1 p2.1 (by norm_num) (by linarith [p1.1])
  have k2 := ab_le q1 q2
  have k3 := ab_le P1 q2
  have k4 := ab_le q1 P2
  have hm : ((⟨p, q⟩ : ℂ) * ⟨p', q'⟩) = ⟨p * p' - q * q', p * q' + q * p'⟩ := by
    apply Complex.ext <;> simp
  rw [hm]
  have m1 : 15 / 100 ≤ p * p' - q * q' := by linarith [k2.2]
  have m2 : |p * q' + q * p'| ≤ 6 / 100 := abs_le.2 ⟨by linarith [k3.1, k4.1], by linarith [k3.2, k4.2]⟩
  generalize p * p' - q * q' = A at *
  generalize p * q' + q * p' = B at *
  have m3 : B ^ 2 ≤ (6 / 100) ^ 2 := sq_le_sq' (abs_le.1 m2).1 (abs_le.1 m2).2
  have m4 : (15 / 100) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by norm_num) m1 2
  have l3 : (1 : ℝ) ≤ (conj (1 + (⟨A, B⟩ : ℂ) ^ 3)).re := by
    have : (conj (1 + (⟨A, B⟩ : ℂ) ^ 3)).re = 1 + A * (A ^ 2 - 3 * B ^ 2) := by
      simp [pow_succ]; ring
    rw [this]
    have := mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ A ^ 2 - 3 * B ^ 2 by linarith)
    linarith
  rw [mul_comm, Complex.re_ofReal_mul]
  simp only [Complex.normSq_mk] at hr2 ⊢
  have r3 : 1 + r ≤ 4 := by nlinarith
  have l4 : (1 : ℝ) / 10000 ≤ 1000 / ((1 + r) ^ 6 * (1 + (p' * p' + q' * q')) ^ 3) := by
    have e1 := pow_le_pow_left₀ (show 0 ≤ 1 + r by linarith) r3 6
    have n0 := add_nonneg (mul_self_nonneg p') (mul_self_nonneg q')
    have e2 := pow_le_pow_left₀ (show 0 ≤ 1 + (p' * p' + q' * q') by linarith) x3 3
    have e3 := mul_le_mul e1 e2 (by positivity) (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num at e3 ⊢; linarith
  exact l4.trans (le_mul_of_one_le_right (by positivity) l3)

/-- the real form of `t_alg`. -/
lemma t_alg_re {a b ξ : ℂ} (hξ : 1 / 10000 ≤ ξ.re)
    (hs : (b + conj a) * (a * (b - conj a) - ((gc (Complex.normSq a ^ 2) *
      gc (Complex.normSq b ^ 2) : ℝ) : ℂ)) = 0) :
    (a * b * ξ).re + te * (gc (Complex.normSq a ^ 2) *
      (1 - 2 * gc (2 * Complex.normSq b ^ 2))) ≠ 0 := by
  have hr : ∃ r : ℝ, a * b = r := by
    have em := Complex.mul_conj a
    rcases mul_eq_zero.1 hs with h1 | h1
    · exact ⟨-Complex.normSq a, by
        rw [eq_neg_of_add_eq_zero_left h1, mul_neg, em]; push_cast; rfl⟩
    · refine ⟨Complex.normSq a + gc (Complex.normSq a ^ 2) * gc (Complex.normSq b ^ 2), ?_⟩
      push_cast at h1 ⊢; rw [← em]; linear_combination h1
  obtain ⟨r, hr⟩ := hr
  have := t_alg (ξ := (ξ.re : ℂ)) (by rw [Complex.ofReal_re]; exact hξ) hs
  intro h
  apply this
  rw [hr, Complex.re_ofReal_mul] at h
  rw [hr]
  exact_mod_cast h

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

lemma D2_inf {a : D2.C} (h : a.1.1 ≠ -1) :
    D2.wc a ^ 2 = P (D2.zc a) ∧ a.1 = fl (io 3 (D2.zc a, D2.wc a)) := by
  have := D2.swap.pt (D2.flH a) (by show -a.1.1 ≠ 1; intro h'; apply h; linarith)
  exact ⟨this.1, by rw [← fl_fl a.1]; exact congrArg fl this.2.symm⟩

lemma RR_hot {a : D3.C} {b : D2.C} (hh : HotP (kk (a, b))) (h : kk (a, b) ∈ SS) :
    RR (a, b) ≠ 0 := by
  have ha : a.1.1 ≠ 1 := fun h2 => hh.1 (kap_inf h2)
  have hb : b.1.1 ≠ 1 := hh.2.1
  obtain ⟨-, kx, kv⟩ := kap_fin ha
  have hs := (SS_hot hh).1 h
  have hhot : Hot (D1.xc (kap a)) (D2.xc b) := hh.2.2
  have x0 : D3.xc a ≠ 0 := by
    intro h0; have := hhot.nice.1; rw [kx, h0] at this; simp at this
  have ex := hot_xi2 hhot (Complex.normSq_nonneg (D3.xc a)) (by rw [kx, map_pow])
  have hA : D1.vc (kap a) / sq (D1.xc (kap a)) = eps a * D3.vc a := by
    rw [kx, kv]
    rcases eps_or x0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> push_cast <;> field_simp
  have key := t_alg_re ex hs
  change (D1.vc (kap a) / sq (D1.xc (kap a)) * D2.vc b * _).re + te *
    (gc (Complex.normSq (D1.vc (kap a) / sq (D1.xc (kap a))) ^ 2) *
      (1 - 2 * gc (2 * Complex.normSq (D2.vc b) ^ 2))) ≠ 0 at key
  have ee : eps a * eps a = 1 := by
    rcases eps_or x0 with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> norm_num
  have n1 : Complex.normSq (P (D1.xc (kap a))) =
      Complex.normSq (D1.vc (kap a) / sq (D1.xc (kap a))) ^ 2 := by
    rw [hA, ← map_pow, mul_pow, (D3.pt a ha).1, kx]
    have : ((eps a : ℝ) : ℂ) ^ 2 = 1 := by rw [pow_two]; exact_mod_cast ee
    rw [this, one_mul]; rfl
  have n2 : Complex.normSq (P (D2.xc b)) = Complex.normSq (D2.vc b) ^ 2 := by
    rw [← map_pow, (D2.pt b hb).1]; rfl
  intro h0
  apply key
  have h1 : RR (a, b) = eps a * ((D1.vc (kap a) / sq (D1.xc (kap a)) * D2.vc b *
      (conj (1 + (D1.xc (kap a) * D2.xc b) ^ 3) * ((1000 / ((1 + Complex.normSq (D3.xc a)) ^ 6 *
        (1 + Complex.normSq (D2.xc b)) ^ 3) : ℝ) : ℂ))).re + te *
      (gc (Complex.normSq (D1.vc (kap a) / sq (D1.xc (kap a))) ^ 2) *
        (1 - 2 * gc (2 * Complex.normSq (D2.vc b) ^ 2)))) := by
    unfold RR R1
    rw [R0_fin (q := (a, b)) ha hb, if_pos hh, ← n1, ← n2]
    show _ + te * (gg a * _) = _
    rw [gg_kk ha, hA, kx, mul_assoc ((eps a : ℝ) : ℂ), mul_assoc ((eps a : ℝ) : ℂ),
      Complex.re_ofReal_mul, mul_add, ← mul_assoc (eps a) (eps a), ee, one_mul]
    ring
  rw [h1] at h0
  exact (mul_eq_zero.1 h0).resolve_left (fun h' => by rw [h', zero_mul] at ee; exact zero_ne_one ee)

lemma RR_cold {a : D3.C} {b : D2.C} (hh : ¬ HotP (kk (a, b))) (h : kk (a, b) ∈ SS) :
    RR (a, b) ≠ 0 := by
  have hte := te_pos
  have hr := ro_pos
  have e0 : RR (a, b) = R0 (a, b) + te * gg a := by
    unfold RR R1; rw [if_neg hh]; ring
  rw [e0]
  rcases SS_cold hh h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change (kap a).1.1 ≠ 1 at h1
    change b.1.1 ≠ 1 at h2
    change D2.xc b = conj (D1.xc (kap a)) at h3
    change P (D1.xc (kap a)) ≠ 0 at h4
    have ha : a.1.1 ≠ 1 := fun h' => h1 (kap_inf h')
    obtain ⟨-, kx, kv⟩ := kap_fin ha
    have hg : gg a = 0 := by
      rw [gg_kk ha, gc_zero, mul_zero]
      by_contra hc
      push Not at hc
      refine hh ⟨h1, h2, ?_, ?_, ?_⟩
      · show ‖D1.xc (kap a) - D2.xc b‖ < 1 / 25
        rw [h3]
        obtain ⟨w, hw, k⟩ := near_root (hc.trans (by linarith))
        obtain ⟨r, rfl, -, -⟩ := P_real hw
        have hd := del_le
        calc ‖D1.xc (kap a) - conj (D1.xc (kap a))‖
            = ‖(D1.xc (kap a) - r) - conj (D1.xc (kap a) - r)‖ := by
              congr 1; rw [map_sub, Complex.conj_ofReal]; ring
          _ ≤ ‖D1.xc (kap a) - r‖ + ‖conj (D1.xc (kap a) - r)‖ := norm_sub_le _ _
          _ < 1 / 25 := by rw [Complex.norm_conj]; linarith
      · exact hc.trans (by linarith)
      · show Complex.normSq (P (D2.xc b)) < 2 * ro
        rw [h3, P_conj, Complex.normSq_conj]; exact hc.trans (by linarith)
    have hY : D3.vc a ^ 2 = P (D3.xc a ^ 2) := (D3.pt a ha).1
    have hy : D2.vc b ^ 2 = conj (D3.vc a) ^ 2 := by
      have : D2.vc b ^ 2 = P (D2.xc b) := (D2.pt b h2).1
      rw [this, h3, P_conj, kx, ← hY, map_pow]
    have Y0 : D3.vc a ≠ 0 := by
      intro h0; rw [h0] at hY; apply h4; rw [kx, ← hY]; simp
    have pY := Complex.normSq_pos.2 Y0
    have p1 := one_add_pos (D3.xc a)
    have p2 := one_add_pos (D2.xc b)
    have n0 := Complex.normSq_nonneg (D3.xc a)
    have K : 0 < Complex.normSq (D3.vc a) * ((1 + Complex.normSq (D3.xc a) ^ 6) *
        (1000 / ((1 + Complex.normSq (D3.xc a)) ^ 6 * (1 + Complex.normSq (D2.xc b)) ^ 3))) := by
      positivity
    have e3 : conj (1 + (D3.xc a ^ 2 * D2.xc b) ^ 3) = ((1 + Complex.normSq (D3.xc a) ^ 6 : ℝ) : ℂ) := by
      rw [h3, kx]; push_cast
      rw [← Complex.mul_conj]; simp only [map_add, map_mul, map_pow, map_one, Complex.conj_conj]; ring
    rw [hg, mul_zero, add_zero, R0_fin (q := (a, b)) ha h2]
    show (D3.vc a * D2.vc b * (conj (1 + (D3.xc a ^ 2 * D2.xc b) ^ 3) * _)).re ≠ 0
    rw [e3]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with e | e
    · rw [e, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact K.ne'
    · rw [e, mul_neg, Complex.mul_conj, neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.neg_re, Complex.ofReal_re]
      exact neg_ne_zero.2 K.ne'
  · change (kap a).1.1 = 1 at h1
    change b.1.1 = 1 at h2
    have ha : a.1.1 = 1 := by by_contra h'; exact (kap_fin h').1 h1
    have hg : gg a = 0 := if_pos ha
    have ia := D3_inf (a := a) (by rw [ha]; norm_num)
    have ib := D2_inf (a := b) (by rw [h2]; norm_num)
    rw [inf_zero ha] at ia
    rw [inf_zero h2] at ib
    rw [zero_pow two_ne_zero, P_zero] at ia
    rw [P_zero] at ib
    rw [hg, mul_zero, add_zero]
    unfold R0
    show 1000 * (a.1.2.2.2 * b.1.2.2.2 + a.1.2.2.1 * b.1.2.2.1).re ≠ 0
    rw [ia.2, ib.2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ia.1.trans (one_pow 2).symm) with e1 | e1 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ib.1.trans (one_pow 2).symm) with e2 | e2 <;>
    · rw [e1, e2]; simp [fl, io]
  · change (kap a).1.1 ≠ 1 at h1
    change P (D1.xc (kap a)) = 0 at h2
    have ha : a.1.1 ≠ 1 := fun h' => h1 (kap_inf h')
    obtain ⟨-, kx, kv⟩ := kap_fin ha
    have hY : D3.vc a ^ 2 = P (D3.xc a ^ 2) := (D3.pt a ha).1
    rw [← kx, h2] at hY
    have Y0 : D3.vc a = 0 := pow_eq_zero_iff two_ne_zero |>.1 hY
    have x0 : D3.xc a ≠ 0 := by
      intro h0; rw [kx, h0, zero_pow two_ne_zero, P_zero] at h2; exact one_ne_zero h2
    have r0 : R0 (a, b) = 0 := by
      have e := (D3.pt a ha).2
      rw [Y0] at e
      show 1000 * (a.1.2.2.2 * b.1.2.2.2 + a.1.2.2.1 * b.1.2.2.1).re = 0
      rw [← e]; simp [io]
    rw [r0, zero_add, gg_kk ha, h2, map_zero, gc_one (by linarith), mul_one]
    refine mul_ne_zero hte.ne' ?_
    rcases eps_or x0 with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> norm_num

/-- **What is left**: `SS` is path connected. -/
theorem disproof_of_path (hS : IsPathConnected SS) : ¬ (type_of% @OMA.S_mo_100874.main) :=
  disproof_of_sign hS RR_cont RR_odd fun q hq => by
    obtain ⟨a, b⟩ := q
    by_cases hh : HotP (kk (a, b))
    · exact RR_hot hh hq
    · exact RR_cold hh hq

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874

/-- `P` maps the disc around a root onto the disc of radius `del ^ 6`. -/
lemma exists_near {w c : ℂ} (hw : P w = 0) (hc : ‖c‖ < del ^ 6) : ∃ x, P x = c ∧ ‖x - w‖ < del := by
  classical
  let p0 : Polynomial ℂ := (Polynomial.X - Polynomial.C (11 / 10)) * (Polynomial.X - Polynomial.C (10 / 11)) *
    ((Polynomial.X - Polynomial.C (11 / 5)) * (Polynomial.X - Polynomial.C (20 / 11))) *
    ((Polynomial.X - Polynomial.C (11 / 20)) * (Polynomial.X - Polynomial.C (5 / 11)))
  have m0 : p0.Monic := by
    refine Polynomial.Monic.mul (Polynomial.Monic.mul (Polynomial.Monic.mul ?_ ?_)
      (Polynomial.Monic.mul ?_ ?_)) (Polynomial.Monic.mul ?_ ?_) <;> exact Polynomial.monic_X_sub_C _
  have d0 : p0.natDegree = 6 := by simp only [p0]; compute_degree!
  have hd : (Polynomial.C c).degree < p0.degree := by
    rw [Polynomial.degree_eq_natDegree m0.ne_zero, d0]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have m1 : (p0 - Polynomial.C c).Monic := m0.sub_of_left hd
  have d1 : (p0 - Polynomial.C c).natDegree = 6 := by rw [Polynomial.natDegree_sub_C, d0]
  have ev : ∀ x, (p0 - Polynomial.C c).eval x = P x - c := by
    intro x; rw [P_fact]; simp [p0]
  have sp := IsAlgClosed.splits (p0 - Polynomial.C c)
  have card : (p0 - Polynomial.C c).roots.card = 6 := by rw [← d1]; exact sp.natDegree_eq_card_roots.symm
  have pr : ‖c‖ = ((p0 - Polynomial.C c).roots.map fun r => ‖w - r‖).prod := by
    have h1 := sp.eval_eq_prod_roots_of_monic m1 w
    rw [ev, hw, zero_sub] at h1
    rw [← norm_neg, h1]
    refine (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans ?_
    rw [Multiset.map_map]; rfl
  by_contra hne
  push Not at hne
  have : del ^ 6 ≤ ‖c‖ := by
    rw [pr, ← card, ← Multiset.prod_replicate, ← Multiset.map_const']
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => del_pos.le) fun r hr => ?_
    have h2 : P r = c := by
      have := (Polynomial.mem_roots m1.ne_zero).1 hr
      have h3 : (p0 - Polynomial.C c).eval r = 0 := this
      rw [ev] at h3; exact sub_eq_zero.1 h3
    rw [norm_sub_rev]; exact hne r h2
  linarith

lemma near_uniq {w x y : ℂ} (hw : P w = 0) (hx : ‖x - w‖ < del) (hy : ‖y - w‖ < del)
    (h : P x = P y) : x = y := by
  obtain ⟨r, rfl, -, -⟩ := P_real hw
  have hx' : ‖conj x - r‖ < del := by
    rw [← Complex.norm_conj] at hx; simpa using hx
  have n := (del_nice hw hx' hy).2.1
  rw [Complex.conj_conj] at n
  have := Hh_eq x y
  rw [h, sub_self] at this
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right n)).symm

open Classical in
/-- the inverse of `P` near the root `w`. -/
noncomputable def gw (w c : ℂ) : ℂ := if h : ∃ x, P x = c ∧ ‖x - w‖ < del then h.choose else w

lemma gw_spec {w c : ℂ} (hw : P w = 0) (hc : ‖c‖ < del ^ 6) : P (gw w c) = c ∧ ‖gw w c - w‖ < del := by
  have h := exists_near hw hc
  unfold gw; rw [dif_pos h]; exact h.choose_spec

lemma gw_eq {w x : ℂ} (hw : P w = 0) (hc : ‖P x‖ < del ^ 6) (hx : ‖x - w‖ < del) : gw w (P x) = x :=
  near_uniq hw (gw_spec hw hc).2 hx (gw_spec hw hc).1

lemma gw_cont {w c : ℂ} (hw : P w = 0) (hc : ‖c‖ < del ^ 6) : ContinuousAt (gw w) c := by
  obtain ⟨h1, h2⟩ := gw_spec hw hc
  have hd : P' (gw w c) ≠ 0 := (del_nice hw h2 h2).2.2.1
  have cd : ContDiffAt ℂ 1 P (gw w c) := by
    have : ContDiff ℂ 1 P := by unfold P; fun_prop
    exact this.contDiffAt
  have hs := cd.hasStrictDerivAt' (P_der _) one_ne_zero
  have mp := hs.map_nhds_eq hd
  rw [h1] at mp
  intro U hU
  have o : Metric.ball w del ∈ 𝓝 (gw w c) := Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using h2)
  have h3 : P '' (U ∩ Metric.ball w del) ∈ 𝓝 c := by
    rw [← mp]; exact image_mem_map (inter_mem hU o)
  have h4 : ∀ᶠ c' in 𝓝 c, ‖c'‖ < del ^ 6 := continuous_norm.continuousAt.eventually_lt_const hc
  show ∀ᶠ c' in 𝓝 c, gw w c' ∈ U
  filter_upwards [h3, h4] with c' ⟨x, ⟨hx, hx'⟩, e⟩ k
  show gw w c' ∈ U
  rw [← e, gw_eq hw (by rw [e]; exact k) (by simpa [dist_eq_norm] using hx')]
  exact hx

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874

/-- a map whose values are locally joined in `S` has all values joined. -/
lemma joined_of_local {Z X : Type} [TopologicalSpace Z] [PreconnectedSpace Z] [TopologicalSpace X]
    {S : Set X} (f : Z → X) (h : ∀ q, ∀ᶠ q' in 𝓝 q, JoinedIn S (f q) (f q')) (a b : Z) :
    JoinedIn S (f a) (f b) := by
  have cl : IsClopen {q | JoinedIn S (f a) (f q)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [h q] with q' h1 h2
      exact hq (h2.trans h1.symm)
    · rw [isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [h q] with q' h1 using hq.trans h1
  have e := cl.eq_univ ⟨a, (h a).self_of_nhds⟩
  have : b ∈ {q | JoinedIn S (f a) (f q)} := by rw [e]; trivial
  exact this

/-- nearby values of a continuous map are joined. -/
lemma joined_near {Z X : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z] [TopologicalSpace X]
    {S : Set X} {f : Z → X} (hf : Continuous f) {q : Z} (h : ∀ᶠ q' in 𝓝 q, f q' ∈ S) :
    ∀ᶠ q' in 𝓝 q, JoinedIn S (f q) (f q') := by
  obtain ⟨V, ⟨hV, hp⟩, hs⟩ := (path_connected_basis q).mem_iff.1 h
  filter_upwards [hV] with q' hq'
  obtain ⟨γ, hγ⟩ := hp.joinedIn q (mem_of_mem_nhds hV) q' hq'
  exact ⟨γ.map hf, fun t => hs (hγ t)⟩

lemma gc_zero_iff {s : ℝ} : gc s = 0 ↔ ro ≤ s := by
  refine ⟨fun h => ?_, gc_zero⟩
  by_contra hc
  push Not at hc
  have rp := ro_pos
  have : 0 < 2 - 2 / ro * s := by
    have := mul_lt_mul_of_pos_left hc (show 0 < 2 / ro by positivity)
    rw [div_mul_cancel₀ _ rp.ne'] at this; linarith
  exact (Real.smoothTransition.pos_of_pos this).ne' h

/-- the region above the profile curve `r (s - r) = gc(r^4) gc(s^4)` of the neck. -/
def En (r : ℝ) : Set ℝ := {s | r ≤ s ∧ gc ((r ^ 2) ^ 2) * gc ((s ^ 2) ^ 2) ≤ r * (s - r)}

/-- the profile of the neck, as a graph over `r = |a|`. -/
noncomputable def sg (r : ℝ) : ℝ := sInf (En r)

lemma En_up {r s s' : ℝ} (hr : 0 ≤ r) (h : s ∈ En r) (hs : s ≤ s') : s' ∈ En r := by
  refine ⟨h.1.trans hs, ?_⟩
  have h0 : 0 ≤ s := hr.trans h.1
  have h1 : gc ((s' ^ 2) ^ 2) ≤ gc ((s ^ 2) ^ 2) := gc_anti (by gcongr)
  have h2 := mul_le_mul_of_nonneg_left h1 (gc_nonneg ((r ^ 2) ^ 2))
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hs r) hr
  linarith [h.2]

lemma En_of_ge {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (hs : ro ≤ (s ^ 2) ^ 2) : s ∈ En r := by
  refine ⟨h, ?_⟩; rw [gc_zero hs, mul_zero]; exact mul_nonneg hr (sub_nonneg.2 h)

lemma sg_mem {r : ℝ} (hr : 0 ≤ r) : sg r ∈ En r := by
  have cg := gc_smooth.continuous
  have c : IsClosed (En r) :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (f := fun s => gc ((r ^ 2) ^ 2) * gc ((s ^ 2) ^ 2)) (g := fun s => r * (s - r))
        (by fun_prop) (by fun_prop))
  refine c.csInf_mem ⟨r + 1, En_of_ge hr (by linarith) ?_⟩ ⟨r, fun s hs => hs.1⟩
  have : 1 ≤ ((r + 1) ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
  linarith [ro_le]

lemma sg_le {r s : ℝ} (hs : s ∈ En r) : sg r ≤ s := csInf_le ⟨r, fun s hs => hs.1⟩ hs

lemma sg_ge {r : ℝ} (hr : 0 ≤ r) : r ≤ sg r := (sg_mem hr).1

lemma sg_eq {r : ℝ} (hr : 0 ≤ r) :
    gc ((r ^ 2) ^ 2) * gc ((sg r ^ 2) ^ 2) = r * (sg r - r) := by
  refine le_antisymm (sg_mem hr).2 ?_
  rcases (sg_ge hr).eq_or_lt with h | h
  · rw [← h, sub_self, mul_zero]; exact mul_nonneg (gc_nonneg _) (gc_nonneg _)
  · have cg := gc_smooth.continuous
    have k : ∀ᶠ s in 𝓝[<] (sg r), r * (s - r) ≤ gc ((r ^ 2) ^ 2) * gc ((s ^ 2) ^ 2) := by
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      by_contra hc
      exact absurd (sg_le ⟨hs.1.le, (not_le.1 hc).le⟩) (not_le.2 hs.2)
    refine le_of_tendsto_of_tendsto (f := fun s => r * (s - r))
      (g := fun s => gc ((r ^ 2) ^ 2) * gc ((s ^ 2) ^ 2)) ?_ ?_ k
    · exact (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
    · exact (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds

lemma sg_id {r : ℝ} (hr : 0 ≤ r) (h : ro ≤ (r ^ 2) ^ 2) : sg r = r :=
  le_antisymm (sg_le (En_of_ge hr le_rfl h)) (sg_ge hr)

lemma sg_lt {r : ℝ} (hr : 0 ≤ r) (h : (r ^ 2) ^ 2 < 2 * ro) : (sg r ^ 2) ^ 2 < 2 * ro := by
  have rp := ro_pos
  have h0 := hr.trans (sg_ge hr)
  by_cases h1 : ro ≤ (r ^ 2) ^ 2
  · rwa [sg_id hr h1]
  · by_contra hc
    have h2 := sg_eq hr
    rw [gc_zero (show ro ≤ (sg r ^ 2) ^ 2 by linarith), mul_zero] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · -- `r = 0`: compare with the fourth root of `ro`
      have s0 : (√(√ro) ^ 2) ^ 2 = ro := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt rp.le]
      have h4 := sg_le (En_of_ge hr (by rw [h3]; exact Real.sqrt_nonneg _) s0.ge)
      have h5 : (sg r ^ 2) ^ 2 ≤ (√(√ro) ^ 2) ^ 2 := by gcongr
      rw [s0] at h5; linarith
    · rw [sub_eq_zero.1 h3] at hc; exact hc h

lemma sg_zero : ro ≤ (sg 0 ^ 2) ^ 2 := by
  have e := sg_eq le_rfl
  rw [zero_mul, show ((0 : ℝ) ^ 2) ^ 2 = 0 by norm_num, gc_one (by linarith [ro_pos]), one_mul] at e
  exact gc_zero_iff.1 e

lemma sg_uniq {r s : ℝ} (hr : 0 < r) (h : r ≤ s)
    (e : gc ((r ^ 2) ^ 2) * gc ((s ^ 2) ^ 2) = r * (s - r)) : s = sg r := by
  refine le_antisymm ?_ (sg_le ⟨h, e.le⟩)
  by_contra hc
  push Not at hc
  have h0 := hr.le.trans (sg_ge hr.le)
  have a := sg_eq hr.le
  have b := mul_lt_mul_of_pos_left (sub_lt_sub_right hc r) hr
  have c := mul_le_mul_of_nonneg_left (gc_anti (show (sg r ^ 2) ^ 2 ≤ (s ^ 2) ^ 2 by gcongr))
    (gc_nonneg ((r ^ 2) ^ 2))
  linarith

lemma sg_cont : ContinuousOn sg (Ici 0) := by
  intro r hr
  have hr : 0 ≤ r := hr
  have cg := gc_smooth.continuous
  refine tendsto_order.2 ⟨fun s hs => ?_, fun s hs => ?_⟩
  · by_cases h : s < r
    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h), self_mem_nhdsWithin] with t ht ht0
      exact lt_of_lt_of_le ht (sg_ge ht0)
    · have h1 : s ∉ En r := fun h' => absurd (sg_le h') (not_le.2 hs)
      have h2 : r * (s - r) < gc ((r ^ 2) ^ 2) * gc ((s ^ 2) ^ 2) := by
        by_contra hc; exact h1 ⟨not_lt.1 h, not_lt.1 hc⟩
      have h3 : ∀ᶠ t in 𝓝 r, t * (s - t) < gc ((t ^ 2) ^ 2) * gc ((s ^ 2) ^ 2) :=
        ContinuousAt.eventually_lt (f := fun t => t * (s - t))
          (g := fun t => gc ((t ^ 2) ^ 2) * gc ((s ^ 2) ^ 2)) (by fun_prop) (by fun_prop) h2
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with t ht ht0
      by_contra hc
      exact absurd (En_up ht0 (sg_mem ht0) (not_lt.1 hc)).2 (not_le.2 ht)
  · obtain ⟨s', h1, h2⟩ := exists_between hs
    have h3 : ∀ᶠ t in 𝓝[Ici 0] r, s' ∈ En t := by
      have hrs : r < s' := (sg_ge hr).trans_lt h1
      have h00 := hr.trans (sg_ge hr)
      rcases hr.eq_or_lt with h0 | h0
      · subst h0
        have e1 : gc ((s' ^ 2) ^ 2) = 0 :=
          gc_zero (sg_zero.trans (by gcongr))
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hrs), self_mem_nhdsWithin] with t ht ht0
        refine ⟨le_of_lt ht, ?_⟩
        rw [e1, mul_zero]; exact mul_nonneg ht0 (sub_nonneg.2 (le_of_lt ht))
      · have h4 : gc ((r ^ 2) ^ 2) * gc ((s' ^ 2) ^ 2) < r * (s' - r) := by
          have a := sg_eq hr
          have b := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 r) h0
          have c := mul_le_mul_of_nonneg_left
            (gc_anti (show (sg r ^ 2) ^ 2 ≤ (s' ^ 2) ^ 2 by gcongr)) (gc_nonneg ((r ^ 2) ^ 2))
          linarith
        have h5 := ContinuousAt.eventually_lt (f := fun t => gc ((t ^ 2) ^ 2) * gc ((s' ^ 2) ^ 2))
          (g := fun t => t * (s' - t)) (x₀ := r) (by fun_prop) (by fun_prop) h4
        filter_upwards [nhdsWithin_le_nhds h5, nhdsWithin_le_nhds (gt_mem_nhds hrs)] with t a b
        exact ⟨le_of_lt b, a.le⟩
    filter_upwards [h3] with t ht using (sg_le ht).trans_lt h2

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874

lemma bd {a : ℂ} (h : Complex.normSq a ^ 2 < 2 * ro) : ‖a ^ 2‖ < del ^ 6 := by
  have h1 : ‖a ^ 2‖ ^ 2 < (del ^ 6) ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq]; unfold ro at h; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by have := del_pos; positivity) h1

lemma bd' {a : ℂ} (h : ‖a ^ 2‖ < del ^ 6) : Complex.normSq a ^ 2 < 2 * ro := by
  have h1 : ‖a ^ 2‖ ^ 2 < (del ^ 6) ^ 2 := by gcongr
  rw [norm_pow, ← Complex.normSq_eq_norm_sq] at h1; unfold ro; linarith

open Classical in
/-- the point of `D1` with coordinate `a` near the root `w`. -/
noncomputable def nA (w a : ℂ) : D1.C :=
  if h : P w = 0 ∧ ‖a ^ 2‖ < del ^ 6 then ⟨io 4 (gw w (a ^ 2), a * sq (gw w (a ^ 2))), Or.inl ⟨_, by
    show (a * sq (gw w (a ^ 2))) ^ 2 = gw w (a ^ 2) * P (gw w (a ^ 2))
    rw [mul_pow, sq_sq, (gw_spec h.1 h.2).1]; ring, rfl⟩⟩
  else Classical.arbitrary _

open Classical in
/-- the point of `D2` with coordinate `b` near the root `w`. -/
noncomputable def nB (w b : ℂ) : D2.C :=
  if h : P w = 0 ∧ ‖b ^ 2‖ < del ^ 6 then ⟨io 3 (gw w (b ^ 2), b), Or.inl ⟨_, by
    show b ^ 2 = P (gw w (b ^ 2))
    rw [(gw_spec h.1 h.2).1], rfl⟩⟩
  else Classical.arbitrary _

variable {w a b : ℂ}

lemma nA_val (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) :
    (nA w a).1 = io 4 (gw w (a ^ 2), a * sq (gw w (a ^ 2))) := by
  unfold nA; rw [dif_pos ⟨hw, ha⟩]
lemma nB_val (hw : P w = 0) (hb : ‖b ^ 2‖ < del ^ 6) : (nB w b).1 = io 3 (gw w (b ^ 2), b) := by
  unfold nB; rw [dif_pos ⟨hw, hb⟩]

lemma nA_xc (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) : D1.xc (nA w a) = gw w (a ^ 2) := by
  show (ps 4 (nA w a).1).1 = _; rw [nA_val hw ha, ps_io]
lemma nA_vc (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) :
    D1.vc (nA w a) = a * sq (gw w (a ^ 2)) := by
  show (ps 4 (nA w a).1).2 = _; rw [nA_val hw ha, ps_io]
lemma nB_xc (hw : P w = 0) (hb : ‖b ^ 2‖ < del ^ 6) : D2.xc (nB w b) = gw w (b ^ 2) := by
  show (ps 3 (nB w b).1).1 = _; rw [nB_val hw hb, ps_io]
lemma nB_vc (hw : P w = 0) (hb : ‖b ^ 2‖ < del ^ 6) : D2.vc (nB w b) = b := by
  show (ps 3 (nB w b).1).2 = _; rw [nB_val hw hb, ps_io]

lemma gw_slit (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) : gw w (a ^ 2) ∈ Complex.slitPlane :=
  (del_nice hw (gw_spec hw ha).2 (gw_spec hw ha).2).1

lemma nA_cont (hw : P w = 0) : ContinuousOn (nA w) {a | ‖a ^ 2‖ < del ^ 6} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun a => io 4 (gw w (a ^ 2), a * sq (gw w (a ^ 2)))) ?_
    (fun a ha => nA_val hw ha)
  intro a ha
  have c1 : ContinuousAt (fun a : ℂ => gw w (a ^ 2)) a :=
    ContinuousAt.comp (g := gw w) (f := fun a : ℂ => a ^ 2) (gw_cont hw ha) (by fun_prop)
  have c2 : ContinuousAt (fun a : ℂ => sq (gw w (a ^ 2))) a :=
    ContinuousAt.comp (g := sq) (f := fun a : ℂ => gw w (a ^ 2))
      (sq_diffAt (gw_slit hw ha)).continuousAt c1
  exact (ContinuousAt.comp (g := io 4) (f := fun a : ℂ => (gw w (a ^ 2), a * sq (gw w (a ^ 2))))
    (cont_io 4).continuousAt (c1.prodMk (continuousAt_id.mul c2))).continuousWithinAt

lemma nB_cont (hw : P w = 0) : ContinuousOn (nB w) {a | ‖a ^ 2‖ < del ^ 6} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun a => io 3 (gw w (a ^ 2), a)) ?_
    (fun a ha => nB_val hw ha)
  intro a ha
  have c1 : ContinuousAt (fun a : ℂ => gw w (a ^ 2)) a :=
    ContinuousAt.comp (g := gw w) (f := fun a : ℂ => a ^ 2) (gw_cont hw ha) (by fun_prop)
  exact (ContinuousAt.comp (g := io 3) (f := fun a : ℂ => (gw w (a ^ 2), a))
    (cont_io 3).continuousAt (c1.prodMk continuousAt_id)).continuousWithinAt

lemma nn_hot (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) (hb : ‖b ^ 2‖ < del ^ 6) :
    HotP (nA w a, nB w b) := by
  have h1 := gw_spec hw ha
  have h2 := gw_spec hw hb
  have hd := del_le
  refine ⟨?_, ?_, ?_⟩
  · show (nA w a).1.1 ≠ 1; rw [nA_val hw ha]; exact io_ne _ _
  · show (nB w b).1.1 ≠ 1; rw [nB_val hw hb]; exact io_ne _ _
  · show Hot (D1.xc (nA w a)) (D2.xc (nB w b))
    rw [nA_xc hw ha, nB_xc hw hb]
    refine ⟨?_, ?_, ?_⟩
    · calc ‖gw w (a ^ 2) - gw w (b ^ 2)‖ = ‖(gw w (a ^ 2) - w) - (gw w (b ^ 2) - w)‖ := by
            congr 1; ring
        _ ≤ ‖gw w (a ^ 2) - w‖ + ‖gw w (b ^ 2) - w‖ := norm_sub_le _ _
        _ < 1 / 25 := by linarith [h1.2, h2.2]
    · rw [h1.1, map_pow]; exact bd' ha
    · rw [h2.1, map_pow]; exact bd' hb

lemma nn_SS (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) (hb : ‖b ^ 2‖ < del ^ 6) :
    (nA w a, nB w b) ∈ SS ↔ (b + conj a) * (a * (b - conj a) -
      ((gc (Complex.normSq a ^ 2) * gc (Complex.normSq b ^ 2) : ℝ) : ℂ)) = 0 := by
  rw [SS_hot (nn_hot hw ha hb)]
  have e : D1.vc (nA w a) / sq (D1.xc (nA w a)) = a := by
    rw [nA_vc hw ha, nA_xc hw ha]
    exact mul_div_cancel_right₀ _ (sq_ne (Complex.slitPlane_ne_zero (gw_slit hw ha)))
  show (D2.vc (nB w b) + _) * (_ * (D2.vc (nB w b) - _) - ((_ * gc (Complex.normSq (D2.vc (nB w b)) ^ 2) : ℝ) : ℂ)) = 0 ↔ _
  rw [nB_vc hw hb]
  show (b + conj (D1.vc (nA w a) / sq (D1.xc (nA w a)))) * _ = 0 ↔ _
  simp only [e]

/-- every point of the smoothing region has these coordinates. -/
lemma hot_nn {p : Srf D1 D2} (h : HotP p) : ∃ w a b, P w = 0 ∧ ‖a ^ 2‖ < del ^ 6 ∧
    ‖b ^ 2‖ < del ^ 6 ∧ p = (nA w a, nB w b) ∧ ‖D1.xc p.1 - w‖ < del ∧ ‖D2.xc p.2 - w‖ < del ∧
    D1.vc p.1 = a * sq (D1.xc p.1) ∧ D2.vc p.2 = b := by
  obtain ⟨h1, h2, hh⟩ := h
  obtain ⟨w, hw, k1⟩ := near_root hh.2.1
  obtain ⟨w', hw', k2⟩ := near_root hh.2.2
  have hd := del_le
  have : w = w' := by
    apply P_sep hw hw'
    calc ‖w - w'‖ = ‖(D1.xc p.1 - D2.xc p.2) - (D1.xc p.1 - w) + (D2.xc p.2 - w')‖ := by
          congr 1; ring
      _ ≤ ‖D1.xc p.1 - D2.xc p.2‖ + ‖D1.xc p.1 - w‖ + ‖D2.xc p.2 - w'‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < 9 / 100 := by linarith [hh.1]
  subst this
  have x0 := Complex.slitPlane_ne_zero hh.nice.1
  have s0 := sq_ne x0
  have v1 : D1.vc p.1 ^ 2 = D1.xc p.1 * P (D1.xc p.1) := (D1.pt p.1 h1).1
  have v2 : D2.vc p.2 ^ 2 = P (D2.xc p.2) := (D2.pt p.2 h2).1
  have a2 : (D1.vc p.1 / sq (D1.xc p.1)) ^ 2 = P (D1.xc p.1) := by
    rw [div_pow, sq_sq, v1]; field_simp
  have ha : ‖(D1.vc p.1 / sq (D1.xc p.1)) ^ 2‖ < del ^ 6 := by
    apply bd; rw [← map_pow, a2]; exact hh.2.1
  have hb : ‖D2.vc p.2 ^ 2‖ < del ^ 6 := by
    apply bd; rw [← map_pow, v2]; exact hh.2.2
  have va : D1.vc p.1 = D1.vc p.1 / sq (D1.xc p.1) * sq (D1.xc p.1) := by field_simp
  refine ⟨w, D1.vc p.1 / sq (D1.xc p.1), D2.vc p.2, hw, ha, hb, ?_, k1, k2, va, rfl⟩
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show p.1.1 = (nA w _).1
    rw [nA_val hw ha, a2, gw_eq hw (by rw [← a2]; exact ha) k1, ← va]
    exact (D1.pt p.1 h1).2.symm
  · show p.2.1 = (nB w _).1
    rw [nB_val hw hb, v2, gw_eq hw (by rw [← v2]; exact hb) k2]
    exact (D2.pt p.2 h2).2.symm

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874
open scoped ContDiff Manifold

/-- the converse of `SS_cold`. -/
lemma SS_of_cold {p : Srf D1 D2} (h : ¬ HotP p)
    (hp : (p.1.1.1 ≠ 1 ∧ p.2.1.1 ≠ 1 ∧ D2.xc p.2 = conj (D1.xc p.1)) ∨
      (p.1.1.1 = 1 ∧ p.2.1.1 = 1) ∨ (p.1.1.1 ≠ 1 ∧ P (D1.xc p.1) = 0)) : p ∈ SS := by
  have hc := isCh_chartAt D1 p.1
  have hd := isCh_chartAt D2 p.2
  have s1 := mem_chart_source ℂ p.1
  have s2 := mem_chart_source ℂ p.2
  show sSc (chartAt ℂ p.1) (chartAt ℂ p.2) ![chartAt ℂ p.1 p.1, chartAt ℂ p.2 p.2] = 0
  set c := chartAt ℂ p.1
  set d := chartAt ℂ p.2
  set z : Plane := ![c p.1, d p.2] with hzz
  have X1 : D1.X c (z 0) = D1.xc p.1 := congrArg D1.xc (c.left_inv s1)
  have V1 : D1.V c (z 0) = D1.vc p.1 := congrArg D1.vc (c.left_inv s1)
  have X2 : D2.X d (z 1) = D2.xc p.2 := congrArg D2.xc (d.left_inv s2)
  have e1 : c.symm (z 0) = p.1 := c.left_inv s1
  have e2 : d.symm (z 1) = p.2 := d.left_inv s2
  have t0 : z 0 ∈ c.target := c.map_source s1
  have t1 : z 1 ∈ d.target := d.map_source s2
  have hnh : ¬ (z 0 ∈ D1.U c ∧ z 1 ∈ D2.U d ∧ Hot (D1.X c (z 0)) (D2.X d (z 1))) := by
    rintro ⟨h1, h2, h3⟩
    rw [X1, X2] at h3
    refine h ⟨?_, ?_, h3⟩
    · have := h1.2; rwa [mem_preimage, e1] at this
    · have := h2.2; rwa [mem_preimage, e2] at this
  have hev := ((hot_or_cold t0 t1 hc hd).resolve_left hnh).self_of_nhds
  unfold sSc
  rw [phc_cold hev, mul_zero, add_zero]
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ssc_fin (by rw [e1]; exact h1) (by rw [e2]; exact h2), X1, X2, h3, sub_self, mul_zero,
      zero_mul]
  · have k1 : (c.symm (z 0)).1.1 = 1 := by rw [e1]; exact h1
    have k2 : (d.symm (z 1)).1.1 = 1 := by rw [e2]; exact h2
    have z1 : D1.swap.X (D1.sw c) (z 0) = 0 := inf_zero k1
    have z2 : D2.swap.X (D2.sw d) (z 1) = 0 := inf_zero k2
    rw [ssc_inf hc hd t0 t1 (by rw [k1]; norm_num) (by rw [k2]; norm_num), z1, z2]
    simp
  · have k1 : (c.symm (z 0)).1.1 ≠ 1 := by rw [e1]; exact h1
    have eq1 : D1.vc p.1 ^ 2 = D1.xc p.1 * P (D1.xc p.1) := (D1.pt p.1 h1).1
    unfold ssc al1 al0
    rw [glue_fin k1, glue_fin k1, X1, V1, (Mf_zero eq1).2 h2]
    ring

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874

/-- the map `(u, Y) ↦ (conj u ^ 2, conj Y)`, also at infinity. -/
noncomputable def cj0 (a : D3.C) : Amb :=
  if a.1.1 = 1 then fl (io 3 (conj (D3.zc a) ^ 2, conj (D3.wc a)))
  else io 3 (conj (D3.xc a) ^ 2, conj (D3.vc a))

lemma cj0_fin {a : D3.C} (h : a.1.1 ≠ 1) : cj0 a = io 3 (conj (D3.xc a) ^ 2, conj (D3.vc a)) :=
  if_neg h

lemma cj0_inf {a : D3.C} (h : a.1.1 ≠ -1) :
    cj0 a = fl (io 3 (conj (D3.zc a) ^ 2, conj (D3.wc a))) := by
  by_cases h1 : a.1.1 = 1
  · exact if_pos h1
  · rw [cj0_fin h1]
    obtain ⟨hx, ez, ew⟩ := D3.overlap a h1 h
    have hn : D3.n = 6 := rfl
    have hx' : conj (D3.xc a) ≠ 0 := by simpa using hx
    have := io_flip 3 (conj (D3.xc a) ^ 2) (conj (D3.vc a)) (pow_ne_zero 2 hx')
    rw [← this, ez, ew, hn, map_inv₀, map_div₀, map_pow, inv_pow, ← pow_mul]


lemma cj0_mem (a : D3.C) : cj0 a ∈ D2.C := by
  by_cases h : a.1.1 = 1
  · have h' : (D3.flH a).1.1 ≠ 1 := by show -a.1.1 ≠ 1; rw [h]; norm_num
    have e : D3.wc a ^ 2 = P (D3.zc a ^ 2) := (D3.swap.pt (D3.flH a) h').1
    refine Or.inr ⟨(conj (D3.zc a) ^ 2, conj (D3.wc a)), ?_, (if_pos h).symm⟩
    show conj (D3.wc a) ^ 2 = P (conj (D3.zc a) ^ 2)
    rw [← map_pow, ← map_pow, P_conj, e]
  · have e : D3.vc a ^ 2 = P (D3.xc a ^ 2) := (D3.pt a h).1
    refine Or.inl ⟨(conj (D3.xc a) ^ 2, conj (D3.vc a)), ?_, (if_neg h).symm⟩
    show conj (D3.vc a) ^ 2 = P (conj (D3.xc a) ^ 2)
    rw [← map_pow, ← map_pow, P_conj, e]

lemma cj0_cont : Continuous cj0 := by
  rw [continuous_iff_continuousAt]
  intro a
  have cc := Complex.continuous_conj
  have o1 : IsOpen {a : D3.C | a.1.1 ≠ 1} := isOpen_ne_fun (by fun_prop) continuous_const
  have o2 : IsOpen {a : D3.C | a.1.1 ≠ -1} := isOpen_ne_fun (by fun_prop) continuous_const
  by_cases h : a.1.1 = 1
  · have h2 : a.1.1 ≠ -1 := by rw [h]; norm_num
    have c : ContinuousOn (fun a : D3.C => ps D3.n (fl a.1)) {a | a.1.1 ≠ -1} :=
      (cont_ps D3.n).comp (cont_fl.comp continuous_subtype_val).continuousOn
        (fun a ha h => ha (by have h' : -a.1.1 = 1 := h; linarith))
    have c' := c.continuousAt (o2.mem_nhds h2)
    have g : Continuous fun p : ℂ × ℂ => fl (io 3 (conj p.1 ^ 2, conj p.2)) :=
      (cont_fl.comp (cont_io 3)).comp (((cc.comp continuous_fst).pow 2).prodMk (cc.comp continuous_snd))
    have k : ContinuousAt (fun a : D3.C => fl (io 3 (conj (D3.zc a) ^ 2, conj (D3.wc a)))) a :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => fl (io 3 (conj p.1 ^ 2, conj p.2)))
        (f := fun a : D3.C => ps D3.n (fl a.1)) g.continuousAt c'
    refine k.congr ?_
    filter_upwards [o2.mem_nhds h2] with b hb using (cj0_inf hb).symm
  · have c : ContinuousOn (fun a : D3.C => ps D3.n a.1) {a | a.1.1 ≠ 1} :=
      (cont_ps D3.n).comp continuous_subtype_val.continuousOn (fun a ha => ha)
    have c' := c.continuousAt (o1.mem_nhds h)
    have g : Continuous fun p : ℂ × ℂ => io 3 (conj p.1 ^ 2, conj p.2) :=
      (cont_io 3).comp (((cc.comp continuous_fst).pow 2).prodMk (cc.comp continuous_snd))
    have k : ContinuousAt (fun a : D3.C => io 3 (conj (D3.xc a) ^ 2, conj (D3.vc a))) a :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => io 3 (conj p.1 ^ 2, conj p.2))
        (f := fun a : D3.C => ps D3.n a.1) g.continuousAt c'
    refine k.congr ?_
    filter_upwards [o1.mem_nhds h] with b hb using (cj0_fin hb).symm

/-- the sheet `x' = conj x`, parametrised by the double cover `D3` of `D1`. -/
noncomputable def phi (a : D3.C) : Srf D1 D2 := (kap a, ⟨cj0 a, cj0_mem a⟩)

lemma phi_cont : Continuous phi := kap_cont.prodMk (cj0_cont.subtype_mk _)

lemma phi_fin {a : D3.C} (h : a.1.1 ≠ 1) : (phi a).1.1.1 ≠ 1 ∧ (phi a).2.1.1 ≠ 1 ∧
    D1.xc (phi a).1 = D3.xc a ^ 2 ∧ D1.vc (phi a).1 = D3.xc a * D3.vc a ∧
    D2.xc (phi a).2 = conj (D3.xc a) ^ 2 ∧ D2.vc (phi a).2 = conj (D3.vc a) := by
  obtain ⟨h1, h2, h3⟩ := kap_fin h
  have e : (phi a).2.1 = io 3 (conj (D3.xc a) ^ 2, conj (D3.vc a)) := cj0_fin h
  refine ⟨h1, by rw [e]; exact io_ne _ _, h2, h3, ?_, ?_⟩
  · show (ps 3 (phi a).2.1).1 = _; rw [e, ps_io]
  · show (ps 3 (phi a).2.1).2 = _; rw [e, ps_io]

lemma phi_inf {a : D3.C} (h : a.1.1 = 1) : (phi a).1.1.1 = 1 ∧ (phi a).2.1.1 = 1 := by
  refine ⟨kap_inf h, ?_⟩
  have e : (phi a).2.1 = fl (io 3 (conj (D3.zc a) ^ 2, conj (D3.wc a))) := if_pos h
  rw [e, inf_zero h]; simp [fl, io]

/-- a point of `D3` with given affine coordinates. -/
noncomputable def mk3 (u Y : ℂ) (h : Y ^ 2 = P (u ^ 2)) : D3.C := ⟨io 6 (u, Y), Or.inl ⟨(u, Y), h, rfl⟩⟩

lemma mk3_spec {u Y : ℂ} (h : Y ^ 2 = P (u ^ 2)) : (mk3 u Y h).1.1 ≠ 1 ∧ D3.xc (mk3 u Y h) = u ∧
    D3.vc (mk3 u Y h) = Y := by
  refine ⟨io_ne _ _, ?_, ?_⟩
  · show (ps 6 (io 6 (u, Y))).1 = _; rw [ps_io]
  · show (ps 6 (io 6 (u, Y))).2 = _; rw [ps_io]

/-- recognising a finite point of the sheet. -/
lemma eq_phi {p : Srf D1 D2} (h1 : p.1.1.1 ≠ 1) (h2 : p.2.1.1 ≠ 1) {u Y : ℂ}
    (h : Y ^ 2 = P (u ^ 2)) (e1 : D1.xc p.1 = u ^ 2) (e2 : D1.vc p.1 = u * Y)
    (e3 : D2.xc p.2 = conj u ^ 2) (e4 : D2.vc p.2 = conj Y) : phi (mk3 u Y h) = p := by
  obtain ⟨k0, k1, k2⟩ := mk3_spec h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show kap0 _ = p.1.1
    rw [kap0_fin k0, k1, k2, ← (D1.pt p.1 h1).2, e1, e2]; rfl
  · show cj0 _ = p.2.1
    rw [cj0_fin k0, k1, k2, ← (D2.pt p.2 h2).2, e3, e4]; rfl

/-- the points at infinity lie on the sheet. -/
lemma eq_phi_inf {p : Srf D1 D2} (h1 : p.1.1.1 = 1) (h2 : p.2.1.1 = 1) :
    ∃ q : D3.C, q.1.1 = 1 ∧ phi q = p := by
  have hb := D2_inf (a := p.2) (by rw [h2]; norm_num)
  have ha := D1.swap.pt (D1.flH p.1) (by show -p.1.1.1 ≠ 1; rw [h1]; norm_num)
  have ha1 : D1.wc p.1 ^ 2 = D1.zc p.1 * P (D1.zc p.1) := ha.1
  have ha2 : p.1.1 = fl (io 4 (D1.zc p.1, D1.wc p.1)) := by
    rw [← fl_fl p.1.1]; exact congrArg fl ha.2.symm
  rw [inf_zero h2, P_zero] at hb
  rw [inf_zero h1, zero_mul] at ha1
  rw [inf_zero h1, pow_eq_zero_iff two_ne_zero |>.1 ha1] at ha2
  have hq : conj (D2.wc p.2) ^ 2 = P ((0 : ℂ) ^ 2) := by
    rw [zero_pow two_ne_zero, P_zero, ← map_pow, hb.1, map_one]
  let q : D3.C := ⟨fl (io 6 (0, conj (D2.wc p.2))), Or.inr ⟨(0, conj (D2.wc p.2)), hq, rfl⟩⟩
  have q1 : q.1.1 = 1 := by show (fl (io 6 (0, conj (D2.wc p.2)))).1 = 1; simp [fl, io]
  have q2 : D3.zc q = 0 := inf_zero q1
  have q3 : D3.wc q = conj (D2.wc p.2) := by
    show (ps 6 (fl (fl (io 6 (0, conj (D2.wc p.2)))))).2 = _; rw [fl_fl, ps_io]
  refine ⟨q, q1, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · show kap0 q = p.1.1
    rw [show kap0 q = _ from if_pos q1, q2, ha2]; simp
  · show cj0 q = p.2.1
    rw [show cj0 q = _ from if_pos q1, q2, q3, hb.2, Complex.conj_conj]; simp

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874

variable {w a b : ℂ}

lemma nsq (a : ℂ) : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a

lemma norm_rot {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

lemma conj_rot (r t : ℝ) : conj ((r : ℂ) * Complex.exp (t * Complex.I)) =
    r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

/-- the neck: `a = r e^{it}`, `b = sg r e^{-it}`. -/
noncomputable def nk (w : ℂ) (r t : ℝ) : Srf D1 D2 :=
  (nA w (r * Complex.exp (t * Complex.I)), nB w (sg r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)))

/-- base point of the neck at the root `w`. -/
noncomputable def mm (w : ℂ) : Srf D1 D2 := (nA w 0, nB w (sg 0))

lemma nk_bd {r : ℝ} (hr : 0 ≤ r) (h : (r ^ 2) ^ 2 < 2 * ro) (t : ℝ) :
    ‖((r : ℂ) * Complex.exp (t * Complex.I)) ^ 2‖ < del ^ 6 ∧
    ‖((sg r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) ^ 2‖ < del ^ 6 := by
  refine ⟨bd ?_, bd ?_⟩
  · rw [nsq, norm_rot hr]; exact h
  · rw [nsq, norm_rot (hr.trans (sg_ge hr))]; exact sg_lt hr h

lemma nk_SS (hw : P w = 0) {r : ℝ} (hr : 0 ≤ r) (h : (r ^ 2) ^ 2 < 2 * ro) (t : ℝ) :
    nk w r t ∈ SS := by
  have hb := nk_bd hr h t
  unfold nk
  rw [nn_SS hw hb.1 hb.2, nsq, nsq, norm_rot hr, norm_rot (hr.trans (sg_ge hr)), sg_eq hr, conj_rot]
  have e : Complex.exp (t * Complex.I) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  refine mul_eq_zero_of_right _ ?_
  generalize Complex.exp (t * Complex.I) = E at *
  generalize Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = E' at *
  push_cast
  linear_combination ((r : ℂ) * (sg r - r)) * e

lemma nk_joined (hw : P w = 0) {r : ℝ} (hr : 0 ≤ r) (h : (r ^ 2) ^ 2 < 2 * ro) (t : ℝ) :
    JoinedIn SS (mm w) (nk w r t) := by
  have k : ∀ s ∈ unitInterval, 0 ≤ s * r ∧ ((s * r) ^ 2) ^ 2 < 2 * ro := fun s hs => by
    have h0 := mul_nonneg hs.1 hr
    have h1 : s * r ≤ r := mul_le_of_le_one_left hr hs.2
    exact ⟨h0, lt_of_le_of_lt (by gcongr) h⟩
  refine JoinedIn.ofLine (f := fun s : ℝ => nk w (s * r) (s * t)) ?_ ?_ ?_ ?_
  · unfold nk
    refine ContinuousOn.prodMk ?_ ?_
    · refine (nA_cont hw).comp (f := fun s : ℝ => ((s * r : ℝ) : ℂ) *
        Complex.exp (((s * t : ℝ) : ℂ) * Complex.I)) (by fun_prop) fun s hs => ?_
      exact (nk_bd (k s hs).1 (k s hs).2 _).1
    · refine (nB_cont hw).comp (f := fun s : ℝ => ((sg (s * r) : ℝ) : ℂ) *
        Complex.exp (((-(s * t) : ℝ) : ℂ) * Complex.I)) ?_
        fun s hs => (nk_bd (k s hs).1 (k s hs).2 _).2
      have c1 : ContinuousOn (fun s : ℝ => sg (s * r)) unitInterval :=
        sg_cont.comp (f := fun s => s * r) (by fun_prop) fun s hs => (k s hs).1
      exact (Complex.continuous_ofReal.comp_continuousOn c1).mul (by fun_prop)
  · simp [nk, mm]
  · simp only [one_mul]
  · rintro _ ⟨s, hs, rfl⟩; exact nk_SS hw (k s hs).1 (k s hs).2 _

lemma mm_SS (hw : P w = 0) : mm w ∈ SS :=
  (nk_joined hw le_rfl (by have := ro_pos; norm_num; exact this) 0).source_mem

/-- the points of the perturbed sheet with `a ≠ 0` lie on the neck. -/
lemma neck_pt (hw : P w = 0) (ha : ‖a ^ 2‖ < del ^ 6) (a0 : a ≠ 0)
    (h : a * (b - conj a) = ((gc (Complex.normSq a ^ 2) * gc (Complex.normSq b ^ 2) : ℝ) : ℂ)) :
    JoinedIn SS (mm w) (nA w a, nB w b) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖a‖ := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ norm_pos_iff.2 a0
  obtain ⟨g, hg⟩ : ∃ g, g = gc (Complex.normSq a ^ 2) * gc (Complex.normSq b ^ 2) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := hg ▸ mul_nonneg (gc_nonneg _) (gc_nonneg _)
  rw [← hg] at h
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have e1 : a * conj a = (r : ℂ) ^ 2 := by rw [Complex.mul_conj, nsq, ← hr]; push_cast; rfl
  have ea : (r : ℂ) * Complex.exp ((Complex.arg a : ℝ) * Complex.I) = a := by
    rw [hr]; exact Complex.norm_mul_exp_arg_mul_I a
  have ca : conj a = r * Complex.exp (((-Complex.arg a : ℝ) : ℂ) * Complex.I) := by
    rw [← conj_rot, ea]
  have hb : b = ((r + g / r : ℝ) : ℂ) * Complex.exp (((-Complex.arg a : ℝ) : ℂ) * Complex.I) := by
    have hE : Complex.exp (((-Complex.arg a : ℝ) : ℂ) * Complex.I) = conj a / r := by
      rw [ca]; field_simp
    rw [hE]
    apply mul_left_cancel₀ a0
    have : a * b = g + (r : ℂ) ^ 2 := by rw [← h, ← e1]; ring
    rw [this, show a * (((r + g / r : ℝ) : ℂ) * (conj a / r)) =
      ((r + g / r : ℝ) : ℂ) * (a * conj a) / r by ring, e1]
    push_cast; field_simp; ring
  have gr : 0 ≤ g / r := div_nonneg g0 r0.le
  have nb : ‖b‖ = r + g / r := by rw [hb]; exact norm_rot (by linarith) _
  have hs : ‖b‖ = sg r := by
    refine sg_uniq r0 (by linarith) ?_
    rw [nsq, nsq, ← hr] at hg
    rw [← hg, nb]; field_simp; ring
  rw [← nb, hs] at hb
  have := nk_joined hw r0.le (by have := bd' ha; rwa [nsq, ← hr] at this) (Complex.arg a)
  unfold nk at this
  rwa [ea, ← hb] at this

lemma z0 : ‖(0 : ℂ) ^ 2‖ < del ^ 6 := by
  have := del_pos
  rw [zero_pow two_ne_zero, norm_zero]; positivity

lemma ring_joined (hw : P w = 0) (hb : ‖b ^ 2‖ < del ^ 6) (h : ro ≤ Complex.normSq b ^ 2) :
    JoinedIn SS (mm w) (nA w 0, nB w b) := by
  have h1 : sg 0 ≤ ‖b‖ := sg_le (En_of_ge le_rfl (norm_nonneg b) (by rw [← nsq]; exact h))
  have h0 : 0 ≤ sg 0 := sg_ge le_rfl
  have k : ∀ s ∈ unitInterval, sg 0 ≤ sg 0 + s * (‖b‖ - sg 0) ∧ sg 0 + s * (‖b‖ - sg 0) ≤ ‖b‖ :=
    fun s hs => ⟨by linarith [mul_nonneg hs.1 (sub_nonneg.2 h1)],
      by linarith [mul_le_of_le_one_left (sub_nonneg.2 h1) hs.2]⟩
  have k2 : ∀ s ∈ unitInterval, ‖(((sg 0 + s * (‖b‖ - sg 0) : ℝ) : ℂ) *
      Complex.exp (((s * Complex.arg b : ℝ) : ℂ) * Complex.I)) ^ 2‖ < del ^ 6 := fun s hs => by
    have n0 := h0.trans (k s hs).1
    refine lt_of_le_of_lt ?_ hb
    rw [norm_pow, norm_pow, norm_rot n0]
    exact pow_le_pow_left₀ n0 (k s hs).2 2
  refine JoinedIn.ofLine (f := fun s : ℝ => (nA w 0, nB w (((sg 0 + s * (‖b‖ - sg 0) : ℝ) : ℂ) *
      Complex.exp (((s * Complex.arg b : ℝ) : ℂ) * Complex.I)))) ?_ ?_ ?_ ?_
  · refine continuousOn_const.prodMk ((nB_cont hw).comp (f := fun s : ℝ =>
      ((sg 0 + s * (‖b‖ - sg 0) : ℝ) : ℂ) * Complex.exp (((s * Complex.arg b : ℝ) : ℂ) * Complex.I))
      (by fun_prop) k2)
  · simp [mm]
  · have : (((sg 0 + 1 * (‖b‖ - sg 0) : ℝ) : ℂ) *
      Complex.exp (((1 * Complex.arg b : ℝ) : ℂ) * Complex.I)) = b := by
      rw [one_mul, one_mul, add_sub_cancel]; exact Complex.norm_mul_exp_arg_mul_I b
    simp only [this]
  · rintro _ ⟨s, hs, rfl⟩
    have n0 := h0.trans (k s hs).1
    show (nA w 0, nB w _) ∈ SS
    rw [nn_SS hw z0 (k2 s hs)]
    have g0 : gc (Complex.normSq (((sg 0 + s * (‖b‖ - sg 0) : ℝ) : ℂ) *
        Complex.exp (((s * Complex.arg b : ℝ) : ℂ) * Complex.I)) ^ 2) = 0 := by
      apply gc_zero
      rw [nsq, norm_rot n0]
      exact sg_zero.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ h0 (k s hs).1 2) 2)
    rw [g0]; simp

lemma nA_zero (hw : P w = 0) : D1.xc (nA w 0) = w ∧ (nA w 0).1.1 ≠ 1 := by
  refine ⟨?_, (nn_hot hw z0 z0).1⟩
  rw [nA_xc hw z0, zero_pow two_ne_zero, ← hw]
  refine gw_eq hw (by rw [hw, norm_zero]; have := del_pos; positivity) ?_
  rw [sub_self, norm_zero]; exact del_pos

/-- the fibre over the root `w`, outside the smoothing region. -/
lemma fibre_joined (hw : P w = 0) (B : D2.C) (h : ¬ HotP (nA w 0, B)) :
    JoinedIn SS (mm w) (nA w 0, B) := by
  classical
  obtain ⟨x0, x1⟩ := nA_zero hw
  let g : D2.C → Srf D1 D2 := fun B => if HotP (nA w 0, B) then mm w else (nA w 0, B)
  have ci : Continuous fun B : D2.C => ((nA w 0, B) : Srf D1 D2) := by fun_prop
  haveI : LocallyPathConnectedSpace D2.C := ChartedSpace.locallyPathConnectedSpace ℂ D2.C
  have hc : ∀ B, HotP (nA w 0, B) → ColdP (nA w 0, B) → JoinedIn SS (mm w) (nA w 0, B) := by
    intro B h1 h2
    obtain ⟨w', a, b, hw', ha, hb, e, k1, k2, va, vb⟩ := hot_nn h1
    have : w' = w := by
      change ‖D1.xc (nA w 0) - w'‖ < del at k1
      rw [x0, norm_sub_rev] at k1
      exact P_sep hw' hw (by linarith [del_le])
    subst this
    have e2 : B = nB w' b := congrArg Prod.snd e
    have v2 : D2.vc B ^ 2 = P (D2.xc B) := (D2.pt B h1.2.1).1
    change D2.vc B = b at vb
    have k3 : ro ≤ Complex.normSq b ^ 2 := by
      rw [← vb, ← map_pow, v2]
      rcases h2 with k | k | k | k | k
      · exact absurd k h1.1
      · exact absurd k h1.2.1
      · change ro ≤ Complex.normSq (P (D1.xc (nA w' 0))) at k
        rw [x0, hw, map_zero] at k; exact absurd ro_pos (not_lt.2 k)
      · exact k
      · exact absurd h1.2.2.1 (not_lt.2 k.le)
    rw [e2]; exact ring_joined hw hb k3
  have loc : ∀ B, ∀ᶠ B' in 𝓝 B, JoinedIn SS (g B) (g B') := by
    intro B
    rcases hotP_or (nA w 0, B) with h1 | h1
    · filter_upwards [ci.continuousAt.eventually (hotP_open h1)] with B' h2
      simp only [g, if_pos h1, if_pos h2]; exact JoinedIn.refl (mm_SS hw)
    · have h2 := ci.continuousAt.eventually h1
      have mem : ∀ᶠ B' in 𝓝 B, ((nA w 0, B') : Srf D1 D2) ∈ SS := by
        filter_upwards [h2] with B' h3
        by_cases h4 : HotP (nA w 0, B')
        · exact (hc B' h4 h3).target_mem
        · refine SS_of_cold h4 (Or.inr (Or.inr ⟨x1, ?_⟩))
          show P (D1.xc (nA w 0)) = 0; rw [x0]; exact hw
      have key : ∀ᶠ B' in 𝓝 B, JoinedIn SS (nA w 0, B') (g B') := by
        filter_upwards [h2, mem] with B' h3 h5
        by_cases h4 : HotP (nA w 0, B')
        · simp only [g, if_pos h4]; exact (hc B' h4 h3).symm
        · simp only [g, if_neg h4]; exact JoinedIn.refl h5
      have k0 := key.self_of_nhds
      filter_upwards [key, joined_near ci mem] with B' k1 k2 using k0.symm.trans (k2.trans k1)
  have := joined_of_local g loc (nB w 0) B
  have h0 : HotP (nA w 0, nB w 0) := nn_hot hw z0 z0
  simp only [g, if_pos h0, if_neg h] at this
  exact this

end D100874

namespace D100874
open Set Filter Topology ComplexConjugate OMA.S_mo_100874

variable {w a b : ℂ}

open Classical in
/-- the root next to `x`. -/
noncomputable def rt (x : ℂ) : ℂ := if h : ∃ w, P w = 0 ∧ ‖x - w‖ < del then h.choose else 0

lemma rt_eq {x : ℂ} (hw : P w = 0) (h : ‖x - w‖ < del) : rt x = w := by
  have h' : ∃ w, P w = 0 ∧ ‖x - w‖ < del := ⟨w, hw, h⟩
  have s := h'.choose_spec
  have hd := del_le
  unfold rt; rw [dif_pos h']
  refine P_sep s.1 hw ?_
  calc ‖h'.choose - w‖ = ‖(x - w) - (x - h'.choose)‖ := by congr 1; ring
    _ ≤ ‖x - w‖ + ‖x - h'.choose‖ := norm_sub_le _ _
    _ < 9 / 100 := by linarith [s.2]

lemma hot_ne {q : D3.C} (h : HotP (phi q)) : q.1.1 ≠ 1 := fun h' => h.1 (phi_inf h').1

lemma eps_cont {q : D3.C} (h : HotP (phi q)) : ContinuousAt eps q := by
  have h1 := hot_ne h
  have sl := h.2.2.nice.1
  rw [(phi_fin h1).2.2.1] at sl
  have x0 : D3.xc q ≠ 0 := by intro h0; rw [h0] at sl; simp at sl
  have cx := (D3.cont_xc h1).pow 2
  exact Complex.continuous_re.continuousAt.comp
    (((sq_diffAt sl).continuousAt.comp (f := fun b : D3.C => D3.xc b ^ 2) cx).div
      (D3.cont_xc h1) x0)

/-- the sheet in the coordinates of the smoothing region: `b = ± conj a`. -/
lemma phi_hot {q : D3.C} (h : HotP (phi q)) : ∃ w a, P w = 0 ∧ ‖a ^ 2‖ < del ^ 6 ∧
    ‖D3.xc q ^ 2 - w‖ < del ∧ ((0 < eps q ∧ phi q = (nA w a, nB w (conj a))) ∨
      (eps q < 0 ∧ phi q = (nA w a, nB w (-conj a)))) := by
  obtain ⟨-, -, f1, f2, f3, f4⟩ := phi_fin (hot_ne h)
  obtain ⟨w, a, b, hw, ha, hb, e, k1, k2, va, vb⟩ := hot_nn h
  have sl := h.2.2.nice.1
  rw [f1] at sl k1 va
  rw [f2] at va
  rw [f4] at vb
  have x0 : D3.xc q ≠ 0 := by intro h0; rw [h0] at sl; simp at sl
  refine ⟨w, a, hw, ha, k1, ?_⟩
  rcases eps_or x0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    have : D3.vc q = a := mul_left_cancel₀ x0 (by rw [va, e1]; ring)
    refine ⟨by rw [e2]; norm_num, ?_⟩
    rw [e, ← vb, this]
  · right
    have : D3.vc q = -a := mul_left_cancel₀ x0 (by rw [va, e1]; ring)
    refine ⟨by rw [e2]; norm_num, ?_⟩
    rw [e, ← vb, this, map_neg]

lemma ncj (h : ‖a ^ 2‖ < del ^ 6) : ‖(conj a) ^ 2‖ < del ^ 6 := by
  rwa [← map_pow, RCLike.norm_conj]

lemma phi_neg {q : D3.C} (h : HotP (phi q)) (he : eps q < 0) : phi q ∈ SS := by
  obtain ⟨w, a, hw, ha, -, ⟨h1, -⟩ | ⟨-, e⟩⟩ := phi_hot h
  · exact absurd he (not_lt.2 h1.le)
  · rw [e, nn_SS hw ha (by rw [neg_sq]; exact ncj ha), neg_add_cancel, zero_mul]

lemma phi_cold {q : D3.C} (h : HotP (phi q)) (he : 0 < eps q) (hc : ColdP (phi q)) :
    JoinedIn SS (mm (rt (D3.xc q ^ 2))) (phi q) := by
  obtain ⟨w, a, hw, ha, k, ⟨-, e⟩ | ⟨h1, -⟩⟩ := phi_hot h
  swap
  · exact absurd he (not_lt.2 h1.le)
  have k3 : ro ≤ Complex.normSq a ^ 2 := by
    rcases hc with k | k | k | k | k
    · exact absurd k h.1
    · exact absurd k h.2.1
    · rw [e] at k
      change ro ≤ Complex.normSq (P (D1.xc (nA w a))) at k
      rwa [nA_xc hw ha, (gw_spec hw ha).1, map_pow] at k
    · rw [e] at k
      change ro ≤ Complex.normSq (P (D2.xc (nB w (conj a)))) at k
      rwa [nB_xc hw (ncj ha), (gw_spec hw (ncj ha)).1, map_pow, Complex.normSq_conj] at k
    · exact absurd h.2.2.1 (not_lt.2 k.le)
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow two_ne_zero] at k3
    exact absurd ro_pos (not_lt.2 k3)
  rw [rt_eq hw k, e]
  refine neck_pt hw ha a0 ?_
  rw [gc_zero k3]; simp

open Classical in
/-- `D3 → SS`, up to paths: the sheet, with the neck replaced by its base point. -/
noncomputable def fS (q : D3.C) : Srf D1 D2 :=
  if HotP (phi q) ∧ 0 < eps q then mm (rt (D3.xc q ^ 2)) else phi q

lemma ff_near (q : D3.C) : ∀ᶠ q' in 𝓝 q, JoinedIn SS (fS q) (fS q') := by
  haveI : LocallyPathConnectedSpace D3.C := ChartedSpace.locallyPathConnectedSpace ℂ D3.C
  have cp := phi_cont.continuousAt (x := q)
  by_cases hN : HotP (phi q) ∧ 0 < eps q
  · obtain ⟨w, a, hw, ha, k, -⟩ := phi_hot hN.1
    have cx := ((D3.cont_xc (hot_ne hN.1)).pow 2).sub (continuousAt_const (y := w))
    filter_upwards [cp.eventually (hotP_open hN.1),
      (eps_cont hN.1).eventually_const_lt hN.2, cx.norm.eventually_lt_const k] with q' h1 h2 h3
    unfold fS
    have h3' : ‖D3.xc q' ^ 2 - w‖ < del := h3
    rw [if_pos hN, if_pos ⟨h1, h2⟩, rt_eq hw k, rt_eq hw h3']
    exact JoinedIn.refl (mm_SS hw)
  · have key : ∀ᶠ q' in 𝓝 q, JoinedIn SS (phi q') (fS q') := by
      rcases hotP_or (phi q) with h | h
      · have e0 : eps q < 0 := by
          obtain ⟨w, a, -, -, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := phi_hot h
          · exact absurd ⟨h, h1⟩ hN
          · exact h1
        filter_upwards [cp.eventually (hotP_open h), (eps_cont h).eventually_lt_const e0]
          with q' h1 h2
        unfold fS
        rw [if_neg fun h' => absurd h2 (not_lt.2 h'.2.le)]
        exact JoinedIn.refl (phi_neg h1 h2)
      · filter_upwards [cp.eventually h] with q' h1
        unfold fS
        split_ifs with h2
        · exact (phi_cold h2.1 h2.2 h1).symm
        · refine JoinedIn.refl ?_
          by_cases h3 : HotP (phi q')
          · obtain ⟨w, a, -, -, -, ⟨h4, -⟩ | ⟨h4, -⟩⟩ := phi_hot h3
            · exact absurd ⟨h3, h4⟩ h2
            · exact phi_neg h3 h4
          · by_cases h4 : q'.1.1 = 1
            · exact SS_of_cold h3 (Or.inr (Or.inl (phi_inf h4)))
            · obtain ⟨f1, f2, f3, -, f5, -⟩ := phi_fin h4
              exact SS_of_cold h3 (Or.inl ⟨f1, f2, by rw [f5, f3, map_pow]⟩)
    have k0 := key.self_of_nhds
    filter_upwards [key, joined_near phi_cont (key.mono fun _ h => h.source_mem)] with q' k1 k2
    exact k0.symm.trans (k2.trans k1)

lemma ff_root (hw : P w = 0) : ∃ q, fS q = mm w := by
  obtain ⟨r, hr, r1, r2⟩ := P_real hw
  have w0 : w ≠ 0 := by
    rw [← hr]; have : r ≠ 0 := by linarith
    exact_mod_cast this
  have cw : conj w = w := by rw [← hr, Complex.conj_ofReal]
  have h : (0 : ℂ) ^ 2 = P (sq w ^ 2) := by rw [sq_sq, hw]; norm_num
  obtain ⟨k0, k1, k2⟩ := mk3_spec h
  obtain ⟨f1, f2, f3, -, f5, -⟩ := phi_fin k0
  have rp := ro_pos
  have hh : HotP (phi (mk3 (sq w) 0 h)) := by
    refine ⟨f1, f2, ?_⟩
    rw [f3, f5, k1, ← map_pow, sq_sq, cw]
    refine ⟨by rw [sub_self, norm_zero]; norm_num, ?_, ?_⟩ <;> rw [hw, map_zero] <;> linarith
  have he : 0 < eps (mk3 (sq w) 0 h) := by
    unfold eps; rw [k1, sq_sq, div_self (sq_ne w0)]; norm_num
  refine ⟨mk3 (sq w) 0 h, ?_⟩
  unfold fS
  rw [if_pos ⟨hh, he⟩, k1, sq_sq, rt_eq hw (by rw [sub_self, norm_zero]; exact del_pos)]

lemma ff_reach {p : Srf D1 D2} (hp : p ∈ SS) : ∃ q, JoinedIn SS (fS q) p := by
  by_cases h : HotP p
  · obtain ⟨w, a, b, hw, ha, hb, e, k1, k2, va, vb⟩ := hot_nn h
    have x0 := Complex.slitPlane_ne_zero h.2.2.nice.1
    have Px : P (D1.xc p.1) = a ^ 2 := by
      rw [e]; show P (D1.xc (nA w a)) = _; rw [nA_xc hw ha]; exact (gw_spec hw ha).1
    have hs : (nA w a, nB w b) ∈ SS := e ▸ hp
    rw [nn_SS hw ha hb] at hs
    rcases mul_eq_zero.1 hs with h1 | h1
    · -- the unperturbed sheet
      have hq : (-a) ^ 2 = P ((-sq (D1.xc p.1)) ^ 2) := by rw [neg_sq, neg_sq, sq_sq, Px]
      have hb' : b = -conj a := eq_neg_of_add_eq_zero_left h1
      have ex : D2.xc p.2 = conj (D1.xc p.1) := by
        obtain ⟨r, hr, -, -⟩ := P_real hw
        have cw : conj w = w := by rw [← hr, Complex.conj_ofReal]
        refine near_uniq hw k2 ?_ ?_
        · rw [← cw, ← map_sub, RCLike.norm_conj]; exact k1
        · have v2 : D2.vc p.2 ^ 2 = P (D2.xc p.2) := (D2.pt p.2 h.2.1).1
          rw [P_conj, Px, ← v2, vb, hb', neg_sq, map_pow]
      have e5 := eq_phi h.1 h.2.1 hq (by rw [neg_sq, sq_sq]) (by rw [va]; ring)
        (by rw [← map_pow, neg_sq, sq_sq, ex]) (by rw [vb, hb', map_neg])
      refine ⟨mk3 _ _ hq, ?_⟩
      have ne : ¬ (0 < eps (mk3 _ _ hq)) := by
        unfold eps
        rw [(mk3_spec hq).2.1, neg_sq, sq_sq, div_neg, div_self (sq_ne x0)]; norm_num
      unfold fS
      rw [if_neg fun h' => ne h'.2, e5]
      exact JoinedIn.refl hp
    · obtain ⟨q, hq⟩ := ff_root hw
      refine ⟨q, ?_⟩
      rw [hq, e]
      by_cases a0 : a = 0
      · subst a0
        rw [zero_mul, zero_sub, neg_eq_zero] at h1
        have h2 : gc (Complex.normSq (0 : ℂ) ^ 2) * gc (Complex.normSq b ^ 2) = 0 := by
          exact_mod_cast h1
        rw [map_zero, zero_pow two_ne_zero, gc_one (by linarith [ro_pos]), one_mul] at h2
        exact ring_joined hw hb (gc_zero_iff.1 h2)
      · exact neck_pt hw ha a0 (sub_eq_zero.1 h1)
  · -- away from the smoothing region
    have fin : ∀ q, phi q = p → JoinedIn SS (fS q) p := by
      intro q hq
      unfold fS
      rw [if_neg fun h' => h (hq ▸ h'.1), hq]
      exact JoinedIn.refl hp
    rcases SS_cold h hp with ⟨f1, f2, f3, f4⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
    · have v1 : D1.vc p.1 ^ 2 = D1.xc p.1 * P (D1.xc p.1) := (D1.pt p.1 f1).1
      have v2 : D2.vc p.2 ^ 2 = P (D2.xc p.2) := (D2.pt p.2 f2).1
      have Y2 : conj (D2.vc p.2) ^ 2 = P (D1.xc p.1) := by
        rw [← map_pow, v2, f3, P_conj, Complex.conj_conj]
      have Y0 : conj (D2.vc p.2) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at Y2; exact f4 Y2.symm
      have u2 : (D1.vc p.1 / conj (D2.vc p.2)) ^ 2 = D1.xc p.1 := by
        rw [div_pow, Y2, v1, mul_div_cancel_right₀ _ f4]
      have hq : conj (D2.vc p.2) ^ 2 = P ((D1.vc p.1 / conj (D2.vc p.2)) ^ 2) := by rw [u2, Y2]
      exact ⟨_, fin _ (eq_phi f1 f2 hq u2.symm (div_mul_cancel₀ _ Y0).symm
        (by rw [← map_pow, u2, f3]) (Complex.conj_conj _).symm)⟩
    · obtain ⟨q, -, hq⟩ := eq_phi_inf f1 f2
      exact ⟨q, fin q hq⟩
    · obtain ⟨q, hq⟩ := ff_root f2
      have v1 : D1.vc p.1 ^ 2 = D1.xc p.1 * P (D1.xc p.1) := (D1.pt p.1 f1).1
      rw [f2, mul_zero] at v1
      have v0 : D1.vc p.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 v1
      have e1 : p.1 = nA (D1.xc p.1) 0 := by
        apply Subtype.ext
        have g1 : gw (D1.xc p.1) (0 ^ 2) = D1.xc p.1 := (nA_xc f2 z0).symm.trans (nA_zero f2).1
        rw [nA_val f2 z0, g1, zero_mul]
        have := (D1.pt p.1 f1).2
        rw [v0] at this; exact this.symm
      have e2 : p = (nA (D1.xc p.1) 0, p.2) := Prod.ext e1 rfl
      refine ⟨q, ?_⟩
      have := fibre_joined f2 p.2 (by rw [← e2]; exact h)
      rw [← e2] at this
      rwa [hq]

theorem SS_pathConnected : IsPathConnected SS := by
  have hw : P (11 / 10) = 0 := by unfold P; norm_num
  obtain ⟨q0, h0⟩ := ff_root hw
  refine ⟨mm (11 / 10), mm_SS hw, fun {y} hy => ?_⟩
  obtain ⟨q, hq⟩ := ff_reach hy
  rw [← h0]
  exact (joined_of_local fS ff_near q0 q).trans hq

end D100874

/-- The statement is false. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100874.main) :=
  D100874.disproof_of_path D100874.SS_pathConnected

import OMAStatements.S_mo_119712
import Mathlib

section

open Complex OMA.S_mo_119712

lemma hc (i : Fin 4) (g : V) :
    HasFDerivAt (𝕜 := ℂ) (fun x : V => x i) (ContinuousLinearMap.proj i) g :=
  hasFDerivAt_apply i g

lemma dA (g v : V) : dlog cA g v = v 0 / g 0 := by
  unfold dlog cA; rw [(hc 0 g).fderiv]; rfl

lemma dC (g v : V) : dlog cC g v = v 2 / g 2 := by
  unfold dlog cC; rw [(hc 2 g).fderiv]; rfl

lemma quot (i j : Fin 4) (g u : V) (K : ℂ) (h : g j ≠ 0) :
    fderiv ℂ (fun x : V => x i / x j * K) g u = (u i * g j - g i * u j) / g j ^ 2 * K := by
  refine (DFunLike.congr_fun
    (((hc i g).mul ((hasDerivAt_inv h).comp_hasFDerivAt g (hc j g))).mul_const K).fderiv u).trans ?_
  simp
  field_simp
  ring

lemma th (x y : Matrix (Fin 2) (Fin 2) ℂ) (g u g' u' : V) (hx : x.det = 1)
    (hg : mat g' = x * mat g * y) (hu : mat u' = x * mat u * y) :
    theta g' u' = y.adjugate * theta g u * y := by
  have : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, x.adjugate * (x * M) = M := fun M => by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hx, one_smul, Matrix.one_mul]
  simp only [theta, hg, hu, Matrix.adjugate_mul_distrib, Matrix.mul_assoc, this]

/-- s-derivative -/
noncomputable def E1 (s : ℝ) : V := ![I * exp (s * I), 0, 0, -I * exp (-(s * I))]
/-- t-derivative -/
noncomputable def E2 (t : ℝ) : V := ![0, 0, I * exp (t * I), 0]

lemma he1 (s : ℝ) : HasDerivAt (fun r : ℝ => exp (r * I)) (I * exp (s * I)) s := by
  simpa [mul_comm] using ((ofRealCLM.hasDerivAt (x := s)).mul_const I).cexp

lemma he2 (s : ℝ) : HasDerivAt (fun r : ℝ => exp (-(r * I))) (-I * exp (-(s * I))) s := by
  simpa [mul_comm] using ((ofRealCLM.hasDerivAt (x := s)).mul_const I).neg.cexp

lemma tt (s t : ℝ) :
    HasDerivAt (fun r => torus r t) (E1 s) s ∧ HasDerivAt (fun r => torus s r) (E2 t) t := by
  constructor <;> refine hasDerivAt_pi.2 fun i => ?_ <;> fin_cases i <;>
    try exact hasDerivAt_const _ _
  exacts [he1 s, he2 s, he1 t]

lemma sl (s t : ℝ) : IsSL (torus s t) := by
  simp [IsSL, mat, torus, ← exp_add]

lemma sy (s t : ℝ) : symb cA cC (torus s t) (E1 s) (E2 t) = -1 := by
  simp [symb, dA, dC, torus, E1, E2]

theorem OMA.solution : type_of% @OMA.S_mo_119712.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sl, ?_, ?_⟩
  · intro g hg
    contrapose! hg
    simp [IsSL, mat, hg]
  · intro f h k g hf hh _ f0 h0 _ v w
    refine ⟨?_, by unfold symb; ring, fun _ => ?_⟩
    · simp [symb, dlog, fderiv_fun_mul hf hh]
      field_simp
      ring
    · simp only [symb, dlog, fderiv_const_sub, neg_apply]
      ring
  · intro g hg h0 h2 v w
    simp [IsSL, mat] at hg
    simp only [betaA, betaC, symb, dA, dC]
    field_simp
    linear_combination (v 0 * w 2 - v 2 * w 0) * hg
  · intro g u v w hg hu hv hw
    simp [IsSL, mat] at hg
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [extd2, betaA, betaC, quot _ _ _ _ _ h] <;>
      simp [omega, theta, mat, Matrix.trace_fin_two]
    · have s : ∀ z, Tang g z → z 3 = (g 1 * z 2 + g 2 * z 1 - g 3 * z 0) / g 0 := fun z hz => by
        unfold Tang at hz; field_simp; linear_combination hz
      have e : g 3 = (1 + g 1 * g 2) / g 0 := by field_simp; linear_combination hg
      rw [s u hu, s v hv, s w hw, e]
      field_simp
      ring
    · have s : ∀ z, Tang g z → z 1 = (g 3 * z 0 + g 0 * z 3 - g 1 * z 2) / g 2 := fun z hz => by
        unfold Tang at hz; field_simp; linear_combination -hz
      have e : g 1 = (g 0 * g 3 - 1) / g 2 := by field_simp; linear_combination -hg
      rw [s u hu, s v hv, s w hw, e]
      field_simp
      ring
  · intro x y g u v w g' u' v' w' hx hy hg hu hv hw
    unfold omega
    rw [th x y g u g' u' hx hg hu, th x y g v g' v' hx hg hv, th x y g w g' w' hx hg hw]
    have h : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, y * (y.adjugate * M) = M := fun M => by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, hy, one_smul, Matrix.one_mul]
    have k : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
        (y.adjugate * P * y) * (y.adjugate * Q * y) = y.adjugate * (P * Q) * y := fun P Q => by
      simp only [Matrix.mul_assoc, h]
    rw [k, k, ← Matrix.sub_mul, ← Matrix.mul_sub, k, Matrix.trace_mul_comm, h]
  · intro g l h2 hl he v w
    have h0 : exp (l g) = g 0 := he.self_of_nhds
    have hn : g 0 ≠ 0 := h0 ▸ exp_ne_zero _
    have hd : ∀ u, fderiv ℝ l g u = u 0 / g 0 := fun u => by
      have a3 := DFunLike.congr_fun (hl.hasFDerivAt.cexp.unique
        (((hc 0 g).restrictScalars ℝ).congr_of_eventuallyEq he)) u
      simp [h0] at a3
      field_simp
      linear_combination a3
    have key : ∀ u z : V, fderiv ℝ (fun x : V => l x * (z 2 / x 2)) g u
        = u 0 / g 0 * (z 2 / g 2) - l g * z 2 * u 2 / g 2 ^ 2 := by
      intro u z
      refine (DFunLike.congr_fun (hl.hasFDerivAt.mul ((((hasDerivAt_inv h2).comp_hasFDerivAt g
        (hc 2 g)).const_mul (z 2)).restrictScalars ℝ)).fderiv u).trans ?_
      simp [hd]
      field_simp
      ring
    constructor
    · simp only [extd1, symb, dA, dC, key]
      ring
    · intro n
      have : dlog (fun x => cC x ^ n) g v = n * (v 2 / g 2) := by
        unfold dlog
        refine (congrArg (· / (g 2 ^ n)) (DFunLike.congr_fun ((hasDerivAt_zpow n (g 2)
          (Or.inl h2)).comp_hasFDerivAt g (hc 2 g)).fderiv v)).trans ?_
        have := zpow_ne_zero n h2
        simp [zpow_sub_one₀ h2]
        field_simp
      rw [this, dC]
      ring
  · simp only [(tt _ _).1.deriv, (tt _ _).2.deriv, sy]
    simp [mul_pow]
    ring
  · rintro ⟨A, hA, h⟩
    have ho : IsOpen {g : V | g 0 ≠ 0 ∧ g 2 ≠ 0} :=
      (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    have n0 : ∀ s t, torus s t 0 ≠ 0 := fun s t => exp_ne_zero _
    have n2 : ∀ s t, torus s t 2 ≠ 0 := fun s t => exp_ne_zero _
    have dfA : ∀ s t, DifferentiableAt ℝ A (torus s t) := fun s t =>
      (hA.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds ⟨n0 s t, n2 s t⟩)
    have dT : Differentiable ℝ (fun p : ℝ × ℝ => torus p.1 p.2) ∧ Differentiable ℝ E1 ∧
        Differentiable ℝ E2 := by
      refine ⟨?_, ?_, ?_⟩ <;> refine differentiable_pi.2 fun i => ?_ <;> fin_cases i <;>
        simp [torus, E1, E2] <;> fun_prop
    have dAT : Differentiable ℝ (fun p : ℝ × ℝ => A (torus p.1 p.2)) := fun p =>
      (dfA p.1 p.2).comp p (dT.1 p)
    let Q : ℝ × ℝ → ℂ := fun p => A (torus p.1 p.2) (E2 p.2)
    let P : ℝ × ℝ → ℂ := fun p => -(A (torus p.1 p.2) (E1 p.1))
    have dQ : Differentiable ℝ Q := dAT.clm_apply (dT.2.2.comp differentiable_snd)
    have dP : Differentiable ℝ P := (dAT.clm_apply (dT.2.1.comp differentiable_fst)).neg
    have key : ∀ p : ℝ × ℝ, fderiv ℝ Q p (1, 0) + fderiv ℝ P p (0, 1) = -1 := by
      rintro ⟨s, t⟩
      have dc : ∀ e : V, HasFDerivAt (fun x => A x e) (fderiv ℝ (fun x => A x e) (torus s t))
          (torus s t) := fun e =>
        ((dfA s t).clm_apply (differentiableAt_const e)).hasFDerivAt
      have q1 : HasDerivAt (fun r : ℝ => Q (r, t)) (fderiv ℝ Q (s, t) (1, 0)) s :=
        HasFDerivAt.comp_hasDerivAt (l := Q) (f := fun r : ℝ => (r, t)) s (dQ (s, t)).hasFDerivAt
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      have q2 : HasDerivAt (fun r : ℝ => Q (r, t))
          (fderiv ℝ (fun x => A x (E2 t)) (torus s t) (E1 s)) s :=
        HasFDerivAt.comp_hasDerivAt (l := fun x => A x (E2 t)) (f := fun r : ℝ => torus r t) s
          (dc _) (tt s t).1
      have r1 : HasDerivAt (fun r : ℝ => P (s, r)) (fderiv ℝ P (s, t) (0, 1)) t :=
        (dP (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
      have r2 : HasDerivAt (fun r : ℝ => P (s, r))
          (-(fderiv ℝ (fun x => A x (E1 s)) (torus s t) (E2 t))) t :=
        (HasFDerivAt.comp_hasDerivAt (l := fun x => A x (E1 s)) (f := fun r : ℝ => torus s r) t
          (dc _) (tt s t).2).neg
      have := h _ (sl s t) (n0 s t) (n2 s t) (E1 s) (E2 t)
        (by simp [Tang, torus, E1]; ring) (by simp [Tang, torus, E2])
      rw [sy] at this
      rw [q1.unique q2, r1.unique r2, ← this]
      unfold extd1
      ring
    have D := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt_off_countable _ _
      _ _ 0 0 (2 * Real.pi) (2 * Real.pi) ∅ Set.countable_empty
      dQ.continuous.continuousOn dP.continuous.continuousOn
      (fun p _ => (dQ p).hasFDerivAt) (fun p _ => (dP p).hasFDerivAt)
      (by
        simp only [key]
        exact continuousOn_const.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
    simp only [key, Q, P] at D
    simp [torus, exp_neg, Real.pi_ne_zero] at D

end

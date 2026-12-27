import OMAStatements.S_oh_clifford_torus_area_minimization_cp2

-- Credit: @bigdegenenergy
namespace OMA.R_oh_clifford_torus_area_minimization_cp2_R1

open OMA.S_oh_clifford_torus_area_minimization_cp2

/-- For independently phase-invariant Hamiltonians, the time-one map on the
Clifford parametrization is a single diagonal unitary rotation. -/
def H1 : Prop :=
  ∀ (H : ℝ × C3 → ℝ) (Φ : ℝ → C3 → C3),
    IsCP2Hamiltonian H → IsHamFlow H Φ →
    (∀ (t : ℝ) (z d : C3), (∀ j, Complex.normSq (d j) = 1) →
      H (t, fun j => d j * z j) = H (t, z)) →
    ∃ d : C3, (∀ j, Complex.normSq (d j) = 1) ∧
      ∀ (θ : ℝ × ℝ) j, Φ 1 (cliffordParam θ) j = d j * cliffordParam θ j

/-- The area and rigidity problem for Hamiltonians without independent phase invariance. -/
def H2 : Prop :=
  ∀ (H : ℝ × C3 → ℝ) (Φ : ℝ → C3 → C3),
    IsCP2Hamiltonian H → IsHamFlow H Φ →
    (¬ ∀ (t : ℝ) (z d : C3), (∀ j, Complex.normSq (d j) = 1) →
      H (t, fun j => d j * z j) = H (t, z)) →
    let f := fun θ : ℝ × ℝ => Φ 1 (cliffordParam θ)
    fsArea cliffordParam ≤ fsArea f ∧
      (fsArea f = fsArea cliffordParam ↔ IsPU3Image f)

section

private theorem phase_star {a : ℂ} (ha : Complex.normSq a = 1) : star a * a = 1 := by
  change (starRingEnd ℂ) a * a = 1
  rw [← Complex.normSq_eq_conj_mul_self, ha, Complex.ofReal_one]

private theorem phase_inner (d : C3) (hd : ∀ j, Complex.normSq (d j) = 1) (u v : C3) :
    hInner (fun j => d j * u j) (fun j => d j * v j) = hInner u v := by
  unfold hInner
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul, mul_assoc, ← mul_assoc (star (d j)), phase_star (hd j), one_mul]

private theorem phase_proj (d : C3) (hd : ∀ j, Complex.normSq (d j) = 1) (u v : C3) :
    horizProj (fun j => d j * u j) (fun j => d j * v j) =
      fun j => d j * horizProj u v j := by
  funext j
  simp only [horizProj, phase_inner d hd]
  ring

private theorem phase_deriv (d : C3) (g : ℝ → C3) (x : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun s j => d j * g s j) x = fun j => d j * deriv g x j := by
  have h := (hasDerivAt_pi.mp hg.hasDerivAt)
  exact (hasDerivAt_pi.mpr fun j => (h j).const_mul (d j)).deriv

private theorem phase_area (d : C3) (hd : ∀ j, Complex.normSq (d j) = 1) :
    fsArea (fun θ j => d j * cliffordParam θ j) = fsArea cliffordParam := by
  have hleft (a b : ℝ) : DifferentiableAt ℝ (fun s => cliffordParam (s, b)) a := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [cliffordParam] <;> fun_prop
  have hright (a b : ℝ) : DifferentiableAt ℝ (fun s => cliffordParam (a, s)) b := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [cliffordParam] <;> fun_prop
  have he (θ : ℝ × ℝ) : areaElement (fun θ j => d j * cliffordParam θ j) θ =
      areaElement cliffordParam θ := by
    simp only [areaElement, phase_deriv d _ _ (hleft θ.1 θ.2),
      phase_deriv d _ _ (hright θ.1 θ.2), phase_proj d hd, rInner, phase_inner d hd]
  simp only [fsArea, he]

private theorem phase_image (d : C3) (hd : ∀ j, Complex.normSq (d j) = 1) :
    IsPU3Image (fun θ j => d j * cliffordParam θ j) := by
  classical
  have hs (z : C3) : OnS5 (fun j => d j * z j) ↔ OnS5 z := by
    simp only [OnS5, rInner, phase_inner d hd]
  have hm (z : C3) : (Matrix.diagonal d).mulVec z = fun j => d j * z j := by
    funext j
    exact Matrix.mulVec_diagonal d z j
  refine ⟨Matrix.diagonal d, ?_, ?_⟩
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have h : (fun j => star (d j) * d j) = fun _ => (1 : ℂ) := funext fun j => phase_star (hd j)
    change Matrix.diagonal (fun j => star (d j) * d j) = 1
    rw [h, Matrix.diagonal_one]
  · simp only [hm]
    ext w
    constructor
    · rintro ⟨hw, θ, α, hθ⟩
      let z : C3 := fun j => star (d j) * w j
      have hz : (fun j => d j * z j) = w := by
        funext j
        change d j * (star (d j) * w j) = w j
        rw [← mul_assoc, mul_comm (d j) (star (d j)), phase_star (hd j), one_mul]
      refine ⟨z, ⟨(hs z).mp (hz.symm ▸ hw), θ, α, ?_⟩, hz⟩
      funext j
      have hj := congrFun hθ j
      dsimp [z] at *
      calc
        cliffordParam θ j = star (d j) * (d j * cliffordParam θ j) := by
          rw [← mul_assoc, phase_star (hd j), one_mul]
        _ = Complex.exp (Complex.I * (α : ℂ)) * (star (d j) * w j) := by
          rw [hj]
          ring
    · rintro ⟨z, ⟨hz, θ, α, hθ⟩, rfl⟩
      refine ⟨(hs z).mpr hz, θ, α, ?_⟩
      funext j
      change d j * cliffordParam θ j = Complex.exp (Complex.I * (α : ℂ)) * (d j * z j)
      rw [congrFun hθ j]
      ring

private theorem sphere_ne_zero {z : C3} (hz : OnS5 z) : z ≠ 0 := by
  rintro rfl
  simp [OnS5, rInner, hInner] at hz

private theorem ham_diff {H : ℝ × C3 → ℝ} (hH : IsCP2Hamiltonian H)
    (t : ℝ) {z : C3} (hz : OnS5 z) : DifferentiableAt ℝ (fun w => H (t, w)) z := by
  have ho : IsOpen {p : ℝ × C3 | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hh := hH.1.contDiffAt (ho.mem_nhds (show (t, z) ∈ {p : ℝ × C3 | p.2 ≠ 0} from
    sphere_ne_zero hz))
  have hp : DifferentiableAt ℝ (fun w : C3 => (t, w)) z := by fun_prop
  exact (hh.differentiableAt (by simp)).comp z hp

private theorem grad_pair (H : ℝ × C3 → ℝ) (t : ℝ) (z : C3) (j : Fin 3) (a : ℂ) :
    fderiv ℝ (fun w => H (t, w)) z (Pi.single j a) = (star a * gradC3 H t z j).re := by
  have hv : (Pi.single j a : C3) = a.re • (Pi.single j (1 : ℂ) : C3) +
      a.im • (Pi.single j Complex.I : C3) := by
    funext k
    by_cases h : k = j
    · subst k
      simpa [Algebra.smul_def] using (Complex.re_add_im a).symm
    · simp [Pi.single_eq_of_ne h]
  rw [hv, map_add, map_smul, map_smul]
  simp [gradC3, Complex.mul_re, Complex.mul_im]

section
variable {H : ℝ × C3 → ℝ} (hH : IsCP2Hamiltonian H)
variable (ht : ∀ (t : ℝ) (z d : C3), (∀ j, Complex.normSq (d j) = 1) →
      H (t, fun j => d j * z j) = H (t, z))

include hH ht in
private theorem phase_field (t : ℝ) (z : C3) (hz : OnS5 z) (d : C3)
    (hd : ∀ j, Complex.normSq (d j) = 1) (j : Fin 3) :
    hamVecField H t (fun k => d k * z k) j = d j * hamVecField H t z j := by
  let L : C3 →L[ℝ] C3 := ContinuousLinearMap.pi (fun k => d k • ContinuousLinearMap.proj k)
  have hL (v : C3) (k : Fin 3) : L v k = d k * v k := rfl
  have hs : OnS5 (L z) := by
    change (hInner (fun k => d k * z k) (fun k => d k * z k)).re = 1
    rw [phase_inner d hd]
    exact hz
  have hcomp : (fun w => H (t, L w)) = fun w => H (t, w) := funext fun w => ht t w d hd
  have hchain := ((ham_diff hH t hs).hasFDerivAt.comp z L.hasFDerivAt)
  change HasFDerivAt (fun w => H (t, L w)) ((fderiv ℝ (fun w => H (t, w)) (L z)).comp L) z at hchain
  rw [hcomp] at hchain
  have ha (a : ℂ) : (star (d j * a) * gradC3 H t (L z) j).re =
      (star a * gradC3 H t z j).re := by
    have h := congrArg (fun f : C3 →L[ℝ] ℝ => f (Pi.single j a)) hchain.fderiv.symm
    change fderiv ℝ (fun w => H (t, w)) (L z) (L (Pi.single j a)) =
      fderiv ℝ (fun w => H (t, w)) z (Pi.single j a) at h
    have hl : L (Pi.single j a) = Pi.single j (d j * a) := by
      funext k
      by_cases hk : k = j
      · subst k; simp [hL]
      · simp [hL, Pi.single_eq_of_ne hk]
    rw [hl, grad_pair, grad_pair] at h
    exact h
  have hgrad : star (d j) * gradC3 H t (L z) j = gradC3 H t z j := by
    apply Complex.ext
    · simpa using ha 1
    · simpa [star_mul, mul_assoc, Complex.mul_re] using ha Complex.I
  have hgrad' : gradC3 H t (L z) j = d j * gradC3 H t z j := by
    rw [← hgrad, ← mul_assoc, mul_comm (d j) (star (d j)), phase_star (hd j), one_mul]
  change -Complex.I * gradC3 H t (L z) j = d j * (-Complex.I * gradC3 H t z j)
  rw [hgrad']
  ring

include hH ht in
private theorem phase_tangent (t : ℝ) (z : C3) (hz : OnS5 z) (j : Fin 3) :
    (hamVecField H t z j).re * (z j).re + (hamVecField H t z j).im * (z j).im = 0 := by
  let p : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
  have hp : HasDerivAt p Complex.I 0 := by
    have hi : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I 0 := by
      simpa using Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)) |>.const_mul Complex.I
    have h := ((Complex.hasDerivAt_exp (0 : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      hi (by simp)
    simpa [p, Function.comp_def, Complex.exp_zero, ContinuousLinearMap.smulRight_apply] using h
  let c : ℝ → C3 := fun s k => if k = j then p s * z k else z k
  have hc0 : c 0 = z := by funext k; simp [c, p]
  have hc : HasDerivAt c (Pi.single j (Complex.I * z j)) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk : k = j
    · subst k; simpa [c] using hp.mul_const (z j)
    · simpa [c, hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (0 : ℝ) (z k)
  have hconst : (fun s => H (t, c s)) = fun _ : ℝ => H (t, z) := by
    funext s
    let d : C3 := fun k => if k = j then p s else 1
    have hd (k : Fin 3) : Complex.normSq (d k) = 1 := by
      by_cases hk : k = j <;>
        simp [d, hk, p, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
    have he : c s = fun k => d k * z k := by
      funext k
      by_cases hk : k = j <;> simp [c, d, hk]
    rw [he]
    exact ht t z d hd
  have hder := (ham_diff hH t hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  change HasDerivAt (fun s => H (t, c s)) (fderiv ℝ (fun w => H (t, w)) z (Pi.single j (Complex.I * z j))) 0 at hder
  rw [hconst] at hder
  have he := hder.unique (hasDerivAt_const (0 : ℝ) (H (t, z)))
  rw [grad_pair] at he
  simpa [hamVecField, star_mul, Complex.mul_re, Complex.mul_im, add_comm, mul_comm, sub_eq_add_neg] using he

include hH ht in
private theorem phase_preserve {Φ : ℝ → C3 → C3} (hΦ : IsHamFlow H Φ)
    (z : C3) (hz : OnS5 z) (j : Fin 3) (t : ℝ) :
    Complex.normSq (Φ t z j) = Complex.normSq (z j) := by
  have hder (s : ℝ) : HasDerivAt (fun u => Complex.normSq (Φ u z j)) 0 s := by
    have h := hasDerivAt_pi.mp (hΦ.2.2 s z hz) j
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
    have hsum := (hr.mul hr).add (hi.mul hi)
    have he := phase_tangent hH ht s (Φ s z) (hΦ.2.1 s z hz) j
    change HasDerivAt (fun u => Complex.normSq (Φ u z j)) _ s at hsum
    have hzero : Complex.reCLM (hamVecField H s (Φ s z) j) * (Φ s z j).re +
        (Φ s z j).re * Complex.reCLM (hamVecField H s (Φ s z) j) +
        (Complex.imCLM (hamVecField H s (Φ s z) j) * (Φ s z j).im +
         (Φ s z j).im * Complex.imCLM (hamVecField H s (Φ s z) j)) = 0 := by
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      linarith only [he]
    rw [← hzero]
    exact hsum
  have he := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simpa only [hΦ.1 z hz] using he
end

private theorem clifford_norm (θ : ℝ × ℝ) (j : Fin 3) :
    Complex.normSq (cliffordParam θ j) = 1 / 3 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;>
    simp [cliffordParam, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_I_mul_ofReal, abs_of_nonneg (Real.sqrt_nonneg 3), h]

private theorem clifford_sphere (θ : ℝ × ℝ) : OnS5 (cliffordParam θ) := by
  unfold OnS5 rInner hInner
  simp_rw [show ∀ a : ℂ, star a * a = (Complex.normSq a : ℂ) from
    fun a => Complex.normSq_eq_conj_mul_self.symm, clifford_norm]
  norm_num [Fin.sum_univ_three, Complex.add_re]

theorem toric_case : H1 := by
  intro H Φ hH hΦ ht
  let q := cliffordParam (0, 0)
  have hq : OnS5 q := clifford_sphere _
  have hn (θ : ℝ × ℝ) (s : ℝ) (j : Fin 3) :
      Complex.normSq (Φ s (cliffordParam θ) j) = 1 / 3 :=
    (phase_preserve hH ht hΦ _ (clifford_sphere θ) j s).trans (clifford_norm θ j)
  have hnz (s : ℝ) (j : Fin 3) : Φ s q j ≠ 0 := by
    intro he
    have hh := hn (0, 0) s j
    change Φ s q j = 0 at he
    change Complex.normSq (Φ s q j) = _ at hh
    simp [he] at hh
  let d : C3 := fun j => Φ 1 q j / q j
  refine ⟨d, ?_, ?_⟩
  · intro j
    change Complex.normSq (Φ 1 q j / q j) = 1
    rw [Complex.normSq_div, hn (0, 0) 1 j, clifford_norm (0, 0)]
    norm_num
  · intro θ j
    let p := cliffordParam θ
    have hps : OnS5 p := clifford_sphere θ
    -- Conservation of the coordinate moduli makes this quotient a phase.
    -- Equivariance of the vector field then makes its time derivative zero.
    let D (s : ℝ) : C3 := fun k => Φ s p k / Φ s q k
    have hg (s : ℝ) : ∀ k, Complex.normSq (D s k) = 1 := by
      intro k
      dsimp [D, p, q]
      rw [Complex.normSq_div, hn, hn]
      norm_num
    have hD (s : ℝ) : (fun k => D s k * Φ s q k) = Φ s p := by
      funext k
      exact div_mul_cancel₀ _ (hnz s k)
    have hzder (s : ℝ) : HasDerivAt (fun u => D u j) 0 s := by
      have hp' := hasDerivAt_pi.mp (hΦ.2.2 s p hps) j
      have hq' := hasDerivAt_pi.mp (hΦ.2.2 s q hq) j
      have hfield := phase_field hH ht s (Φ s q) (hΦ.2.1 s q hq) (D s) (hg s) j
      rw [hD s] at hfield
      have hh := hp'.div hq' (hnz s j)
      change HasDerivAt (fun u => D u j) _ s at hh
      convert hh using 1
      rw [hfield]
      dsimp [D]
      field_simp [hnz s j] <;> ring
    have he := is_const_of_deriv_eq_zero (fun s => (hzder s).differentiableAt)
      (fun s => (hzder s).deriv) 1 0
    change Φ 1 p j / Φ 1 q j = Φ 0 p j / Φ 0 q j at he
    rw [hΦ.1 p hps, hΦ.1 q hq] at he
    change Φ 1 p j = (Φ 1 q j / q j) * p j
    rw [div_mul_eq_mul_div, mul_comm (Φ 1 q j), ← div_mul_eq_mul_div, ← he]
    exact (div_mul_cancel₀ _ (hnz 1 j)).symm

theorem main : H1 → H2 → type_of% @OMA.S_oh_clifford_torus_area_minimization_cp2.main := by
  intro h1 h2 H Φ hH hΦ
  by_cases ht : ∀ (t : ℝ) (z d : C3), (∀ j, Complex.normSq (d j) = 1) →
      H (t, fun j => d j * z j) = H (t, z)
  · obtain ⟨d, hd, he⟩ := h1 H Φ hH hΦ ht
    have hf : (fun θ : ℝ × ℝ => Φ 1 (cliffordParam θ)) =
        (fun θ j => d j * cliffordParam θ j) := funext fun θ => funext (he θ)
    dsimp only
    rw [hf, phase_area d hd]
    exact ⟨le_rfl, ⟨fun _ => phase_image d hd, fun _ => rfl⟩⟩
  · exact h2 H Φ hH hΦ ht

end

end OMA.R_oh_clifford_torus_area_minimization_cp2_R1

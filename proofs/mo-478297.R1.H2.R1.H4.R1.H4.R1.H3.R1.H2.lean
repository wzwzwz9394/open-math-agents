import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2

open scoped InnerProductSpace
open Filter Topology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The vector trace, linear in the operator. -/
private def tr (Ω : E) : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun x := ⟪Ω, x Ω⟫_ℂ
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Tracial vector. -/
private structure Tc (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop where
  one : ‖Ω‖ = 1
  com : ∀ x ∈ P, ∀ y ∈ P, tr Ω (x * y) = tr Ω (y * x)

variable {P : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma tr_star_mul (x y : E →L[ℂ] E) : tr Ω (star x * y) = ⟪x Ω, y Ω⟫_ℂ := by
  change ⟪Ω, (star x) (y Ω)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma tr_nsq (x : E →L[ℂ] E) : tr Ω (star x * x) = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [tr_star_mul, inner_self_eq_norm_sq_to_K]; simp

private lemma tr_one (h : Tc P Ω) : tr Ω 1 = 1 := by
  have := tr_nsq (Ω := Ω) 1
  simpa [h.one] using this

private lemma nstar (h : Tc P Ω) {x : E →L[ℂ] E} (hx : x ∈ P) : ‖(star x) Ω‖ = ‖x Ω‖ := by
  have h1 := tr_nsq (Ω := Ω) x
  have h2 := tr_nsq (Ω := Ω) (star x)
  rw [star_star, h.com x hx _ (star_mem hx), h1] at h2
  have h3 : ‖x Ω‖ ^ 2 = ‖(star x) Ω‖ ^ 2 := by exact_mod_cast h2
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3).symm

private lemma tr_le (h : Tc P Ω) {x : E →L[ℂ] E} (hx : x ∈ P) (y : E →L[ℂ] E) :
    ‖tr Ω (x * y)‖ ≤ ‖x Ω‖ * ‖y Ω‖ := by
  have h1 := tr_star_mul (Ω := Ω) (star x) y
  rw [star_star] at h1
  rw [h1, ← nstar h hx]
  exact norm_inner_le_norm _ _

private lemma tr_le1 (h : Tc P Ω) (x : E →L[ℂ] E) : ‖tr Ω x‖ ≤ ‖x Ω‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) Ω (x Ω)
  rwa [h.one, one_mul] at h1

private lemma nml (x y : E →L[ℂ] E) : ‖(x * y) Ω‖ ≤ ‖x‖ * ‖y Ω‖ := x.le_opNorm (y Ω)

private lemma nmr (h : Tc P Ω) {x y : E →L[ℂ] E} (hx : x ∈ P) (hy : y ∈ P) :
    ‖(x * y) Ω‖ ≤ ‖x Ω‖ * ‖y‖ := by
  rw [← nstar h (mul_mem hx hy), star_mul, ← nstar h hx, mul_comm, ← norm_star y]
  exact nml _ _

private lemma nop (h : Tc P Ω) (x : E →L[ℂ] E) : ‖x Ω‖ ≤ ‖x‖ := by
  simpa [h.one] using x.le_opNorm Ω

/-- Matrix units in `P`. -/
private structure MU (P : StarSubalgebra ℂ (E →L[ℂ] E)) (k : ℕ)
    (e : Fin k × Fin k → (E →L[ℂ] E)) : Prop where
  mem : ∀ p, e p ∈ P
  mul : ∀ a b c d, e (a, b) * e (c, d) = if b = c then e (a, d) else 0
  st : ∀ a b, star (e (a, b)) = e (b, a)
  one : ∑ a, e (a, a) = 1
  pos : 0 < k

variable {k : ℕ} {e : Fin k × Fin k → (E →L[ℂ] E)}

private def Ex (e : Fin k × Fin k → (E →L[ℂ] E)) (x : E →L[ℂ] E) : E →L[ℂ] E :=
  (k : ℂ)⁻¹ • ∑ p, e p * x * e p.swap

private lemma swap_sum {M : Type*} [AddCommMonoid M] (f : Fin k × Fin k → M) :
    ∑ p : Fin k × Fin k, f p.swap = ∑ p, f p := (Equiv.prodComm (Fin k) (Fin k)).sum_comp f

private lemma Ex_eq' (x : E →L[ℂ] E) : Ex e x = (k : ℂ)⁻¹ • ∑ p : Fin k × Fin k, e p.swap * x * e p := by
  rw [Ex, ← swap_sum]; simp

private lemma Ex_add (x y : E →L[ℂ] E) : Ex e (x + y) = Ex e x + Ex e y := by
  simp [Ex, mul_add, add_mul, Finset.sum_add_distrib]

private lemma Ex_smul (c : ℂ) (x : E →L[ℂ] E) : Ex e (c • x) = c • Ex e x := by
  simp only [Ex, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [smul_comm]

private def ExL (e : Fin k × Fin k → (E →L[ℂ] E)) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun := Ex e
  map_add' := Ex_add
  map_smul' := Ex_smul

private lemma Ex_sum {I : Type*} (s : Finset I) (f : I → (E →L[ℂ] E)) :
    Ex e (∑ i ∈ s, f i) = ∑ i ∈ s, Ex e (f i) := map_sum (ExL e) f s

private lemma st' (h : MU P k e) (p) : star (e p) = e p.swap := h.st p.1 p.2

private lemma Ex_star (h : MU P k e) (x : E →L[ℂ] E) : star (Ex e x) = Ex e (star x) := by
  simp only [Ex, star_smul, star_sum, star_mul, st' h, Prod.swap_swap, mul_assoc]
  congr 1
  simp

private lemma Ex_mem (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) : Ex e x ∈ P :=
  P.smul_mem (sum_mem fun p _ => mul_mem (mul_mem (h.mem p) hx) (h.mem _)) _

private lemma Ex_com1 (h : MU P k e) (p) (x : E →L[ℂ] E) : Ex e (e p * x) = Ex e (x * e p) := by
  obtain ⟨c, d⟩ := p
  simp only [Ex]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b, e (a, b) * (e (c, d) * x) * e (Prod.swap (a, b)) =
      if b = c then e (a, d) * x * e (c, a) else 0 := by
    intro b
    rw [← mul_assoc, h.mul]
    split_ifs with hb
    · subst hb; rfl
    · simp
  have h2 : ∀ b, e (a, b) * (x * e (c, d)) * e (Prod.swap (a, b)) =
      if d = b then e (a, d) * x * e (c, a) else 0 := by
    intro b
    rw [Prod.swap_prod_mk, mul_assoc, mul_assoc, h.mul]
    split_ifs with hb
    · subst hb; rw [mul_assoc]
    · simp
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_congr rfl fun b _ => h2 b]
  simp

private lemma Ex_com (h : MU P k e) {z : E →L[ℂ] E} (hz : z ∈ Submodule.span ℂ (Set.range e))
    (x : E →L[ℂ] E) : Ex e (z * x) = Ex e (x * z) := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨p, rfl⟩ := hz; exact Ex_com1 h p x
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, mul_add, Ex_add, Ex_add, hy, hz]
  | smul c z _ hz => rw [smul_mul_assoc, mul_smul_comm, Ex_smul, Ex_smul, hz]

private lemma kne (h : MU P k e) : (k : ℂ) ≠ 0 := by
  have := h.pos; exact_mod_cast this.ne'

private lemma sum_sq (h : MU P k e) : ∑ p : Fin k × Fin k, e p * e p.swap = (k : ℂ) • 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk, h.mul, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, h.one]
  exact (Nat.cast_smul_eq_nsmul ℂ k _).symm

private lemma sum_sq' (h : MU P k e) : ∑ p : Fin k × Fin k, e p.swap * e p = (k : ℂ) • 1 := by
  rw [← sum_sq h, ← swap_sum]; simp

private lemma tower {k' : ℕ} {f : Fin k' × Fin k' → (E →L[ℂ] E)} (h : MU P k e) (hf : MU P k' f)
    (hs : ∀ p, f p ∈ Submodule.span ℂ (Set.range e)) (x : E →L[ℂ] E) :
    Ex e (Ex f x) = Ex e x := by
  rw [show Ex f x = (k' : ℂ)⁻¹ • ∑ p, f p * x * f p.swap from rfl, Ex_smul, Ex_sum]
  have : ∀ p, Ex e (f p * x * f p.swap) = Ex e ((f p.swap * f p) * x) := fun p => by
    rw [← Ex_com h (hs _)]; simp only [mul_assoc]
  simp only [this]
  rw [← Ex_sum, ← Finset.sum_mul, sum_sq' hf, smul_mul_assoc, one_mul, Ex_smul, smul_smul,
    inv_mul_cancel₀ (kne hf), one_smul]

private lemma Ex_idem (h : MU P k e) (x : E →L[ℂ] E) : Ex e (Ex e x) = Ex e x :=
  tower h h (fun p => Submodule.subset_span ⟨p, rfl⟩) x

private lemma tr_Ex (hT : Tc P Ω) (h : MU P k e) {x y : E →L[ℂ] E} (hx : x ∈ P) (hy : y ∈ P) :
    tr Ω (Ex e x * y) = tr Ω (x * Ex e y) := by
  rw [Ex_eq' y, Ex]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, Finset.sum_mul, Finset.mul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, mul_assoc, hT.com _ (h.mem p) _ (mul_mem hx (mul_mem (h.mem _) hy))]
  simp only [mul_assoc]

private lemma Ex_nsq (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    ((‖(Ex e x) Ω‖ ^ 2 : ℝ) : ℂ) = tr Ω (star x * Ex e x) := by
  rw [← tr_nsq, Ex_star h, tr_Ex hT h (star_mem hx) (Ex_mem h hx), Ex_idem h]

private lemma Ex_n2 (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    ‖(Ex e x) Ω‖ ≤ ‖x Ω‖ := by
  have h1 := congrArg norm (Ex_nsq hT h hx)
  have h2 := tr_le hT (star_mem hx) (Ex e x)
  rw [← h1, nstar hT hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  by_contra h3
  push Not at h3
  have h4 : 0 < ‖(Ex e x) Ω‖ := (norm_nonneg _).trans_lt h3
  nlinarith

private lemma tr_Ex1 (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    tr Ω (Ex e x) = tr Ω x := by
  have h1 : Ex e 1 = 1 := by
    simp only [Ex, mul_one, sum_sq h]
    rw [smul_smul, inv_mul_cancel₀ (kne h), one_smul]
  have := tr_Ex hT h hx (one_mem P)
  rwa [h1, mul_one, mul_one] at this

private lemma tr_le_Ex (hT : Tc P Ω) (h : MU P k e) {x : E →L[ℂ] E} (hx : x ∈ P) :
    ‖tr Ω x‖ ≤ ‖(Ex e x) Ω‖ := by
  rw [← tr_Ex1 hT h hx]; exact tr_le1 hT _

/-- Cauchy-Schwarz for averaged traces. -/
private lemma cs (hT : Tc P Ω) (X Y : Fin k × Fin k → (E →L[ℂ] E)) (hX : ∀ p, X p ∈ P) :
    ‖(k : ℂ)⁻¹ * ∑ p, tr Ω (X p * Y p)‖ ^ 2 ≤
      ((k : ℝ)⁻¹ * ∑ p, ‖X p Ω‖ ^ 2) * ((k : ℝ)⁻¹ * ∑ p, ‖Y p Ω‖ ^ 2) := by
  have h1 : ‖∑ p, tr Ω (X p * Y p)‖ ≤ ∑ p, ‖X p Ω‖ * ‖Y p Ω‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => tr_le hT (hX p) _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖X p Ω‖) (fun p => ‖Y p Ω‖)
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  calc _ ≤ ((k : ℝ)⁻¹) ^ 2 * (∑ p, ‖X p Ω‖ * ‖Y p Ω‖) ^ 2 := by gcongr
    _ ≤ ((k : ℝ)⁻¹) ^ 2 * ((∑ p, ‖X p Ω‖ ^ 2) * ∑ p, ‖Y p Ω‖ ^ 2) := by gcongr
    _ = _ := by ring

private lemma sum_e (hT : Tc P Ω) (h : MU P k e) : ∑ p, ‖(e p) Ω‖ ^ 2 = (k : ℝ) := by
  have h1 : ((∑ p, ‖(e p) Ω‖ ^ 2 : ℝ) : ℂ) = (k : ℂ) := by
    push_cast
    have : ∀ p, ((‖(e p) Ω‖ : ℂ)) ^ 2 = tr Ω (e p.swap * e p) := fun p => by
      rw [← st' h, tr_nsq]; push_cast; rfl
    simp only [this]
    rw [← map_sum, sum_sq' h, map_smul, tr_one hT, smul_eq_mul, mul_one]
  exact_mod_cast h1

private lemma sum_sand (hT : Tc P Ω) (h : MU P k e) {A B : E →L[ℂ] E} (hB : B ∈ P)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) :
    (k : ℝ)⁻¹ * ∑ p, ‖(A * e p * B) Ω‖ ^ 2 ≤ 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  rw [inv_mul_le_iff₀ hk, mul_one, ← sum_e hT h]
  refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [mul_assoc]
  refine (nml _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA1).trans ?_)
  exact (nmr hT (h.mem p) hB).trans (mul_le_of_le_one_right (norm_nonneg _) hB1)

private def dq (Ω : E) (e : Fin k × Fin k → (E →L[ℂ] E)) (x : E →L[ℂ] E) : ℝ :=
  (k : ℝ)⁻¹ * ∑ p, ‖(Ex e (star x * e p * x)) Ω‖ ^ 2

private lemma dq_nonneg (x : E →L[ℂ] E) : 0 ≤ dq Ω e x := by unfold dq; positivity

private lemma crossT (hT : Tc P Ω) (h : MU P k e) {x A B C : E →L[ℂ] E} (hx : x ∈ P) (hA : A ∈ P)
    (hB : B ∈ P) (hC : C ∈ P) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (hC1 : ‖C‖ ≤ 1) :
    ‖(k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p, ∑ q, tr Ω (x * e q.swap * A * e p * (B * e q * C) * e p.swap))‖ ≤
      √√(dq Ω e (star x)) := by
  have m := h.mem
  have h1 : (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p, ∑ q, tr Ω (x * e q.swap * A * e p * (B * e q * C) * e p.swap)) =
      (k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, tr Ω (Ex e (C * e p.swap * x) * (A * e p * B)) := by
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Ex]
    simp only [smul_mul_assoc, map_smul, Finset.sum_mul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have a1 : x * e q.swap * A * e p * (B * e q * C) * e p.swap =
      (x * e q.swap * A * e p * B) * (e q * (C * e p.swap)) := by simp only [mul_assoc]
    rw [a1, hT.com _ (mul_mem (mul_mem (mul_mem (mul_mem hx (m _)) hA) (m _)) hB) _
      (mul_mem (m _) (mul_mem hC (m _)))]
    simp only [mul_assoc]
  have h2 := cs hT (fun p : Fin k × Fin k => Ex e (C * e p.swap * x)) (fun p => A * e p * B)
    (fun p => Ex_mem h (mul_mem (mul_mem hC (m _)) hx))
  rw [← h1] at h2
  have h3 := sum_sand hT h (A := A) hB hA1 hB1
  set U := (k : ℝ)⁻¹ * ∑ p : Fin k × Fin k, ‖(Ex e (C * e p.swap * x)) Ω‖ ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  have h4 : (U : ℂ) = (k : ℂ)⁻¹ * ∑ q : Fin k × Fin k, tr Ω ((star C * e q * C) * Ex e (star (star x) * e q.swap * star x)) := by
    rw [hU]
    push_cast
    congr 1
    have b1 : ∀ p : Fin k × Fin k, ((‖(Ex e (C * e p.swap * x)) Ω‖ : ℂ)) ^ 2 =
        (k : ℂ)⁻¹ * ∑ q, tr Ω ((star C * e q * C) * (e p.swap * (x * e q.swap * star x) * e p)) := by
      intro p
      have := Ex_nsq hT h (mul_mem (mul_mem hC (m p.swap)) hx)
      push_cast at this
      rw [this, Ex]
      simp only [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      rw [star_mul, star_mul, st' h, Prod.swap_swap]
      have a1 : star x * (e p * star C) * (e q * (C * e p.swap * x) * e q.swap) =
        (star x * e p) * (star C * e q * C * (e p.swap * x * e q.swap)) := by simp only [mul_assoc]
      rw [a1, hT.com _ (mul_mem (star_mem hx) (m _)) _
        (mul_mem (mul_mem (mul_mem (star_mem hC) (m _)) hC) (mul_mem (mul_mem (m _) hx) (m _)))]
      simp only [mul_assoc]
    simp only [b1]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Ex_eq', star_star]
    simp only [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
  have h5 := cs hT (fun q : Fin k × Fin k => star C * e q * C) (fun q => Ex e (star (star x) * e q.swap * star x))
    (fun q => mul_mem (mul_mem (star_mem hC) (m _)) hC)
  rw [← h4, Complex.norm_real, Real.norm_of_nonneg hU0] at h5
  have h6 := sum_sand hT h (A := star C) hC (by rwa [norm_star]) hC1
  have h7 : (k : ℝ)⁻¹ * ∑ q : Fin k × Fin k, ‖(Ex e (star (star x) * e q.swap * star x)) Ω‖ ^ 2 =
      dq Ω e (star x) := by
    rw [dq, swap_sum (fun q => ‖(Ex e (star (star x) * e q * star x)) Ω‖ ^ 2)]
  rw [h7] at h5
  have h8 : U ^ 2 ≤ dq Ω e (star x) := h5.trans (mul_le_of_le_one_left (dq_nonneg _) h6)
  refine Real.le_sqrt_of_sq_le ((h2.trans (mul_le_of_le_one_right hU0 h3)).trans ?_)
  exact Real.le_sqrt_of_sq_le h8

/-! Words. -/
private def sg (u : E →L[ℂ] E) (s : Bool) : E →L[ℂ] E := if s then u else star u

private def ev (u : E →L[ℂ] E) : List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E)
  | [] => 1
  | a :: l => sg u a.1 * a.2 * ev u l

private def dv (u A : E →L[ℂ] E) : List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E)
  | [] => 0
  | a :: l => (if a.1 then A * u else -(star u * A)) * a.2 * ev u l + sg u a.1 * a.2 * dv u A l

private def Rr (e : Fin k × Fin k → (E →L[ℂ] E)) (u : E →L[ℂ] E) :
    (E →L[ℂ] E) → List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E)
  | _, [] => 0
  | Y, a :: l => (if a.1 then Ex e Y * u else -Ex e (Y * star u)) * a.2 * ev u l +
      Rr e u (Y * sg u a.1 * a.2) l

private def Gg (Ω : E) (e : Fin k × Fin k → (E →L[ℂ] E)) (u : E →L[ℂ] E) :
    (E →L[ℂ] E) → List (Bool × (E →L[ℂ] E)) → ℝ
  | _, [] => 0
  | Y, a :: l => ‖(Ex e (if a.1 then Y else Y * star u)) Ω‖ + Gg Ω e u (Y * sg u a.1 * a.2) l

/-- Letters are contractions in `P`. -/
private def Lt (P : StarSubalgebra ℂ (E →L[ℂ] E)) (l : List (Bool × (E →L[ℂ] E))) : Prop :=
  ∀ a ∈ l, a.2 ∈ P ∧ ‖a.2‖ ≤ 1

private structure Uc (P : StarSubalgebra ℂ (E →L[ℂ] E)) (u : E →L[ℂ] E) : Prop where
  mem : u ∈ P
  l : star u * u = 1
  r : u * star u = 1

private lemma Uc.nle {u : E →L[ℂ] E} (h : Uc P u) : ‖u‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := u)
  rw [h.l] at h1
  have h2 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg u]

private lemma sg_mem {u : E →L[ℂ] E} (h : Uc P u) (s) : sg u s ∈ P := by
  unfold sg; split_ifs
  exacts [h.mem, star_mem h.mem]

private lemma sg_le {u : E →L[ℂ] E} (h : Uc P u) (s) : ‖sg u s‖ ≤ 1 := by
  unfold sg; split_ifs
  exacts [h.nle, by rw [norm_star]; exact h.nle]

private lemma mul_le1 {x y : E →L[ℂ] E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)

private lemma ev_mem {u : E →L[ℂ] E} (h : Uc P u) {l} (hl : Lt P l) : ev u l ∈ P := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    exact mul_mem (mul_mem (sg_mem h _) (hl a (by simp)).1) (ih fun b hb => hl b (by simp [hb]))

private lemma ev_le {u : E →L[ℂ] E} (h : Uc P u) {l} (hl : Lt P l) : ‖ev u l‖ ≤ 1 := by
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons a l ih =>
    exact mul_le1 (mul_le1 (sg_le h _) (hl a (by simp)).2) (ih fun b hb => hl b (by simp [hb]))

private lemma ev_append (u : E →L[ℂ] E) (l m) : ev u (l ++ m) = ev u l * ev u m := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp only [List.cons_append, ev, ih, mul_assoc]

private lemma ev_flip (u : E →L[ℂ] E) (l) :
    ev (star u) (l.map fun a => (!a.1, a.2)) = ev u l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, ev, ih]
    congr 2
    cases a.1 <;> simp [sg]

private lemma sum_dv (h : MU P k e) (u Y : E →L[ℂ] E) (l) :
    ∑ q : Fin k × Fin k, e q.swap * Y * dv u (e q) l = (k : ℂ) • Rr e u Y l := by
  have hk := kne h
  have hE : ∀ Z, ∑ q : Fin k × Fin k, e q.swap * Z * e q = (k : ℂ) • Ex e Z := fun Z => by
    rw [Ex_eq', smul_smul, mul_inv_cancel₀ hk, one_smul]
  induction l generalizing Y with
  | nil => simp [dv, Rr]
  | cons a l ih =>
    simp only [dv, Rr, mul_add, Finset.sum_add_distrib, smul_add]
    congr 1
    · cases a.1
      · simp only [Bool.false_eq_true, if_false]
        have : ∀ q : Fin k × Fin k, e q.swap * Y * (-(star u * e q) * a.2 * ev u l) =
            -((e q.swap * (Y * star u) * e q) * (a.2 * ev u l)) := fun q => by
          simp only [neg_mul, mul_neg, mul_assoc]
        simp only [this]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hE]
        simp only [neg_mul, smul_mul_assoc, smul_neg, mul_assoc]
      · simp only [if_true]
        have : ∀ q : Fin k × Fin k, e q.swap * Y * (e q * u * a.2 * ev u l) =
            (e q.swap * Y * e q) * (u * a.2 * ev u l) := fun q => by
          simp only [mul_assoc]
        simp only [this]
        rw [← Finset.sum_mul, hE]
        simp only [smul_mul_assoc, mul_assoc]
    · rw [← ih]
      simp only [mul_assoc]

private lemma sum_dv1 (h : MU P k e) (u x : E →L[ℂ] E) (l) :
    ∑ q : Fin k × Fin k, e q.swap * dv u (e q) ((true, x) :: l) =
      (k : ℂ) • (ev u ((true, x) :: l) + Rr e u (u * x) l) := by
  have h1 : ∀ q : Fin k × Fin k, e q.swap * dv u (e q) ((true, x) :: l) =
      (e q.swap * e q) * (u * x * ev u l) + e q.swap * (u * x) * dv u (e q) l := fun q => by
    simp only [dv, sg, if_true, mul_add, mul_assoc]
  simp only [h1]
  rw [Finset.sum_add_distrib, sum_dv h, ← Finset.sum_mul, sum_sq' h, smul_add]
  simp [ev, sg]

private lemma Rr_bound (hT : Tc P Ω) (h : MU P k e) {u x V : E →L[ℂ] E} (hu : Uc P u) (hx : x ∈ P)
    (hx1 : ‖x‖ ≤ 1) (hV : V ∈ P) (hV1 : ‖V Ω‖ ≤ 1) {l} (hl : Lt P l) {Y : E →L[ℂ] E} (hY : Y ∈ P) :
    ‖tr Ω (x * Rr e u Y l * V)‖ ≤ Gg Ω e u Y l := by
  induction l generalizing Y with
  | nil => simp [Rr, Gg]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : Lt P l := fun b hb => hl b (by simp [hb])
    have key : ∀ Z ∈ P, ∀ w ∈ P, ‖w‖ ≤ 1 → ‖tr Ω (x * (Ex e Z * w) * V)‖ ≤ ‖(Ex e Z) Ω‖ := by
      intro Z hZ w hw hw1
      have a1 : x * (Ex e Z * w) * V = x * (Ex e Z * (w * V)) := by simp only [mul_assoc]
      rw [a1, hT.com _ hx _ (mul_mem (Ex_mem h hZ) (mul_mem hw hV)), mul_assoc]
      refine (tr_le hT (Ex_mem h hZ) _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      refine (nmr hT (mul_mem hw hV) hx).trans (mul_le_one₀ ?_ (norm_nonneg _) hx1)
      exact (nml _ _).trans (mul_le_one₀ hw1 (norm_nonneg _) hV1)
    have e1 := ev_mem hu hl'
    have e2 := ev_le hu hl'
    rw [Rr, Gg, mul_add, add_mul, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih hl' (mul_mem (mul_mem hY (sg_mem hu _)) ha.1)))
    cases a.1
    · simp only [Bool.false_eq_true, if_false]
      have a1 : x * (-Ex e (Y * star u) * a.2 * ev u l) * V =
          -(x * (Ex e (Y * star u) * (a.2 * ev u l)) * V) := by
        simp only [neg_mul, mul_neg, mul_assoc]
      rw [a1, map_neg, norm_neg]
      exact key _ (mul_mem hY (star_mem hu.mem)) _ (mul_mem ha.1 e1) (mul_le1 ha.2 e2)
    · simp only [if_true]
      have a1 : x * (Ex e Y * u * a.2 * ev u l) * V = x * (Ex e Y * (u * a.2 * ev u l)) * V := by
        simp only [mul_assoc]
      rw [a1]
      exact key _ hY _ (mul_mem (mul_mem hu.mem ha.1) e1) (mul_le1 (mul_le1 hu.nle ha.2) e2)

private lemma cross_bound (hT : Tc P Ω) (h : MU P k e) {u x A Z : E →L[ℂ] E} (hu : Uc P u) (hx : x ∈ P)
    (hA : A ∈ P) (hA1 : ‖A‖ ≤ 1) (hZ : Z ∈ P) (hZ1 : ‖Z‖ ≤ 1) {l} (hl : Lt P l) :
    ‖(k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
      tr Ω (x * e q.swap * A * e p * star (Z * dv u (star (e q)) l) * e p.swap))‖ ≤
      l.length * √√(dq Ω e (star x)) := by
  induction l generalizing Z with
  | nil => simp [dv]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : Lt P l := fun b hb => hl b (by simp [hb])
    have e1 := ev_mem hu hl'
    have e2 := ev_le hu hl'
    have i2 := ih (mul_mem (mul_mem hZ (sg_mem hu a.1)) ha.1)
      (mul_le1 (mul_le1 hZ1 (sg_le hu a.1)) ha.2) hl'
    have i1 : ‖(k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
        tr Ω (x * e q.swap * A * e p *
          star (Z * ((if a.1 then star (e q) * u else -(star u * star (e q))) * a.2 * ev u l)) *
            e p.swap))‖ ≤ √√(dq Ω e (star x)) := by
      cases a.1
      · simp only [Bool.false_eq_true, if_false]
        have t := crossT hT h hx hA (B := star (a.2 * ev u l)) (C := star (Z * star u))
          (star_mem (mul_mem ha.1 e1)) (star_mem (mul_mem hZ (star_mem hu.mem))) hA1
          (by rw [norm_star]; exact mul_le1 ha.2 e2)
          (by rw [norm_star]; exact mul_le1 hZ1 (by rw [norm_star]; exact hu.nle))
        have a1 : ∀ q, star (Z * (-(star u * star (e q)) * a.2 * ev u l)) =
            -(star (a.2 * ev u l) * e q * star (Z * star u)) := fun q => by
          simp only [neg_mul, mul_neg, star_neg, star_mul, star_star, mul_assoc]
        simp only [a1]
        simp only [mul_neg, neg_mul, map_neg, Finset.sum_neg_distrib, norm_neg]
        exact t
      · simp only [if_true]
        have t := crossT hT h hx hA (B := star (u * a.2 * ev u l)) (C := star Z)
          (star_mem (mul_mem (mul_mem hu.mem ha.1) e1)) (star_mem hZ) hA1
          (by rw [norm_star]; exact mul_le1 (mul_le1 hu.nle ha.2) e2) (by rwa [norm_star])
        have a1 : ∀ q, star (Z * (star (e q) * u * a.2 * ev u l)) =
            star (u * a.2 * ev u l) * e q * star Z := fun q => by
          simp only [star_mul, star_star, mul_assoc]
        simp only [a1]
        exact t
    have a2 : ∀ q, Z * dv u (star (e q)) (a :: l) =
        Z * ((if a.1 then star (e q) * u else -(star u * star (e q))) * a.2 * ev u l) +
          Z * sg u a.1 * a.2 * dv u (star (e q)) l := fun q => by
      simp only [dv, mul_add, mul_assoc]
    simp only [a2, star_add, mul_add, add_mul, map_add, Finset.sum_add_distrib]
    refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans (le_of_eq ?_))
    push_cast [List.length_cons]; ring

/-! Haar averages. -/
private abbrev UG (k : ℕ) := Matrix.unitaryGroup (Fin k) ℂ

private lemma un_compact (k : ℕ) : CompactSpace (UG k) := by
  have h1 : IsCompact ((Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k =>
      Metric.closedBall (0 : ℂ) 1) : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have h2 : IsClosed ({U | star U * U = 1} ∩ {U | U * star U = 1} : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have h3 : ((Matrix.unitaryGroup (Fin k) ℂ : Submonoid _) : Set (Matrix (Fin k) (Fin k) ℂ)) =
      {U | star U * U = 1} ∩ {U | U * star U = 1} := by
    ext U; exact Unitary.mem_iff
  refine isCompact_iff_compactSpace.mp (h1.of_isClosed_subset (h3 ▸ h2) ?_)
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

private instance un_sc (k : ℕ) : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
private instance un_sc2 (k : ℕ) : SecondCountableTopology (UG k) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private instance un_c (k : ℕ) : CompactSpace (UG k) := un_compact k
private instance un_m (k : ℕ) : MeasurableSpace (UG k) := borel _
private instance un_b (k : ℕ) : BorelSpace (UG k) := ⟨rfl⟩

open MeasureTheory

private def mu (k : ℕ) : Measure (UG k) := Measure.haarMeasure ⊤
private instance mu_p (k : ℕ) : IsProbabilityMeasure (mu k) :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (UG k)))⟩
private instance mu_l (k : ℕ) : (mu k).IsMulLeftInvariant :=
  inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure ⊤))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma itg {f : UG k → F} (hf : Continuous f) : Integrable f (mu k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma int_inv {f : UG k → ℝ} (hf : Continuous f) :
    ∫ u, f u⁻¹ ∂(mu k) = ∫ u, f u ∂(mu k) := by
  have h1 : ∀ v : UG k, ∫ u, f (u⁻¹ * v) ∂(mu k) = ∫ u, f u⁻¹ ∂(mu k) := fun v => by
    rw [← integral_mul_left_eq_self (fun u => f (u⁻¹ * v)) v]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp
  have h2 : ∀ u : UG k, ∫ v, f (u⁻¹ * v) ∂(mu k) = ∫ u, f u ∂(mu k) := fun u =>
    integral_mul_left_eq_self f u⁻¹
  have h3 : ∫ v, ∫ u, f (u⁻¹ * v) ∂(mu k) ∂(mu k) = ∫ u, ∫ v, f (u⁻¹ * v) ∂(mu k) ∂(mu k) := by
    refine integral_integral_swap ?_
    have hc : Continuous (Function.uncurry fun (v u : UG k) => f (u⁻¹ * v)) :=
      hf.comp (continuous_snd.inv.mul continuous_fst)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa [h1, h2] using h3

section Real
variable (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E))

private lemma io_cont : Continuous fun u : UG k => ι (u : Matrix (Fin k) (Fin k) ℂ) :=
  (LinearMap.continuous_of_finiteDimensional ι.toAlgHom.toLinearMap).comp continuous_subtype_val

private lemma ev_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g) (l) :
    Continuous fun x => ev (g x) l := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [ev]
    refine (Continuous.mul ?_ continuous_const).mul ih
    unfold sg; split_ifs
    exacts [hg, hg.star]

private lemma dv_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g)
    (A : E →L[ℂ] E) (l) : Continuous fun x => dv (g x) A l := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [dv]
    refine ((Continuous.mul ?_ continuous_const).mul (ev_cont hg l)).add
      ((Continuous.mul ?_ continuous_const).mul ih)
    · split_ifs
      exacts [continuous_const.mul hg, (hg.star.mul continuous_const).neg]
    · unfold sg; split_ifs
      exacts [hg, hg.star]

private lemma dv_add (u A B : E →L[ℂ] E) (l) : dv u (A + B) l = dv u A l + dv u B l := by
  induction l with
  | nil => simp [dv]
  | cons a l ih =>
    simp only [dv, ih]
    cases a.1 <;> simp only [if_true, Bool.false_eq_true, if_false] <;> noncomm_ring

private lemma dv_smul (c : ℂ) (u A : E →L[ℂ] E) (l) : dv u (c • A) l = c • dv u A l := by
  induction l with
  | nil => simp [dv]
  | cons a l ih =>
    simp only [dv, ih, smul_add]
    cases a.1 <;> simp [smul_mul_assoc, mul_smul_comm]

private lemma ev_deriv {g : ℝ → (E →L[ℂ] E)} {A : E →L[ℂ] E} (hA : star A = -A) {t : ℝ}
    (hg : HasDerivAt g (A * g t) t) (l) :
    HasDerivAt (fun t => ev (g t) l) (dv (g t) A l) t := by
  have hs : HasDerivAt (fun t => star (g t)) (-(star (g t) * A)) t := by
    have := hg.star
    rwa [star_mul, hA, mul_neg] at this
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons a l ih =>
    simp only [ev, dv]
    refine HasDerivAt.mul (HasDerivAt.mul_const ?_ _) ih
    unfold sg
    cases a.1
    · simpa using hs
    · simpa using hg

private def Df (Ω : E) (X Y Z : E →L[ℂ] E) (l : List (Bool × (E →L[ℂ] E))) (u A : E →L[ℂ] E) : ℂ :=
  tr Ω (X * dv u A l * Y * star (ev u l) * Z) - tr Ω (X * ev u l * Y * star (dv u (star A) l) * Z)

private lemma Df_add (X Y Z : E →L[ℂ] E) (l u A B) :
    Df Ω X Y Z l u (A + B) = Df Ω X Y Z l u A + Df Ω X Y Z l u B := by
  simp only [Df, star_add, dv_add, mul_add, add_mul, map_add]; ring

private lemma Df_smul (X Y Z : E →L[ℂ] E) (l u A) (c : ℂ) :
    Df Ω X Y Z l u (c • A) = c * Df Ω X Y Z l u A := by
  simp only [Df, star_smul, dv_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  simp; ring

private lemma trc : Continuous (tr Ω : (E →L[ℂ] E) → ℂ) := by
  change Continuous fun x : E →L[ℂ] E => ⟪Ω, x Ω⟫_ℂ
  fun_prop

private lemma Df_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g)
    (X' Y Z : E →L[ℂ] E) (l A) : Continuous fun x => Df Ω X' Y Z l (g x) A := by
  unfold Df
  have a := ev_cont hg l
  have b := dv_cont hg A l
  have c := dv_cont hg (star A) l
  exact (trc.comp ((((continuous_const.mul b).mul continuous_const).mul a.star).mul continuous_const)).sub
    (trc.comp ((((continuous_const.mul a).mul continuous_const).mul c.star).mul continuous_const))

private lemma sd_proj (X Y Z : E →L[ℂ] E) (l) {q : Matrix (Fin k) (Fin k) ℂ} (hq : q * q = q)
    (hqs : star q = q) : ∫ u : UG k, Df Ω X Y Z l (ι u) (ι q) ∂(mu k) = 0 := by
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : ∀ t, c t * star (c t) = 1 := fun t => by
    have : ‖c t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; simp
  have hg : ∀ t, (1 + (c t - 1) • q) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    intro t
    have e1 : star (1 + (c t - 1) • q) = 1 + (star (c t) - 1) • q := by simp [hqs]
    have e2 : ∀ a b : ℂ, a * b = 1 →
        (1 + (a - 1) • q) * (1 + (b - 1) • q) = 1 := fun a b hab => by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_smul_comm, hq, add_assoc,
        ← add_smul, ← add_smul]
      rw [show (a - 1 + (b - 1 + (a - 1) * (b - 1))) = 0 by linear_combination hab]; simp
    rw [Unitary.mem_iff, e1]
    exact ⟨e2 _ _ (by rw [mul_comm]; exact hc t), e2 _ _ (hc t)⟩
  let g : ℝ → UG k := fun t => ⟨_, hg t⟩
  have hgd : ∀ (u : UG k) t, HasDerivAt (fun t => ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ))
      ((Complex.I • ι q) * ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) t := by
    intro u t
    have d1 : HasDerivAt c (c t * Complex.I) t := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const _
      simpa using h0.cexp
    have d2 : HasDerivAt (fun t => (1 + (c t - 1) • ι q) * ι u) (((c t * Complex.I) • ι q) * ι u) t :=
      (((d1.sub_const 1).smul_const (ι q)).const_add 1).mul_const _
    have e1 : ∀ t, ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ) = (1 + (c t - 1) • ι q) * ι u := fun t => by
      change ι ((1 + (c t - 1) • q) * u) = _
      simp
    simp only [e1]
    convert d2 using 1
    rw [← mul_assoc]
    congr 1
    rw [smul_mul_assoc, mul_add, mul_one, mul_smul_comm, ← map_mul, hq]
    module
  have hA : star (Complex.I • ι q) = -(Complex.I • ι q) := by
    rw [star_smul, ← map_star, hqs]; simp
  let f : UG k → ℂ := fun u => tr Ω (X * ev (ι u) l * Y * star (ev (ι u) l) * Z)
  have hfc : Continuous f := by
    have a := ev_cont (io_cont ι) l
    exact trc.comp ((((continuous_const.mul a).mul continuous_const).mul a.star).mul continuous_const)
  let D : UG k → ℂ := fun u => Df Ω X Y Z l (ι u) (Complex.I • ι q)
  have hDc : Continuous D := Df_cont (io_cont ι) _ _ _ _ _
  have hfd : ∀ (u : UG k) t, HasDerivAt (fun t => f (g t * u)) (D (g t * u)) t := by
    intro u t
    have a := ev_deriv hA (hgd u t) l
    have b := ((((a.const_mul X).mul_const Y).mul a.star).mul_const Z)
    have trd : HasDerivAt (fun t => tr Ω ((X * ev (ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) l * Y *
        star (ev (ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) l) * Z))) _ t :=
      ((⟨tr Ω, trc⟩ : (E →L[ℂ] E) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t b
    convert trd using 1
    change Df Ω X Y Z l _ _ = tr Ω _
    rw [Df, hA, add_mul, map_add, sub_eq_add_neg, ← map_neg]
    congr 2
    have := dv_smul (-1) (ι ((g t * u : UG k) : Matrix (Fin k) (Fin k) ℂ)) (Complex.I • ι q) l
    rw [neg_one_smul, neg_one_smul] at this
    rw [this, star_neg]
    simp only [mul_neg, neg_mul, neg_neg]
  obtain ⟨C, hC⟩ := (isCompact_univ (X := UG k)).exists_bound_of_continuousOn hDc.continuousOn
  have hgc : ∀ t, Continuous fun u : UG k => g t * u := fun t => continuous_const.mul continuous_id
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mu k) (𝕜 := ℝ)
    (F := fun t u => f (g t * u)) (F' := fun t u => D (g t * u)) (x₀ := 0) (s := Set.univ)
    (bound := fun _ => C) Filter.univ_mem
    (Eventually.of_forall fun t => (itg (hfc.comp (hgc t))).aestronglyMeasurable)
    (itg (hfc.comp (hgc 0))) (itg (hDc.comp (hgc 0))).aestronglyMeasurable
    (Eventually.of_forall fun u t _ => hC _ (Set.mem_univ _)) (integrable_const C)
    (Eventually.of_forall fun u t _ => hfd u t)).2
  have e1 : (fun t => ∫ u, f (g t * u) ∂(mu k)) = fun _ => ∫ u, f u ∂(mu k) :=
    funext fun t => integral_mul_left_eq_self f (g t)
  rw [e1] at key
  have h0 := key.unique (hasDerivAt_const _ _)
  rw [integral_mul_left_eq_self D (g 0)] at h0
  simp only [D, Df_smul] at h0
  rw [integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

private lemma sd_unit (X Y Z : E →L[ℂ] E) (l) (a b : Fin k) :
    ∫ u : UG k, Df Ω X Y Z l (ι u) (ι (Matrix.single a b 1)) ∂(mu k) = 0 := by
  have hI : ∀ A, Integrable (fun u : UG k => Df Ω X Y Z l (ι u) A) (mu k) := fun A =>
    itg (Df_cont (io_cont ι) _ _ _ _ _)
  by_cases hab : a = b
  · subst hab
    refine sd_proj ι X Y Z l (by simp) ?_
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]; simp
  · let J : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun A => ∫ u : UG k, Df Ω X Y Z l (ι u) (ι A) ∂(mu k)
        map_add' := fun A B => by
          rw [← integral_add (hI _) (hI _)]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only [map_add, Df_add]
        map_smul' := fun c A => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only [map_smul, Df_smul] }
    let Q : ℂ → Matrix (Fin k) (Fin k) ℂ := fun c => (1 / 2 : ℂ) • (Matrix.single a a 1 +
      Matrix.single b b 1 + c • Matrix.single a b 1 + star c • Matrix.single b a 1)
    have hQ : ∀ c, c * star c = 1 → J (Q c) = 0 := by
      intro c hc
      refine sd_proj ι X Y Z l ?_ ?_
      · have hc' : star c * c = 1 := by rw [mul_comm]; exact hc
        have hba : b ≠ a := Ne.symm hab
        simp only [Q, smul_mul_smul_comm, mul_add, add_mul, Matrix.single_mul_single_same,
          Matrix.single_mul_single_of_ne _ _ _ _ hab, Matrix.single_mul_single_of_ne _ _ _ _ hba,
          smul_mul_assoc, mul_smul_comm, smul_zero, add_zero, zero_add, mul_one, smul_smul, hc, hc']
        match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * hc | linear_combination (1 / 4 : ℂ) * hc'
      · simp only [Q, star_smul, star_add, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
          star_one, star_star]
        have : star (1 / 2 : ℂ) = 1 / 2 := by simp
        rw [this]
        congr 1
        abel
    have h1 := hQ 1 (by simp)
    have h2 := hQ (-1) (by simp)
    have h3 := hQ Complex.I (by simp)
    have h4 := hQ (-Complex.I) (by simp)
    have e : Matrix.single a b (1 : ℂ) = (1 / 2 : ℂ) • (Q 1 - Q (-1) - Complex.I • Q Complex.I +
        Complex.I • Q (-Complex.I)) := by
      simp only [Q, star_one, star_neg, Complex.star_def, Complex.conj_I, map_one, map_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * (Matrix.single a b (1 : ℂ) i j - Matrix.single b a (1 : ℂ) i j) * hI2
    change J (Matrix.single a b 1) = 0
    rw [e]
    simp [h1, h2, h3, h4]
end Real

/-! Limits along the matrix tower. -/
private def es {k : ℕ} (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (p : Fin k × Fin k) :
    E →L[ℂ] E := ι (Matrix.single p.1 p.2 1)

private lemma es_mu {k : ℕ} (hk : 0 < k) (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E))
    (h : ∀ A, ι A ∈ P) : MU P k (es ι) where
  mem _ := h _
  mul a b c d := by
    simp only [es]
    rw [← map_mul]
    split_ifs with hbc
    · subst hbc; rw [Matrix.single_mul_single_same, one_mul]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hbc, map_zero]
  st a b := by
    simp only [es]
    rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  one := by
    simp only [es]
    rw [← map_sum, Matrix.sum_single_one, map_one]
  pos := hk

private lemma es_span {k : ℕ} (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (A) :
    ι A ∈ Submodule.span ℂ (Set.range (es ι)) := by
  rw [Matrix.matrix_eq_sum_single A, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by simp
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

private lemma Ex_comm (h : MU P k e) (x : E →L[ℂ] E) (p) : e p * Ex e x = Ex e x * e p := by
  obtain ⟨c, d⟩ := p
  simp only [Ex, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ a b, e (c, d) * (e (a, b) * x * e (Prod.swap (a, b))) =
      if d = a then e (c, b) * x * e (b, a) else 0 := by
    intro a b
    rw [← mul_assoc, ← mul_assoc, h.mul]
    split_ifs with hb
    · rfl
    · simp
  have h2 : ∀ a b, e (a, b) * x * e (Prod.swap (a, b)) * e (c, d) =
      if a = c then e (a, b) * x * e (b, d) else 0 := by
    intro a b
    rw [Prod.swap_prod_mk, mul_assoc, h.mul]
    split_ifs with hb
    · rfl
    · simp
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h2 a b, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp

private lemma sum_e' (h : MU P k e) (ξ : E) : ∑ p : Fin k × Fin k, ‖(e p) ξ‖ ^ 2 = (k : ℝ) * ‖ξ‖ ^ 2 := by
  have h1 : ((∑ p, ‖(e p) ξ‖ ^ 2 : ℝ) : ℂ) = ((k * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have : ∀ p, ((‖(e p) ξ‖ : ℂ)) ^ 2 = tr ξ (e p.swap * e p) := fun p => by
      rw [← st' h, tr_nsq]; push_cast; rfl
    simp only [this]
    rw [← map_sum, sum_sq' h, map_smul, smul_eq_mul]
    congr 1
    have := tr_nsq (Ω := ξ) 1
    simpa using this
  exact_mod_cast h1

private lemma Ex_op (h : MU P k e) (x : E →L[ℂ] E) : ‖Ex e x‖ ≤ ‖x‖ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η => ?_
  have h0 : ∀ w, ⟪w, Ex e x η⟫_ℂ = (k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ⟪(e p.swap) w, x ((e p.swap) η)⟫_ℂ := by
    intro w
    rw [Ex, smul_apply, inner_smul_right, ContinuousLinearMap.sum_apply, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    change ⟪w, (e p) (x ((e p.swap) η))⟫_ℂ = _
    rw [← st' h p, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  set v := Ex e x η with hv
  have h1 := h0 v
  have h2 : ‖v‖ ^ 2 ≤ (k : ℝ)⁻¹ * ∑ p : Fin k × Fin k, ‖(e p.swap) v‖ * (‖x‖ * ‖(e p.swap) η‖) := by
    have h3 := congrArg norm h1
    rw [inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, Complex.norm_natCast] at h3
    have h4 : ‖((‖v‖ : ℂ)) ^ 2‖ = ‖v‖ ^ 2 := by simp
    rw [← h4]
    refine (le_of_eq h3).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (x.le_opNorm _) (norm_nonneg _))
  rw [swap_sum (fun p => ‖(e p) v‖ * (‖x‖ * ‖(e p) η‖))] at h2
  have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖(e p) v‖) (fun p => ‖(e p) η‖)
  rw [sum_e' h, sum_e' h] at h5
  have h6 : ∑ p : Fin k × Fin k, ‖(e p) v‖ * ‖(e p) η‖ ≤ k * (‖v‖ * ‖η‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := h5
      _ = _ := by ring
  have h7 : ∑ p : Fin k × Fin k, ‖(e p) v‖ * (‖x‖ * ‖(e p) η‖) =
      ‖x‖ * ∑ p : Fin k × Fin k, ‖(e p) v‖ * ‖(e p) η‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [h7] at h2
  have h8 : ‖v‖ ^ 2 ≤ ‖x‖ * (‖v‖ * ‖η‖) := by
    refine h2.trans ?_
    rw [inv_mul_le_iff₀ hk]
    calc _ ≤ ‖x‖ * (k * (‖v‖ * ‖η‖)) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = _ := by ring
  by_contra hc
  push Not at hc
  have h9 : 0 < ‖v‖ := (by positivity : 0 ≤ ‖x‖ * ‖η‖).trans_lt hc
  nlinarith

private lemma ulim (g : Ultrafilter ℕ) (C : ℝ) (h : ℕ → E →L[ℂ] E) (hC : ∀ n, ‖h n‖ ≤ C) :
    ∃ K : E →L[ℂ] E, ∀ ξ η, Filter.Tendsto (fun n => ⟪ξ, h n η⟫_ℂ)
      (g : Filter ℕ) (nhds ⟪ξ, K η⟫_ℂ) := by
  have h1 : ∀ v w : E, ∃ l : ℂ, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ) (g : Filter ℕ) (nhds l) := by
    intro v w
    have hc : IsCompact (Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)) := isCompact_closedBall _ _
    obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds (g.map fun n => ⟪h n v, w⟫_ℂ) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      change ⟪h n v, w⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _)))
    exact ⟨l, hl⟩
  choose b hb using h1
  have uq : ∀ {v w : E} {l : ℂ}, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ)
      (g : Filter ℕ) (nhds l) → b v w = l := fun ht => tendsto_nhds_unique (hb _ _) ht
  let bl : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b
    (fun v v' w => uq (by simpa only [map_add, inner_add_left] using (hb v w).add (hb v' w)))
    (fun c v w => uq (by simpa only [map_smul, inner_smul_left, smul_eq_mul] using (hb v w).const_mul _))
    (fun v w w' => uq (by simpa only [inner_add_right] using (hb v w).add (hb v w')))
    (fun c v w => uq (by simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using (hb v w).const_mul _))
  have hbn : ∀ v w, ‖bl v w‖ ≤ C * ‖v‖ * ‖w‖ := by
    intro v w
    refine le_of_tendsto (hb v w).norm (Filter.Eventually.of_forall fun n => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _))
  let K := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℂ) (bl.mkContinuous₂ C hbn)
  have hK : ∀ v w, ⟪K v, w⟫_ℂ = b v w := by
    intro v w
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  refine ⟨K, fun ξ η => ?_⟩
  have h2 := (Complex.continuous_conj.tendsto _).comp (hb η ξ)
  rw [← hK] at h2
  simpa only [Function.comp_def, inner_conj_symm] using h2

/-- A matrix tower with trivial relative commutant in `P`. -/
private structure Sq (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (K : ℕ → ℕ)
    (ι : ∀ j, Matrix (Fin (K j)) (Fin (K j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) : Prop where
  tc : Tc P Ω
  bic : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P
  mem : ∀ j A, ι j A ∈ P
  mono : ∀ i j, i ≤ j → ∀ A, ∃ B, ι i A = ι j B
  big : ∀ j, j ≤ K j
  pos : ∀ j, 0 < K j
  irr : ∀ x ∈ P, (∀ j A, ι j A * x = x * ι j A) → ∃ z : ℂ, x = z • (1 : E →L[ℂ] E)

variable {K : ℕ → ℕ} {ι : ∀ j, Matrix (Fin (K j)) (Fin (K j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)}

private lemma Sq.mu (h : Sq P Ω K ι) (j) : MU P (K j) (es (ι j)) := es_mu (h.pos j) _ (h.mem j)

private lemma span_comm (h : MU P k e) (x : E →L[ℂ] E) {z : E →L[ℂ] E}
    (hz : z ∈ Submodule.span ℂ (Set.range e)) : z * Ex e x = Ex e x * z := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨p, rfl⟩ := hz; exact Ex_comm h x p
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | smul c z _ hz => rw [smul_mul_assoc, mul_smul_comm, hz]

private lemma ex0 (h : Sq P Ω K ι) {x : E →L[ℂ] E} (hx : x ∈ P) (h0 : tr Ω x = 0) :
    Tendsto (fun j => ‖(Ex (es (ι j)) x) Ω‖) atTop (𝓝 0) := by
  have adj : ∀ (y : E →L[ℂ] E) (ξ η : E), ⟪ξ, y η⟫_ℂ = ⟪(star y) ξ, η⟫_ℂ := fun y ξ η => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h1 : Tendsto (fun j => ‖(Ex (es (ι j)) x) Ω‖ ^ 2) atTop (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro g hg
    obtain ⟨T, hT⟩ := ulim g ‖x‖ (fun j => Ex (es (ι j)) x) (fun j => Ex_op (h.mu j) x)
    have comm : ∀ c : E →L[ℂ] E, (∀ᶠ j in (g : Filter ℕ), c * Ex (es (ι j)) x = Ex (es (ι j)) x * c) →
        c * T = T * c := by
      intro c hc
      ext η
      refine ext_inner_left ℂ fun ξ => ?_
      change ⟪ξ, c (T η)⟫_ℂ = ⟪ξ, T (c η)⟫_ℂ
      rw [adj]
      refine tendsto_nhds_unique (hT _ _) ((hT ξ (c η)).congr' ?_)
      filter_upwards [hc] with j hj
      rw [← adj]
      exact congrArg (fun y : E →L[ℂ] E => ⟪ξ, y η⟫_ℂ) hj.symm
    have hTP : T ∈ P := by
      rw [← SetLike.mem_coe, ← h.bic]
      intro c hc
      exact comm c (Eventually.of_forall fun j => (hc _ (Ex_mem (h.mu j) hx)).symm)
    obtain ⟨z, hz⟩ := h.irr T hTP fun i A => comm _ (by
      filter_upwards [hg (eventually_ge_atTop i)] with j hj
      obtain ⟨B, hB⟩ := h.mono i j hj A
      rw [hB]
      exact span_comm (h.mu j) x (es_span _ _))
    have h2 := hT (x Ω) Ω
    have h3 : ⟪x Ω, T Ω⟫_ℂ = 0 := by
      have : ⟪x Ω, Ω⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        change (starRingEnd ℂ) (tr Ω x) = 0
        rw [h0, map_zero]
      rw [hz, smul_apply, inner_smul_right]
      change z * ⟪x Ω, Ω⟫_ℂ = 0
      rw [this, mul_zero]
    rw [h3] at h2
    have h4 := h2.norm
    rw [norm_zero] at h4
    refine h4.congr fun j => ?_
    have h5 := Ex_nsq h.tc (h.mu j) hx
    rw [tr_star_mul] at h5
    rw [← h5, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun j => Real.sqrt_sq (norm_nonneg _)

private lemma bessel (hT : Tc P Ω) (h : MU P k e) (y : E →L[ℂ] E) :
    ∑ p, ‖tr Ω (star (e p) * y)‖ ^ 2 ≤ (k : ℝ)⁻¹ * ‖y Ω‖ ^ 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  have h1 : ∀ a b, tr Ω (e (a, a)) = tr Ω (e (b, b)) := by
    intro a b
    have a1 := hT.com _ (h.mem (a, b)) _ (h.mem (b, a))
    rwa [h.mul, h.mul, if_pos rfl, if_pos rfl] at a1
  have h2 : ∀ a, tr Ω (e (a, a)) = (k : ℂ)⁻¹ := by
    intro a
    have a1 := congrArg (tr Ω) h.one
    rw [map_sum, Finset.sum_congr rfl fun b _ => h1 b a, tr_one hT] at a1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a1
    exact eq_inv_of_mul_eq_one_right a1
  have hs : ((√(k : ℝ) : ℝ) : ℂ) * ((√(k : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]; simp
  have ho : Orthonormal ℂ (fun p : Fin k × Fin k => ((√(k : ℝ) : ℝ) : ℂ) • (e p) Ω) := by
    have h5 : ∀ a b, a ≠ b → tr Ω (e (a, b)) = 0 := by
      intro a b hab
      have a1 := hT.com _ (h.mem (a, a)) _ (h.mem (a, b))
      rwa [h.mul, h.mul, if_pos rfl, if_neg (Ne.symm hab), map_zero] at a1
    rw [orthonormal_iff_ite]
    rintro ⟨a, b⟩ ⟨c, d⟩
    rw [inner_smul_left, inner_smul_right, ← tr_star_mul, h.st, h.mul, Complex.conj_ofReal, ← mul_assoc, hs]
    by_cases hac : a = c
    · subst hac
      rw [if_pos rfl]
      by_cases hbd : b = d
      · subst hbd
        rw [if_pos rfl, h2, mul_inv_cancel₀ (kne h)]
      · rw [h5 _ _ hbd, mul_zero, if_neg (by simpa using hbd)]
    · rw [if_neg hac, map_zero, mul_zero, if_neg (by simp [hac])]
  have h3 := ho.sum_inner_products_le (y Ω) (s := Finset.univ)
  have h4 : ∀ p, ‖⟪((√(k : ℝ) : ℝ) : ℂ) • (e p) Ω, y Ω⟫_ℂ‖ ^ 2 = k * ‖tr Ω (star (e p) * y)‖ ^ 2 := by
    intro p
    rw [inner_smul_left, norm_mul, mul_pow, tr_star_mul]
    congr 1
    simp [Real.sq_sqrt hk.le]
  simp only [h4] at h3
  rw [← Finset.mul_sum] at h3
  rw [inv_mul_eq_div, le_div_iff₀ hk, mul_comm]
  exact h3

private lemma dq_le (h : Sq P Ω K ι) {x : E →L[ℂ] E} (hx : x ∈ P) (hx1 : ‖x‖ ≤ 1) (i : ℕ) :
    ∃ a : ℕ → ℝ, (∀ j, i ≤ j → dq Ω (es (ι j)) x ≤ a j) ∧
      ∃ L : ℝ, Tendsto a atTop (𝓝 L) ∧ L ≤ (K i : ℝ)⁻¹ := by
  set f := es (ι i) with hf
  have hi := h.mu i
  rw [← hf] at hi
  have hT := h.tc
  have sx := star_mem hx
  have hki : (0 : ℝ) < K i := by exact_mod_cast h.pos i
  refine ⟨fun j => (K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2, ?_, ?_⟩
  · intro j hj
    have hJ := h.mu j
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hm : star x * es (ι j) p * x ∈ P := mul_mem (mul_mem sx (hJ.mem p)) hx
    rw [← tower hJ hi (fun q => ?_) (star x * es (ι j) p * x)]
    · exact Ex_n2 hT hJ (Ex_mem hi hm)
    · obtain ⟨B, hB⟩ := h.mono i j hj (Matrix.single q.1 q.2 1)
      rw [hf, es, hB]
      exact es_span _ _
  · let z : Fin (K i) × Fin (K i) → (E →L[ℂ] E) := fun s => x * f s * star x
    have hz : ∀ s, z s ∈ P := fun s => mul_mem (mul_mem hx (hi.mem s)) sx
    have e1 : ∀ j, (((K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2 : ℝ) : ℂ) =
        (K i : ℂ)⁻¹ * ∑ s, tr Ω (Ex (es (ι j)) (z s) * (x * f s.swap * star x)) := by
      intro j
      have hJ := h.mu j
      push_cast
      have b1 : ∀ p, ((‖(Ex f (star x * es (ι j) p * x)) Ω‖ : ℂ)) ^ 2 =
          (K i : ℂ)⁻¹ * ∑ s, tr Ω ((es (ι j) p.swap * z s * es (ι j) p) * (x * f s.swap * star x)) := by
        intro p
        have hm : star x * es (ι j) p * x ∈ P := mul_mem (mul_mem sx (hJ.mem p)) hx
        have := Ex_nsq hT hi hm
        push_cast at this
        rw [this, Ex]
        simp only [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        rw [star_mul, star_mul, st' hJ, star_star]
        have a1 : star x * (es (ι j) p.swap * x) * (f s * (star x * es (ι j) p * x) * f s.swap) =
          star x * (es (ι j) p.swap * x * f s * star x * es (ι j) p * x * f s.swap) := by
          simp only [mul_assoc]
        rw [a1, hT.com _ sx _ (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hJ.mem _) hx)
          (hi.mem _)) sx) (hJ.mem _)) hx) (hi.mem _))]
        simp only [z, mul_assoc]
      simp only [b1]
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Ex_eq']
      simp only [smul_mul_assoc, map_smul, Finset.sum_mul, map_sum, smul_eq_mul]
    let L : ℂ := (K i : ℂ)⁻¹ * ∑ s, tr Ω (z s) * tr Ω (x * f s.swap * star x)
    have t1 : Tendsto (fun j => (((K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 L) := by
      simp only [e1]
      refine (tendsto_finsetSum _ fun s _ => ?_).const_mul _
      have hw : x * f s.swap * star x ∈ P := mul_mem (mul_mem hx (hi.mem _)) sx
      set w := x * f s.swap * star x
      have hz0 : z s - tr Ω (z s) • (1 : E →L[ℂ] E) ∈ P := sub_mem (hz s) (P.smul_mem (one_mem _) _)
      have t2 := ex0 h hz0 (by rw [map_sub, map_smul, tr_one hT]; simp)
      have t3 := t2.mul_const ‖w Ω‖
      rw [zero_mul] at t3
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) t3
      have hJ := h.mu j
      have a1 : tr Ω (Ex (es (ι j)) (z s) * w) - tr Ω (z s) * tr Ω w =
          tr Ω (Ex (es (ι j)) (z s - tr Ω (z s) • (1 : E →L[ℂ] E)) * w) := by
        have b1 : Ex (es (ι j)) (1 : E →L[ℂ] E) = 1 := by
          simp only [Ex, mul_one, sum_sq hJ]
          rw [smul_smul, inv_mul_cancel₀ (kne hJ), one_smul]
        rw [sub_eq_add_neg (z s), ← neg_smul, Ex_add, Ex_smul, b1, add_mul, map_add, smul_mul_assoc, one_mul,
          map_smul, smul_eq_mul]
        ring
      rw [a1]
      exact tr_le hT (Ex_mem hJ hz0) _
    have t2 : Tendsto (fun j => (K j : ℝ)⁻¹ * ∑ p, ‖(Ex f (star x * es (ι j) p * x)) Ω‖ ^ 2)
        atTop (𝓝 L.re) := by
      have := (Complex.continuous_re.tendsto _).comp t1
      simpa only [Function.comp_def, Complex.ofReal_re] using this
    refine ⟨L.re, t2, (Complex.re_le_norm _).trans ?_⟩
    have b1 : ∀ s, tr Ω (x * f s * star x) = tr Ω (star (f s.swap) * (star x * x)) := by
      intro s
      rw [mul_assoc, hT.com _ hx _ (mul_mem (hi.mem _) sx), mul_assoc, st' hi, Prod.swap_swap]
    have b2 : ∀ s, ‖tr Ω (z s) * tr Ω (x * f s.swap * star x)‖ ≤
        (‖tr Ω (star (f s.swap) * (star x * x))‖ ^ 2 + ‖tr Ω (star (f s) * (star x * x))‖ ^ 2) / 2 := by
      intro s
      rw [norm_mul, b1, b1, Prod.swap_swap]
      nlinarith [sq_nonneg (‖tr Ω (star (f s.swap) * (star x * x))‖ - ‖tr Ω (star (f s) * (star x * x))‖)]
    have b3 := bessel hT hi (star x * x)
    have b4 : ‖(star x * x) Ω‖ ≤ 1 := (nop hT _).trans (by
      rw [CStarRing.norm_star_mul_self]; exact mul_le_one₀ hx1 (norm_nonneg _) hx1)
    have b5 : ‖∑ s, tr Ω (z s) * tr Ω (x * f s.swap * star x)‖ ≤ (K i : ℝ)⁻¹ * ‖(star x * x) Ω‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => b2 s).trans ?_)
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        swap_sum (fun s => ‖tr Ω (star (f s) * (star x * x))‖ ^ 2)]
      linarith
    have b6 : (1 : ℝ) ≤ K i := by exact_mod_cast h.pos i
    have b7 : (K i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ b6
    have b8 : (0 : ℝ) ≤ (K i : ℝ)⁻¹ := by positivity
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc _ ≤ (K i : ℝ)⁻¹ * ((K i : ℝ)⁻¹ * ‖(star x * x) Ω‖ ^ 2) := mul_le_mul_of_nonneg_left b5 b8
      _ ≤ (K i : ℝ)⁻¹ * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul b7 (pow_le_one₀ (norm_nonneg _) b4) (by positivity) zero_le_one) b8
      _ = _ := by ring

private lemma dq0 (h : Sq P Ω K ι) {x : E →L[ℂ] E} (hx : x ∈ P) (hx1 : ‖x‖ ≤ 1) :
    Tendsto (fun j => dq Ω (es (ι j)) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨a, ha, L, hL, hLe⟩ := dq_le h hx hx1 n
  have h1 : L < ε := by
    refine hLe.trans_lt ?_
    have : ε⁻¹ < (K n : ℝ) := hn.trans_le (by exact_mod_cast h.big n)
    exact inv_lt_of_inv_lt₀ hε this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually_lt_const h1)
  refine ⟨max N n, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dq_nonneg _)]
  exact (ha j ((le_max_right _ _).trans hj)).trans_lt (hN j ((le_max_left _ _).trans hj))

/-! The induction on the word length. -/
private lemma Ex_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g) :
    Continuous fun x => Ex e (g x) := by
  unfold Ex
  exact Continuous.const_smul (continuous_finsetSum _ fun p _ => (continuous_const.mul hg).mul continuous_const)
    ((k : ℂ)⁻¹)

private lemma nn_cont {X : Type*} [TopologicalSpace X] {g : X → (E →L[ℂ] E)} (hg : Continuous g) :
    Continuous fun x => ‖(g x) Ω‖ := (hg.clm_apply continuous_const).norm

private lemma Gg_cont {X : Type*} [TopologicalSpace X] {g Y : X → (E →L[ℂ] E)} (hg : Continuous g)
    (hY : Continuous Y) (l) : Continuous fun x => Gg Ω e (g x) (Y x) l := by
  induction l generalizing Y with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [Gg]
    refine (nn_cont (Ex_cont ?_)).add (ih ((hY.mul ?_).mul continuous_const))
    · split_ifs
      exacts [hY, hY.mul hg.star]
    · unfold sg; split_ifs
      exacts [hg, hg.star]

private lemma io_uc (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (hι : ∀ A, ι A ∈ P) (u : UG k) :
    Uc P (ι (u : Matrix (Fin k) (Fin k) ℂ)) := by
  have h := Unitary.mem_iff.mp u.2
  exact ⟨hι _, by rw [← map_star, ← map_mul, h.1, map_one], by rw [← map_star, ← map_mul, h.2, map_one]⟩

private lemma step (hT : Tc P Ω) (ι : Matrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E)) (hι : ∀ A, ι A ∈ P)
    (hk : 0 < k) {x y : E →L[ℂ] E} (hx : x ∈ P) (hx1 : ‖x‖ ≤ 1) {l} (hl : Lt P ((true, y) :: l)) :
    ∫ u : UG k, ‖(Ex (es ι) (x * ev (ι u) ((true, y) :: l))) Ω‖ ^ 2 ∂(mu k) ≤
      ∫ u : UG k, Gg Ω (es ι) (ι u) (ι u * y) l ∂(mu k) +
        (((true, y) :: l).length : ℝ) * √√(dq Ω (es ι) (star x)) := by
  have h := es_mu hk ι hι
  have hy := hl (true, y) (by simp)
  have hl' : Lt P l := fun b hb => hl b (by simp [hb])
  set L := (true, y) :: l with hL
  set f := es ι with hf
  have ioc := io_cont ι
  let S : UG k → ℂ := fun u => (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
    Df Ω (x * f q.swap) (f p) (star x * f p.swap) L (ι u) (f q))
  have hS : ∫ u, S u ∂(mu k) = 0 := by
    simp only [S]
    have i1 : ∀ p q : Fin k × Fin k, Integrable (fun u : UG k =>
        Df Ω (x * f q.swap) (f p) (star x * f p.swap) L (ι u) (f q)) (mu k) := fun p q =>
      itg (Df_cont ioc _ _ _ _ _)
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ =>
      integrable_finsetSum _ fun q _ => i1 p q]
    have : ∀ p : Fin k × Fin k, ∫ u : UG k, ∑ q : Fin k × Fin k,
        Df Ω (x * f q.swap) (f p) (star x * f p.swap) L (ι u) (f q) ∂(mu k) = 0 := fun p => by
      rw [integral_finsetSum _ fun q _ => i1 p q]
      exact Finset.sum_eq_zero fun q _ => sd_unit ι _ _ _ _ _ _
    simp [this]
  have hSc : Continuous S := by
    refine continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun p _ =>
      continuous_finsetSum _ fun q _ => Df_cont ioc _ _ _ _ _))
  have key : ∀ u : UG k, ‖((‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 : ℝ) : ℂ) - S u‖ ≤
      Gg Ω f (ι u) (ι u * y) l + (L.length : ℝ) * √√(dq Ω f (star x)) := by
    intro u
    have hu := io_uc ι hι u
    set v := ι (u : Matrix (Fin k) (Fin k) ℂ)
    have hWP : x * ev v L ∈ P := mul_mem hx (ev_mem hu hl)
    have hW1 : ‖x * ev v L‖ ≤ 1 := mul_le1 hx1 (ev_le hu hl)
    set V := Ex f (star (x * ev v L)) with hV
    have hVP : V ∈ P := Ex_mem h (star_mem hWP)
    have hV1 : ‖V Ω‖ ≤ 1 := (Ex_n2 hT h (star_mem hWP)).trans ((nop hT _).trans (by rwa [norm_star]))
    have b1 := Rr_bound hT h hu hx hx1 hVP hV1 hl' (mul_mem hu.mem hy.1)
    have b2 := cross_bound hT h hu hx (ev_mem hu hl) (ev_le hu hl) hx hx1 hl
    have e1 : ((‖(Ex f (x * ev v L)) Ω‖ ^ 2 : ℝ) : ℂ) = tr Ω (x * ev v L * V) := by
      have a1 := Ex_nsq hT h (star_mem hWP)
      rw [star_star, ← Ex_star h, nstar hT (Ex_mem h hWP)] at a1
      rw [a1, Ex_star h]
    have e2 : (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
        tr Ω (x * f q.swap * dv v (f q) L * f p * star (ev v L) * (star x * f p.swap))) =
        tr Ω (x * ev v L * V) + tr Ω (x * Rr f v (v * y) l * V) := by
      have a1 : ∀ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
          tr Ω (x * f q.swap * dv v (f q) L * f p * star (ev v L) * (star x * f p.swap)) =
          (k : ℂ) * tr Ω (x * (ev v L + Rr f v (v * y) l) * (f p * star (x * ev v L) * f p.swap)) := by
        intro p
        have c1 := sum_dv1 h v y l
        have c2 : (k : ℂ) * tr Ω (x * (ev v L + Rr f v (v * y) l) * (f p * star (x * ev v L) * f p.swap)) =
            tr Ω (x * ((k : ℂ) • (ev v L + Rr f v (v * y) l)) * (f p * star (x * ev v L) * f p.swap)) := by
          simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
        rw [c2, ← c1, Finset.mul_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul]
        simp only [mul_assoc, hL]
      simp only [a1]
      rw [← Finset.mul_sum, inv_mul_cancel_left₀ (kne h), ← map_sum, ← Finset.mul_sum, ← smul_eq_mul,
        ← map_smul, ← mul_smul_comm, ← map_add]
      change tr Ω (x * (ev v L + Rr f v (v * y) l) * V) = _
      rw [mul_add, add_mul]
    have e3 : S u = tr Ω (x * ev v L * V) + tr Ω (x * Rr f v (v * y) l * V) -
        (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * ∑ p : Fin k × Fin k, ∑ q : Fin k × Fin k,
          tr Ω (x * f q.swap * ev v L * f p * star (x * dv v (star (f q)) L) * f p.swap)) := by
      rw [← e2]
      simp only [S, Df, Finset.sum_sub_distrib, mul_sub]
      congr 3
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul]
      simp only [mul_assoc]
      rfl
    rw [e1, e3]
    have e4 : ∀ a b c : ℂ, a - (a + b - c) = c - b := fun a b c => by ring
    rw [e4, add_comm (Gg _ _ _ _ _)]
    exact (norm_sub_le _ _).trans (add_le_add b2 b1)
  have hWc : Continuous fun u : UG k => ‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 :=
    (nn_cont (Ex_cont (continuous_const.mul (ev_cont ioc L)))).pow 2
  have hGc : Continuous fun u : UG k => Gg Ω f (ι u) (ι u * y) l :=
    Gg_cont ioc (ioc.mul continuous_const) l
  have hWc' : Continuous fun u : UG k => ((‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hWc
  have c1 : ((∫ u : UG k, ‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 ∂(mu k) : ℝ) : ℂ) =
      ∫ u : UG k, (((‖(Ex f (x * ev (ι u) L)) Ω‖ ^ 2 : ℝ) : ℂ) - S u) ∂(mu k) := by
    rw [integral_sub (itg hWc') (itg hSc), hS, sub_zero]
    exact (integral_ofReal (𝕜 := ℂ)).symm
  have c2 := norm_integral_le_of_norm_le ((itg hGc).add (integrable_const
    ((L.length : ℝ) * √√(dq Ω f (star x))))) (Eventually.of_forall key)
  rw [← c1, Complex.norm_real, integral_add' (itg hGc) (integrable_const _), integral_const] at c2
  simp only [probReal_univ, one_smul] at c2
  exact (le_abs_self _).trans c2

private lemma l1_of_l2 {f : ∀ j, UG (K j) → ℝ} (hc : ∀ j, Continuous (f j)) (h0 : ∀ j u, 0 ≤ f j u)
    (h : Tendsto (fun j => ∫ u, f j u ^ 2 ∂(mu (K j))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u, f j u ∂(mu (K j))) atTop (𝓝 0) := by
  have h1 := h.sqrt
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero (fun j => integral_nonneg (h0 j)) (fun j => Real.le_sqrt_of_sq_le ?_) h1
  set m := ∫ u, f j u ∂(mu (K j)) with hm
  have a1 : 0 ≤ ∫ u, (f j u ^ 2 - (2 * m) * f j u + m ^ 2) ∂(mu (K j)) := integral_nonneg fun u => by
    change 0 ≤ f j u ^ 2 - (2 * m) * f j u + m ^ 2
    nlinarith [sq_nonneg (f j u - m)]
  have i1 : Integrable (fun u => f j u ^ 2) (mu (K j)) := itg ((hc j).pow 2)
  have i2 : Integrable (fun u => 2 * m * f j u) (mu (K j)) := (itg (hc j)).const_mul (2 * m)
  have i3 : Integrable (fun u => f j u ^ 2 - 2 * m * f j u) (mu (K j)) := i1.sub i2
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hm,
    integral_const] at a1
  simp only [probReal_univ, one_smul] at a1
  nlinarith

private def G2 (Ω : E) (ι : ∀ j, Matrix (Fin (K j)) (Fin (K j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E))
    (x : E →L[ℂ] E) (l : List (Bool × (E →L[ℂ] E))) : Prop :=
  Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (x * ev (ι j u) l)) Ω‖ ^ 2 ∂(mu (K j))) atTop (𝓝 0)

private lemma G2.l1 {x l} (h : G2 Ω ι x l) :
    Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (x * ev (ι j u) l)) Ω‖ ∂(mu (K j))) atTop (𝓝 0) :=
  l1_of_l2 (fun j => nn_cont (Ex_cont (continuous_const.mul (ev_cont (io_cont (ι j)) l))))
    (fun _ _ => norm_nonneg _) h

private lemma gg0 {y : E →L[ℂ] E} (l p : List (Bool × (E →L[ℂ] E)))
    (H : ∀ p' a s, p ++ l = p' ++ a :: s → Tendsto (fun j => ∫ u : UG (K j),
      ‖(Ex (es (ι j)) (if a.1 then ev (ι j u) ((true, y) :: p') else ev (ι j u) ((true, y) :: p') * star (ι j u))) Ω‖
        ∂(mu (K j))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u : UG (K j), Gg Ω (es (ι j)) (ι j u) (ev (ι j u) ((true, y) :: p)) l ∂(mu (K j)))
      atTop (𝓝 0) := by
  induction l generalizing p with
  | nil => simp [Gg]
  | cons a l ih =>
    have h1 := H p a l rfl
    have h2 := ih (p ++ [a]) fun p' b s hs => H p' b s (by rw [← hs]; simp)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun j => ?_
    have c0 := ev_cont (io_cont (ι j)) ((true, y) :: p)
    rw [← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [Gg]
      congr 2
      rw [← List.cons_append, ev_append]
      simp [ev, mul_assoc]
    · refine itg (nn_cont (Ex_cont ?_))
      split_ifs
      exacts [c0, c0.mul (io_cont (ι j)).star]
    · exact itg (Gg_cont (io_cont (ι j)) (ev_cont (io_cont (ι j)) _) l)

private lemma flip2 (x : E →L[ℂ] E) (l) (h : G2 Ω ι x (l.map fun a => (!a.1, a.2))) : G2 Ω ι x l := by
  refine h.congr fun j => ?_
  have hc : Continuous fun u : UG (K j) => ‖(Ex (es (ι j)) (x * ev (ι j u) l)) Ω‖ ^ 2 :=
    (nn_cont (Ex_cont (continuous_const.mul (ev_cont (io_cont (ι j)) _)))).pow 2
  rw [← int_inv hc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have e1 : ι j ((u⁻¹ : UG (K j)) : Matrix (Fin (K j)) (Fin (K j)) ℂ) = star (ι j u) := by
    rw [← map_star]; rfl
  change ‖(Ex (es (ι j)) (x * ev (ι j u) (l.map fun a => (!a.1, a.2)))) Ω‖ ^ 2 =
    ‖(Ex (es (ι j)) (x * ev (ι j ((u⁻¹ : UG (K j)) : Matrix (Fin (K j)) (Fin (K j)) ℂ)) l)) Ω‖ ^ 2
  rw [e1, ← ev_flip (star (ι j u)) l, star_star]

private def Adm (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : Prop :=
  l.IsChain fun a b => a.1 ≠ b.1 → tr Ω a.2 = 0

private lemma main_ind (h : Sq P Ω K ι) (n : ℕ) : ∀ l, l.length = n → l ≠ [] → Adm Ω l → Lt P l →
    ∀ x ∈ P, ‖x‖ ≤ 1 → G2 Ω ι x l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have pos : ∀ y l, (l.length + 1 = n) → Adm Ω ((true, y) :: l) → Lt P ((true, y) :: l) →
      ∀ x ∈ P, ‖x‖ ≤ 1 → G2 Ω ι x ((true, y) :: l) := by
    intro y l hn hadm hl x hx hx1
    have hy := hl (true, y) (by simp)
    have g0 := gg0 (Ω := Ω) (ι := ι) (y := y) l [] (by
      intro p' a s hs
      rw [List.nil_append] at hs
      have hlen : p'.length < l.length := by rw [hs]; simp
      have hpre : (true, y) :: l = ((true, y) :: p') ++ (a :: s) := by rw [hs]; rfl
      have hlp : Lt P ((true, y) :: p') := fun b hb => hl b (by rw [hpre]; exact List.mem_append_left _ hb)
      have hap : Adm Ω ((true, y) :: p') := by
        have := hadm; rw [hpre] at this; exact List.IsChain.left_of_append this
      cases ha : a.1
      · simp only [Bool.false_eq_true, if_false]
        have e1 : ∀ j (u : UG (K j)), Ex (es (ι j)) (ev (ι j u) ((true, y) :: p') * star (ι j u)) =
            Ex (es (ι j)) (y * ev (ι j u) p') := by
          intro j u
          have hu := io_uc (ι j) (h.mem j) u
          have a1 : ev (ι j u) ((true, y) :: p') * star (ι j u) =
              ι j u * (y * ev (ι j u) p' * star (ι j u)) := by
            simp only [ev, sg, if_true, mul_assoc]
          rw [a1, Ex_com (h.mu j) (es_span _ _), mul_assoc, hu.l, mul_one]
        simp only [e1]
        by_cases hp : p' = []
        · subst hp
          have a2 : tr Ω y = 0 := by
            have := hadm
            rw [hs] at this
            have h2 := (List.isChain_cons_cons.mp this).1
            exact h2 (by simp [ha])
          simpa [ev] using ex0 h hy.1 a2
        · exact (ih p'.length (by omega) p' rfl hp (List.IsChain.tail hap)
            (fun b hb => hlp b (by simp [hb])) y hy.1 hy.2).l1
      · simp only [if_true]
        have := (ih (p'.length + 1) (by omega) ((true, y) :: p') (by simp) (by simp) hap hlp 1 (one_mem _)
          ContinuousLinearMap.norm_id_le).l1
        simpa only [one_mul] using this)
    have d0 := ((dq0 h (star_mem hx) (by rwa [norm_star])).sqrt.sqrt).const_mul
      (((true, y) :: l).length : ℝ)
    rw [Real.sqrt_zero, Real.sqrt_zero, mul_zero] at d0
    have t := g0.add d0
    rw [add_zero] at t
    refine squeeze_zero (fun j => integral_nonneg fun u => by positivity) (fun j => ?_) t
    have := step h.tc (ι j) (h.mem j) (h.pos j) hx hx1 hl
    simpa [ev, sg] using this
  intro l hn hne hadm hl x hx hx1
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨s, y⟩ := a
  cases s
  · refine flip2 x _ ?_
    have hadm' : Adm Ω (((false, y) :: l).map fun a => (!a.1, a.2)) := by
      unfold Adm
      rw [List.isChain_map]
      refine List.IsChain.imp ?_ hadm
      intro a b hab hne'
      exact hab (by simpa using hne')
    have hl' : Lt P (((false, y) :: l).map fun a => (!a.1, a.2)) := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact hl c hc
    rw [List.map_cons] at hadm' hl' ⊢
    exact pos y _ (by simpa using hn) hadm' hl' x hx hx1
  · exact pos y l (by simpa using hn) hadm hl x hx hx1

/-! From words in one unitary to alternating words, and the diagonal choice. -/
private def cj (u : E →L[ℂ] E) (a : Bool × (E →L[ℂ] E)) : E →L[ℂ] E :=
  if a.1 then u * a.2 * star u else a.2

private def vv (u : E →L[ℂ] E) (l : List (Bool × (E →L[ℂ] E))) : E →L[ℂ] E := (l.map (cj u)).prod

private lemma vv_cons (u : E →L[ℂ] E) (a l) : vv u (a :: l) = cj u a * vv u l := by simp [vv]

private def cw : List (Bool × (E →L[ℂ] E)) → (E →L[ℂ] E) × List (Bool × (E →L[ℂ] E))
  | [] => (1, [])
  | (false, x) :: l => (x * (cw l).1, (cw l).2)
  | (true, y) :: l => (1, (true, y) :: (false, (cw l).1) :: (cw l).2)

private lemma vv_cw (u : E →L[ℂ] E) (l) : vv u l = (cw l).1 * ev u (cw l).2 := by
  induction l with
  | nil => simp [vv, cw, ev]
  | cons a l ih =>
    obtain ⟨s, x⟩ := a
    rw [vv_cons, ih]
    cases s <;> simp [cw, cj, ev, sg, mul_assoc]

private lemma cw_lt {l} (hl : Lt P l) : ((cw l).1 ∈ P ∧ ‖(cw l).1‖ ≤ 1) ∧ Lt P (cw l).2 := by
  induction l with
  | nil => exact ⟨⟨one_mem _, ContinuousLinearMap.norm_id_le⟩, fun b hb => by simp [cw] at hb⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨h1, h2⟩ := ih fun b hb => hl b (by simp [hb])
    obtain ⟨s, x⟩ := a
    cases s
    · exact ⟨⟨mul_mem ha.1 h1.1, mul_le1 ha.2 h1.2⟩, h2⟩
    · refine ⟨⟨one_mem _, ContinuousLinearMap.norm_id_le⟩, fun b hb => ?_⟩
      simp only [cw, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      exacts [ha, h1, h2 b hb]

private lemma cw_adm {l : List (Bool × (E →L[ℂ] E))} (hc : l.IsChain fun a b => a.1 ≠ b.1)
    (h0 : ∀ a ∈ l, tr Ω a.2 = 0) :
    Adm Ω (cw l).2 ∧ ((∃ x m, l = (false, x) :: m) → tr Ω (cw l).1 = 0) ∧
      ((∀ x m, l ≠ (false, x) :: m) → (cw l).1 = 1) ∧ (l = [] → (cw l).2 = []) := by
  induction l with
  | nil => exact ⟨List.IsChain.nil, by simp, fun _ => rfl, fun _ => rfl⟩
  | cons a l ih =>
    have ha := h0 a (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := ih (List.IsChain.tail hc) fun b hb => h0 b (by simp [hb])
    obtain ⟨s, x⟩ := a
    cases s
    · refine ⟨h1, fun _ => ?_, fun h => absurd rfl (h x l), by simp⟩
      have : (cw l).1 = 1 := by
        refine h3 fun y m hm => ?_
        rw [hm] at hc
        exact (List.isChain_cons_cons.mp hc).1 rfl
      change tr Ω (x * (cw l).1) = 0
      rw [this, mul_one]; exact ha
    · refine ⟨?_, by simp, fun _ => rfl, by simp⟩
      change List.IsChain _ ((true, x) :: (false, (cw l).1) :: (cw l).2)
      refine List.isChain_cons_cons.mpr ⟨fun _ => ha, ?_⟩
      cases l with
      | nil => exact List.isChain_singleton _
      | cons b m =>
        have h5 : tr Ω (cw (b :: m)).1 = 0 := by
          refine h2 ⟨b.2, m, ?_⟩
          have := (List.isChain_cons_cons.mp hc).1
          obtain ⟨t, y⟩ := b
          cases t
          · rfl
          · exact absurd rfl this
        unfold Adm at h1
        cases hq : (cw (b :: m)).2 with
        | nil => exact List.isChain_singleton _
        | cons c q => exact List.isChain_cons_cons.mpr ⟨fun _ => h5, hq ▸ h1⟩

private lemma vv_good (h : Sq P Ω K ι) {l : List (Bool × (E →L[ℂ] E))} (hne : l ≠ [])
    (hc : l.IsChain fun a b => a.1 ≠ b.1) (h0 : ∀ a ∈ l, tr Ω a.2 = 0) (hl : Lt P l) :
    Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (vv (ι j u) l)) Ω‖ ^ 2 ∂(mu (K j))) atTop (𝓝 0) := by
  simp only [vv_cw]
  obtain ⟨⟨m1, m2⟩, m3⟩ := cw_lt hl
  obtain ⟨a1, a2, -, -⟩ := cw_adm hc h0
  by_cases hq : (cw l).2 = []
  · have h1 : tr Ω (cw l).1 = 0 := by
      refine a2 ?_
      obtain ⟨⟨s, x⟩, m, rfl⟩ := List.exists_cons_of_ne_nil hne
      cases s
      · exact ⟨x, m, rfl⟩
      · simp [cw] at hq
    have h2 := (ex0 h m1 h1).pow 2
    simpa [hq, ev] using h2
  · exact main_ind h _ _ rfl hq a1 m3 _ m1 m2

private lemma cj_mem {u : E →L[ℂ] E} (hu : Uc P u) {a : Bool × (E →L[ℂ] E)} (ha : a.2 ∈ P) : cj u a ∈ P := by
  unfold cj; split_ifs
  exacts [mul_mem (mul_mem hu.mem ha) (star_mem hu.mem), ha]

private lemma cj_le {u : E →L[ℂ] E} (hu : Uc P u) (a : Bool × (E →L[ℂ] E)) : ‖cj u a‖ ≤ ‖a.2‖ := by
  unfold cj; split_ifs
  · calc _ ≤ ‖u‖ * ‖a.2‖ * ‖star u‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖a.2‖ * 1 := by
        have := hu.nle
        rw [norm_star]; gcongr
      _ = _ := by ring
  · exact le_rfl

private lemma cj_n2 (hT : Tc P Ω) {u : E →L[ℂ] E} (hu : Uc P u) {a : Bool × (E →L[ℂ] E)} (ha : a.2 ∈ P) :
    ‖(cj u a) Ω‖ ≤ ‖a.2 Ω‖ := by
  unfold cj; split_ifs
  · rw [mul_assoc]
    refine (nml _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.nle).trans ?_)
    exact (nmr hT ha (star_mem hu.mem)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_star]; exact hu.nle))
  · exact le_rfl

private lemma vv_mem {u : E →L[ℂ] E} (hu : Uc P u) {l : List (Bool × (E →L[ℂ] E))} (hl : ∀ a ∈ l, a.2 ∈ P) :
    vv u l ∈ P := by
  induction l with
  | nil => simpa [vv] using one_mem P
  | cons a l ih =>
    rw [vv_cons]
    exact mul_mem (cj_mem hu (hl a (by simp))) (ih fun b hb => hl b (by simp [hb]))

private lemma vv_bdd (l : List (Bool × (E →L[ℂ] E))) : ∃ M : ℝ, 0 < M ∧ ∀ u, Uc P u → ‖vv u l‖ ≤ M := by
  induction l with
  | nil => exact ⟨1, one_pos, fun u _ => (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E) : ‖(1 : E →L[ℂ] E)‖ ≤ 1)⟩
  | cons a l ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨(1 + ‖a.2‖) * M, by positivity, fun u hu => ?_⟩
    rw [vv_cons]
    refine (norm_mul_le _ _).trans (mul_le_mul ((cj_le hu a).trans (by linarith)) (h u hu) (norm_nonneg _) (by positivity))

private lemma cj_sub (u : E →L[ℂ] E) (s : Bool) (x y : E →L[ℂ] E) :
    cj u (s, x) - cj u (s, y) = cj u (s, x - y) := by
  unfold cj; cases s <;> simp [mul_sub, sub_mul]

private lemma approx (hT : Tc P Ω) {t : Type*} (d : t → (E →L[ℂ] E)) (hd : ∀ i, d i ∈ P)
    (hden : ∀ x ∈ P, tr Ω x = 0 → ∀ ε : ℝ, 0 < ε → ∃ i, ‖(x - d i) Ω‖ < ε)
    (l : List (Bool × (E →L[ℂ] E))) (hl : ∀ a ∈ l, a.2 ∈ P ∧ tr Ω a.2 = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ w : List (Bool × t), w.map Prod.fst = l.map Prod.fst ∧
      ∀ u, Uc P u → ‖(vv u l - vv u (w.map fun a => (a.1, d a.2))) Ω‖ ≤ ε := by
  induction l with
  | nil => exact fun ε hε => ⟨[], rfl, fun u _ => by simpa using hε.le⟩
  | cons a l ih =>
    intro ε hε
    have ha := hl a (by simp)
    have hl' : ∀ a ∈ l, a.2 ∈ P ∧ tr Ω a.2 = 0 := fun b hb => hl b (by simp [hb])
    have hp : 0 < 1 + ‖a.2‖ := by positivity
    obtain ⟨w, hw, h1⟩ := ih hl' (ε / 2 / (1 + ‖a.2‖)) (by positivity)
    obtain ⟨M, hM, h2⟩ := vv_bdd (P := P) (w.map fun a => (a.1, d a.2))
    obtain ⟨i, hi⟩ := hden a.2 ha.1 ha.2 (ε / 2 / M) (by positivity)
    refine ⟨(a.1, i) :: w, by simp [hw], fun u hu => ?_⟩
    rw [List.map_cons, vv_cons, vv_cons]
    set A := vv u l
    set B := vv u (w.map fun a => (a.1, d a.2)) with hB
    have hBm : B ∈ P := vv_mem hu fun b hb => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      exact hd _
    have hs : a.2 - d i ∈ P := sub_mem ha.1 (hd i)
    have e1 : cj u a * A - cj u (a.1, d i) * B = cj u a * (A - B) + cj u (a.1, a.2 - d i) * B := by
      rw [← cj_sub, mul_sub, sub_mul]; abel
    rw [e1, add_apply]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(cj u a * (A - B)) Ω‖ ≤ ε / 2 := by
      refine (nml _ _).trans ?_
      calc _ ≤ (1 + ‖a.2‖) * (ε / 2 / (1 + ‖a.2‖)) :=
            mul_le_mul ((cj_le hu a).trans (by linarith)) (h1 u hu) (norm_nonneg _) hp.le
        _ = _ := by field_simp
    have t2 : ‖(cj u (a.1, a.2 - d i) * B) Ω‖ ≤ ε / 2 := by
      refine (nmr hT (cj_mem hu hs) hBm).trans ?_
      calc _ ≤ (ε / 2 / M) * M :=
            mul_le_mul ((cj_n2 hT hu hs).trans hi.le) (h2 u hu) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    linarith

private def hat (x : E →L[ℂ] E) : E →L[ℂ] E := ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x

private lemma hat_le (x : E →L[ℂ] E) : ‖hat x‖ ≤ 1 := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  rw [hat, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
  linarith

private lemma vv_hat (l : List (Bool × (E →L[ℂ] E))) :
    ∃ c : ℂ, ∀ u, vv u l = c • vv u (l.map fun a => (a.1, hat a.2)) := by
  induction l with
  | nil => exact ⟨1, fun u => by simp⟩
  | cons a l ih =>
    obtain ⟨c, hc⟩ := ih
    have hp : ((1 + ‖a.2‖ : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + ‖a.2‖ := by positivity
      exact_mod_cast this.ne'
    refine ⟨((1 + ‖a.2‖ : ℝ) : ℂ) * c, fun u => ?_⟩
    rw [List.map_cons, vv_cons, vv_cons, hc u]
    have : cj u a = ((1 + ‖a.2‖ : ℝ) : ℂ) • cj u (a.1, hat a.2) := by
      unfold cj hat
      split_ifs
      · simp only [mul_smul_comm, smul_mul_assoc]
        rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
      · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    rw [this, smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma pick (h : Sq P Ω K ι) (f : ℕ → List (Bool × (E →L[ℂ] E)))
    (hf : ∀ n, f n ≠ [] → ((f n).IsChain fun a b => a.1 ≠ b.1) →
      Tendsto (fun j => ∫ u : UG (K j), ‖(Ex (es (ι j)) (vv (ι j u) (f n))) Ω‖ ^ 2 ∂(mu (K j))) atTop (𝓝 0))
    (n : ℕ) : ∃ (j : ℕ) (u : UG (K j)), ∀ i ≤ n, f i ≠ [] → ((f i).IsChain fun a b => a.1 ≠ b.1) →
      ‖(Ex (es (ι j)) (vv (ι j u) (f i))) Ω‖ ^ 2 < 1 / ((n : ℝ) + 1) := by
  classical
  let G : ℕ → ∀ j, UG (K j) → ℝ := fun i j u =>
    if f i ≠ [] ∧ ((f i).IsChain fun a b => a.1 ≠ b.1) then ‖(Ex (es (ι j)) (vv (ι j u) (f i))) Ω‖ ^ 2 else 0
  have hG0 : ∀ i j u, 0 ≤ G i j u := fun i j u => by
    simp only [G]; split_ifs <;> positivity
  have hGc : ∀ i j, Continuous (G i j) := fun i j => by
    by_cases hi : f i ≠ [] ∧ ((f i).IsChain fun a b => a.1 ≠ b.1)
    · simp only [G, if_pos hi, vv_cw]
      exact (nn_cont (Ex_cont (continuous_const.mul (ev_cont (io_cont (ι j)) _)))).pow 2
    · simp only [G, if_neg hi]; exact continuous_const
  have h1 : Tendsto (fun j => ∑ i ∈ Finset.range (n + 1), ∫ u, G i j u ∂(mu (K j))) atTop (𝓝 0) := by
    have : Tendsto (fun j => ∑ i ∈ Finset.range (n + 1), ∫ u, G i j u ∂(mu (K j))) atTop
        (𝓝 (∑ i ∈ Finset.range (n + 1), 0)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hi : f i ≠ [] ∧ ((f i).IsChain fun a b => a.1 ≠ b.1)
      · simp only [G, if_pos hi]; exact hf i hi.1 hi.2
      · simp only [G, if_neg hi, integral_zero]; exact tendsto_const_nhds
    simpa using this
  obtain ⟨j, hj⟩ := (h1.eventually_lt_const (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)).exists
  rw [← integral_finsetSum _ fun i _ => itg (hGc i j)] at hj
  obtain ⟨u, hu⟩ := exists_le_integral (μ := mu (K j))
    (f := fun u => ∑ i ∈ Finset.range (n + 1), G i j u)
    (integrable_finsetSum _ fun i _ => itg (hGc i j))
  refine ⟨j, u, fun i hi hne hc => ?_⟩
  have h2 : G i j u ≤ ∑ i ∈ Finset.range (n + 1), G i j u :=
    Finset.single_le_sum (f := fun i => G i j u) (fun i _ => hG0 i j u) (Finset.mem_range.mpr (by omega))
  have h3 : G i j u = ‖(Ex (es (ι j)) (vv (ι j u) (f i))) Ω‖ ^ 2 := by
    simp only [G]; rw [if_pos ⟨hne, hc⟩]
  rw [← h3]
  exact (h2.trans hu).trans_lt hj

private lemma exists_seq [TopologicalSpace.SeparableSpace E] (h : Sq P Ω K ι) :
    ∃ v : ℕ → (E →L[ℂ] E), (∀ n, ∃ j, ∃ u : UG (K j), v n = ι j u) ∧
      ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
        (∀ a ∈ l, a.2 ∈ P ∧ tr Ω a.2 = 0) → Tendsto (fun n => tr Ω (vv (v n) l)) atTop (𝓝 0) := by
  have hT := h.tc
  let s : Set E := {ξ | ∃ x ∈ P, tr Ω x = 0 ∧ x Ω = ξ}
  obtain ⟨t, hts, htc, htd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace s).exists_countable_dense_subset
  have : Countable t := htc.to_subtype
  have hd0 : ∀ i : t, ∃ x ∈ P, tr Ω x = 0 ∧ x Ω = i := fun i => hts i.2
  choose d hdP hd0 hdi using hd0
  have hden : ∀ x ∈ P, tr Ω x = 0 → ∀ ε : ℝ, 0 < ε → ∃ i, ‖(x - d i) Ω‖ < ε := by
    intro x hx hx0 ε hε
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp (htd ⟨x, hx, hx0, rfl⟩) ε hε
    refine ⟨⟨y, hy⟩, ?_⟩
    rwa [sub_apply, hdi, ← dist_eq_norm]
  obtain ⟨g, hg⟩ := exists_surjective_nat (List (Bool × t))
  let f : ℕ → List (Bool × (E →L[ℂ] E)) := fun n => (g n).map fun a => (a.1, hat (d a.2))
  have hf := pick h f fun n hne hc => vv_good h hne hc
    (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      simp [hat, hd0])
    (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨P.smul_mem (hdP _) _, hat_le _⟩)
  choose j u hu using hf
  refine ⟨fun n => ι (j n) (u n), fun n => ⟨j n, u n, rfl⟩, fun l hne hc hl => ?_⟩
  have uc : ∀ n, Uc P (ι (j n) (u n)) := fun n => io_uc _ (h.mem _) _
  have key : ∀ w : List (Bool × t), w ≠ [] → w.IsChain (fun a b => a.1 ≠ b.1) →
      Tendsto (fun n => tr Ω (vv (ι (j n) (u n)) (w.map fun a => (a.1, d a.2)))) atTop (𝓝 0) := by
    intro w hw hwc
    obtain ⟨c, hc⟩ := vv_hat (w.map fun a => (a.1, d a.2))
    obtain ⟨i, rfl⟩ := hg w
    simp only [hc, List.map_map]
    have e1 : ((g i).map ((fun a : Bool × (E →L[ℂ] E) => (a.1, hat a.2)) ∘ fun a => (a.1, d a.2))) = f i := rfl
    rw [e1]
    simp only [map_smul, smul_eq_mul]
    rw [← mul_zero c]
    refine Tendsto.const_mul c ?_
    have t0 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
      rwa [Real.sqrt_zero] at this
    refine squeeze_zero_norm' ?_ t0
    filter_upwards [eventually_ge_atTop i] with n hn
    refine (tr_le_Ex hT (h.mu (j n)) (vv_mem (uc n) fun a ha => ?_)).trans
      (Real.le_sqrt_of_sq_le (hu n i hn (by simpa [f] using hw) ?_).le)
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact P.smul_mem (hdP _) _
    · simp only [f]; rw [List.isChain_map]; exact hwc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw, hwa⟩ := approx hT d hdP hden l hl (ε / 2) (by positivity)
  have hwne : w ≠ [] := by
    rintro rfl
    apply hne
    have := congrArg List.length hw
    simpa using this.symm
  have hwc : w.IsChain (fun a b => a.1 ≠ b.1) := by
    have h1 : (l.map Prod.fst).IsChain (fun a b => a ≠ b) := (List.isChain_map Prod.fst).mpr hc
    rw [← hw] at h1
    exact (List.isChain_map Prod.fst).mp h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (key w hwne hwc) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 := (tr_le1 hT _).trans (hwa _ (uc n))
  rw [map_sub] at h2
  have h3 := norm_add_le (tr Ω (vv (ι (j n) (u n)) l) - tr Ω (vv (ι (j n) (u n)) (w.map fun a => (a.1, d a.2))))
    (tr Ω (vv (ι (j n) (u n)) (w.map fun a => (a.1, d a.2))))
  rw [sub_add_cancel] at h3
  linarith

private theorem fin [TopologicalSpace.SeparableSpace E] (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ cofinite)
    (P R : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P) (hRP : R ≤ P) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hR : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R)
    (hirr : ∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ z : ℂ, x = z • (1 : E →L[ℂ] E)) :
    ∃ u : lp (fun _ : ℕ => E →L[ℂ] E) ⊤, (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) ∧
    ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ R) ∧ (a.1 = false → a.2 ∈ P) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      Tendsto (fun n => ⟪(l.map (fun a => if a.1 then u n * a.2 * star (u n) else a.2)).prod Ω, Ω⟫_ℂ)
        (ω : Filter ℕ) (nhds 0) := by
  have cn : ∀ x : E →L[ℂ] E, ⟪x Ω, Ω⟫_ℂ = (starRingEnd ℂ) (tr Ω x) := fun x => (inner_conj_symm _ _).symm
  have hFR : ∀ j, F j ≤ R := by
    intro j x hx
    change x ∈ (R : Set (E →L[ℂ] E))
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  choose k hk g using fun j => hFm (j + 1)
  let g' := fun j => (g j).some
  let ι : ∀ j, Matrix (Fin (k j)) (Fin (k j)) ℂ →⋆ₐ[ℂ] (E →L[ℂ] E) := fun j =>
    (F (j + 1)).subtype.comp ((g' j).symm : Matrix (Fin (k j)) (Fin (k j)) ℂ →⋆ₐ[ℂ] F (j + 1))
  have hιm : ∀ j A, ι j A ∈ F (j + 1) := fun j A => ((g' j).symm A).2
  have hιs : ∀ j x, x ∈ F (j + 1) → ∃ B, x = ι j B := fun j x hx =>
    ⟨g' j ⟨x, hx⟩, by
      change x = ((g' j).symm (g' j ⟨x, hx⟩) : E →L[ℂ] E)
      rw [StarAlgEquiv.symm_apply_apply]⟩
  have hS : Sq P Ω k ι :=
    { tc := ⟨hΩ, fun x hx y hy => by
        have := htr x hx y hy
        rw [cn, cn] at this
        exact (starRingEnd ℂ).injective this⟩
      bic := hP
      mem := fun j A => hRP (hFR _ (hιm j A))
      mono := fun i j hij A => hιs j _ (hF (by omega) (hιm i A))
      big := fun j => (Nat.le_succ j).trans (hk j)
      pos := fun j => (Nat.succ_pos j).trans_le (hk j)
      irr := fun x hx hc => hirr x hx fun y hy => by
        have hy' : y ∈ Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) := by rw [hR]; exact hy
        refine (hy' x fun m hm => ?_).symm
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
        obtain ⟨B, rfl⟩ := hιs j m (hF (Nat.le_succ j) hj)
        exact hc j B }
  obtain ⟨v, hv, hlim⟩ := exists_seq hS
  have uc : ∀ n, Uc P (v n) := fun n => by
    obtain ⟨j, u, hu⟩ := hv n
    rw [hu]; exact io_uc _ (hS.mem _) _
  refine ⟨⟨v, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact (uc n).nle⟩⟩, fun n => ⟨?_, (uc n).l, (uc n).r⟩, ?_⟩
  · obtain ⟨j, u, hu⟩ := hv n
    change v n ∈ R
    rw [hu]; exact hFR _ (hιm _ _)
  · intro l hne hc hl
    have h1 := hlim l hne hc fun a ha => by
      obtain ⟨a1, a2, a3⟩ := hl a ha
      refine ⟨?_, ?_⟩
      · cases hb : a.1
        exacts [a2 hb, hRP (a1 hb)]
      · rw [cn] at a3
        exact (map_eq_zero _).mp a3
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    rw [map_zero] at h2
    refine (h2.mono_left (hω.trans_eq Nat.cofinite_eq_atTop)).congr fun n => ?_
    exact (cn _).symm

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro E _ _ _ _ ω hω O P R F Ω hΩ htr _ hP hRP hF hFm hR hirr
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2.fin ω hω P R F Ω hΩ htr hP hRP hF hFm hR hirr

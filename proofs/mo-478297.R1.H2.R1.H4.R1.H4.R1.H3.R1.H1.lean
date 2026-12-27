import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Hilbert ultrapower construction adapted from OpenAI Math, Apache-2.0.

noncomputable section
open Filter Topology UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ω : Ultrafilter ℕ)

/-- Bounded scalar families have a genuine ultralimit. -/
theorem UHlim (f : ℕ → ℂ) (C : ℝ) (hC : ∀ i, ‖f i‖ ≤ C) : Tendsto f ω (𝓝 (limUnder ω.1 f)) :=
  tendsto_nhds_limUnder (((isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (ω.map f)
    (tendsto_principal.2 (.of_forall fun i => by simpa using hC i))).imp fun _ h => h.2)

-- Bounded vector families, equipped below with the ultralimit semi-inner product.
variable (E) in
def UPH (_ : Ultrafilter ℕ) := lp (fun _ : ℕ => E) ⊤

instance : AddCommGroup (UPH E ω) := inferInstanceAs (AddCommGroup (lp _ ⊤))
instance : Module ℂ (UPH E ω) := inferInstanceAs (Module ℂ (lp _ ⊤))

theorem UHinner (x y : UPH E ω) :
    Tendsto (fun i => inner ℂ (x.1 i) (y.1 i)) ω
      (𝓝 (limUnder ω.1 fun i => inner ℂ (x.1 i) (y.1 i))) :=
  UHlim ω _ _ fun i => (norm_inner_le_norm _ _).trans (mul_le_mul
    (lp.norm_apply_le_norm (by simp) x i) (lp.norm_apply_le_norm (by simp) y i)
    (norm_nonneg _) (norm_nonneg _))

def UHcore : PreInnerProductSpace.Core ℂ (UPH E ω) where
  inner x y := limUnder ω.1 fun i => inner ℂ (x.1 i) (y.1 i)
  conj_inner_symm x y := tendsto_nhds_unique ((UHinner ω y x).star.congr
    fun i => inner_conj_symm (x.1 i) (y.1 i)) (UHinner ω x y)
  re_inner_nonneg x := ge_of_tendsto' ((RCLike.continuous_re.tendsto _).comp (UHinner ω x x))
    fun _ => inner_self_nonneg
  add_left x y z := tendsto_nhds_unique (UHinner ω _ z)
    (((UHinner ω x z).add (UHinner ω y z)).congr fun i => (inner_add_left _ _ _).symm)
  smul_left x y r := tendsto_nhds_unique (UHinner ω _ y)
    (((UHinner ω x y).const_mul _).congr fun i => (inner_smul_left _ _ _).symm)

instance : SeminormedAddCommGroup (UPH E ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := UHcore ω)

instance : InnerProductSpace ℂ (UPH E ω) := .ofCore (UHcore ω)

/-- The seminorm is exactly the ultralimit of pointwise norms. -/
theorem UHnorm (x : UPH E ω) : Tendsto (fun i => ‖x.1 i‖) ω (𝓝 ‖x‖) :=
  ((RCLike.continuous_re.tendsto _).comp (UHinner ω x x)).sqrt.congr
    fun _ => (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm

-- The Hilbert ultraproduct: the Hausdorff completion of bounded families.
variable (E) in
abbrev UHU := Completion (UPH E ω)

/-- The isometric constant-vector inclusion. -/
def UHcP : E →ₗᵢ[ℂ] UPH E ω where
  toFun x := ⟨fun _ => x, memℓp_infty ⟨‖x‖, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := tendsto_nhds_unique (UHnorm ω _) tendsto_const_nhds

theorem UHext {A B : UHU E ω →L[ℂ] UHU E ω} (h : ∀ x : UPH E ω, A x = B x) : A = B :=
  DFunLike.ext' (Completion.ext A.continuous B.continuous h)

variable (T : lp (fun _ : ℕ => E →L[ℂ] E) ⊤)

/-- Uniformly bounded operator families act on bounded vector families. -/
def UHmapL : UPH E ω →ₗ[ℂ] UPH E ω where
  toFun x := ⟨fun i => T i (x.1 i), memℓp_infty ⟨_, by
    rintro _ ⟨i, rfl⟩
    exact (T i).le_of_opNorm_le_of_le (lp.norm_apply_le_norm (by simp) T i)
      (lp.norm_apply_le_norm (by simp) x i)⟩⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (T i) _ _)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (T i) _ _)

/-- Eventual, rather than uniform, bounds suffice after passing to the ultralimit. -/
theorem UHbound (C : ℝ) (hT : ∀ᶠ i in ω, ‖T i‖ ≤ C) (x) : ‖UHmapL ω T x‖ ≤ C * ‖x‖ :=
  le_of_tendsto_of_tendsto (UHnorm ω _) ((UHnorm ω x).const_mul C)
    (hT.mono fun i hi => (T i).le_of_opNorm_le hi _)

def UHmap : UHU E ω →L[ℂ] UHU E ω :=
  ((UHmapL ω T).mkContinuous _ (UHbound ω T _ (.of_forall (lp.norm_apply_le_norm (by simp) T)))).completion

theorem UHcoe (x : UPH E ω) : UHmap ω T x = (UHmapL ω T x : UHU E ω) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem UHnorm_le (C : ℝ) (hC : 0 ≤ C) (hT : ∀ᶠ i in ω, ‖T i‖ ≤ C) : ‖UHmap ω T‖ ≤ C :=
  (UHmap ω T).opNorm_le_bound hC fun x =>
    Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun x => by
      simpa only [UHcoe, Completion.norm_coe] using UHbound ω T C hT x

theorem UHP1 (a : E →L[ℂ] E) (h : ∀ n, T n = a) (x : E) :
    UHmap ω T (UHcP ω x) = ↑(UHcP ω (a x)) := by
  rw [UHcoe]
  congr 1
  exact Subtype.ext (funext fun n => DFunLike.congr_fun (h n) x)

theorem UHP2 (ξ η : E) :
    Tendsto (fun n => inner ℂ (T n ξ) η) ω (𝓝 (inner ℂ (UHmap ω T (UHcP ω ξ)) ↑(UHcP ω η))) := by
  rw [UHcoe, Completion.inner_coe]
  exact UHinner ω (UHmapL ω T (UHcP ω ξ)) (UHcP ω η)

/-- Bounded operator products and adjoints descend to the Hilbert ultraproduct. -/
def UHrep : lp (fun _ : ℕ => E →L[ℂ] E) ⊤ →⋆ₙₐ[ℂ] (UHU E ω →L[ℂ] UHU E ω) where
  toFun := UHmap ω
  map_smul' c T := UHext ω fun x => by
    simp only [UHcoe, smul_apply, ← Completion.coe_smul]
    rfl
  map_zero' := UHext ω (UHcoe ω 0)
  map_add' T U := UHext ω fun x => by
    simp only [UHcoe, add_apply, ← Completion.coe_add]
    rfl
  map_mul' T U := UHext ω fun x => by
    simp only [UHcoe, mul_apply_eq_comp]
    rfl
  map_star' T := (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y =>
    Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by
      simp only [UHcoe, Completion.inner_coe]
      exact congrArg (limUnder ω.1) (funext fun i => (T i).adjoint_inner_left (y.1 i) (x.1 i))

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro E _ _ _ ω _ _ c hc
  exact ⟨_, inferInstance, inferInstance, inferInstance, UHrep ω, Completion.toComplₗᵢ.comp (UHcP ω),
    fun a => UHP1 ω _ a (hc a), UHP2 ω, UHnorm_le ω⟩

end

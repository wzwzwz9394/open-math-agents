import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Polar decomposition and spectral projection lemmas adapted from OpenAI Math, Apache-2.0.
-- Source revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.


open scoped InnerProductSpace ComplexOrder Topology BigOperators
open ContinuousLinearMap Filter

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {P : StarSubalgebra ℂ (E →L[ℂ] E)}

private abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

private def ev (P : StarSubalgebra ℂ (Op E)) (Ω : E) : P →ₗ[ℂ] E where
  toFun a := (a : Op E) Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def Tracial (P : StarSubalgebra ℂ (Op E)) (Ω : E) : Prop :=
  ∀ a b : P, ⟪(a * b : P).val Ω, Ω⟫_ℂ = ⟪(b * a : P).val Ω, Ω⟫_ℂ

private theorem ev_star_pair (Ω : E) (ht : Tracial P Ω) (a b : P) :
    ⟪ev P Ω (star a), ev P Ω (star b)⟫_ℂ = ⟪ev P Ω b, ev P Ω a⟫_ℂ := by
  change ⟪(star (a : Op E)) Ω, (star (b : Op E)) Ω⟫_ℂ =
    ⟪(b : Op E) Ω, (a : Op E) Ω⟫_ℂ
  simp only [star_eq_adjoint]
  rw [adjoint_inner_left, ← adjoint_inner_right ((b : Op E)) Ω ((a : Op E) Ω)]
  exact congrArg (starRingEnd ℂ) (ht a (star b)) |> fun h => by
    simpa only [inner_conj_symm, MulMemClass.coe_mul, StarMemClass.coe_star,
      mul_apply_eq_comp, star_eq_adjoint] using h

private theorem ev_star_norm (Ω : E) (ht : Tracial P Ω) (a : P) :
    ‖ev P Ω (star a)‖ = ‖ev P Ω a‖ := by
  have h := congrArg Complex.re (ev_star_pair Ω ht a a)
  change RCLike.re ⟪ev P Ω (star a), ev P Ω (star a)⟫_ℂ =
    RCLike.re ⟪ev P Ω a, ev P Ω a⟫_ℂ at h
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at h
  nlinarith [norm_nonneg (ev P Ω (star a)), norm_nonneg (ev P Ω a)]

private def tracialConj (P : StarSubalgebra ℂ (Op E)) (Ω : E) : E →L⋆[ℂ] E :=
  ((ev P Ω).comp (starLinearEquiv ℂ : P ≃ₗ⋆[ℂ] P).toLinearMap).extendOfNorm (ev P Ω)

private theorem tracialConj_ev (Ω : E) (ht : Tracial P Ω) (he : DenseRange (ev P Ω)) (a : P) :
    tracialConj P Ω (ev P Ω a) = ev P Ω (star a) :=
  LinearMap.extendOfNorm_eq he ⟨1, fun x => by simpa using (ev_star_norm Ω ht x).le⟩ a

private theorem tracialConj_pair (Ω : E) (ht : Tracial P Ω) (he : DenseRange (ev P Ω))
    (x y : E) : ⟪tracialConj P Ω x, tracialConj P Ω y⟫_ℂ = ⟪y, x⟫_ℂ := by
  revert x y
  refine he.induction_on₂ (by
    apply isClosed_eq
    · exact ((tracialConj P Ω).continuous.comp continuous_fst).inner
        ((tracialConj P Ω).continuous.comp continuous_snd)
    · exact continuous_snd.inner continuous_fst) ?_
  intro a b
  rw [tracialConj_ev Ω ht he, tracialConj_ev Ω ht he, ev_star_pair Ω ht]

private theorem tracialConj_invol (Ω : E) (ht : Tracial P Ω) (he : DenseRange (ev P Ω))
    (x : E) : tracialConj P Ω (tracialConj P Ω x) = x := by
  refine he.induction_on x
    (isClosed_eq ((tracialConj P Ω).continuous.comp (tracialConj P Ω).continuous)
      continuous_id) ?_
  intro a
  rw [tracialConj_ev Ω ht he, tracialConj_ev Ω ht he, star_star]

private def flip (J : E →L⋆[ℂ] E) (T : Op E) : Op E :=
  (J.comp T).comp J

private theorem flip_apply (J : E →L⋆[ℂ] E) (T : Op E) (x : E) :
    flip J T x = J (T (J x)) := by
  rfl

private theorem flip_sub (J : E →L⋆[ℂ] E) (S T : Op E) :
    flip J (S - T) = flip J S - flip J T := by
  ext x
  simp only [flip_apply, sub_apply, map_sub]

private theorem flip_pair (J : E →L⋆[ℂ] E)
    (hp : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hi : Function.Involutive J)
    (T : Op E) (x y : E) :
    ⟪flip J T x, y⟫_ℂ = ⟪x, flip J T.adjoint y⟫_ℂ := by
  rw [flip_apply, flip_apply]
  calc
    _ = ⟪J y, T (J x)⟫_ℂ := by simpa only [hi y] using hp (T (J x)) (J y)
    _ = ⟪T.adjoint (J y), J x⟫_ℂ := (adjoint_inner_left T _ _).symm
    _ = _ := by simpa only [hi x] using (hp (J x) (T.adjoint (J y))).symm

private theorem flip_positive (J : E →L⋆[ℂ] E)
    (hp : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hi : Function.Involutive J)
    (T : Op E) (hT : T.IsPositive) : (flip J T).IsPositive := by
  have hs : T.adjoint = T := hT.isSelfAdjoint.star_eq
  apply (ContinuousLinearMap.isPositive_iff _).2
  refine ⟨?_, ?_⟩
  · intro x y
    change ⟪flip J T x, y⟫_ℂ = ⟪x, flip J T y⟫_ℂ
    simpa only [hs] using flip_pair J hp hi T x y
  · intro x
    rw [flip_apply]
    have h := hp (T (J x)) (J x)
    rw [hi x] at h
    rw [h]
    exact hT.inner_nonneg_right (J x)

private theorem cent_comm (T : Op E) (hT : T ∈ Set.centralizer (P : Set (Op E)))
    (a : P) (x : E) : (a : Op E) (T x) = T ((a : Op E) x) :=
  DFunLike.congr_fun (hT a a.property) x

private theorem cent_adjoint (T : Op E) (hT : T ∈ Set.centralizer (P : Set (Op E))) :
    T.adjoint ∈ Set.centralizer (P : Set (Op E)) := by
  intro a ha
  have h := congrArg star (hT (star a) (star_mem ha))
  simp only [star_mul, star_star] at h
  exact h.symm

private theorem adjoint_at_cyclic (Ω : E) (ht : Tracial P Ω)
    (he : DenseRange (ev P Ω)) (T : Op E) (hT : T ∈ Set.centralizer (P : Set (Op E))) :
    T.adjoint Ω = tracialConj P Ω (T Ω) := by
  apply ext_inner_left ℂ
  intro x
  refine he.induction_on x (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) ?_
  intro a
  have h := tracialConj_pair Ω ht he (ev P Ω (star a)) (T Ω)
  rw [tracialConj_ev Ω ht he, star_star] at h
  calc
    _ = ⟪T (ev P Ω a), Ω⟫_ℂ := adjoint_inner_right T _ _
    _ = ⟪(a : Op E) (T Ω), Ω⟫_ℂ := by rw [cent_comm T hT]; rfl
    _ = ⟪T Ω, ev P Ω (star a)⟫_ℂ := (adjoint_inner_right (a : Op E) _ _).symm
    _ = _ := h.symm

private theorem right_flip_mem (Ω : E) (ht : Tracial P Ω) (he : DenseRange (ev P Ω))
    (a : P) : flip (tracialConj P Ω) a.val ∈ Set.centralizer (P : Set (Op E)) := by
  let J := tracialConj P Ω
  have hright (b : P) : flip J a.val (ev P Ω b) = ev P Ω (b * star a) := by
    rw [flip_apply]
    change J (a.val (tracialConj P Ω (ev P Ω b))) = _
    rw [tracialConj_ev Ω ht he]
    change tracialConj P Ω (ev P Ω (a * star b)) = _
    rw [tracialConj_ev Ω ht he, star_mul, star_star]
  intro c hc
  let c' : P := ⟨c, hc⟩
  ext x
  change c (flip J a.val x) = flip J a.val (c x)
  refine he.induction_on x
    (isClosed_eq (c.continuous.comp (flip J a.val).continuous)
      ((flip J a.val).continuous.comp c.continuous)) ?_
  intro b
  change c (flip J a.val (ev P Ω b)) = flip J a.val (ev P Ω (c' * b))
  rw [hright, hright, mul_assoc]
  rfl

private theorem flip_mem (Ω : E) (ht : Tracial P Ω) (he : DenseRange (ev P Ω))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (B : Op E) (hB : B ∈ Set.centralizer (P : Set (Op E))) :
    flip (tracialConj P Ω) B ∈ P := by
  let J := tracialConj P Ω
  let D := flip J B
  have hj (x y : E) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := tracialConj_pair Ω ht he x y
  have hi : Function.Involutive J := tracialConj_invol Ω ht he
  have hJΩ : J Ω = Ω := by
    have h := tracialConj_ev Ω ht he (1 : P)
    rw [star_one] at h
    have hOne : ev P Ω (1 : P) = Ω := by
      change (1 : Op E) Ω = Ω
      rfl
    rw [hOne] at h
    exact h
  have hbase (T : Op E) (hT : T ∈ Set.centralizer (P : Set (Op E))) :
      D (T Ω) = T (J (B Ω)) := by
    apply ext_inner_right ℂ
    intro x
    refine he.induction_on x (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) ?_
    intro a
    have hJa : J (ev P Ω a) = ev P Ω (star a) := tracialConj_ev Ω ht he a
    have hTa := adjoint_at_cyclic Ω ht he T hT
    have hBa := adjoint_at_cyclic Ω ht he B hB
    have hcommB := cent_comm B.adjoint (cent_adjoint B hB) (star a) Ω
    have hcommT := cent_comm T.adjoint (cent_adjoint T hT) a Ω
    change ⟪D (T Ω), ev P Ω a⟫_ℂ = _
    rw [show D = flip J B from rfl, flip_pair J hj hi, flip_apply, hJa]
    change ⟪T Ω, J (B.adjoint ((star (a : Op E)) Ω))⟫_ℂ = _
    change (star (a : Op E)) (B.adjoint Ω) = B.adjoint ((star (a : Op E)) Ω) at hcommB
    rw [← hcommB]
    calc
      _ = ⟪(star (a : Op E)) (B.adjoint Ω), J (T Ω)⟫_ℂ := by
        simpa only [hi (T Ω)] using hj (J (T Ω)) ((star (a : Op E)) (B.adjoint Ω))
      _ = ⟪J (B Ω), (a : Op E) (T.adjoint Ω)⟫_ℂ := by
        rw [← hTa, ← hBa, star_eq_adjoint, adjoint_inner_left]
      _ = _ := by
        rw [hcommT, adjoint_inner_right]
        rfl
  change D ∈ (P : Set (Op E))
  rw [← hP]
  intro T hT
  ext x
  change T (D x) = D (T x)
  refine he.induction_on x
    (isClosed_eq (T.continuous.comp D.continuous) (D.continuous.comp T.continuous)) ?_
  intro a
  let R := flip J (star a : P).val
  have hR : R ∈ Set.centralizer (P : Set (Op E)) := right_flip_mem Ω ht he (star a)
  have hTR : T * R ∈ Set.centralizer (P : Set (Op E)) := by
    intro S hS
    rw [← mul_assoc, hT S hS, mul_assoc, hR S hS, ← mul_assoc]
  have hRΩ : R Ω = ev P Ω a := by
    change J ((star (a : Op E)) (J Ω)) = _
    rw [hJΩ]
    change J (ev P Ω (star a)) = _
    rw [show J (ev P Ω (star a)) = ev P Ω (star (star a)) from tracialConj_ev Ω ht he _, star_star]
  rw [← hRΩ, hbase R hR]
  exact (hbase (T * R) hTR).symm

private def ProjectionNormal (φ : P → ℂ) : Prop :=
  ∀ (p : ℕ → P) (q : P), (∀ n, IsStarProjection (p n)) → IsStarProjection q →
    (∀ m n, m ≤ n → p m * p n = p m) →
    (∀ n, p n * q = p n) →
    (∀ r, IsStarProjection r → (∀ n, p n * r = p n) → q * r = q) →
    Tendsto (fun n => φ (p n)) atTop (𝓝 (φ q))

private def energy (Ω : E) (φ : P →ₗ[ℂ] ℂ) (n : ℕ) (a b : P) : ℝ :=
  (φ (star (a - b) * (a - b))).re + ((n : ℝ) + 1) * ‖ev P Ω b‖ ^ 2

private def energyInf (Ω : E) (φ : P →ₗ[ℂ] ℂ) (n : ℕ) (a : P) : ℝ :=
  sInf (Set.range (energy Ω φ n a))

private theorem energy_bdd (Ω : E) (φ : P →ₗ[ℂ] ℂ)
    (hφ : ∀ a : P, 0 ≤ φ (star a * a)) (n : ℕ) (a : P) :
    BddBelow (Set.range (energy Ω φ n a)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨b, rfl⟩
  have h := (RCLike.nonneg_iff.mp (hφ (a - b))).1
  unfold energy
  positivity

private theorem energyInf_le (Ω : E) (φ : P →ₗ[ℂ] ℂ)
    (hφ : ∀ a : P, 0 ≤ φ (star a * a)) (n : ℕ) (a : P) :
    energyInf Ω φ n a ≤ (φ (star a * a)).re := by
  simpa [energyInf, energy] using csInf_le (energy_bdd Ω φ hφ n a) (Set.mem_range_self (0 : P))

private theorem energyInf_mono (Ω : E) (φ : P →ₗ[ℂ] ℂ)
    (hφ : ∀ a : P, 0 ≤ φ (star a * a)) {m n : ℕ} (hmn : m ≤ n) (a : P) :
    energyInf Ω φ m a ≤ energyInf Ω φ n a := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨b, rfl⟩
  refine (csInf_le (energy_bdd Ω φ hφ m a) (Set.mem_range_self b)).trans ?_
  unfold energy
  have hcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
  gcongr

-- Represent the variational infimum by a positive operator in the commutant.
private def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : StarSubalgebra ℂ (Op E)) (Ω : E),
    Set.centralizer (Set.centralizer (P : Set (Op E))) = P →
    DenseRange (ev P Ω) →
    ∀ (φ : P →ₗ[ℂ] ℂ), (∀ a : P, 0 ≤ φ (star a * a)) →
    ∀ n : ℕ, ∃ B : Op E, B ∈ Set.centralizer (P : Set (Op E)) ∧ B.IsPositive ∧
      ∀ a : P, (⟪ev P Ω a, B (ev P Ω a)⟫_ℂ).re = energyInf Ω φ n a

-- Projection normality gives convergence of the variational infimum at the unit.
private def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : StarSubalgebra ℂ (Op E)) (Ω : E),
    Set.centralizer (Set.centralizer (P : Set (Op E))) = P →
    ‖Ω‖ = 1 → Tracial P Ω → DenseRange (ev P Ω) →
    ∀ (φ : P →ₗ[ℂ] ℂ), (∀ a : P, 0 ≤ φ (star a * a)) →
    ProjectionNormal φ →
    Tendsto (fun n => energyInf Ω φ n (1 : P)) atTop (𝓝 (φ 1).re)

private theorem spectral_nonneg (T : Op E) (hT : T.IsPositive) :
    letI : PartialOrder (Op E) := CStarAlgebra.spectralOrder _
    0 ≤ T := by
  have hL := (ContinuousLinearMap.nonneg_iff_isPositive T).2 hT
  let C := CFC.sqrt T
  have hC : C * C = T := CFC.sqrt_mul_sqrt_self T hL
  have hCs : IsSelfAdjoint C := (CFC.sqrt_nonneg T).isSelfAdjoint
  letI : PartialOrder (Op E) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (Op E) := CStarAlgebra.spectralOrderedRing _
  simpa only [hCs.star_eq, hC] using star_mul_self_nonneg C

private theorem positive_bundle (hclosed : IsClosed (P : Set (Op E))) :
    letI : PartialOrder P := CStarAlgebra.spectralOrder _
    ∀ φ : P →ₗ[ℂ] ℂ, (∀ a : P, 0 ≤ φ (star a * a)) →
      ∃ f : P →ₚ[ℂ] ℂ, ∀ a, f a = φ a := by
  letI := hclosed
  letI : PartialOrder P := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing P := CStarAlgebra.spectralOrderedRing _
  intro φ hφ
  refine ⟨PositiveLinearMap.mk₀ φ ?_, fun _ => rfl⟩
  intro a ha
  let b := CFC.sqrt a
  have hb : star b = b := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have hh : star b * b = a := by rw [hb]; exact CFC.sqrt_mul_sqrt_self a ha
  rw [← hh]
  exact hφ b

private theorem positive_bound (hclosed : IsClosed (P : Set (Op E))) (φ : P →ₗ[ℂ] ℂ)
    (hφ : ∀ a : P, 0 ≤ φ (star a * a)) (a : P) :
    ‖φ a‖ ≤ Real.sqrt (φ 1).re * Real.sqrt (φ (star a * a)).re := by
  letI := hclosed
  letI : PartialOrder P := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing P := CStarAlgebra.spectralOrderedRing _
  obtain ⟨f, hf⟩ := positive_bundle hclosed φ hφ
  have h := norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS (1 : P)) (f.toPreGNS a)
  simpa only [PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.preGNS_norm_def,
    f.ofPreGNS_toPreGNS, star_one, one_mul, hf] using h

private theorem approx_main (h₁ : H1) (h₂ : H2)
    (P : StarSubalgebra ℂ (Op E)) (Ω : E)
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (hΩ : ‖Ω‖ = 1) (ht : Tracial P Ω) (he : DenseRange (ev P Ω))
    (φ : P →ₗ[ℂ] ℂ) (hφ : ∀ a : P, 0 ≤ φ (star a * a)) (hnormal : ProjectionNormal φ) :
    letI : PartialOrder (Op E) := CStarAlgebra.spectralOrder _
    ∃ d : ℕ → P, (∀ n, (0 : Op E) ≤ (d n : Op E)) ∧
      Monotone (fun n => (d n : Op E)) ∧
      ∀ a : P, Tendsto (fun n => ⟪Ω, ((a * d n : P) : Op E) Ω⟫_ℂ) atTop (𝓝 (φ a)) := by
  classical
  letI : PartialOrder (Op E) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (Op E) := CStarAlgebra.spectralOrderedRing _
  choose B hBc hBp hBe using h₁ E P Ω hP he φ hφ
  let J := tracialConj P Ω
  have hj (x y : E) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := tracialConj_pair Ω ht he x y
  have hi : Function.Involutive J := tracialConj_invol Ω ht he
  let d (n : ℕ) : P := ⟨flip J (B n), flip_mem Ω ht he hP (B n) (hBc n)⟩
  have hBmono {m n : ℕ} (hmn : m ≤ n) : (B n - B m).IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff _).2 ⟨(hBp n).isSymmetric.sub (hBp m).isSymmetric, ?_⟩
    have hs : (B n - B m).IsSymmetric := (hBp n).isSymmetric.sub (hBp m).isSymmetric
    intro x
    change 0 ≤ ⟪(B n - B m) x, x⟫_ℂ
    rw [show ⟪(B n - B m) x, x⟫_ℂ = ⟪x, (B n - B m) x⟫_ℂ from hs x x]
    refine RCLike.nonneg_iff.mpr ⟨?_, ?_⟩
    · refine he.induction_on x (isClosed_le continuous_const ?_) ?_
      · exact Complex.continuous_re.comp (continuous_id.inner (B n - B m).continuous)
      · intro a
        change 0 ≤ (⟪ev P Ω a, (B n - B m) (ev P Ω a)⟫_ℂ).re
        rw [sub_apply, inner_sub_right, Complex.sub_re, hBe n a, hBe m a]
        exact sub_nonneg.mpr (energyInf_mono Ω φ hφ hmn a)
    · have hstar : star ⟪x, (B n - B m) x⟫_ℂ = ⟪x, (B n - B m) x⟫_ℂ :=
        (inner_conj_symm _ _).trans (hs x x)
      exact Complex.conj_eq_iff_im.mp hstar
  have hJΩ : J Ω = Ω := by
    have h := tracialConj_ev Ω ht he (1 : P)
    rw [star_one] at h
    change J Ω = Ω at h
    exact h
  have hdΩ (n : ℕ) : (d n : Op E) Ω = B n Ω := by
    change J (B n (J Ω)) = B n Ω
    rw [hJΩ, ← adjoint_at_cyclic Ω ht he (B n) (hBc n)]
    exact DFunLike.congr_fun ((hBp n).isSelfAdjoint.star_eq : (B n).adjoint = B n) Ω
  let ψ (n : ℕ) : P →ₗ[ℂ] ℂ :=
    (innerSL ℂ Ω).toLinearMap.comp (ev P ((d n : Op E) Ω))
  have hψ (n : ℕ) (a : P) : ψ n a = ⟪Ω, ((a * d n : P) : Op E) Ω⟫_ℂ := rfl
  have hψdiag (n : ℕ) (a : P) : ψ n (star a * a) = ⟪ev P Ω a, B n (ev P Ω a)⟫_ℂ := by
    change ⟪Ω, (star (a : Op E)) ((a : Op E) ((d n : Op E) Ω))⟫_ℂ =
      ⟪(a : Op E) Ω, B n ((a : Op E) Ω)⟫_ℂ
    rw [hdΩ, star_eq_adjoint, adjoint_inner_right, cent_comm (B n) (hBc n)]
  let R (n : ℕ) := φ - ψ n
  have hRpos (n : ℕ) (a : P) : 0 ≤ R n (star a * a) := by
    change 0 ≤ φ (star a * a) - ψ n (star a * a)
    rw [hψdiag]
    refine RCLike.nonneg_iff.mpr ⟨?_, ?_⟩
    · change 0 ≤ (φ (star a * a) - ⟪ev P Ω a, B n (ev P Ω a)⟫_ℂ).re
      rw [Complex.sub_re, hBe n a]
      exact sub_nonneg.mpr (energyInf_le Ω φ hφ n a)
    · change (φ (star a * a) - ⟪ev P Ω a, B n (ev P Ω a)⟫_ℂ).im = 0
      rw [Complex.sub_im]
      have h₁i : (φ (star a * a)).im = 0 := (RCLike.nonneg_iff.mp (hφ a)).2
      have h₂i : (⟪ev P Ω a, B n (ev P Ω a)⟫_ℂ).im = 0 :=
        (RCLike.nonneg_iff.mp ((hBp n).inner_nonneg_right (ev P Ω a))).2
      rw [h₁i, h₂i, sub_zero]
  have hmass (n : ℕ) : (R n 1).re = (φ 1).re - energyInf Ω φ n (1 : P) := by
    have h := congrArg Complex.re (hψdiag n (1 : P))
    rw [star_one, one_mul, hBe n] at h
    change (φ 1 - ψ n 1).re = _
    rw [Complex.sub_re, h]
  have hmassLim : Tendsto (fun n => (R n 1).re) atTop (𝓝 0) := by
    simpa only [hmass, sub_self] using
      (tendsto_const_nhds (x := (φ 1).re)).sub (h₂ E P Ω hP hΩ ht he φ hφ hnormal)
  refine ⟨d, fun n => spectral_nonneg _ (flip_positive J hj hi (B n) (hBp n)), ?_, ?_⟩
  · intro m n hmn
    apply sub_nonneg.mp
    change 0 ≤ flip J (B n) - flip J (B m)
    rw [← flip_sub]
    exact spectral_nonneg _ (flip_positive J hj hi _ (hBmono hmn))
  · intro a
    have hc : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
    have hbound (n : ℕ) : ‖R n a‖ ≤ Real.sqrt (R n 1).re * Real.sqrt (φ (star a * a)).re := by
      refine (positive_bound hc (R n) (hRpos n) a).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      apply Real.sqrt_le_sqrt
      change (φ (star a * a) - ψ n (star a * a)).re ≤ _
      rw [Complex.sub_re, hψdiag]
      exact sub_le_self _ ((hBp n).re_inner_nonneg_right (ev P Ω a))
    have hlim : Tendsto (fun n => ‖R n a‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hbound
        (by simpa only [Real.sqrt_zero, zero_mul, Function.comp_apply] using
          ((Real.continuous_sqrt.continuousAt.tendsto.comp hmassLim).mul_const
            (Real.sqrt (φ (star a * a)).re)))
    apply tendsto_iff_norm_sub_tendsto_zero.2
    change Tendsto (fun n => ‖ψ n a - φ a‖) atTop (𝓝 0)
    convert hlim using 1
    funext n
    exact norm_sub_rev _ _
private theorem projection_comm {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (K : Submodule ℂ F) [K.HasOrthogonalProjection]
    (A : F →L[ℂ] F) (hA : ∀ x ∈ K, A x ∈ K) (hA' : ∀ x ∈ K, A.adjoint x ∈ K)
    (x : F) : K.starProjection (A x) = A (K.starProjection x) := by
  apply K.eq_starProjection_of_mem_of_inner_eq_zero (hA _ (K.starProjection_apply_mem x))
  intro y hy
  rw [← map_sub, ← adjoint_inner_right]
  exact K.starProjection_inner_eq_zero x _ (hA' _ hy)

set_option maxHeartbeats 2000000 in
private theorem parallel_proof : H1 := by
  intro E _ _ _ P Ω hP he φ hφ n
  classical
  have hc : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
  letI := hc
  letI : PartialOrder P := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing P := CStarAlgebra.spectralOrderedRing _
  obtain ⟨f, hf⟩ := positive_bundle hc φ hφ
  let G := f.GNS
  let W := WithLp 2 (E × G)
  let e : W ≃L[ℂ] E × G := WithLp.prodContinuousLinearEquiv 2 ℂ E G
  let k : ℝ := Real.sqrt ((n : ℝ) + 1)
  let c : ℂ := k
  let q : P →ₗ[ℂ] G :=
    { toFun a := (f.toPreGNS a : G)
      map_add' a b := by simp only [map_add, UniformSpace.Completion.coe_add]
      map_smul' z a := by simp only [map_smul, UniformSpace.Completion.coe_smul, RingHom.id_apply] }
  let j : E →L[ℂ] W := e.symm.toContinuousLinearMap.comp
    ((c • (1 : Op E)).prod (0 : E →L[ℂ] G))
  let g : P →ₗ[ℂ] W := e.symm.toLinearMap.comp
    ((c • ev P Ω).prod q)
  let K := (LinearMap.range g).topologicalClosure
  letI : CompleteSpace K := (LinearMap.range g).isClosed_topologicalClosure.completeSpace_coe
  let V : E →L[ℂ] W := Kᗮ.starProjection.comp j
  let B : Op E := V.adjoint.comp V
  let A (a : P) : W →L[ℂ] W := e.symm.toContinuousLinearMap.comp
    (((a : Op E).prodMap (f.gnsStarAlgHom a)).comp e.toContinuousLinearMap)
  have hj (x : E) : j x = WithLp.toLp 2 (c • x, (0 : G)) := rfl
  have hg (a : P) : g a = WithLp.toLp 2 (c • ev P Ω a, q a) := rfl
  have hA (a : P) (w : W) :
      A a w = WithLp.toLp 2 ((a : Op E) w.fst, f.gnsStarAlgHom a w.snd) := rfl
  have hq (a b : P) : f.gnsStarAlgHom a (q b) = q (a * b) := by
    change f.gnsNonUnitalStarAlgHom a ((f.toPreGNS b : f.PreGNS) : G) =
      ((f.toPreGNS (a * b) : f.PreGNS) : G)
    simp [PositiveLinearMap.leftMulMapPreGNS]
  have hAg (a b : P) : A a (g b) = g (a * b) := by
    rw [hg, hA, hg]
    change WithLp.toLp 2 ((a : Op E) (c • ev P Ω b), f.gnsStarAlgHom a (q b)) =
      WithLp.toLp 2 (c • ev P Ω (a * b), q (a * b))
    rw [map_smul, hq]
    rfl
  have hAj (a : P) (x : E) : A a (j x) = j ((a : Op E) x) := by
    rw [hj, hA, hj]
    change WithLp.toLp 2 ((a : Op E) (c • x), f.gnsStarAlgHom a 0) =
      WithLp.toLp 2 (c • (a : Op E) x, 0)
    rw [map_zero, map_smul]
  have hAadj (a : P) : (A a).adjoint = A (star a) := by
    symm
    apply (eq_adjoint_iff _ _).2
    intro x y
    rw [hA, hA, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(star (a : Op E)) x.fst, y.fst⟫_ℂ + ⟪f.gnsStarAlgHom (star a) x.snd, y.snd⟫_ℂ =
      ⟪x.fst, (a : Op E) y.fst⟫_ℂ + ⟪x.snd, f.gnsStarAlgHom a y.snd⟫_ℂ
    have hstar : f.gnsStarAlgHom (star a) = (f.gnsStarAlgHom a).adjoint :=
      map_star f.gnsStarAlgHom a
    rw [hstar]
    exact congrArg₂ (· + ·) (adjoint_inner_left (a : Op E) y.fst x.fst)
      (adjoint_inner_left (f.gnsStarAlgHom a) y.snd x.snd)
  have hAinv (a : P) (x : W) (hx : x ∈ K) : A a x ∈ K := by
    have hcK : IsClosed (K : Set W) := (LinearMap.range g).isClosed_topologicalClosure
    apply (IsClosed.closure_subset_iff (hcK.preimage (A a).continuous)).2 _ hx
    rintro _ ⟨b, rfl⟩
    change A a (g b) ∈ K
    rw [hAg]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self g _)
  have hAinvOrth (a : P) (x : W) (hx : x ∈ Kᗮ) : A a x ∈ Kᗮ := by
    apply (K.mem_orthogonal _).2
    intro y hy
    rw [← adjoint_inner_left, hAadj]
    exact (K.mem_orthogonal _).1 hx _ (hAinv _ _ hy)
  have hAV (a : P) (x : E) : A a (V x) = V ((a : Op E) x) := by
    change A a (Kᗮ.starProjection (j x)) = Kᗮ.starProjection (j ((a : Op E) x))
    rw [← projection_comm Kᗮ (A a) (hAinvOrth a) (by rw [hAadj]; exact hAinvOrth (star a)), hAj]
  have hBpair (x y : E) : ⟪x, B y⟫_ℂ = ⟪V x, V y⟫_ℂ := adjoint_inner_right V _ _
  have hBcent : B ∈ Set.centralizer (P : Set (Op E)) := by
    intro a ha
    let a' : P := ⟨a, ha⟩
    ext x
    change a (B x) = B (a x)
    apply ext_inner_left ℂ
    intro y
    calc
      _ = ⟪a.adjoint y, B x⟫_ℂ := by
        simpa only [adjoint_adjoint] using adjoint_inner_right a.adjoint y (B x)
      _ = ⟪V (a.adjoint y), V x⟫_ℂ := hBpair _ _
      _ = ⟪(A a').adjoint (V y), V x⟫_ℂ := by
        rw [hAadj, hAV]
        rfl
      _ = ⟪V y, A a' (V x)⟫_ℂ := adjoint_inner_left (A a') _ _
      _ = _ := by rw [hAV, hBpair]
  have hEq (a b : P) : ‖j (ev P Ω a) - g b‖ ^ 2 = energy Ω φ n a (a - b) := by
    rw [hj, hg, WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • ev P Ω a - c • ev P Ω b‖ ^ 2 + ‖(0 : G) - q b‖ ^ 2 = _
    rw [← smul_sub, norm_smul, mul_pow, zero_sub, norm_neg]
    have hk : ‖c‖ ^ 2 = (n : ℝ) + 1 := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), k,
        Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
    have hnorm : ‖q b‖ ^ 2 = (φ (star b * b)).re := by
      change ‖((f.toPreGNS b : f.PreGNS) : G)‖ ^ 2 = _
      rw [UniformSpace.Completion.norm_coe]
      have h := congrArg Complex.re (f.preGNS_norm_sq (f.toPreGNS b))
      simpa only [← Complex.ofReal_pow, Complex.ofReal_re, f.ofPreGNS_toPreGNS, hf] using h
    rw [hk, hnorm, ← map_sub]
    simp [energy, add_comm]
  refine ⟨B, hBcent, ?_, ?_⟩
  · exact isPositive_adjoint_comp_self V
  · intro a
    rw [hBpair]
    change RCLike.re ⟪V (ev P Ω a), V (ev P Ω a)⟫_ℂ = _
    rw [← norm_sq_eq_re_inner]
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨b, rfl⟩
      let z := g (a - b)
      have hz : z ∈ K := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self g _)
      have hz0 : Kᗮ.starProjection z = 0 :=
        K.starProjection_orthogonal_apply_eq_zero hz
      have hn := Kᗮ.norm_starProjection_apply_le (j (ev P Ω a) - z)
      rw [map_sub, hz0, sub_zero] at hn
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      change ‖V (ev P Ω a)‖ ^ 2 ≤ ‖j (ev P Ω a) - g (a - b)‖ ^ 2 at hsq
      simpa only [hEq, sub_sub_cancel] using hsq
    · have hy : K.starProjection (j (ev P Ω a)) ∈ K := K.starProjection_apply_mem _
      have hb : ∀ x ∈ K, energyInf Ω φ n a ≤ ‖j (ev P Ω a) - x‖ ^ 2 := by
        intro x hx
        have hc : IsClosed {y : W | energyInf Ω φ n a ≤ ‖j (ev P Ω a) - y‖ ^ 2} :=
          isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.pow 2)
        apply (IsClosed.closure_subset_iff hc).2 _ hx
        rintro _ ⟨b, rfl⟩
        change energyInf Ω φ n a ≤ ‖j (ev P Ω a) - g b‖ ^ 2
        rw [hEq]
        exact csInf_le (energy_bdd Ω φ hφ n a) (Set.mem_range_self _)
      have hb' := hb _ hy
      change energyInf Ω φ n a ≤ ‖Kᗮ.starProjection (j (ev P Ω a))‖ ^ 2
      rwa [K.starProjection_orthogonal_val]
namespace Kadison.Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_abs_apply (T : H →L[ℂ] H) (x : H) : ‖CFC.abs T x‖=‖T x‖ := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  have he : inner ℂ (CFC.abs T x) (CFC.abs T x)=inner ℂ (T x) (T x) := by
    rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,hs]
    change inner ℂ x ((CFC.abs T*CFC.abs T) x)=_
    rw [CFC.abs_mul_abs,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hn : ‖CFC.abs T x‖^2=‖T x‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ H _ _,@norm_sq_eq_re_inner ℂ H _ _]
    exact congrArg RCLike.re he
  nlinarith [norm_nonneg (CFC.abs T x),norm_nonneg (T x)]

def initial (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range (CFC.abs T).toLinearMap).topologicalClosure

instance (T : H →L[ℂ] H) : CompleteSpace (initial T) :=
  (LinearMap.range (CFC.abs T).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

def absToInitial (T : H →L[ℂ] H) : H →ₗ[ℂ] initial T :=
  (CFC.abs T).toLinearMap.codRestrict (initial T) (fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))

lemma absToInitial_dense (T : H →L[ℂ] H) : DenseRange (absToInitial T) := by
  let inc : LinearMap.range (CFC.abs T).toLinearMap → initial T :=
    fun x => ⟨x.val,Submodule.le_topologicalClosure _ x.property⟩
  have hi : DenseRange inc := by
    change DenseRange (Set.inclusion (Submodule.le_topologicalClosure _))
    apply (denseRange_inclusion_iff _).2
    exact fun _ h => h
  have hs : Function.Surjective (CFC.abs T).toLinearMap.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  exact hi.comp hs.denseRange (continuous_inclusion (Submodule.le_topologicalClosure _))

def initialMap (T : H →L[ℂ] H) : initial T →L[ℂ] H :=
  T.toLinearMap.extendOfNorm (absToInitial T)

lemma initialMap_abs (T : H →L[ℂ] H) (x : H) :
    initialMap T (absToInitial T x)=T x := by
  apply LinearMap.extendOfNorm_eq (absToInitial_dense T)
  refine ⟨1,fun x => ?_⟩
  change ‖T x‖≤1*‖CFC.abs T x‖
  rw [one_mul,norm_abs_apply]

lemma initialMap_norm (T : H →L[ℂ] H) (x : initial T) : ‖initialMap T x‖=‖x‖ := by
  refine (absToInitial_dense T).induction_on x
    (isClosed_eq (initialMap T).continuous.norm continuous_norm) ?_
  intro y
  rw [initialMap_abs]
  exact (norm_abs_apply T y).symm

def partialIsometry (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (initialMap T).comp (initial T).orthogonalProjectionOnto

lemma partialIsometry_mem (T : H →L[ℂ] H) (x : initial T) :
    partialIsometry T x=initialMap T x := by
  exact congrArg (initialMap T)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)

lemma factorization (T : H →L[ℂ] H) : partialIsometry T*CFC.abs T=T := by
  ext x
  change partialIsometry T (absToInitial T x)=T x
  rw [partialIsometry_mem,initialMap_abs]

lemma initialMap_adjoint_comp (T : H →L[ℂ] H) :
    (initialMap T).adjoint.comp (initialMap T)=1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (initialMap_norm T)

lemma partialIsometry_initial (T : H →L[ℂ] H) :
    star (partialIsometry T)*partialIsometry T=(initial T).starProjection := by
  change (partialIsometry T).adjoint.comp (partialIsometry T)=_
  rw [partialIsometry,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc,←ContinuousLinearMap.comp_assoc (initialMap T).adjoint,
    initialMap_adjoint_comp]
  simp only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_comp]
  rfl

lemma partialIsometry_mul_initial (T : H →L[ℂ] H) :
    partialIsometry T*(initial T).starProjection=partialIsometry T := by
  ext x
  change initialMap T ((initial T).orthogonalProjectionOnto ((initial T).starProjection x))=_
  rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

lemma partialIsometry_final_projection (T : H →L[ℂ] H) :
    IsStarProjection (partialIsometry T*star (partialIsometry T)) := by
  constructor
  · change (partialIsometry T*star (partialIsometry T))*(partialIsometry T*star (partialIsometry T))=_
    calc
      _=(partialIsometry T*(star (partialIsometry T)*partialIsometry T))*star (partialIsometry T) := by noncomm_ring
      _=partialIsometry T*star (partialIsometry T) := by rw [partialIsometry_initial,partialIsometry_mul_initial]
  · exact IsSelfAdjoint.mul_star_self _

lemma initial_invariant (T B : H →L[ℂ] H) (hB : Commute (CFC.abs T) B) :
    ∀ x∈initial T, B x∈initial T := by
  intro x hx
  apply closure_minimal (t := {x : H | B x∈initial T}) ?_ ?_ hx
  · rintro y ⟨z,rfl⟩
    apply Submodule.le_topologicalClosure
    exact ⟨B z,congrArg (fun R : H →L[ℂ] H => R z) hB.eq⟩
  · exact (LinearMap.range (CFC.abs T).toLinearMap).isClosed_topologicalClosure.preimage B.continuous

lemma projection_commutes (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (B : H →L[ℂ] H) (hB : ∀ x∈P, B x∈P) (hsB : ∀ x∈P, star B x∈P) :
    P.starProjection*B=B*P.starProjection := by
  ext x
  change P.starProjection (B x)=B (P.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hB _ (P.starProjection_apply_mem x)
  · intro w hw
    rw [←map_sub,←ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_inner_eq_zero x _ (hsB w hw)

lemma partialIsometry_commutes (T B : H →L[ℂ] H)
    (hB : Commute T B) (hsB : Commute T (star B)) :
    Commute (partialIsometry T) B := by
  have hab : Commute (CFC.abs T) B := hB.cfcAbs_left hsB
  have habs : Commute (CFC.abs T) (star B) := hsB.cfcAbs_left (by simpa using hB)
  have hp := projection_commutes (initial T) B (initial_invariant T B hab)
    (initial_invariant T (star B) habs)
  have hgen : ∀ x : initial T, partialIsometry T (B x)=B (partialIsometry T x) := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    · intro y
      have haby := congrArg (fun R : H →L[ℂ] H => R y) hab.eq
      change CFC.abs T (B y)=B (CFC.abs T y) at haby
      have ht := congrArg (fun R : H →L[ℂ] H => R y) hB.eq
      change T (B y)=B (T y) at ht
      have hf : ∀ z, partialIsometry T (CFC.abs T z)=T z := fun z =>
        congrArg (fun R : H →L[ℂ] H => R z) (factorization T)
      change partialIsometry T (B (CFC.abs T y))=B (partialIsometry T (CFC.abs T y))
      rw [←haby,hf,hf]
      exact ht
  have hvp : ∀ x : H, partialIsometry T ((initial T).starProjection x)=partialIsometry T x :=
    fun x => congrArg (fun R : H →L[ℂ] H => R x) (partialIsometry_mul_initial T)
  change partialIsometry T*B=B*partialIsometry T
  ext x
  change partialIsometry T (B x)=B (partialIsometry T x)
  rw [←hvp (B x)]
  rw [show (initial T).starProjection (B x)=B ((initial T).starProjection x) from
    congrArg (fun R : H →L[ℂ] H => R x) hp]
  rw [hgen ⟨(initial T).starProjection x,(initial T).starProjection_apply_mem x⟩,hvp]

theorem partialIsometry_mem_vonNeumann (M : VonNeumannAlgebra H)
    {T : H →L[ℂ] H} (hT : T∈M) : partialIsometry T∈M := by
  change partialIsometry T∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  have hb : Commute T B := hB T hT
  have hs : Commute T (star B) := by
    simpa only [star_star] using (show Commute (star T) B from hB (star T) (star_mem hT)).star_star
  exact (partialIsometry_commutes T B hb hs).eq.symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def leftSupport (T : H →L[ℂ] H) : H →L[ℂ] H :=
  partialIsometry T*star (partialIsometry T)

def rightSupport (T : H →L[ℂ] H) : H →L[ℂ] H := (initial T).starProjection

lemma isProjection_leftSupport (T : H →L[ℂ] H) : IsStarProjection (leftSupport T) :=
  partialIsometry_final_projection T

lemma isProjection_rightSupport (T : H →L[ℂ] H) : IsStarProjection (rightSupport T) :=
  isStarProjection_starProjection

lemma initial_mul_abs (T : H →L[ℂ] H) : rightSupport T*CFC.abs T=CFC.abs T := by
  ext x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact (absToInitial T x).property

lemma abs_mul_initial (T : H →L[ℂ] H) : CFC.abs T*rightSupport T=CFC.abs T := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  simpa only [star_mul,hs,(isProjection_rightSupport T).isSelfAdjoint.star_eq] using
    congrArg star (initial_mul_abs T)

lemma mul_rightSupport (T : H →L[ℂ] H) : T*rightSupport T=T := by
  calc
    _=(partialIsometry T*CFC.abs T)*rightSupport T := by rw [factorization]
    _=partialIsometry T*CFC.abs T := by rw [mul_assoc,abs_mul_initial]
    _=T := factorization T

lemma partialIsometry_triple (T : H →L[ℂ] H) :
    partialIsometry T*star (partialIsometry T)*partialIsometry T=partialIsometry T := by
  rw [mul_assoc,partialIsometry_initial,partialIsometry_mul_initial]

lemma leftSupport_mul (T : H →L[ℂ] H) : leftSupport T*T=T := by
  calc
    _=(partialIsometry T*star (partialIsometry T))*(partialIsometry T*CFC.abs T) := by
      rw [factorization]; rfl
    _=partialIsometry T*CFC.abs T := by rw [←mul_assoc,partialIsometry_triple]
    _=T := factorization T

lemma mul_partialIsometry_of_mul (T e : H →L[ℂ] H) (he : e*T=T) :
    e*partialIsometry T=partialIsometry T := by
  have h : ∀ x : initial T, e (initialMap T x)=initialMap T x := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    rw [initialMap_abs]
    exact congrArg (fun R : H →L[ℂ] H => R y) he
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)

lemma leftSupport_le (T e : H →L[ℂ] H) (he : IsStarProjection e) (hT : e*T=T) :
    leftSupport T≤e := by
  apply ((isProjection_leftSupport T).le_iff_mul_eq_right he).mpr
  change e*(partialIsometry T*star (partialIsometry T))=_
  rw [←mul_assoc,mul_partialIsometry_of_mul T e hT]
  rfl

lemma abs_mul_of_mul (T e : H →L[ℂ] H) (hT : T*e=T) : CFC.abs T*e=CFC.abs T := by
  ext x
  have ht : T (e x-x)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun R : H →L[ℂ] H => R x) hT)
  have ha : CFC.abs T (e x-x)=0 := by
    apply norm_eq_zero.mp
    rw [norm_abs_apply,ht,norm_zero]
  change CFC.abs T (e x)=CFC.abs T x
  exact sub_eq_zero.mp (by simpa only [map_sub] using ha)

lemma rightSupport_le (T e : H →L[ℂ] H) (he : IsStarProjection e) (hT : T*e=T) :
    rightSupport T≤e := by
  have hs : star (CFC.abs T)=CFC.abs T := (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)).star_eq
  have hea : e*CFC.abs T=CFC.abs T := by
    simpa only [star_mul,hs,he.isSelfAdjoint.star_eq] using congrArg star (abs_mul_of_mul T e hT)
  have hfix : ∀ x : initial T, e x=x := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (e.continuous.comp continuous_subtype_val) continuous_subtype_val) ?_
    intro y
    exact congrArg (fun R : H →L[ℂ] H => R y) hea
  apply ((isProjection_rightSupport T).le_iff_mul_eq_right he).mpr
  ext x
  exact hfix ⟨(initial T).starProjection x,(initial T).starProjection_apply_mem x⟩

lemma leftSupport_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) :
    leftSupport T∈M :=
  M.mul_mem (partialIsometry_mem_vonNeumann M hT) (M.star_mem' (partialIsometry_mem_vonNeumann M hT))

lemma rightSupport_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) :
    rightSupport T∈M := by
  rw [rightSupport,←partialIsometry_initial]
  exact M.mul_mem (M.star_mem' (partialIsometry_mem_vonNeumann M hT)) (partialIsometry_mem_vonNeumann M hT)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma partialIsometry_of_nonneg {T : H →L[ℂ] H} (hT : 0≤T) :
    partialIsometry T=rightSupport T := by
  have h : ∀ x : initial T, initialMap T x=(x : H) := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (initialMap T).continuous continuous_subtype_val) ?_
    intro y
    rw [initialMap_abs]
    change T y=CFC.abs T y
    rw [CFC.abs_of_nonneg T hT]
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)

lemma mul_rightSupport_eq_zero_of_nonneg {T B : H →L[ℂ] H} (hT : 0≤T)
    (hBT : B*T=0) : B*rightSupport T=0 := by
  have h : ∀ x : initial T, B x=0 := by
    intro x
    refine (absToInitial_dense T).induction_on x
      (isClosed_eq (B.continuous.comp continuous_subtype_val) continuous_const) ?_
    intro y
    change B (CFC.abs T y)=0
    rw [CFC.abs_of_nonneg T hT]
    exact congrArg (fun R : H →L[ℂ] H => R y) hBT
  ext x
  exact h ((initial T).orthogonalProjectionOnto x)

lemma rightSupport_mul_eq_zero_of_nonneg {T B : H →L[ℂ] H} (hT : 0≤T)
    (hTB : T*B=0) : rightSupport T*B=0 := by
  have hs : star B*T=0 := by
    simpa only [star_mul,(IsSelfAdjoint.of_nonneg hT).star_eq,star_zero] using congrArg star hTB
  simpa only [star_mul,star_star,(isProjection_rightSupport T).isSelfAdjoint.star_eq,star_zero] using
    congrArg star (mul_rightSupport_eq_zero_of_nonneg hT hs)

lemma posPart_mem (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T∈M) : T⁺∈M := by
  change T⁺∈M.carrier
  rw [←M.centralizer_centralizer']
  intro B hB
  exact ((show Commute T B from hB T hT).cfcₙ_real (·⁺)).eq.symm


end Kadison.Polar

namespace Kadison.ProjectionJoin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def remainder (p q : H →L[ℂ] H) : H →L[ℂ] H := Polar.leftSupport ((1-p)*q)

def join (p q : H →L[ℂ] H) : H →L[ℂ] H := p+remainder p q

lemma remainder_projection (p q : H →L[ℂ] H) : IsStarProjection (remainder p q) :=
  Polar.isProjection_leftSupport _

lemma remainder_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    remainder p q≤1-p := by
  apply Polar.leftSupport_le _ _ hp.one_sub
  rw [←mul_assoc,hp.one_sub.isIdempotentElem.eq]

lemma remainder_mul {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    remainder p q*p=0 := by
  have h := ((remainder_projection p q).le_iff_mul_eq_left hp.one_sub).mp (remainder_le hp q)
  rw [mul_sub,mul_one] at h
  exact sub_eq_self.mp h

lemma mul_remainder {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    p*remainder p q=0 := by
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,(remainder_projection p q).isSelfAdjoint.star_eq,
    star_zero] using congrArg star (remainder_mul hp q)

lemma join_projection {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) :
    IsStarProjection (join p q) := by
  refine ⟨?_,hp.isSelfAdjoint.add (remainder_projection p q).isSelfAdjoint⟩
  change (p+remainder p q)*(p+remainder p q)=p+remainder p q
  rw [add_mul,mul_add,mul_add,hp.isIdempotentElem.eq,(remainder_projection p q).isIdempotentElem.eq,
    mul_remainder hp q,remainder_mul hp q,add_zero,zero_add]

lemma left_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (q : H →L[ℂ] H) : p≤join p q := by
  apply (hp.le_iff_mul_eq_left (join_projection hp q)).mpr
  change p*(p+remainder p q)=p
  rw [mul_add,hp.isIdempotentElem.eq,mul_remainder hp q,add_zero]

lemma right_le {p q : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q) : q≤join p q := by
  apply (hq.le_iff_mul_eq_right (join_projection hp q)).mpr
  have hs : remainder p q*((1-p)*q)=(1-p)*q := Polar.leftSupport_mul _
  have hsp : remainder p q*(1-p)=remainder p q := by
    rw [mul_sub,mul_one,remainder_mul hp q,sub_zero]
  rw [←mul_assoc,hsp] at hs
  change (p+remainder p q)*q=q
  rw [add_mul,hs,sub_mul,one_mul]
  abel

lemma join_le {p q r : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) (hpr : p≤r) (hqr : q≤r) : join p q≤r := by
  have hrp := (hp.le_iff_mul_eq_right hr).mp hpr
  have hrq := (hq.le_iff_mul_eq_right hr).mp hqr
  have hs : remainder p q≤r := by
    apply Polar.leftSupport_le _ _ hr
    rw [←mul_assoc,mul_sub,mul_one,hrp,sub_mul,hrq,sub_mul,one_mul]
  apply ((join_projection hp q).le_iff_mul_eq_right hr).mpr
  change r*(p+remainder p q)=p+remainder p q
  rw [mul_add,hrp,((remainder_projection p q).le_iff_mul_eq_right hr).mp hs]

lemma remainder_mem (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H} (hp : p∈M) (hq : q∈M) :
    remainder p q∈M := Polar.leftSupport_mem M (M.mul_mem (M.sub_mem M.one_mem hp) hq)

lemma join_mem (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H} (hp : p∈M) (hq : q∈M) :
    join p q∈M := M.add_mem hp (remainder_mem M hp hq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def finiteJoin (P : ℕ → H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => 0
  | n+1 => join (finiteJoin P n) (P n)

lemma finiteJoin_projection (P : ℕ → H →L[ℂ] H) (n : ℕ) : IsStarProjection (finiteJoin P n) := by
  induction n with
  | zero => exact IsStarProjection.zero _
  | succ n ih => exact join_projection ih _

lemma finiteJoin_mem (M : VonNeumannAlgebra H) (P : ℕ → H →L[ℂ] H) (hP : ∀ n,P n∈M) (n : ℕ) :
    finiteJoin P n∈M := by
  induction n with
  | zero => exact M.zero_mem
  | succ n ih => exact join_mem M ih (hP n)

lemma finiteJoin_mono (P : ℕ → H →L[ℂ] H) : Monotone (finiteJoin P) :=
  monotone_nat_of_le_succ fun n => left_le (finiteJoin_projection P n) _

lemma le_finiteJoin_succ (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n)) (n : ℕ) :
    P n≤finiteJoin P (n+1) := right_le (finiteJoin_projection P n) (hP n)

lemma finiteJoin_le (P : ℕ → H →L[ℂ] H) (hP : ∀ n,IsStarProjection (P n))
    {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hle : ∀ n,P n≤Q) (n : ℕ) : finiteJoin P n≤Q := by
  induction n with
  | zero => exact hQ.nonneg
  | succ n ih => exact join_le (finiteJoin_projection P n) (hP n) hQ ih (hle n)

end Kadison.ProjectionJoin

namespace Kadison.PositiveWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def threshold (B : H →L[ℂ] H) (r : ℝ) : H →L[ℂ] H :=
  Polar.rightSupport (B-r • (1:H →L[ℂ] H))⁺

lemma threshold_projection (B : H →L[ℂ] H) (r : ℝ) : IsStarProjection (threshold B r) :=
  Polar.isProjection_rightSupport _

lemma threshold_mem (M : VonNeumannAlgebra H) {B : H →L[ℂ] H} (hB : B∈M) (r : ℝ) :
    threshold B r∈M := by
  apply Polar.rightSupport_mem M
  apply Polar.posPart_mem M
  apply M.toStarSubalgebra.sub_mem hB
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  change (Complex.ofReal r) • (1:H →L[ℂ] H)∈M
  exact M.toStarSubalgebra.smul_mem M.one_mem _

lemma threshold_commute {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    Commute (threshold B r) B := by
  let a : H →L[ℂ] H := B-r • (1:H →L[ℂ] H)
  have hr : Commute (r • (1:H →L[ℂ] H)) B := (Commute.one_left B).smul_left r
  have hc : Commute a B := (Commute.refl B).sub_left hr
  have hp : Commute a⁺ B := hc.cfcₙ_real (·⁺)
  have hs : Commute a⁺ (star B) := by rwa [hB.star_eq]
  have hh : Commute (Polar.partialIsometry a⁺) B := Polar.partialIsometry_commutes a⁺ B hp hs
  rw [Polar.partialIsometry_of_nonneg (CFC.posPart_nonneg a)] at hh
  exact hh

lemma threshold_mul_shift {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    threshold B r*(B-r • (1:H →L[ℂ] H))=(B-r • (1:H →L[ℂ] H))⁺ := by
  let a := B-r • (1:H →L[ℂ] H)
  have ha : IsSelfAdjoint a := hB.sub ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _))
  have hp : Polar.rightSupport a⁺*a⁺=a⁺ := by
    simpa only [CFC.abs_of_nonneg _ (CFC.posPart_nonneg a)] using Polar.initial_mul_abs a⁺
  have hn : Polar.rightSupport a⁺*a⁻=0 :=
    Polar.rightSupport_mul_eq_zero_of_nonneg (CFC.posPart_nonneg a) (CFC.posPart_mul_negPart a)
  change Polar.rightSupport a⁺*a=a⁺
  nth_rw 2 [←CFC.posPart_sub_negPart a ha]
  rw [mul_sub,hp,hn,sub_zero]


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma threshold_lower {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    r • threshold B r≤B*threshold B r := by
  have hh := CFC.posPart_nonneg (B-r • (1:H →L[ℂ] H))
  rw [←threshold_mul_shift hB r,mul_sub,mul_smul_comm,mul_one,
    (threshold_commute hB r).eq] at hh
  exact sub_nonneg.mp hh

lemma threshold_remainder {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (r : ℝ) :
    B*(1-threshold B r)≤r • (1-threshold B r) := by
  let a := B-r • (1:H →L[ℂ] H)
  have ha : IsSelfAdjoint a := hB.sub ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one _))
  have he : (1-threshold B r)*a= -a⁻ := by
    rw [sub_mul,one_mul,threshold_mul_shift hB r]
    change a-a⁺= -a⁻
    nth_rw 1 [←CFC.posPart_sub_negPart a ha]
    abel
  have hh : (1-threshold B r)*a≤0 := he ▸ neg_nonpos.mpr (CFC.negPart_nonneg a)
  dsimp only [a] at hh
  rw [mul_sub,mul_smul_comm,mul_one] at hh
  have hc : Commute (1-threshold B r) B := (Commute.one_left B).sub_left (threshold_commute hB r)
  rw [hc.eq] at hh
  exact sub_nonpos.mp hh

lemma threshold_remainder_nonneg {B : H →L[ℂ] H} (hB : 0≤B) (r : ℝ) :
    0≤B*(1-threshold B r) := by
  exact Commute.mul_nonneg hB (threshold_projection B r).one_sub.nonneg
    (((Commute.one_left B).sub_left (threshold_commute (IsSelfAdjoint.of_nonneg hB) r)).symm)

lemma threshold_lower_whole {B : H →L[ℂ] H} (hB : 0≤B) (r : ℝ) :
    r • threshold B r≤B := by
  have hh := threshold_lower (IsSelfAdjoint.of_nonneg hB) r
  have hl : B*threshold B r≤B := by
    have hh := threshold_remainder_nonneg hB r
    rw [mul_sub,mul_one] at hh
    exact sub_nonneg.mp hh
  exact hh.trans hl

lemma threshold_remainder_norm {B : H →L[ℂ] H} (hB : 0≤B) {r : ℝ} (hr : 0≤r) :
    ‖B*(1-threshold B r)‖≤r := by
  have hh := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (threshold_remainder_nonneg hB r) (threshold_remainder (IsSelfAdjoint.of_nonneg hB) r)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hh
  exact hh.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left ((threshold_projection B r).one_sub.norm_le _) hr)

end Kadison.PositiveWOT
private theorem proj_coe (a : P) : IsStarProjection a ↔ IsStarProjection (a : Op E) := by
  rw [isStarProjection_iff', isStarProjection_iff']
  constructor
  · rintro ⟨hm, hs⟩
    exact ⟨congrArg Subtype.val hm, congrArg Subtype.val hs⟩
  · rintro ⟨hm, hs⟩
    exact ⟨Subtype.ext hm, Subtype.ext hs⟩

private theorem proj_range_le {p q : Op E} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : p ≤ q ↔ p.range ≤ q.range := by
  rw [hp.le_iff_mul_eq_right hq]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨p y, DFunLike.congr_fun h y⟩
  · intro h
    ext x
    have hx : p x ∈ q.range := h ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    change q (p x) = p x
    rw [← hy]
    exact DFunLike.congr_fun hq.isIdempotentElem.eq y

private theorem strong_sup (M : VonNeumannAlgebra E)
    (p : ℕ → Op E) (hp : ∀ n, IsStarProjection (p n)) (hpm : ∀ n, p n ∈ M)
    (hmono : Monotone p) :
    ∃ q : Op E, q ∈ M ∧ IsStarProjection q ∧ (∀ n, p n ≤ q) ∧
      (∀ x, Tendsto (fun n => p n x) atTop (𝓝 (q x))) ∧
      ∀ r : Op E, IsStarProjection r → (∀ n, p n ≤ r) → q ≤ r := by
  let U (n : ℕ) := (p n).range
  let W := (⨆ n, U n).topologicalClosure
  letI (n : ℕ) : (U n).HasOrthogonalProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp (hp n)).choose
  have hproj (n : ℕ) : p n = (U n).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp (hp n)).choose_spec
  have hU : Monotone U := fun _ _ h => (proj_range_le (hp _) (hp _)).mp (hmono h)
  let q := W.starProjection
  have hq : IsStarProjection q := isStarProjection_starProjection
  have hlim (x : E) : Tendsto (fun n => p n x) atTop (𝓝 (q x)) := by
    simpa only [hproj] using Submodule.starProjection_tendsto_closure_iSup U hU x
  have hqm : q ∈ M := by
    change q ∈ M.carrier
    rw [← M.centralizer_centralizer']
    intro Y hY
    ext x
    change Y (q x) = q (Y x)
    have hy : Tendsto (fun n => Y (p n x)) atTop (𝓝 (Y (q x))) :=
      Y.continuous.continuousAt.tendsto.comp (hlim x)
    apply tendsto_nhds_unique hy
    have hcomm : (fun n => Y (p n x)) = fun n => p n (Y x) := by
      funext n
      exact DFunLike.congr_fun (hY (p n) (hpm n)).symm x
    rw [hcomm]
    exact hlim (Y x)
  refine ⟨q, hqm, hq, ?_, hlim, ?_⟩
  · intro n
    apply (proj_range_le (hp n) hq).mpr
    simpa only [q, Submodule.range_starProjection] using
      (le_iSup U n).trans (iSup U).le_topologicalClosure
  · intro r hr hpr
    apply (proj_range_le hq hr).mpr
    change q.range ≤ r.range
    rw [show q.range = W by exact W.range_starProjection]
    apply Submodule.topologicalClosure_minimal
    · exact iSup_le fun n => (proj_range_le (hp n) hr).mp (hpr n)
    · have hset : (r.range : Set E) = {x : E | r x = x} := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact DFunLike.congr_fun hr.isIdempotentElem.eq y
        · intro hx
          exact ⟨x, hx⟩
      rw [hset]
      exact isClosed_eq r.continuous continuous_id

private def traceRe (Ω : E) (a : Op E) : ℝ := (⟪Ω, a Ω⟫_ℂ).re

private theorem traceRe_mono (Ω : E) : Monotone (traceRe Ω) := by
  intro a b hab
  have h := ((ContinuousLinearMap.le_def a b).mp hab).re_inner_nonneg_right Ω
  change 0 ≤ (⟪Ω, (b - a) Ω⟫_ℂ).re at h
  rw [sub_apply, inner_sub_right, Complex.sub_re] at h
  exact sub_nonneg.mp h

private theorem traceRe_join (M : VonNeumannAlgebra E) (Ω : E)
    (ht : Tracial M.toStarSubalgebra Ω) {p q : Op E} (hpm : p ∈ M) (hqm : q ∈ M)
    (hq : IsStarProjection q) :
    traceRe Ω (Kadison.ProjectionJoin.join p q) ≤ traceRe Ω p + traceRe Ω q := by
  let x := (1 - p) * q
  have hx : x ∈ M := M.mul_mem (M.sub_mem M.one_mem hpm) hqm
  let v := Kadison.Polar.partialIsometry x
  have hv : v ∈ M := Kadison.Polar.partialIsometry_mem_vonNeumann M hx
  let a : M.toStarSubalgebra := ⟨v, hv⟩
  have h := congrArg (fun z : ℂ => ((starRingEnd ℂ) z).re) (ht (star a) a)
  change ((starRingEnd ℂ) ⟪(star v * v) Ω, Ω⟫_ℂ).re =
    ((starRingEnd ℂ) ⟪(v * star v) Ω, Ω⟫_ℂ).re at h
  simp only [inner_conj_symm] at h
  have hvinitial : star v * v = Kadison.Polar.rightSupport x := Kadison.Polar.partialIsometry_initial x
  rw [hvinitial] at h
  have hs : traceRe Ω (Kadison.Polar.leftSupport x) ≤ traceRe Ω q := by
    change traceRe Ω (v * star v) ≤ _
    change traceRe Ω (Kadison.Polar.rightSupport x) = traceRe Ω (v * star v) at h
    rw [← h]
    apply traceRe_mono Ω
    apply Kadison.Polar.rightSupport_le x q hq
    change ((1 - p) * q) * q = (1 - p) * q
    rw [mul_assoc, hq.isIdempotentElem.eq]
  change (⟪Ω, (p + Kadison.Polar.leftSupport x) Ω⟫_ℂ).re ≤ _
  rw [add_apply, inner_add_right, Complex.add_re]
  exact add_le_add le_rfl hs

private theorem traceRe_faithful_projection (Ω : E) (ht : Tracial P Ω)
    (he : DenseRange (ev P Ω)) (a : P) (ha : IsStarProjection a)
    (hzero : traceRe Ω a.val = 0) : a.val = 0 := by
  have ha' := (proj_coe a).mp ha
  have hnorm : ‖(a : Op E) Ω‖ ^ 2 = traceRe Ω a.val := by
    change ‖(a : Op E) Ω‖ ^ 2 = (⟪Ω, (a : Op E) Ω⟫_ℂ).re
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right]
    change RCLike.re ⟪Ω, ((a : Op E).adjoint * (a : Op E)) Ω⟫_ℂ = _
    rw [show (a : Op E).adjoint = (a : Op E) from ha'.isSelfAdjoint.star_eq,
      ha'.isIdempotentElem.eq]
    try rfl
  have haΩ : ev P Ω a = 0 := by
    change (a : Op E) Ω = 0
    rw [hzero] at hnorm
    exact norm_eq_zero.mp (by nlinarith)
  have hsaΩ : ev P Ω (star a) = 0 := by
    apply norm_eq_zero.mp
    rw [ev_star_norm Ω ht a, haΩ, norm_zero]
  ext x
  change a.val x = 0
  refine he.induction_on x (isClosed_eq a.val.continuous continuous_const) ?_
  intro b
  change ev P Ω (a * b) = 0
  apply norm_eq_zero.mp
  rw [← ev_star_norm Ω ht, star_mul]
  change ‖(star b : P).val (ev P Ω (star a))‖ = 0
  rw [hsaΩ, map_zero, norm_zero]

open Kadison.ProjectionJoin in
private theorem countable_join_bound (M : VonNeumannAlgebra E) (Ω : E)
    (ht : Tracial M.toStarSubalgebra Ω)
    (p : ℕ → Op E) (hp : ∀ n, IsStarProjection (p n)) (hpm : ∀ n, p n ∈ M)
    (b : ℕ → ℝ) (hb : Summable b) (htrace : ∀ n, traceRe Ω (p n) ≤ b n) :
    ∃ q : Op E, q ∈ M ∧ IsStarProjection q ∧ (∀ n, p n ≤ q) ∧
      traceRe Ω q ≤ ∑' n, b n ∧
      ∀ r : Op E, IsStarProjection r → (∀ n, p n ≤ r) → q ≤ r := by
  obtain ⟨q, hqm, hq, hpq, hlim, hleast⟩ := strong_sup M (finiteJoin p)
    (finiteJoin_projection p) (finiteJoin_mem M p hpm) (finiteJoin_mono p)
  refine ⟨q, hqm, hq, fun n => (le_finiteJoin_succ p hp n).trans (hpq (n + 1)), ?_,
    fun r hr hpr => hleast r hr (finiteJoin_le p hp hr hpr)⟩
  have hlim' : Tendsto (fun n => traceRe Ω (Kadison.ProjectionJoin.finiteJoin p n))
      atTop (𝓝 (traceRe Ω q)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (hlim Ω))
  apply le_of_tendsto_of_tendsto hlim' hb.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => simp [Kadison.ProjectionJoin.finiteJoin, traceRe]
  | succ n ih =>
    change traceRe Ω (join (finiteJoin p n) (p n)) ≤ ∑ j ∈ Finset.range (n + 1), b j
    rw [Finset.sum_range_succ]
    exact (traceRe_join M Ω ht (Kadison.ProjectionJoin.finiteJoin_mem M p hpm n)
      (hpm n) (hp n)).trans (add_le_add ih (htrace n))

private theorem phi_mono (hc : IsClosed (P : Set (Op E))) (φ : P →ₗ[ℂ] ℂ)
    (hφ : ∀ a : P, 0 ≤ φ (star a * a)) {a b : P} (hab : (a : Op E) ≤ (b : Op E)) :
    (φ a).re ≤ (φ b).re := by
  letI := hc
  have hpos : 0 ≤ ((b - a : P) : Op E) := sub_nonneg.mpr hab
  let c : P := ⟨CFC.sqrt ((b - a : P) : Op E), by
    rw [CFC.sqrt_eq_real_sqrt _ hpos]
    exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (b - a).property⟩
  have hcs : star (c : Op E) = (c : Op E) := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hc2 : star c * c = b - a := by
    apply Subtype.ext
    change star (c : Op E) * (c : Op E) = ((b - a : P) : Op E)
    rw [hcs]
    exact CFC.sqrt_mul_sqrt_self _ hpos
  have h := (RCLike.nonneg_iff.mp (hφ c)).1
  rw [hc2, map_sub] at h
  change 0 ≤ (φ b - φ a).re at h
  rw [Complex.sub_re] at h
  exact sub_nonneg.mp h

private theorem projection_uniform (Ω : E)
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (ht : Tracial P Ω) (he : DenseRange (ev P Ω))
    (φ : P →ₗ[ℂ] ℂ) (hφ : ∀ a : P, 0 ≤ φ (star a * a)) (hnormal : ProjectionNormal φ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : P, IsStarProjection a → traceRe Ω a.val < δ → (φ a).re < ε := by
  classical
  by_contra! h
  let M : VonNeumannAlgebra E := ⟨P, hP⟩
  have hc : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
  let g : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hg (n : ℕ) : 0 < g n := by dsimp [g]; positivity
  choose a ha htrace hlarge using fun n => h (g n) (hg n)
  let p (n : ℕ) : Op E := (a n : Op E)
  have hs : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : ∑' n, g n = 2 := by
    simp only [g, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have htail (n : ℕ) : ∃ q : Op E, q ∈ M ∧ IsStarProjection q ∧ (∀ j, p (n + j) ≤ q) ∧
      traceRe Ω q ≤ 2 * g n ∧
      ∀ r : Op E, IsStarProjection r → (∀ j, p (n + j) ≤ r) → q ≤ r := by
    have hbd (j : ℕ) : traceRe Ω (p (n + j)) ≤ g n * g j := by
      change traceRe Ω (p (n + j)) ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ j
      rw [← pow_add]
      exact (htrace _).le
    obtain ⟨q, hqm, hq, hle, hqtrace, hleast⟩ := countable_join_bound M Ω ht
      (fun j => p (n + j)) (fun j => (proj_coe _).mp (ha _)) (fun j => (a _).property)
      (fun j => g n * g j) (hs.mul_left _) hbd
    refine ⟨q, hqm, hq, hle, ?_, hleast⟩
    rw [tsum_mul_left, hsum, mul_comm] at hqtrace
    exact hqtrace
  choose q hqm hq hpq hqt hql using htail
  have hanti : Antitone q := by
    intro m n hmn
    apply hql n _ (hq m)
    intro j
    have heq : n + j = m + (n - m + j) := by omega
    rw [heq]
    exact hpq m _
  let c (n : ℕ) : Op E := 1 - q n
  have hcproj (n : ℕ) : IsStarProjection (c n) := (hq n).one_sub
  have hcm (n : ℕ) : c n ∈ M := M.sub_mem M.one_mem (hqm n)
  have hcmono : Monotone c := fun _ _ hmn => sub_le_sub_left (hanti hmn) 1
  obtain ⟨w, hwm, hw, hcw, hwlim, hwleast⟩ := strong_sup M c hcproj hcm hcmono
  have htw (n : ℕ) : traceRe Ω (1 - w) ≤ 2 * g n := by
    have hle : 1 - w ≤ q n := by
      have hx := sub_le_sub_left (hcw n) (1 : Op E)
      simpa only [c, sub_sub_cancel] using hx
    exact (traceRe_mono Ω hle).trans (hqt n)
  have hglim : Tendsto g atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : traceRe Ω (1 - w) = 0 := by
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa only [mul_zero] using hglim.const_mul 2) (Eventually.of_forall htw)
    · have hle := traceRe_mono Ω hw.one_sub.nonneg
      simpa [traceRe] using hle
  let y : P := ⟨1 - w, M.sub_mem M.one_mem hwm⟩
  have hw1 : w = 1 := (sub_eq_zero.mp
    (traceRe_faithful_projection Ω ht he y ((proj_coe y).mpr hw.one_sub) hzero)).symm
  let u (n : ℕ) : P := ⟨c n, hcm n⟩
  have hu (n : ℕ) : IsStarProjection (u n) := (proj_coe _).mpr (hcproj n)
  have hlim : Tendsto (fun n => φ (u n)) atTop (𝓝 (φ 1)) := by
    apply hnormal u 1 hu (IsStarProjection.one _) ?_ (fun _ => mul_one _) ?_
    · intro m n hmn
      exact Subtype.ext (((hcproj m).le_iff_mul_eq_left (hcproj n)).mp (hcmono hmn))
    · intro r hr hcr
      apply Subtype.ext
      change (1 : Op E) * (r : Op E) = 1
      rw [one_mul]
      have hle : w ≤ (r : Op E) :=
        hwleast r.val ((proj_coe r).mp hr) fun n =>
          ((hcproj n).le_iff_mul_eq_left ((proj_coe r).mp hr)).mpr (congrArg Subtype.val (hcr n))
      rw [hw1] at hle
      have hle' := ((IsStarProjection.one (Op E)).le_iff_mul_eq_left ((proj_coe r).mp hr)).mp hle
      simpa only [one_mul] using hle'
  have hupper (n : ℕ) : (φ (u n)).re ≤ (φ 1).re - ε := by
    let z : P := ⟨q n, hqm n⟩
    have hle : p n ≤ q n := by simpa only [Nat.add_zero] using hpq n 0
    have hz : (φ (a n)).re ≤ (φ z).re := phi_mono hc φ hφ hle
    have heq : u n = 1 - z := rfl
    rw [heq, map_sub, Complex.sub_re]
    linarith [hlarge n]
  have hle := le_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp hlim) (Eventually.of_forall hupper)
  linarith
private theorem trace_mul_star (Ω : E) (ht : Tracial P Ω) (b : P) :
    traceRe Ω ((b : Op E) * star (b : Op E)) = ‖ev P Ω b‖ ^ 2 := by
  change (⟪Ω, ((b : Op E) * star (b : Op E)) Ω⟫_ℂ).re = _
  rw [← ev_star_norm Ω ht b]
  change (⟪Ω, (b : Op E) ((b : Op E).adjoint Ω)⟫_ℂ).re = ‖(b : Op E).adjoint Ω‖ ^ 2
  have h := adjoint_inner_right (b : Op E).adjoint Ω ((b : Op E).adjoint Ω)
  rw [adjoint_adjoint] at h
  rw [h]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem cut_approximation (M : VonNeumannAlgebra E) (Ω : E)
    (ht : Tracial M.toStarSubalgebra Ω) (b : M.toStarSubalgebra) {t δ : ℝ}
    (htp : 0 < t) (hsmall : ‖ev M.toStarSubalgebra Ω b‖ ^ 2 < t ^ 2 * δ) :
    ∃ p : M.toStarSubalgebra, IsStarProjection p ∧ traceRe Ω p.val < δ ∧
      ‖((1 - p : M.toStarSubalgebra) : Op E) * (b : Op E)‖ ≤ t := by
  let B : Op E := b.val * star b.val
  have hB : 0 ≤ B := mul_star_self_nonneg _
  have hBm : B ∈ M := M.mul_mem b.property (M.star_mem' b.property)
  let p := Kadison.PositiveWOT.threshold B (t ^ 2)
  have hp : IsStarProjection p := Kadison.PositiveWOT.threshold_projection _ _
  have hpM : p ∈ M := Kadison.PositiveWOT.threshold_mem M hBm _
  refine ⟨⟨p, hpM⟩, (proj_coe _).mpr hp, ?_, ?_⟩
  · have hlow := traceRe_mono Ω (Kadison.PositiveWOT.threshold_lower_whole hB (t ^ 2))
    have hi : traceRe Ω ((t ^ 2) • p) = t ^ 2 * traceRe Ω p := by
      unfold traceRe
      rw [smul_apply]
      have hinner : ⟪Ω, (t ^ 2 : ℝ) • p Ω⟫_ℂ = (t ^ 2 : ℝ) • ⟪Ω, p Ω⟫_ℂ := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right]
      rw [hinner] <;> exact RCLike.smul_re (K := ℂ) _ _
    rw [hi, trace_mul_star Ω ht b] at hlow
    exact lt_of_mul_lt_mul_left (hlow.trans_lt hsmall) (sq_nonneg t)
  · change ‖(1 - p) * b.val‖ ≤ t
    have hnorm : ‖(1 - p) * b.val‖ ^ 2 = ‖(1 - p) * (B * (1 - p))‖ := by
      rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hp.one_sub.isSelfAdjoint.star_eq]
      congr 1 <;> noncomm_ring
    have hCut := Kadison.PositiveWOT.threshold_remainder_norm hB (sq_nonneg t)
    change ‖B * (1 - p)‖ ≤ t ^ 2 at hCut
    have hbnd := calc
      ‖(1 - p) * (B * (1 - p))‖ ≤ ‖1 - p‖ * ‖B * (1 - p)‖ := norm_mul_le _ _
      _ ≤ 1 * t ^ 2 := mul_le_mul (hp.one_sub.norm_le _) hCut (norm_nonneg _) zero_le_one
      _ = t ^ 2 := one_mul _
    exact (sq_le_sq₀ (norm_nonneg _) htp.le).mp (hnorm.trans_le hbnd)

private theorem cut_phi_lower (φ : P →ₗ[ℂ] ℂ)
    (hφ : ∀ a : P, 0 ≤ φ (star a * a)) {C : ℝ}
    (hC : ∀ a : P, ‖φ a‖ ≤ C * ‖a‖) (hC₀ : 0 ≤ C)
    {p b : P} (hp : IsStarProjection p) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hsmall : ‖((1 - p : P) : Op E) * (b : Op E)‖ ≤ t) :
    (φ 1).re - (φ p).re - 3 * C * t ≤ (φ (star (1 - b) * (1 - b))).re := by
  let q : P := 1 - p
  have hq : IsStarProjection q := hp.one_sub
  have hqn : ‖q‖ ≤ 1 := ((proj_coe q).mp hq).norm_le _
  let z := q * b
  let x := 1 - b
  have hzn : ‖z‖ ≤ t := hsmall
  have heq : star (q * x) * (q * x) - q = -(star z * q) - q * z + star z * z := by
    have hqx : q * x = q - z := by simp [x, z, mul_sub]
    calc
      _ = q * q - star z * q - q * z + star z * z - q := by
        rw [hqx, star_sub, hq.isSelfAdjoint.star_eq]
        noncomm_ring
      _ = _ := by rw [hq.isIdempotentElem.eq]; abel
  have hnorm : ‖star (q * x) * (q * x) - q‖ ≤ 3 * t := by
    rw [heq]
    have h₁ : ‖star z * q‖ ≤ t := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      simpa only [mul_one] using mul_le_mul hzn hqn (norm_nonneg _) ht
    have h₂ : ‖q * z‖ ≤ t := by
      refine (norm_mul_le _ _).trans ?_
      simpa only [one_mul] using mul_le_mul hqn hzn (norm_nonneg _) zero_le_one
    have h₃ : ‖star z * z‖ ≤ t * t := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul hzn hzn (norm_nonneg _) ht
    have h₄ := (norm_add_le (-(star z * q) - q * z) (star z * z)).trans
      (add_le_add (norm_sub_le (-(star z * q)) (q * z)) le_rfl)
    rw [norm_neg] at h₄
    nlinarith [mul_le_mul_of_nonneg_left ht₁ ht]
  have herr : (φ q).re - (φ (star (q * x) * (q * x))).re ≤ 3 * C * t := by
    have h := (Complex.abs_re_le_norm (φ (star (q * x) * (q * x) - q))).trans
      ((hC _).trans (mul_le_mul_of_nonneg_left hnorm hC₀))
    rw [map_sub, Complex.sub_re] at h
    have hh := (abs_le.mp h).1
    linarith
  have hadd : star (q * x) * (q * x) + star (p * x) * (p * x) = star x * x := by
    calc
      _ = star x * ((q * q) * x) + star x * ((p * p) * x) := by
        simp only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
        noncomm_ring
      _ = _ := by
        rw [hq.isIdempotentElem.eq, hp.isIdempotentElem.eq, ← mul_add, ← add_mul]
        change star x * ((1 - p + p) * x) = _
        rw [sub_add_cancel, one_mul]
  have hpositive := (RCLike.nonneg_iff.mp (hφ (p * x))).1
  change 0 ≤ (φ (star (p * x) * (p * x))).re at hpositive
  have hsplit := congrArg (fun a : P => (φ a).re) hadd
  simp only [map_add, Complex.add_re] at hsplit
  change (φ 1).re - (φ p).re - 3 * C * t ≤ (φ (star x * x)).re
  change (φ (1 - p)).re - (φ (star (q * x) * (q * x))).re ≤ 3 * C * t at herr
  rw [map_sub, Complex.sub_re] at herr
  linarith

private theorem mass_proof : H2 := by
  intro E _ _ _ P Ω hP hΩ ht he φ hφ hnormal
  let M : VonNeumannAlgebra E := ⟨P, hP⟩
  have hc : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
  letI := hc
  letI : PartialOrder P := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing P := CStarAlgebra.spectralOrderedRing _
  obtain ⟨f, hf⟩ := positive_bundle hc φ hφ
  obtain ⟨C, hC⟩ := f.exists_norm_apply_le
  have hbound (a : P) : ‖φ a‖ ≤ (C : ℝ) * ‖a‖ := by simpa only [hf] using hC a
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let t : ℝ := min 1 (ε / (12 * ((C : ℝ) + 1)))
  have ht₀ : 0 < t := lt_min zero_lt_one (by positivity)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : 3 * (C : ℝ) * t ≤ ε / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 12 * ((C : ℝ) + 1))).mp
      (min_le_right 1 (ε / (12 * ((C : ℝ) + 1))))
    nlinarith
  obtain ⟨δ, hδ, hδp⟩ := projection_uniform Ω hP ht he φ hφ hnormal (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((φ 1).re / (t ^ 2 * δ))
  refine ⟨N, fun n hn => ?_⟩
  have hnpos : 0 ≤ (n : ℝ) + 1 := by positivity
  have hlarge : (φ 1).re ≤ ((n : ℝ) + 1) * (t ^ 2 * δ) := by
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_iff₀ (by positivity : 0 < t ^ 2 * δ)).mp (hN.le.trans (by linarith))
  have hlow : (φ 1).re - ε / 2 ≤ energyInf Ω φ n 1 := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨b, rfl⟩
    by_cases hsmall : ‖ev P Ω b‖ ^ 2 < t ^ 2 * δ
    · obtain ⟨p, hp, hptr, hpn⟩ := cut_approximation M Ω ht b ht₀ hsmall
      have hpφ := hδp p hp hptr
      have hφb := cut_phi_lower φ hφ hbound C.coe_nonneg hp ht₀.le ht₁ hpn
      unfold energy
      have hnn : 0 ≤ ((n : ℝ) + 1) * ‖ev P Ω b‖ ^ 2 := by positivity
      linarith
    · have hcost := hlarge.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) hnpos)
      have hnn : 0 ≤ (φ (star (1 - b) * (1 - b))).re :=
        (RCLike.nonneg_iff.mp (hφ (1 - b))).1
      unfold energy
      linarith
  have hup := energyInf_le Ω φ hφ n (1 : P)
  rw [star_one, one_mul] at hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem solve : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intro E _ _ _ _
  intro P Ω hP hΩ htrace hdense φ hφ hnormal
  have ht : Tracial P Ω := fun a b => htrace a.val a.property b.val b.property
  have he : DenseRange (ev P Ω) := by
    change Dense (Set.range (ev P Ω))
    convert hdense using 1
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  exact approx_main parallel_proof mass_proof P Ω hP hΩ ht he φ hφ hnormal

end
end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2.solve

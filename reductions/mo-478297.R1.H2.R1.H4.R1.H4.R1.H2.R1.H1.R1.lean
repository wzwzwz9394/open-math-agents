import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

private abbrev Vectors (ι L : Type) := PiLp 2 (fun _ : ι => L)

section

variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def liftCLM (J : K →L[ℂ] L) : Vectors ι K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      J.comp (PiLp.proj 2 (fun _ : ι => K) i))

lemma lift_apply (J : K →L[ℂ] L) (w : Vectors ι K) (i : ι) :
    liftCLM J w i = J (w i) := rfl

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def DiffuseFiniteFactor (P : StarSubalgebra ℂ (E →L[ℂ] E)) : Prop :=
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧
  (∀ x ∈ P, x ∈ Set.centralizer (P : Set (E →L[ℂ] E)) →
    ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
  (¬ ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p) ∧
  (∀ v ∈ P, star v * v = 1 → v * star v = 1)

private def TracialModel (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
  DiffuseFiniteFactor P

private def MatrixCorner (P U : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (m : ℕ) (e : E →L[ℂ] E) : Prop :=
  U ≤ P ∧ 1 ≤ m ∧
  ∃ α : Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] U,
    ∃ i : Fin m, e = (α (Matrix.single i i 1) : E →L[ℂ] E) ∧
      e ∈ U ∧ IsStarProjection e ∧ (⟪e Ω, Ω⟫_ℂ).re = 1 / (m : ℝ)

end

section

variable {ι L : Type} [Fintype ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def Acts (X : Matrix ι ι (L →L[ℂ] L)) (Q : Vectors ι L →L[ℂ] Vectors ι L) : Prop :=
  ∀ w i, Q w i = ∑ j, X i j (w j)

end

section

variable {n : ℕ} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def ScalarAction (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) : Prop :=
  ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L,
    A ∈ U ↔ ∃ C : Matrix (Rows n) (Rows n) ℂ, ∀ w i, A w i = ∑ j, C i j • w j

private def MatrixAction (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) : Prop :=
  ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L,
    A ∈ P ↔ ∃ C : Matrix (Rows n) (Rows n) (L →L[ℂ] L), (∀ i j, C i j ∈ N) ∧ Acts C A

private def PackedModel (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (Ω : Vectors (Rows n) L) (e : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) : Prop :=
  TracialModel P Ω ∧ MatrixCorner P U Ω (Fintype.card (Rows n)) e ∧
  ScalarAction U ∧ MatrixAction N P ∧
  (∀ x i, e x i = if i = (false, false, none) then x i else 0) ∧
  (∀ x ∈ P, x ∈ Set.centralizer (U : Set (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) →
    ∃ y ∈ N, x = liftCLM y)

end

-- Transfer the finite test vectors to a finite sum of the trace representation.
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    DiffuseFiniteFactor M →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (Q : Vectors (Fin n) K →L[ℂ] Vectors (Fin n) K),
      (∀ i j, X i j ∈ M) → Acts X Q →
    ∀ w z : Vectors (Fin n) K,
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L)
      (ρ : M ≃⋆ₐ[ℂ] N) (J : K →L[ℂ] Vectors (Rows n) L)
      (Q' : Vectors (Fin n) (Vectors (Rows n) L) →L[ℂ] Vectors (Fin n) (Vectors (Rows n) L))
      (Y : Matrix (Fin n) (Fin n) M),
      TracialModel N Ω ∧
      (∀ x : M, ‖(ρ x : L →L[ℂ] L)‖ = ‖(x : K →L[ℂ] K)‖) ∧
      (∀ i j, (Y i j : K →L[ℂ] K) = X i j) ∧
      Acts (fun i j => liftCLM (ρ (Y i j) : L →L[ℂ] L)) Q' ∧ ‖Q'‖ ≤ ‖Q‖ ∧ ‖J‖ ≤ 1 ∧
      (∀ (x : M) k, liftCLM (ρ x : L →L[ℂ] L) (J k) = J ((x : K →L[ℂ] K) k)) ∧
      (∀ i, J.adjoint (J (w i)) = w i) ∧ (∀ i, J.adjoint (J (z i)) = z i) ∧
      Q'.comp (liftCLM J) = (liftCLM J).comp Q ∧
      Q'.adjoint.comp (liftCLM J) = (liftCLM J).comp Q.adjoint

-- Realize the full matrix algebra on its tracial Hilbert space.
def H2 : Prop :=
  ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L] (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L),
    TracialModel N Ω → ∀ n : ℕ,
    ∃ (D : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
      (α : N ≃⋆ₐ[ℂ] D)
      (P U : StarSubalgebra ℂ
        (Vectors (Rows n) (Vectors (Rows n) L) →L[ℂ] Vectors (Rows n) (Vectors (Rows n) L)))
      (Ω' : Vectors (Rows n) (Vectors (Rows n) L))
      (e : Vectors (Rows n) (Vectors (Rows n) L) →L[ℂ] Vectors (Rows n) (Vectors (Rows n) L)),
      (∀ x : N, (α x : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) =
        liftCLM (x : L →L[ℂ] L)) ∧
      (∀ x : N, ‖(α x : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ = ‖(x : L →L[ℂ] L)‖) ∧
      PackedModel D P U Ω' e

-- Place the normalized test operator in two copies of an off-diagonal block.
def H3 : Prop :=
  ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (N : StarSubalgebra ℂ (L →L[ℂ] L)) (n : ℕ),
    ∀ (P U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
      (Ω : Vectors (Rows n) L) (e : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L),
    PackedModel N P U Ω e →
    ∀ (T : L →L[ℂ] L) (X : Matrix (Fin n) (Fin n) (L →L[ℂ] L))
      (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L),
    (∀ i j, X i j ∈ N) → Acts X Q → ∀ w z : Vectors (Fin n) L,
    ∃ (a v u : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) (ξ η : Vectors (Rows n) L),
      a ∈ P ∧ star a = a ∧ ‖a‖ ≤ 1 ∧ v ∈ U ∧ u ∈ U ∧
      star v = v ∧ star u = u ∧ v * v = 1 ∧ u * u = 1 ∧
      v * u = -(u * v) ∧ Commute a v ∧ Commute a u ∧ v ξ = ξ ∧ v η = η ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ⟪(liftCLM (ι := Rows n) T * a - a * liftCLM (ι := Rows n) T) ξ, η⟫_ℂ =
        ⟪(liftCLM (ι := Fin n) T * Q - Q * liftCLM (ι := Fin n) T) w, z⟫_ℂ

-- Complete the self-adjoint contraction to a trace-zero symmetry.
def H4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω ξ η : E),
    Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P →
    (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    ∀ (G a v u : E →L[ℂ] E), a ∈ P → star a = a → ‖a‖ ≤ 1 → v ∈ P → u ∈ P →
    star v = v → star u = u → v * v = 1 → u * u = 1 →
    v * u = -(u * v) → Commute a v → Commute a u →
    Commute G v → Commute G u → v ξ = ξ → v η = η →
    ∃ s ∈ P, star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ⟪(G * s - s * G) ξ, η⟫_ℂ = ⟪(G * a - a * G) ξ, η⟫_ℂ
section
variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

lemma lift_bound (J : K →L[ℂ] L) (w : Vectors ι K) :
    ‖liftCLM J w‖ ≤ ‖J‖ * ‖w‖ := by
  have hs : ‖liftCLM J w‖ ^ 2 ≤ (‖J‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [lift_apply, ← mul_pow]
    gcongr
    exact J.le_opNorm (w i)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hs

lemma lift_opNorm (J : K →L[ℂ] L) : ‖(liftCLM J : Vectors ι K →L[ℂ] Vectors ι L)‖ ≤ ‖J‖ :=
  opNorm_le_bound _ (norm_nonneg _) (lift_bound J)

variable [CompleteSpace K] [CompleteSpace L]

lemma lift_inner_adjoint (J : K →L[ℂ] L) (w : Vectors ι K) (z : Vectors ι L) :
    ⟪liftCLM J w, z⟫_ℂ = ⟪w, liftCLM J.adjoint z⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lift_apply, lift_apply, adjoint_inner_right]

lemma transferred_commutator
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (ρ : M ≃⋆ₐ[ℂ] N) (J : K →L[ℂ] L)
    (hJ : ∀ (Y : M) x, (ρ Y : L →L[ℂ] L) (J x) = J ((Y : K →L[ℂ] K) x))
    (T : K →L[ℂ] K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) (hJn : ‖J‖ ≤ 1)
    (hρ : ∀ Y : M, ‖(ρ Y : L →L[ℂ] L)‖ = ‖(Y : K →L[ℂ] K)‖) :
    ∀ Y ∈ N,
      ‖((J.comp T).comp J.adjoint) * Y - Y * ((J.comp T).comp J.adjoint)‖ ≤ δ * ‖Y‖ := by
  intro Y hY
  let x := ρ.symm ⟨Y, hY⟩
  have hx : (ρ x : L →L[ℂ] L) = Y := congrArg Subtype.val (ρ.apply_symm_apply ⟨Y, hY⟩)
  have hleft : Y.comp J = J.comp (x : K →L[ℂ] K) := by
    ext z
    simpa only [comp_apply, hx] using hJ x z
  have hstar : (star Y).comp J = J.comp (star (x : K →L[ℂ] K)) := by
    ext z
    have hyx : (ρ (star x) : L →L[ℂ] L) = star Y := by
      rw [map_star]
      exact congrArg star hx
    change star Y (J z) = J (((star x : M) : K →L[ℂ] K) z)
    rw [← hyx]
    exact hJ (star x) z
  have hright : J.adjoint.comp Y = (x : K →L[ℂ] K).comp J.adjoint := by
    have ha := congrArg adjoint hstar
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using ha
  have hcomm :
      ((J.comp T).comp J.adjoint) * Y - Y * ((J.comp T).comp J.adjoint) =
        (J.comp (T * (x : K →L[ℂ] K) - (x : K →L[ℂ] K) * T)).comp J.adjoint := by
    ext z
    have h₁ := DFunLike.congr_fun hleft (T (J.adjoint z))
    have h₂ := DFunLike.congr_fun hright z
    simp only [comp_apply] at h₁ h₂
    simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply, map_sub, h₁, h₂]
  rw [hcomm, ← hx, hρ]
  calc
    _ ≤ ‖J.comp (T * (x : K →L[ℂ] K) - (x : K →L[ℂ] K) * T)‖ * ‖J.adjoint‖ :=
      opNorm_comp_le _ _
    _ ≤ (‖J‖ * ‖T * (x : K →L[ℂ] K) - (x : K →L[ℂ] K) * T‖) * ‖J.adjoint‖ :=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ δ * ‖(x : K →L[ℂ] K)‖ := by
      rw [adjoint.norm_map]
      calc
        _ ≤ 1 * (δ * ‖(x : K →L[ℂ] K)‖) * 1 := by
          gcongr
          exact hT _ x.property
        _ = _ := by simp

lemma transferred_pair
    (J : K →L[ℂ] L)
    (T : K →L[ℂ] K)
    (Q : Vectors ι K →L[ℂ] Vectors ι K) (Q' : Vectors ι L →L[ℂ] Vectors ι L)
    (hQ : Q'.comp (liftCLM J) = (liftCLM J).comp Q)
    (hQa : Q'.adjoint.comp (liftCLM J) = (liftCLM J).comp Q.adjoint)
    (w z : Vectors ι K) (hw : ∀ i, J.adjoint (J (w i)) = w i)
    (hz : ∀ i, J.adjoint (J (z i)) = z i) :
    ⟪(liftCLM (ι := ι) ((J.comp T).comp J.adjoint) * Q' -
      Q' * liftCLM (ι := ι) ((J.comp T).comp J.adjoint)) (liftCLM J w), liftCLM J z⟫_ℂ =
    ⟪(liftCLM (ι := ι) T * Q - Q * liftCLM (ι := ι) T) w, z⟫_ℂ := by
  have hw₁ : liftCLM J.adjoint (liftCLM J w) = w := by ext i; exact hw i
  have hz₁ : liftCLM J.adjoint (liftCLM J z) = z := by ext i; exact hz i
  have hQw : Q' (liftCLM J w) = liftCLM J (Q w) := DFunLike.congr_fun hQ w
  have hQz : Q'.adjoint (liftCLM J z) = liftCLM J (Q.adjoint z) :=
    DFunLike.congr_fun hQa z
  have hadj : (liftCLM (ι := ι) J).adjoint = liftCLM (ι := ι) J.adjoint := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro x
    rw [adjoint_inner_left, lift_inner_adjoint, adjoint_adjoint]
  have hfix₁ : (liftCLM J.adjoint).comp Q' = Q.comp (liftCLM J.adjoint) := by
    simpa only [adjoint_comp, adjoint_adjoint, hadj] using congrArg adjoint hQa
  have hfix₂ : (liftCLM J.adjoint).comp Q'.adjoint = Q.adjoint.comp (liftCLM J.adjoint) := by
    simpa only [adjoint_comp, hadj] using congrArg adjoint hQ
  have hQw₁ : liftCLM J.adjoint (liftCLM J (Q w)) = Q w := by
    rw [← hQw]
    exact (DFunLike.congr_fun hfix₁ (liftCLM J w)).trans (congrArg Q hw₁)
  have hQz₁ : liftCLM J.adjoint (liftCLM J (Q.adjoint z)) = Q.adjoint z := by
    rw [← hQz]
    exact (DFunLike.congr_fun hfix₂ (liftCLM J z)).trans (congrArg (Q.adjoint) hz₁)
  have hD : ∀ x : Vectors ι L,
      liftCLM ((J.comp T).comp J.adjoint) x =
        liftCLM J (liftCLM T (liftCLM J.adjoint x)) := by
    intro x
    ext i
    rfl
  simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply, inner_sub_left]
  congr 1
  · rw [hQw, hD, hQw₁, lift_inner_adjoint, hz₁]
  · rw [← adjoint_inner_right Q', ← adjoint_inner_right Q, hQz, hD, hw₁,
      lift_inner_adjoint, hQz₁]

end

section Diagonal

variable {n : ℕ} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma scalar_commute
    (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hU : ScalarAction U) (T : L →L[ℂ] L) (x : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)
    (hx : x ∈ U) : Commute (liftCLM T) x := by
  obtain ⟨C, hC⟩ := (hU x).mp hx
  show liftCLM T * x = x * liftCLM T
  ext w i
  change T (x w i) = x (liftCLM T w) i
  rw [hC, hC, map_sum]
  simp only [lift_apply, map_smul]

set_option maxHeartbeats 800000 in
private lemma diag_bounds
    (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (Ω : Vectors (Rows n) L) (e : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)
    (h : PackedModel N P U Ω e) (T : L →L[ℂ] L) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ y ∈ N, ‖T * y - y * T‖ ≤ δ * ‖y‖) :
    (∀ x ∈ P, e * x = x → x * e = x →
      ‖liftCLM T * x - x * liftCLM T‖ ≤ δ * ‖x‖) ∧
    (∀ x ∈ P, x ∈ Set.centralizer (U : Set (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) →
      ‖liftCLM T * x - x * liftCLM T‖ ≤ δ * ‖x‖) := by
  classical
  obtain ⟨_, _, _, hP, he, hrel⟩ := h
  let i₀ : Rows n := (false, false, none)
  constructor
  · intro x hx hl hr
    obtain ⟨C, hCN, hC⟩ := (hP x).mp hx
    have he' : ∀ w, e w = PiLp.single 2 i₀ (w i₀) := by
      intro w
      ext i
      rw [he, PiLp.single_apply]
      change (if i = i₀ then w i else 0) = (if i = i₀ then w i₀ else 0)
      by_cases hi : i = i₀ <;> simp [hi]
    have hsingle : ∀ z : L, x (PiLp.single 2 i₀ z) i₀ = C i₀ i₀ z := by
      intro z
      rw [hC]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        rw [PiLp.single_eq_of_ne 2 hj, map_zero]
      · simp
    have hform : ∀ w, x w = PiLp.single 2 i₀ (C i₀ i₀ (w i₀)) := by
      intro w
      have hlw : e (x w) = x w := DFunLike.congr_fun hl w
      have hrw : x (e w) = x w := DFunLike.congr_fun hr w
      rw [he'] at hlw hrw
      have hval : x w i₀ = C i₀ i₀ (w i₀) := by rw [← hrw, hsingle]
      rw [← hval]
      exact hlw.symm
    have hn : ‖C i₀ i₀‖ ≤ ‖x‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro z
      rw [← hsingle]
      calc
        _ ≤ ‖x (PiLp.single 2 i₀ z)‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Rows n => L) _ _
        _ ≤ ‖x‖ * ‖(PiLp.single 2 i₀ z : Vectors (Rows n) L)‖ := x.le_opNorm _
        _ = _ := by exact congrArg _ (PiLp.norm_single 2 (fun _ : Rows n => L) i₀ _)
    have hm : ∀ w : Vectors (Rows n) L, (liftCLM (ι := Rows n) T * x - x * liftCLM (ι := Rows n) T) w =
        PiLp.single 2 i₀ ((T * C i₀ i₀ - C i₀ i₀ * T) (w i₀)) := by
      intro w
      ext i
      simp only [sub_apply, PiLp.sub_apply, ContinuousLinearMap.mul_def, comp_apply, lift_apply, hform, PiLp.single_apply]
      by_cases hi : i = i₀
      · subst i
        simp
      · simp [hi]
    apply opNorm_le_bound _ (by positivity)
    intro w
    rw [hm, PiLp.norm_single 2 (fun _ : Rows n => L) i₀]
    calc
      _ ≤ ‖T * C i₀ i₀ - C i₀ i₀ * T‖ * ‖w i₀‖ := le_opNorm _ _
      _ ≤ (δ * ‖x‖) * ‖w‖ := by
        exact mul_le_mul ((hT _ (hCN i₀ i₀)).trans
          (mul_le_mul_of_nonneg_left hn hδ)) (PiLp.norm_apply_le (p := 2) (β := fun _ : Rows n => L) _ _) (norm_nonneg _) (by positivity)
  · intro x hx hU
    obtain ⟨y, hy, rfl⟩ := hrel x hx hU
    have hcomm : liftCLM T * liftCLM y - liftCLM y * liftCLM T =
        (liftCLM (T * y - y * T) : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) := by
      ext w i
      rfl
    have hn : ‖y‖ ≤ ‖(liftCLM y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro z
      calc
        _ = ‖liftCLM y (PiLp.single 2 i₀ z) i₀‖ := by simp [lift_apply]
        _ ≤ ‖liftCLM y (PiLp.single 2 i₀ z)‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Rows n => L) _ _
        _ ≤ ‖(liftCLM y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ *
            ‖(PiLp.single 2 i₀ z : Vectors (Rows n) L)‖ := le_opNorm _ _
        _ = _ := by exact congrArg _ (PiLp.norm_single 2 (fun _ : Rows n => L) i₀ _)
    rw [hcomm]
    exact (lift_opNorm _).trans ((hT _ hy).trans (mul_le_mul_of_nonneg_left hn hδ))

end Diagonal

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  intro K _ _ _ _ _ M hM hfac hdif hfin T δ hδ hT n X B Q hX hB hQ w z ε hε
  have hData : DiffuseFiniteFactor M := ⟨hM, hfac, hdif, hfin⟩
  obtain ⟨L, i₁, i₂, i₃, i₄, N, Ω, ρ, J, Q', Y, hN, hρnorm, hY, hQ', hQnorm, hJnorm,
    hJ, hJw, hJz, hIQ, hIQa⟩ := h₁ K M hData n X Q hX hQ w z
  obtain ⟨D, α, P, U, Ω', e, hα, hαnorm, hmodel⟩ := h₂ L N Ω hN n
  let σ : M ≃⋆ₐ[ℂ] D := ρ.trans α
  have hσ : ∀ (y : M) k, (σ y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) (J k) =
      J ((y : K →L[ℂ] K) k) := by
    intro y k
    change (α (ρ y) : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) (J k) = _
    rw [hα]
    exact hJ y k
  have hσnorm : ∀ y : M,
      ‖(σ y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ = ‖(y : K →L[ℂ] K)‖ := by
    intro y
    change ‖(α (ρ y) : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ = _
    rw [hαnorm]
    exact hρnorm y
  let T' := (J.comp T).comp J.adjoint
  have hT' : ∀ y ∈ D, ‖T' * y - y * T'‖ ≤ δ * ‖y‖ :=
    transferred_commutator M D σ J hσ T δ hδ hT hJnorm hσnorm
  let X' : Matrix (Fin n) (Fin n) (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) :=
    fun i j => σ (Y i j)
  have hX' : ∀ i j, X' i j ∈ D := fun i j => (σ (Y i j)).property
  have hActs : Acts X' Q' := by
    intro x i
    rw [hQ' x i]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L => A (x j)) (hα (ρ (Y i j))).symm
  obtain ⟨a, v, u, ξ, η, haP, ha, han, hvU, huU, hv, hu, hv₂, hu₂, hvu, hav, hau,
    hξ, hη, hξn, hηn, htest⟩ :=
    h₃ (Vectors (Rows n) L) D n P U Ω' e hmodel T' X' Q' hX' hActs (liftCLM J w) (liftCLM J z)
  have hcorner := hmodel.2.1
  have hcomm := scalar_commute U hmodel.2.2.1 T'
  have hbounds := diag_bounds D P U Ω' e hmodel T' δ hδ hT'
  obtain ⟨s, hsP, hs, hs₂, hs₀, hscomm⟩ :=
    h₄ _ P Ω' ξ η hmodel.1.2.2.2.1 hmodel.1.2.1 (liftCLM T') a v u
      haP ha han (hcorner.1 hvU) (hcorner.1 huU) hv hu hv₂ hu₂ hvu hav hau
      (hcomm v hvU) (hcomm u huU) hξ hη
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    P, U, Ω', ξ, η, Fintype.card (Rows n), liftCLM T', e, s, ?_, hcorner,
    fun x hx => (hcomm x hx).eq, hbounds.1, hbounds.2, hsP, hs, hs₂, hs₀, ?_, ?_, ?_⟩
  · obtain ⟨hΩ, ht, hc, hb, hf, hd, hi⟩ := hmodel.1
    exact ⟨hΩ, ht, hc, hb, fun x hx hcx => hf x hx hcx, hd, hi⟩
  · refine hξn.trans (mul_le_mul hQnorm ?_ (norm_nonneg _) (norm_nonneg _))
    exact (lift_bound J w).trans (by simpa using mul_le_mul_of_nonneg_right hJnorm (norm_nonneg w))
  · exact hηn.trans ((lift_bound J z).trans
      (by simpa using mul_le_mul_of_nonneg_right hJnorm (norm_nonneg z)))
  · have hB' : B = liftCLM T := by
      ext x i
      exact hB x i
    rw [hscomm, htest, transferred_pair J T Q Q' hIQ hIQa w z hJw hJz, hB']
    exact le_add_of_nonneg_right hε.le

end

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

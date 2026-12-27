import OMAStatements.S_mo_111225

namespace OMA.P111225

open OMA.S_mo_111225 TensorProduct

universe u v

section Frob

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]

/-- a pair of dual families -/
structure Dual (ε : A →ₗ[K] K) (n : ℕ) (x y : Fin n → A) : Prop where
  h1 : ∀ a, ∑ i, ε (a * x i) • y i = a
  h2 : ∀ a, ∑ i, ε (a * y i) • x i = a

/-- a basis and its dual basis for the nondegenerate form `(a, b) ↦ ε (a * b)` (Mathlib's `dualBasis`) -/
theorem exists_dual [FiniteDimensional K A] (ε : A →ₗ[K] K) (hε : ∀ a, (∀ b, ε (a * b) = 0) → a = 0) :
    ∃ (n : ℕ) (x y : Fin n → A), Dual ε n x y := by
  let B : LinearMap.BilinForm K A := (LinearMap.mul K A).compr₂ ε
  have hB : B.Nondegenerate := .ofSeparatingLeft hε
  have h n (c : Module.Basis (Fin n) K A) a : ∑ i, ε (a * c i) • B.dualBasis hB c i = a := by
    simpa [B] using (B.dualBasis hB c).sum_repr a
  have := h _ (B.dualBasis hB (Module.finBasis K A))
  rw [LinearMap.BilinForm.dualBasis_dualBasis hB ⟨fun a b => congrArg ε (mul_comm a b)⟩] at this
  exact ⟨_, _, _, this, h _ _⟩

variable {ε : A →ₗ[K] K} {n : ℕ} {x y : Fin n → A}

/-- the Casimir element -/
def cas (K : Type u) [Field K] {A : Type v} [CommRing A] [Algebra K A] {n : ℕ} (x y : Fin n → A) : A ⊗[K] A :=
  ∑ i, x i ⊗ₜ[K] y i

/-- contraction of the second factor -/
noncomputable def P (ε : A →ₗ[K] K) : A ⊗[K] A →ₗ[K] A := (TensorProduct.rid K A).toLinearMap ∘ₗ LinearMap.lTensor A ε

theorem P_tmul (a b : A) : P ε (a ⊗ₜ[K] b) = ε b • a := by simp [P]

theorem P_mul (a : A) (w : A ⊗[K] A) : P ε ((a ⊗ₜ[K] 1) * w) = a * P ε w := by
  induction w using TensorProduct.induction_on <;> simp_all [mul_add, P_tmul]

/-- an element of the tensor square from its contractions -/
theorem rebuild (D : Dual ε n x y) (w : A ⊗[K] A) : ∑ i, P ε ((1 ⊗ₜ[K] x i) * w) ⊗ₜ[K] y i = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp_all [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  | tmul u v =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, P_tmul, mul_comm _ v, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, D.h1]

theorem cas_comm (D : Dual ε n x y) (a : A) : (a ⊗ₜ[K] 1) * cas K x y = (1 ⊗ₜ[K] a) * cas K x y := by
  rw [← rebuild D ((1 ⊗ₜ a) * cas K x y)]
  simp [cas, Finset.mul_sum, P_tmul, ← mul_assoc, mul_comm _ a, D.h2]

theorem cas_swap (D : Dual ε n x y) : TensorProduct.comm K A A (cas K x y) = cas K x y := by
  rw [← rebuild D (TensorProduct.comm K A A (cas K x y))]
  simp [cas, Finset.mul_sum, P_tmul, D.h1]

/-- the standard coproduct -/
noncomputable def D0 (K : Type u) [Field K] {A : Type v} [CommRing A] [Algebra K A] {n : ℕ} (x y : Fin n → A) :
    A →ₗ[K] A ⊗[K] A :=
  LinearMap.mulRight K (cas K x y) ∘ₗ (TensorProduct.mk K A A).flip 1

theorem D0_apply (a : A) : D0 K x y a = (a ⊗ₜ[K] 1) * cas K x y := rfl

theorem D0_sum (a : A) : D0 K x y a = ∑ i, (a * x i) ⊗ₜ[K] y i := by
  simp [D0_apply, cas, Finset.mul_sum]

theorem D0_right (D : Dual ε n x y) (a : A) : D0 K x y a = (1 ⊗ₜ[K] a) * cas K x y := cas_comm D a

theorem D0_mul (a b : A) : D0 K x y (a * b) = (a ⊗ₜ[K] 1) * D0 K x y b := by
  rw [D0_apply, D0_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem D0_mul' (D : Dual ε n x y) (a b : A) : D0 K x y (a * b) = D0 K x y a * (1 ⊗ₜ[K] b) := by
  rw [mul_comm a b, D0_right D, D0_right D, mul_comm _ (1 ⊗ₜ[K] b), ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem frob_eq (D : Dual ε n x y) {Δ : A →ₗ[K] A ⊗[K] A} (h : FrobRel Δ) (a : A) : Δ a = D0 K x y (P ε (Δ 1) * a) := by
  have hw a : (a ⊗ₜ[K] 1) * Δ 1 = (1 ⊗ₜ[K] a) * Δ 1 := by
    rw [← (h a 1).1, mul_one, ← one_mul a, (h 1 a).2, mul_comm, one_mul]
  have h1 : Δ 1 = D0 K x y (P ε (Δ 1)) := by
    conv_lhs => rw [← rebuild D (Δ 1)]
    rw [D0_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hw, P_mul, mul_comm]
  rw [← mul_one a, (h a 1).1, mul_one, mul_comm (P ε (Δ 1)), D0_mul, ← h1]

theorem pants (D : Dual ε n x y) {Δ : A →ₗ[K] A ⊗[K] A} (c : A) (h : ∀ a, Δ a = D0 K x y (c * a)) : Pants Δ := by
  refine ⟨fun a b => ⟨by rw [h, h, ← D0_mul, mul_left_comm], by rw [h, h, ← D0_mul' D, mul_assoc]⟩, fun a => ?_,
    fun a => ?_⟩
  · have key (b : A) (w : A ⊗[K] A) :
        TensorProduct.comm K A A ((b ⊗ₜ[K] 1) * w) = (1 ⊗ₜ[K] b) * TensorProduct.comm K A A w := by
      induction w using TensorProduct.induction_on <;> simp_all [mul_add]
    rw [h, D0_apply, key, cas_swap D, cas_comm D]
  · have e3 j : Δ (c * a * x j) = ∑ i, (c * a * x i) ⊗ₜ[K] (y i * (c * x j)) := by
      rw [h, show c * (c * a * x j) = c * a * (c * x j) by ring, D0_mul' D, D0_sum, Finset.sum_mul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h a, D0_sum]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, e3]
    simp only [h, D0_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by congr 2; ring

end Frob

end OMA.P111225

open OMA.P111225 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_111225.main :=
  ⟨fun K _ A _ _ _ ε hε =>
    let ⟨n, x, y, D⟩ := exists_dual ε hε
    ⟨D0 K x y, LinearMap.mul' K A (cas K x y), fun a => by simp [D0_sum, D.h1],
      fun Δ => ⟨fun h => ⟨P ε (Δ 1), frob_eq D h.1, fun c hc => by
          simp [hc 1, D0_right D, cas, Finset.mul_sum, P_tmul, D.h2]⟩,
        fun ⟨c, hc, _⟩ => pants D c hc⟩,
      fun c => ⟨fun ⟨ε', h⟩ => .of_mul_eq_one (∑ i, ε' (x i) • y i) (by
          simpa [D0_right D, cas, Finset.mul_sum, mul_smul_comm] using h 1),
        fun hc => let ⟨u, hu⟩ := hc.exists_left_inv
          ⟨ε ∘ₗ LinearMap.mulLeft K u, fun a => by simp [D0_sum, ← mul_assoc, hu, D.h1]⟩⟩,
      fun c a => by
        simp only [D0_sum, cas, map_sum, LinearMap.mul'_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring,
      fun Δ h => pants D _ (frob_eq D h)⟩,
   fun K _ =>
    have D : Dual (LinearMap.id : K →ₗ[K] K) 1 (fun _ => 1) (fun _ => 1) := ⟨by simp, by simp⟩
    let Δ c := D0 K (fun _ : Fin 1 => (1 : K)) (fun _ => 1) ∘ₗ LinearMap.mulLeft K c
    have hΔ (c a : K) : Δ c a = (c * a) ⊗ₜ[K] 1 := by simp [Δ, D0_sum]
    ⟨Δ, hΔ, fun c => pants D c fun _ => rfl, fun c c' =>
      ⟨fun ⟨g, hg⟩ => by simpa [hΔ, show ∀ r, g r = r from g.commutes] using congrArg (LinearMap.mul' K K) (hg 1),
        by rintro rfl; exact ⟨.refl, fun a => by simp [hΔ]⟩⟩⟩⟩

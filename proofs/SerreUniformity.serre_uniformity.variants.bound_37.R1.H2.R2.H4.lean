import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R2

/-!
# Upper bound `|E[p]| ≤ p^2` on geometric `p`-torsion

For any elliptic curve `E` over `ℚ` and prime `p > 37`, move `E.baseChange (AlgebraicClosure ℚ)`
to short Weierstrass form by an explicit unit-scaling variable change (`vc1Hom`). By strong
induction using Mathlib's `WeierstrassCurve.preΨ'` division polynomials and the two-point
addition/doubling x-coordinate identities, every nonzero `p`-torsion point has its x-coordinate
among the at most `(p^2 - 1)/2` roots of `preΨ' p`, giving at most `p^2` points total.
-/

open WeierstrassCurve Polynomial

namespace LP10SerreH4

section ShortChange

variable {K : Type*} [Field K]

/-- Explicit unit-scaling variable change putting a curve over a characteristic-zero field into
short Weierstrass normal form. -/
noncomputable def toShortVC (W : WeierstrassCurve K) : VariableChange K :=
  let s : K := -W.a₁ / 2
  let r : K := -(W.a₂ - s * W.a₁ - s ^ 2) / 3
  let t : K := -(W.a₃ + r * W.a₁) / 2
  ⟨1, r, s, t⟩

lemma toShortVC_a₁ [CharZero K] (W : WeierstrassCurve K) : (toShortVC W • W).a₁ = 0 := by
  simp only [toShortVC, WeierstrassCurve.variableChange_a₁, inv_one, Units.val_one, one_mul]
  ring

lemma toShortVC_a₂ [CharZero K] (W : WeierstrassCurve K) : (toShortVC W • W).a₂ = 0 := by
  simp only [toShortVC, WeierstrassCurve.variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul]
  ring

lemma toShortVC_a₃ [CharZero K] (W : WeierstrassCurve K) : (toShortVC W • W).a₃ = 0 := by
  simp only [toShortVC, WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
  ring

lemma vc1_equation_iff (W : WeierstrassCurve K) (r s t x y : K) :
    (VariableChange.mk 1 r s t • W).toAffine.Equation (x - r) (y - s * (x - r) - t) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  have h :
      (y - s * (x - r) - t) ^ 2 + (W.a₁ + 2 * s) * (x - r) * (y - s * (x - r) - t) +
          (W.a₃ + r * W.a₁ + 2 * t) * (y - s * (x - r) - t) -
          ((x - r) ^ 3 + (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) * (x - r) ^ 2 +
            (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) *
              (x - r) +
            (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁)) =
        y ^ 2 + W.a₁ * x * y + W.a₃ * y -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by ring
  rw [h]

lemma vc1_nonsingular_iff (W : WeierstrassCurve K) (r s t x y : K) :
    (VariableChange.mk 1 r s t • W).toAffine.Nonsingular (x - r) (y - s * (x - r) - t) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, Affine.nonsingular_iff, vc1_equation_iff]
  refine and_congr_right fun _ => ?_
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    inv_one, Units.val_one, one_pow, one_mul]
  have hX :
      (W.a₁ + 2 * s) * (y - s * (x - r) - t) -
          (3 * (x - r) ^ 2 + 2 * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) * (x - r) +
            (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t)) =
        (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) +
          s * (2 * y + W.a₁ * x + W.a₃) := by ring
  have hY :
      2 * (y - s * (x - r) - t) + (W.a₁ + 2 * s) * (x - r) + (W.a₃ + r * W.a₁ + 2 * t) =
        2 * y + W.a₁ * x + W.a₃ := by ring
  have hsub2 : ∀ y' a₁' x' a₃' : K, y' ≠ -y' - a₁' * x' - a₃' ↔ 2 * y' + a₁' * x' + a₃' ≠ 0 := by
    intro y' a₁' x' a₃'
    rw [ne_eq, ne_eq, not_iff_not]
    constructor <;> intro h <;> linear_combination h
  rw [← sub_ne_zero, hsub2, show ∀ a b : K, (a ≠ b) ↔ a - b ≠ 0 from fun _ _ => sub_ne_zero.symm, hsub2]
  have ha1 : W.toAffine.a₁ = W.a₁ := rfl
  have ha2 : W.toAffine.a₂ = W.a₂ := rfl
  have ha3 : W.toAffine.a₃ = W.a₃ := rfl
  have ha4 : W.toAffine.a₄ = W.a₄ := rfl
  rw [sub_zero, ha1, ha2, ha3, ha4]
  constructor
  · rintro (h | h)
    · by_contra hc
      push Not at hc
      apply h
      linear_combination hX + hc.1 + s * hc.2
    · exact Or.inr (fun hy => h (by linear_combination hY + hy))
  · rintro (h | h)
    · by_cases hy : 2 * y + W.a₁ * x + W.a₃ = 0
      · exact Or.inl (fun hx => h (by linear_combination -hX + hx - s * hy))
      · exact Or.inr (fun hy' => hy (by linear_combination -hY + hy'))
    · exact Or.inr (fun hy' => h (by linear_combination -hY + hy'))

lemma vc1_negY (W : WeierstrassCurve K) (r s t x y : K) :
    (VariableChange.mk 1 r s t • W).toAffine.negY (x - r) (y - s * (x - r) - t) =
      W.toAffine.negY x y - s * (x - r) - t := by
  simp only [Affine.negY, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₃,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

lemma vc1_slope [DecidableEq K] (W : WeierstrassCurve K) (r s t x₁ x₂ y₁ y₂ : K)
    (he₁ : W.toAffine.Equation x₁ y₁) (he₂ : W.toAffine.Equation x₂ y₂) :
    (VariableChange.mk 1 r s t • W).toAffine.slope (x₁ - r) (x₂ - r)
        (y₁ - s * (x₁ - r) - t) (y₂ - s * (x₂ - r) - t) =
      if x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ then 0 else W.toAffine.slope x₁ x₂ y₁ y₂ - s := by
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = W.toAffine.negY x₁ y₂
    · have hy' : y₁ - s * (x₁ - r) - t =
          (VariableChange.mk 1 r s t • W).toAffine.negY (x₁ - r) (y₂ - s * (x₁ - r) - t) := by
        rw [vc1_negY, hy]
      rw [Affine.slope_of_Y_eq rfl hy', if_pos (And.intro rfl hy)]
    · have hy_eq : y₁ = y₂ := by
        rw [Affine.equation_iff] at he₁ he₂
        have hfac : (y₁ - y₂) * (y₁ - W.toAffine.negY x₁ y₂) = 0 := by
          simp only [Affine.negY]
          linear_combination he₁ - he₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy))
      subst hy_eq
      have hy' : y₁ - s * (x₁ - r) - t ≠
          (VariableChange.mk 1 r s t • W).toAffine.negY (x₁ - r) (y₁ - s * (x₁ - r) - t) := by
        rw [vc1_negY]; intro h; exact hy (by linear_combination h)
      have hyne : y₁ - s * (x₁ - r) - t ≠
          -(y₁ - s * (x₁ - r) - t) - (W.a₁ + 2 * s) * (x₁ - r) - (W.a₃ + r * W.a₁ + 2 * t) := by
        intro h; apply hy; simp only [Affine.negY]; linear_combination h
      have hyne0 : y₁ ≠ -y₁ - W.a₁ * x₁ - W.a₃ := by
        simpa only [Affine.negY] using hy
      have hd_ne : y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) ≠ 0 := sub_ne_zero.mpr hyne0
      simp only [Affine.slope, if_true,
        Affine.negY, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        inv_one, Units.val_one, one_pow, one_mul, if_neg hyne, if_neg (by simpa only [Affine.negY] using hyne0)]
      have hd :
          (y₁ - s * (x₁ - r) - t) -
            (-(y₁ - s * (x₁ - r) - t) - (W.a₁ + 2 * s) * (x₁ - r) - (W.a₃ + r * W.a₁ + 2 * t)) =
          y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) := by ring
      have hd_ne2 : x₁ * W.a₁ + W.a₃ + y₁ * 2 ≠ 0 := fun h => hd_ne (by linear_combination h)
      rw [hd, if_neg (by simpa only [true_and] using hyne0)]
      have hsub_eq : y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) = x₁ * W.a₁ + W.a₃ + y₁ * 2 := by ring
      rw [hsub_eq]
      apply mul_right_cancel₀ hd_ne2
      ring_nf
      field_simp [hd_ne2]
      ring
  · have hx' : x₁ - r ≠ x₂ - r := fun h => hx (by linear_combination h)
    have h1 : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
    rw [if_neg h1, Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx']
    ring

/-- The translation map induced by `VariableChange.mk 1 r s t` as an injective additive
homomorphism on affine points. -/
noncomputable def vc1Hom [DecidableEq K] (W : WeierstrassCurve K) (r s t : K) :
    W.toAffine.Point →+ (VariableChange.mk 1 r s t • W).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x - r) (y - s * (x - r) - t) ((vc1_nonsingular_iff W r s t x y).mpr h)
  map_zero' := rfl
  map_add' := by
    intro P Q
    cases P with
    | zero =>
      change (match (0 : W.toAffine.Point) + Q with | .zero => .zero | .some x y h => _) =
        (0 : (VariableChange.mk 1 r s t • W).toAffine.Point) + _
      rw [zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change (match Affine.Point.some x₁ y₁ h₁ + 0 with | .zero => .zero | .some x y h => _) =
          Affine.Point.some _ _ _ + 0
        rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rcases hxy with ⟨rfl, hy⟩
          have hy' : y₁ - s * (x₁ - r) - t =
              (VariableChange.mk 1 r s t • W).toAffine.negY (x₁ - r) (y₂ - s * (x₁ - r) - t) := by
            rw [vc1_negY, hy]
          rw [Affine.Point.add_of_Y_eq rfl hy, Affine.Point.add_of_Y_eq rfl hy']
          rfl
        · have hxy' : ¬(x₁ - r = x₂ - r ∧
              y₁ - s * (x₁ - r) - t =
                (VariableChange.mk 1 r s t • W).toAffine.negY (x₂ - r) (y₂ - s * (x₂ - r) - t)) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := by linear_combination hx
            subst hx'
            rw [vc1_negY] at hy
            exact hxy ⟨rfl, by linear_combination hy⟩
          rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
          have hsl : (VariableChange.mk 1 r s t • W).toAffine.slope (x₁ - r) (x₂ - r)
              (y₁ - s * (x₁ - r) - t) (y₂ - s * (x₂ - r) - t) =
              W.toAffine.slope x₁ x₂ y₁ y₂ - s := by
            have h := vc1_slope W r s t x₁ x₂ y₁ y₂ h₁.1 h₂.1
            rwa [if_neg hxy] at h
          change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
          rw [Affine.Point.some.injEq]
          refine ⟨?_, ?_⟩
          · simp only [Affine.addX, hsl, WeierstrassCurve.variableChange_a₁,
              WeierstrassCurve.variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul]
            ring
          · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, hsl,
              WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
              WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
            ring

lemma vc1Hom_injective [DecidableEq K] (W : WeierstrassCurve K) (r s t : K) :
    Function.Injective (vc1Hom W r s t) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [vc1Hom] at h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [vc1Hom] at h
    | some x₂ y₂ h₂ =>
      simp only [vc1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Affine.Point.some.injEq] at h
      have hx : x₁ = x₂ := by linear_combination h.1
      subst hx
      have hy : y₁ = y₂ := by linear_combination h.2
      subst hy
      rfl

end ShortChange

section ShortDivision

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation of the short-Weierstrass division polynomial `ψ_n(x₀, y₀)`. -/
noncomputable def psiVal (W : WeierstrassCurve K) (x₀ y₀ : K) (n : ℕ) : K :=
  (W.preΨ' n).eval x₀ * if Even n then 2 * y₀ else 1

lemma short_b₂ (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) : W.b₂ = 0 := by
  simp [WeierstrassCurve.b₂, h₁, h₂]

lemma short_b₄ (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    W.b₄ = 2 * W.a₄ := by
  simp [WeierstrassCurve.b₄, h₁, h₃]

lemma short_b₆ (W : WeierstrassCurve K) (h₃ : W.a₃ = 0) : W.b₆ = 4 * W.a₆ := by
  simp [WeierstrassCurve.b₆, h₃]

lemma short_b₈ (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    W.b₈ = -W.a₄ ^ 2 := by
  simp [WeierstrassCurve.b₈, h₁, h₂, h₃]

lemma short_eval_Ψ₂Sq (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₀ y₀ : K} (heq : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆) :
    W.Ψ₂Sq.eval x₀ = (2 * y₀) ^ 2 := by
  rw [WeierstrassCurve.Ψ₂Sq, short_b₂ W h₁ h₂, short_b₄ W h₁ h₃, short_b₆ W h₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination -4 * heq

lemma psiVal_zero (W : WeierstrassCurve K) (x₀ y₀ : K) : psiVal W x₀ y₀ 0 = 0 := by
  simp [psiVal]

lemma psiVal_one (W : WeierstrassCurve K) (x₀ y₀ : K) : psiVal W x₀ y₀ 1 = 1 := by
  simp [psiVal]

lemma psiVal_two (W : WeierstrassCurve K) (x₀ y₀ : K) : psiVal W x₀ y₀ 2 = 2 * y₀ := by
  simp [psiVal]

lemma psiVal_three (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x₀ y₀ : K) :
    psiVal W x₀ y₀ 3 = 3 * x₀ ^ 4 + 6 * W.a₄ * x₀ ^ 2 + 12 * W.a₆ * x₀ - W.a₄ ^ 2 := by
  rw [psiVal, if_neg (by decide : ¬Even 3), mul_one, preΨ'_three, WeierstrassCurve.Ψ₃,
    short_b₂ W h₁ h₂, short_b₄ W h₁ h₃, short_b₆ W h₃, short_b₈ W h₁ h₂ h₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, eval_neg]
  ring

lemma psiVal_four (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x₀ y₀ : K) :
    psiVal W x₀ y₀ 4 =
      4 * y₀ * (x₀ ^ 6 + 5 * W.a₄ * x₀ ^ 4 + 20 * W.a₆ * x₀ ^ 3 -
        5 * W.a₄ ^ 2 * x₀ ^ 2 - 4 * W.a₄ * W.a₆ * x₀ - 8 * W.a₆ ^ 2 - W.a₄ ^ 3) := by
  rw [psiVal, if_pos (by decide : Even 4), preΨ'_four, WeierstrassCurve.preΨ₄,
    short_b₂ W h₁ h₂, short_b₄ W h₁ h₃, short_b₆ W h₃, short_b₈ W h₁ h₂ h₃]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, eval_neg, eval_sub]
  ring

lemma psiVal_even (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₀ y₀ : K} (heq : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆) {m : ℕ} (hm : 3 ≤ m) :
    psiVal W x₀ y₀ (2 * m) * (2 * y₀) =
      psiVal W x₀ y₀ m *
        (psiVal W x₀ y₀ (m + 2) * psiVal W x₀ y₀ (m - 1) ^ 2 -
          psiVal W x₀ y₀ (m - 2) * psiVal W x₀ y₀ (m + 1) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : 2 * (k + 3) = 2 * (k + 3) := rfl
  have hs1 : k + 3 + 2 = k + 5 := by omega
  have hs2 : k + 3 - 1 = k + 2 := by omega
  have hs3 : k + 3 - 2 = k + 1 := by omega
  have hs4 : k + 3 + 1 = k + 4 := by omega
  rw [hs1, hs2, hs3, hs4]
  simp only [psiVal, if_pos (even_two_mul (k + 3)), W.preΨ'_even k,
    eval_sub, eval_mul, eval_pow]
  by_cases hk : Even k
  · have h3 : ¬Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    have h5 : ¬Even (k + 5) := by rw [Nat.even_add]; simp [hk, show ¬Even 5 by decide]
    have h1' : ¬Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h2' : Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h4' : Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    simp only [if_neg h3, if_neg h5, if_neg h1', if_pos h2', if_pos h4']
    ring
  · have h3 : Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    have h5 : Even (k + 5) := by rw [Nat.even_add]; simp [hk, show ¬Even 5 by decide]
    have h1' : Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h2' : ¬Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h4' : ¬Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    simp only [if_pos h3, if_pos h5, if_pos h1', if_neg h2', if_neg h4']
    ring

lemma psiVal_odd (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₀ y₀ : K} (heq : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆) {m : ℕ} (hm : 2 ≤ m) :
    psiVal W x₀ y₀ (2 * m + 1) =
      psiVal W x₀ y₀ (m + 2) * psiVal W x₀ y₀ m ^ 3 -
        psiVal W x₀ y₀ (m - 1) * psiVal W x₀ y₀ (m + 1) ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hs1 : k + 2 + 2 = k + 4 := by omega
  have hs2 : k + 2 - 1 = k + 1 := by omega
  have hs3 : k + 2 + 1 = k + 3 := by omega
  rw [hs1, hs2, hs3]
  have hodd : ¬Even (2 * (k + 2) + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k + 2, rfl⟩
  simp only [psiVal, if_neg hodd, mul_one, W.preΨ'_odd k,
    eval_sub, eval_mul, eval_pow]
  have hψ2 := short_eval_Ψ₂Sq W h₁ h₂ h₃ heq
  by_cases hk : Even k
  · have h4 : Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    have h2' : Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h1' : ¬Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h3' : ¬Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    simp only [if_pos hk, if_pos h4, if_pos h2', if_neg h1', if_neg h3', eval_pow, hψ2, eval_one]
    ring
  · have h4 : ¬Even (k + 4) := by rw [Nat.even_add]; simp [hk, show Even 4 by decide]
    have h2' : ¬Even (k + 2) := by rw [Nat.even_add]; simp [hk, show Even 2 by decide]
    have h1' : Even (k + 1) := by rw [Nat.even_add]; simp [hk, show ¬Even 1 by decide]
    have h3' : Even (k + 3) := by rw [Nat.even_add]; simp [hk, show ¬Even 3 by decide]
    simp only [if_neg hk, if_neg h4, if_neg h2', if_pos h1', if_pos h3', eval_pow, hψ2, eval_one]
    ring

lemma short_eq_iff (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (x y : K) : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff]
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ ↔ _
  rw [h₁, h₂, h₃]; simp

lemma short_negY (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (x y : K) :
    W.toAffine.negY x y = -y := by
  simp [Affine.negY, h₁, h₃]

lemma short_addX_of_X_ne [DecidableEq K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    {x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) :
    W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
  simp [Affine.addX, Affine.slope_of_X_ne hx, h₁, h₂]

lemma short_addX_self [DecidableEq K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₁ y₁ : K} (hy : y₁ ≠ 0) :
    W.toAffine.addX x₁ x₁ (W.toAffine.slope x₁ x₁ y₁ y₁) =
      ((3 * x₁ ^ 2 + W.a₄) / (2 * y₁)) ^ 2 - 2 * x₁ := by
  have hyne : y₁ ≠ W.toAffine.negY x₁ y₁ := by
    rw [short_negY W h₁ h₃]
    intro h; apply hy
    have h2 : (2 : K) * y₁ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hyne' : y₁ ≠ -y₁ := by simpa only [short_negY W h₁ h₃] using hyne
  simp only [Affine.addX, Affine.slope, if_true, short_negY W h₁ h₃, if_neg hyne']
  change ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - -y₁)) ^ 2 +
      W.a₁ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - -y₁)) - W.a₂ - x₁ - x₁ = _
  rw [h₁, h₂]
  have hd : y₁ - -y₁ = 2 * y₁ := by ring
  rw [hd]; ring

/-- Difference of x-coordinates of `P + Q` and `P - Q` on a short Weierstrass curve. -/
lemma id1_add_sub {A B x₁ y₁ x₂ y₂ : K}
    (hx : x₁ ≠ x₂)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (he₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B) :
    (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) - (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) =
      -4 * y₁ * y₂ / (x₁ - x₂) ^ 2 := by
  have _ := he₁; have _ := he₂
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hne]
  ring

/-- Doubling x-coordinate identity linking `2P`, `Q`, `P - Q`, `P + Q`. -/
lemma id2_double {A B x₁ y₁ x₂ y₂ : K}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ 0)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (he₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B) :
    let xd := ((3 * x₁ ^ 2 + A) / (2 * y₁)) ^ 2 - 2 * x₁
    let xp := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    let xm := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
    4 * y₁ ^ 2 * (xd - x₂) = (x₁ - xm) * (x₁ - xp) * (x₁ - x₂) ^ 2 := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have h2y : 2 * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy
  dsimp only
  field_simp [hne, h2y]
  have h_mid :
      (x₁ * (x₁ - x₂) ^ 2 - ((y₁ + y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2)) *
          (x₁ * (x₁ - x₂) ^ 2 - ((y₁ - y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2)) =
        (y₁ ^ 2 - y₂ ^ 2) ^ 2 -
          2 * (2 * x₁ + x₂) * (x₁ - x₂) ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
          (2 * x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 4 := by ring
  have h_poly :
      ((3 * x₁ ^ 2 + A) ^ 2 - 4 * (x₁ ^ 3 + A * x₁ + B) * (2 * x₁ + x₂)) * (x₁ - x₂) ^ 2 =
        (y₁ ^ 2 - y₂ ^ 2) ^ 2 -
          2 * (2 * x₁ + x₂) * (x₁ - x₂) ^ 2 * (y₁ ^ 2 + y₂ ^ 2) +
          (2 * x₁ + x₂) ^ 2 * (x₁ - x₂) ^ 4 := by
    rw [he₁, he₂]; ring
  calc
    4 * ((3 * x₁ ^ 2 + A) ^ 2 - y₁ ^ 2 * x₁ * 2 ^ 3 - y₁ ^ 2 * 2 ^ 2 * x₂) * (x₁ - x₂) ^ 2
        = 4 * (((3 * x₁ ^ 2 + A) ^ 2 - 4 * y₁ ^ 2 * (2 * x₁ + x₂)) * (x₁ - x₂) ^ 2) := by ring
    _ = 4 * (((3 * x₁ ^ 2 + A) ^ 2 - 4 * (x₁ ^ 3 + A * x₁ + B) * (2 * x₁ + x₂)) * (x₁ - x₂) ^ 2) := by
          rw [he₁]
    _ = 4 * ((x₁ * (x₁ - x₂) ^ 2 - ((y₁ + y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2)) *
          (x₁ * (x₁ - x₂) ^ 2 - ((y₁ - y₂) ^ 2 - x₁ * (x₁ - x₂) ^ 2 - x₂ * (x₁ - x₂) ^ 2))) := by
          rw [h_poly, h_mid]
    _ = _ := by ring

/-- Extract coordinates from a nonzero point on a Weierstrass curve. -/
lemma eq_some_of_ne_zero {W : WeierstrassCurve K} {P : W.toAffine.Point} (hP : P ≠ 0) :
    ∃ x y h, P = .some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

/-- Coordinates of `P₁ + P₂` and `P₁ - P₂` when `x₁ ≠ x₂`. -/
lemma x_add_sub_eq [DecidableEq K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x₁ y₁ x₂ y₂ xp yp xm ym : K} {hn₁ : W.toAffine.Nonsingular x₁ y₁}
    {hn₂ : W.toAffine.Nonsingular x₂ y₂}
    {hnp : W.toAffine.Nonsingular xp yp} {hnm : W.toAffine.Nonsingular xm ym}
    (hx : x₁ ≠ x₂)
    (hp : (Affine.Point.some x₁ y₁ hn₁) + (Affine.Point.some x₂ y₂ hn₂) = .some xp yp hnp)
    (hm : (Affine.Point.some x₁ y₁ hn₁) - (Affine.Point.some x₂ y₂ hn₂) = .some xm ym hnm) :
    xp - xm = -4 * y₁ * y₂ / (x₁ - x₂) ^ 2 := by
  have hne1 : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := fun h => hx h.1
  have hne2 : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := fun h => hx h.1
  rw [Affine.Point.add_some hne1, Affine.Point.some.injEq] at hp
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some hne2,
    Affine.Point.some.injEq] at hm
  rw [← hp.1, ← hm.1, short_addX_of_X_ne W h₁ h₂ hx, short_addX_of_X_ne W h₁ h₂ hx,
    short_negY W h₁ h₃, sub_neg_eq_add]
  exact id1_add_sub hx ((short_eq_iff W h₁ h₂ h₃ _ _).mp hn₁.1)
    ((short_eq_iff W h₁ h₂ h₃ _ _).mp hn₂.1)

/-- For a short Weierstrass curve over a characteristic-zero field, any nonzero `p`-torsion
point (for an odd prime `p ≥ 5`) has its `x`-coordinate as a root of `W.preΨ' p`. -/
lemma eval_preΨ'_eq_zero_of_order_p [DecidableEq K] {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x₀ y₀ : K} {h₀ : W.toAffine.Nonsingular x₀ y₀}
    (htor : p • (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) = 0) :
    (W.preΨ' p).eval x₀ = 0 := by
  set P₀ : W.toAffine.Point := .some x₀ y₀ h₀
  set ψ : ℕ → K := psiVal W x₀ y₀
  have he₀ : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆ := (short_eq_iff W h₁ h₂ h₃ _ _).mp h₀.1
  have hP₀_ne : P₀ ≠ 0 := Affine.Point.some_ne_zero h₀
  -- Every j with 1 ≤ j < p satisfies j • P₀ ≠ 0.
  have hns : ∀ j : ℕ, 1 ≤ j → j < p → j • P₀ ≠ 0 := by
    intro j hj1 hjp hjz
    have hdvd : j.gcd p • P₀ = 0 := by
      have hord : addOrderOf P₀ ∣ j := addOrderOf_dvd_of_nsmul_eq_zero hjz
      have hordp : addOrderOf P₀ ∣ p := addOrderOf_dvd_of_nsmul_eq_zero htor
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd hord hordp)
    have hcop : Nat.Coprime j p := (hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hd) hjp).symm
    rw [hcop.gcd_eq_one, one_nsmul] at hdvd
    exact hP₀_ne hdvd
  -- If x(a • P₀) = x(b • P₀) for 1 ≤ a, b < p, then a = b or a + b = p.
  have x_eq_imp : ∀ {a b : ℕ} {xa ya xb yb : K} {ha hb},
      1 ≤ a → a < p → 1 ≤ b → b < p →
      a • P₀ = .some xa ya ha → b • P₀ = .some xb yb hb →
      xa = xb → a = b ∨ a + b = p := by
    intro a b xa ya xb yb ha hb ha1 hap hb1 hbp hpa hpb hxx
    have hor : (Affine.Point.some xa ya ha : W.toAffine.Point) = .some xb yb hb ∨
        (Affine.Point.some xa ya ha : W.toAffine.Point) = -(.some xb yb hb) := by
      apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
      simp [Affine.Point.xRep_some, hxx]
    rcases hor with heq | hneq
    · rw [← hpa, ← hpb] at heq
      left
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hns (b - a) (by omega) (by omega) (by
          have : (b - a) • P₀ + a • P₀ = b • P₀ := by rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
          rw [heq] at this
          exact add_eq_right.mp this)
      · exact hns (a - b) (by omega) (by omega) (by
          have : (a - b) • P₀ + b • P₀ = a • P₀ := by rw [← add_nsmul, Nat.sub_add_cancel hgt.le]
          rw [← heq] at this
          exact add_eq_right.mp this)
    · rw [← hpa, ← hpb] at hneq
      right
      have hab0 : (a + b) • P₀ = 0 := by
        rw [add_nsmul, hneq, neg_add_cancel]
      have hpos : 0 < a + b := by omega
      have hlt : a + b < 2 * p := by omega
      have hdvd : p ∣ a + b := by
        have ho1 : addOrderOf P₀ ∣ p := addOrderOf_dvd_of_nsmul_eq_zero htor
        have ho_eq : addOrderOf P₀ = p := (hp.eq_one_or_self_of_dvd _ ho1).resolve_left fun h1 =>
          hP₀_ne (by simpa [h1] using addOrderOf_nsmul_eq_zero P₀)
        rw [← ho_eq]
        exact addOrderOf_dvd_of_nsmul_eq_zero hab0
      obtain ⟨c, hc⟩ := hdvd
      have hc1 : c = 1 := by nlinarith
      subst hc1; omega
  let fx : ℕ → K := fun k => x₀ - ψ (k - 1) * ψ (k + 1) / ψ k ^ 2
  let fy : ℕ → K := fun k => ψ (2 * k) / (2 * ψ k ^ 4)
  have fx_def : ∀ k, fx k = x₀ - ψ (k - 1) * ψ (k + 1) / ψ k ^ 2 := fun _ => rfl
  have fy_def : ∀ k, fy k = ψ (2 * k) / (2 * ψ k ^ 4) := fun _ => rfl
  -- Main strong induction: for every 1 ≤ k < p, ψ k ≠ 0, x(kP₀) = fx k, and for j ≤ k - 1, y(jP₀) = fy j.
  have hmain : ∀ k : ℕ, 1 ≤ k → k < p →
      ψ k ≠ 0 ∧
      (∃ y h, k • P₀ = .some (fx k) y h) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ k → ∃ h, j • P₀ = .some (fx j) (fy j) h) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkp
      -- Helper extracting x-coordinate from ih.
      have get_x : ∀ j : ℕ, 1 ≤ j → j < k → ψ j ≠ 0 ∧ ∃ y h, j • P₀ = .some (fx j) y h :=
        fun j hj1 hjk => ⟨(ih j hjk hj1 (by omega)).1, (ih j hjk hj1 (by omega)).2.1⟩
      -- Helper extracting y-coordinate from ih.
      have get_y : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ k → ∃ h, j • P₀ = .some (fx j) (fy j) h :=
        fun j hj1 hjk => (ih (k - 1) (by omega) (by omega) (by omega)).2.2 j hj1 (by omega)
      -- Helper: once ψ k ≠ 0 and x_k = fx k, deduce y_{k-1} = fy (k-1) (for k ≥ 4).
      have finish_y : ∀ (hψk : ψ k ≠ 0) (hxk : ∃ y h, k • P₀ = .some (fx k) y h),
          4 ≤ k →
          ∀ j : ℕ, 1 ≤ j → j + 1 ≤ k → ∃ h, j • P₀ = .some (fx j) (fy j) h := by
        intro hψk hxk hk4 j hj1 hjk
        by_cases hjk' : j + 2 ≤ k
        · exact get_y j hj1 hjk'
        have hj_eq : j = k - 1 := by omega
        subst hj_eq
        obtain ⟨hψm1, ym1, hm1n, hm1e⟩ := get_x (k - 1) (by omega) (by omega)
        obtain ⟨hψm2, ym2, hm2n, hm2e⟩ := get_x (k - 2) (by omega) (by omega)
        obtain ⟨yk, hkn, hke⟩ := hxk
        have hψ1 : ψ 1 = 1 := psiVal_one W x₀ y₀
        have hψ2 : ψ 2 = 2 * y₀ := psiVal_two W x₀ y₀
        have hy0_ne : y₀ ≠ 0 := by
          intro h0
          have h2z : 2 • P₀ = 0 := by
            rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
            rw [short_negY W h₁ h₃, h0, neg_zero]
          exact hns 2 (by omega) (by omega) h2z
        have hxm1_ne : fx (k - 1) ≠ x₀ := by
          intro hxx
          rcases x_eq_imp (by omega) (by omega) (by omega) (by omega) hm1e (one_nsmul P₀) hxx with
            he | he <;> omega
        have hadd_m1 : (Affine.Point.some (fx (k - 1)) ym1 hm1n) + P₀ =
            .some (fx k) yk hkn := by
          rw [← hm1e, ← succ_nsmul, show k - 1 + 1 = k by omega, hke]
        have hsub_m1 : (Affine.Point.some (fx (k - 1)) ym1 hm1n) - P₀ =
            .some (fx (k - 2)) ym2 hm2n := by
          rw [← hm1e, ← hm2e]
          have : (k - 2) • P₀ + P₀ = (k - 1) • P₀ := by
            rw [← succ_nsmul, show k - 2 + 1 = k - 1 by omega]
          rw [← this, add_sub_cancel_right]
        have hid := x_add_sub_eq h₁ h₂ h₃ hxm1_ne hadd_m1 hsub_m1
        have hψm1_ne : ψ (k - 1) ≠ 0 := hψm1
        have hψm2_ne : ψ (k - 2) ≠ 0 := hψm2
        have hψm3_ne : ψ (k - 3) ≠ 0 := (get_x (k - 3) (by omega) (by omega)).1
        have hrec := psiVal_even W h₁ h₂ h₃ he₀ (m := k - 1) (by omega)
        have ha1 : k - 1 + 2 = k + 1 := by omega
        have ha2 : k - 1 - 1 = k - 2 := by omega
        have ha3 : k - 1 - 2 = k - 3 := by omega
        have ha4 : k - 1 + 1 = k := by omega
        have ha5 : k - 2 + 1 = k - 1 := by omega
        have ha6 : k - 2 - 1 = k - 3 := by omega
        rw [ha1, ha2, ha3, ha4] at hrec
        have hfxk : fx k = x₀ - ψ (k - 1) * ψ (k + 1) / ψ k ^ 2 := rfl
        have hfxm1 : fx (k - 1) = x₀ - ψ (k - 2) * ψ k / ψ (k - 1) ^ 2 := by
          simp only [fx_def, ha2, ha4]
        have hfxm2 : fx (k - 2) = x₀ - ψ (k - 3) * ψ (k - 1) / ψ (k - 2) ^ 2 := by
          simp only [fx_def, ha5, ha6]
        have hdiff_ne : fx (k - 1) - x₀ ≠ 0 := sub_ne_zero.mpr hxm1_ne
        have hym1_eq : ym1 = fy (k - 1) := by
          have h1' : -4 * ym1 * y₀ = (fx k - fx (k - 2)) * (fx (k - 1) - x₀) ^ 2 := by
            rw [hid]; field_simp [hdiff_ne]
          have h2' : (fx k - fx (k - 2)) * (fx (k - 1) - x₀) ^ 2 =
              -ψ (k - 1) * (ψ (k + 1) * ψ (k - 2) ^ 2 - ψ (k - 3) * ψ k ^ 2) / ψ (k - 1) ^ 4 := by
            rw [hfxk, hfxm1, hfxm2]
            field_simp [hψk, hψm1_ne, hψm2_ne]
            ring
          have h3' : ψ (2 * (k - 1)) * (2 * y₀) =
              ψ (k - 1) * (ψ (k + 1) * ψ (k - 2) ^ 2 - ψ (k - 3) * ψ k ^ 2) := hrec
          rw [fy_def]
          have h4' : 2 * y₀ * (2 * ym1 * ψ (k - 1) ^ 4) = 2 * y₀ * ψ (2 * (k - 1)) := by
            calc
              2 * y₀ * (2 * ym1 * ψ (k - 1) ^ 4)
                  = -(-4 * ym1 * y₀) * ψ (k - 1) ^ 4 := by ring
              _ = -((fx k - fx (k - 2)) * (fx (k - 1) - x₀) ^ 2) * ψ (k - 1) ^ 4 := by
                    rw [h1']
              _ = ψ (k - 1) * (ψ (k + 1) * ψ (k - 2) ^ 2 - ψ (k - 3) * ψ k ^ 2) := by
                    rw [h2']; field_simp [hψm1_ne]
              _ = 2 * y₀ * ψ (2 * (k - 1)) := by linear_combination -h3'
          have h5' : 2 * ym1 * ψ (k - 1) ^ 4 = ψ (2 * (k - 1)) :=
            mul_left_cancel₀ (mul_ne_zero two_ne_zero hy0_ne) h4'
          field_simp [hψm1_ne, two_ne_zero]
          linear_combination h5'
        exact ⟨hym1_eq ▸ hm1n, hym1_eq ▸ hm1e⟩
      -- Case split: k = 1, 2, 3, 4, or k ≥ 5.
      have hψ0 : ψ 0 = 0 := psiVal_zero W x₀ y₀
      have hψ1 : ψ 1 = 1 := psiVal_one W x₀ y₀
      have hψ2 : ψ 2 = 2 * y₀ := psiVal_two W x₀ y₀
      have hy0_ne : y₀ ≠ 0 := by
        intro h0
        have h2z : 2 • P₀ = 0 := by
          rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
          rw [short_negY W h₁ h₃, h0, neg_zero]
        exact hns 2 (by omega) (by omega) h2z
      have hψ2_ne : ψ 2 ≠ 0 := by rw [hψ2]; exact mul_ne_zero two_ne_zero hy0_ne
      by_cases hk_1 : k = 1
      · subst hk_1
        have hx1 : fx 1 = x₀ := by simp [fx_def, hψ0]
        refine ⟨by rw [hψ1]; exact one_ne_zero, ⟨y₀, hx1.symm ▸ h₀, ?_⟩, fun j hj1 hjk => by omega⟩
        rw [one_nsmul]
        show Affine.Point.some x₀ y₀ h₀ = Affine.Point.some (fx 1) y₀ (hx1.symm ▸ h₀)
        simp only [Affine.Point.some.injEq]
        exact ⟨hx1.symm, trivial⟩
      by_cases hk_2 : k = 2
      · subst hk_2
        have hne : y₀ ≠ W.toAffine.negY x₀ y₀ := by
          rw [short_negY W h₁ h₃]
          intro h; apply hy0_ne
          exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * y₀ = 0)).resolve_left two_ne_zero
        have h2eq := Affine.Point.add_self_of_Y_ne (h₁ := h₀) hne
        rw [← two_nsmul] at h2eq
        have hx2 : W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) = fx 2 := by
          rw [short_addX_self W h₁ h₂ h₃ hy0_ne, fx_def]
          have h3eq := psiVal_three W h₁ h₂ h₃ x₀ y₀
          change _ = x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2
          rw [hψ1, hψ2, show ψ 3 = psiVal W x₀ y₀ 3 from rfl, h3eq]
          field_simp [mul_ne_zero two_ne_zero hy0_ne]
          have h4 : (2 * y₀) ^ 2 = 4 * (x₀ ^ 3 + W.a₄ * x₀ + W.a₆) := by linear_combination 4 * he₀
          have : y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆ := he₀
          rw [show y₀ ^ 2 = x₀ ^ 3 + W.a₄ * x₀ + W.a₆ from he₀]; ring
        have hx2_pair : ∃ y h, 2 • P₀ = Affine.Point.some (fx 2) y h := by
          have hns2 : W.toAffine.Nonsingular
              (W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀))
              (W.toAffine.addY x₀ x₀ y₀ (W.toAffine.slope x₀ x₀ y₀ y₀)) := by
            cases h2r : 2 • P₀ with
            | zero => exact absurd h2r (by rw [h2eq]; exact Affine.Point.some_ne_zero _)
            | some a b hab =>
              rw [h2eq, Affine.Point.some.injEq] at h2r
              exact h2r.1 ▸ h2r.2 ▸ hab
          refine ⟨_, hx2 ▸ hns2, ?_⟩
          rw [h2eq, Affine.Point.some.injEq]
          exact ⟨hx2, rfl⟩
        refine ⟨hψ2_ne, hx2_pair, ?_⟩
        intro j hj1 hjk
        have hj_eq : j = 1 := by omega
        subst hj_eq
        have hfx1 : fx 1 = x₀ := by simp [fx_def, hψ0]
        have hfy1 : fy 1 = y₀ := by simp [fy_def, hψ1, hψ2]
        refine ⟨hfx1.symm ▸ hfy1.symm ▸ h₀, ?_⟩
        rw [one_nsmul]
        show Affine.Point.some x₀ y₀ h₀ = Affine.Point.some (fx 1) (fy 1) _
        rw [Affine.Point.some.injEq]
        exact ⟨hfx1.symm, hfy1.symm⟩
      by_cases hk_3 : k = 3
      · subst hk_3
        obtain ⟨_, y2, h2n, h2e⟩ := get_x 2 (by omega) (by omega)
        have hfx2 : fx 2 = ((3 * x₀ ^ 2 + W.a₄) / (2 * y₀)) ^ 2 - 2 * x₀ := by
          rw [fx_def]
          change x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2 = _
          rw [hψ1, hψ2, show ψ 3 = psiVal W x₀ y₀ 3 from rfl, psiVal_three W h₁ h₂ h₃ x₀ y₀]
          field_simp [mul_ne_zero two_ne_zero hy0_ne]
          rw [he₀]; ring
        have hx2_ne : fx 2 ≠ x₀ := by
          intro hxx
          rcases x_eq_imp (by omega) (by omega) (by omega) (by omega) h2e (one_nsmul P₀) hxx with
            he | he <;> omega
        have hψ3_ne : ψ 3 ≠ 0 := by
          intro h0
          apply hx2_ne
          rw [fx_def]; change x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2 = x₀; rw [h0]; simp
        have hne : y₀ ≠ W.toAffine.negY x₀ y₀ := by
          rw [short_negY W h₁ h₃]
          intro h; apply hy0_ne
          exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * y₀ = 0)).resolve_left two_ne_zero
        have h2add := Affine.Point.add_self_of_Y_ne (h₁ := h₀) hne
        rw [← two_nsmul] at h2add
        have hy2_eq : y2 = fy 2 := by
          rw [h2e, Affine.Point.some.injEq] at h2add
          rw [h2add.2, fy_def]
          have hyne' : y₀ ≠ -y₀ := by simpa only [short_negY W h₁ h₃] using hne
          have hℓ : W.toAffine.slope x₀ x₀ y₀ y₀ = (3 * x₀ ^ 2 + W.a₄) / (2 * y₀) := by
            simp only [Affine.slope, if_true, if_neg hyne', short_negY W h₁ h₃]
            change (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) / (y₀ - -y₀) = _
            rw [h₁, h₂]
            have : y₀ - -y₀ = 2 * y₀ := by ring
            rw [this]; ring
          have hax : W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) =
              ((3 * x₀ ^ 2 + W.a₄) / (2 * y₀)) ^ 2 - 2 * x₀ := short_addX_self W h₁ h₂ h₃ hy0_ne
          simp only [Affine.addY, Affine.negAddY, short_negY W h₁ h₃]; rw [hax, hℓ]
          rw [show (2 * 2 : ℕ) = 4 by rfl]
          change -((3 * x₀ ^ 2 + W.a₄) / (2 * y₀) *
              (((3 * x₀ ^ 2 + W.a₄) / (2 * y₀)) ^ 2 - 2 * x₀ - x₀) + y₀) =
            ψ 4 / (2 * ψ 2 ^ 4)
          rw [hψ2, show ψ 4 = psiVal W x₀ y₀ 4 from rfl, psiVal_four W h₁ h₂ h₃ x₀ y₀]
          field_simp [mul_ne_zero two_ne_zero hy0_ne]
          have hy4 : y₀ ^ 4 = (x₀ ^ 3 + W.a₄ * x₀ + W.a₆) ^ 2 := by
            rw [show y₀ ^ 4 = (y₀ ^ 2) ^ 2 by ring, he₀]
          rw [hy4, he₀]; ring
        have h3ne := hns 3 (by omega) (by omega)
        obtain ⟨x3, y3, h3n, h3e⟩ := eq_some_of_ne_zero h3ne
        have hadd2 : (Affine.Point.some (fx 2) y2 h2n) + P₀ = .some x3 y3 h3n := by
          rw [← h2e, ← succ_nsmul, h3e]
        have hsub2 : (Affine.Point.some (fx 2) y2 h2n) - P₀ = P₀ := by
          rw [← h2e, two_nsmul, add_sub_cancel_right]
        have hid := x_add_sub_eq h₁ h₂ h₃ hx2_ne hadd2 hsub2
        have hx3 : x3 = fx 3 := by
          have : fx 2 - x₀ = -ψ 3 / ψ 2 ^ 2 := by
            rw [fx_def]; change (x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2) - x₀ = _; rw [hψ1]; ring
          have h1' : x3 = x₀ + -4 * y2 * y₀ / (fx 2 - x₀) ^ 2 := by linear_combination hid
          rw [h1', hy2_eq, fy_def, this, fx_def]
          change x₀ + -4 * (ψ 4 / (2 * ψ 2 ^ 4)) * y₀ / (-ψ 3 / ψ 2 ^ 2) ^ 2 =
            x₀ - ψ 2 * ψ 4 / ψ 3 ^ 2
          field_simp [hψ2_ne, hψ3_ne]
          rw [hψ2]; ring
        refine ⟨hψ3_ne, ⟨y3, hx3 ▸ h3n, hx3 ▸ h3e⟩, ?_⟩
        intro j hj1 hjk
        by_cases hj2 : j = 2
        · subst hj2; exact ⟨hy2_eq ▸ h2n, hy2_eq ▸ h2e⟩
        · have hj1' : j = 1 := by omega
          subst hj1'
          exact (ih 2 (by omega) (by omega) (by omega)).2.2 1 (by omega) (by omega)
      by_cases hk_4 : k = 4
      · subst hk_4
        obtain ⟨hψ2n, y2, h2n, h2e⟩ := get_x 2 (by omega) (by omega)
        obtain ⟨hψ3n, y3, h3n, h3e⟩ := get_x 3 (by omega) (by omega)
        obtain ⟨h2yn, h2ye⟩ := get_y 2 (by omega) (by omega)
        have hy2_eq : y2 = fy 2 := by
          rw [h2e, Affine.Point.some.injEq] at h2ye; exact h2ye.2
        have hψ4_ne : ψ 4 ≠ 0 := by
          intro h0
          have hy2z : y2 = 0 := by rw [hy2_eq, fy_def]; change ψ 4 / (2 * ψ 2 ^ 4) = 0; rw [h0]; simp
          have h4z : 4 • P₀ = 0 := by
            rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, h2e, Affine.Point.add_self_of_Y_eq]
            rw [short_negY W h₁ h₃, hy2z, neg_zero]
          exact hns 4 (by omega) (by omega) h4z
        have hy2_ne : y2 ≠ 0 := by
          rw [hy2_eq, fy_def]; exact div_ne_zero hψ4_ne (mul_ne_zero two_ne_zero (pow_ne_zero 4 hψ2_ne))
        have hx2_ne : fx 2 ≠ x₀ := by
          intro hxx
          rcases x_eq_imp (by omega) (by omega) (by omega) (by omega) h2e (one_nsmul P₀) hxx with
            he | he <;> omega
        have h4ne := hns 4 (by omega) (by omega)
        obtain ⟨x4, y4, h4n, h4e⟩ := eq_some_of_ne_zero h4ne
        have h2d : 2 • (Affine.Point.some (fx 2) y2 h2n) = .some x4 y4 h4n := by
          rw [← h2e, ← mul_nsmul, show 2 * 2 = 4 by rfl, h4e]
        have h2self : x4 = ((3 * fx 2 ^ 2 + W.a₄) / (2 * y2)) ^ 2 - 2 * fx 2 := by
          have hyne : y2 ≠ W.toAffine.negY (fx 2) y2 := by
            rw [short_negY W h₁ h₃]; intro h; apply hy2_ne
            exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * y2 = 0)).resolve_left two_ne_zero
          rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.some.injEq] at h2d
          rw [← h2d.1, short_addX_self W h₁ h₂ h₃ hy2_ne]
        have hadd2 : (Affine.Point.some (fx 2) y2 h2n) + P₀ = .some (fx 3) y3 h3n := by
          rw [← h2e, ← succ_nsmul, h3e]
        have hsub2 : (Affine.Point.some (fx 2) y2 h2n) - P₀ = P₀ := by
          rw [← h2e, two_nsmul, add_sub_cancel_right]
        have hxp_eq : fx 3 = ((y2 - y₀) / (fx 2 - x₀)) ^ 2 - fx 2 - x₀ := by
          have hne : ¬(fx 2 = x₀ ∧ y2 = W.toAffine.negY x₀ y₀) := fun h => hx2_ne h.1
          rw [Affine.Point.add_some hne, Affine.Point.some.injEq] at hadd2
          rw [← hadd2.1, short_addX_of_X_ne W h₁ h₂ hx2_ne]
        have hxm_eq : x₀ = ((y2 + y₀) / (fx 2 - x₀)) ^ 2 - fx 2 - x₀ := by
          have hne : ¬(fx 2 = x₀ ∧ y2 = W.toAffine.negY x₀ (W.toAffine.negY x₀ y₀)) :=
            fun h => hx2_ne h.1
          rw [sub_eq_add_neg, show P₀ = .some x₀ y₀ h₀ from rfl, Affine.Point.neg_some,
            Affine.Point.add_some hne, Affine.Point.some.injEq] at hsub2
          conv_lhs => rw [← hsub2.1]
          rw [short_addX_of_X_ne W h₁ h₂ hx2_ne, short_negY W h₁ h₃, sub_neg_eq_add]
        have hid2 := id2_double hx2_ne hy2_ne
          ((short_eq_iff W h₁ h₂ h₃ _ _).mp h2n.1) he₀
        dsimp only at hid2
        rw [← h2self, ← hxp_eq, ← hxm_eq] at hid2
        have hx4 : x4 = fx 4 := by
          have hrec5 := psiVal_odd W h₁ h₂ h₃ he₀ (m := 2) (by omega)
          change ψ 5 = ψ 4 * ψ 2 ^ 3 - ψ 1 * ψ 3 ^ 3 at hrec5
          have h2m1 : fx 2 - x₀ = -ψ 3 / ψ 2 ^ 2 := by
            rw [fx_def]; change (x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2) - x₀ = _; rw [hψ1]; ring
          have h2m3 : fx 2 - fx 3 = ψ 5 / (ψ 2 ^ 2 * ψ 3 ^ 2) := by
            rw [fx_def, fx_def]
            change (x₀ - ψ 1 * ψ 3 / ψ 2 ^ 2) - (x₀ - ψ 2 * ψ 4 / ψ 3 ^ 2) = _
            field_simp [hψ2_ne, hψ3n]
            rw [hrec5, hψ1]; ring
          have h4y2 : 4 * y2 ^ 2 = ψ 4 ^ 2 / ψ 2 ^ 8 := by
            rw [hy2_eq, fy_def]; change 4 * (ψ 4 / (2 * ψ 2 ^ 4)) ^ 2 = _
            field_simp [hψ2_ne]; ring
          have hrhs : (fx 2 - x₀) * (fx 2 - fx 3) * (fx 2 - x₀) ^ 2 =
              -ψ 3 * ψ 5 / ψ 2 ^ 8 := by
            rw [h2m1, h2m3]
            field_simp [hψ2_ne, hψ3n]
          rw [h4y2, hrhs] at hid2
          rw [fx_def]
          change x4 = x₀ - ψ 3 * ψ 5 / ψ 4 ^ 2
          have h4y_ne : ψ 4 ^ 2 / ψ 2 ^ 8 ≠ 0 := div_ne_zero (pow_ne_zero 2 hψ4_ne) (pow_ne_zero 8 hψ2_ne)
          have hsol : x4 - x₀ = (-ψ 3 * ψ 5 / ψ 2 ^ 8) / (ψ 4 ^ 2 / ψ 2 ^ 8) :=
            eq_div_of_mul_eq h4y_ne (by linear_combination hid2)
          have hsimp : (-ψ 3 * ψ 5 / ψ 2 ^ 8) / (ψ 4 ^ 2 / ψ 2 ^ 8) = -ψ 3 * ψ 5 / ψ 4 ^ 2 := by
            field_simp [hψ2_ne, hψ4_ne]
          linear_combination hsol + hsimp
        have hxk4 : ∃ y h, (4 : ℕ) • P₀ = .some (fx 4) y h := ⟨y4, hx4 ▸ h4n, hx4 ▸ h4e⟩
        exact ⟨hψ4_ne, hxk4, finish_y hψ4_ne hxk4 (by omega)⟩
      -- General step: k ≥ 5.
      have hk5 : 5 ≤ k := by omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · -- Even case: k = m + m = 2 * m, m ≥ 3.
        have hm3 : 3 ≤ m := by omega
        have hk_eq : m + m = 2 * m := by omega
        obtain ⟨hψm, ym, hmn, hme⟩ := get_x m (by omega) (by omega)
        obtain ⟨hψmm, ymm, hmmn, hmme⟩ := get_x (m - 1) (by omega) (by omega)
        obtain ⟨hψmp, ymp, hmpn, hmpe⟩ := get_x (m + 1) (by omega) (by omega)
        obtain ⟨hmyn, hmye⟩ := get_y m (by omega) (by omega)
        have hym_eq : ym = fy m := by
          rw [hme, Affine.Point.some.injEq] at hmye; exact hmye.2
        have hψk_ne : ψ (m + m) ≠ 0 := by
          intro h0
          have hymz : ym = 0 := by
            rw [hym_eq, fy_def, ← hk_eq, h0]; simp
          have hkz : (m + m) • P₀ = 0 := by
            rw [add_nsmul, hme, Affine.Point.add_self_of_Y_eq]
            rw [short_negY W h₁ h₃, hymz, neg_zero]
          exact hns (m + m) (by omega) (by omega) hkz
        have hym_ne : ym ≠ 0 := by
          rw [hym_eq, fy_def, ← hk_eq]
          exact div_ne_zero hψk_ne (mul_ne_zero two_ne_zero (pow_ne_zero 4 hψm))
        have hxm_ne : fx m ≠ x₀ := by
          intro hxx
          rcases x_eq_imp (by omega) (by omega) (by omega) (by omega) hme (one_nsmul P₀) hxx with
            he | he <;> omega
        have hkne := hns (m + m) (by omega) (by omega)
        obtain ⟨xk, yk, hkn, hke⟩ := eq_some_of_ne_zero hkne
        have h2d : 2 • (Affine.Point.some (fx m) ym hmn) = .some xk yk hkn := by
          rw [← hme, ← smul_assoc, show (2 : ℕ) • m = m + m by rw [smul_eq_mul]; omega, hke]
        have hkself : xk = ((3 * fx m ^ 2 + W.a₄) / (2 * ym)) ^ 2 - 2 * fx m := by
          have hyne : ym ≠ W.toAffine.negY (fx m) ym := by
            rw [short_negY W h₁ h₃]; intro h; apply hym_ne
            exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * ym = 0)).resolve_left two_ne_zero
          rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.some.injEq] at h2d
          rw [← h2d.1, short_addX_self W h₁ h₂ h₃ hym_ne]
        have haddm : (Affine.Point.some (fx m) ym hmn) + P₀ = .some (fx (m + 1)) ymp hmpn := by
          rw [← hme, ← succ_nsmul, hmpe]
        have hsubm : (Affine.Point.some (fx m) ym hmn) - P₀ = .some (fx (m - 1)) ymm hmmn := by
          rw [← hme, ← hmme]
          have : (m - 1) • P₀ + P₀ = m • P₀ := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
          rw [← this, add_sub_cancel_right]
        have hxp_eq : fx (m + 1) = ((ym - y₀) / (fx m - x₀)) ^ 2 - fx m - x₀ := by
          have hne : ¬(fx m = x₀ ∧ ym = W.toAffine.negY x₀ y₀) := fun h => hxm_ne h.1
          rw [Affine.Point.add_some hne, Affine.Point.some.injEq] at haddm
          rw [← haddm.1, short_addX_of_X_ne W h₁ h₂ hxm_ne]
        have hxm_eq : fx (m - 1) = ((ym + y₀) / (fx m - x₀)) ^ 2 - fx m - x₀ := by
          have hne : ¬(fx m = x₀ ∧ ym = W.toAffine.negY x₀ (W.toAffine.negY x₀ y₀)) :=
            fun h => hxm_ne h.1
          rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some hne,
            Affine.Point.some.injEq] at hsubm
          rw [← hsubm.1, short_addX_of_X_ne W h₁ h₂ hxm_ne, short_negY W h₁ h₃, sub_neg_eq_add]
        have hid2 := id2_double hxm_ne hym_ne
          ((short_eq_iff W h₁ h₂ h₃ _ _).mp hmn.1) he₀
        dsimp only at hid2
        rw [← hkself, ← hxp_eq, ← hxm_eq] at hid2
        have hxk_eq : xk = fx (m + m) := by
          have hrodd1 := psiVal_odd W h₁ h₂ h₃ he₀ (m := m - 1) (by omega)
          have hrodd2 := psiVal_odd W h₁ h₂ h₃ he₀ (m := m) (by omega)
          have h2m1_eq : 2 * (m - 1) + 1 = m + m - 1 := by omega
          have h2m2_eq : 2 * m + 1 = m + m + 1 := by omega
          have hs_a : m - 1 + 2 = m + 1 := by omega
          have hs_b : m - 1 + 1 = m := by omega
          rw [h2m1_eq, hs_a, hs_b] at hrodd1
          rw [h2m2_eq] at hrodd2
          have hmx0 : fx m - x₀ = -ψ (m - 1) * ψ (m + 1) / ψ m ^ 2 := by
            rw [fx_def]; ring
          have hmm : fx m - fx (m - 1) = -ψ (m + m - 1) / (ψ (m - 1) ^ 2 * ψ m ^ 2) := by
            have hfxmm : fx (m - 1) = x₀ - ψ (m - 1 - 1) * ψ m / ψ (m - 1) ^ 2 := by
              simp only [fx_def, hs_b]
            rw [fx_def, hfxmm]
            field_simp [hψmm, hψm]
            change ψ (m + m - 1) = ψ (m + 1) * ψ (m - 1) ^ 3 - ψ (m - 1 - 1) * ψ m ^ 3 at hrodd1
            rw [hrodd1]; ring
          have hmp : fx m - fx (m + 1) = ψ (m + m + 1) / (ψ m ^ 2 * ψ (m + 1) ^ 2) := by
            have hfxmp : fx (m + 1) = x₀ - ψ m * ψ (m + 2) / ψ (m + 1) ^ 2 := by
              simp only [fx_def, Nat.add_sub_cancel]
            rw [fx_def, hfxmp]
            field_simp [hψm, hψmp]
            change ψ (m + m + 1) = ψ (m + 2) * ψ m ^ 3 - ψ (m - 1) * ψ (m + 1) ^ 3 at hrodd2
            rw [hrodd2]; ring
          have h4ym : 4 * ym ^ 2 = ψ (m + m) ^ 2 / ψ m ^ 8 := by
            rw [hym_eq, fy_def, ← hk_eq]; field_simp [hψm]; ring
          have hrhs : (fx m - fx (m - 1)) * (fx m - fx (m + 1)) *
              (fx m - x₀) ^ 2 = -ψ (m + m - 1) * ψ (m + m + 1) / ψ m ^ 8 := by
            rw [hmm, hmp, hmx0]
            field_simp [hψmm, hψm, hψmp]
          rw [h4ym, hrhs] at hid2
          have h4y_ne : ψ (m + m) ^ 2 / ψ m ^ 8 ≠ 0 :=
            div_ne_zero (pow_ne_zero 2 hψk_ne) (pow_ne_zero 8 hψm)
          have hsol : xk - x₀ = (-ψ (m + m - 1) * ψ (m + m + 1) / ψ m ^ 8) /
              (ψ (m + m) ^ 2 / ψ m ^ 8) :=
            eq_div_of_mul_eq h4y_ne (by linear_combination hid2)
          have hsimp : (-ψ (m + m - 1) * ψ (m + m + 1) / ψ m ^ 8) / (ψ (m + m) ^ 2 / ψ m ^ 8) =
              -ψ (m + m - 1) * ψ (m + m + 1) / ψ (m + m) ^ 2 := by
            field_simp [hψm, hψk_ne]
          rw [fx_def]
          linear_combination hsol + hsimp
        have hxk : ∃ y h, (m + m) • P₀ = .some (fx (m + m)) y h := ⟨yk, hxk_eq ▸ hkn, hxk_eq ▸ hke⟩
        exact ⟨hψk_ne, hxk, finish_y hψk_ne hxk (by omega)⟩
      · -- Odd case: k = 2 * m + 1, m ≥ 2.
        have hm2 : 2 ≤ m := by omega
        obtain ⟨hψm, ym, hmn, hme⟩ := get_x m (by omega) (by omega)
        obtain ⟨hψmp, ymp, hmpn, hmpe⟩ := get_x (m + 1) (by omega) (by omega)
        obtain ⟨hmyn, hmye⟩ := get_y m (by omega) (by omega)
        obtain ⟨hmpyn, hmpye⟩ := get_y (m + 1) (by omega) (by omega)
        have hym_eq : ym = fy m := by
          rw [hme, Affine.Point.some.injEq] at hmye; exact hmye.2
        have hymp_eq : ymp = fy (m + 1) := by
          rw [hmpe, Affine.Point.some.injEq] at hmpye; exact hmpye.2
        have hdiff_x : fx (m + 1) - fx m = -ψ (2 * m + 1) / (ψ m ^ 2 * ψ (m + 1) ^ 2) := by
          have hrodd := psiVal_odd W h₁ h₂ h₃ he₀ (m := m) hm2
          have hfxmp : fx (m + 1) = x₀ - ψ m * ψ (m + 2) / ψ (m + 1) ^ 2 := by
            simp only [fx_def, Nat.add_sub_cancel]
          rw [hfxmp, fx_def]
          field_simp [hψm, hψmp]
          linear_combination hrodd
        have hxmp_ne : fx (m + 1) ≠ fx m := by
          intro hxx
          rcases x_eq_imp (by omega) (by omega) (by omega) (by omega) hmpe hme hxx with
            he | he <;> omega
        have hψk_ne : ψ (2 * m + 1) ≠ 0 := by
          intro h0
          apply hxmp_ne
          have : fx (m + 1) - fx m = 0 := by rw [hdiff_x, h0]; simp
          exact sub_eq_zero.mp this
        have hkne := hns (2 * m + 1) (by omega) (by omega)
        obtain ⟨xk, yk, hkn, hke⟩ := eq_some_of_ne_zero hkne
        have hadd_m : (Affine.Point.some (fx (m + 1)) ymp hmpn) +
            (Affine.Point.some (fx m) ym hmn) = .some xk yk hkn := by
          rw [← hmpe, ← hme, ← add_nsmul, show m + 1 + m = 2 * m + 1 by omega, hke]
        have hsub_m : (Affine.Point.some (fx (m + 1)) ymp hmpn) -
            (Affine.Point.some (fx m) ym hmn) = P₀ := by
          rw [← hmpe, ← hme]
          have : m • P₀ + P₀ = (m + 1) • P₀ := by rw [succ_nsmul]
          rw [← this, add_sub_cancel_left]
        have hid := x_add_sub_eq h₁ h₂ h₃ hxmp_ne hadd_m hsub_m
        have hxk_eq : xk = fx (2 * m + 1) := by
          have h1' : xk = x₀ + -4 * ymp * ym / (fx (m + 1) - fx m) ^ 2 := by
            linear_combination hid
          rw [h1', hymp_eq, hym_eq, fy_def, fy_def, hdiff_x, fx_def]
          have ha1 : 2 * m + 1 - 1 = 2 * m := by omega
          have ha2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [ha1, ha2]
          field_simp [hψm, hψmp, hψk_ne]; ring
        have hxk : ∃ y h, (2 * m + 1) • P₀ = .some (fx (2 * m + 1)) y h :=
          ⟨yk, hxk_eq ▸ hkn, hxk_eq ▸ hke⟩
        exact ⟨hψk_ne, hxk, finish_y hψk_ne hxk (by omega)⟩
  -- Apply hmain at k = p - 1: x((p-1) • P₀) = x(-P₀) = x₀ forces ψ p = 0.
  have hpm1 := hmain (p - 1) (by omega) (by omega)
  have hpm2 := hmain (p - 2) (by omega) (by omega)
  have hψpm1 : ψ (p - 1) ≠ 0 := hpm1.1
  obtain ⟨ypm1, hpm1n, hpm1e⟩ := hpm1.2.1
  have hneg : (p - 1) • P₀ = -P₀ := by
    have : (p - 1) • P₀ + P₀ = 0 := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega), htor]
    exact eq_neg_of_add_eq_zero_left this
  rw [hneg, show P₀ = .some x₀ y₀ h₀ from rfl, Affine.Point.neg_some,
    Affine.Point.some.injEq] at hpm1e
  have hfx_eq : fx (p - 1) = x₀ := hpm1e.1.symm
  rw [fx_def, show p - 1 - 1 = p - 2 by omega, show p - 1 + 1 = p by omega] at hfx_eq
  have hprod0 : ψ (p - 2) * ψ p = 0 := by
    have : ψ (p - 2) * ψ p / ψ (p - 1) ^ 2 = 0 := by linear_combination -hfx_eq
    exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 hψpm1)
  have hψp0 : ψ p = 0 := (mul_eq_zero.mp hprod0).resolve_left hpm2.1
  have hpodd : ¬Even p := by
    rw [Nat.not_even_iff_odd]
    exact hp.odd_of_ne_two (by omega)
  simpa only [ψ, psiVal, if_neg hpodd, mul_one] using hψp0

/-- Bound on `p`-torsion for a short Weierstrass curve over a characteristic-zero field. -/
lemma short_torsionBy_bound [DecidableEq K] {W : WeierstrassCurve K}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T ≤ p ^ 2 := by
  classical
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hne : W.preΨ' p ≠ 0 := W.preΨ'_ne_zero hpK
  have hpodd : ¬Even p := by rw [Nat.not_even_iff_odd]; exact hp.odd_of_ne_two (by omega)
  have hdeg : (W.preΨ' p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ' hpK, if_neg hpodd]
  let R : Finset K := (W.preΨ' p).roots.toFinset
  have hRcard : R.card ≤ (p ^ 2 - 1) / 2 := by
    calc
      R.card ≤ (W.preΨ' p).roots.card := Multiset.toFinset_card_le _
      _ ≤ (W.preΨ' p).natDegree := Polynomial.card_roots' _
      _ = (p ^ 2 - 1) / 2 := hdeg
  let Ys : K → Finset K := fun x =>
    (X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]).roots.toFinset
  have hYcard : ∀ x : K, (Ys x).card ≤ 2 := by
    intro x
    calc
      (Ys x).card ≤ (X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]).roots.card :=
        Multiset.toFinset_card_le _
      _ ≤ (X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]).natDegree := Polynomial.card_roots' _
      _ ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        have h1 : (X ^ 2 : K[X]).natDegree ≤ 2 := by rw [Polynomial.natDegree_X_pow]
        have h2 : (C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]).natDegree ≤ 2 := by
          rw [Polynomial.natDegree_C]; omega
        exact max_le h1 h2
  let S : Finset (K × K) := R.biUnion fun x => (Ys x).image fun y => (x, y)
  have hScard : S.card ≤ p ^ 2 - 1 := by
    calc
      S.card ≤ ∑ x ∈ R, ((Ys x).image fun y => (x, y)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ R, (Ys x).card := Finset.sum_le_sum fun x _ => Finset.card_image_le
      _ ≤ ∑ _x ∈ R, 2 := Finset.sum_le_sum fun x _ => hYcard x
      _ = R.card * 2 := by simp
      _ ≤ ((p ^ 2 - 1) / 2) * 2 := Nat.mul_le_mul_right 2 hRcard
      _ ≤ p ^ 2 - 1 := Nat.div_mul_le_self _ 2
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  have hmem : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : W.toAffine.Point) = 0 → (x, y) ∈ S := by
    intro x y h htor
    have hxR : x ∈ R := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact eval_preΨ'_eq_zero_of_order_p h₁ h₂ h₃ hp hp5 htor
    have hyY : y ∈ Ys x := by
      have hpoly_ne : (X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆) : K[X]) ≠ 0 := by
        intro hz
        have hc := congrArg (fun q : K[X] => q.coeff 2) hz
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl,
          Polynomial.coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0), sub_zero,
          Polynomial.coeff_zero] at hc
        exact one_ne_zero hc
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      exact sub_eq_zero.mpr ((short_eq_iff W h₁ h₂ h₃ x y).mp h.1)
    exact Finset.mem_biUnion.mpr ⟨x, hxR, Finset.mem_image.mpr ⟨y, hyY, rfl⟩⟩
  let g : T → Option S := fun P =>
    match hPv : P.val with
    | .zero => none
    | .some x y h =>
      some ⟨(x, y), hmem x y h (by
        have hz : (p : ℤ) • P.val = 0 := P.property
        rw [hPv] at hz
        simpa [natCast_zsmul] using hz)⟩
  have hginj : Function.Injective g := by
    intro P Q hPQ
    apply Subtype.ext
    cases hPv : P.val with
    | zero =>
      cases hQv : Q.val with
      | zero => rfl
      | some x y h =>
        simp only [g] at hPQ
        split at hPQ <;> split at hPQ <;> simp_all
    | some x₁ y₁ h₁p =>
      cases hQv : Q.val with
      | zero =>
        simp only [g] at hPQ
        split at hPQ <;> split at hPQ <;> simp_all
      | some x₂ y₂ h₂p =>
        simp only [g] at hPQ
        split at hPQ <;> split at hPQ <;> simp_all
  have hfin : Finite T := Finite.of_injective g hginj
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card T ≤ Nat.card (Option S) := Nat.card_le_card_of_injective g hginj
  have hopt : Nat.card (Option S) = S.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  change Nat.card T ≤ p ^ 2
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  omega

end ShortDivision

end LP10SerreH4

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R2.H4 := by
  classical
  intro E _ p hp hp37
  let K := AlgebraicClosure ℚ
  let W : WeierstrassCurve K := E.baseChange K
  let C : WeierstrassCurve.VariableChange K := LP10SerreH4.toShortVC W
  let W' : WeierstrassCurve K := C • W
  have h₁ : W'.a₁ = 0 := LP10SerreH4.toShortVC_a₁ W
  have h₂ : W'.a₂ = 0 := LP10SerreH4.toShortVC_a₂ W
  have h₃ : W'.a₃ = 0 := LP10SerreH4.toShortVC_a₃ W
  obtain ⟨hfin', hcard'⟩ := LP10SerreH4.short_torsionBy_bound h₁ h₂ h₃ hp (by omega)
  let φ : W.toAffine.Point →+ W'.toAffine.Point :=
    LP10SerreH4.vc1Hom W C.r C.s C.t
  have hφinj : Function.Injective φ := LP10SerreH4.vc1Hom_injective W C.r C.s C.t
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let T' := AddSubgroup.torsionBy W'.toAffine.Point (p : ℤ)
  let ψ : T → T' := fun P => ⟨φ P.val, by
    change (p : ℤ) • φ P.val = 0
    rw [← map_zsmul]
    have hP : (p : ℤ) • P.val = 0 := P.property
    rw [hP, map_zero]⟩
  have hψinj : Function.Injective ψ := fun P Q h =>
    Subtype.ext (hφinj (congrArg Subtype.val h))
  refine ⟨Finite.of_injective ψ hψinj, ?_⟩
  exact (Nat.card_le_card_of_injective ψ hψinj).trans hcard'

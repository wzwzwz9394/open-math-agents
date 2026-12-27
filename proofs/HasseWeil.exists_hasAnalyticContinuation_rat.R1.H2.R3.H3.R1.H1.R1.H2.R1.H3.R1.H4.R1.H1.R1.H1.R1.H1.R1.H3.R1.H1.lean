import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- Credit: @benfavre
-- H1 := ∀ (W : WeierstrassCurve ℤ) (a b : ℚ), a = -27 * (W.c₄ : ℚ) → b = -54 * (W.c₆ : ℚ) →     let K := AlgebraicClosure ℚ     let V : WeierstrassCurve ℚ := ⟨0,0,0,a,b⟩     let T := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5     let U := AddSubgroup.torsionBy (V.baseChange K).toAffine.Point 5     ∃ e : T ≃+ U, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T),       Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val ↔       Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val

open WeierstrassCurve
open scoped Classical

namespace HasseWeilShortModel

private abbrev K : Type := AlgebraicClosure ℚ

private noncomputable def fwdX (W : WeierstrassCurve ℤ) (x : K) : K :=
  36 * x + 3 * (W.b₂ : K)

private noncomputable def fwdY (W : WeierstrassCurve ℤ) (x y : K) : K :=
  216 * y + 108 * (W.a₁ : K) * x + 108 * (W.a₃ : K)

private noncomputable def bwdX (W : WeierstrassCurve ℤ) (X : K) : K :=
  (X - 3 * (W.b₂ : K)) / 36

private noncomputable def bwdY (W : WeierstrassCurve ℤ) (X Y : K) : K :=
  (Y - 108 * (W.a₁ : K) * bwdX W X - 108 * (W.a₃ : K)) / 216

private lemma bwd_fwd (W : WeierstrassCurve ℤ) (x y : K) :
    bwdX W (fwdX W x) = x ∧ bwdY W (fwdX W x) (fwdY W x y) = y := by
  constructor
  · simp only [bwdX, fwdX]
    ring
  · simp only [bwdY, bwdX, fwdX, fwdY]
    ring

private lemma fwd_bwd (W : WeierstrassCurve ℤ) (X Y : K) :
    fwdX W (bwdX W X) = X ∧ fwdY W (bwdX W X) (bwdY W X Y) = Y := by
  constructor
  · simp only [fwdX, bwdX]
    ring
  · simp only [fwdY, bwdY, bwdX]
    ring

section Transfer

variable (W : WeierstrassCurve ℤ)

private abbrev VCurve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -27 * (W.c₄ : ℚ), -54 * (W.c₆ : ℚ)⟩

private lemma WK_a :
    (W.baseChange K).toAffine.a₁ = (W.a₁ : K) ∧
    (W.baseChange K).toAffine.a₂ = (W.a₂ : K) ∧
    (W.baseChange K).toAffine.a₃ = (W.a₃ : K) ∧
    (W.baseChange K).toAffine.a₄ = (W.a₄ : K) ∧
    (W.baseChange K).toAffine.a₆ = (W.a₆ : K) := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.toAffine]

private lemma VK_a :
    ((VCurve W).baseChange K).toAffine.a₁ = 0 ∧
    ((VCurve W).baseChange K).toAffine.a₂ = 0 ∧
    ((VCurve W).baseChange K).toAffine.a₃ = 0 ∧
    ((VCurve W).baseChange K).toAffine.a₄ = -27 * (W.c₄ : K) ∧
    ((VCurve W).baseChange K).toAffine.a₆ = -54 * (W.c₆ : K) := by
  simp [VCurve, WeierstrassCurve.baseChange, WeierstrassCurve.toAffine]

private lemma fwd_eq_poly (x y : K) :
    (fwdY W x y ^ 2 - (fwdX W x ^ 3 + (-27 * (W.c₄ : K)) * fwdX W x + (-54 * (W.c₆ : K)))) =
      46656 * (y ^ 2 + (W.a₁ : K) * x * y + (W.a₃ : K) * y -
        (x ^ 3 + (W.a₂ : K) * x ^ 2 + (W.a₄ : K) * x + (W.a₆ : K))) := by
  simp only [fwdX, fwdY, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  push_cast
  ring

private lemma fwd_dX_dY (x y : K) :
    -(3 * fwdX W x ^ 2 + (-27 * (W.c₄ : K))) =
      1296 * ((W.a₁ : K) * y - (3 * x ^ 2 + 2 * (W.a₂ : K) * x + (W.a₄ : K))) -
        648 * (W.a₁ : K) * (2 * y + (W.a₁ : K) * x + (W.a₃ : K)) ∧
    2 * fwdY W x y = 216 * (2 * y + (W.a₁ : K) * x + (W.a₃ : K)) := by
  constructor
  · simp only [fwdX, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    push_cast
    ring
  · simp only [fwdY]
    ring

private lemma nonsingular_fwd_iff (x y : K) :
    ((VCurve W).baseChange K).toAffine.Nonsingular (fwdX W x) (fwdY W x y) ↔
      (W.baseChange K).toAffine.Nonsingular x y := by
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := WK_a W
  obtain ⟨va1, va2, va3, va4, va6⟩ := VK_a W
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', Affine.equation_iff', Affine.equation_iff']
  rw [ha1, ha2, ha3, ha4, ha6, va1, va2, va3, va4, va6]
  have hpoly := fwd_eq_poly W x y
  have ⟨hdX, hdY⟩ := fwd_dX_dY W x y
  have heq : (fwdY W x y ^ 2 + 0 * fwdX W x * fwdY W x y + 0 * fwdY W x y -
        (fwdX W x ^ 3 + 0 * fwdX W x ^ 2 + -27 * ↑W.c₄ * fwdX W x + -54 * ↑W.c₆) = 0) ↔
      (y ^ 2 + ↑W.a₁ * x * y + ↑W.a₃ * y -
        (x ^ 3 + ↑W.a₂ * x ^ 2 + ↑W.a₄ * x + ↑W.a₆) = 0) := by
    have h46656 : (46656 : K) ≠ 0 := by norm_num
    have hsimp : fwdY W x y ^ 2 + 0 * fwdX W x * fwdY W x y + 0 * fwdY W x y -
          (fwdX W x ^ 3 + 0 * fwdX W x ^ 2 + -27 * ↑W.c₄ * fwdX W x + -54 * ↑W.c₆) =
        46656 * (y ^ 2 + ↑W.a₁ * x * y + ↑W.a₃ * y -
          (x ^ 3 + ↑W.a₂ * x ^ 2 + ↑W.a₄ * x + ↑W.a₆)) := by
      linear_combination hpoly
    rw [hsimp, mul_eq_zero]
    simp [h46656]
  have hns : (0 * fwdY W x y - (3 * fwdX W x ^ 2 + 2 * 0 * fwdX W x + -27 * ↑W.c₄) ≠ 0 ∨
        2 * fwdY W x y + 0 * fwdX W x + 0 ≠ 0) ↔
      (↑W.a₁ * y - (3 * x ^ 2 + 2 * ↑W.a₂ * x + ↑W.a₄) ≠ 0 ∨
        2 * y + ↑W.a₁ * x + ↑W.a₃ ≠ 0) := by
    have hvx : 0 * fwdY W x y - (3 * fwdX W x ^ 2 + 2 * 0 * fwdX W x + -27 * ↑W.c₄) =
        1296 * (↑W.a₁ * y - (3 * x ^ 2 + 2 * ↑W.a₂ * x + ↑W.a₄)) -
          648 * ↑W.a₁ * (2 * y + ↑W.a₁ * x + ↑W.a₃) := by
      linear_combination hdX
    have hvy : 2 * fwdY W x y + 0 * fwdX W x + 0 =
        216 * (2 * y + ↑W.a₁ * x + ↑W.a₃) := by
      linear_combination hdY
    rw [hvx, hvy]
    have h216 : (216 : K) ≠ 0 := by norm_num
    have h1296 : (1296 : K) ≠ 0 := by norm_num
    constructor
    · rintro (h1 | h2)
      · by_cases hy : 2 * y + ↑W.a₁ * x + ↑W.a₃ = 0
        · left
          rw [hy, mul_zero, sub_zero] at h1
          exact right_ne_zero_of_mul h1
        · exact Or.inr hy
      · exact Or.inr (right_ne_zero_of_mul h2)
    · rintro (h1 | h2)
      · by_cases hy : 2 * y + ↑W.a₁ * x + ↑W.a₃ = 0
        · left
          rw [hy, mul_zero, sub_zero]
          exact mul_ne_zero h1296 h1
        · exact Or.inr (mul_ne_zero h216 hy)
      · exact Or.inr (mul_ne_zero h216 h2)
  exact and_congr heq hns

private lemma fwd_negY (x y : K) :
    ((VCurve W).baseChange K).toAffine.negY (fwdX W x) (fwdY W x y) =
      fwdY W x ((W.baseChange K).toAffine.negY x y) := by
  obtain ⟨ha1, _, ha3, _, _⟩ := WK_a W
  obtain ⟨va1, _, va3, _, _⟩ := VK_a W
  simp only [Affine.negY, ha1, ha3, va1, va3, fwdY]
  ring

private lemma fwdX_inj {x1 x2 : K} (h : fwdX W x1 = fwdX W x2) : x1 = x2 := by
  simp only [fwdX] at h
  have h36 : (36 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h36
  linear_combination h

private lemma fwdY_inj {x y1 y2 : K} (h : fwdY W x y1 = fwdY W x y2) : y1 = y2 := by
  simp only [fwdY] at h
  have h216 : (216 : K) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h216
  linear_combination h

private lemma fwd_slope {x1 x2 y1 y2 : K}
    (h1 : (W.baseChange K).toAffine.Equation x1 y1)
    (h2 : (W.baseChange K).toAffine.Equation x2 y2)
    (hxy : ¬(x1 = x2 ∧ y1 = (W.baseChange K).toAffine.negY x2 y2)) :
    ((VCurve W).baseChange K).toAffine.slope (fwdX W x1) (fwdX W x2) (fwdY W x1 y1) (fwdY W x2 y2) =
      6 * (W.baseChange K).toAffine.slope x1 x2 y1 y2 + 3 * (W.a₁ : K) := by
  obtain ⟨ha1, ha2, ha3, ha4, _⟩ := WK_a W
  obtain ⟨va1, va2, va3, va4, _⟩ := VK_a W
  by_cases hx : x1 = x2
  · subst hx
    have hy : y1 ≠ (W.baseChange K).toAffine.negY x1 y2 := fun h => hxy ⟨rfl, h⟩
    have hy12 : y1 = y2 := Affine.Y_eq_of_Y_ne h1 h2 rfl hy
    subst hy12
    have hyV : fwdY W x1 y1 ≠ ((VCurve W).baseChange K).toAffine.negY (fwdX W x1) (fwdY W x1 y1) := by
      rw [fwd_negY]
      exact fun h => hy (fwdY_inj W h)
    rw [Affine.slope_of_Y_ne rfl hyV, Affine.slope_of_Y_ne rfl hy]
    have hdW : y1 - (W.baseChange K).toAffine.negY x1 y1 ≠ 0 := sub_ne_zero.mpr hy
    have ⟨hdX, hdY⟩ := fwd_dX_dY W x1 y1
    simp only [Affine.negY, ha1, ha2, ha3, ha4, va1, va2, va3, va4] at hdW ⊢
    set dW : K := 2 * y1 + ↑W.a₁ * x1 + ↑W.a₃
    have hdW_eq : y1 - (-y1 - ↑W.a₁ * x1 - ↑W.a₃) = dW := by dsimp only [dW]; ring
    have hdV_eq : fwdY W x1 y1 - (-fwdY W x1 y1 - 0 * fwdX W x1 - 0) = 216 * dW := by
      dsimp only [dW]
      linear_combination hdY
    have hdW_ne : dW ≠ 0 := hdW_eq ▸ hdW
    rw [hdW_eq, hdV_eq]
    field_simp [hdW_ne]
    linear_combination -hdX
  · have hxV : fwdX W x1 ≠ fwdX W x2 := fun h => hx (fwdX_inj W h)
    rw [Affine.slope_of_X_ne hxV, Affine.slope_of_X_ne hx]
    have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    have hdxV : fwdX W x1 - fwdX W x2 ≠ 0 := sub_ne_zero.mpr hxV
    rw [div_eq_iff hdxV]
    simp only [fwdX, fwdY]
    field_simp [hdx]
    ring

private lemma fwd_addX (x1 x2 ℓ : K) :
    ((VCurve W).baseChange K).toAffine.addX (fwdX W x1) (fwdX W x2) (6 * ℓ + 3 * (W.a₁ : K)) =
      fwdX W ((W.baseChange K).toAffine.addX x1 x2 ℓ) := by
  obtain ⟨ha1, ha2, _, _, _⟩ := WK_a W
  obtain ⟨va1, va2, _, _, _⟩ := VK_a W
  simp only [Affine.addX, ha1, ha2, va1, va2, fwdX, WeierstrassCurve.b₂]
  push_cast
  ring

private lemma fwd_addY (x1 x2 y1 ℓ : K) :
    ((VCurve W).baseChange K).toAffine.addY (fwdX W x1) (fwdX W x2) (fwdY W x1 y1) (6 * ℓ + 3 * (W.a₁ : K)) =
      fwdY W ((W.baseChange K).toAffine.addX x1 x2 ℓ) ((W.baseChange K).toAffine.addY x1 x2 y1 ℓ) := by
  obtain ⟨ha1, ha2, ha3, _, _⟩ := WK_a W
  obtain ⟨va1, va2, va3, _, _⟩ := VK_a W
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
    ha1, ha2, ha3, va1, va2, va3, fwdX, fwdY, WeierstrassCurve.b₂]
  push_cast
  ring

private noncomputable def fwdPt :
    (W.baseChange K).toAffine.Point →+ ((VCurve W).baseChange K).toAffine.Point where
  toFun
    | 0 => 0
    | Affine.Point.some x y h =>
        Affine.Point.some (fwdX W x) (fwdY W x y) ((nonsingular_fwd_iff W x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩)
    · rfl
    · change Affine.Point.some _ _ _ = 0 + Affine.Point.some _ _ _
      rw [zero_add]
    · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + 0
      rw [add_zero]
    · by_cases hxy : x1 = x2 ∧ y1 = (W.baseChange K).toAffine.negY x2 y2
      · have hxyV : fwdX W x1 = fwdX W x2 ∧
            fwdY W x1 y1 = ((VCurve W).baseChange K).toAffine.negY (fwdX W x2) (fwdY W x2 y2) := by
          refine ⟨congrArg (fwdX W) hxy.1, ?_⟩
          rw [fwd_negY, hxy.1, hxy.2]
        rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Affine.Point.add_of_Y_eq hxyV.1 hxyV.2]
      · have hxyV : ¬(fwdX W x1 = fwdX W x2 ∧
            fwdY W x1 y1 = ((VCurve W).baseChange K).toAffine.negY (fwdX W x2) (fwdY W x2 y2)) := by
          rintro ⟨hxV, hyV⟩
          have hx : x1 = x2 := fwdX_inj W hxV
          subst hx
          rw [fwd_negY] at hyV
          exact hxy ⟨rfl, fwdY_inj W hyV⟩
        rw [Affine.Point.add_some hxy, Affine.Point.add_some hxyV]
        change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
        rw [Affine.Point.some.injEq]
        have hsl := fwd_slope W h1.left h2.left hxy
        exact ⟨(fwd_addX W x1 x2 _).symm.trans (by rw [hsl]),
          (fwd_addY W x1 x2 y1 _).symm.trans (by rw [hsl])⟩

private noncomputable def bwdPt :
    ((VCurve W).baseChange K).toAffine.Point → (W.baseChange K).toAffine.Point
  | 0 => 0
  | Affine.Point.some X Y h =>
      Affine.Point.some (bwdX W X) (bwdY W X Y) <| by
        rw [← nonsingular_fwd_iff W]
        have ⟨hX, hY⟩ := fwd_bwd W X Y
        rwa [hX, hY]

private noncomputable def fwdEquiv :
    (W.baseChange K).toAffine.Point ≃+ ((VCurve W).baseChange K).toAffine.Point :=
  AddEquiv.mk
    { toFun := fwdPt W
      invFun := bwdPt W
      left_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · rfl
        · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
          rw [Affine.Point.some.injEq]
          exact bwd_fwd W x y
      right_inv := by
        rintro (_ | ⟨X, Y, h⟩)
        · rfl
        · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
          rw [Affine.Point.some.injEq]
          exact fwd_bwd W X Y }
    (fwdPt W).map_add'

private lemma fwdEquiv_map (σ : K ≃ₐ[ℚ] K) (P : (W.baseChange K).toAffine.Point) :
    fwdEquiv W (Affine.Point.map (W' := W.toAffine) σ.toAlgHom P) =
      Affine.Point.map (W' := (VCurve W).toAffine) σ.toAlgHom (fwdEquiv W P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    constructor
    · simp only [fwdX, map_add, map_mul, map_ofNat, map_intCast]
    · simp only [fwdY, map_add, map_mul, map_ofNat, map_intCast]

end Transfer

end HasseWeilShortModel

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro W a b ha hb K V T U
  subst ha hb
  let φ := HasseWeilShortModel.fwdEquiv W
  let e : T ≃+ U :=
    { toFun := fun P =>
        ⟨φ P.val, by
          have h5 : (5 : ℕ) • P.val = 0 := P.property
          change (5 : ℕ) • φ P.val = 0
          rw [← map_nsmul, h5, map_zero]⟩
      invFun := fun Q =>
        ⟨φ.symm Q.val, by
          have h5 : (5 : ℕ) • Q.val = 0 := Q.property
          change (5 : ℕ) • φ.symm Q.val = 0
          rw [← map_nsmul, h5, map_zero]⟩
      left_inv := fun P => Subtype.ext (φ.symm_apply_apply P.val)
      right_inv := fun Q => Subtype.ext (φ.apply_symm_apply Q.val)
      map_add' := fun P Q => Subtype.ext (map_add φ P.val Q.val) }
  refine ⟨e, ?_⟩
  intro σ P Q
  change Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val ↔
    Affine.Point.map (W' := (HasseWeilShortModel.VCurve W).toAffine) σ.toAlgHom (φ P.val) = φ Q.val
  rw [← HasseWeilShortModel.fwdEquiv_map W σ P.val]
  exact ⟨fun h => congrArg φ h, fun h => φ.injective h⟩

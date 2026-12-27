import OMAReductions.R_flatness_constant_dimension_three_R3
import Mathlib

namespace OMA_Flatness3_Sym

open OMA.S_flatness_constant_dimension_three

private abbrev Vec3 := Fin 3 → ℝ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

private def mk3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

private def castZ (z : Fin 3 → ℤ) : Vec3 := fun i => (z i : ℝ)

private def dot (x y : Vec3) : ℝ := ∑ i : Fin 3, x i * y i

private def normSq (x : Vec3) : ℝ := dot x x

private def cross (a b : Vec3) : Vec3 :=
  mk3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private def crossZ (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  mk3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

private def colsMat (a b c : Vec3) : Mat3 :=
  fun i j =>
    match j with
    | 0 => a i
    | 1 => b i
    | 2 => c i

private def detZ (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * b 1 * c 2 - a 0 * c 1 * b 2
  - b 0 * a 1 * c 2 + b 0 * c 1 * a 2
  + c 0 * a 1 * b 2 - c 0 * b 1 * a 2

private lemma dot_eq (x y : Vec3) :
    dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [dot, Fin.sum_univ_three]

private lemma normSq_eq (x : Vec3) :
    normSq x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 :=
  dot_eq x x

private lemma normSq_nonneg (x : Vec3) : 0 ≤ normSq x := by
  rw [normSq_eq]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma abs_sub_round_le (x : ℝ) : |x - (⌊x + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma sq_le_normSq (x : Vec3) (i : Fin 3) : (x i) ^ 2 ≤ normSq x := by
  rw [normSq_eq]
  match i with
  | 0 => nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  | 1 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  | 2 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma normSq_eq_zero {x : Vec3} : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [normSq_eq] at h
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    funext i
    match i with
    | 0 => exact hx0
    | 1 => exact hx1
    | 2 => exact hx2
  · rintro rfl
    simp [normSq_eq]

private lemma normSq_pos {x : Vec3} (hx : x ≠ 0) : 0 < normSq x := by
  have h1 := normSq_nonneg x
  have h2 : normSq x ≠ 0 := fun h0 => hx (normSq_eq_zero.mp h0)
  exact lt_of_le_of_ne h1 h2.symm

private lemma dot_comm (x y : Vec3) : dot x y = dot y x := by
  simp only [dot_eq]; ring

private lemma dot_add_left (x y z : Vec3) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot_eq, Pi.add_apply]; ring

private lemma dot_sub_left (x y z : Vec3) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot_eq, Pi.sub_apply]; ring

private lemma dot_smul_left (r : ℝ) (x y : Vec3) : dot (r • x) y = r * dot x y := by
  simp only [dot_eq, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_add_right (x y z : Vec3) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot_eq, Pi.add_apply]; ring

private lemma dot_sub_right (x y z : Vec3) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot_eq, Pi.sub_apply]; ring

private lemma dot_smul_right (r : ℝ) (x y : Vec3) : dot x (r • y) = r * dot x y := by
  simp only [dot_eq, Pi.smul_apply, smul_eq_mul]; ring

private lemma normSq_smul (r : ℝ) (x : Vec3) : normSq (r • x) = r ^ 2 * normSq x := by
  simp only [normSq_eq, Pi.smul_apply, smul_eq_mul]; ring

private lemma normSq_add (x y : Vec3) :
    normSq (x + y) = normSq x + 2 * dot x y + normSq y := by
  simp only [normSq_eq, dot_eq, Pi.add_apply]; ring

private lemma normSq_sub (x y : Vec3) :
    normSq (x - y) = normSq x - 2 * dot x y + normSq y := by
  simp only [normSq_eq, dot_eq, Pi.sub_apply]; ring

private lemma cauchy_schwarz (x y : Vec3) : (dot x y) ^ 2 ≤ normSq x * normSq y := by
  simp only [normSq_eq, dot_eq]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private lemma colsMat_det (a b c : Vec3) :
    (colsMat a b c).det =
      a 0 * b 1 * c 2 - a 0 * c 1 * b 2
      - b 0 * a 1 * c 2 + b 0 * c 1 * a 2
      + c 0 * a 1 * b 2 - c 0 * b 1 * a 2 := by
  rw [Matrix.det_fin_three]
  simp only [colsMat]

private lemma mul_colsMat (T : Mat3) (a b c : Vec3) :
    T * colsMat a b c = colsMat (T.mulVec a) (T.mulVec b) (T.mulVec c) := by
  ext i j
  fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, colsMat, Fin.sum_univ_three]

private lemma colsMat_det_castZ (a b c : Fin 3 → ℤ) :
    (colsMat (castZ a) (castZ b) (castZ c)).det = (detZ a b c : ℝ) := by
  rw [colsMat_det]
  simp only [castZ, detZ]
  push_cast
  ring

private lemma gram_det_sq (a b c : Vec3) :
    (colsMat a b c).det ^ 2 =
      normSq a * normSq b * normSq c
      + 2 * dot a b * dot b c * dot c a
      - normSq a * (dot b c) ^ 2
      - normSq b * (dot a c) ^ 2
      - normSq c * (dot a b) ^ 2 := by
  rw [colsMat_det]
  simp only [normSq_eq, dot_eq]
  ring

private lemma colsMat_det_add_col2 (a b c : Vec3) (r : ℝ) :
    (colsMat a (b + r • a) c).det = (colsMat a b c).det := by
  simp only [colsMat_det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma colsMat_det_add_col3 (a b c : Vec3) (r s : ℝ) :
    (colsMat a b (c + r • a + s • b)).det = (colsMat a b c).det := by
  simp only [colsMat_det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma cramer_decomp (z₁ z₂ z₃ : Fin 3 → ℤ) (hdet : detZ z₁ z₂ z₃ = 1) (x : Vec3) :
    x = dot x (castZ (crossZ z₂ z₃)) • castZ z₁ +
        dot x (castZ (crossZ z₃ z₁)) • castZ z₂ +
        dot x (castZ (crossZ z₁ z₂)) • castZ z₃ := by
  have hdetR : (detZ z₁ z₂ z₃ : ℝ) = 1 := by exact_mod_cast hdet
  simp only [detZ] at hdetR
  push_cast at hdetR
  funext i
  fin_cases i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, castZ, crossZ, mk3]
    push_cast
    linear_combination -(x 0) * hdetR
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, castZ, crossZ, mk3]
    push_cast
    linear_combination -(x 1) * hdetR
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_eq, castZ, crossZ, mk3]
    push_cast
    linear_combination -(x 2) * hdetR

private lemma orth_eq_zero {e₁ e₂ e₃ v : Vec3}
    (h1 : 0 < normSq e₁) (h2 : 0 < normSq e₂) (h3 : 0 < normSq e₃)
    (h12 : dot e₁ e₂ = 0) (h13 : dot e₁ e₃ = 0) (h23 : dot e₂ e₃ = 0)
    (hv1 : dot v e₁ = 0) (hv2 : dot v e₂ = 0) (hv3 : dot v e₃ = 0) : v = 0 := by
  have hd2 : (colsMat e₁ e₂ e₃).det ^ 2 = normSq e₁ * normSq e₂ * normSq e₃ := by
    rw [gram_det_sq, h12, h13, h23, dot_comm e₃ e₁, h13]
    ring
  have hd_ne : (colsMat e₁ e₂ e₃).det ≠ 0 := by
    intro h0
    rw [h0] at hd2
    have hpos : 0 < normSq e₁ * normSq e₂ * normSq e₃ := by positivity
    linarith
  have ht_det : IsUnit (colsMat e₁ e₂ e₃).transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hd_ne
  have hmul : (colsMat e₁ e₂ e₃).transpose.mulVec v = 0 := by
    funext j
    fin_cases j
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        colsMat, Pi.zero_apply]
      rw [dot_eq] at hv1
      linarith
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        colsMat, Pi.zero_apply]
      rw [dot_eq] at hv2
      linarith
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        colsMat, Pi.zero_apply]
      rw [dot_eq] at hv3
      linarith
  calc
    v = (1 : Mat3).mulVec v := (Matrix.one_mulVec v).symm
    _ = ((colsMat e₁ e₂ e₃).transpose⁻¹ * (colsMat e₁ e₂ e₃).transpose).mulVec v := by
      rw [Matrix.nonsing_inv_mul _ ht_det]
    _ = (colsMat e₁ e₂ e₃).transpose⁻¹.mulVec ((colsMat e₁ e₂ e₃).transpose.mulVec v) :=
      (Matrix.mulVec_mulVec v _ _).symm
    _ = (colsMat e₁ e₂ e₃).transpose⁻¹.mulVec 0 := by rw [hmul]
    _ = 0 := Matrix.mulVec_zero _

private def delta3 (i j : Fin 3) : ℝ := if i = j then 1 else 0

private def stretchMat (u : Vec3) (α β : ℝ) : Mat3 :=
  fun i j => β * delta3 i j + (α - β) * u i * u j

private lemma stretchMat_mulVec (u : Vec3) (α β : ℝ) (x : Vec3) :
    (stretchMat u α β).mulVec x = β • x + ((α - β) * dot u x) • u := by
  funext i
  match i with
  | 0 =>
    simp [Matrix.mulVec, dotProduct, stretchMat, delta3, Fin.sum_univ_three, dot_eq]
    ring
  | 1 =>
    simp [Matrix.mulVec, dotProduct, stretchMat, delta3, Fin.sum_univ_three, dot_eq]
    ring
  | 2 =>
    simp [Matrix.mulVec, dotProduct, stretchMat, delta3, Fin.sum_univ_three, dot_eq]
    ring

private lemma stretchMat_det {u : Vec3} (hu : normSq u = 1) (α β : ℝ) :
    (stretchMat u α β).det = α * β ^ 2 := by
  rw [normSq_eq] at hu
  rw [Matrix.det_fin_three]
  simp [stretchMat, delta3]
  linear_combination (α - β) * β ^ 2 * hu

private lemma continuous_det3 : Continuous (fun A : Mat3 => A.det) := by
  have heq : (fun A : Mat3 => A.det) = fun A : Mat3 =>
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
      - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
      + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 :=
    funext Matrix.det_fin_three
  rw [heq]
  have e : ∀ i j : Fin 3, Continuous (fun A : Mat3 => A i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  exact (((((((e 0 0).mul (e 1 1)).mul (e 2 2)).sub (((e 0 0).mul (e 1 2)).mul (e 2 1))).sub
    (((e 0 1).mul (e 1 0)).mul (e 2 2))).add (((e 0 1).mul (e 1 2)).mul (e 2 0))).add
    (((e 0 2).mul (e 1 0)).mul (e 2 1))).sub (((e 0 2).mul (e 1 1)).mul (e 2 0))

private lemma continuous_normSq : Continuous normSq := by
  have h : normSq = fun x => x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := funext normSq_eq
  rw [h]
  exact (((continuous_apply 0).mul (continuous_apply 0)).add
    ((continuous_apply 1).mul (continuous_apply 1))).add
    ((continuous_apply 2).mul (continuous_apply 2))

private lemma continuous_mulVec_const (A : Mat3) : Continuous (fun x : Vec3 => A.mulVec x) := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma continuous_mulVec_mat (x : Vec3) : Continuous (fun A : Mat3 => A.mulVec x) := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ => ?_
  have hij : Continuous (fun A : Mat3 => A i j) := (continuous_apply j).comp (continuous_apply i)
  exact hij.mul continuous_const

/-- John's Ellipsoid Theorem in `ℝ³` for `0`-symmetric compact convex bodies containing a ball. -/
private lemma john_ellipsoid {B : Set Vec3} (hcomp : IsCompact B) (hconv : Convex ℝ B)
    (hsym : ∀ y ∈ B, -y ∈ B)
    (hball : ∃ δ : ℝ, 0 < δ ∧ ∀ y : Vec3, normSq y ≤ δ ^ 2 → y ∈ B) :
    ∃ A : Mat3, A.det ≠ 0 ∧
      (∀ x : Vec3, normSq x ≤ 1 → A.mulVec x ∈ B) ∧
      (∀ y ∈ B, normSq (A⁻¹.mulVec y) ≤ 3) := by
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hball
  let 𝒮 : Set Mat3 := {A : Mat3 | ∀ x : Vec3, normSq x ≤ 1 → A.mulVec x ∈ B}
  have hA1_mem : (δ • (1 : Mat3)) ∈ 𝒮 := by
    intro x hx
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    apply hδ_ball
    rw [normSq_smul]
    nlinarith
  have hA1_det : (δ • (1 : Mat3)).det = δ ^ 3 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have h𝒮_ne : 𝒮.Nonempty := ⟨δ • 1, hA1_mem⟩
  have h𝒮_closed : IsClosed 𝒮 := by
    have heq : 𝒮 = ⋂ x ∈ {x : Vec3 | normSq x ≤ 1}, (fun A : Mat3 => A.mulVec x) ⁻¹' B := by
      ext A; simp [𝒮]
    rw [heq]
    exact isClosed_biInter fun x _ => hcomp.isClosed.preimage (continuous_mulVec_mat x)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec3)).mp hcomp.isBounded
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  let M : ℝ := max R 0
  have h𝒮_sub : 𝒮 ⊆ Set.univ.pi (fun _ : Fin 3 => Set.univ.pi (fun _ : Fin 3 => Set.Icc (-M) M)) := by
    intro A hA i _ j _
    have hsingle : normSq (Pi.single j (1 : ℝ)) ≤ 1 := by
      fin_cases j <;> simp [normSq_eq]
    have hcol : A.mulVec (Pi.single j 1) ∈ B := hA _ hsingle
    have hdist : dist (A.mulVec (Pi.single j 1)) 0 ≤ M := by
      have := Metric.mem_closedBall.mp (hR hcol)
      exact le_trans this (le_max_left R 0)
    have hi : dist (A.mulVec (Pi.single j 1) i) ((0 : Vec3) i) ≤ M :=
      (dist_pi_le_iff hR_nonneg).mp hdist i
    rw [Matrix.mulVec_single_one] at hi
    simp only [Matrix.col_apply, Pi.zero_apply, Real.dist_eq, sub_zero] at hi
    exact abs_le.mp hi
  have h𝒮_comp : IsCompact 𝒮 :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      h𝒮_closed h𝒮_sub
  have hdet_cont : ContinuousOn (fun A : Mat3 => |A.det|) 𝒮 :=
    (continuous_abs.comp continuous_det3).continuousOn
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := h𝒮_comp.exists_isMaxOn h𝒮_ne hdet_cont
  have hA₀_det_pos : 0 < |A₀.det| := by
    have h1 : |(δ • (1 : Mat3)).det| ≤ |A₀.det| := hA₀_max hA1_mem
    rw [hA1_det, abs_of_pos (by positivity)] at h1
    linarith [show (0 : ℝ) < δ ^ 3 by positivity]
  have hA₀_det_ne : A₀.det ≠ 0 := abs_pos.mp hA₀_det_pos
  have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hA₀_det_ne
  refine ⟨A₀, hA₀_det_ne, hA₀_mem, ?_⟩
  intro y hy
  by_contra hgt
  push Not at hgt
  set v : Vec3 := A₀⁻¹.mulVec y with hv_def
  have hA₀v : A₀.mulVec v = y := by
    rw [hv_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀_unit, Matrix.one_mulVec]
  set r : ℝ := Real.sqrt (normSq v) with hr_def
  have hr2 : r ^ 2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith only [hgt])
  have hr_gt1 : 1 < r := by nlinarith only [hr2, hgt, hr_pos]
  have hr2_gt3 : 3 < r ^ 2 := by linarith only [hr2, hgt]
  set u : Vec3 := r⁻¹ • v with hu_def
  have hu_norm : normSq u = 1 := by
    rw [hu_def, normSq_smul, ← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
  have hv_eq : v = r • u := by
    rw [hu_def, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  set d' : ℝ := (r ^ 2 - 3) / 2 with hd'_def
  have hd'_pos : 0 < d' := by linarith only [hr2_gt3, hd'_def]
  set ε : ℝ := d' / (2 * (3 + 2 * d')) with hε_def
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    rw [hε_def, div_lt_one (by positivity)]
    linarith only [hd'_pos]
  set α : ℝ := Real.sqrt (1 + (2 + d') * ε) with hα_def
  set β : ℝ := Real.sqrt (1 - ε) with hβ_def
  have hα2 : α ^ 2 = 1 + (2 + d') * ε := Real.sq_sqrt (by positivity)
  have hβ2 : β ^ 2 = 1 - ε := Real.sq_sqrt (by linarith only [hε_lt1])
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by linarith only [hε_lt1])
  have hdet_gt1 : 1 < α * β ^ 2 := by
    have hsq : 1 < (α * β ^ 2) ^ 2 := by
      have hmul : (α * β ^ 2) ^ 2 = α ^ 2 * (β ^ 2) ^ 2 := by ring
      rw [hmul, hα2, hβ2]
      have h1 : (3 + 2 * d') * ε = d' / 2 := by
        rw [hε_def, show 2 * (3 + 2 * d') = (3 + 2 * d') * 2 by ring,
          mul_div_assoc', mul_div_mul_left _ _ (by linarith only [hd'_pos])]
      have hexp : (1 + (2 + d') * ε) * (1 - ε) ^ 2 - 1 =
          ε * (d' - (3 + 2 * d') * ε + (2 + d') * ε ^ 2) := by ring
      have hpos_inner : 0 < d' - (3 + 2 * d') * ε + (2 + d') * ε ^ 2 := by
        nlinarith only [h1, hd'_pos, sq_nonneg ε]
      nlinarith only [hexp, hpos_inner, hε_pos]
    have hprod_pos : 0 < α * β ^ 2 := by positivity
    nlinarith only [hsq, hprod_pos]
  let N : Mat3 := stretchMat u α β
  have hN_det : N.det = α * β ^ 2 := stretchMat_det hu_norm α β
  have hAN_mem : (A₀ * N) ∈ 𝒮 := by
    intro x hx
    rw [← Matrix.mulVec_mulVec]
    set t : ℝ := dot u x
    set w : Vec3 := x - t • u
    have hwu : dot u w = 0 := by
      rw [dot_sub_right, dot_smul_right, show dot u u = normSq u from rfl, hu_norm, mul_one, sub_self]
    have hx_norm : t ^ 2 + normSq w = normSq x := by
      have h1 : x = t • u + w := by
        funext i; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      conv_rhs => rw [h1]
      rw [normSq_add, normSq_smul, hu_norm, dot_smul_left, hwu]
      ring
    have htw_le : t ^ 2 + normSq w ≤ 1 := by linarith only [hx_norm, hx]
    have hNx : N.mulVec x = (α * t) • u + β • w := by
      rw [stretchMat_mulVec]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, Pi.sub_apply]
      ring
    set s : ℝ := if 0 ≤ t then 1 else -1
    have hs2 : s ^ 2 = 1 := by by_cases ht : 0 ≤ t <;> simp [s, ht]
    have hst : s * t = |t| := by
      by_cases ht : 0 ≤ t
      · simp [s, ht, abs_of_nonneg ht]
      · push Not at ht
        simp [s, not_le.mpr ht, abs_of_neg ht]
    have hsy_mem : s • y ∈ B := by
      by_cases ht : 0 ≤ t
      · simp [s, ht, hy]
      · simp [s, ht, hsym y hy]
    have h0_mem : (0 : Vec3) ∈ B := hδ_ball 0 (by simp [normSq_eq]; positivity)
    set S : ℝ := α * |t|
    set Y : ℝ := β * Real.sqrt (normSq w)
    have hS_nonneg : 0 ≤ S := by positivity
    have hY_nonneg : 0 ≤ Y := by positivity
    have hS2 : S ^ 2 = α ^ 2 * t ^ 2 := by simp only [S]; rw [mul_pow, sq_abs]
    have hY2 : Y ^ 2 = β ^ 2 * normSq w := by
      simp only [Y]; rw [mul_pow, Real.sq_sqrt (normSq_nonneg w)]
    have hNx_norm : normSq (N.mulVec x) = S ^ 2 + Y ^ 2 := by
      rw [hNx, normSq_add, normSq_smul (α * t) u, normSq_smul β w, hu_norm, dot_smul_left, dot_smul_right, hwu]
      rw [hS2, hY2]
      ring
    have hellipse : S ^ 2 / α ^ 2 + Y ^ 2 / β ^ 2 ≤ 1 := by
      rw [hS2, hY2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hα_pos.ne'),
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ_pos.ne')]
      exact htw_le
    by_cases hS_small : S ≤ 1 / r
    · apply hA₀_mem
      rw [hNx_norm]
      have hY_bd : Y ^ 2 ≤ β ^ 2 * (1 - S ^ 2 / α ^ 2) := by
        have := mul_le_mul_of_nonneg_left (show Y ^ 2 / β ^ 2 ≤ 1 - S ^ 2 / α ^ 2 by linarith only [hellipse])
          (sq_nonneg β)
        rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hβ_pos.ne')] at this
      have hS2_le : S ^ 2 ≤ 1 / r ^ 2 := by
        have := mul_le_mul hS_small hS_small hS_nonneg (by positivity)
        simpa [pow_two, div_mul_div_comm] using this
      have hcoef : 0 ≤ 1 - β ^ 2 / α ^ 2 := by
        rw [sub_nonneg, div_le_one (by positivity), hα2, hβ2]
        nlinarith only [hd'_pos, hε_pos]
      have hstep1 : S ^ 2 + Y ^ 2 ≤ β ^ 2 + S ^ 2 * (1 - β ^ 2 / α ^ 2) := by
        have : S ^ 2 + β ^ 2 * (1 - S ^ 2 / α ^ 2) = β ^ 2 + S ^ 2 * (1 - β ^ 2 / α ^ 2) := by ring
        linarith only [hY_bd, this]
      have hstep2 : S ^ 2 * (1 - β ^ 2 / α ^ 2) ≤ (1 / r ^ 2) * (1 - β ^ 2 / α ^ 2) :=
        mul_le_mul_of_nonneg_right hS2_le hcoef
      have hstep3 : 1 - β ^ 2 / α ^ 2 ≤ (3 + d') * ε := by
        rw [hα2, hβ2]
        have hden : (1 : ℝ) ≤ 1 + (2 + d') * ε := by nlinarith only [hd'_pos, hε_pos]
        have hden_ne : (1 + (2 + d') * ε) ≠ 0 := by linarith only [hden]
        have hnum : 0 ≤ (3 + d') * ε := by positivity
        have hdiff : 1 - (1 - ε) / (1 + (2 + d') * ε) = ((3 + d') * ε) / (1 + (2 + d') * ε) := by
          rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_ne]; ring
        rw [hdiff]
        exact div_le_self hnum hden
      have hstep4 : (1 / r ^ 2) * ((3 + d') * ε) ≤ ε := by
        have : 3 + d' ≤ r ^ 2 := by linarith only [hd'_def, hr2_gt3]
        have := div_le_one_of_le₀ this (by positivity)
        calc
          (1 / r ^ 2) * ((3 + d') * ε) = ((3 + d') / r ^ 2) * ε := by ring
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right this hε_pos.le
          _ = ε := one_mul ε
      have hstep5 : (1 / r ^ 2) * (1 - β ^ 2 / α ^ 2) ≤ (1 / r ^ 2) * ((3 + d') * ε) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
      linarith only [hstep1, hstep2, hstep4, hstep5, hβ2]
    · push Not at hS_small
      set q : ℝ := Real.sqrt (r ^ 2 - 1) with hq_def
      have hq2 : q ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by linarith only [hr2_gt3])
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith only [hr2_gt3])
      have hcone : S / r + (q / r) * Y ≤ 1 := by
        have hcs : (S / r + (q / r) * Y) ^ 2 ≤
            ((α / r) ^ 2 + (β * q / r) ^ 2) * (S ^ 2 / α ^ 2 + Y ^ 2 / β ^ 2) := by
          have h1 : (S / r + (q / r) * Y) = (α / r) * (S / α) + (β * q / r) * (Y / β) := by
            have ha : (α / r) * (S / α) = S / r := by
              rw [div_mul_div_comm, mul_comm α S, mul_div_mul_right _ _ hα_pos.ne']
            have hb : (β * q / r) * (Y / β) = (q / r) * Y := by
              rw [div_mul_div_comm, show β * q * Y = β * (q * Y) by ring,
                show r * β = β * r by ring, mul_div_mul_left _ _ hβ_pos.ne']; ring
            rw [ha, hb]
          rw [h1]
          have hsq' : ((α / r) * (S / α) + (β * q / r) * (Y / β)) ^ 2 ≤
              ((α / r) ^ 2 + (β * q / r) ^ 2) * ((S / α) ^ 2 + (Y / β) ^ 2) := by
            nlinarith only [sq_nonneg ((α / r) * (Y / β) - (β * q / r) * (S / α))]
          simpa only [div_pow] using hsq'
        have hfac : (α / r) ^ 2 + (β * q / r) ^ 2 ≤ 1 := by
          rw [div_pow, div_pow, mul_pow, hα2, hβ2, hq2, ← add_div, div_le_one (by positivity)]
          have hr2_eq : r ^ 2 = 3 + 2 * d' := by linarith only [hd'_def]
          rw [hr2_eq]
          nlinarith only [hd'_pos, hε_pos]
        have hnonneg : 0 ≤ (α / r) ^ 2 + (β * q / r) ^ 2 := by positivity
        have hsq_le : (S / r + (q / r) * Y) ^ 2 ≤ 1 := by
          nlinarith only [hcs, hfac, hellipse, hnonneg]
        have hsum_nn : 0 ≤ S / r + (q / r) * Y := by positivity
        nlinarith only [hsq_le, hsum_nn]
      by_cases hw0 : w = 0
      · have hNx' : N.mulVec x = (S / r) • (s • v) := by
          rw [hNx, hw0, smul_zero, add_zero, hv_eq]
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, S]
          have hst' : s * |t| = t := by
            rw [← hst, ← mul_assoc, ← sq, hs2, one_mul]
          have hcoef : α * (s * |t|) = (α * |t| / r) * (s * r) := by
            rw [div_mul_eq_mul_div, show α * |t| * (s * r) = α * (s * |t|) * r by ring,
              mul_div_cancel_right₀ _ hr_pos.ne']
          calc
            α * t * u i = α * (s * |t|) * u i := by rw [hst']
            _ = (α * |t| / r) * (s * (r * u i)) := by rw [hcoef]; ring
        have hSr_le : S / r ≤ 1 := by
          have : 0 ≤ (q / r) * Y := by positivity
          linarith only [hcone, this]
        have hconv_pt : A₀.mulVec (N.mulVec x) = (S / r) • (s • y) + (1 - S / r) • (0 : Vec3) := by
          rw [hNx', Matrix.mulVec_smul, Matrix.mulVec_smul, hA₀v, smul_zero, add_zero]
        rw [hconv_pt]
        exact hconv hsy_mem h0_mem (by positivity) (by linarith only [hSr_le]) (by ring)
      · set nw : ℝ := Real.sqrt (normSq w)
        have hnw_pos : 0 < nw := Real.sqrt_pos.mpr (normSq_pos hw0)
        have hnw2 : nw ^ 2 = normSq w := Real.sq_sqrt (normSq_nonneg w)
        set what : Vec3 := nw⁻¹ • w
        have hwhat_norm : normSq what = 1 := by
          rw [normSq_smul, ← hnw2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnw_pos.ne')]
        have hwhat_orth : dot u what = 0 := by
          rw [dot_smul_right, hwu, mul_zero]
        set p₀ : Vec3 := (1 / r) • (s • u) + (q / r) • what
        have hp₀_norm : normSq p₀ = 1 := by
          rw [normSq_add, normSq_smul (1 / r) (s • u), normSq_smul s u, normSq_smul (q / r) what,
            hu_norm, hwhat_norm, hs2, dot_smul_left, dot_smul_left, dot_smul_right, hwhat_orth]
          have : (1 / r) ^ 2 * (1 * 1) + 2 * ((1 / r) * (s * ((q / r) * 0))) + (q / r) ^ 2 * 1 =
              (1 + q ^ 2) / r ^ 2 := by ring
          rw [this, hq2, show 1 + (r ^ 2 - 1) = r ^ 2 by ring, div_self (pow_ne_zero 2 hr_pos.ne')]
        have hA₀p₀ : A₀.mulVec p₀ ∈ B := hA₀_mem p₀ (le_of_eq hp₀_norm)
        set lC : ℝ := (r / q) * Y
        set lB : ℝ := (1 / r) * (S - Y / q)
        set lA : ℝ := 1 - lB - lC
        have hlC_nn : 0 ≤ lC := by positivity
        have hYq_lt : Y / q < 1 / r := by
          have h1 : (q / r) * Y < 1 - 1 / r ^ 2 := by
            have : 1 / r ^ 2 < S / r := by
              rw [show 1 / r ^ 2 = (1 / r) / r by ring]
              exact div_lt_div_of_pos_right hS_small hr_pos
            linarith only [hcone, this]
          have h2 : 1 - 1 / r ^ 2 = q ^ 2 / r ^ 2 := by
            rw [hq2, sub_div, div_self (pow_ne_zero 2 hr_pos.ne')]
          rw [h2] at h1
          have h3 : (q / r) * (Y / q) < (q / r) * (1 / r) := by
            have e1 : (q / r) * (Y / q) = ((q / r) * Y) / q := (mul_div_assoc (q / r) Y q).symm
            have e2 : (q ^ 2 / r ^ 2) / q = (q / r) * (1 / r) := by
              rw [div_div, sq, mul_div_mul_right _ _ hq_pos.ne']; ring
            rw [e1, ← e2]
            exact div_lt_div_of_pos_right h1 hq_pos
          exact lt_of_mul_lt_mul_left h3 (by positivity)
        have hlB_nn : 0 ≤ lB := by
          have : 0 ≤ S - Y / q := by linarith only [hS_small, hYq_lt]
          positivity
        have hlA_eq : lA = 1 - S / r - (q / r) * Y := by
          simp only [lA, lB, lC]
          have hqr : r / q - 1 / (r * q) = q / r := by
            have h1 : r / q - 1 / (r * q) = (r ^ 2 - 1) / (r * q) := by
              rw [sub_div, show r ^ 2 / (r * q) = r / q by
                rw [sq, mul_div_mul_left _ _ hr_pos.ne']]
            rw [h1, ← hq2, sq, mul_div_mul_right _ _ hq_pos.ne']
          have h2 : (1 / r) * (S - Y / q) + (r / q) * Y = S / r + (r / q - 1 / (r * q)) * Y := by
            ring
          rw [hqr] at h2
          linarith only [h2]
        have hlA_nn : 0 ≤ lA := by rw [hlA_eq]; linarith only [hcone]
        have hdecomp : N.mulVec x = lB • (s • v) + lC • p₀ := by
          rw [hNx, hv_eq]
          funext i
          have hst' : s * |t| = t := by
            rw [← hst, ← mul_assoc, ← sq, hs2, one_mul]
          have hwi : w i = nw * what i := by
            simp only [what, Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, mul_inv_cancel₀ hnw_pos.ne', one_mul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, lB, lC, S, Y]
          rw [hwi]
          have hcoef1 : α * t = (1 / r) * (α * |t| - β * nw / q) * (s * r) +
              (r / q) * (β * nw) * ((1 / r) * s) := by
            conv_lhs => rw [← hst']
            have hrr : (1 / r) * r = 1 := one_div_mul_cancel hr_pos.ne'
            have hcancel : (1 / r) * (α * |t| - β * nw / q) * (s * r) +
                (r / q) * (β * nw) * ((1 / r) * s) =
                ((1 / r) * r) * (α * s * |t|) +
                ((1 / r) * r - (1 / r) * r) * (β * nw / q * s) := by ring
            rw [hcancel, hrr]; ring
          have hcoef2 : β * nw = (r / q) * (β * nw) * (q / r) := by
            rw [mul_right_comm, div_mul_div_comm, mul_comm r q,
              div_self (mul_ne_zero hq_pos.ne' hr_pos.ne'), one_mul]
          linear_combination u i * hcoef1 + what i * hcoef2
        have hcomb : A₀.mulVec (N.mulVec x) =
            lA • (0 : Vec3) + lB • (s • y) + lC • (A₀.mulVec p₀) := by
          rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hA₀v, smul_zero, zero_add]
        rw [hcomb]
        by_cases hBC : lB + lC = 0
        · have hlB0 : lB = 0 := by linarith only [hBC, hlB_nn, hlC_nn]
          have hlC0 : lC = 0 := by linarith only [hBC, hlB_nn, hlC_nn]
          have hlA1 : lA = 1 := by simp only [lA]; linarith only [hlB0, hlC0]
          simpa [hlB0, hlC0, hlA1] using h0_mem
        · have hBC_pos : 0 < lB + lC := lt_of_le_of_ne (by linarith only [hlB_nn, hlC_nn]) (Ne.symm hBC)
          have hmid : (lB / (lB + lC)) • (s • y) + (lC / (lB + lC)) • (A₀.mulVec p₀) ∈ B :=
            hconv hsy_mem hA₀p₀ (by positivity) (by positivity) (by rw [← add_div, div_self hBC])
          have hfin : lA • (0 : Vec3) + lB • (s • y) + lC • (A₀.mulVec p₀) =
              lA • (0 : Vec3) + (lB + lC) •
                ((lB / (lB + lC)) • (s • y) + (lC / (lB + lC)) • (A₀.mulVec p₀)) := by
            have h1 : (lB + lC) • ((lB / (lB + lC)) • (s • y)) = lB • (s • y) := by
              rw [smul_smul, mul_div_cancel₀ _ hBC]
            have h2 : (lB + lC) • ((lC / (lB + lC)) • (A₀.mulVec p₀)) = lC • (A₀.mulVec p₀) := by
              rw [smul_smul, mul_div_cancel₀ _ hBC]
            rw [smul_add, h1, h2, add_assoc]
          rw [hfin]
          exact hconv h0_mem hmid hlA_nn hBC_pos.le (by ring)
  have hmax : |(A₀ * N).det| ≤ |A₀.det| := hA₀_max hAN_mem
  rw [Matrix.det_mul, abs_mul, hN_det, abs_of_pos (show 0 < α * β ^ 2 by positivity)] at hmax
  nlinarith only [hmax, hdet_gt1, hA₀_det_pos]

/-- Extend a primitive integer vector `z₁ ∈ ℤ³` to a unimodular basis `detZ z₁ z₂ z₃ = 1`. -/
private lemma extend_primitive_basis (z₁ : Fin 3 → ℤ)
    (hprim : ∀ g : ℤ, 0 < g → (∀ i : Fin 3, g ∣ z₁ i) → g = 1) :
    ∃ z₂ z₃ : Fin 3 → ℤ, detZ z₁ z₂ z₃ = 1 := by
  set a := z₁ 0
  set b := z₁ 1
  set c := z₁ 2
  by_cases hab : a = 0 ∧ b = 0
  · have hc_ne : c ≠ 0 := by
      intro hc0
      have h2 := hprim 2 (by omega) fun i => by
        fin_cases i
        · exact ⟨0, by simp [a, hab.1]⟩
        · exact ⟨0, by simp [b, hab.2]⟩
        · exact ⟨0, by simp [c, hc0]⟩
      omega
    have hcab : (c.natAbs : ℤ) = 1 := by
      apply hprim (c.natAbs : ℤ) (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hc_ne))
      intro i
      fin_cases i
      · exact ⟨0, by simp [a, hab.1]⟩
      · exact ⟨0, by simp [b, hab.2]⟩
      · exact Int.natAbs_dvd_self
    have hc1 : c = 1 ∨ c = -1 := by omega
    refine ⟨mk3 1 0 0, mk3 0 c 0, ?_⟩
    simp only [detZ, mk3]
    change a * 0 * 0 - a * c * 0 - 1 * b * 0 + 1 * c * c + 0 * b * 0 - 0 * 0 * c = 1
    rcases hc1 with h | h <;> rw [hab.1, hab.2, h] <;> ring
  · set g : ℤ := (Int.gcd a b : ℤ)
    have hg_pos : 0 < g := by
      have hne : Int.gcd a b ≠ 0 := by
        intro h0
        have hd1 : (0 : ℤ) ∣ a := by simpa [h0] using Int.gcd_dvd_left a b
        have hd2 : (0 : ℤ) ∣ b := by simpa [h0] using Int.gcd_dvd_right a b
        exact hab ⟨zero_dvd_iff.mp hd1, zero_dvd_iff.mp hd2⟩
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    have hbez1 : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    set u := Int.gcdA a b
    set v := Int.gcdB a b
    have huv : a' * u + b' * v = 1 := by
      have h1 : g * (a' * u + b' * v) = g * 1 := by
        calc
          g * (a' * u + b' * v) = (g * a') * u + (g * b') * v := by ring
          _ = a * u + b * v := by rw [← ha', ← hb']
          _ = g := hbez1.symm
          _ = g * 1 := (mul_one g).symm
      exact Int.eq_of_mul_eq_mul_left hg_pos.ne' h1
    have hgc1 : (Int.gcd g c : ℤ) = 1 := by
      apply hprim (Int.gcd g c : ℤ)
      · have hne : Int.gcd g c ≠ 0 := by
          intro h0
          have hd : (0 : ℤ) ∣ g := by simpa [h0] using Int.gcd_dvd_left g c
          have := zero_dvd_iff.mp hd
          omega
        exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
      · intro i
        fin_cases i
        · exact dvd_trans (Int.gcd_dvd_left g c) (Int.gcd_dvd_left a b)
        · exact dvd_trans (Int.gcd_dvd_left g c) (Int.gcd_dvd_right a b)
        · exact Int.gcd_dvd_right g c
    have hbez2 : (1 : ℤ) = g * Int.gcdA g c + c * Int.gcdB g c := by
      rw [← hgc1]
      exact Int.gcd_eq_gcd_ab g c
    set p := Int.gcdA g c
    set q := Int.gcdB g c
    refine ⟨mk3 (-v) u 0, mk3 (-q * a') (-q * b') p, ?_⟩
    simp only [detZ, mk3]
    change a * u * p - a * (-q * b') * 0 - (-v) * b * p + (-v) * (-q * b') * c
      + (-q * a') * b * 0 - (-q * a') * u * c = 1
    linear_combination -p * hbez1 + (c * q) * huv - hbez2

/-- Existence of a shortest nonzero vector in `T(ℤ³)`. -/
private lemma exists_shortest_3d {T : Mat3} (hT : T.det ≠ 0) :
    ∃ z₁ : Fin 3 → ℤ, z₁ ≠ 0 ∧
      ∀ z : Fin 3 → ℤ, z ≠ 0 →
        normSq (T.mulVec (castZ z₁)) ≤ normSq (T.mulVec (castZ z)) := by
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  let C : ℝ := ∑ i : Fin 3, normSq (T⁻¹.row i)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ => normSq_nonneg _
  have hbound : ∀ x : Vec3, normSq x ≤ C * normSq (T.mulVec x) := by
    intro x
    have hx : x = T⁻¹.mulVec (T.mulVec x) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTu, Matrix.one_mulVec]
    have hcoord : ∀ i : Fin 3, x i * x i ≤ normSq (T⁻¹.row i) * normSq (T.mulVec x) := by
      intro i
      have hi : x i = dot (T⁻¹.row i) (T.mulVec x) := by
        conv_lhs => rw [hx]
        rfl
      rw [hi, ← sq]
      exact cauchy_schwarz (T⁻¹.row i) (T.mulVec x)
    rw [normSq_eq]
    have hsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 ≤
        (normSq (T⁻¹.row 0) + normSq (T⁻¹.row 1) + normSq (T⁻¹.row 2)) * normSq (T.mulVec x) := by
      linarith [hcoord 0, hcoord 1, hcoord 2]
    simpa only [C, Fin.sum_univ_three] using hsum
  let e0 : Fin 3 → ℤ := mk3 1 0 0
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e0, mk3] at this
  let M : ℝ := normSq (T.mulVec (castZ e0))
  have hM_nn : 0 ≤ M := normSq_nonneg _
  let B : ℤ := ⌈Real.sqrt (C * M)⌉
  let S : Finset (Fin 3 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-B) B).erase 0
  have he0_mem : e0 ∈ S := by
    rw [Finset.mem_erase, Fintype.mem_piFinset]
    refine ⟨he0_ne, fun i => ?_⟩
    rw [Finset.mem_Icc]
    have h1 : (castZ e0 i) ^ 2 ≤ C * M :=
      (sq_le_normSq (castZ e0) i).trans (hbound (castZ e0))
    have h2 : |castZ e0 i| ≤ (B : ℝ) := by
      have hsq : |castZ e0 i| ^ 2 ≤ Real.sqrt (C * M) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; exact h1
      have hle : |castZ e0 i| ≤ Real.sqrt (C * M) := by nlinarith [abs_nonneg (castZ e0 i), Real.sqrt_nonneg (C * M)]
      exact le_trans hle (Int.le_ceil _)
    have h3 : (-(B : ℝ)) ≤ (e0 i : ℝ) ∧ (e0 i : ℝ) ≤ (B : ℝ) := abs_le.mp h2
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  obtain ⟨z₁, hz₁_mem, hz₁_min⟩ := S.exists_min_image (fun z => normSq (T.mulVec (castZ z))) ⟨e0, he0_mem⟩
  refine ⟨z₁, (Finset.mem_erase.mp hz₁_mem).1, fun z hz => ?_⟩
  by_cases hle : normSq (T.mulVec (castZ z)) ≤ M
  · apply hz₁_min
    rw [Finset.mem_erase, Fintype.mem_piFinset]
    refine ⟨hz, fun i => ?_⟩
    rw [Finset.mem_Icc]
    have h1 : (castZ z i) ^ 2 ≤ C * M := by
      have h2 := hbound (castZ z)
      have h3 : C * normSq (T.mulVec (castZ z)) ≤ C * M := mul_le_mul_of_nonneg_left hle hC_nonneg
      exact (sq_le_normSq (castZ z) i).trans (le_trans h2 h3)
    have h2 : |castZ z i| ≤ (B : ℝ) := by
      have hsq : |castZ z i| ^ 2 ≤ Real.sqrt (C * M) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; exact h1
      have hle' : |castZ z i| ≤ Real.sqrt (C * M) := by nlinarith [abs_nonneg (castZ z i), Real.sqrt_nonneg (C * M)]
      exact le_trans hle' (Int.le_ceil _)
    have h3 : (-(B : ℝ)) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (B : ℝ) := abs_le.mp h2
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  · have h1 := hz₁_min e0 he0_mem
    linarith

/-- Existence of a shortest nonzero vector in a 2D real lattice `ℤ w₂ + ℤ w₃`. -/
private lemma exists_shortest_2d {w₂ w₃ : Vec3}
    (hD : 0 < normSq w₂ * normSq w₃ - (dot w₂ w₃) ^ 2) :
    ∃ m₀ n₀ : ℤ, (m₀, n₀) ≠ (0, 0) ∧
      ∀ m n : ℤ, (m, n) ≠ (0, 0) →
        normSq ((m₀ : ℝ) • w₂ + (n₀ : ℝ) • w₃) ≤ normSq ((m : ℝ) • w₂ + (n : ℝ) • w₃) := by
  set D : ℝ := normSq w₂ * normSq w₃ - (dot w₂ w₃) ^ 2
  have hw2_pos : 0 < normSq w₂ := by
    have := normSq_nonneg w₂; have := normSq_nonneg w₃
    nlinarith [sq_nonneg (dot w₂ w₃)]
  have hw3_pos : 0 < normSq w₃ := by
    have := normSq_nonneg w₂; have := normSq_nonneg w₃
    nlinarith [sq_nonneg (dot w₂ w₃)]
  have hmn_bd : ∀ m n : ℤ,
      D * (n : ℝ) ^ 2 ≤ normSq w₂ * normSq ((m : ℝ) • w₂ + (n : ℝ) • w₃) ∧
      D * (m : ℝ) ^ 2 ≤ normSq w₃ * normSq ((m : ℝ) • w₂ + (n : ℝ) • w₃) := by
    intro m n
    have hexp : normSq ((m : ℝ) • w₂ + (n : ℝ) • w₃) =
        (m : ℝ) ^ 2 * normSq w₂ + 2 * (m : ℝ) * (n : ℝ) * dot w₂ w₃ + (n : ℝ) ^ 2 * normSq w₃ := by
      rw [normSq_add, normSq_smul, normSq_smul, dot_smul_left, dot_smul_right]; ring
    rw [hexp]
    constructor
    · nlinarith [sq_nonneg ((m : ℝ) * normSq w₂ + (n : ℝ) * dot w₂ w₃)]
    · nlinarith [sq_nonneg ((n : ℝ) * normSq w₃ + (m : ℝ) * dot w₂ w₃)]
  let M : ℝ := normSq w₂
  let C : ℝ := max (normSq w₂ / D) (normSq w₃ / D)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let B : ℤ := ⌈Real.sqrt (C * M)⌉
  let S : Finset (ℤ × ℤ) := ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).erase (0, 0)
  have hmem_of_le : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      normSq ((m : ℝ) • w₂ + (n : ℝ) • w₃) ≤ M → (m, n) ∈ S := by
    intro m n hne hle
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨hne, ?_, ?_⟩
    · have h1 := (hmn_bd m n).2
      have h2 : (m : ℝ) ^ 2 ≤ (normSq w₃ / D) * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        nlinarith
      have h3 : (m : ℝ) ^ 2 ≤ C * M := le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hw2_pos.le)
      have h4 : |(m : ℝ)| ≤ (B : ℝ) := by
        have hsq : |(m : ℝ)| ^ 2 ≤ Real.sqrt (C * M) ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (by positivity)]; exact h3
        exact le_trans (by nlinarith [abs_nonneg (m : ℝ), Real.sqrt_nonneg (C * M)]) (Int.le_ceil _)
      have h5 := abs_le.mp h4
      exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    · have h1 := (hmn_bd m n).1
      have h2 : (n : ℝ) ^ 2 ≤ (normSq w₂ / D) * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        nlinarith
      have h3 : (n : ℝ) ^ 2 ≤ C * M := le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hw2_pos.le)
      have h4 : |(n : ℝ)| ≤ (B : ℝ) := by
        have hsq : |(n : ℝ)| ^ 2 ≤ Real.sqrt (C * M) ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (by positivity)]; exact h3
        exact le_trans (by nlinarith [abs_nonneg (n : ℝ), Real.sqrt_nonneg (C * M)]) (Int.le_ceil _)
      have h5 := abs_le.mp h4
      exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
  have h10_mem : (1, 0) ∈ S := hmem_of_le 1 0 (by decide) (by simp [M])
  obtain ⟨⟨m₀, n₀⟩, hmem, hmin⟩ :=
    S.exists_min_image (fun p : ℤ × ℤ => normSq ((p.1 : ℝ) • w₂ + (p.2 : ℝ) • w₃)) ⟨(1, 0), h10_mem⟩
  refine ⟨m₀, n₀, (Finset.mem_erase.mp hmem).1, fun m n hne => ?_⟩
  by_cases hle : normSq ((m : ℝ) • w₂ + (n : ℝ) • w₃) ≤ M
  · exact hmin (m, n) (hmem_of_le m n hne hle)
  · have h1 := hmin (1, 0) h10_mem
    simp only [Int.cast_one, one_smul, Int.cast_zero, zero_smul, add_zero] at h1
    linarith

/-- 2D circumradius covering bound for any reduced lattice triangle. -/
private lemma covering_2d_triangle {a h t x y : ℝ}
    (ha : 0 < a) (hh : 0 < h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hred : (1 - t ^ 2) * a ^ 2 ≤ h ^ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ((x + t * y) ^ 2 * a ^ 2 + y ^ 2 * h ^ 2 ≤ (1 / 2) * h ^ 2) ∨
    ((x + t * y - 1) ^ 2 * a ^ 2 + y ^ 2 * h ^ 2 ≤ (1 / 2) * h ^ 2) ∨
    ((x + t * y - t) ^ 2 * a ^ 2 + (1 - y) ^ 2 * h ^ 2 ≤ (1 / 2) * h ^ 2) := by
  set D0 := (x + t * y) ^ 2 * a ^ 2 + y ^ 2 * h ^ 2
  set D1 := (x + t * y - 1) ^ 2 * a ^ 2 + y ^ 2 * h ^ 2
  set D2 := (x + t * y - t) ^ 2 * a ^ 2 + (1 - y) ^ 2 * h ^ 2
  set Ox := a / 2
  set Oy := (h ^ 2 - t * (1 - t) * a ^ 2) / (2 * h)
  set Qx := (x + t * y) * a
  set Qy := y * h
  have hbary : (1 - x - y) * D0 + x * D1 + y * D2 + ((Qx - Ox) ^ 2 + (Qy - Oy) ^ 2) =
      Ox ^ 2 + Oy ^ 2 := by
    simp only [D0, D1, D2, Ox, Oy, Qx, Qy]
    field_simp <;> ring
  have hR2 : Ox ^ 2 + Oy ^ 2 ≤ (1 / 2) * h ^ 2 := by
    have hnum : 0 ≤ 2 * h ^ 4 - (a ^ 2 * h ^ 2 + (h ^ 2 - t * (1 - t) * a ^ 2) ^ 2) := by
      set δ := h ^ 2 - (1 - t ^ 2) * a ^ 2
      have hδ : 0 ≤ δ := by linarith
      have hdecomp : 2 * h ^ 4 - (a ^ 2 * h ^ 2 + (h ^ 2 - t * (1 - t) * a ^ 2) ^ 2) =
          δ ^ 2 + δ * a ^ 2 * ((1 - 2 * t) + 4 * t * (1 - t)) +
          a ^ 4 * (2 * t * (1 - t) * (1 - t - t ^ 2)) := by
        simp only [δ]; ring
      rw [hdecomp]
      have h1 : 0 ≤ (1 - 2 * t) + 4 * t * (1 - t) := by nlinarith
      have h2 : 0 ≤ 2 * t * (1 - t) * (1 - t - t ^ 2) := by nlinarith
      positivity
    have h4 : (Ox ^ 2 + Oy ^ 2) * (4 * h ^ 2) =
        a ^ 2 * h ^ 2 + (h ^ 2 - t * (1 - t) * a ^ 2) ^ 2 := by
      simp only [Ox, Oy]; field_simp <;> ring
    have hle : (Ox ^ 2 + Oy ^ 2) * (4 * h ^ 2) ≤ ((1 / 2) * h ^ 2) * (4 * h ^ 2) := by linarith
    exact le_of_mul_le_mul_right hle (by positivity)
  have havg : (1 - x - y) * D0 + x * D1 + y * D2 ≤ (1 / 2) * h ^ 2 := by
    nlinarith [sq_nonneg (Qx - Ox), sq_nonneg (Qy - Oy)]
  by_contra hbad
  push Not at hbad
  obtain ⟨h0, h1, h2⟩ := hbad
  have hm : (1 / 2) * h ^ 2 < min (min D0 D1) D2 := lt_min (lt_min h0 h1) h2
  have hle0 : min (min D0 D1) D2 ≤ D0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hle1 : min (min D0 D1) D2 ≤ D1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hle2 : min (min D0 D1) D2 ≤ D2 := min_le_right _ _
  have hw0 : 0 ≤ 1 - x - y := by linarith
  have ha0 := mul_le_mul_of_nonneg_left hle0 hw0
  have ha1 := mul_le_mul_of_nonneg_left hle1 hx
  have ha2 := mul_le_mul_of_nonneg_left hle2 hy
  linarith

/-- 3D Euclidean lattice transference: if `p` has distance `≥ 1` from `T(ℤ³)`,
there exists a nonzero dual integer vector `u` with `‖(Tᵀ)⁻¹ u‖² ≤ 11/12`. -/
private lemma transference_3d {T : Mat3} (hT : T.det ≠ 0) (p : Vec3)
    (hdist : ∀ z : Fin 3 → ℤ, 1 ≤ normSq (T.mulVec (castZ z) - p)) :
    ∃ (u : Fin 3 → ℤ) (w : Vec3), u ≠ 0 ∧ normSq w ≤ 11 / 12 ∧
      ∀ x : Vec3, pair u x = dot w (T.mulVec x) := by
  obtain ⟨z₁, hz₁_ne, hz₁_min⟩ := exists_shortest_3d hT
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  have hprim1 : ∀ g : ℤ, 0 < g → (∀ i : Fin 3, g ∣ z₁ i) → g = 1 := by
    intro g hg hdvd
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    let z' : Fin 3 → ℤ := fun i => z₁ i / g
    have hz1_eq : castZ z₁ = (g : ℝ) • castZ z' := by
      funext i
      simp only [castZ, z', Pi.smul_apply, smul_eq_mul]
      obtain ⟨k, hk⟩ := hdvd i
      have hdiv : z₁ i / g = k := by rw [hk, Int.mul_ediv_cancel_left k hg.ne']
      rw [hdiv, hk]
      push_cast
      ring
    have hz'_ne : z' ≠ 0 := by
      intro h0
      apply hz₁_ne
      funext i
      have hi : castZ z₁ i = 0 := by
        rw [hz1_eq, h0]; simp [castZ]
      exact Int.cast_eq_zero.mp hi
    have hle := hz₁_min z' hz'_ne
    have hmul : T.mulVec (castZ z₁) = (g : ℝ) • T.mulVec (castZ z') := by
      rw [hz1_eq, Matrix.mulVec_smul]
    rw [hmul, normSq_smul] at hle
    have hpos : 0 < normSq (T.mulVec (castZ z')) := by
      apply normSq_pos
      intro h0
      have : castZ z' = 0 := by
        calc
          castZ z' = (1 : Mat3).mulVec (castZ z') := (Matrix.one_mulVec _).symm
          _ = (T⁻¹ * T).mulVec (castZ z') := by rw [Matrix.nonsing_inv_mul _ hTu]
          _ = T⁻¹.mulVec (T.mulVec (castZ z')) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      apply hz'_ne
      funext i
      exact Int.cast_eq_zero.mp (congrFun this i)
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hg4 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨z₂', z₃', hdet'⟩ := extend_primitive_basis z₁ hprim1
  set b₁ : Vec3 := T.mulVec (castZ z₁)
  set b₂' : Vec3 := T.mulVec (castZ z₂')
  set b₃' : Vec3 := T.mulVec (castZ z₃')
  have hdet_b' : (colsMat b₁ b₂' b₃').det = T.det := by
    rw [← mul_colsMat, Matrix.det_mul, colsMat_det_castZ, hdet']
    simp
  have hb₁_pos : 0 < normSq b₁ := by
    apply normSq_pos
    intro h0
    apply hT
    rw [← hdet_b', h0, colsMat_det]
    simp
  let proj : Vec3 → Vec3 := fun x => x - (dot x b₁ / normSq b₁) • b₁
  have hproj_orth : ∀ x, dot b₁ (proj x) = 0 := by
    intro x
    simp only [proj]
    rw [dot_sub_right, dot_smul_right, dot_comm b₁ x, show dot b₁ b₁ = normSq b₁ from rfl]
    field_simp <;> ring
  have hproj_add : ∀ x y, proj (x + y) = proj x + proj y := by
    intro x y; funext i; simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dot_add_left]; ring
  have hproj_sub : ∀ x y, proj (x - y) = proj x - proj y := by
    intro x y; funext i; simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dot_sub_left]; ring
  have hproj_smul : ∀ (r : ℝ) (x : Vec3), proj (r • x) = r • proj x := by
    intro r x; funext i; simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dot_smul_left]; ring
  set w₂' : Vec3 := proj b₂'
  set w₃' : Vec3 := proj b₃'
  have hdet_w' : (colsMat b₁ w₂' w₃').det = T.det := by
    have h1 : w₂' = b₂' + (-(dot b₂' b₁ / normSq b₁)) • b₁ := by
      simp only [w₂', proj, neg_smul, sub_eq_add_neg]
    have h2 : w₃' = b₃' + (-(dot b₃' b₁ / normSq b₁)) • b₁ + (0 : ℝ) • w₂' := by
      simp only [w₃', proj, neg_smul, zero_smul, add_zero, sub_eq_add_neg]
    rw [h2, colsMat_det_add_col3, h1, colsMat_det_add_col2, hdet_b']
  have hD_pos : 0 < normSq w₂' * normSq w₃' - (dot w₂' w₃') ^ 2 := by
    have hw2'_orth : dot b₁ w₂' = 0 := hproj_orth b₂'
    have hw3'_orth : dot b₁ w₃' = 0 := hproj_orth b₃'
    have hg := gram_det_sq b₁ w₂' w₃'
    rw [hdet_w', hw2'_orth, hw3'_orth, dot_comm w₃' b₁, hw3'_orth] at hg
    have hT2 : 0 < T.det ^ 2 := sq_pos_of_ne_zero hT
    nlinarith
  obtain ⟨m₀, n₀, hmn_ne, hmn_min⟩ := exists_shortest_2d hD_pos
  have hgcd_mn : (Int.gcd m₀ n₀ : ℤ) = 1 := by
    set g : ℤ := (Int.gcd m₀ n₀ : ℤ)
    have hg_pos : 0 < g := by
      have hne : Int.gcd m₀ n₀ ≠ 0 := by
        intro h0
        have d1 : (0 : ℤ) ∣ m₀ := by simpa [h0] using Int.gcd_dvd_left m₀ n₀
        have d2 : (0 : ℤ) ∣ n₀ := by simpa [h0] using Int.gcd_dvd_right m₀ n₀
        exact hmn_ne (Prod.ext (zero_dvd_iff.mp d1) (zero_dvd_iff.mp d2))
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨m', hm'⟩ := Int.gcd_dvd_left m₀ n₀
    obtain ⟨n', hn'⟩ := Int.gcd_dvd_right m₀ n₀
    have hmn'_ne : (m', n') ≠ (0, 0) := by
      intro h0
      apply hmn_ne
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      exact Prod.ext (by rw [hm', mul_zero]) (by rw [hn', mul_zero])
    have hle := hmn_min m' n' hmn'_ne
    have hsc : (m₀ : ℝ) • w₂' + (n₀ : ℝ) • w₃' = (g : ℝ) • ((m' : ℝ) • w₂' + (n' : ℝ) • w₃') := by
      have hmR : (m₀ : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm'
      have hnR : (n₀ : ℝ) = (g : ℝ) * (n' : ℝ) := by exact_mod_cast hn'
      rw [hmR, hnR, smul_add, smul_smul, smul_smul]
    rw [hsc, normSq_smul] at hle
    have hpos : 0 < normSq ((m' : ℝ) • w₂' + (n' : ℝ) • w₃') := by
      have hexp : normSq ((m' : ℝ) • w₂' + (n' : ℝ) • w₃') =
          (m' : ℝ) ^ 2 * normSq w₂' + 2 * (m' : ℝ) * (n' : ℝ) * dot w₂' w₃' + (n' : ℝ) ^ 2 * normSq w₃' := by
        rw [normSq_add, normSq_smul, normSq_smul, dot_smul_left, dot_smul_right]; ring
      have hw2_pos : 0 < normSq w₂' := by
        have := normSq_nonneg w₂'; have := normSq_nonneg w₃'
        nlinarith [sq_nonneg (dot w₂' w₃')]
      have hsq : normSq w₂' * normSq ((m' : ℝ) • w₂' + (n' : ℝ) • w₃') =
          ((m' : ℝ) * normSq w₂' + (n' : ℝ) * dot w₂' w₃') ^ 2 +
          (normSq w₂' * normSq w₃' - (dot w₂' w₃') ^ 2) * (n' : ℝ) ^ 2 := by
        rw [hexp]; ring
      by_cases hn0 : n' = 0
      · have hm0 : m' ≠ 0 := fun h => hmn'_ne (Prod.ext h hn0)
        have hmR : (m' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
        rw [hn0, Int.cast_zero, zero_smul, add_zero, normSq_smul]
        exact mul_pos (sq_pos_of_ne_zero hmR) hw2_pos
      · have hnR : (n' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        have hpos_r : 0 < (normSq w₂' * normSq w₃' - (dot w₂' w₃') ^ 2) * (n' : ℝ) ^ 2 :=
          mul_pos hD_pos (sq_pos_of_ne_zero hnR)
        nlinarith [sq_nonneg ((m' : ℝ) * normSq w₂' + (n' : ℝ) * dot w₂' w₃')]
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hg4 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbez_mn : (1 : ℤ) = m₀ * Int.gcdA m₀ n₀ + n₀ * Int.gcdB m₀ n₀ := by
    rw [← hgcd_mn]; exact Int.gcd_eq_gcd_ab m₀ n₀
  set p₀ := Int.gcdA m₀ n₀
  set q₀ := Int.gcdB m₀ n₀
  let z₂ : Fin 3 → ℤ := fun i => m₀ * z₂' i + n₀ * z₃' i
  let z₃ : Fin 3 → ℤ := fun i => -q₀ * z₂' i + p₀ * z₃' i
  have hdet_z : detZ z₁ z₂ z₃ = 1 := by
    have hmul : detZ z₁ z₂ z₃ = (m₀ * p₀ + n₀ * q₀) * detZ z₁ z₂' z₃' := by
      simp only [detZ, z₂, z₃]; ring
    rw [hmul, hdet', mul_one]
    linarith
  set b₂ : Vec3 := T.mulVec (castZ z₂)
  set b₃ : Vec3 := T.mulVec (castZ z₃)
  have hb₂_eq : b₂ = (m₀ : ℝ) • b₂' + (n₀ : ℝ) • b₃' := by
    have hz : castZ z₂ = (m₀ : ℝ) • castZ z₂' + (n₀ : ℝ) • castZ z₃' := by
      funext i; simp only [castZ, z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [show b₂ = T.mulVec (castZ z₂) from rfl, hz, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hb₃_eq : b₃ = (-q₀ : ℝ) • b₂' + (p₀ : ℝ) • b₃' := by
    have hz : castZ z₃ = (-q₀ : ℝ) • castZ z₂' + (p₀ : ℝ) • castZ z₃' := by
      funext i; simp only [castZ, z₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [show b₃ = T.mulVec (castZ z₃) from rfl, hz, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  set μ₂₁ : ℝ := dot b₂ b₁ / normSq b₁
  set b₂s : Vec3 := proj b₂
  have hb₂s_eq : b₂s = (m₀ : ℝ) • w₂' + (n₀ : ℝ) • w₃' := by
    rw [show b₂s = proj b₂ from rfl, hb₂_eq, hproj_add, hproj_smul, hproj_smul]
  have hb₂s_def : b₂s = b₂ - μ₂₁ • b₁ := rfl
  have hb₂s_orth1 : dot b₁ b₂s = 0 := hproj_orth b₂
  have hdet_b : (colsMat b₁ b₂ b₃).det = T.det := by
    rw [← mul_colsMat, Matrix.det_mul, colsMat_det_castZ, hdet_z]; simp
  have hb₂s_pos : 0 < normSq b₂s := by
    apply normSq_pos
    intro h0
    apply hT
    have h1 : (colsMat b₁ b₂s b₃).det = (colsMat b₁ b₂ b₃).det := by
      have : b₂s = b₂ + (-μ₂₁) • b₁ := by simp only [b₂s, proj, μ₂₁, neg_smul, sub_eq_add_neg]
      rw [this, colsMat_det_add_col2]
    rw [← hdet_b, ← h1, h0, colsMat_det]
    simp
  set μ₃₂ : ℝ := dot (proj b₃) b₂s / normSq b₂s
  set b₃s : Vec3 := proj b₃ - μ₃₂ • b₂s
  have hb₃s_orth1 : dot b₁ b₃s = 0 := by
    rw [dot_sub_right, dot_smul_right, hproj_orth b₃, hb₂s_orth1]; ring
  have hb₃s_orth2 : dot b₂s b₃s = 0 := by
    rw [dot_sub_right, dot_smul_right, dot_comm b₂s (proj b₃), show dot b₂s b₂s = normSq b₂s from rfl]
    simp only [μ₃₂]
    rw [div_mul_cancel₀ _ hb₂s_pos.ne', sub_self]
  have hb₃s_pos : 0 < normSq b₃s := by
    apply normSq_pos
    intro h0
    apply hT
    have h1 : (colsMat b₁ b₂s b₃s).det = T.det := by
      have hA : b₃s = b₃ + (-(dot b₃ b₁ / normSq b₁)) • b₁ + (-μ₃₂) • b₂s := by
        simp only [b₃s, proj, neg_smul, sub_eq_add_neg]
      have hB : b₂s = b₂ + (-μ₂₁) • b₁ := by
        simp only [b₂s, proj, μ₂₁, neg_smul, sub_eq_add_neg]
      rw [hA, colsMat_det_add_col3, hB, colsMat_det_add_col2, hdet_b]
    rw [← h1, h0, colsMat_det]
    simp
  -- Reduction bound 2: (3/4) * normSq b₂s ≤ normSq b₃s
  have hred2 : (3 / 4 : ℝ) * normSq b₂s ≤ normSq b₃s := by
    set k₂ : ℤ := ⌊μ₃₂ + 1 / 2⌋
    have hk2_bd : |μ₃₂ - (k₂ : ℝ)| ≤ 1 / 2 := abs_sub_round_le μ₃₂
    have hmn2_ne : (-q₀ - k₂ * m₀, p₀ - k₂ * n₀) ≠ (0, 0) := by
      intro h0
      rcases Prod.mk.inj h0 with ⟨h1, h2⟩
      have hcalc : m₀ * p₀ + n₀ * q₀ = m₀ * (p₀ - k₂ * n₀) - n₀ * (-q₀ - k₂ * m₀) := by ring
      rw [h1, h2] at hcalc
      linarith
    have hmin2 := hmn_min (-q₀ - k₂ * m₀) (p₀ - k₂ * n₀) hmn2_ne
    have hvec2 : ((-q₀ - k₂ * m₀ : ℤ) : ℝ) • w₂' + ((p₀ - k₂ * n₀ : ℤ) : ℝ) • w₃' =
        b₃s + (μ₃₂ - (k₂ : ℝ)) • b₂s := by
      have hpb3 : proj b₃ = (-q₀ : ℝ) • w₂' + (p₀ : ℝ) • w₃' := by
        rw [hb₃_eq, hproj_add, hproj_smul, hproj_smul]
      rw [show b₃s = proj b₃ - μ₃₂ • b₂s from rfl, hpb3, hb₂s_eq]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [← hb₂s_eq, hvec2, normSq_add, normSq_smul, dot_smul_right, dot_comm b₃s b₂s, hb₃s_orth2] at hmin2
    have hsq2 : (μ₃₂ - (k₂ : ℝ)) ^ 2 ≤ 1 / 4 := by
      have := mul_le_mul hk2_bd hk2_bd (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at this
      linarith
    nlinarith
  -- Size-reduce b₂ against b₁ and orient so 0 ≤ t ≤ 1/2
  set k₁ : ℤ := ⌊μ₂₁ + 1 / 2⌋
  have hk1_bd : |μ₂₁ - (k₁ : ℝ)| ≤ 1 / 2 := abs_sub_round_le μ₂₁
  set t' : ℝ := μ₂₁ - (k₁ : ℝ)
  set sg : ℤ := if 0 ≤ t' then 1 else -1
  have hsg2 : (sg : ℝ) ^ 2 = 1 := by by_cases ht : 0 ≤ t' <;> simp [sg, ht]
  set t : ℝ := (sg : ℝ) * t'
  have ht0 : 0 ≤ t := by
    by_cases ht : 0 ≤ t'
    · simp [t, sg, ht]
    · push Not at ht; simp [t, sg, not_le.mpr ht]; linarith
  have ht1 : t ≤ 1 / 2 := by
    have : |t| = |t'| := by
      by_cases ht : 0 ≤ t' <;> simp [t, sg, ht]
    rw [← abs_of_nonneg ht0, this]
    exact hk1_bd
  let z₁' : Fin 3 → ℤ := fun i => sg * z₁ i
  let z₂r : Fin 3 → ℤ := fun i => z₂ i - k₁ * z₁ i
  set b₁' : Vec3 := T.mulVec (castZ z₁')
  set b₂r : Vec3 := T.mulVec (castZ z₂r)
  have hb₁'_eq : b₁' = (sg : ℝ) • b₁ := by
    have hz : castZ z₁' = (sg : ℝ) • castZ z₁ := by
      funext i; simp only [castZ, z₁', Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [show b₁' = T.mulVec (castZ z₁') from rfl, hz, Matrix.mulVec_smul]
  have hb₂r_eq : b₂r = t • b₁' + b₂s := by
    have hz : castZ z₂r = castZ z₂ - (k₁ : ℝ) • castZ z₁ := by
      funext i; simp only [castZ, z₂r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hmul : b₂r = b₂ - (k₁ : ℝ) • b₁ := by
      rw [show b₂r = T.mulVec (castZ z₂r) from rfl, hz, sub_eq_add_neg, Matrix.mulVec_add,
        ← neg_smul, Matrix.mulVec_smul, neg_smul, ← sub_eq_add_neg]
    rw [hmul, hb₁'_eq, smul_smul, show t * (sg : ℝ) = t' by
      simp only [t]; rw [mul_right_comm, ← sq, hsg2, one_mul]]
    funext i
    simp only [b₂s, proj, μ₂₁, t', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb₁'_norm : normSq b₁' = normSq b₁ := by rw [hb₁'_eq, normSq_smul, hsg2, one_mul]
  have hb₁'_orth2 : dot b₁' b₂s = 0 := by rw [hb₁'_eq, dot_smul_left, hb₂s_orth1, mul_zero]
  have hb₁'_orth3 : dot b₁' b₃s = 0 := by rw [hb₁'_eq, dot_smul_left, hb₃s_orth1, mul_zero]
  have hred1 : (1 - t ^ 2) * normSq b₁' ≤ normSq b₂s := by
    have hz2r_ne : z₂r ≠ 0 := by
      intro h0
      have hdet0 : detZ z₁ z₂r z₃ = 0 := by rw [h0]; simp [detZ]
      have hdet_same : detZ z₁ z₂r z₃ = detZ z₁ z₂ z₃ := by simp only [detZ, z₂r]; ring
      rw [hdet_same, hdet_z] at hdet0
      omega
    have hle := hz₁_min z₂r hz2r_ne
    rw [show T.mulVec (castZ z₂r) = b₂r from rfl, hb₂r_eq, normSq_add, normSq_smul,
      dot_smul_left, hb₁'_orth2, ← hb₁'_norm] at hle
    linarith
  -- Find a lattice point z within squared distance (11/12) * normSq b₃s of p
  set γ₃ : ℝ := dot p b₃s / normSq b₃s
  set c₃ : ℤ := ⌊γ₃ + 1 / 2⌋
  have hc3_bd : |γ₃ - (c₃ : ℝ)| ≤ 1 / 2 := abs_sub_round_le γ₃
  have hdb3 : dot b₃ b₃s = normSq b₃s := by
    have h1 : b₃ = (dot b₃ b₁ / normSq b₁) • b₁ + μ₃₂ • b₂s + b₃s := by
      funext i; simp only [b₃s, proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    conv_lhs => rw [h1]
    rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, hb₃s_orth1, hb₃s_orth2]
    simp [normSq]
  set q : Vec3 := (p - (c₃ : ℝ) • b₃) - (γ₃ - (c₃ : ℝ)) • b₃s
  have hq_orth3 : dot q b₃s = 0 := by
    simp only [q]
    rw [dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left, hdb3,
      show dot b₃s b₃s = normSq b₃s from rfl]
    simp only [γ₃]
    field_simp <;> ring
  set β : ℝ := dot q b₂s / normSq b₂s
  set α : ℝ := dot (q - β • b₂r) b₁' / normSq b₁'
  have hq_decomp : q = α • b₁' + β • b₂r := by
    have h0 : q - (α • b₁' + β • b₂r) = 0 := by
      apply orth_eq_zero (hb₁'_norm.symm ▸ hb₁_pos) hb₂s_pos hb₃s_pos hb₁'_orth2 hb₁'_orth3 hb₃s_orth2
      · rw [dot_sub_left q, dot_add_left, dot_smul_left, dot_smul_left,
          show dot b₁' b₁' = normSq b₁' from rfl]
        have hα : α * normSq b₁' = dot (q - β • b₂r) b₁' :=
          div_mul_cancel₀ _ (hb₁'_norm.symm ▸ hb₁_pos).ne'
        rw [hα, dot_sub_left q, dot_smul_left]
        ring
      · rw [dot_sub_left q, dot_add_left, dot_smul_left, dot_smul_left, hb₁'_orth2, hb₂r_eq,
          dot_add_left, dot_smul_left, hb₁'_orth2, show dot b₂s b₂s = normSq b₂s from rfl]
        simp only [mul_zero, zero_add]
        have hβ : β * normSq b₂s = dot q b₂s := div_mul_cancel₀ _ hb₂s_pos.ne'
        rw [hβ]
        ring
      · rw [dot_sub_left, dot_add_left, dot_smul_left, dot_smul_left, hq_orth3, hb₁'_orth3,
          hb₂r_eq, dot_add_left, dot_smul_left, hb₁'_orth3, hb₃s_orth2]
        ring
    exact sub_eq_zero.mp h0
  set m₁ : ℤ := ⌊α⌋
  set m₂ : ℤ := ⌊β⌋
  set x : ℝ := α - (m₁ : ℝ)
  set y : ℝ := β - (m₂ : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le α)
  have hx1 : x < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one α)
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le β)
  have hy1 : y < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one β)
  set a_len : ℝ := Real.sqrt (normSq b₁')
  set h_len : ℝ := Real.sqrt (normSq b₂s)
  have ha_pos : 0 < a_len := Real.sqrt_pos.mpr (hb₁'_norm.symm ▸ hb₁_pos)
  have hh_pos : 0 < h_len := Real.sqrt_pos.mpr hb₂s_pos
  have ha2 : a_len ^ 2 = normSq b₁' := Real.sq_sqrt (normSq_nonneg _)
  have hh2 : h_len ^ 2 = normSq b₂s := Real.sq_sqrt (normSq_nonneg _)
  have h2d_near : ∃ d₁ d₂ : ℤ,
      normSq ((x - (d₁ : ℝ)) • b₁' + (y - (d₂ : ℝ)) • b₂r) ≤ (1 / 2) * normSq b₂s := by
    have hnorm_formula : ∀ u v : ℝ,
        normSq (u • b₁' + v • b₂r) = (u + t * v) ^ 2 * a_len ^ 2 + v ^ 2 * h_len ^ 2 := by
      intro u v
      have : u • b₁' + v • b₂r = (u + t * v) • b₁' + v • b₂s := by
        rw [hb₂r_eq]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, normSq_add, normSq_smul, normSq_smul, dot_smul_left, dot_smul_right,
        hb₁'_orth2, ha2, hh2]
      ring
    by_cases hxy : x + y ≤ 1
    · rcases covering_2d_triangle ha_pos hh_pos ht0 ht1 (by rw [ha2, hh2]; exact hred1)
        hx0 hy0 hxy with h | h | h
      · exact ⟨0, 0, by rw [hnorm_formula, ← hh2]; simpa using h⟩
      · refine ⟨1, 0, ?_⟩
        rw [hnorm_formula, ← hh2]
        have e1 : (x - (1 : ℤ) + t * (y - (0 : ℤ))) ^ 2 = (x + t * y - 1) ^ 2 := by
          push_cast; ring
        have e2 : (y - (0 : ℤ)) ^ 2 = y ^ 2 := by push_cast; ring
        rw [e1, e2]; exact h
      · refine ⟨0, 1, ?_⟩
        rw [hnorm_formula, ← hh2]
        have heq1 : (x - (0 : ℤ) + t * (y - (1 : ℤ))) ^ 2 = (x + t * y - t) ^ 2 := by
          push_cast; ring
        have heq2 : (y - (1 : ℤ)) ^ 2 = (1 - y) ^ 2 := by push_cast; ring
        rw [heq1, heq2]; exact h
    · push Not at hxy
      rcases covering_2d_triangle ha_pos hh_pos ht0 ht1 (by rw [ha2, hh2]; exact hred1)
        (by linarith : 0 ≤ 1 - x) (by linarith : 0 ≤ 1 - y) (by linarith : (1 - x) + (1 - y) ≤ 1) with h | h | h
      · refine ⟨1, 1, ?_⟩
        rw [hnorm_formula, ← hh2]
        have e1 : (x - (1 : ℤ) + t * (y - (1 : ℤ))) ^ 2 = (1 - x + t * (1 - y)) ^ 2 := by push_cast; ring
        have e2 : (y - (1 : ℤ)) ^ 2 = (1 - y) ^ 2 := by push_cast; ring
        rw [e1, e2]; exact h
      · refine ⟨0, 1, ?_⟩
        rw [hnorm_formula, ← hh2]
        have e1 : (x - (0 : ℤ) + t * (y - (1 : ℤ))) ^ 2 = (1 - x + t * (1 - y) - 1) ^ 2 := by push_cast; ring
        have e2 : (y - (1 : ℤ)) ^ 2 = (1 - y) ^ 2 := by push_cast; ring
        rw [e1, e2]; exact h
      · refine ⟨1, 0, ?_⟩
        rw [hnorm_formula, ← hh2]
        have e1 : (x - (1 : ℤ) + t * (y - (0 : ℤ))) ^ 2 = (1 - x + t * (1 - y) - t) ^ 2 := by push_cast; ring
        have e2 : (y - (0 : ℤ)) ^ 2 = (1 - (1 - y)) ^ 2 := by push_cast; ring
        rw [e1, e2]; exact h
  obtain ⟨d₁, d₂, hd12⟩ := h2d_near
  let z_near : Fin 3 → ℤ := fun i => (m₁ + d₁) * z₁' i + (m₂ + d₂) * z₂r i + c₃ * z₃ i
  have hTz : T.mulVec (castZ z_near) =
      ((m₁ + d₁ : ℤ) : ℝ) • b₁' + ((m₂ + d₂ : ℤ) : ℝ) • b₂r + (c₃ : ℝ) • b₃ := by
    have hz : castZ z_near =
        ((m₁ + d₁ : ℤ) : ℝ) • castZ z₁' + ((m₂ + d₂ : ℤ) : ℝ) • castZ z₂r + (c₃ : ℝ) • castZ z₃ := by
      funext i; simp only [castZ, z_near, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hz, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hdiff : p - T.mulVec (castZ z_near) =
      ((x - (d₁ : ℝ)) • b₁' + (y - (d₂ : ℝ)) • b₂r) + (γ₃ - (c₃ : ℝ)) • b₃s := by
    have hp_eq : p = q + (c₃ : ℝ) • b₃ + (γ₃ - (c₃ : ℝ)) • b₃s := by
      funext i; simp only [q, Pi.add_apply, Pi.sub_apply]; ring
    rw [hp_eq, hq_decomp, hTz]
    funext i
    simp only [x, y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hdiff_orth : dot ((x - (d₁ : ℝ)) • b₁' + (y - (d₂ : ℝ)) • b₂r) b₃s = 0 := by
    rw [dot_add_left, dot_smul_left, dot_smul_left, hb₁'_orth3, hb₂r_eq,
      dot_add_left, dot_smul_left, hb₁'_orth3, hb₃s_orth2]
    ring
  have hdist_le : normSq (T.mulVec (castZ z_near) - p) ≤ (11 / 12 : ℝ) * normSq b₃s := by
    have hneg : normSq (T.mulVec (castZ z_near) - p) = normSq (p - T.mulVec (castZ z_near)) := by
      simp only [normSq_eq, Pi.sub_apply]; ring
    rw [hneg, hdiff, normSq_add, normSq_smul, dot_smul_right, hdiff_orth, mul_zero, mul_zero, add_zero]
    have hc3_sq : (γ₃ - (c₃ : ℝ)) ^ 2 ≤ 1 / 4 := by
      have := mul_le_mul hc3_bd hc3_bd (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at this; linarith
    nlinarith
  have h1_le : (1 : ℝ) ≤ (11 / 12 : ℝ) * normSq b₃s := le_trans (hdist z_near) hdist_le
  -- Construct dual integer vector u = z₁ × z₂ and w = (normSq b₃s)⁻¹ • b₃s
  let u : Fin 3 → ℤ := crossZ z₁ z₂
  let w : Vec3 := (normSq b₃s)⁻¹ • b₃s
  have hu_dot1 : dot (castZ u) (castZ z₁) = 0 := by
    simp only [dot_eq, castZ, u, crossZ, mk3]; push_cast; ring
  have hu_dot2 : dot (castZ u) (castZ z₂) = 0 := by
    simp only [dot_eq, castZ, u, crossZ, mk3]; push_cast; ring
  have hu_dot3 : dot (castZ u) (castZ z₃) = 1 := by
    have h1 : dot (castZ u) (castZ z₃) = (detZ z₁ z₂ z₃ : ℝ) := by
      simp only [dot_eq, castZ, u, crossZ, mk3, detZ]; push_cast; ring
    rw [h1, hdet_z, Int.cast_one]
  have hu_ne : u ≠ 0 := by
    intro h0
    have : dot (castZ u) (castZ z₃) = 0 := by rw [h0]; simp [dot_eq, castZ]
    linarith
  have hw_norm : normSq w ≤ 11 / 12 := by
    rw [show w = (normSq b₃s)⁻¹ • b₃s from rfl, normSq_smul]
    have hne : normSq b₃s ≠ 0 := hb₃s_pos.ne'
    have hsimp : (normSq b₃s)⁻¹ ^ 2 * normSq b₃s = (normSq b₃s)⁻¹ := by field_simp <;> ring
    rw [hsimp, inv_le_iff_one_le_mul₀ hb₃s_pos]
    linarith
  have hw_pair : ∀ x : Vec3, pair u x = dot w (T.mulVec x) := by
    intro x
    have hpx : pair u x = dot (castZ u) x := by
      simp only [pair, dot, castZ]
    rw [hpx]
    have hwb1 : dot w (T.mulVec (castZ z₁)) = 0 := by
      change dot w b₁ = 0
      rw [show w = (normSq b₃s)⁻¹ • b₃s from rfl, dot_smul_left, dot_comm b₃s b₁, hb₃s_orth1, mul_zero]
    have hwb2 : dot w (T.mulVec (castZ z₂)) = 0 := by
      change dot w b₂ = 0
      have hb2_sp : b₂ = μ₂₁ • b₁ + b₂s := by
        funext i; simp only [b₂s, proj, μ₂₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hb2_sp, dot_add_right, dot_smul_right, show dot w b₁ = 0 from hwb1,
        show w = (normSq b₃s)⁻¹ • b₃s from rfl, dot_smul_left, dot_comm b₃s b₂s, hb₃s_orth2]
      ring
    have hwb3 : dot w (T.mulVec (castZ z₃)) = 1 := by
      change dot w b₃ = 1
      rw [show w = (normSq b₃s)⁻¹ • b₃s from rfl, dot_smul_left, dot_comm b₃s b₃, hdb3,
        inv_mul_cancel₀ hb₃s_pos.ne']
    conv_lhs => rw [cramer_decomp z₁ z₂ z₃ hdet_z x]
    conv_rhs => rw [cramer_decomp z₁ z₂ z₃ hdet_z x]
    rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right,
      hu_dot1, hu_dot2, hu_dot3]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right,
      dot_smul_right, hwb1, hwb2, hwb3]
  exact ⟨u, w, hu_ne, hw_norm, hw_pair⟩

lemma main_proof : OMA.R_flatness_constant_dimension_three_R3.H1 := by
  intro K hcomp hconv hint hhol _ hcs
  obtain ⟨p, hp_int, _⟩ := hint
  obtain ⟨c, hsymK⟩ := hcs
  let B : Set Vec3 := {y | y + c ∈ K}
  have hB_sym : ∀ y ∈ B, -y ∈ B := by
    intro y hy
    have h1 : (2 : ℝ) • c - (y + c) ∈ K := (hsymK (y + c)).mp hy
    have heq : -y + c = (2 : ℝ) • c - (y + c) := by
      funext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    change -y + c ∈ K
    rwa [heq]
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) + c ∈ K
    have heq : (a • x + b • y) + c = a • (x + c) + b • (y + c) := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination c i * hab.symm
    rw [heq]
    exact hconv hx hy ha hb hab
  have hB_comp : IsCompact B := by
    have heq : B = (fun x : Vec3 => x - c) '' K := by
      ext y
      simp only [B, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hy; exact ⟨y + c, hy, by funext i; simp⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [heq]
    exact hcomp.image (continuous_id.sub continuous_const)
  have hB_ball : ∃ δ : ℝ, 0 < δ ∧ ∀ y : Vec3, normSq y ≤ δ ^ 2 → y ∈ B := by
    obtain ⟨U, hUK, hUopen, hpU⟩ := mem_interior.mp hp_int
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUopen p hpU
    refine ⟨r / 2, by linarith, fun y hy => ?_⟩
    have hcoord : ∀ i : Fin 3, |y i| < r := by
      intro i
      have hsq : y i ^ 2 ≤ (r / 2) ^ 2 := (sq_le_normSq y i).trans hy
      have habs : |y i| ≤ r / 2 := by
        have : |y i| ^ 2 ≤ (r / 2) ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (y i)]
      linarith
    have hpy1 : p + y ∈ K := by
      apply hUK
      apply hr_sub
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro i
      rw [Pi.add_apply, Real.dist_eq, show p i + y i - p i = y i by ring]
      exact hcoord i
    have hpy2 : p - y ∈ K := by
      apply hUK
      apply hr_sub
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro i
      rw [Pi.sub_apply, Real.dist_eq, show p i - y i - p i = -y i by ring, abs_neg]
      exact hcoord i
    have hpy2' : (2 : ℝ) • c - (p - y) ∈ K := (hsymK (p - y)).mp hpy2
    have hmid : y + c = (1 / 2 : ℝ) • (p + y) + (1 / 2 : ℝ) • ((2 : ℝ) • c - (p - y)) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    change y + c ∈ K
    rw [hmid]
    exact hconv hpy1 hpy2' (by norm_num) (by norm_num) (by norm_num)
  have hB_hol : ∀ z : Fin 3 → ℤ, castZ z - c ∉ interior B := by
    intro z hz
    obtain ⟨U, hUB, hUopen, hzU⟩ := mem_interior.mp hz
    have hVopen : IsOpen ((fun x : Vec3 => x - c) ⁻¹' U) :=
      hUopen.preimage (continuous_id.sub continuous_const)
    have hVK : (fun x : Vec3 => x - c) ⁻¹' U ⊆ K := by
      intro x hx
      have h1 : x - c ∈ B := hUB hx
      change (x - c) + c ∈ K at h1
      simpa using h1
    exact hhol z (interior_maximal hVK hVopen hzU)
  obtain ⟨A, hAdet, hAin, hAout⟩ := john_ellipsoid hB_comp hB_conv hB_sym hB_ball
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  set T : Mat3 := A⁻¹
  have hTdet : T.det ≠ 0 := by
    intro h0
    have h1 : (T * A).det = 1 := by rw [Matrix.nonsing_inv_mul _ hAu, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  have hopen_sub : {y : Vec3 | normSq (T.mulVec y) < 1} ⊆ interior B := by
    apply interior_maximal
    · intro y hy
      have h1 : A.mulVec (T.mulVec y) ∈ B := hAin (T.mulVec y) (le_of_lt hy)
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAu, Matrix.one_mulVec] at h1
    · exact isOpen_lt (continuous_normSq.comp (continuous_mulVec_const T)) continuous_const
  have hdist : ∀ z : Fin 3 → ℤ, 1 ≤ normSq (T.mulVec (castZ z) - T.mulVec c) := by
    intro z
    by_contra hlt
    push Not at hlt
    have heq : T.mulVec (castZ z - c) = T.mulVec (castZ z) - T.mulVec c := by
      rw [sub_eq_add_neg, Matrix.mulVec_add, show -c = (-1 : ℝ) • c by simp,
        Matrix.mulVec_smul, neg_one_smul, ← sub_eq_add_neg]
    have hmem : castZ z - c ∈ {y : Vec3 | normSq (T.mulVec y) < 1} := by
      change normSq (T.mulVec (castZ z - c)) < 1
      rwa [heq]
    exact hB_hol z (hopen_sub hmem)
  obtain ⟨u, w, hu_ne, hw_norm, hw_pair⟩ := transference_3d hTdet (T.mulVec c) hdist
  refine ⟨u, hu_ne, ?_⟩
  have hbound_B : ∀ y ∈ B, |pair u y| ≤ Real.sqrt 11 / 2 := by
    intro y hy
    have hcs : (pair u y) ^ 2 ≤ 11 / 4 := by
      rw [hw_pair y]
      have h1 := cauchy_schwarz w (T.mulVec y)
      have h2 : normSq (T.mulVec y) ≤ 3 := hAout y hy
      have h3 : 0 ≤ normSq (T.mulVec y) := normSq_nonneg _
      nlinarith
    have hsq : |pair u y| ^ 2 ≤ (Real.sqrt 11 / 2) ^ 2 := by
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
      linarith
    have hrhs : 0 ≤ Real.sqrt 11 / 2 := by positivity
    nlinarith [abs_nonneg (pair u y)]
  have hc_mem : c ∈ K := by
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hB_ball
    have h0B : (0 : Vec3) ∈ B := hδ_ball 0 (by simp [normSq_eq]; positivity)
    simpa [B] using h0B
  have hne_img : (pair u '' K).Nonempty := ⟨pair u c, c, hc_mem, rfl⟩
  have hsup : sSup (pair u '' K) ≤ pair u c + Real.sqrt 11 / 2 := by
    refine csSup_le hne_img ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxB : x - c ∈ B := by change (x - c) + c ∈ K; simpa using hx
    have hsub : pair u (x - c) = pair u x - pair u c := by
      simp only [pair, Pi.sub_apply, Fin.sum_univ_three]; ring
    have habs := hbound_B (x - c) hxB
    rw [hsub] at habs
    linarith [(abs_le.mp habs).2]
  have hinf : pair u c - Real.sqrt 11 / 2 ≤ sInf (pair u '' K) := by
    refine le_csInf hne_img ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxB : x - c ∈ B := by change (x - c) + c ∈ K; simpa using hx
    have hsub : pair u (x - c) = pair u x - pair u c := by
      simp only [pair, Pi.sub_apply, Fin.sum_univ_three]; ring
    have habs := hbound_B (x - c) hxB
    rw [hsub] at habs
    linarith [(abs_le.mp habs).1]
  have hwidth_le : width K u ≤ Real.sqrt 11 := by
    unfold width
    linarith
  have hsqrt11 : Real.sqrt 11 ≤ 2 + Real.sqrt 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h11 : (Real.sqrt 11) ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have h2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h11_nn : 0 ≤ Real.sqrt 11 := Real.sqrt_nonneg 11
    have h42 : 5 < 4 * Real.sqrt 2 := by nlinarith
    have hsq : (Real.sqrt 11) ^ 2 ≤ (2 + Real.sqrt 2) ^ 2 := by nlinarith
    nlinarith
  exact le_trans hwidth_le hsqrt11

end OMA_Flatness3_Sym

theorem OMA.solution : OMA.R_flatness_constant_dimension_three_R3.H1 :=
  OMA_Flatness3_Sym.main_proof

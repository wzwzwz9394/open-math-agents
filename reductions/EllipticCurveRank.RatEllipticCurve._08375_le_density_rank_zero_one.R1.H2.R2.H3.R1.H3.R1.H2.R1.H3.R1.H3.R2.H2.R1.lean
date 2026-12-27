import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix
open scoped BigOperators Classical
noncomputable section


private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev M := Matrix F F K

private def elementary (i j : F) (c : ℚ) : Matrix F F ℚ :=
  single i j c - single j i c

private def model (E : RatEllipticCurve) : F → M :=
  let e := elementary
  let v : F → Matrix F F ℚ :=
    ![e 0 2 1 + e 2 4 (-E.A) + e 3 4 E.B, e 0 3 1 + e 1 2 1,
      e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  fun i => (v i).map (Rat.castHom K)

private def pencil (E : RatEllipticCurve) (x : F → K) : M :=
  ∑ j, x j • model E j

private noncomputable def embed (E : RatEllipticCurve) :
    (E.toWeierstrass.baseChange K).Point → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def pfaffians (A : M) : F → K :=
  ![A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3,
    -(A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3),
    A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3,
    -(A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2),
    A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2]

private def translates (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point)
    (L : GL F K) : Prop :=
  ∀ P, ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* L.val = c • embed E (P + T)

private def intertwines (E : RatEllipticCurve) (L C : GL F K) : Prop :=
  ∀ x : F → K, pfaffians (pencil E (x ᵥ* L.val)) = C.val *ᵥ pfaffians (pencil E x)

private def congruence (E : RatEllipticCurve) (L C : GL F K) (r : K) : Prop :=
  ∀ x : F → K, C.valᵀ * pencil E (x ᵥ* L.val) * C.val = r • pencil E x

-- Translation acts on the five embedding coordinates and on the five defining quadrics.
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point),
    (5 : ℤ) • T = 0 → ∃ L C : GL F K, translates E T L ∧ intertwines E L C

-- The linear skew matrix of syzygies is unique up to scale after a change of basis.
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (L C : GL F K), intertwines E L C →
    ∃ r : K, congruence E L C r

section
set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma conjugate_pencil {E : RatEllipticCurve} {L C : GL F K} {r t : K}
    (hr : congruence E L C r) (ht : t ^ 2 = r) (x : F → K) :
    (t • (C⁻¹).valᵀ) * pencil E x * (t • (C⁻¹).valᵀ)ᵀ = pencil E (x ᵥ* L.val) := by
  have hC : C.val * (C⁻¹).val = 1 := by
    change (C * C⁻¹).val = 1
    rw [mul_inv_cancel]
    rfl
  have hCt : (C⁻¹).valᵀ * C.valᵀ = 1 := by
    rw [← transpose_mul, hC, transpose_one]
  have h := congrArg (fun m : M => (C⁻¹).valᵀ * m * (C⁻¹).val) (hr x)
  simp only [← Matrix.mul_assoc, hCt, one_mul] at h
  rw [Matrix.mul_assoc _ C.val, hC, mul_one] at h
  rw [h]
  simp only [transpose_smul, transpose_transpose, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← pow_two, ht]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma act_eq_of_conjugate {E : RatEllipticCurve} {L : GL F K} {B : M}
    (h : ∀ x : F → K, B * pencil E x * Bᵀ = pencil E (x ᵥ* L.val)) :
    (fun i => ∑ j, (L⁻¹).val i j • (B * model E j * Bᵀ)) = model E := by
  funext i
  let x : F → K := fun j => (L⁻¹).val i j
  have hx : x ᵥ* L.val = (1 : M) i := by
    change ((L⁻¹).val * L.val) i = _
    change (L⁻¹ * L).val i = _
    rw [inv_mul_cancel]
    rfl
  have hh := h x
  rw [hx] at hh
  simpa [pencil, x, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.one_apply, Finset.sum_ite_eq', eq_comm] using hh

private abbrev G := GL F K × GL F K

private def lifts (E : RatEllipticCurve) (g : G) : Prop :=
  ∀ x : F → K, g.2.val * pencil E x * g.2.valᵀ = pencil E (x ᵥ* (g.1⁻¹).val)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma gl_mul_inv_val (A : GL F K) : A.val * (A⁻¹).val = 1 := by
  change (A * A⁻¹).val = _
  rw [mul_inv_cancel]
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma gl_inv_mul_val (A : GL F K) : (A⁻¹).val * A.val = 1 := by
  change (A⁻¹ * A).val = _
  rw [inv_mul_cancel]
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma lifts_mul {E : RatEllipticCurve} {g h : G}
    (hg : lifts E g) (hh : lifts E h) : lifts E (g * h) := by
  intro x
  change (g.2.val * h.2.val) * pencil E x * (g.2.val * h.2.val)ᵀ =
    pencil E (x ᵥ* ((g.1 * h.1)⁻¹).val)
  rw [_root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, transpose_mul]
  calc
    _ = g.2.val * (h.2.val * pencil E x * h.2.valᵀ) * g.2.valᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hh, hg]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma lifts_inv {E : RatEllipticCurve} {g : G} (hg : lifts E g) : lifts E g⁻¹ := by
  intro x
  have h := hg (x ᵥ* g.1.val)
  rw [vecMul_vecMul, gl_mul_inv_val, vecMul_one] at h
  change (g.2⁻¹).val * pencil E x * (g.2⁻¹).valᵀ =
    pencil E (x ᵥ* ((g.1⁻¹)⁻¹).val)
  rw [inv_inv, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gl_inv_mul_val, one_mul,
    Matrix.mul_assoc, ← transpose_mul, gl_inv_mul_val, transpose_one, mul_one]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma lift_of_congruence {E : RatEllipticCurve} {L C : GL F K} {r : K}
    (hr : congruence E L C r) : ∃ B : GL F K, lifts E (L⁻¹, B) := by
  have hr0 : r ≠ 0 := by
    intro he
    let u : F → K := Pi.single (1 : F) 1
    have hu : pencil E u 0 3 = 1 := by
      have hp : pencil E u = model E 1 := by
        simp [pencil, u, Pi.single_apply, Finset.sum_ite_eq']
      rw [hp]
      norm_num [model, elementary, Matrix.single, Fin.ext_iff]
    have h := hr (u ᵥ* (L⁻¹).val)
    rw [vecMul_vecMul, gl_inv_mul_val, vecMul_one, he, zero_smul] at h
    have hzero := congrArg (fun m : M => (C⁻¹).valᵀ * m * (C⁻¹).val) h
    have hCt : (C⁻¹).valᵀ * C.valᵀ = 1 := by
      rw [← transpose_mul, gl_mul_inv_val, transpose_one]
    simp only [← Matrix.mul_assoc, hCt, one_mul, Matrix.mul_zero, Matrix.zero_mul] at hzero
    rw [Matrix.mul_assoc _ C.val, gl_mul_inv_val, mul_one] at hzero
    rw [hzero, Matrix.zero_apply] at hu
    exact zero_ne_one hu
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq r zero_lt_two
  have ht0 : t ≠ 0 := by
    intro he
    exact hr0 (by simpa [he] using ht.symm)
  let B : M := t • (C⁻¹).valᵀ
  have hB0 : B.det ≠ 0 := by
    change (t • (C⁻¹).valᵀ).det ≠ 0
    rw [Matrix.det_smul, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ ht0) (GeneralLinearGroup.det_ne_zero (C⁻¹))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero B hB0, fun x => ?_⟩
  change B * pencil E x * Bᵀ = pencil E (x ᵥ* ((L⁻¹)⁻¹).val)
  rw [inv_inv]
  exact conjugate_pencil hr ht x

private def projects (E : RatEllipticCurve) (g : G)
    (f : (E.toWeierstrass.baseChange K).Point → (E.toWeierstrass.baseChange K).Point) : Prop :=
  ∀ P, ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* (g.1⁻¹).val = c • embed E (f P)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma projects_mul {E : RatEllipticCurve} {g h : G} {f k}
    (hg : projects E g f) (hh : projects E h k) :
    projects E (g * h) (fun P => f (k P)) := by
  intro P
  obtain ⟨c, hc, hec⟩ := hh P
  obtain ⟨d, hd, hed⟩ := hg (k P)
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  change embed E P ᵥ* ((g.1 * h.1)⁻¹).val = _
  rw [_root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, hec, smul_vecMul, hed, smul_smul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma projects_inv {E : RatEllipticCurve} {g : G} {f k}
    (hg : projects E g f) (hf : ∀ P, f (k P) = P) : projects E g⁻¹ k := by
  intro P
  obtain ⟨c, hc, he⟩ := hg (k P)
  rw [hf P] at he
  have hh := congrArg (fun x : F → K => x ᵥ* g.1.val) he
  rw [vecMul_vecMul, gl_inv_mul_val, vecMul_one, smul_vecMul] at hh
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  change embed E P ᵥ* ((g.1⁻¹)⁻¹).val = _
  rw [inv_inv, hh, smul_smul, inv_mul_cancel₀ hc, one_smul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma inversion (E : RatEllipticCurve) (h2 : H2) :
    ∃ j : G, lifts E j ∧ projects E j (fun P => -P) := by
  let d : F → K := ![1, 1, -1, 1, -1]
  let e : F → K := ![1, 1, -1, -1, 1]
  have hd : (diagonal d).det ≠ 0 := by
    norm_num [det_diagonal, d, Fin.prod_univ_succ]
  have he : (diagonal e).det ≠ 0 := by
    norm_num [det_diagonal, e, Fin.prod_univ_succ]
  let L := GeneralLinearGroup.mkOfDetNeZero (diagonal d) hd
  let C := GeneralLinearGroup.mkOfDetNeZero (diagonal e) he
  have hpf : intertwines E L C := by
    intro x
    change pfaffians (pencil E (x ᵥ* diagonal d)) = diagonal e *ᵥ pfaffians (pencil E x)
    funext i
    fin_cases i <;>
      norm_num [pfaffians, pencil, model, elementary, Matrix.single, Fin.ext_iff, Fin.sum_univ_succ,
        vecMul_diagonal, mulVec_diagonal, Matrix.smul_apply, smul_eq_mul, d, e] <;> ring
  obtain ⟨r, hr⟩ := h2 E L C hpf
  obtain ⟨B, hB⟩ := lift_of_congruence hr
  refine ⟨(L⁻¹, B), hB, fun P => ?_⟩
  change ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* ((L⁻¹)⁻¹).val = c • embed E (-P)
  rw [inv_inv]
  change ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* diagonal d = c • embed E (-P)
  cases P with
  | zero =>
    refine ⟨-1, by norm_num, ?_⟩
    rw [← WeierstrassCurve.Affine.Point.zero_def, neg_zero]
    funext i
    fin_cases i <;> norm_num [WeierstrassCurve.Affine.Point.zero_def, embed, d, vecMul_diagonal]
  | some x y hy =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [WeierstrassCurve.Affine.Point.neg_some, one_smul]
    funext i
    fin_cases i <;> simp [embed, d, vecMul_diagonal, WeierstrassCurve.Affine.negY,
      RatEllipticCurve.toWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring

end

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2.H2 := by
  intro h1 h2
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2.H2
  dsimp only
  intro E T hT
  let S := (3 : ℤ) • T
  have hS : (5 : ℤ) • S = 0 := by
    change (5 : ℤ) • ((3 : ℤ) • T) = 0
    rw [zsmul_comm, hT]
    exact zsmul_zero 3
  have hST : S + S = T := by
    change (3 : ℤ) • T + (3 : ℤ) • T = T
    rw [← add_zsmul, show (3 : ℤ) + 3 = 5 + 1 by decide, add_zsmul, hT, zero_add, one_zsmul]
  obtain ⟨L, C, htrans, hpf⟩ := h1 E S hS
  obtain ⟨r, hr⟩ := h2 E L C hpf
  obtain ⟨B, hB⟩ := lift_of_congruence hr
  obtain ⟨j, hj, hjP⟩ := inversion E h2
  let g : G := (L⁻¹, B)
  have hgP : projects E g (fun P => P + S) := by
    intro P
    simpa only [g, inv_inv] using htrans P
  have hgI := projects_inv (k := fun P => P - S) hgP (by intro P; exact sub_add_cancel P S)
  have hjI := projects_inv (k := fun P => -P) hjP (by intro P; exact neg_neg P)
  let w := g * j * g⁻¹ * j⁻¹
  have hw : lifts E w := lifts_mul (lifts_mul (lifts_mul hB hj) (lifts_inv hB)) (lifts_inv hj)
  have hproj : projects E w (fun P => -(-P - S) + S) :=
    projects_mul (projects_mul (projects_mul hgP hjP) hgI) hjI
  obtain ⟨c, hc, hrow⟩ := hproj 0
  have hpoint : -(- (0 : (E.toWeierstrass.baseChange K).Point) - S) + S = T := by
    simpa only [neg_zero, zero_sub, neg_neg] using hST
  change embed E 0 ᵥ* (w.1⁻¹).val = c • embed E (-(-0 - S) + S) at hrow
  rw [hpoint] at hrow
  have hd (a b : Kˣ) : a * b * a⁻¹ * b⁻¹ = 1 := by
    calc
      _ = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
      _ = 1 := by simp
  have hdet : w.1.det * w.2.det ^ 2 = 1 := by
    simp only [w, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, map_mul, map_inv]
    rw [hd, hd, one_pow, mul_one]
  have heq := act_eq_of_conjugate (L := w.1⁻¹) hw
  rw [inv_inv] at heq
  exact ⟨w, hdet, heq, c, hc, hrow⟩

end

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1

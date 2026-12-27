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



namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1_H2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix
open scoped BigOperators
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

private def pfaffians (A : M) : F → K :=
  ![A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3,
    -(A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3),
    A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3,
    -(A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2),
    A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2]

private def intertwines (E : RatEllipticCurve) (L C : GL F K) : Prop :=
  ∀ x : F → K, pfaffians (pencil E (x ᵥ* L.val)) = C.val *ᵥ pfaffians (pencil E x)

private def congruence (E : RatEllipticCurve) (L C : GL F K) (r : K) : Prop :=
  ∀ x : F → K, C.valᵀ * pencil E (x ᵥ* L.val) * C.val = r • pencil E x

private def linearPencil (N : F → M) (x : F → K) : M :=
  ∑ j, x j • N j

private lemma sum_five {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  <;> rfl

@[simp] private lemma vector_at_0 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 0 = a := rfl

@[simp] private lemma vector_at_1 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 1 = b := rfl

@[simp] private lemma vector_at_2 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 2 = c := rfl

@[simp] private lemma vector_at_3 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 3 = d := rfl

@[simp] private lemma vector_at_4 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 4 = e := rfl

private lemma fin_five (i : F) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have h : ∀ j : F, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
  exact h i

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pencil_explicit (E : RatEllipticCurve) (x : F → K) :
    pencil E x =
    !![0, 0, x 0, x 1, x 2;
      0, 0, x 1, x 3, x 4;
      -x 0, -x 1, 0, -x 2, -(E.A : K) * x 0 - x 3;
      -x 1, -x 3, x 2, 0, (E.B : K) * x 0;
      -x 2, -x 4, (E.A : K) * x 0 + x 3, -(E.B : K) * x 0, 0] := by
  ext i j
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [pencil, model, elementary, Matrix.single, Fin.ext_iff, sum_five,
      Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pencil_skew (E : RatEllipticCurve) (x : F → K) :
    (pencil E x)ᵀ = -pencil E x := by
  rw [pencil_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma model_entry (E : RatEllipticCurve) : model E 1 0 3 = 1 := by
  norm_num [model, elementary, Matrix.single, Fin.ext_iff]

private def quadrics (a b : K) (x : F → K) : F → K :=
  ![b * x 0 * x 1 + a * x 0 * x 3 + x 3 ^ 2 - x 4 * x 2,
    x 2 ^ 2 - x 1 * x 3 - a * x 0 * x 1 - b * x 0 ^ 2,
    x 2 * x 3 - x 1 * x 4, x 0 * x 4 - x 1 * x 2, x 1 ^ 2 - x 0 * x 3]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pfaffians_pencil (E : RatEllipticCurve) (x : F → K) :
    pfaffians (pencil E x) = quadrics E.A E.B x := by
  rw [pencil_explicit]
  funext i
  fin_cases i <;> simp [pfaffians, quadrics] <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pfaffian_kernel (A : M) (hA : Aᵀ = -A) :
    A *ᵥ pfaffians A = 0 := by
  have hs (i j : F) : A i j = -A j i := congrArg (fun M : M => M j i) hA
  have hd (i : F) : A i i = 0 := by
    have h := hs i i
    linear_combination (1 / 2 : K) * h
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, sum_five, pfaffians, hd,
    hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2, hs 4 3] <;> ring

private lemma linearPencil_apply (N : F → M) (x : F → K) (i j : F) :
    linearPencil N x i j = x 0 * N 0 i j + (x 1 * N 1 i j +
      (x 2 * N 2 i j + (x 3 * N 3 i j + x 4 * N 4 i j))) := by
  simp [linearPencil, sum_five, Matrix.smul_apply, smul_eq_mul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma rigid_at_infinity (D : F → M) (hz : D 1 0 3 = 0)
    (hs : ∀ k i j, D k i j = -D k j i)
    (h : ∀ x y z w : K,
      (linearPencil D ![0, x, y, z, w]) *ᵥ
        ![z ^ 2 - w * y, y ^ 2 - x * z, y * z - x * w, -x * y, x ^ 2] = 0) :
    ∀ k : F, k ≠ 0 → D k = 0 := by
  have hd (k i : F) : D k i i = 0 := by
    have hh := hs k i i
    linear_combination (1 / 2 : K) * hh
  have hs10 (k : F) : D k 1 0 = -D k 0 1 := hs k 1 0
  have hs20 (k : F) : D k 2 0 = -D k 0 2 := hs k 2 0
  have hs30 (k : F) : D k 3 0 = -D k 0 3 := hs k 3 0
  have hs40 (k : F) : D k 4 0 = -D k 0 4 := hs k 4 0
  have hs21 (k : F) : D k 2 1 = -D k 1 2 := hs k 2 1
  have hs31 (k : F) : D k 3 1 = -D k 1 3 := hs k 3 1
  have hs41 (k : F) : D k 4 1 = -D k 1 4 := hs k 4 1
  have hs32 (k : F) : D k 3 2 = -D k 2 3 := hs k 3 2
  have hs42 (k : F) : D k 4 2 = -D k 2 4 := hs k 4 2
  have hs43 (k : F) : D k 4 3 = -D k 3 4 := hs k 4 3
  have q1 := congrFun (h 0 0 1 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q1
  have q2 := congrFun (h 0 0 1 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q2
  have q3 := congrFun (h 0 0 1 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q3
  have q4 := congrFun (h 0 0 1 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q4
  have q5 := congrFun (h 0 1 0 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q5
  have q6 := congrFun (h 0 1 0 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q6
  have q7 := congrFun (h 0 1 0 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q7
  have q8 := congrFun (h 0 1 0 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q8
  have q9 := congrFun (h 1 0 0 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q9
  have q10 := congrFun (h 1 0 0 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q10
  have q11 := congrFun (h 1 0 0 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q11
  have q12 := congrFun (h 1 0 0 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q12
  have q13 := congrFun (h 0 0 1 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q13
  have q14 := congrFun (h 0 0 1 1) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q14
  have q15 := congrFun (h 0 0 1 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q15
  have q16 := congrFun (h 0 0 1 1) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q16
  have q17 := congrFun (h 1 0 0 1) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q17
  have q18 := congrFun (h 0 1 1 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q18
  have q19 := congrFun (h 0 1 (-1) 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q19
  have q20 := congrFun (h 0 1 0 1) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q20
  have q21 := congrFun (h 0 1 0 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q21
  have q22 := congrFun (h 0 1 0 1) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q22
  have q23 := congrFun (h 1 0 0 1) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q23
  have q24 := congrFun (h 1 0 0 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q24
  have q25 := congrFun (h 1 0 0 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q25
  have q26 := congrFun (h 1 0 0 (-1)) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q26
  have q27 := congrFun (h 1 0 1 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q27
  have q28 := congrFun (h 1 0 1 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q28
  have q29 := congrFun (h 1 1 0 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q29
  have q30 := congrFun (h 1 1 0 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q30
  have q31 := congrFun (h 1 1 1 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q31
  have q32 := congrFun (h 1 (-1) 1 (-1)) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q32
  have q33 := congrFun (h 0 1 1 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q33
  have q34 := congrFun (h 0 1 1 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q34
  have q35 := congrFun (h 0 1 (-1) 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q35
  have q36 := congrFun (h 0 1 (-1) 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q36
  have q37 := congrFun (h 1 0 1 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q37
  have q38 := congrFun (h 1 1 0 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q38
  have q39 := congrFun (h 1 1 0 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q39
  have d101 : D 1 0 1 = 0 := by
    linear_combination (1 : K) * q1 + (-1 : K) * q4 + (1 : K) * q9 + (-1 : K) * q27
  have d102 : D 1 0 2 = 0 := by
    linear_combination (-1 : K) * q2 + (1 : K) * q4 + (1 : K) * q9 + (1 : K) * q14 + (-1 : K) * q16 + (-1 : K) * q23
  have d103 : D 1 0 3 = 0 := by
    linear_combination (1 : K) * hz
  have d104 : D 1 0 4 = 0 := by
    linear_combination (1 : K) * q9
  have d112 : D 1 1 2 = 0 := by
    linear_combination (1 : K) * hz + (-2 : K) * q3 + (2 : K) * q4 + (1 : K) * q6 + (-1 : K) * q7 + (2 : K) * q8 + (-1 : K) * q9 + (-1 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (1 : K) * q27 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q39
  have d113 : D 1 1 3 = 0 := by
    linear_combination (1 : K) * q7 + (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q29
  have d114 : D 1 1 4 = 0 := by
    linear_combination (1 : K) * q10
  have d123 : D 1 2 3 = 0 := by
    linear_combination (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q12 + (1/2 : K) * q25 + (-1/2 : K) * q26 + (-1 : K) * q29 + (1 : K) * q30 + (-1/2 : K) * q31 + (1/2 : K) * q32
  have d124 : D 1 2 4 = 0 := by
    linear_combination (1 : K) * q11
  have d134 : D 1 3 4 = 0 := by
    linear_combination (1 : K) * q12
  have d201 : D 2 0 1 = 0 := by
    linear_combination (1 : K) * q5
  have d202 : D 2 0 2 = 0 := by
    linear_combination (-1 : K) * q2 + (1 : K) * q14 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q20
  have d203 : D 2 0 3 = 0 := by
    linear_combination (1 : K) * q1 + (-2 : K) * q3 + (1 : K) * q5 + (2 : K) * q6 + (-1 : K) * q7 + (1 : K) * q8 + (1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q16 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q22 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q38 + (-1 : K) * q39
  have d204 : D 2 0 4 = 0 := by
    linear_combination (1 : K) * hz + (-2 : K) * q3 + (1 : K) * q4 + (2 : K) * q6 + (-1 : K) * q7 + (1 : K) * q8 + (-1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q16 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q22 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (1 : K) * q27 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q39
  have d212 : D 2 1 2 = 0 := by
    linear_combination (-1 : K) * q6
  have d213 : D 2 1 3 = 0 := by
    linear_combination (-1 : K) * q7
  have d214 : D 2 1 4 = 0 := by
    linear_combination (-1 : K) * q8
  have d223 : D 2 2 3 = 0 := by
    linear_combination (-1 : K) * hz + (2 : K) * q3 + (1 : K) * q7 + (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q29 + (1/2 : K) * q31 + (1/2 : K) * q32 + (-1/2 : K) * q33 + (1/2 : K) * q35 + (-1 : K) * q37
  have d224 : D 2 2 4 = 0 := by
    linear_combination (2 : K) * q4 + (-1 : K) * q9 + (1 : K) * q10 + (1 : K) * q27 + (-1 : K) * q28 + (-1/2 : K) * q34 + (1/2 : K) * q36
  have d234 : D 2 3 4 = 0 := by
    linear_combination (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q12 + (-1 : K) * q29 + (1 : K) * q30
  have d301 : D 3 0 1 = 0 := by
    linear_combination (-1 : K) * q1
  have d302 : D 3 0 2 = 0 := by
    linear_combination (-1 : K) * q2
  have d303 : D 3 0 3 = 0 := by
    linear_combination (-1 : K) * q3
  have d304 : D 3 0 4 = 0 := by
    linear_combination (-1 : K) * q4
  have d312 : D 3 1 2 = 0 := by
    linear_combination (1/2 : K) * q18 + (1/2 : K) * q19
  have d313 : D 3 1 3 = 0 := by
    linear_combination (1 : K) * hz + (-1 : K) * q3 + (-1 : K) * q7 + (1 : K) * q8 + (-1 : K) * q10 + (1 : K) * q29 + (-1/2 : K) * q31 + (-1/2 : K) * q32 + (1 : K) * q37
  have d314 : D 3 1 4 = 0 := by
    linear_combination (-1 : K) * q4 + (1 : K) * q9 + (-1 : K) * q10 + (-1 : K) * q27 + (1 : K) * q28
  have d323 : D 3 2 3 = 0 := by
    linear_combination (-1 : K) * q1 + (2 : K) * q3 + (-1 : K) * q5 + (-2 : K) * q6 + (2 : K) * q7 + (-1 : K) * q8 + (-1 : K) * q9 + (2 : K) * q10 + (-1 : K) * q11 + (-1 : K) * q12 + (-1 : K) * q16 + (-1/2 : K) * q18 + (1/2 : K) * q19 + (-1 : K) * q22 + (-1 : K) * q24 + (1/2 : K) * q25 + (-1/2 : K) * q26 + (1 : K) * q28 + (-2 : K) * q29 + (1 : K) * q30 + (1 : K) * q32 + (-1 : K) * q33 + (1/2 : K) * q34 + (-1/2 : K) * q36 + (-1 : K) * q37 + (1 : K) * q38 + (1 : K) * q39
  have d324 : D 3 2 4 = 0 := by
    linear_combination (-1 : K) * hz + (2 : K) * q3 + (-1 : K) * q4 + (-2 : K) * q6 + (1 : K) * q7 + (1 : K) * q9 + (2 : K) * q10 + (-1 : K) * q11 + (-1 : K) * q12 + (-1 : K) * q16 + (-1/2 : K) * q18 + (1/2 : K) * q19 + (-1 : K) * q22 + (-1 : K) * q24 + (1/2 : K) * q25 + (-1/2 : K) * q26 + (-1 : K) * q27 + (1 : K) * q28 + (-2 : K) * q29 + (1 : K) * q30 + (1 : K) * q32 + (-1/2 : K) * q33 + (1/2 : K) * q35 + (-1 : K) * q36 + (-1 : K) * q37 + (1 : K) * q39
  have d334 : D 3 3 4 = 0 := by
    linear_combination (-1 : K) * q12 + (1/2 : K) * q31 + (1/2 : K) * q32
  have d401 : D 4 0 1 = 0 := by
    linear_combination (1 : K) * q1 + (-1 : K) * q13
  have d402 : D 4 0 2 = 0 := by
    linear_combination (1 : K) * q2 + (-1 : K) * q14
  have d403 : D 4 0 3 = 0 := by
    linear_combination (1 : K) * q3 + (-1 : K) * q15
  have d404 : D 4 0 4 = 0 := by
    linear_combination (1 : K) * q4 + (-1 : K) * q16
  have d412 : D 4 1 2 = 0 := by
    linear_combination (1 : K) * q6 + (1/2 : K) * q18 + (-1/2 : K) * q19
  have d413 : D 4 1 3 = 0 := by
    linear_combination (1 : K) * q1 + (-1 : K) * q3 + (1 : K) * q5 + (2 : K) * q6 + (1 : K) * q8 + (1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (-1 : K) * q15 + (1 : K) * q16 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (-1 : K) * q21 + (1 : K) * q22 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q38 + (-1 : K) * q39
  have d414 : D 4 1 4 = 0 := by
    linear_combination (1 : K) * hz + (-2 : K) * q3 + (2 : K) * q4 + (2 : K) * q6 + (-1 : K) * q7 + (2 : K) * q8 + (-1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (1 : K) * q27 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q39
  have d423 : D 4 2 3 = 0 := by
    linear_combination (-1 : K) * q12 + (1/2 : K) * q25 + (1/2 : K) * q26
  have d424 : D 4 2 4 = 0 := by
    linear_combination (-1 : K) * q11 + (1 : K) * q17
  have d434 : D 4 3 4 = 0 := by
    linear_combination (1 : K) * q8 + (-1 : K) * q10 + (1 : K) * q12 + (1 : K) * q29 + (-1 : K) * q30 + (1/2 : K) * q31 + (-1/2 : K) * q32
  intro k hk
  rcases fin_five k with rfl | rfl | rfl | rfl | rfl
  · exact (hk rfl).elim
  all_goals
    ext i j
    rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Matrix.zero_apply, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43, neg_zero,
        d101, d102, d103, d104, d112, d113, d114, d123, d124, d134, d201, d202, d203, d204, d212, d213, d214, d223, d224, d234, d301, d302, d303, d304, d312, d313, d314, d323, d324, d334, d401, d402, d403, d404, d412, d413, d414, d423, d424, d434]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma rigid (a b : K) (D : F → M) (hz : D 1 0 3 = 0)
    (hs : ∀ k i j, D k i j = -D k j i)
    (h : ∀ x : F → K, linearPencil D x *ᵥ quadrics a b x = 0) :
    D = 0 := by
  have hi : ∀ k : F, k ≠ 0 → D k = 0 := by
    apply rigid_at_infinity D hz hs
    intro x y z w
    simpa [quadrics] using h ![0, x, y, z, w]
  have h1 := hi 1 (by decide)
  have h2 := hi 2 (by decide)
  have h3 := hi 3 (by decide)
  have h4 := hi 4 (by decide)
  have hr (x y z w : K) :
      D 0 *ᵥ ![b * x + a * z + z ^ 2 - w * y, y ^ 2 - x * z - a * x - b,
                y * z - x * w, w - x * y, x ^ 2 - z] = 0 := by
    simpa [linearPencil, sum_five, quadrics, h1, h2, h3, h4] using
      h ![1, x, y, z, w]
  have h0 : D 0 = 0 := by
    ext i j
    have q0 : D 0 i 1 * (-b) = 0 := by
      simpa [Matrix.mulVec, dotProduct, sum_five] using congrFun (hr 0 0 0 0) i
    have q1 : D 0 i 1 * (1 - b) = 0 := by
      simpa [Matrix.mulVec, dotProduct, sum_five] using congrFun (hr 0 1 0 0) i
    have q2 := congrFun (hr 0 0 1 0) i
    have q3 := congrFun (hr 0 0 (-1) 0) i
    have q4 := congrFun (hr 0 0 0 1) i
    have q5 := congrFun (hr 0 1 1 0) i
    norm_num [Matrix.mulVec, dotProduct, sum_five] at q2 q3 q4 q5
    have d0 : D 0 i 0 = 0 := by linear_combination (1 / 2 : K) * (q2 + q3 - 2 * q0)
    have d1 : D 0 i 1 = 0 := by linear_combination q1 - q0
    have d2 : D 0 i 2 = 0 := by linear_combination q5 - q2 - d1
    have d3 : D 0 i 3 = 0 := by linear_combination q4 - q0
    have d4 : D 0 i 4 = 0 := by linear_combination (1 + a) * d0 + q0 - q2
    fin_cases j <;> assumption
  funext k
  fin_cases k <;> assumption

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma congruence_of_intertwines (E : RatEllipticCurve) (L C : GL F K)
    (hpf : intertwines E L C) : ∃ r : K, congruence E L C r := by
  let N (j : F) : M := C.valᵀ * pencil E (L.val j) * C.val
  have hlin (x : F → K) :
      linearPencil N x = C.valᵀ * pencil E (x ᵥ* L.val) * C.val := by
    simp only [linearPencil, N, pencil, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm,
      smul_mul_assoc, Finset.smul_sum, smul_smul, vecMul, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hskew (j : F) : (N j)ᵀ = -N j := by
    simp [N, transpose_mul, pencil_skew, Matrix.mul_assoc]
  let r := N 1 0 3
  let D (k : F) := N k - r • model E k
  have hz : D 1 0 3 = 0 := by
    simp [D, r, Matrix.smul_apply, smul_eq_mul, model_entry]
  have hmodel (j : F) : (model E j)ᵀ = -model E j := by
    have h := pencil_skew E (Pi.single j 1)
    simpa [pencil, Pi.single_apply, Finset.sum_ite_eq'] using h
  have hs (k i j : F) : D k i j = -D k j i := by
    have h : (D k)ᵀ = -D k := by
      simp [D, transpose_sub, transpose_smul, hskew, hmodel, neg_sub, sub_eq_add_neg, add_comm]
    exact congrArg (fun M : M => M j i) h
  have hD (x : F → K) : linearPencil D x = linearPencil N x - r • pencil E x := by
    simp only [linearPencil, D, pencil, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have hzero : D = 0 := by
    apply rigid (E.A : K) (E.B : K) D hz hs
    intro x
    rw [hD, ← pfaffians_pencil, Matrix.sub_mulVec, Matrix.smul_mulVec,
      pfaffian_kernel _ (pencil_skew E x), smul_zero, sub_zero, hlin,
      ← mulVec_mulVec, ← hpf x, ← mulVec_mulVec,
      pfaffian_kernel _ (pencil_skew E (x ᵥ* L.val)), mulVec_zero]
  refine ⟨r, fun x => ?_⟩
  have heq := hD x
  rw [hzero, hlin] at heq
  exact sub_eq_zero.mp (by simpa [linearPencil] using heq.symm)

end

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1_H2





open Matrix
open scoped BigOperators

namespace TateAlgebra

variable {K : Type*} [Field K] [CharZero K]
abbrev F := Fin 5
abbrev M (K : Type*) := Matrix F F K

private lemma sum_five {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one] <;> rfl

@[simp] private lemma vector_at_0 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 0 = a := rfl
@[simp] private lemma vector_at_1 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 1 = b := rfl
@[simp] private lemma vector_at_2 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 2 = c := rfl
@[simp] private lemma vector_at_3 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 3 = d := rfl
@[simp] private lemma vector_at_4 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 4 = e := rfl

def trans (b : K) : M K :=
  !![-b, -b^2, -b^3, -b^3, -b^4;
     1-2*b, -b^2+b, -b^3+b^2, b^2, b^3;
     1, b, b^2, b^2, 0;
     2-b, b, 0, 0, 0;
     1, 0, 0, 0, 0]

def transQ (b : K) : M K :=
  !![0, 0, -b^4, -b^5, 0;
     0, 0, -b^4, 0, -b^5;
     0, b^4, 0, 0, 0;
     0, -b^3, -b^3, -b^4, -b^5;
     b^2, 0, b^3, 0, b^4]

def quad (b : K) (v : F → K) : F → K :=
  let u := v 0
  let x := v 1
  let y := v 2
  let z := v 3
  let w := v 4
  ![z^2-w*y-b*x*z+b*u*w-(1-b)*x*w, y^2-x*z+b*u*z+(1-b)*x*y-b*u*y,
    y*z-x*w, u*w-x*y, x^2-u*z]

def shortQuad (a b : K) (v : F → K) : F → K :=
  let u := v 0
  let x := v 1
  let y := v 2
  let z := v 3
  let w := v 4
  ![b*u*x+a*u*z+z^2-w*y, y^2-x*z-a*u*x-b*u^2, y*z-x*w, u*w-x*y, x^2-u*z]

def shift (b : K) : K := ((1-b)^2-4*b)/12

def shortA (b : K) : K := -b*(1-b)/2-3*shift b^2
def shortB (b : K) : K := b^2/4-shift b^3-shortA b*shift b

def coordinateChange (b k : K) : M K :=
  let p := shift b
  let q := -b/2
  let m := (1-b)/2
  !![1, p*k^2, q*k^3, p^2*k^4, p*q*k^5;
     0, k^2, m*k^3, 2*p*k^4, (m*p+q)*k^5;
     0, 0, k^3, 0, p*k^5;
     0, 0, 0, k^4, m*k^5;
     0, 0, 0, 0, k^5]

def quadChange (b k : K) : M K :=
  diagonal ![k^8,k^6,k^7,k^5,k^4] *
  !![1, -shift b, (b-1)/2, -b/2, (b^4-24*b^3+74*b^2+12*b+1)/144;
     0, 1, 0, 0, (b^2+6*b+1)/12;
     0, 0, 1, -shift b, -(b^3-7*b^2-5*b-1)/24;
     0, 0, 0, 1, (b-1)/2;
     0, 0, 0, 0, 1]

set_option maxHeartbeats 1000000 in
theorem trans_quad (b : K) (v : F → K) :
    quad b (v ᵥ* trans b) = transQ b *ᵥ quad b v := by
  funext i
  fin_cases i <;>
    simp [quad, trans, transQ, Matrix.vecMul, Matrix.mulVec, dotProduct, sum_five] <;> ring

set_option maxHeartbeats 1000000 in
theorem change_quad (b k : K) (v : F → K) :
    shortQuad (shortA b*k^4) (shortB b*k^6) (v ᵥ* coordinateChange b k) =
      quadChange b k *ᵥ quad b v := by
  funext i
  fin_cases i <;>
    simp [shortQuad, shortA, shortB, shift, coordinateChange, quadChange, quad, Matrix.vecMul,
      Matrix.mulVec, dotProduct, sum_five, diagonal_mul] <;> ring


def affine (x y : K) : F → K := ![1, x, y, x^2, x*y]

def xadd (b x y : K) : K := b*y/x^2
def yadd (b x y : K) : K := b-(y/x+1-b)*xadd b x y

def factor (b x y : K) : K := -b*x^2-2*b*x-b+2*x^2+x*y+x+y

set_option maxHeartbeats 1200000 in
theorem trans_affine (b x y : K) (hx : x ≠ 0)
    (h : y^2+(1-b)*x*y-b*y-x^3+b*x^2 = 0) :
    affine x y ᵥ* trans b = factor b x y • affine (xadd b x y) (yadd b x y) := by
  let v := affine x y ᵥ* trans b
  have e0 : v 0 = factor b x y := by
    simp [v, affine, trans, vecMul, dotProduct, sum_five, factor] <;> ring
  have e1 : v 1 = factor b x y * xadd b x y := by
    unfold xadd
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    simp [v, affine, trans, vecMul, dotProduct, sum_five, factor]
    linear_combination (-b*(x+1))*h
  have e2 : v 2 = factor b x y * yadd b x y := by
    have hclear : v 2*x-b*factor b x y*x+(y+(1-b)*x)*v 1 = 0 := by
      simp [v, affine, trans, vecMul, dotProduct, sum_five, factor]
      linear_combination b*h
    rw [e1] at hclear
    dsimp [yadd]
    field_simp [hx]
    linear_combination hclear
  have e3 : v 3 = v 1 * xadd b x y := by
    unfold xadd
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    simp [v, affine, trans, vecMul, dotProduct, sum_five]
    linear_combination (-b^2)*h
  have e4 : v 4 = v 2 * xadd b x y := by
    unfold xadd
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    simp [v, affine, trans, vecMul, dotProduct, sum_five]
    linear_combination (-b^3)*h
  change v = _
  funext i
  fin_cases i <;>
    simp [affine, e0, e1, e2, e3, e4, Pi.smul_apply, smul_eq_mul] <;> ring

def transInv (b : K) : M K :=
  !![0, 0, 0, 0, 1;
    0, 0, 0, b⁻¹, (b-2)/b;
    -(b^4)⁻¹, -(b^3)⁻¹, 0, -(b^2)⁻¹, -b⁻¹;
    (b^4)⁻¹, (b^3)⁻¹, (b^2)⁻¹, 0, (b^2)⁻¹;
    -(b^4)⁻¹, 0, -(b^3)⁻¹, 0, 0]

def transQInv (b : K) : M K :=
  !![0, (b^3)⁻¹, 0, 0, (b^2)⁻¹;
    0, 0, (b^4)⁻¹, 0, 0;
    -(b^5)⁻¹, -(b^4)⁻¹, (b^5)⁻¹, (b^4)⁻¹, 0;
    -(b-1)/b^6, (b^5)⁻¹, -(b^6)⁻¹, -(b^5)⁻¹, 0;
    (b^6)⁻¹, 0, -(b^6)⁻¹, -(b^5)⁻¹, 0]

private lemma det_ne_zero_of_mul (A B : M K) (h : A*B = 1) : A.det ≠ 0 := by
  intro hd
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, hd, zero_mul] at hh
  exact zero_ne_one hh

set_option maxHeartbeats 1400000 in
theorem trans_det (b : K) (hb : b ≠ 0) : (trans b).det ≠ 0 := by
  apply det_ne_zero_of_mul _ (transInv b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [trans, transInv, Matrix.mul_apply, sum_five, Matrix.one_apply, Fin.ext_iff,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    field_simp [hb] <;> ring

set_option maxHeartbeats 1400000 in
theorem transQ_det (b : K) (hb : b ≠ 0) : (transQ b).det ≠ 0 := by
  apply det_ne_zero_of_mul _ (transQInv b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transQ, transQInv, Matrix.mul_apply, sum_five, Matrix.one_apply, Fin.ext_iff,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    field_simp [hb] <;> ring

end TateAlgebra
open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section
namespace TateCoordinates
abbrev K := AlgebraicClosure ℚ
abbrev curve (E : RatEllipticCurve) := E.toWeierstrass.baseChange K

private lemma coefficients (E : RatEllipticCurve) :
    (curve E).a₁ = 0 ∧ (curve E).a₂ = 0 ∧ (curve E).a₃ = 0 ∧
      (curve E).a₄ = (E.A : K) ∧ (curve E).a₆ = (E.B : K) := by
  simp [curve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    RatEllipticCurve.toWeierstrass, WeierstrassCurve.map]

theorem equation (E : RatEllipticCurve) {p q : K} (h : (curve E).Nonsingular p q) :
    q^2 = p^3 + (E.A : K)*p + (E.B : K) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefficients E
  have hh := h.1
  rw [WeierstrassCurve.Affine.equation_iff, a1, a2, a3, a4, a6] at hh
  simpa only [zero_mul, mul_zero, add_zero, zero_add] using hh

private lemma negY_short (E : RatEllipticCurve) (p q : K) : (curve E).negY p q = -q := by
  obtain ⟨a1, _, a3, _, _⟩ := coefficients E
  rw [negY, a1, a3]
  ring

theorem add_coords (E : RatEllipticCurve) {p q x y : K}
    {h : (curve E).Nonsingular p q} {h' : (curve E).Nonsingular x y}
    (hn : ¬(p = x ∧ q = -y)) {m : K} (hm : (curve E).slope p x q y = m) :
    ∃ h'' : (curve E).Nonsingular (m^2-p-x) (m*(p-(m^2-p-x))-q),
      Point.some p q h + Point.some x y h' =
        Point.some (m^2-p-x) (m*(p-(m^2-p-x))-q) h'' := by
  have hh : ¬(p = x ∧ q = (curve E).negY x y) := by simpa only [negY_short] using hn
  obtain ⟨a1, a2, _, _, _⟩ := coefficients E
  have hx : (curve E).addX p x ((curve E).slope p x q y) = m^2-p-x := by
    rw [hm, addX, a1, a2]
    ring
  have hy : (curve E).addY p x q ((curve E).slope p x q y) = m*(p-(m^2-p-x))-q := by
    unfold addY negAddY
    rw [negY_short, hx, hm]
    ring
  have hnew := nonsingular_add h h' hh
  rw [hx, hy] at hnew
  refine ⟨hnew, ?_⟩
  rw [Point.add_some hh]
  rw [Point.some.injEq]
  exact ⟨hx, hy⟩

theorem short_tate_parameters (E : RatEllipticCurve) {p q : K}
    (h : (curve E).Nonsingular p q) (hT : (5 : ℤ) • Point.some p q h = 0) :
    ∃ k b : K, k ≠ 0 ∧ b ≠ 0 ∧
      p = (((1-b)^2-4*b)/12)*k^2 ∧ q = (-b/2)*k^3 ∧
      (3*p^2+(E.A : K))/(2*q) = ((1-b)/2)*k := by
  let T := Point.some p q h
  have ht0 : T ≠ 0 := Point.some_ne_zero h
  have hq : q ≠ 0 := by
    intro hz
    have ht2 : (2 : ℤ) • T = 0 := by
      rw [show (2 : ℤ) = 1 + 1 by decide, add_zsmul, one_zsmul]
      exact Point.add_self_of_Y_eq (by rw [negY_short, hz, neg_zero])
    have ht4 : (4 : ℤ) • T = 0 := by
      rw [show (4 : ℤ) = 2 + 2 by decide, add_zsmul, ht2, zero_add]
    apply ht0
    have hh := hT
    change (5 : ℤ) • T = 0 at hh
    rwa [show (5 : ℤ) = 4 + 1 by decide, add_zsmul, ht4, zero_add, one_zsmul] at hh
  let m := (3*p^2+(E.A : K))/(2*q)
  let d := m^2-3*p
  have hqn : q ≠ -q := by
    intro hneg
    apply hq
    linear_combination (1 / 2 : K) * hneg
  have htSlope : (curve E).slope p p q q = m := by
    rw [slope_of_Y_ne rfl (by simpa only [negY_short] using hqn)]
    obtain ⟨a1, a2, _, a4, _⟩ := coefficients E
    rw [negY_short, a1, a2, a4]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    congr 1
    ring
  obtain ⟨h2old, ht2⟩ := add_coords E (h := h) (h' := h) (fun hh => hqn hh.2) htSlope
  have hp2 : m^2-p-p = p+d := by dsimp [d]; ring
  have hq2 : m*(p-(m^2-p-p))-q = -m*d-q := by dsimp [d]; ring
  have h2 : (curve E).Nonsingular (p+d) (-m*d-q) := by
    rw [← hq2, ← hp2]
    exact h2old
  have hadd2 : T + T = Point.some (p+d) (-m*d-q) h2 := by
    change Point.some p q h + Point.some p q h = _
    rw [ht2]
    rw [Point.some.injEq]
    exact ⟨hp2, hq2⟩
  have hd : d ≠ 0 := by
    intro hd
    have heq : T + T = -T := by
      rw [hadd2]
      change Point.some _ _ h2 = -Point.some p q h
      rw [Point.neg_some, Point.some.injEq, negY_short]
      simp [hd]
    have ht3 : (3 : ℤ) • T = 0 := by
      rw [show (3 : ℤ) = 1 + 1 + 1 by decide, add_zsmul, add_zsmul, one_zsmul,
        heq, neg_add_cancel]
    have hg : (2 : ℤ) • T = 0 := by
      have hh := hT
      change (5 : ℤ) • T = 0 at hh
      rwa [show (5 : ℤ) = 3 + 2 by decide, add_zsmul, ht3, zero_add] at hh
    apply ht0
    rwa [show (3 : ℤ) = 2 + 1 by decide, add_zsmul, hg, zero_add, one_zsmul] at ht3
  let k := -(2*q)/d
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hq)) hd
  let b := d/k^2
  have hb : b ≠ 0 := div_ne_zero hd (pow_ne_zero _ hk)
  have hxne : p ≠ p+d := by
    intro hEq
    apply hd
    linear_combination -hEq
  have hs : (curve E).slope p (p+d) q (-m*d-q) = k-m := by
    rw [slope_of_X_ne hxne]
    dsimp [k]
    rw [show p-(p+d) = -d by ring]
    field_simp [hd]
    ring
  obtain ⟨h3, hadd3⟩ := add_coords E (h := h) (h' := h2) (fun hh => hxne hh.1) hs
  have hsum : (T + (T + T)) + (T + T) = 0 := by
    change (5 : ℤ) • T = 0 at hT
    simpa only [show (5 : ℤ) = (1 + (1 + 1)) + (1 + 1) by decide, add_zsmul, one_zsmul] using hT
  have hneg : T + (T + T) = -(T + T) := eq_neg_of_add_eq_zero_left hsum
  rw [hadd2] at hneg
  change Point.some p q h + Point.some _ _ h2 = _ at hneg
  rw [hadd3, Point.neg_some] at hneg
  rw [Point.some.injEq] at hneg
  have hx := hneg.1
  have hbEq : b*k^2 = d := by dsimp [b]; field_simp
  have hkEq : k*d = -(2*q) := by dsimp [k]; field_simp
  have he : k*(k-2*m) = d := by
    dsimp [d] at hx ⊢
    linear_combination hx
  have hm : m = ((1-b)/2)*k := by
    apply mul_left_cancel₀ hk
    linear_combination (-1/2 : K)*he + (1/2 : K)*hbEq
  have hp : p = (((1-b)^2-4*b)/12)*k^2 := by
    have hmsq := congrArg (fun x : K => x^2) hm
    dsimp [d] at hbEq
    linear_combination (1/3 : K)*hmsq + (1/3 : K)*hbEq
  refine ⟨k, b, hk, hb, hp, ?_, hm⟩
  linear_combination (1/2 : K)*hkEq + (k/2)*hbEq

end TateCoordinates

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1_H1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix
open scoped BigOperators Classical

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

private lemma sum_five {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  <;> rfl

@[simp] private lemma vector_at_0 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 0 = a := rfl

@[simp] private lemma vector_at_1 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 1 = b := rfl

@[simp] private lemma vector_at_2 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 2 = c := rfl

@[simp] private lemma vector_at_3 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 3 = d := rfl

@[simp] private lemma vector_at_4 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 4 = e := rfl

private lemma fin_five (i : F) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have h : ∀ j : F, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
  exact h i

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pencil_explicit (E : RatEllipticCurve) (x : F → K) :
    pencil E x =
    !![0, 0, x 0, x 1, x 2;
      0, 0, x 1, x 3, x 4;
      -x 0, -x 1, 0, -x 2, -(E.A : K) * x 0 - x 3;
      -x 1, -x 3, x 2, 0, (E.B : K) * x 0;
      -x 2, -x 4, (E.A : K) * x 0 + x 3, -(E.B : K) * x 0, 0] := by
  ext i j
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [pencil, model, elementary, Matrix.single, Fin.ext_iff, sum_five,
      Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] <;> ring
private def quadrics (a b : K) (x : F → K) : F → K :=
  ![b * x 0 * x 1 + a * x 0 * x 3 + x 3 ^ 2 - x 4 * x 2,
    x 2 ^ 2 - x 1 * x 3 - a * x 0 * x 1 - b * x 0 ^ 2,
    x 2 * x 3 - x 1 * x 4, x 0 * x 4 - x 1 * x 2, x 1 ^ 2 - x 0 * x 3]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pfaffians_pencil (E : RatEllipticCurve) (x : F → K) :
    pfaffians (pencil E x) = quadrics E.A E.B x := by
  rw [pencil_explicit]
  funext i
  fin_cases i <;> simp [pfaffians, quadrics] <;> ring

open TateAlgebra
open WeierstrassCurve.Affine

private def sx (b k x : K) := (shift b + x) * k^2
private def sy (b k x y : K) := (-b/2 + (1-b)/2*x + y)*k^3

private lemma transform_affine (b k x y : K) :
    affine x y ᵥ* coordinateChange b k = affine (sx b k x) (sy b k x y) := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    simp [affine, coordinateChange, sx, sy, Matrix.vecMul, dotProduct, sum_five,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private def infinity : F → K := ![0,0,0,0,1]

private lemma transform_infinity (b k : K) :
    infinity ᵥ* coordinateChange b k = k^5 • infinity := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    simp [infinity, coordinateChange, Matrix.vecMul, dotProduct, sum_five,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Pi.smul_apply, smul_eq_mul]

private lemma tate_zero (b : K) : infinity ᵥ* TateAlgebra.trans b = affine 0 0 := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [infinity, TateAlgebra.trans, affine, Matrix.vecMul, dotProduct, sum_five,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

private lemma tate_torsion (b : K) : affine 0 0 ᵥ* TateAlgebra.trans b = (-b) • affine b (b^2) := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [TateAlgebra.trans, affine, Matrix.vecMul, dotProduct, sum_five, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail] <;> ring

private lemma tate_neg_torsion (b : K) : affine 0 b ᵥ* TateAlgebra.trans b = (-b^4) • infinity := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [infinity, TateAlgebra.trans, affine, Matrix.vecMul, dotProduct, sum_five, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail] <;> ring

private lemma coordinate_det (b k : K) (hk : k ≠ 0) : (coordinateChange b k).det ≠ 0 := by
  have hu : (coordinateChange b k).IsUpperTriangular := by
    intro i j h
    rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exfalso; revert h; decide
      | norm_num [coordinateChange, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [coordinateChange, hk, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

private lemma quad_det (b k : K) (hk : k ≠ 0) : (quadChange b k).det ≠ 0 := by
  have hu : (quadChange b k).IsUpperTriangular := by
    intro i j h
    rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exfalso; revert h; decide
      | norm_num [quadChange, Matrix.diagonal_mul, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [quadChange, Matrix.diagonal_mul, hk, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

private lemma move_row {D U : GL F K} {v w p q : F → K} {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hv : v ᵥ* D.val = a • p) (hw : w ᵥ* D.val = b • q) (h : v ᵥ* U.val = c • w) :
    ∃ t : K, t ≠ 0 ∧ p ᵥ* (D⁻¹*U*D).val = t • q := by
  let L := D⁻¹*U*D
  have hh : D.val * L.val = U.val * D.val := by
    change (D * (D⁻¹ * U * D)).val = (U * D).val
    rw [← mul_assoc D, ← mul_assoc D, mul_inv_cancel, one_mul]
  have he : a • (p ᵥ* L.val) = (c*b) • q := by
    rw [← smul_vecMul, ← hv, vecMul_vecMul, hh, ← vecMul_vecMul, h, smul_vecMul, hw, smul_smul]
  refine ⟨a⁻¹*(c*b), mul_ne_zero (inv_ne_zero ha) (mul_ne_zero hc hb), ?_⟩
  have hh' := congrArg (fun u : F → K => a⁻¹ • u) he
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hh'

set_option maxHeartbeats 1000000 in
private lemma geometric_translation (E : RatEllipticCurve) (b k : K)
    (hb : b ≠ 0) (hk : k ≠ 0) (hA : (E.A : K) = shortA b*k^4)
    (hB : (E.B : K) = shortB b*k^6)
    (hT : (TateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 0)) :
    let D := GeneralLinearGroup.mkOfDetNeZero (coordinateChange b k) (coordinate_det b k hk)
    let U := GeneralLinearGroup.mkOfDetNeZero (TateAlgebra.trans b) (trans_det b hb)
    translates E (Point.some _ _ hT) (D⁻¹*U*D) := by
  dsimp only
  intro P
  let D := GeneralLinearGroup.mkOfDetNeZero (coordinateChange b k) (coordinate_det b k hk)
  let U := GeneralLinearGroup.mkOfDetNeZero (TateAlgebra.trans b) (trans_det b hb)
  let T := Point.some (sx b k 0) (sy b k 0 0) hT
  change ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* (D⁻¹*U*D).val = c • embed E (P+T)
  have h0 : infinity ᵥ* D.val = k^5 • embed E 0 := transform_infinity b k
  have ha (x y : K) (h : (TateCoordinates.curve E).Nonsingular (sx b k x) (sy b k x y)) :
      affine x y ᵥ* D.val = (1 : K) • embed E (Point.some _ _ h) := by
    rw [one_smul]
    exact transform_affine b k x y
  cases P with
  | zero =>
    change ∃ c : K, c ≠ 0 ∧ embed E 0 ᵥ* _ = c • embed E (0+T)
    rw [zero_add]
    exact move_row (pow_ne_zero _ hk) one_ne_zero one_ne_zero h0 (ha 0 0 hT)
      (by rw [one_smul]; exact tate_zero b)
  | some X Y H =>
    let x := X/k^2 - shift b
    let y := Y/k^3 + b/2 - (1-b)/2*x
    have hx : sx b k x = X := by
      dsimp [sx, x]
      field_simp [hk] <;> ring
    have hy : sy b k x y = Y := by
      dsimp only [sy, y]
      field_simp [hk] <;> ring
    have hp : (TateCoordinates.curve E).Nonsingular (sx b k x) (sy b k x y) := by
      simpa only [hx, hy] using H
    have hP : Point.some X Y H = Point.some (sx b k x) (sy b k x y) hp := by
      rw [Point.some.injEq]
      exact ⟨hx.symm, hy.symm⟩
    rw [hP]
    have heq := TateCoordinates.equation E hp
    rw [hA, hB] at heq
    have htate : y^2+(1-b)*x*y-b*y-x^3+b*x^2 = 0 := by
      apply (mul_eq_zero.mp (show (y^2+(1-b)*x*y-b*y-x^3+b*x^2)*k^6 = 0 by
        simp only [sx, sy, shortB, shortA, shift] at heq
        linear_combination heq)).resolve_right (pow_ne_zero _ hk)
    by_cases hxn : x = 0
    · have hycases : y = 0 ∨ y = b := by
        have hh : y*(y-b)=0 := by rw [hxn] at htate; linear_combination htate
        exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp
      rcases hycases with hyz | hyb
      · have hleft : Point.some (sx b k x) (sy b k x y) hp = T := by
          change Point.some _ _ hp = Point.some _ _ hT
          rw [Point.some.injEq, hxn, hyz]
          exact ⟨rfl, rfl⟩
        rw [hleft]
        have hslope : (TateCoordinates.curve E).slope (sx b k 0) (sx b k 0)
            (sy b k 0 0) (sy b k 0 0) = (1-b)/2*k := by
          have hnonneg : sy b k 0 0 ≠ -(sy b k 0 0) := by
            intro hh
            have hz : b*k^3 = 0 := by dsimp [sy] at hh; linear_combination -hh
            exact (mul_ne_zero hb (pow_ne_zero _ hk)) hz
          rw [slope_of_Y_ne rfl (by simpa only [TateCoordinates.negY_short] using hnonneg)]
          obtain ⟨a1, a2, _, a4, _⟩ := TateCoordinates.coefficients E
          rw [TateCoordinates.negY_short, a1, a2, a4, hA]
          dsimp [sx, sy, shortA]
          field_simp [hb, hk] <;> ring
        obtain ⟨h2, hh⟩ := TateCoordinates.add_coords E (h := hT) (h' := hT)
          (fun h => by
            have hz : b*k^3 = 0 := by have hy := h.2; dsimp [sy] at hy; linear_combination -hy
            exact (mul_ne_zero hb (pow_ne_zero _ hk)) hz) hslope
        have h2x : ((1-b)/2*k)^2-sx b k 0-sx b k 0 = sx b k b := by
          unfold sx shift
          ring
        have h2y :
            ((1-b)/2*k)*(sx b k 0-(((1-b)/2*k)^2-sx b k 0-sx b k 0))-sy b k 0 0 =
              sy b k b (b^2) := by
          rw [h2x]
          unfold sx sy
          ring
        have h2' : (TateCoordinates.curve E).Nonsingular (sx b k b) (sy b k b (b^2)) := by
          rw [← h2y, ← h2x]
          exact h2
        have hsum : T+T = Point.some _ _ h2' := by
          change Point.some _ _ hT + Point.some _ _ hT = _
          rw [hh, Point.some.injEq]
          exact ⟨h2x, h2y⟩
        rw [hsum]
        exact move_row one_ne_zero one_ne_zero (neg_ne_zero.mpr hb)
          (ha 0 0 hT) (ha b (b^2) h2') (tate_torsion b)
      · have hn : (TateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 b) := by
          simpa only [hxn, hyb] using hp
        have hleft : Point.some (sx b k x) (sy b k x y) hp = Point.some _ _ hn := by
          rw [Point.some.injEq, hxn, hyb]
          exact ⟨rfl, rfl⟩
        rw [hleft]
        have hsum : Point.some _ _ hn + T = 0 := by
          change Point.some _ _ hn + Point.some _ _ hT = 0
          apply Point.add_of_Y_eq rfl
          rw [TateCoordinates.negY_short]
          unfold sy
          ring
        rw [hsum]
        exact move_row one_ne_zero (pow_ne_zero _ hk) (neg_ne_zero.mpr (pow_ne_zero _ hb))
          (ha 0 b hn) h0 (tate_neg_torsion b)
    · have hxx : sx b k x ≠ sx b k 0 := by
        intro h
        have hm : x*k^2 = 0 := by unfold sx at h; linear_combination h
        exact (mul_ne_zero hxn (pow_ne_zero _ hk)) hm
      let m := (y/x+(1-b)/2)*k
      have hs : (TateCoordinates.curve E).slope (sx b k x) (sx b k 0) (sy b k x y)
          (sy b k 0 0) = m := by
        rw [slope_of_X_ne hxx]
        dsimp [sx, sy, m]
        field_simp [hxn, hxx, hk] <;> ring
      obtain ⟨h3, hh⟩ := TateCoordinates.add_coords E (h := hp) (h' := hT)
        (fun h => hxx h.1) hs
      have h3x : m^2-sx b k x-sx b k 0 = sx b k (xadd b x y) := by
        have hlam : (y/x)*x = y := div_mul_cancel₀ _ hxn
        have hnew : xadd b x y*x^2 = b*y := div_mul_cancel₀ _ (pow_ne_zero 2 hxn)
        apply mul_right_cancel₀ (pow_ne_zero 2 hxn)
        dsimp only [m, sx, shift]
        linear_combination k^2*htate + (k^2*((y/x)*x+y+(1-b)*x))*hlam - k^2*hnew
      have h3y : m*(sx b k x-(m^2-sx b k x-sx b k 0))-sy b k x y =
          sy b k (xadd b x y) (yadd b x y) := by
        rw [h3x]
        dsimp [m, sx, sy, yadd]
        field_simp [hxn] <;> ring
      have h3' : (TateCoordinates.curve E).Nonsingular (sx b k (xadd b x y))
          (sy b k (xadd b x y) (yadd b x y)) := by
        rw [← h3y, ← h3x]
        exact h3
      have hsum : Point.some _ _ hp + T = Point.some _ _ h3' := by
        change Point.some _ _ hp + Point.some _ _ hT = _
        rw [hh, Point.some.injEq]
        exact ⟨h3x, h3y⟩
      rw [hsum]
      have ht := trans_affine b x y hxn htate
      have hf : factor b x y ≠ 0 := by
        intro hf
        rw [hf, zero_smul] at ht
        change affine x y ᵥ* U.val = 0 at ht
        have eq := congrArg (fun v : F → K => v ᵥ* (U⁻¹).val) ht
        rw [vecMul_vecMul, show U.val * (U⁻¹).val = 1 from congrArg Units.val (mul_inv_cancel U),
          vecMul_one, zero_vecMul] at eq
        exact one_ne_zero (congrFun eq 0)
      exact move_row one_ne_zero one_ne_zero hf (ha x y hp) (ha _ _ h3') ht

set_option maxHeartbeats 1000000 in
private lemma exists_projective_change (E : RatEllipticCurve) (b k : K)
    (hb : b ≠ 0) (hk : k ≠ 0) (hA : (E.A : K) = shortA b*k^4)
    (hB : (E.B : K) = shortB b*k^6)
    (hT : (TateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 0)) :
    ∃ L C : GL F K, translates E (Point.some _ _ hT) L ∧ intertwines E L C := by
  let D := GeneralLinearGroup.mkOfDetNeZero (coordinateChange b k) (coordinate_det b k hk)
  let U := GeneralLinearGroup.mkOfDetNeZero (TateAlgebra.trans b) (trans_det b hb)
  let Q := GeneralLinearGroup.mkOfDetNeZero (quadChange b k) (quad_det b k hk)
  let V := GeneralLinearGroup.mkOfDetNeZero (transQ b) (transQ_det b hb)
  let L := D⁻¹*U*D
  let C := Q*V*Q⁻¹
  refine ⟨L, C, geometric_translation E b k hb hk hA hB hT, ?_⟩
  have hq (x : F → K) :
      pfaffians (pencil E (x ᵥ* D.val)) = Q.val *ᵥ quad b x := by
    rw [pfaffians_pencil, hA, hB]
    exact change_quad b k x
  intro v
  let x := v ᵥ* (D⁻¹).val
  have hx : x ᵥ* D.val = v := by
    rw [show x = v ᵥ* (D⁻¹).val from rfl, vecMul_vecMul,
      show (D⁻¹).val * D.val = 1 from congrArg Units.val (inv_mul_cancel D), vecMul_one]
  have hv : v ᵥ* L.val = (x ᵥ* U.val) ᵥ* D.val := by
    simp only [x, L, Units.val_mul, vecMul_vecMul, Matrix.mul_assoc]
  calc
    _ = Q.val *ᵥ quad b (x ᵥ* U.val) := by rw [hv, hq]
    _ = Q.val *ᵥ V.val *ᵥ quad b x := by
      rw [show quad b (x ᵥ* U.val) = V.val *ᵥ quad b x from trans_quad b x]
    _ = C.val *ᵥ pfaffians (pencil E v) := by
      rw [← hx, hq]
      change _ = (Q.val * V.val * (Q⁻¹).val) *ᵥ (Q.val *ᵥ quad b x)
      simp only [mulVec_mulVec]
      rw [Matrix.mul_assoc (Q.val * V.val),
        show (Q⁻¹).val * Q.val = 1 from congrArg Units.val (inv_mul_cancel Q), mul_one]

set_option maxHeartbeats 1500000 in
private lemma all_translations :
    ∀ (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point),
      (5 : ℤ) • T = 0 → ∃ L C : GL F K, translates E T L ∧ intertwines E L C := by
  intro E T hT
  cases T with
  | zero =>
    refine ⟨1, 1, ?_, ?_⟩
    · intro P
      refine ⟨1, one_ne_zero, ?_⟩
      change embed E P ᵥ* (1 : M) = 1 • embed E (P+0)
      rw [vecMul_one, add_zero, one_smul]
    · intro x
      change pfaffians (pencil E (x ᵥ* (1 : M))) = 1 *ᵥ pfaffians (pencil E x)
      rw [vecMul_one, one_mulVec]
  | some p q h =>
    obtain ⟨k, b, hk, hb, hp, hq, hm⟩ := TateCoordinates.short_tate_parameters E h hT
    have hq0 : q ≠ 0 := by
      rw [hq]
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) two_ne_zero) (pow_ne_zero _ hk)
    have hA : (E.A : K) = shortA b*k^4 := by
      have hh := (div_eq_iff (mul_ne_zero two_ne_zero hq0)).mp hm
      rw [hp, hq] at hh
      unfold shortA shift
      linear_combination hh
    have hB : (E.B : K) = shortB b*k^6 := by
      have hh := TateCoordinates.equation E h
      rw [hp, hq, hA] at hh
      unfold shortB shift
      linear_combination -hh
    have hpx : sx b k 0 = p := by
      rw [hp]
      simp [sx, shift]
    have hqy : sy b k 0 0 = q := by
      rw [hq]
      simp [sy]
    have h' : (TateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 0) := by
      simpa only [hpx, hqy] using h
    have hh : Point.some p q h = Point.some _ _ h' := by
      rw [Point.some.injEq]
      exact ⟨hpx.symm, hqy.symm⟩
    rw [hh]
    exact exists_projective_change E b k hb hk hA hB h'

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1_H1


theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2.H2 :=
  OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1.main
    OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1_H1.all_translations
    OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1_H2.congruence_of_intertwines

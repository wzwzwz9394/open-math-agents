import OMAReductions.R_mo_481127_R3

-- Step mo-481127.R3.H1: hypothesis H1 of reduction mo-481127.R3
-- Credit: @ebastos

namespace Thue2x5_3y5

/-! ## Section 1: The maximal order R = Z[48^(1/5), 72^(1/5), 108^(1/5), 162^(1/5)] -/

structure R where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving DecidableEq

namespace R

lemma ext' {a b : R} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; simp_all

def zero : R := ⟨0, 0, 0, 0, 0⟩
def one : R := ⟨1, 0, 0, 0, 0⟩
def add (a b : R) : R := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def neg (a : R) : R := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩
def sub (a b : R) : R := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩

def mul (a b : R) : R :=
  ⟨ a.c0 * b.c0 + 6 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1),
    a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2),
    a.c0 * b.c2 + a.c2 * b.c0 + 2 * (a.c1 * b.c1) + 3 * (a.c3 * b.c4 + a.c4 * b.c3),
    a.c0 * b.c3 + a.c3 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1) + 3 * (a.c4 * b.c4),
    a.c0 * b.c4 + a.c4 * b.c0 + 2 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) ⟩

instance : Zero R := ⟨zero⟩
instance : One R := ⟨one⟩
instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : R).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : R).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : R).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : R).c4 = 0 := rfl
@[simp] lemma one_c0 : (1 : R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : R).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : R).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : R).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : R).c4 = 0 := rfl
@[simp] lemma add_c0 (a b : R) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : R) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : R) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma add_c3 (a b : R) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma add_c4 (a b : R) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] lemma neg_c0 (a : R) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : R) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : R) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : R) : (-a).c3 = -a.c3 := rfl
@[simp] lemma neg_c4 (a : R) : (-a).c4 = -a.c4 := rfl
@[simp] lemma sub_c0 (a b : R) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : R) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : R) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : R) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma sub_c4 (a b : R) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] lemma mul_c0 (a b : R) :
    (a * b).c0 = a.c0 * b.c0 + 6 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1) := rfl
@[simp] lemma mul_c1 (a b : R) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2) := rfl
@[simp] lemma mul_c2 (a b : R) :
    (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 + 2 * (a.c1 * b.c1) + 3 * (a.c3 * b.c4 + a.c4 * b.c3) := rfl
@[simp] lemma mul_c3 (a b : R) :
    (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1) + 3 * (a.c4 * b.c4) := rfl
@[simp] lemma mul_c4 (a b : R) :
    (a * b).c4 = a.c0 * b.c4 + a.c4 * b.c0 + 2 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl

instance : CommRing R where
  add_assoc a b c := by apply ext' <;> simp <;> ring
  zero_add a := by apply ext' <;> simp
  add_zero a := by apply ext' <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext' <;> simp
  add_comm a b := by apply ext' <;> simp <;> ring
  sub_eq_add_neg a b := by apply ext' <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply ext' <;> simp <;> ring
  zero_mul a := by apply ext' <;> simp
  mul_zero a := by apply ext' <;> simp
  one_mul a := by apply ext' <;> simp
  mul_one a := by apply ext' <;> simp
  left_distrib a b c := by apply ext' <;> simp <;> ring
  right_distrib a b c := by apply ext' <;> simp <;> ring
  mul_comm a b := by apply ext' <;> simp <;> ring

lemma natCast_eq (n : ℕ) : (n : R) = ⟨n, 0, 0, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    apply ext' <;> simp

lemma intCast_eq (n : ℤ) : (n : R) = ⟨n, 0, 0, 0, 0⟩ := by
  cases n with
  | ofNat k =>
    simpa using natCast_eq k
  | negSucc k =>
    rw [Int.cast_negSucc, natCast_eq (k + 1)]
    apply ext' <;> simp
    omega

/-! ### Multiplication matrix and exact norm -/

def mulMatEntry (u : R) : Fin 5 → Fin 5 → ℤ
  | 0, 0 => u.c0 | 0, 1 => 6 * u.c4 | 0, 2 => 6 * u.c3 | 0, 3 => 6 * u.c2 | 0, 4 => 6 * u.c1
  | 1, 0 => u.c1 | 1, 1 => u.c0     | 1, 2 => 3 * u.c4 | 1, 3 => 3 * u.c3 | 1, 4 => 3 * u.c2
  | 2, 0 => u.c2 | 2, 1 => 2 * u.c1 | 2, 2 => u.c0     | 2, 3 => 3 * u.c4 | 2, 4 => 3 * u.c3
  | 3, 0 => u.c3 | 3, 1 => 2 * u.c2 | 3, 2 => 2 * u.c1 | 3, 3 => u.c0     | 3, 4 => 3 * u.c4
  | 4, 0 => u.c4 | 4, 1 => 2 * u.c3 | 4, 2 => 2 * u.c2 | 4, 3 => 2 * u.c1 | 4, 4 => u.c0

def mulMat (u : R) : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (mulMatEntry u)

def vec (u : R) : Fin 5 → ℤ := ![u.c0, u.c1, u.c2, u.c3, u.c4]

lemma mulMat_mulVec (u v : R) : (mulMat u).mulVec (vec v) = vec (u * v) := by
  ext i
  fin_cases i <;>
    simp [mulMat, mulMatEntry, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    ring

lemma mulMat_mul (u v : R) : mulMat (u * v) = mulMat u * mulMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mulMat, mulMatEntry, Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

lemma mulMat_one : mulMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat, mulMatEntry]

def normPoly (u : R) : ℤ :=
  u.c0^5 - 30*u.c0^3*u.c1*u.c4 - 30*u.c0^3*u.c2*u.c3
  + 60*u.c0^2*u.c1^2*u.c3 + 60*u.c0^2*u.c1*u.c2^2
  + 90*u.c0^2*u.c2*u.c4^2 + 90*u.c0^2*u.c3^2*u.c4
  - 120*u.c0*u.c1^3*u.c2 + 180*u.c0*u.c1^2*u.c4^2
  - 180*u.c0*u.c1*u.c2*u.c3*u.c4 - 180*u.c0*u.c1*u.c3^3
  - 180*u.c0*u.c2^3*u.c4 + 180*u.c0*u.c2^2*u.c3^2 - 270*u.c0*u.c3*u.c4^3
  + 48*u.c1^5 - 360*u.c1^3*u.c3*u.c4 + 360*u.c1^2*u.c2^2*u.c4
  + 360*u.c1^2*u.c2*u.c3^2 - 360*u.c1*u.c2^3*u.c3
  - 540*u.c1*u.c2*u.c4^3 + 540*u.c1*u.c3^2*u.c4^2
  + 72*u.c2^5 + 540*u.c2^2*u.c3*u.c4^2 - 540*u.c2*u.c3^3*u.c4
  + 108*u.c3^5 + 162*u.c4^5

private def det4 (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3
    + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
- M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3
    + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
+ M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3
    + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
- M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2
    + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0)

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℤ) : M.det = det4 M := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, det4]
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have ha00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have ha01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have ha02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have ha10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have ha11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have ha12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have ha20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have ha21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have ha22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have ha30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have ha31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have ha32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [hv0, hv1, hv2, hv3, hs0, hs1, hs2,
    ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32]
  ring

lemma det_mulMat (u : R) : (mulMat u).det = normPoly u := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_five, det_fin4, det4, Matrix.submatrix_apply]
  have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hs0 : Fin.succ (0 : Fin 4) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 4) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 4) = 3 := rfl
  have hs3 : Fin.succ (3 : Fin 4) = 4 := rfl
  have ha00 : (0 : Fin 5).succAbove 0 = 1 := rfl
  have ha01 : (0 : Fin 5).succAbove 1 = 2 := rfl
  have ha02 : (0 : Fin 5).succAbove 2 = 3 := rfl
  have ha03 : (0 : Fin 5).succAbove 3 = 4 := rfl
  have ha10 : (1 : Fin 5).succAbove 0 = 0 := rfl
  have ha11 : (1 : Fin 5).succAbove 1 = 2 := rfl
  have ha12 : (1 : Fin 5).succAbove 2 = 3 := rfl
  have ha13 : (1 : Fin 5).succAbove 3 = 4 := rfl
  have ha20 : (2 : Fin 5).succAbove 0 = 0 := rfl
  have ha21 : (2 : Fin 5).succAbove 1 = 1 := rfl
  have ha22 : (2 : Fin 5).succAbove 2 = 3 := rfl
  have ha23 : (2 : Fin 5).succAbove 3 = 4 := rfl
  have ha30 : (3 : Fin 5).succAbove 0 = 0 := rfl
  have ha31 : (3 : Fin 5).succAbove 1 = 1 := rfl
  have ha32 : (3 : Fin 5).succAbove 2 = 2 := rfl
  have ha33 : (3 : Fin 5).succAbove 3 = 4 := rfl
  have ha40 : (4 : Fin 5).succAbove 0 = 0 := rfl
  have ha41 : (4 : Fin 5).succAbove 1 = 1 := rfl
  have ha42 : (4 : Fin 5).succAbove 2 = 2 := rfl
  have ha43 : (4 : Fin 5).succAbove 3 = 3 := rfl
  simp only [hv0, hv1, hv2, hv3, hv4, hs0, hs1, hs2, hs3,
    ha00, ha01, ha02, ha03, ha10, ha11, ha12, ha13,
    ha20, ha21, ha22, ha23, ha30, ha31, ha32, ha33, ha40, ha41, ha42, ha43,
    mulMat, Matrix.of_apply, mulMatEntry, normPoly]
  ring

lemma normPoly_mul (u v : R) : normPoly (u * v) = normPoly u * normPoly v := by
  rw [← det_mulMat, ← det_mulMat, ← det_mulMat, mulMat_mul, Matrix.det_mul]

lemma normPoly_one : normPoly 1 = 1 := by
  rw [← det_mulMat, mulMat_one, Matrix.det_one]

lemma isUnit_of_normPoly_eq_one (u : R) (h : normPoly u = 1) : IsUnit u := by
  let A := (mulMat u).adjugate
  let v : R := ⟨A 0 0, A 1 0, A 2 0, A 3 0, A 4 0⟩
  have hv : vec v = fun i => A i 0 := by
    ext i; fin_cases i <;> rfl
  have hmul : u * v = 1 := by
    have h1 : vec (u * v) = vec 1 := by
      rw [← mulMat_mulVec, hv]
      have hadj := Matrix.mul_adjugate (mulMat u)
      ext i
      have hi := congrFun (congrFun hadj i) 0
      simp only [Matrix.mul_apply, det_mulMat, h, one_smul, Matrix.one_apply] at hi
      change ∑ j : Fin 5, mulMat u i j * A j 0 = vec 1 i
      rw [hi]
      fin_cases i <;> rfl
    apply ext'
    · exact congrFun h1 0
    · exact congrFun h1 1
    · exact congrFun h1 2
    · exact congrFun h1 3
    · exact congrFun h1 4
  exact ⟨⟨u, v, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

/-! ### Explicit units e1, e2 -/

def e1 : R := ⟨1, 1, 2, 2, 1⟩
def e1Inv : R := ⟨7, -4, 3, -1, -1⟩
def e2 : R := ⟨1, 6, 2, -3, -4⟩
def e2Inv : R := ⟨1477, 681, 628, 579, 534⟩

lemma e1_mul_inv : e1 * e1Inv = 1 := by decide
lemma e2_mul_inv : e2 * e2Inv = 1 := by decide
lemma normPoly_e1 : normPoly e1 = 1 := by decide
lemma normPoly_e2 : normPoly e2 = 1 := by decide

def e1U : Rˣ := ⟨e1, e1Inv, e1_mul_inv, by rw [mul_comm]; exact e1_mul_inv⟩
def e2U : Rˣ := ⟨e2, e2Inv, e2_mul_inv, by rw [mul_comm]; exact e2_mul_inv⟩

end R

/-! ## Section 2: Complex embeddings, Parseval, and logarithmic bounds -/

noncomputable section Embeddings

def r2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 5)
def r3 : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 5)

lemma r2_pos : 0 < r2 := Real.rpow_pos_of_pos (by norm_num) _
lemma r3_pos : 0 < r3 := Real.rpow_pos_of_pos (by norm_num) _

lemma r2_pow5 : r2 ^ 5 = 2 := by
  unfold r2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma r3_pow5 : r3 ^ 5 = 3 := by
  unfold r3
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

def b0 : ℝ := 1
def b1 : ℝ := r2 ^ 4 * r3
def b2 : ℝ := r2 ^ 3 * r3 ^ 2
def b3 : ℝ := r2 ^ 2 * r3 ^ 3
def b4 : ℝ := r2 * r3 ^ 4

lemma b1_pos : 0 < b1 := by unfold b1; positivity [r2_pos, r3_pos]
lemma b2_pos : 0 < b2 := by unfold b2; positivity [r2_pos, r3_pos]
lemma b3_pos : 0 < b3 := by unfold b3; positivity [r2_pos, r3_pos]
lemma b4_pos : 0 < b4 := by unfold b4; positivity [r2_pos, r3_pos]

lemma b1_pow5 : b1 ^ 5 = 48 := by
  unfold b1
  calc (r2 ^ 4 * r3) ^ 5 = (r2 ^ 5) ^ 4 * (r3 ^ 5) := by ring
    _ = 2 ^ 4 * 3 := by rw [r2_pow5, r3_pow5]
    _ = 48 := by norm_num

lemma b2_pow5 : b2 ^ 5 = 72 := by
  unfold b2
  calc (r2 ^ 3 * r3 ^ 2) ^ 5 = (r2 ^ 5) ^ 3 * (r3 ^ 5) ^ 2 := by ring
    _ = 2 ^ 3 * 3 ^ 2 := by rw [r2_pow5, r3_pow5]
    _ = 72 := by norm_num

lemma b3_pow5 : b3 ^ 5 = 108 := by
  unfold b3
  calc (r2 ^ 2 * r3 ^ 3) ^ 5 = (r2 ^ 5) ^ 2 * (r3 ^ 5) ^ 3 := by ring
    _ = 2 ^ 2 * 3 ^ 3 := by rw [r2_pow5, r3_pow5]
    _ = 108 := by norm_num

lemma b4_pow5 : b4 ^ 5 = 162 := by
  unfold b4
  calc (r2 * r3 ^ 4) ^ 5 = (r2 ^ 5) * (r3 ^ 5) ^ 4 := by ring
    _ = 2 * 3 ^ 4 := by rw [r2_pow5, r3_pow5]
    _ = 162 := by norm_num

lemma b1_mul_b1 : b1 * b1 = 2 * b2 := by
  unfold b1 b2; linear_combination (r2 ^ 3 * r3 ^ 2) * r2_pow5
lemma b1_mul_b2 : b1 * b2 = 2 * b3 := by
  unfold b1 b2 b3; linear_combination (r2 ^ 2 * r3 ^ 3) * r2_pow5
lemma b1_mul_b3 : b1 * b3 = 2 * b4 := by
  unfold b1 b3 b4; linear_combination (r2 * r3 ^ 4) * r2_pow5
lemma b1_mul_b4 : b1 * b4 = 6 := by
  unfold b1 b4; calc r2 ^ 4 * r3 * (r2 * r3 ^ 4) = r2 ^ 5 * r3 ^ 5 := by ring
    _ = 6 := by rw [r2_pow5, r3_pow5]; norm_num
lemma b2_mul_b2 : b2 * b2 = 2 * b4 := by
  unfold b2 b4; linear_combination (r2 * r3 ^ 4) * r2_pow5
lemma b2_mul_b3 : b2 * b3 = 6 := by
  unfold b2 b3; calc r2 ^ 3 * r3 ^ 2 * (r2 ^ 2 * r3 ^ 3) = r2 ^ 5 * r3 ^ 5 := by ring
    _ = 6 := by rw [r2_pow5, r3_pow5]; norm_num
lemma b2_mul_b4 : b2 * b4 = 3 * b1 := by
  unfold b1 b2 b4; linear_combination (r2 ^ 4 * r3) * r3_pow5
lemma b3_mul_b3 : b3 * b3 = 3 * b1 := by
  unfold b1 b3; linear_combination (r2 ^ 4 * r3) * r3_pow5
lemma b3_mul_b4 : b3 * b4 = 3 * b2 := by
  unfold b2 b3 b4; linear_combination (r2 ^ 3 * r3 ^ 2) * r3_pow5
lemma b4_mul_b4 : b4 * b4 = 3 * b3 := by
  unfold b3 b4; linear_combination (r2 ^ 2 * r3 ^ 3) * r3_pow5

def c5 : ℝ := (Real.sqrt 5 - 1) / 4
def s5 : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
def zeta : ℂ := ⟨c5, s5⟩

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma c5_sq_add_s5_sq : c5 ^ 2 + s5 ^ 2 = 1 := by
  unfold c5 s5
  have hpos : 0 ≤ 10 + 2 * Real.sqrt 5 := by positivity
  have hsq : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 := Real.sq_sqrt hpos
  linear_combination (1 / 16 : ℝ) * sqrt5_sq + (1 / 16 : ℝ) * hsq

lemma c5_quad : 4 * c5 ^ 2 + 2 * c5 - 1 = 0 := by
  unfold c5
  linear_combination (1 / 4 : ℝ) * sqrt5_sq

lemma zeta_pow5 : zeta ^ 5 = 1 := by
  have h1 : s5 ^ 2 = 1 - c5 ^ 2 := by linarith [c5_sq_add_s5_sq]
  apply Complex.ext
  · simp only [zeta, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
    linear_combination (5 * c5 * (s5 ^ 2 + (1 - c5 ^ 2)) - 10 * c5 ^ 3) * h1
      + ((c5 - 1) * (4 * c5 ^ 2 + 2 * c5 - 1)) * c5_quad
  · simp only [zeta, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    linear_combination (s5 * (-10 * c5 ^ 2 + s5 ^ 2 + (1 - c5 ^ 2))) * h1
      + (s5 * (4 * c5 ^ 2 - 2 * c5 - 1)) * c5_quad

lemma zeta_ne_one : zeta ≠ 1 := by
  intro h
  have hre : c5 = 1 := by simpa [zeta] using congrArg Complex.re h
  have hq := c5_quad
  rw [hre] at hq
  norm_num at hq

lemma zeta_sum : 1 + zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4 = 0 := by
  have h : (zeta - 1) * (1 + zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4) = 0 := by
    linear_combination zeta_pow5
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zeta_ne_one)

lemma star_zeta : star zeta = zeta ^ 4 := by
  have hmul : zeta * star zeta = 1 := by
    apply Complex.ext
    · simp [zeta]; ring_nf; exact c5_sq_add_s5_sq
    · simp [zeta]; ring
  have h1 : zeta * star zeta = zeta * zeta ^ 4 := by
    rw [hmul]; linear_combination -zeta_pow5
  have hz : zeta ≠ 0 := by
    intro h0
    have : (0 : ℂ) = 1 := by simpa [h0] using zeta_pow5
    exact zero_ne_one this
  exact mul_left_cancel₀ hz h1

def σ0R (u : R) : ℝ := u.c0 + u.c1 * b1 + u.c2 * b2 + u.c3 * b3 + u.c4 * b4

lemma σ0R_one : σ0R 1 = 1 := by simp [σ0R]

lemma σ0R_mul (u v : R) : σ0R (u * v) = σ0R u * σ0R v := by
  simp only [σ0R, R.mul_c0, R.mul_c1, R.mul_c2, R.mul_c3, R.mul_c4]
  push_cast
  linear_combination
    -(u.c1 * v.c1 : ℝ) * b1_mul_b1 - (u.c1 * v.c2 + u.c2 * v.c1 : ℝ) * b1_mul_b2
    - (u.c1 * v.c3 + u.c3 * v.c1 : ℝ) * b1_mul_b3 - (u.c1 * v.c4 + u.c4 * v.c1 : ℝ) * b1_mul_b4
    - (u.c2 * v.c2 : ℝ) * b2_mul_b2 - (u.c2 * v.c3 + u.c3 * v.c2 : ℝ) * b2_mul_b3
    - (u.c2 * v.c4 + u.c4 * v.c2 : ℝ) * b2_mul_b4 - (u.c3 * v.c3 : ℝ) * b3_mul_b3
    - (u.c3 * v.c4 + u.c4 * v.c3 : ℝ) * b3_mul_b4 - (u.c4 * v.c4 : ℝ) * b4_mul_b4

def σ (k : Fin 5) (u : R) : ℂ :=
  (u.c0 : ℂ) + (u.c1 : ℂ) * (zeta ^ (k : ℕ) * (b1 : ℂ))
  + (u.c2 : ℂ) * (zeta ^ (2 * (k : ℕ)) * (b2 : ℂ))
  + (u.c3 : ℂ) * (zeta ^ (3 * (k : ℕ)) * (b3 : ℂ))
  + (u.c4 : ℂ) * (zeta ^ (4 * (k : ℕ)) * (b4 : ℂ))

lemma σ_zero (u : R) : σ 0 u = (σ0R u : ℂ) := by
  simp [σ, σ0R]

lemma zeta_pow_mul5 (k : ℕ) : zeta ^ (5 * k) = 1 := by
  rw [pow_mul, zeta_pow5, one_pow]

lemma σ_mul (k : Fin 5) (u v : R) : σ k (u * v) = σ k u * σ k v := by
  let z : ℂ := zeta ^ (k : ℕ)
  have hz5 : z ^ 5 = 1 := by
    change (zeta ^ (k : ℕ)) ^ 5 = 1
    rw [← pow_mul, mul_comm, zeta_pow_mul5]
  have hb11 : (b1 : ℂ) * b1 = 2 * b2 := by exact_mod_cast b1_mul_b1
  have hb12 : (b1 : ℂ) * b2 = 2 * b3 := by exact_mod_cast b1_mul_b2
  have hb13 : (b1 : ℂ) * b3 = 2 * b4 := by exact_mod_cast b1_mul_b3
  have hb14 : (b1 : ℂ) * b4 = 6 := by exact_mod_cast b1_mul_b4
  have hb22 : (b2 : ℂ) * b2 = 2 * b4 := by exact_mod_cast b2_mul_b2
  have hb23 : (b2 : ℂ) * b3 = 6 := by exact_mod_cast b2_mul_b3
  have hb24 : (b2 : ℂ) * b4 = 3 * b1 := by exact_mod_cast b2_mul_b4
  have hb33 : (b3 : ℂ) * b3 = 3 * b1 := by exact_mod_cast b3_mul_b3
  have hb34 : (b3 : ℂ) * b4 = 3 * b2 := by exact_mod_cast b3_mul_b4
  have hb44 : (b4 : ℂ) * b4 = 3 * b3 := by exact_mod_cast b4_mul_b4
  have hσ : ∀ w : R, σ k w =
      (w.c0 : ℂ) + w.c1 * (z * b1) + w.c2 * (z ^ 2 * b2) + w.c3 * (z ^ 3 * b3) + w.c4 * (z ^ 4 * b4) := by
    intro w
    simp only [σ, z, ← pow_mul, mul_comm]
  rw [hσ (u * v), hσ u, hσ v]
  simp only [R.mul_c0, R.mul_c1, R.mul_c2, R.mul_c3, R.mul_c4]
  push_cast
  linear_combination
    -(u.c1 * v.c1 : ℂ) * z ^ 2 * hb11
    - (u.c1 * v.c2 + u.c2 * v.c1 : ℂ) * z ^ 3 * hb12
    - (u.c1 * v.c3 + u.c3 * v.c1 : ℂ) * z ^ 4 * hb13
    - (u.c1 * v.c4 + u.c4 * v.c1 : ℂ) * (z ^ 5 * hb14 + 6 * hz5)
    - (u.c2 * v.c2 : ℂ) * z ^ 4 * hb22
    - (u.c2 * v.c3 + u.c3 * v.c2 : ℂ) * (z ^ 5 * hb23 + 6 * hz5)
    - (u.c2 * v.c4 + u.c4 * v.c2 : ℂ) * (z ^ 6 * hb24 + 3 * b1 * z * hz5)
    - (u.c3 * v.c3 : ℂ) * (z ^ 6 * hb33 + 3 * b1 * z * hz5)
    - (u.c3 * v.c4 + u.c4 * v.c3 : ℂ) * (z ^ 7 * hb34 + 3 * b2 * z ^ 2 * hz5)
    - (u.c4 * v.c4 : ℂ) * (z ^ 8 * hb44 + 3 * b3 * z ^ 3 * hz5)

lemma star_zeta_pow (k : ℕ) : star (zeta ^ k) = zeta ^ (4 * k) := by
  rw [star_pow, star_zeta, ← pow_mul]

lemma zeta_pow_mod5 (n : ℕ) : zeta ^ n = zeta ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, zeta_pow_mul5, one_mul]

lemma σ_four (u : R) : σ 4 u = star (σ 1 u) := by
  have hs1 : star zeta = zeta ^ 4 := star_zeta
  have hs2 : star (zeta ^ 2) = zeta ^ 3 := by
    rw [star_zeta_pow, zeta_pow_mod5]
  have hs3 : star (zeta ^ 3) = zeta ^ 2 := by
    rw [star_zeta_pow, zeta_pow_mod5]
  have hs4 : star (zeta ^ 4) = zeta := by
    rw [star_zeta_pow, zeta_pow_mod5, pow_one]
  have hsr : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
  have hsi : ∀ x : ℤ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [Complex.star_def, map_intCast]
  have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
  simp only [σ, hv4, hv1, star_add, star_mul, hsr, hsi, pow_one, mul_one]
  rw [hs1, hs2, hs3, hs4]
  have h8 : zeta ^ (2 * 4) = zeta ^ 3 := by rw [zeta_pow_mod5]
  have h12 : zeta ^ (3 * 4) = zeta ^ 2 := by rw [zeta_pow_mod5]
  have h16 : zeta ^ (4 * 4) = zeta := by rw [zeta_pow_mod5, pow_one]
  rw [h8, h12, h16]
  ring

lemma σ_three (u : R) : σ 3 u = star (σ 2 u) := by
  have hs2 : star (zeta ^ 2) = zeta ^ 3 := by rw [star_zeta_pow, zeta_pow_mod5]
  have hs4 : star (zeta ^ (2 * 2)) = zeta := by rw [star_zeta_pow, zeta_pow_mod5, pow_one]
  have hs6 : star (zeta ^ (3 * 2)) = zeta ^ 4 := by rw [star_zeta_pow, zeta_pow_mod5]
  have hs8 : star (zeta ^ (4 * 2)) = zeta ^ 2 := by rw [star_zeta_pow, zeta_pow_mod5]
  have hsr : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
  have hsi : ∀ x : ℤ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [Complex.star_def, map_intCast]
  have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  simp only [σ, hv3, hv2, star_add, star_mul, hsr, hsi]
  rw [hs2, hs4, hs6, hs8]
  have h6 : zeta ^ (2 * 3) = zeta := by rw [zeta_pow_mod5, pow_one]
  have h9 : zeta ^ (3 * 3) = zeta ^ 4 := by rw [zeta_pow_mod5]
  have h12 : zeta ^ (4 * 3) = zeta ^ 2 := by rw [zeta_pow_mod5]
  rw [h6, h9, h12]
  ring

/-! ### Vandermonde diagonalization: exact norm = product of embeddings, and Parseval -/

def basisR : Fin 5 → ℝ := ![b0, b1, b2, b3, b4]

def Vmat : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun k j => zeta ^ ((j : ℕ) * (k : ℕ)) * (basisR j : ℂ)

lemma sum_zeta_pow (d : ℕ) (hd : d % 5 ≠ 0) :
    1 + zeta ^ d + zeta ^ (2 * d) + zeta ^ (3 * d) + zeta ^ (4 * d) = 0 := by
  have hmod : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  have h0 : zeta ^ d = zeta ^ (d % 5) := zeta_pow_mod5 d
  have h2 : zeta ^ (2 * d) = zeta ^ ((2 * (d % 5)) % 5) := by
    rw [zeta_pow_mod5, Nat.mul_mod 2 d]
  have h3 : zeta ^ (3 * d) = zeta ^ ((3 * (d % 5)) % 5) := by
    rw [zeta_pow_mod5, Nat.mul_mod 3 d]
  have h4 : zeta ^ (4 * d) = zeta ^ ((4 * (d % 5)) % 5) := by
    rw [zeta_pow_mod5, Nat.mul_mod 4 d]
  rw [h0, h2, h3, h4]
  rcases hmod with h | h | h | h <;> rw [h] <;>
    linear_combination zeta_sum

lemma Vmat_conjTranspose_mul_Vmat :
    Vmat.conjTranspose * Vmat = Matrix.diagonal (fun j : Fin 5 => (5 : ℂ) * (basisR j : ℂ) ^ 2) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vmat, Matrix.of_apply,
    Matrix.diagonal_apply]
  have hterm : ∀ k : Fin 5,
      star (zeta ^ ((i : ℕ) * (k : ℕ)) * (basisR i : ℂ)) *
      (zeta ^ ((j : ℕ) * (k : ℕ)) * (basisR j : ℂ)) =
      zeta ^ ((4 * (i : ℕ) + (j : ℕ)) * (k : ℕ)) * ((basisR i : ℂ) * (basisR j : ℂ)) := by
    intro k
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_zeta_pow]
    have hmul : zeta ^ (4 * ((i : ℕ) * (k : ℕ))) * zeta ^ ((j : ℕ) * (k : ℕ)) =
        zeta ^ ((4 * (i : ℕ) + (j : ℕ)) * (k : ℕ)) := by
      rw [← pow_add]; congr 1; ring
    calc (basisR i : ℂ) * zeta ^ (4 * ((i : ℕ) * (k : ℕ))) * (zeta ^ ((j : ℕ) * (k : ℕ)) * (basisR j : ℂ))
        = (zeta ^ (4 * ((i : ℕ) * (k : ℕ))) * zeta ^ ((j : ℕ) * (k : ℕ))) * ((basisR i : ℂ) * (basisR j : ℂ)) := by ring
      _ = zeta ^ ((4 * (i : ℕ) + (j : ℕ)) * (k : ℕ)) * ((basisR i : ℂ) * (basisR j : ℂ)) := by rw [hmul]
  have hsum : (∑ k : Fin 5, star (zeta ^ ((i : ℕ) * (k : ℕ)) * (basisR i : ℂ)) *
      (zeta ^ ((j : ℕ) * (k : ℕ)) * (basisR j : ℂ))) =
      (1 + zeta ^ (4 * (i : ℕ) + (j : ℕ)) + zeta ^ (2 * (4 * (i : ℕ) + (j : ℕ))) +
       zeta ^ (3 * (4 * (i : ℕ) + (j : ℕ))) + zeta ^ (4 * (4 * (i : ℕ) + (j : ℕ)))) *
      ((basisR i : ℂ) * (basisR j : ℂ)) := by
    calc (∑ k : Fin 5, star (zeta ^ ((i : ℕ) * (k : ℕ)) * (basisR i : ℂ)) *
          (zeta ^ ((j : ℕ) * (k : ℕ)) * (basisR j : ℂ)))
        = ∑ k : Fin 5, zeta ^ ((4 * (i : ℕ) + (j : ℕ)) * (k : ℕ)) * ((basisR i : ℂ) * (basisR j : ℂ)) :=
          Finset.sum_congr rfl fun k _ => hterm k
      _ = (∑ k : Fin 5, zeta ^ ((4 * (i : ℕ) + (j : ℕ)) * (k : ℕ))) * ((basisR i : ℂ) * (basisR j : ℂ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 + zeta ^ (4 * (i : ℕ) + (j : ℕ)) + zeta ^ (2 * (4 * (i : ℕ) + (j : ℕ))) +
           zeta ^ (3 * (4 * (i : ℕ) + (j : ℕ))) + zeta ^ (4 * (4 * (i : ℕ) + (j : ℕ)))) *
          ((basisR i : ℂ) * (basisR j : ℂ)) := by
          congr 1
          rw [Fin.sum_univ_five]
          have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
          have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
          have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
          have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
          have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
          rw [hv0, hv1, hv2, hv3, hv4]
          simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
          have hm2 : (4 * (i : ℕ) + (j : ℕ)) * 2 = 2 * (4 * (i : ℕ) + (j : ℕ)) := by ring
          have hm3 : (4 * (i : ℕ) + (j : ℕ)) * 3 = 3 * (4 * (i : ℕ) + (j : ℕ)) := by ring
          have hm4 : (4 * (i : ℕ) + (j : ℕ)) * 4 = 4 * (4 * (i : ℕ) + (j : ℕ)) := by ring
          rw [hm2, hm3, hm4]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hd : 4 * (i : ℕ) + (i : ℕ) = 5 * (i : ℕ) := by ring
    rw [hd, zeta_pow_mul5]
    have h2 : zeta ^ (2 * (5 * (i : ℕ))) = 1 := by rw [← mul_assoc, mul_comm 2 5, mul_assoc, zeta_pow_mul5]
    have h3 : zeta ^ (3 * (5 * (i : ℕ))) = 1 := by rw [← mul_assoc, mul_comm 3 5, mul_assoc, zeta_pow_mul5]
    have h4 : zeta ^ (4 * (5 * (i : ℕ))) = 1 := by rw [← mul_assoc, mul_comm 4 5, mul_assoc, zeta_pow_mul5]
    rw [h2, h3, h4]; ring
  · simp only [hij, ↓reduceIte]
    have hd : (4 * (i : ℕ) + (j : ℕ)) % 5 ≠ 0 := by
      have hi := i.isLt; have hj := j.isLt
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      omega
    rw [sum_zeta_pow _ hd, zero_mul]

lemma Vmat_det_ne_zero : Vmat.det ≠ 0 := by
  intro h0
  have h1 : (Vmat.conjTranspose * Vmat).det = 0 := by
    rw [Matrix.det_mul, h0, mul_zero]
  rw [Vmat_conjTranspose_mul_Vmat, Matrix.det_diagonal] at h1
  simp only [Fin.prod_univ_five, basisR, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, b0] at h1
  have hne : (5 : ℂ) ≠ 0 := by norm_num
  have hb1 : (b1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b1_pos.ne'
  have hb2 : (b2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b2_pos.ne'
  have hb3 : (b3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b3_pos.ne'
  have hb4 : (b4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b4_pos.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by simp [hne]) (mul_ne_zero hne (pow_ne_zero 2 hb1)))
    (mul_ne_zero hne (pow_ne_zero 2 hb2)))
    (mul_ne_zero hne (pow_ne_zero 2 hb3)))
    (mul_ne_zero hne (pow_ne_zero 2 hb4)) h1

def basisElem : Fin 5 → R :=
  ![⟨1,0,0,0,0⟩, ⟨0,1,0,0,0⟩, ⟨0,0,1,0,0⟩, ⟨0,0,0,1,0⟩, ⟨0,0,0,0,1⟩]

lemma Vmat_mul_mulMat (u : R) :
    Vmat * (R.mulMat u).map (Int.cast : ℤ → ℂ) = Matrix.diagonal (fun k => σ k u) * Vmat := by
  ext k j
  have hcol : (∑ i : Fin 5, Vmat k i * ((R.mulMat u i j : ℤ) : ℂ)) = σ k (u * basisElem j) := by
    fin_cases j <;>
      simp [Vmat, R.mulMat, R.mulMatEntry, basisElem, σ, basisR, b0, Fin.sum_univ_five] <;> ring
  have hσb : σ k (basisElem j) = Vmat k j := by
    fin_cases j <;> simp [Vmat, basisElem, σ, basisR, b0]
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [hcol, σ_mul, hσb]

lemma normPoly_eq_prod_σ (u : R) :
    (R.normPoly u : ℝ) = σ0R u * Complex.normSq (σ 1 u) * Complex.normSq (σ 2 u) := by
  have hdet : Vmat.det * ((R.mulMat u).map (Int.cast : ℤ → ℂ)).det =
      (Matrix.diagonal (fun k => σ k u)).det * Vmat.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, Vmat_mul_mulMat]
  rw [mul_comm _ Vmat.det] at hdet
  have hcancel := mul_left_cancel₀ Vmat_det_ne_zero hdet
  have hmap : ((R.mulMat u).map (Int.cast : ℤ → ℂ)).det = (R.normPoly u : ℂ) := by
    change ((Int.castRingHom ℂ).mapMatrix (R.mulMat u)).det = (Int.castRingHom ℂ) (R.normPoly u)
    rw [← RingHom.map_det, R.det_mulMat]
  rw [hmap, Matrix.det_diagonal, Fin.prod_univ_five, σ_zero, σ_three, σ_four] at hcancel
  have h14 : σ 1 u * star (σ 1 u) = (Complex.normSq (σ 1 u) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have h23 : σ 2 u * star (σ 2 u) = (Complex.normSq (σ 2 u) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hprod : (σ0R u : ℂ) * σ 1 u * σ 2 u * star (σ 2 u) * star (σ 1 u) =
      ((σ0R u * Complex.normSq (σ 1 u) * Complex.normSq (σ 2 u) : ℝ) : ℂ) := by
    push_cast
    calc (σ0R u : ℂ) * σ 1 u * σ 2 u * star (σ 2 u) * star (σ 1 u)
        = (σ0R u : ℂ) * (σ 1 u * star (σ 1 u)) * (σ 2 u * star (σ 2 u)) := by ring
      _ = (σ0R u : ℂ) * (Complex.normSq (σ 1 u) : ℂ) * (Complex.normSq (σ 2 u) : ℂ) := by
        rw [h14, h23]
  rw [hprod] at hcancel
  exact_mod_cast hcancel

lemma parseval (u : R) :
    (σ0R u) ^ 2 + 2 * Complex.normSq (σ 1 u) + 2 * Complex.normSq (σ 2 u) =
    5 * ((u.c0 : ℝ) ^ 2 + b1 ^ 2 * (u.c1 : ℝ) ^ 2 + b2 ^ 2 * (u.c2 : ℝ) ^ 2 +
         b3 ^ 2 * (u.c3 : ℝ) ^ 2 + b4 ^ 2 * (u.c4 : ℝ) ^ 2) := by
  let v : Fin 5 → ℂ := fun j => (R.vec u j : ℂ)
  have hVv : ∀ k : Fin 5, (Vmat.mulVec v) k = σ k u := by
    intro k
    simp [Vmat, v, R.vec, Matrix.mulVec, dotProduct, Fin.sum_univ_five, σ, basisR, b0]
    ring
  have hlhs : ∑ k : Fin 5, star ((Vmat.mulVec v) k) * (Vmat.mulVec v) k =
      (( (σ0R u) ^ 2 + 2 * Complex.normSq (σ 1 u) + 2 * Complex.normSq (σ 2 u) : ℝ) : ℂ) := by
    have hmul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hmulR : star (σ0R u : ℂ) * (σ0R u : ℂ) = ((σ0R u) ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; ring
    simp only [hVv, Fin.sum_univ_five, σ_zero, σ_three, σ_four, star_star, hmulR]
    rw [hmul (σ 1 u), hmul (σ 2 u), mul_comm (σ 1 u), mul_comm (σ 2 u), hmul (σ 1 u), hmul (σ 2 u)]
    push_cast
    ring
  have hrhs : ∑ k : Fin 5, star ((Vmat.mulVec v) k) * (Vmat.mulVec v) k =
      ∑ i : Fin 5, star (v i) * ((Vmat.conjTranspose * Vmat).mulVec v i) := by
    have h1 : ∀ k : Fin 5, star ((Vmat.mulVec v) k) * (Vmat.mulVec v) k =
        ∑ i : Fin 5, ∑ j : Fin 5, star (v i) * (star (Vmat k i) * Vmat k j * v j) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∀ i : Fin 5, star (v i) * ((Vmat.conjTranspose * Vmat).mulVec v i) =
        ∑ j : Fin 5, ∑ k : Fin 5, star (v i) * (star (Vmat k i) * Vmat k j * v j) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul, Finset.mul_sum]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  rw [Vmat_conjTranspose_mul_Vmat] at hrhs
  have hrhs2 : ∑ i : Fin 5, star (v i) * ((Matrix.diagonal (fun j : Fin 5 => (5 : ℂ) * (basisR j : ℂ) ^ 2)).mulVec v i) =
      ((5 * ((u.c0 : ℝ) ^ 2 + b1 ^ 2 * (u.c1 : ℝ) ^ 2 + b2 ^ 2 * (u.c2 : ℝ) ^ 2 +
         b3 ^ 2 * (u.c3 : ℝ) ^ 2 + b4 ^ 2 * (u.c4 : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hsi : ∀ i : Fin 5, star (v i) = v i := fun i => by
      dsimp only [v]; rw [Complex.star_def, map_intCast]
    simp_rw [hsi, Matrix.mulVec_diagonal]
    rw [Fin.sum_univ_five]
    have hv0 : v 0 = (u.c0 : ℂ) := rfl
    have hv1 : v 1 = (u.c1 : ℂ) := rfl
    have hv2 : v 2 = (u.c2 : ℂ) := rfl
    have hv3 : v 3 = (u.c3 : ℂ) := rfl
    have hv4 : v 4 = (u.c4 : ℂ) := rfl
    have hb0' : basisR 0 = 1 := rfl
    have hb1' : basisR 1 = b1 := rfl
    have hb2' : basisR 2 = b2 := rfl
    have hb3' : basisR 3 = b3 := rfl
    have hb4' : basisR 4 = b4 := rfl
    rw [hv0, hv1, hv2, hv3, hv4, hb0', hb1', hb2', hb3', hb4']
    push_cast
    ring
  have heq : (( (σ0R u) ^ 2 + 2 * Complex.normSq (σ 1 u) + 2 * Complex.normSq (σ 2 u) : ℝ) : ℂ) =
      ((5 * ((u.c0 : ℝ) ^ 2 + b1 ^ 2 * (u.c1 : ℝ) ^ 2 + b2 ^ 2 * (u.c2 : ℝ) ^ 2 +
         b3 ^ 2 * (u.c3 : ℝ) ^ 2 + b4 ^ 2 * (u.c4 : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [← hlhs, hrhs, hrhs2]
  exact_mod_cast heq

/-! ### Explicit rational bounds for b1..b4, c5, s5, exp, and log-embeddings of e1, e2 -/

lemma pow5_lt_of_lt {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 5 < b ^ 5) : a < b := by
  by_contra hle
  push Not at hle
  have hb : 0 ≤ b := by
    by_contra hneg
    push Not at hneg
    have : b ^ 5 < 0 := Odd.pow_neg (by decide : Odd 5) hneg
    have : 0 ≤ a ^ 5 := pow_nonneg ha 5
    linarith
  have : b ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ hb hle 5
  linarith

lemma b1_bounds : (216 / 100 : ℝ) < b1 ∧ b1 < (217 / 100 : ℝ) := by
  constructor
  · apply pow5_lt_of_lt (by norm_num); rw [b1_pow5]; norm_num
  · apply pow5_lt_of_lt b1_pos.le; rw [b1_pow5]; norm_num

lemma b2_bounds : (235 / 100 : ℝ) < b2 ∧ b2 < (236 / 100 : ℝ) := by
  constructor
  · apply pow5_lt_of_lt (by norm_num); rw [b2_pow5]; norm_num
  · apply pow5_lt_of_lt b2_pos.le; rw [b2_pow5]; norm_num

lemma b3_bounds : (255 / 100 : ℝ) < b3 ∧ b3 < (256 / 100 : ℝ) := by
  constructor
  · apply pow5_lt_of_lt (by norm_num); rw [b3_pow5]; norm_num
  · apply pow5_lt_of_lt b3_pos.le; rw [b3_pow5]; norm_num

lemma b4_bounds : (276 / 100 : ℝ) < b4 ∧ b4 < (277 / 100 : ℝ) := by
  constructor
  · apply pow5_lt_of_lt (by norm_num); rw [b4_pow5]; norm_num
  · apply pow5_lt_of_lt b4_pos.le; rw [b4_pow5]; norm_num

lemma b_sq_lower : 4 < b1 ^ 2 ∧ 5 < b2 ^ 2 ∧ 6 < b3 ^ 2 ∧ 7 < b4 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [b1_bounds.1]
  · nlinarith [b2_bounds.1]
  · nlinarith [b3_bounds.1]
  · nlinarith [b4_bounds.1]

lemma sqrt5_bounds : (22360 / 10000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (22361 / 10000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c5_bounds : (3090 / 10000 : ℝ) < c5 ∧ c5 < (3091 / 10000 : ℝ) := by
  unfold c5; constructor <;> linarith [sqrt5_bounds.1, sqrt5_bounds.2]

lemma s5_bounds : (9510 / 10000 : ℝ) < s5 ∧ s5 < (9511 / 10000 : ℝ) := by
  unfold s5
  have h1 : (38040 / 10000 : ℝ) < Real.sqrt (10 + 2 * Real.sqrt 5) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [sqrt5_bounds.1]
  have h2 : Real.sqrt (10 + 2 * Real.sqrt 5) < (38044 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [sqrt5_bounds.2]
  constructor <;> linarith

lemma c2_bounds : (-810 / 1000 : ℝ) < (zeta ^ 2).re ∧ (zeta ^ 2).re < (-808 / 1000 : ℝ) := by
  have hre : (zeta ^ 2).re = 2 * c5 ^ 2 - 1 := by
    simp only [zeta, sq, Complex.mul_re]
    linarith [c5_sq_add_s5_sq]
  rw [hre]
  constructor <;> nlinarith [c5_bounds.1, c5_bounds.2]

lemma s2_bounds : (587 / 1000 : ℝ) < (zeta ^ 2).im ∧ (zeta ^ 2).im < (589 / 1000 : ℝ) := by
  have him : (zeta ^ 2).im = 2 * c5 * s5 := by
    simp only [zeta, sq, Complex.mul_im]; ring
  rw [him]
  constructor <;> nlinarith [c5_bounds.1, c5_bounds.2, s5_bounds.1, s5_bounds.2]

lemma exp_rat_lt {a : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (h : (2718281829 / 1000000000 : ℝ) ^ p < a ^ q) :
    Real.exp ((p : ℝ) / (q : ℝ)) < a := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q < a ^ q := by
    rw [← Real.exp_nat_mul]
    have hmul : (q : ℝ) * ((p : ℝ) / (q : ℝ)) = (p : ℝ) := mul_div_cancel₀ _ hq0
    rw [hmul, show (p : ℝ) = (p : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ he (Real.exp_pos 1).le hp.ne') h
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ ha hle q
  linarith

lemma exp_rat_gt {a : ℝ} {p q : ℕ} (hq : 0 < q) (hp : 0 < p) (_ha : 0 ≤ a)
    (h : a ^ q < (2718281828 / 1000000000 : ℝ) ^ p) :
    a < Real.exp ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : a ^ q < (Real.exp ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [← Real.exp_nat_mul]
    have hmul : (q : ℝ) * ((p : ℝ) / (q : ℝ)) = (p : ℝ) := mul_div_cancel₀ _ hq0
    rw [hmul, show (p : ℝ) = (p : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact lt_trans h (pow_lt_pow_left₀ he (by norm_num) hp.ne')
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (Real.exp_pos _).le hle q
  linarith

lemma σ1_re_im (u : R) :
    (σ 1 u).re = u.c0 + (u.c1 * b1 + u.c4 * b4) * c5 + (u.c2 * b2 + u.c3 * b3) * (zeta ^ 2).re ∧
    (σ 1 u).im = (u.c1 * b1 - u.c4 * b4) * s5 + (u.c2 * b2 - u.c3 * b3) * (zeta ^ 2).im := by
  have h3 : zeta ^ 3 = star (zeta ^ 2) := by
    rw [star_zeta_pow, zeta_pow_mod5 (4 * 2)]
  have h4 : zeta ^ 4 = star zeta := star_zeta.symm
  have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
  simp only [σ, hv1, mul_one, pow_one, h3, h4, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  have hzre : zeta.re = c5 := rfl
  have hzim : zeta.im = s5 := rfl
  rw [hzre, hzim]
  constructor <;> ring

lemma σ2_re_im (u : R) :
    (σ 2 u).re = u.c0 + (u.c1 * b1 + u.c4 * b4) * (zeta ^ 2).re + (u.c2 * b2 + u.c3 * b3) * c5 ∧
    (σ 2 u).im = (u.c1 * b1 - u.c4 * b4) * (zeta ^ 2).im - (u.c2 * b2 - u.c3 * b3) * s5 := by
  have h4 : zeta ^ (2 * 2) = star zeta := star_zeta.symm
  have h6 : zeta ^ (3 * 2) = zeta := by rw [zeta_pow_mod5, pow_one]
  have h8 : zeta ^ (4 * 2) = star (zeta ^ 2) := (star_zeta_pow 2).symm
  have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  simp only [σ, hv2, h4, h6, h8, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  have hzre : zeta.re = c5 := rfl
  have hzim : zeta.im = s5 := rfl
  rw [hzre, hzim]
  constructor <;> ring

/-! ### Logarithmic map on norm-1 units -/

def L0 (u : R) : ℝ := Real.log (σ0R u)
def L1 (u : R) : ℝ := Real.log (Complex.normSq (σ 1 u))
def L2 (u : R) : ℝ := Real.log (Complex.normSq (σ 2 u))

lemma pos_of_normPoly_eq_one {u : R} (hu : R.normPoly u = 1) :
    0 < σ0R u ∧ 0 < Complex.normSq (σ 1 u) ∧ 0 < Complex.normSq (σ 2 u) := by
  have h := normPoly_eq_prod_σ u
  rw [hu, Int.cast_one] at h
  have h1 : 0 ≤ Complex.normSq (σ 1 u) := Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq (σ 2 u) := Complex.normSq_nonneg _
  have h1ne : Complex.normSq (σ 1 u) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at h; norm_num at h
  have h2ne : Complex.normSq (σ 2 u) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; norm_num at h
  have h1p : 0 < Complex.normSq (σ 1 u) := lt_of_le_of_ne h1 (Ne.symm h1ne)
  have h2p : 0 < Complex.normSq (σ 2 u) := lt_of_le_of_ne h2 (Ne.symm h2ne)
  have h0p : 0 < σ0R u := by nlinarith [mul_pos h1p h2p]
  exact ⟨h0p, h1p, h2p⟩

lemma L_sum_eq_zero {u : R} (hu : R.normPoly u = 1) : L0 u + L1 u + L2 u = 0 := by
  obtain ⟨h0, h1, h2⟩ := pos_of_normPoly_eq_one hu
  unfold L0 L1 L2
  rw [← Real.log_mul h0.ne' h1.ne', ← Real.log_mul (mul_pos h0 h1).ne' h2.ne']
  have h := normPoly_eq_prod_σ u
  rw [hu, Int.cast_one] at h
  rw [← h, Real.log_one]

lemma L0_mul {u v : R} (hu : R.normPoly u = 1) (hv : R.normPoly v = 1) :
    L0 (u * v) = L0 u + L0 v := by
  unfold L0; rw [σ0R_mul, Real.log_mul (pos_of_normPoly_eq_one hu).1.ne' (pos_of_normPoly_eq_one hv).1.ne']

lemma L1_mul {u v : R} (hu : R.normPoly u = 1) (hv : R.normPoly v = 1) :
    L1 (u * v) = L1 u + L1 v := by
  unfold L1
  rw [σ_mul, Complex.normSq_mul,
    Real.log_mul (pos_of_normPoly_eq_one hu).2.1.ne' (pos_of_normPoly_eq_one hv).2.1.ne']

lemma L2_mul {u v : R} (hu : R.normPoly u = 1) (hv : R.normPoly v = 1) :
    L2 (u * v) = L2 u + L2 v := by
  unfold L2
  rw [σ_mul, Complex.normSq_mul,
    Real.log_mul (pos_of_normPoly_eq_one hu).2.2.ne' (pos_of_normPoly_eq_one hv).2.2.ne']

lemma L0_one : L0 1 = 0 := by simp [L0, σ0R_one]
lemma L1_one : L1 1 = 0 := by simp [L1, σ]
lemma L2_one : L2 1 = 0 := by simp [L2, σ]

lemma normPoly_pow (u : R) (n : ℕ) (hu : R.normPoly u = 1) : R.normPoly (u ^ n) = 1 := by
  induction n with
  | zero => exact R.normPoly_one
  | succ n ih => rw [pow_succ, R.normPoly_mul, ih, hu, mul_one]

lemma normPoly_zpow (u : Rˣ) (n : ℤ) (hu : R.normPoly u.val = 1) : R.normPoly ((u ^ n : Rˣ).val) = 1 := by
  have hinv : R.normPoly u.inv = 1 := by
    have := R.normPoly_mul u.val u.inv
    rw [u.val_inv, R.normPoly_one, hu, one_mul] at this
    exact this.symm
  cases n with
  | ofNat k =>
    change R.normPoly (u.val ^ k) = 1
    exact normPoly_pow u.val k hu
  | negSucc k =>
    change R.normPoly (u.inv ^ (k + 1)) = 1
    exact normPoly_pow u.inv (k + 1) hinv

lemma L0_zpow (u : Rˣ) (n : ℤ) (hu : R.normPoly u.val = 1) :
    L0 ((u ^ n : Rˣ).val) = (n : ℝ) * L0 u.val := by
  have hinv_n : R.normPoly u.inv = 1 := by
    have := R.normPoly_mul u.val u.inv
    rw [u.val_inv, R.normPoly_one, hu, one_mul] at this
    exact this.symm
  have hinv_L : L0 u.inv = -L0 u.val := by
    have := L0_mul hu hinv_n
    rw [u.val_inv, L0_one] at this
    linarith
  have hnat : ∀ (w : R) (hw : R.normPoly w = 1) (k : ℕ), L0 (w ^ k) = (k : ℝ) * L0 w := by
    intro w hw k
    induction k with
    | zero => simp [L0_one]
    | succ k ih =>
      rw [pow_succ, L0_mul (normPoly_pow w k hw) hw, ih]
      push_cast; ring
  cases n with
  | ofNat k =>
    change L0 (u.val ^ k) = _
    simpa using hnat u.val hu k
  | negSucc k =>
    change L0 (u.inv ^ (k + 1)) = _
    rw [hnat u.inv hinv_n (k + 1), hinv_L]
    push_cast; ring

lemma L1_zpow (u : Rˣ) (n : ℤ) (hu : R.normPoly u.val = 1) :
    L1 ((u ^ n : Rˣ).val) = (n : ℝ) * L1 u.val := by
  have hinv_n : R.normPoly u.inv = 1 := by
    have := R.normPoly_mul u.val u.inv
    rw [u.val_inv, R.normPoly_one, hu, one_mul] at this
    exact this.symm
  have hinv_L : L1 u.inv = -L1 u.val := by
    have := L1_mul hu hinv_n
    rw [u.val_inv, L1_one] at this
    linarith
  have hnat : ∀ (w : R) (hw : R.normPoly w = 1) (k : ℕ), L1 (w ^ k) = (k : ℝ) * L1 w := by
    intro w hw k
    induction k with
    | zero => simp [L1_one]
    | succ k ih =>
      rw [pow_succ, L1_mul (normPoly_pow w k hw) hw, ih]
      push_cast; ring
  cases n with
  | ofNat k =>
    change L1 (u.val ^ k) = _
    simpa using hnat u.val hu k
  | negSucc k =>
    change L1 (u.inv ^ (k + 1)) = _
    rw [hnat u.inv hinv_n (k + 1), hinv_L]
    push_cast; ring

/-! ### Explicit bounds on L0, L1, L2 of e1 and e2 -/

lemma L0_e1_bounds : (27 / 10 : ℝ) < L0 R.e1 ∧ L0 R.e1 < (28 / 10 : ℝ) := by
  have hs : (15 : ℝ) < σ0R R.e1 ∧ σ0R R.e1 < 16 := by
    simp only [σ0R, R.e1, Int.cast_one, Int.cast_ofNat]
    constructor <;> linarith [b1_bounds.1, b1_bounds.2, b2_bounds.1, b2_bounds.2,
      b3_bounds.1, b3_bounds.2, b4_bounds.1, b4_bounds.2]
  constructor
  · unfold L0
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_trans (exp_rat_lt (p := 27) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hs.1
  · unfold L0
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact lt_trans hs.2 (exp_rat_gt (p := 28) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

lemma L1_e1_bounds : (33 / 10 : ℝ) < L1 R.e1 ∧ L1 R.e1 < (35 / 10 : ℝ) := by
  obtain ⟨hre, him⟩ := σ1_re_im R.e1
  have ha14 : (492 / 100 : ℝ) < 1 * b1 + 1 * b4 ∧ 1 * b1 + 1 * b4 < (494 / 100 : ℝ) := by
    constructor <;> linarith [b1_bounds.1, b1_bounds.2, b4_bounds.1, b4_bounds.2]
  have ha23 : (980 / 100 : ℝ) < 2 * b2 + 2 * b3 ∧ 2 * b2 + 2 * b3 < (984 / 100 : ℝ) := by
    constructor <;> linarith [b2_bounds.1, b2_bounds.2, b3_bounds.1, b3_bounds.2]
  have hd14 : (-61 / 100 : ℝ) < 1 * b1 - 1 * b4 ∧ 1 * b1 - 1 * b4 < (-59 / 100 : ℝ) := by
    constructor <;> linarith [b1_bounds.1, b1_bounds.2, b4_bounds.1, b4_bounds.2]
  have hd23 : (-42 / 100 : ℝ) < 2 * b2 - 2 * b3 ∧ 2 * b2 - 2 * b3 < (-38 / 100 : ℝ) := by
    constructor <;> linarith [b2_bounds.1, b2_bounds.2, b3_bounds.1, b3_bounds.2]
  have hre_b : (-550 / 100 : ℝ) < (σ 1 R.e1).re ∧ (σ 1 R.e1).re < (-530 / 100 : ℝ) := by
    rw [hre]; simp only [R.e1, Int.cast_one, Int.cast_ofNat]
    constructor <;> nlinarith [ha14.1, ha14.2, ha23.1, ha23.2,
      c5_bounds.1, c5_bounds.2, c2_bounds.1, c2_bounds.2]
  have him_b : (-86 / 100 : ℝ) < (σ 1 R.e1).im ∧ (σ 1 R.e1).im < (-76 / 100 : ℝ) := by
    rw [him]; simp only [R.e1, Int.cast_one, Int.cast_ofNat]
    constructor <;> nlinarith [hd14.1, hd14.2, hd23.1, hd23.2,
      s5_bounds.1, s5_bounds.2, s2_bounds.1, s2_bounds.2]
  have hns : (28 : ℝ) < Complex.normSq (σ 1 R.e1) ∧ Complex.normSq (σ 1 R.e1) < 32 := by
    simp only [Complex.normSq_apply]
    constructor <;> nlinarith [hre_b.1, hre_b.2, him_b.1, him_b.2]
  constructor
  · unfold L1
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_trans (exp_rat_lt (p := 33) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hns.1
  · unfold L1
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact lt_trans hns.2 (exp_rat_gt (p := 35) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

lemma L2_e1_bounds : (-63 / 10 : ℝ) < L2 R.e1 ∧ L2 R.e1 < (-60 / 10 : ℝ) := by
  have hsum := L_sum_eq_zero R.normPoly_e1
  constructor <;> linarith [L0_e1_bounds.1, L0_e1_bounds.2, L1_e1_bounds.1, L1_e1_bounds.2]

lemma L0_e2_bounds : (-90 / 10 : ℝ) < L0 R.e2 ∧ L0 R.e2 < (-88 / 10 : ℝ) := by
  have hinv : R.normPoly R.e2Inv = 1 := by decide
  have hsum : L0 R.e2 + L0 R.e2Inv = 0 := by
    rw [← L0_mul R.normPoly_e2 hinv, R.e2_mul_inv, L0_one]
  have hs : (7300 : ℝ) < σ0R R.e2Inv ∧ σ0R R.e2Inv < 7500 := by
    simp only [σ0R, R.e2Inv, Int.cast_ofNat]
    constructor <;> linarith [b1_bounds.1, b1_bounds.2, b2_bounds.1, b2_bounds.2,
      b3_bounds.1, b3_bounds.2, b4_bounds.1, b4_bounds.2]
  have hlo : (88 / 10 : ℝ) < L0 R.e2Inv := by
    unfold L0
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_trans (exp_rat_lt (p := 88) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hs.1
  have hhi : L0 R.e2Inv < (90 / 10 : ℝ) := by
    unfold L0
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact lt_trans hs.2 (exp_rat_gt (p := 90) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  constructor <;> linarith

lemma L2_e2_bounds : (19 / 10 : ℝ) < L2 R.e2 ∧ L2 R.e2 < (22 / 10 : ℝ) := by
  obtain ⟨hre, him⟩ := σ2_re_im R.e2
  have ha14 : (188 / 100 : ℝ) < 6 * b1 + -4 * b4 ∧ 6 * b1 + -4 * b4 < (198 / 100 : ℝ) := by
    constructor <;> linarith [b1_bounds.1, b1_bounds.2, b4_bounds.1, b4_bounds.2]
  have ha23 : (-298 / 100 : ℝ) < 2 * b2 + -3 * b3 ∧ 2 * b2 + -3 * b3 < (-293 / 100 : ℝ) := by
    constructor <;> linarith [b2_bounds.1, b2_bounds.2, b3_bounds.1, b3_bounds.2]
  have hd14 : (2400 / 100 : ℝ) < 6 * b1 - -4 * b4 ∧ 6 * b1 - -4 * b4 < (2410 / 100 : ℝ) := by
    constructor <;> linarith [b1_bounds.1, b1_bounds.2, b4_bounds.1, b4_bounds.2]
  have hd23 : (1235 / 100 : ℝ) < 2 * b2 - -3 * b3 ∧ 2 * b2 - -3 * b3 < (1240 / 100 : ℝ) := by
    constructor <;> linarith [b2_bounds.1, b2_bounds.2, b3_bounds.1, b3_bounds.2]
  have hre_b : (-160 / 100 : ℝ) < (σ 2 R.e2).re ∧ (σ 2 R.e2).re < (-140 / 100 : ℝ) := by
    rw [hre]; simp only [R.e2, Int.cast_one, Int.cast_ofNat, Int.cast_neg]
    constructor <;> nlinarith [ha14.1, ha14.2, ha23.1, ha23.2,
      c5_bounds.1, c5_bounds.2, c2_bounds.1, c2_bounds.2]
  have him_b : (225 / 100 : ℝ) < (σ 2 R.e2).im ∧ (σ 2 R.e2).im < (250 / 100 : ℝ) := by
    rw [him]; simp only [R.e2, Int.cast_ofNat, Int.cast_neg]
    constructor <;> nlinarith [hd14.1, hd14.2, hd23.1, hd23.2,
      s5_bounds.1, s5_bounds.2, s2_bounds.1, s2_bounds.2]
  have hns : (7 : ℝ) < Complex.normSq (σ 2 R.e2) ∧ Complex.normSq (σ 2 R.e2) < 9 := by
    simp only [Complex.normSq_apply]
    constructor <;> nlinarith [hre_b.1, hre_b.2, him_b.1, him_b.2]
  constructor
  · unfold L2
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_trans (exp_rat_lt (p := 19) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hns.1
  · unfold L2
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact lt_trans hns.2 (exp_rat_gt (p := 22) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

lemma L1_e2_bounds : (66 / 10 : ℝ) < L1 R.e2 ∧ L1 R.e2 < (71 / 10 : ℝ) := by
  have hsum := L_sum_eq_zero R.normPoly_e2
  constructor <;> linarith [L0_e2_bounds.1, L0_e2_bounds.2, L2_e2_bounds.1, L2_e2_bounds.2]

end Embeddings

/-! ## Section 3: Finite box check, 35-cell pigeonhole, and split-prime q-th root descent -/

private def checkBoxAux : Bool :=
  (List.range 3).all fun i4 =>
  let c4 : ℤ := (i4 : ℤ) - 1
  (List.range 3).all fun i3 =>
  let c3 : ℤ := (i3 : ℤ) - 1
  (List.range 3).all fun i2 =>
  let c2 : ℤ := (i2 : ℤ) - 1
  (List.range 5).all fun i1 =>
  let c1 : ℤ := (i1 : ℤ) - 2
  (List.range 9).all fun i0 =>
  let c0 : ℤ := (i0 : ℤ) - 4
  let q : ℤ := c0^2 + 4*c1^2 + 5*c2^2 + 6*c3^2 + 7*c4^2
  if q ≤ 14 then
    let u : R := ⟨c0, c1, c2, c3, c4⟩
    !(R.normPoly u == 1) || (u == 1)
  else true

private lemma checkBoxAux_true : checkBoxAux = true := by decide +kernel

private lemma box_eq_one (u : R) (hu : R.normPoly u = 1)
    (hq : u.c0^2 + 4*u.c1^2 + 5*u.c2^2 + 6*u.c3^2 + 7*u.c4^2 ≤ 14) : u = 1 := by
  have h4 : -1 ≤ u.c4 ∧ u.c4 ≤ 1 := by
    have : u.c4 ^ 2 ≤ 2 := by nlinarith [sq_nonneg u.c0, sq_nonneg u.c1, sq_nonneg u.c2, sq_nonneg u.c3]
    constructor <;> nlinarith
  have h3 : -1 ≤ u.c3 ∧ u.c3 ≤ 1 := by
    have : u.c3 ^ 2 ≤ 2 := by nlinarith [sq_nonneg u.c0, sq_nonneg u.c1, sq_nonneg u.c2, sq_nonneg u.c4]
    constructor <;> nlinarith
  have h2 : -1 ≤ u.c2 ∧ u.c2 ≤ 1 := by
    have : u.c2 ^ 2 ≤ 2 := by nlinarith [sq_nonneg u.c0, sq_nonneg u.c1, sq_nonneg u.c3, sq_nonneg u.c4]
    constructor <;> nlinarith
  have h1 : -2 ≤ u.c1 ∧ u.c1 ≤ 2 := by
    have : u.c1 ^ 2 ≤ 3 := by nlinarith [sq_nonneg u.c0, sq_nonneg u.c2, sq_nonneg u.c3, sq_nonneg u.c4]
    constructor <;> nlinarith
  have h0 : -4 ≤ u.c0 ∧ u.c0 ≤ 4 := by
    have : u.c0 ^ 2 ≤ 14 := by nlinarith [sq_nonneg u.c1, sq_nonneg u.c2, sq_nonneg u.c3, sq_nonneg u.c4]
    constructor <;> nlinarith
  have hmem : ∀ (c a b : ℤ), -a ≤ c → c ≤ a → (c + a).toNat ∈ List.range (2 * a.toNat + 1) ∧
      ((c + a).toNat : ℤ) - a = c := by
    intro c a b hlo hhi
    constructor
    · rw [List.mem_range]; omega
    · omega
  have hall := checkBoxAux_true
  unfold checkBoxAux at hall
  have h4m : (u.c4 + 1).toNat ∈ List.range 3 := by rw [List.mem_range]; omega
  have h3m : (u.c3 + 1).toNat ∈ List.range 3 := by rw [List.mem_range]; omega
  have h2m : (u.c2 + 1).toNat ∈ List.range 3 := by rw [List.mem_range]; omega
  have h1m : (u.c1 + 2).toNat ∈ List.range 5 := by rw [List.mem_range]; omega
  have h0m : (u.c0 + 4).toNat ∈ List.range 9 := by rw [List.mem_range]; omega
  have hstep := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hall _ h4m) _ h3m) _ h2m) _ h1m) _ h0m
  have hc4 : ((u.c4 + 1).toNat : ℤ) - 1 = u.c4 := by omega
  have hc3 : ((u.c3 + 1).toNat : ℤ) - 1 = u.c3 := by omega
  have hc2 : ((u.c2 + 1).toNat : ℤ) - 1 = u.c2 := by omega
  have hc1 : ((u.c1 + 2).toNat : ℤ) - 2 = u.c1 := by omega
  have hc0 : ((u.c0 + 4).toNat : ℤ) - 4 = u.c0 := by omega
  simp only [hc4, hc3, hc2, hc1, hc0, hq, ↓reduceIte, hu, beq_self_eq_true, Bool.not_true,
    Bool.false_or, beq_iff_eq] at hstep
  exact hstep

lemma eq_one_of_small_logs (w : R) (hw : R.normPoly w = 1)
    (h0 : |L0 w| < 19 / 10) (h1 : |L1 w| < 18 / 10) (h2 : |L2 w| < 16 / 10) : w = 1 := by
  obtain ⟨hp0, hp1, hp2⟩ := pos_of_normPoly_eq_one hw
  have he0 : (σ0R w) ^ 2 < 45 := by
    have hsq : (σ0R w) ^ 2 = Real.exp (2 * L0 w) := by
      unfold L0; rw [mul_comm, Real.exp_mul, Real.exp_log hp0, Real.rpow_two]
    rw [hsq]
    have hlt : 2 * L0 w < (38 / 10 : ℝ) := by linarith [(abs_lt.mp h0).2]
    exact lt_trans (Real.exp_lt_exp.mpr hlt)
      (exp_rat_lt (p := 38) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have he1 : Complex.normSq (σ 1 w) < (65 / 10 : ℝ) := by
    have hEq : Complex.normSq (σ 1 w) = Real.exp (L1 w) := (Real.exp_log hp1).symm
    rw [hEq]
    exact lt_trans (Real.exp_lt_exp.mpr (abs_lt.mp h1).2)
      (exp_rat_lt (p := 18) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have he2 : Complex.normSq (σ 2 w) < (5 : ℝ) := by
    have hEq : Complex.normSq (σ 2 w) = Real.exp (L2 w) := (Real.exp_log hp2).symm
    rw [hEq]
    exact lt_trans (Real.exp_lt_exp.mpr (abs_lt.mp h2).2)
      (exp_rat_lt (p := 16) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hP := parseval w
  have hsum_lt : 5 * ((w.c0 : ℝ) ^ 2 + b1 ^ 2 * (w.c1 : ℝ) ^ 2 + b2 ^ 2 * (w.c2 : ℝ) ^ 2 +
      b3 ^ 2 * (w.c3 : ℝ) ^ 2 + b4 ^ 2 * (w.c4 : ℝ) ^ 2) < 70 := by
    linarith
  have hqR : (w.c0 : ℝ) ^ 2 + 4 * (w.c1 : ℝ) ^ 2 + 5 * (w.c2 : ℝ) ^ 2 +
      6 * (w.c3 : ℝ) ^ 2 + 7 * (w.c4 : ℝ) ^ 2 < 14 := by
    obtain ⟨hb1, hb2, hb3, hb4⟩ := b_sq_lower
    nlinarith [sq_nonneg (w.c1 : ℝ), sq_nonneg (w.c2 : ℝ), sq_nonneg (w.c3 : ℝ), sq_nonneg (w.c4 : ℝ)]
  have hqZ : w.c0^2 + 4*w.c1^2 + 5*w.c2^2 + 6*w.c3^2 + 7*w.c4^2 ≤ 14 := by
    have hcast : ((w.c0^2 + 4*w.c1^2 + 5*w.c2^2 + 6*w.c3^2 + 7*w.c4^2 : ℤ) : ℝ) < (14 : ℤ) := by
      push_cast; exact hqR
    exact le_of_lt (Int.cast_lt.mp hcast)
  exact box_eq_one w hw hqZ

lemma pow_mem_gen (u : Rˣ) (hu : R.normPoly u.val = 1) :
    ∃ (m : ℕ) (a b : ℤ), 1 ≤ m ∧ m ≤ 35 ∧ u ^ m = R.e1U ^ a * R.e2U ^ b := by
  let x1 := L0 R.e1
  let y1 := L1 R.e1
  let x2 := L0 R.e2
  let y2 := L1 R.e2
  have hdet_pos : 0 < x1 * y2 - y1 * x2 := by
    nlinarith [L0_e1_bounds.1, L1_e1_bounds.1, L0_e2_bounds.2, L1_e2_bounds.1]
  let D := x1 * y2 - y1 * x2
  let coords : Fin 36 → ℝ × ℝ := fun i =>
    let x := L0 ((u ^ (i : ℕ) : Rˣ).val)
    let y := L1 ((u ^ (i : ℕ) : Rˣ).val)
    ((x * y2 - y * x2) / D, (x1 * y - y1 * x) / D)
  let frac1 : Fin 36 → ℝ := fun i => (coords i).1 - ↑⌊(coords i).1⌋
  let frac2 : Fin 36 → ℝ := fun i => (coords i).2 - ↑⌊(coords i).2⌋
  have hfrac1 : ∀ i, 0 ≤ frac1 i ∧ frac1 i < 1 := fun i =>
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (coords i).1]⟩
  have hfrac2 : ∀ i, 0 ≤ frac2 i ∧ frac2 i < 1 := fun i =>
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (coords i).2]⟩
  let cell : Fin 36 → Fin 5 × Fin 7 := fun i =>
    (⟨⌊5 * frac1 i⌋.toNat, by
      have h1 := hfrac1 i
      have hfl : (0 : ℤ) ≤ ⌊5 * frac1 i⌋ := Int.floor_nonneg.mpr (by linarith)
      have hfu : ⌊5 * frac1 i⌋ < 5 := by
        have : (⌊5 * frac1 i⌋ : ℝ) ≤ 5 * frac1 i := Int.floor_le _
        have : (⌊5 * frac1 i⌋ : ℝ) < (5 : ℤ) := by push_cast; linarith
        exact Int.cast_lt.mp this
      omega⟩,
     ⟨⌊7 * frac2 i⌋.toNat, by
      have h2 := hfrac2 i
      have hfl : (0 : ℤ) ≤ ⌊7 * frac2 i⌋ := Int.floor_nonneg.mpr (by linarith)
      have hfu : ⌊7 * frac2 i⌋ < 7 := by
        have : (⌊7 * frac2 i⌋ : ℝ) ≤ 7 * frac2 i := Int.floor_le _
        have : (⌊7 * frac2 i⌋ : ℝ) < (7 : ℤ) := by push_cast; linarith
        exact Int.cast_lt.mp this
      omega⟩)
  have hcard : Fintype.card (Fin 5 × Fin 7) < Fintype.card (Fin 36) := by decide
  obtain ⟨i, j, hij, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hcell.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let m : ℕ := (j : ℕ) - (i : ℕ)
  have hm1 : 1 ≤ m := by omega
  have hm35 : m ≤ 35 := by omega
  let a : ℤ := ⌊(coords j).1⌋ - ⌊(coords i).1⌋
  let b : ℤ := ⌊(coords j).2⌋ - ⌊(coords i).2⌋
  let wU : Rˣ := u ^ m * R.e1U ^ (-a) * R.e2U ^ (-b)
  have hw_norm : R.normPoly wU.val = 1 := by
    have hm_n : R.normPoly ((u ^ m : Rˣ).val) = 1 := by
      change R.normPoly (u.val ^ m) = 1
      exact normPoly_pow u.val m hu
    have ha_n : R.normPoly ((R.e1U ^ (-a) : Rˣ).val) = 1 := normPoly_zpow R.e1U (-a) R.normPoly_e1
    have hb_n : R.normPoly ((R.e2U ^ (-b) : Rˣ).val) = 1 := normPoly_zpow R.e2U (-b) R.normPoly_e2
    change R.normPoly ((u ^ m : Rˣ).val * (R.e1U ^ (-a) : Rˣ).val * (R.e2U ^ (-b) : Rˣ).val) = 1
    rw [R.normPoly_mul, R.normPoly_mul, hm_n, ha_n, hb_n]; norm_num
  have hdiff1 : |frac1 j - frac1 i| < 1 / 5 := by
    have heq := congrArg (fun p : Fin 5 × Fin 7 => p.1.val) hcell
    simp only [cell] at heq
    have hfl_i : (0 : ℤ) ≤ ⌊5 * frac1 i⌋ := Int.floor_nonneg.mpr (by linarith [(hfrac1 i).1])
    have hfl_j : (0 : ℤ) ≤ ⌊5 * frac1 j⌋ := Int.floor_nonneg.mpr (by linarith [(hfrac1 j).1])
    have hfeq : ⌊5 * frac1 i⌋ = ⌊5 * frac1 j⌋ := by omega
    have hi1 : (⌊5 * frac1 i⌋ : ℝ) ≤ 5 * frac1 i := Int.floor_le _
    have hi2 : 5 * frac1 i < (⌊5 * frac1 i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hj1 : (⌊5 * frac1 i⌋ : ℝ) ≤ 5 * frac1 j := by rw [hfeq]; exact Int.floor_le _
    have hj2 : 5 * frac1 j < (⌊5 * frac1 i⌋ : ℝ) + 1 := by rw [hfeq]; exact Int.lt_floor_add_one _
    rw [abs_lt]; constructor <;> linarith
  have hdiff2 : |frac2 j - frac2 i| < 1 / 7 := by
    have heq := congrArg (fun p : Fin 5 × Fin 7 => p.2.val) hcell
    simp only [cell] at heq
    have hfl_i : (0 : ℤ) ≤ ⌊7 * frac2 i⌋ := Int.floor_nonneg.mpr (by linarith [(hfrac2 i).1])
    have hfl_j : (0 : ℤ) ≤ ⌊7 * frac2 j⌋ := Int.floor_nonneg.mpr (by linarith [(hfrac2 j).1])
    have hfeq : ⌊7 * frac2 i⌋ = ⌊7 * frac2 j⌋ := by omega
    have hi1 : (⌊7 * frac2 i⌋ : ℝ) ≤ 7 * frac2 i := Int.floor_le _
    have hi2 : 7 * frac2 i < (⌊7 * frac2 i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hj1 : (⌊7 * frac2 i⌋ : ℝ) ≤ 7 * frac2 j := by rw [hfeq]; exact Int.floor_le _
    have hj2 : 7 * frac2 j < (⌊7 * frac2 i⌋ : ℝ) + 1 := by rw [hfeq]; exact Int.lt_floor_add_one _
    rw [abs_lt]; constructor <;> linarith
  have hD : D ≠ 0 := hdet_pos.ne'
  have hL0w : L0 wU.val = (frac1 j - frac1 i) * x1 + (frac2 j - frac2 i) * x2 := by
    have h_m : (m : ℝ) = (j : ℕ) - (i : ℕ) := by
      have : (i : ℕ) ≤ (j : ℕ) := le_of_lt hlt
      simp only [m, Nat.cast_sub this]
    have h0w : L0 wU.val = (m : ℝ) * L0 u.val - (a : ℝ) * x1 - (b : ℝ) * x2 := by
      have hm_n : R.normPoly ((u ^ m : Rˣ).val) = 1 := by
        change R.normPoly (u.val ^ m) = 1; exact normPoly_pow u.val m hu
      have ha_n : R.normPoly ((R.e1U ^ (-a) : Rˣ).val) = 1 := normPoly_zpow R.e1U (-a) R.normPoly_e1
      have hb_n : R.normPoly ((R.e2U ^ (-b) : Rˣ).val) = 1 := normPoly_zpow R.e2U (-b) R.normPoly_e2
      have hma_n : R.normPoly (((u ^ m : Rˣ) * (R.e1U ^ (-a) : Rˣ)).val) = 1 := by
        change R.normPoly ((u ^ m : Rˣ).val * (R.e1U ^ (-a) : Rˣ).val) = 1
        rw [R.normPoly_mul, hm_n, ha_n, mul_one]
      change L0 (((u ^ m : Rˣ) * (R.e1U ^ (-a) : Rˣ)).val * (R.e2U ^ (-b) : Rˣ).val) = _
      rw [L0_mul hma_n hb_n]
      change L0 ((u ^ m : Rˣ).val * (R.e1U ^ (-a) : Rˣ).val) + L0 ((R.e2U ^ (-b) : Rˣ).val) = _
      rw [L0_mul hm_n ha_n, L0_zpow R.e1U (-a) R.normPoly_e1, L0_zpow R.e2U (-b) R.normPoly_e2]
      have hpow_m : L0 ((u ^ m : Rˣ).val) = (m : ℝ) * L0 u.val := by
        have h := L0_zpow u (m : ℤ) hu
        rw [zpow_natCast, Int.cast_natCast] at h
        exact h
      rw [hpow_m]; simp only [x1, x2, Int.cast_neg, R.e1U, R.e2U]; ring
    have hci : (coords i).1 * x1 + (coords i).2 * x2 = (i : ℕ) * L0 u.val := by
      simp only [coords]
      have hLi : L0 ((u ^ (i : ℕ) : Rˣ).val) = (i : ℕ) * L0 u.val := by
        have h := L0_zpow u ((i : ℕ) : ℤ) hu
        rw [zpow_natCast, Int.cast_natCast] at h
        exact h
      rw [hLi]
      field_simp [hD]
      simp only [D]; ring
    have hcj : (coords j).1 * x1 + (coords j).2 * x2 = (j : ℕ) * L0 u.val := by
      simp only [coords]
      have hLj : L0 ((u ^ (j : ℕ) : Rˣ).val) = (j : ℕ) * L0 u.val := by
        have h := L0_zpow u ((j : ℕ) : ℤ) hu
        rw [zpow_natCast, Int.cast_natCast] at h
        exact h
      rw [hLj]
      field_simp [hD]
      simp only [D]; ring
    rw [h0w, h_m]
    simp only [frac1, frac2, a, b, Int.cast_sub]
    linarith
  have hL1w : L1 wU.val = (frac1 j - frac1 i) * y1 + (frac2 j - frac2 i) * y2 := by
    have h_m : (m : ℝ) = (j : ℕ) - (i : ℕ) := by
      have : (i : ℕ) ≤ (j : ℕ) := le_of_lt hlt
      simp only [m, Nat.cast_sub this]
    have h1w : L1 wU.val = (m : ℝ) * L1 u.val - (a : ℝ) * y1 - (b : ℝ) * y2 := by
      have hm_n : R.normPoly ((u ^ m : Rˣ).val) = 1 := by
        change R.normPoly (u.val ^ m) = 1; exact normPoly_pow u.val m hu
      have ha_n : R.normPoly ((R.e1U ^ (-a) : Rˣ).val) = 1 := normPoly_zpow R.e1U (-a) R.normPoly_e1
      have hb_n : R.normPoly ((R.e2U ^ (-b) : Rˣ).val) = 1 := normPoly_zpow R.e2U (-b) R.normPoly_e2
      have hma_n : R.normPoly (((u ^ m : Rˣ) * (R.e1U ^ (-a) : Rˣ)).val) = 1 := by
        change R.normPoly ((u ^ m : Rˣ).val * (R.e1U ^ (-a) : Rˣ).val) = 1
        rw [R.normPoly_mul, hm_n, ha_n, mul_one]
      change L1 (((u ^ m : Rˣ) * (R.e1U ^ (-a) : Rˣ)).val * (R.e2U ^ (-b) : Rˣ).val) = _
      rw [L1_mul hma_n hb_n]
      change L1 ((u ^ m : Rˣ).val * (R.e1U ^ (-a) : Rˣ).val) + L1 ((R.e2U ^ (-b) : Rˣ).val) = _
      rw [L1_mul hm_n ha_n, L1_zpow R.e1U (-a) R.normPoly_e1, L1_zpow R.e2U (-b) R.normPoly_e2]
      have hpow_m : L1 ((u ^ m : Rˣ).val) = (m : ℝ) * L1 u.val := by
        have h := L1_zpow u (m : ℤ) hu
        rw [zpow_natCast, Int.cast_natCast] at h
        exact h
      rw [hpow_m]; simp only [y1, y2, Int.cast_neg, R.e1U, R.e2U]; ring
    have hci : (coords i).1 * y1 + (coords i).2 * y2 = (i : ℕ) * L1 u.val := by
      simp only [coords]
      have hLi : L1 ((u ^ (i : ℕ) : Rˣ).val) = (i : ℕ) * L1 u.val := by
        have h := L1_zpow u ((i : ℕ) : ℤ) hu
        rw [zpow_natCast, Int.cast_natCast] at h
        exact h
      rw [hLi]
      field_simp [hD]
      simp only [D]; ring
    have hcj : (coords j).1 * y1 + (coords j).2 * y2 = (j : ℕ) * L1 u.val := by
      simp only [coords]
      have hLj : L1 ((u ^ (j : ℕ) : Rˣ).val) = (j : ℕ) * L1 u.val := by
        have h := L1_zpow u ((j : ℕ) : ℤ) hu
        rw [zpow_natCast, Int.cast_natCast] at h
        exact h
      rw [hLj]
      field_simp [hD]
      simp only [D]; ring
    rw [h1w, h_m]
    simp only [frac1, frac2, a, b, Int.cast_sub]
    linarith
  have hL2w : L2 wU.val = (frac1 j - frac1 i) * L2 R.e1 + (frac2 j - frac2 i) * L2 R.e2 := by
    have hw_sum := L_sum_eq_zero hw_norm
    have he1_sum := L_sum_eq_zero R.normPoly_e1
    have he2_sum := L_sum_eq_zero R.normPoly_e2
    simp only [x1, y1, x2, y2] at hL0w hL1w
    linear_combination hw_sum - (frac1 j - frac1 i) * he1_sum - (frac2 j - frac2 i) * he2_sum - hL0w - hL1w
  have hb0 : |L0 wU.val| < 19 / 10 := by
    rw [hL0w]
    have hx1 : |x1| < 28 / 10 := abs_lt.mpr ⟨by linarith [L0_e1_bounds.1], L0_e1_bounds.2⟩
    have hx2 : |x2| < 90 / 10 := abs_lt.mpr ⟨by linarith [L0_e2_bounds.1], by linarith [L0_e2_bounds.2]⟩
    calc |(frac1 j - frac1 i) * x1 + (frac2 j - frac2 i) * x2|
        ≤ |(frac1 j - frac1 i) * x1| + |(frac2 j - frac2 i) * x2| := abs_add_le _ _
      _ = |frac1 j - frac1 i| * |x1| + |frac2 j - frac2 i| * |x2| := by rw [abs_mul, abs_mul]
      _ < (1 / 5) * (28 / 10) + (1 / 7) * (90 / 10) := by
          nlinarith [abs_nonneg (frac1 j - frac1 i), abs_nonneg (frac2 j - frac2 i),
            abs_nonneg x1, abs_nonneg x2]
      _ < 19 / 10 := by norm_num
  have hb1 : |L1 wU.val| < 18 / 10 := by
    rw [hL1w]
    have hy1 : |y1| < 35 / 10 := abs_lt.mpr ⟨by linarith [L1_e1_bounds.1], L1_e1_bounds.2⟩
    have hy2 : |y2| < 71 / 10 := abs_lt.mpr ⟨by linarith [L1_e2_bounds.1], L1_e2_bounds.2⟩
    calc |(frac1 j - frac1 i) * y1 + (frac2 j - frac2 i) * y2|
        ≤ |(frac1 j - frac1 i) * y1| + |(frac2 j - frac2 i) * y2| := abs_add_le _ _
      _ = |frac1 j - frac1 i| * |y1| + |frac2 j - frac2 i| * |y2| := by rw [abs_mul, abs_mul]
      _ < (1 / 5) * (35 / 10) + (1 / 7) * (71 / 10) := by
          nlinarith [abs_nonneg (frac1 j - frac1 i), abs_nonneg (frac2 j - frac2 i),
            abs_nonneg y1, abs_nonneg y2]
      _ < 18 / 10 := by norm_num
  have hb2 : |L2 wU.val| < 16 / 10 := by
    rw [hL2w]
    have hz1 : |L2 R.e1| < 63 / 10 := abs_lt.mpr ⟨by linarith [L2_e1_bounds.1], by linarith [L2_e1_bounds.2]⟩
    have hz2 : |L2 R.e2| < 22 / 10 := abs_lt.mpr ⟨by linarith [L2_e2_bounds.1], L2_e2_bounds.2⟩
    calc |(frac1 j - frac1 i) * L2 R.e1 + (frac2 j - frac2 i) * L2 R.e2|
        ≤ |(frac1 j - frac1 i) * L2 R.e1| + |(frac2 j - frac2 i) * L2 R.e2| := abs_add_le _ _
      _ = |frac1 j - frac1 i| * |L2 R.e1| + |frac2 j - frac2 i| * |L2 R.e2| := by rw [abs_mul, abs_mul]
      _ < (1 / 5) * (63 / 10) + (1 / 7) * (22 / 10) := by
          nlinarith [abs_nonneg (frac1 j - frac1 i), abs_nonneg (frac2 j - frac2 i),
            abs_nonneg (L2 R.e1), abs_nonneg (L2 R.e2)]
      _ < 16 / 10 := by norm_num
  have hw1 : wU.val = 1 := eq_one_of_small_logs wU.val hw_norm hb0 hb1 hb2
  have hwU1 : wU = 1 := Units.ext hw1
  refine ⟨m, a, b, hm1, hm35, ?_⟩
  calc u ^ m = wU * R.e2U ^ b * R.e1U ^ a := by
        simp only [wU, zpow_neg]
        rw [mul_assoc (u ^ m * (R.e1U ^ a)⁻¹), inv_mul_cancel, mul_one, mul_assoc, inv_mul_cancel, mul_one]
    _ = 1 * R.e2U ^ b * R.e1U ^ a := by rw [hwU1]
    _ = R.e1U ^ a * R.e2U ^ b := by rw [one_mul, mul_comm]

/-! ### Split-prime homomorphisms R ->+* ZMod l and prime q-th root elimination (q <= 31) -/

def mkHom' (l : ℕ) (inv2 : ZMod l) (h2 : (2 : ZMod l) * inv2 = 1) (r : ZMod l) (hr : r ^ 5 = 48) :
    R →+* ZMod l where
  toFun u :=
    (u.c0 : ZMod l)
    + (u.c1 : ZMod l) * r
    + (u.c2 : ZMod l) * (r ^ 2 * inv2)
    + (u.c3 : ZMod l) * (r ^ 3 * inv2 ^ 2)
    + (u.c4 : ZMod l) * (r ^ 4 * inv2 ^ 3)
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [R.mul_c0, R.mul_c1, R.mul_c2, R.mul_c3, R.mul_c4, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]
    have h1 : (2 : ZMod l) * inv2 = 1 := h2
    have h2' : (2 : ZMod l) ^ 2 * inv2 ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
    have h3 : (2 : ZMod l) ^ 3 * inv2 ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
    have h4 : (2 : ZMod l) ^ 4 * inv2 ^ 4 = 1 := by rw [← mul_pow, h1, one_pow]
    have h5 : (2 : ZMod l) ^ 5 * inv2 ^ 5 = 1 := by rw [← mul_pow, h1, one_pow]
    have h6 : (2 : ZMod l) ^ 6 * inv2 ^ 6 = 1 := by rw [← mul_pow, h1, one_pow]
    have hmul : (2 : ZMod l) ^ 6 *
        (((a.c0 * b.c0 + 6 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1) : ℤ) : ZMod l)
        + ((a.c0 * b.c1 + a.c1 * b.c0 + 3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2) : ℤ) : ZMod l) * r
        + ((a.c0 * b.c2 + a.c2 * b.c0 + 2 * (a.c1 * b.c1) + 3 * (a.c3 * b.c4 + a.c4 * b.c3) : ℤ) : ZMod l) * (r ^ 2 * inv2)
        + ((a.c0 * b.c3 + a.c3 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1) + 3 * (a.c4 * b.c4) : ℤ) : ZMod l) * (r ^ 3 * inv2 ^ 2)
        + ((a.c0 * b.c4 + a.c4 * b.c0 + 2 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) : ℤ) : ZMod l) * (r ^ 4 * inv2 ^ 3))
        = (2 : ZMod l) ^ 6 *
        ((((a.c0 : ZMod l) + a.c1 * r + a.c2 * (r ^ 2 * inv2) + a.c3 * (r ^ 3 * inv2 ^ 2) + a.c4 * (r ^ 4 * inv2 ^ 3)) *
          ((b.c0 : ZMod l) + b.c1 * r + b.c2 * (r ^ 2 * inv2) + b.c3 * (r ^ 3 * inv2 ^ 2) + b.c4 * (r ^ 4 * inv2 ^ 3)))) := by
      push_cast
      linear_combination
        (32 * (a.c0 * b.c2 + a.c2 * b.c0 + 2 * (a.c1 * b.c1) + 3 * (a.c3 * b.c4 + a.c4 * b.c3)) * r ^ 2) * h1
        + (16 * (a.c0 * b.c3 + a.c3 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1) + 3 * (a.c4 * b.c4)) * r ^ 3) * h2'
        + (8 * (a.c0 * b.c4 + a.c4 * b.c0 + 2 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)) * r ^ 4) * h3
        - (8 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1)
          + 4 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2) * r
          + 2 * (a.c3 * b.c4 + a.c4 * b.c3) * r ^ 2
          + (a.c4 * b.c4) * r ^ 3) * hr
        - (32 * (a.c0 * b.c2 + a.c2 * b.c0) * r ^ 2 + 32 * (a.c1 * b.c2 + a.c2 * b.c1) * r ^ 3) * h1
        - (16 * (a.c0 * b.c3 + a.c3 * b.c0) * r ^ 3 + 16 * (a.c1 * b.c3 + a.c3 * b.c1 + a.c2 * b.c2) * r ^ 4) * h2'
        - (8 * (a.c0 * b.c4 + a.c4 * b.c0) * r ^ 4 + 8 * (a.c1 * b.c4 + a.c4 * b.c1 + a.c2 * b.c3 + a.c3 * b.c2) * r ^ 5) * h3
        - (4 * (a.c2 * b.c4 + a.c4 * b.c2 + a.c3 * b.c3) * r ^ 6) * h4
        - (2 * (a.c3 * b.c4 + a.c4 * b.c3) * r ^ 7) * h5
        - ((a.c4 * b.c4) * r ^ 8) * h6
    have hcancel := congrArg (fun z : ZMod l => inv2 ^ 6 * z) hmul
    push_cast at hcancel
    have h6' : inv2 ^ 6 * (2 : ZMod l) ^ 6 = 1 := by rw [mul_comm, h6]
    simpa [← mul_assoc, h6', one_mul] using hcancel

lemma hom_pow_one_of_qpow {l q : ℕ} (hl : l.Prime) (inv2 : ZMod l) (h2 : (2 : ZMod l) * inv2 = 1)
    (r : ZMod l) (hr : r ^ 5 = 48) (hqd : q ∣ l - 1)
    {v : Rˣ} {ra rb : ℕ} (hpow : v ^ q = R.e1U ^ ra * R.e2U ^ rb) :
    ((mkHom' l inv2 h2 r hr R.e1) ^ ((l - 1) / q)) ^ ra *
    ((mkHom' l inv2 h2 r hr R.e2) ^ ((l - 1) / q)) ^ rb = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  let φ := mkHom' l inv2 h2 r hr
  have hv_ne : φ v.val ≠ 0 := by
    intro h0
    have := congrArg φ v.val_inv
    rw [map_mul, map_one, h0, zero_mul] at this
    exact zero_ne_one this
  have h1 : φ (v.val ^ q) = φ R.e1 ^ ra * φ R.e2 ^ rb := by
    have hval : v.val ^ q = R.e1 ^ ra * R.e2 ^ rb := by
      have := congrArg Units.val hpow
      simpa [R.e1U, R.e2U] using this
    rw [hval, map_mul, map_pow, map_pow]
  have h2' : (φ R.e1 ^ ra * φ R.e2 ^ rb) ^ ((l - 1) / q) = 1 := by
    rw [← h1, map_pow, ← pow_mul, Nat.mul_div_cancel' hqd]
    exact ZMod.pow_card_sub_one_eq_one hv_ne
  rw [← pow_mul, ← pow_mul, mul_comm _ ra, mul_comm _ rb, pow_mul, pow_mul, ← mul_pow]
  exact h2'

private lemma q_elim_aux {q l1 l2 : ℕ} (hl1 : l1.Prime) (hl2 : l2.Prime)
    (inv1 : ZMod l1) (h1_2 : (2 : ZMod l1) * inv1 = 1)
    (r1 : ZMod l1) (hr1 : r1 ^ 5 = 48) (hd1 : q ∣ l1 - 1)
    (v11 v12 : ZMod l1)
    (hv11 : (mkHom' l1 inv1 h1_2 r1 hr1 R.e1) ^ ((l1 - 1) / q) = v11)
    (hv12 : (mkHom' l1 inv1 h1_2 r1 hr1 R.e2) ^ ((l1 - 1) / q) = v12)
    (inv2 : ZMod l2) (h2_2 : (2 : ZMod l2) * inv2 = 1)
    (r2 : ZMod l2) (hr2 : r2 ^ 5 = 48) (hd2 : q ∣ l2 - 1)
    (v21 v22 : ZMod l2)
    (hv21 : (mkHom' l2 inv2 h2_2 r2 hr2 R.e1) ^ ((l2 - 1) / q) = v21)
    (hv22 : (mkHom' l2 inv2 h2_2 r2 hr2 R.e2) ^ ((l2 - 1) / q) = v22)
    (hdec : ∀ a b : Fin q,
      v11 ^ a.val * v12 ^ b.val = 1 →
      v21 ^ a.val * v22 ^ b.val = 1 →
      a.val = 0 ∧ b.val = 0)
    {v : Rˣ} {ra rb : ℕ} (hra : ra < q) (hrb : rb < q)
    (hpow : v ^ q = R.e1U ^ ra * R.e2U ^ rb) : ra = 0 ∧ rb = 0 := by
  have c1 := hom_pow_one_of_qpow hl1 inv1 h1_2 r1 hr1 hd1 hpow
  have c2 := hom_pow_one_of_qpow hl2 inv2 h2_2 r2 hr2 hd2 hpow
  rw [hv11, hv12] at c1
  rw [hv21, hv22] at c2
  exact hdec ⟨ra, hra⟩ ⟨rb, hrb⟩ c1 c2

private lemma q_elim_all (q : ℕ) (hq : q.Prime) (hle : q ≤ 35)
    {v : Rˣ} {ra rb : ℕ} (hra : ra < q) (hrb : rb < q)
    (hpow : v ^ q = R.e1U ^ ra * R.e2U ^ rb) : ra = 0 ∧ rb = 0 := by
  have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨
      q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 := by
    have : q ∈ (List.range 36).filter (fun n => decide n.Prime) := by
      rw [List.mem_filter, List.mem_range]; exact ⟨by omega, decide_eq_true hq⟩
    have hf : (List.range 36).filter (fun n => decide n.Prime) =
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by decide
    rw [hf] at this
    simpa using this
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_elim_aux (l1 := 7) (l2 := 17) (by norm_num) (by norm_num)
      4 (by decide) 6 (by decide) (by decide) 6 6 (by decide) (by decide)
      9 (by decide) 5 (by decide) (by decide) 1 16 (by decide) (by decide)
      (by decide) hra hrb hpow
  · exact q_elim_aux (l1 := 7) (l2 := 13) (by norm_num) (by norm_num)
      4 (by decide) 6 (by decide) (by decide) 4 4 (by decide) (by decide)
      7 (by decide) 3 (by decide) (by decide) 9 3 (by decide) (by decide)
      (by decide) hra hrb hpow
  · exact q_elim_aux (l1 := 61) (l2 := 71) (by norm_num) (by norm_num)
      31 (by decide) 4 (by decide) (by decide) 34 1 (by decide) (by decide)
      36 (by decide) 9 (by decide) (by decide) 57 25 (by decide) (by decide)
      (by decide) hra hrb hpow
  · exact q_elim_aux (l1 := 29) (l2 := 43) (by norm_num) (by norm_num)
      15 (by decide) 14 (by decide) (by decide) 16 25 (by decide) (by decide)
      22 (by decide) 28 (by decide) (by decide) 21 16 (by decide) (by decide)
      (by decide) hra hrb hpow
  · exact q_elim_aux (l1 := 23) (l2 := 67) (by norm_num) (by norm_num)
      12 (by decide) 6 (by decide) (by decide) 12 1 (by decide) (by decide)
      34 (by decide) 63 (by decide) (by decide) 62 59 (by decide) (by decide)
      (by decide) hra hrb hpow
  · exact q_elim_aux (l1 := 53) (l2 := 79) (by norm_num) (by norm_num)
      27 (by decide) 26 (by decide) (by decide) 15 42 (by decide) (by decide)
      40 (by decide) 37 (by decide) (by decide) 38 38 (by decide) (by decide)
      (by decide) hra hrb hpow
  · exact q_elim_aux (l1 := 103) (l2 := 137) (by norm_num) (by norm_num)
      52 (by decide) 21 (by decide) (by decide) 76 30 (by decide) (by decide)
      69 (by decide) 35 (by decide) (by decide) 72 122 (by decide) (by decide)
      (by decide +kernel) hra hrb hpow
  · exact q_elim_aux (l1 := 229) (l2 := 419) (by norm_num) (by norm_num)
      115 (by decide) 158 (by decide) (by decide) 214 1 (by decide) (by decide)
      210 (by decide) 147 (by decide) (by decide) 139 248 (by decide) (by decide)
      (by decide +kernel) hra hrb hpow
  · exact q_elim_aux (l1 := 47) (l2 := 139) (by norm_num) (by norm_num)
      24 (by decide) 1 (by decide) (by decide) 8 25 (by decide) (by decide)
      70 (by decide) 95 (by decide) (by decide) 65 1 (by decide) (by decide)
      (by decide +kernel) hra hrb hpow
  · exact q_elim_aux (l1 := 59) (l2 := 233) (by norm_num) (by norm_num)
      30 (by decide) 27 (by decide) (by decide) 29 35 (by decide) (by decide)
      117 (by decide) 11 (by decide) (by decide) 4 37 (by decide) (by decide)
      (by decide +kernel) hra hrb hpow
  · exact q_elim_aux (l1 := 373) (l2 := 683) (by norm_num) (by norm_num)
      187 (by decide) 59 (by decide) (by decide) 109 346 (by decide) (by decide)
      342 (by decide) 178 (by decide) (by decide) 104 253 (by decide) (by decide)
      (by decide +kernel) hra hrb hpow

lemma unit_eq_e1_e2 (u : Rˣ) (hu : R.normPoly u.val = 1) :
    ∃ a b : ℤ, u = R.e1U ^ a * R.e2U ^ b := by
  obtain ⟨m, a, b, hm1, hm35, hpow⟩ := pow_mem_gen u hu
  revert a b hm1 hm35 hpow
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hm1 hm35 hpow
    by_cases hm_eq : m = 1
    · subst hm_eq; exact ⟨a, b, by simpa using hpow⟩
    · let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm_eq
      have hqd : q ∣ m := Nat.minFac_dvd m
      have hqle : q ≤ 35 := le_trans (Nat.le_of_dvd (by omega) hqd) hm35
      let m' := m / q
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
      have hm'_lt : m' < m := Nat.div_lt_self (by omega) hq.one_lt
      have hqm' : q * m' = m := Nat.mul_div_cancel' hqd
      let qa := a / (q : ℤ)
      let qb := b / (q : ℤ)
      let ra := (a % (q : ℤ)).toNat
      let rb := (b % (q : ℤ)).toNat
      have hra_lt : ra < q := by
        have hpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
        have h1 := Int.emod_nonneg a hpos.ne'
        have h2 := Int.emod_lt_of_pos a hpos
        omega
      have hrb_lt : rb < q := by
        have hpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
        have h1 := Int.emod_nonneg b hpos.ne'
        have h2 := Int.emod_lt_of_pos b hpos
        omega
      have ha_eq : a = (q : ℤ) * qa + (ra : ℤ) := by
        have hpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
        have h1 : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a hpos.ne'
        have h2 : (q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) = a := Int.mul_ediv_add_emod a (q : ℤ)
        have h3 : (ra : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg h1
        dsimp only [qa]; linarith
      have hb_eq : b = (q : ℤ) * qb + (rb : ℤ) := by
        have hpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
        have h1 : 0 ≤ b % (q : ℤ) := Int.emod_nonneg b hpos.ne'
        have h2 : (q : ℤ) * (b / (q : ℤ)) + b % (q : ℤ) = b := Int.mul_ediv_add_emod b (q : ℤ)
        have h3 : (rb : ℤ) = b % (q : ℤ) := Int.toNat_of_nonneg h1
        dsimp only [qb]; linarith
      let v : Rˣ := u ^ m' * R.e1U ^ (-qa) * R.e2U ^ (-qb)
      have hv_pow : v ^ q = R.e1U ^ ra * R.e2U ^ rb := by
        have hvq : v ^ q = u ^ (m' * q) * R.e1U ^ (-(q : ℤ) * qa) * R.e2U ^ (-(q : ℤ) * qb) := by
          simp only [v, mul_pow, ← pow_mul]
          have h1 : (R.e1U ^ (-qa)) ^ q = R.e1U ^ (-(q : ℤ) * qa) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
          have h2 : (R.e2U ^ (-qb)) ^ q = R.e2U ^ (-(q : ℤ) * qb) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
          rw [h1, h2]
        rw [hvq, mul_comm m' q, hqm', hpow, ha_eq, hb_eq]
        rw [zpow_add, zpow_add, zpow_natCast, zpow_natCast]
        have hc1 : R.e1U ^ ((q : ℤ) * qa) * R.e1U ^ (-(q : ℤ) * qa) = 1 := by
          rw [← zpow_add]; simp
        have hc2 : R.e2U ^ ((q : ℤ) * qb) * R.e2U ^ (-(q : ℤ) * qb) = 1 := by
          rw [← zpow_add]; simp
        calc R.e1U ^ ((q : ℤ) * qa) * R.e1U ^ ra * (R.e2U ^ ((q : ℤ) * qb) * R.e2U ^ rb) *
              R.e1U ^ (-(q : ℤ) * qa) * R.e2U ^ (-(q : ℤ) * qb)
            = (R.e1U ^ ((q : ℤ) * qa) * R.e1U ^ (-(q : ℤ) * qa)) *
              (R.e2U ^ ((q : ℤ) * qb) * R.e2U ^ (-(q : ℤ) * qb)) *
              (R.e1U ^ ra * R.e2U ^ rb) := by ac_rfl
          _ = R.e1U ^ ra * R.e2U ^ rb := by rw [hc1, hc2, one_mul, one_mul]
      obtain ⟨hra0, hrb0⟩ := q_elim_all q hq hqle hra_lt hrb_lt hv_pow
      rw [hra0, hrb0, pow_zero, pow_zero, mul_one] at hv_pow
      have hv_norm : R.normPoly v.val = 1 := by
        have h1 : R.normPoly ((u ^ m' : Rˣ).val) = 1 := by
          change R.normPoly (u.val ^ m') = 1; exact normPoly_pow u.val m' hu
        have h2 := normPoly_zpow R.e1U (-qa) R.normPoly_e1
        have h3 := normPoly_zpow R.e2U (-qb) R.normPoly_e2
        change R.normPoly ((u ^ m' : Rˣ).val * (R.e1U ^ (-qa) : Rˣ).val * (R.e2U ^ (-qb) : Rˣ).val) = 1
        rw [R.normPoly_mul, R.normPoly_mul, h1, h2, h3]; norm_num
      have hL0v : L0 v.val = 0 := by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
        have := L0_zpow v (q : ℤ) hv_norm
        simp only [zpow_natCast, hv_pow, Units.val_one, L0_one, Int.cast_natCast] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hq0
      have hL1v : L1 v.val = 0 := by
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
        have := L1_zpow v (q : ℤ) hv_norm
        simp only [zpow_natCast, hv_pow, Units.val_one, L1_one, Int.cast_natCast] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hq0
      have hL2v : L2 v.val = 0 := by
        have := L_sum_eq_zero hv_norm; linarith
      have hv1 : v = 1 := Units.ext (eq_one_of_small_logs v.val hv_norm
        (by rw [hL0v, abs_zero]; norm_num)
        (by rw [hL1v, abs_zero]; norm_num)
        (by rw [hL2v, abs_zero]; norm_num))
      have hum' : u ^ m' = R.e1U ^ qa * R.e2U ^ qb := by
        calc u ^ m' = v * R.e2U ^ qb * R.e1U ^ qa := by
              simp only [v, zpow_neg]
              rw [mul_assoc (u ^ m' * (R.e1U ^ qa)⁻¹), inv_mul_cancel, mul_one, mul_assoc,
                inv_mul_cancel, mul_one]
          _ = 1 * R.e2U ^ qb * R.e1U ^ qa := by rw [hv1]
          _ = R.e1U ^ qa * R.e2U ^ qb := by rw [one_mul, mul_comm]
      exact ih m' hm'_lt qa qb hm'_pos (le_trans hm'_lt.le hm35) hum'

/-! ## Section 4: Skolem 19-adic elimination on u = e1^a * e2^b -/

def Congr (m : ℤ) (a b : R) : Prop := (m : R) ∣ (a - b)

lemma congr_refl (m : ℤ) (a : R) : Congr m a a := by
  unfold Congr; rw [sub_self]; exact dvd_zero _

lemma congr_symm {m : ℤ} {a b : R} (h : Congr m a b) : Congr m b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by linear_combination -hc⟩

lemma congr_trans {m : ℤ} {a b c : R} (h1 : Congr m a b) (h2 : Congr m b c) : Congr m a c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x + y, by linear_combination hx + hy⟩

lemma congr_mul {m : ℤ} {a b c d : R} (h1 : Congr m a b) (h2 : Congr m c d) :
    Congr m (a * c) (b * d) := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x * c + b * y, by linear_combination c * hx + b * hy⟩

lemma congr_pow {m : ℤ} {a b : R} (h : Congr m a b) (n : ℕ) : Congr m (a ^ n) (b ^ n) := by
  induction n with
  | zero => exact congr_refl m 1
  | succ n ih => rw [pow_succ, pow_succ]; exact congr_mul ih h

lemma congr_zpow_one {m : ℤ} {u : Rˣ} (h : Congr m u.val 1) (n : ℤ) :
    Congr m ((u ^ n : Rˣ).val) 1 := by
  have hinv : Congr m u.inv 1 := by
    have h1 := congr_mul h (congr_refl m u.inv)
    rw [u.val_inv, one_mul] at h1
    exact congr_symm h1
  cases n with
  | ofNat k =>
    change Congr m (u.val ^ k) 1
    simpa using congr_pow h k
  | negSucc k =>
    change Congr m (u.inv ^ (k + 1)) 1
    simpa using congr_pow hinv (k + 1)

lemma congr_iff_coords (m : ℤ) (a b : R) :
    Congr m a b ↔
      m ∣ (a.c0 - b.c0) ∧ m ∣ (a.c1 - b.c1) ∧ m ∣ (a.c2 - b.c2) ∧
      m ∣ (a.c3 - b.c3) ∧ m ∣ (a.c4 - b.c4) := by
  unfold Congr
  rw [R.intCast_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨c.c0, ?_⟩, ⟨c.c1, ?_⟩, ⟨c.c2, ?_⟩, ⟨c.c3, ?_⟩, ⟨c.c4, ?_⟩⟩
    · simpa using congrArg R.c0 hc
    · simpa using congrArg R.c1 hc
    · simpa using congrArg R.c2 hc
    · simpa using congrArg R.c3 hc
    · simpa using congrArg R.c4 hc
  · rintro ⟨⟨k0, h0⟩, ⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, ⟨k4, h4⟩⟩
    refine ⟨⟨k0, k1, k2, k3, k4⟩, ?_⟩
    apply R.ext' <;> simp [h0, h1, h2, h3, h4]

private def modR (m : ℤ) (a : R) : R :=
  ⟨a.c0 % m, a.c1 % m, a.c2 % m, a.c3 % m, a.c4 % m⟩

private lemma congr_modR (m : ℤ) (a : R) : Congr m (modR m a) a := by
  rw [congr_iff_coords]
  have h : ∀ x : ℤ, m ∣ (x % m - x) := fun x => ⟨-(x / m), by linarith [Int.emod_add_mul_ediv x m]⟩
  exact ⟨h _, h _, h _, h _, h _⟩

private def powModR (m : ℤ) (a : R) : ℕ → R
  | 0 => 1
  | n + 1 => modR m (powModR m a n * a)

private lemma congr_powModR (m : ℤ) (a : R) (n : ℕ) : Congr m (powModR m a n) (a ^ n) := by
  induction n with
  | zero => exact congr_refl m 1
  | succ n ih =>
    rw [powModR, pow_succ]
    exact congr_trans (congr_modR m _) (congr_mul ih (congr_refl m a))

lemma e1_pow72_mod361 : Congr 361 (R.e1 ^ 72) ⟨1, 57, 171, 19, 171⟩ := by
  have h1 := congr_symm (congr_powModR 361 R.e1 72)
  have h2 : powModR 361 R.e1 72 = ⟨1, 57, 171, 19, 171⟩ := by decide +kernel
  rwa [h2] at h1

lemma e2_pow72_mod361 : Congr 361 (R.e2 ^ 72) ⟨1, 342, 133, 76, 190⟩ := by
  have h1 := congr_symm (congr_powModR 361 R.e2 72)
  have h2 : powModR 361 R.e2 72 = ⟨1, 342, 133, 76, 190⟩ := by decide +kernel
  rwa [h2] at h1

lemma e1_pow72_mod19 : Congr 19 (R.e1 ^ 72) 1 := by
  obtain ⟨c, hc⟩ := e1_pow72_mod361
  refine ⟨19 * c + ⟨0, 3, 9, 1, 9⟩, ?_⟩
  have h361 : (361 : R) = (19 : R) * (19 : R) := by norm_num
  have hdiff : (⟨1, 57, 171, 19, 171⟩ : R) - 1 = (19 : R) * ⟨0, 3, 9, 1, 9⟩ := by decide
  linear_combination hc + hdiff + c * h361

lemma e2_pow72_mod19 : Congr 19 (R.e2 ^ 72) 1 := by
  obtain ⟨c, hc⟩ := e2_pow72_mod361
  refine ⟨19 * c + ⟨0, 18, 7, 4, 10⟩, ?_⟩
  have h361 : (361 : R) = (19 : R) * (19 : R) := by norm_num
  have hdiff : (⟨1, 342, 133, 76, 190⟩ : R) - 1 = (19 : R) * ⟨0, 18, 7, 4, 10⟩ := by decide
  linear_combination hc + hdiff + c * h361

private def cond19B (u : R) : Bool :=
  ((u.c1 + u.c2) % 19 == 0) && ((u.c1 - u.c3) % 19 == 0) && ((u.c1 + u.c4) % 19 == 0)

private def checkMod19Loop : Bool :=
  let rec inner (p1 cur : R) (i j : ℕ) : Bool :=
    match j with
    | 0 => true
    | j' + 1 =>
      let ok := if i == 0 && j' == 71 then true else !cond19B cur
      ok && inner p1 (modR 19 (cur * R.e2)) i j'
  let rec outer (p1 : R) (i : ℕ) : Bool :=
    match i with
    | 0 => true
    | i' + 1 =>
      inner p1 p1 (72 - (i' + 1)) 72 && outer (modR 19 (p1 * R.e1)) i'
  outer 1 72

private lemma checkMod19Loop_true : checkMod19Loop = true := by decide +kernel

private lemma mod19_inner_spec (p1 cur : R) (i : ℕ) :
    ∀ (steps : ℕ), checkMod19Loop.inner p1 cur i steps = true →
    ∀ k : ℕ, k < steps →
      (i = 0 ∧ steps - 1 - k = 71) ∨ cond19B (modR 19 (cur * R.e2 ^ k)) = false := by
  intro steps
  induction steps generalizing cur with
  | zero => intro _ k hk; omega
  | succ s ih =>
    intro h k hk
    unfold checkMod19Loop.inner at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hok, hrest⟩
    cases k with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, mul_one]
      by_cases hcond : i = 0 ∧ s = 71
      · left; exact hcond
      · right
        have hb : (i == 0 && s == 71) = false := by
          cases hi : (i == 0) <;> cases hs : (s == 71) <;> simp_all
        rw [hb] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hok
        -- Note cond19B (modR 19 cur) = cond19B cur
        have hcm : cond19B (modR 19 cur) = cond19B cur := by
          simp only [cond19B, modR]
          have h1 : (cur.c1 % 19 + cur.c2 % 19) % 19 = (cur.c1 + cur.c2) % 19 := by omega
          have h2 : (cur.c1 % 19 - cur.c3 % 19) % 19 = (cur.c1 - cur.c3) % 19 := by omega
          have h3 : (cur.c1 % 19 + cur.c4 % 19) % 19 = (cur.c1 + cur.c4) % 19 := by omega
          rw [h1, h2, h3]
        rw [hcm]; exact hok
    | succ k' =>
      have hk' : k' < s := by omega
      have hrec := ih (modR 19 (cur * R.e2)) hrest k' hk'
      have hsub : s + 1 - 1 - (k' + 1) = s - 1 - k' := by omega
      rw [hsub]
      rcases hrec with hL | hR
      · left; exact hL
      · right
        have hcongr : Congr 19 (modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k'))
            (modR 19 (cur * R.e2 ^ (k' + 1))) := by
          have ha := congr_trans (congr_modR 19 _)
            (congr_mul (congr_modR 19 (cur * R.e2)) (congr_refl 19 (R.e2 ^ k')))
          have hb := congr_symm (congr_modR 19 (cur * R.e2 ^ (k' + 1)))
          have heq : cur * R.e2 * R.e2 ^ k' = cur * R.e2 ^ (k' + 1) := by
            rw [pow_succ']; ring
          rw [heq] at ha
          exact congr_trans ha hb
        rw [congr_iff_coords] at hcongr
        have hsame : cond19B (modR 19 (cur * R.e2 ^ (k' + 1))) =
            cond19B (modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')) := by
          obtain ⟨_, d1, d2, d3, d4⟩ := hcongr
          simp only [cond19B]
          have h1 : ((modR 19 (cur * R.e2 ^ (k' + 1))).c1 + (modR 19 (cur * R.e2 ^ (k' + 1))).c2) % 19 =
              ((modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')).c1 + (modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')).c2) % 19 := by
            obtain ⟨t1, ht1⟩ := d1; obtain ⟨t2, ht2⟩ := d2; omega
          have h2 : ((modR 19 (cur * R.e2 ^ (k' + 1))).c1 - (modR 19 (cur * R.e2 ^ (k' + 1))).c3) % 19 =
              ((modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')).c1 - (modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')).c3) % 19 := by
            obtain ⟨t1, ht1⟩ := d1; obtain ⟨t3, ht3⟩ := d3; omega
          have h3 : ((modR 19 (cur * R.e2 ^ (k' + 1))).c1 + (modR 19 (cur * R.e2 ^ (k' + 1))).c4) % 19 =
              ((modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')).c1 + (modR 19 (modR 19 (cur * R.e2) * R.e2 ^ k')).c4) % 19 := by
            obtain ⟨t1, ht1⟩ := d1; obtain ⟨t4, ht4⟩ := d4; omega
          rw [h1, h2, h3]
        rw [hsame]; exact hR

private lemma mod19_outer_spec :
    ∀ (steps : ℕ) (p1 : R), steps ≤ 72 →
    checkMod19Loop.outer p1 steps = true →
    ∀ (i j : ℕ), i < steps → j < 72 →
      (72 - steps + i = 0 ∧ j = 0) ∨ cond19B (modR 19 (p1 * R.e1 ^ i * R.e2 ^ j)) = false := by
  intro steps
  induction steps with
  | zero => intro _ _ _ i _ hi; omega
  | succ s ih =>
    intro p1 hs h i j hi hj
    unfold checkMod19Loop.outer at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hin, hout⟩
    cases i with
    | zero =>
      have h1 := mod19_inner_spec p1 p1 (72 - (s + 1)) 72 hin j hj
      simp only [Nat.add_zero, pow_zero, mul_one]
      rcases h1 with ⟨ha, hb⟩ | hR
      · left; exact ⟨ha, by omega⟩
      · right; exact hR
    | succ i' =>
      have hi' : i' < s := by omega
      have hrec := ih (modR 19 (p1 * R.e1)) (by omega) hout i' j hi' hj
      have hidx : 72 - (s + 1) + (i' + 1) = 72 - s + i' := by omega
      rw [hidx]
      rcases hrec with hL | hR
      · left; exact hL
      · right
        have hcongr : Congr 19 (modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j))
            (modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)) := by
          have ha := congr_trans (congr_modR 19 _)
            (congr_mul (congr_mul (congr_modR 19 (p1 * R.e1)) (congr_refl 19 (R.e1 ^ i')))
              (congr_refl 19 (R.e2 ^ j)))
          have hb := congr_symm (congr_modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j))
          have heq : p1 * R.e1 * R.e1 ^ i' * R.e2 ^ j = p1 * R.e1 ^ (i' + 1) * R.e2 ^ j := by
            rw [pow_succ']; ring
          rw [heq] at ha
          exact congr_trans ha hb
        rw [congr_iff_coords] at hcongr
        obtain ⟨_, d1, d2, d3, d4⟩ := hcongr
        have hsame : cond19B (modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)) =
            cond19B (modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)) := by
          simp only [cond19B]
          have h1 : ((modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)).c1 + (modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)).c2) % 19 =
              ((modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)).c1 + (modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)).c2) % 19 := by
            obtain ⟨t1, ht1⟩ := d1; obtain ⟨t2, ht2⟩ := d2; omega
          have h2 : ((modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)).c1 - (modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)).c3) % 19 =
              ((modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)).c1 - (modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)).c3) % 19 := by
            obtain ⟨t1, ht1⟩ := d1; obtain ⟨t3, ht3⟩ := d3; omega
          have h3 : ((modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)).c1 + (modR 19 (p1 * R.e1 ^ (i' + 1) * R.e2 ^ j)).c4) % 19 =
              ((modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)).c1 + (modR 19 (modR 19 (p1 * R.e1) * R.e1 ^ i' * R.e2 ^ j)).c4) % 19 := by
            obtain ⟨t1, ht1⟩ := d1; obtain ⟨t4, ht4⟩ := d4; omega
          rw [h1, h2, h3]
        rw [hsame]; exact hR

lemma mod19_forces_dvd72 {a b : ℤ}
    (hc : let u := (R.e1U ^ a * R.e2U ^ b : Rˣ).val
          u.c1 + u.c2 = 0 ∧ u.c1 - u.c3 = 0 ∧ u.c1 + u.c4 = 0) :
    (72 : ℤ) ∣ a ∧ (72 : ℤ) ∣ b := by
  let qa := a / 72
  let qb := b / 72
  let ra := (a % 72).toNat
  let rb := (b % 72).toNat
  have hra : ra < 72 := by omega
  have hrb : rb < 72 := by omega
  have ha_eq : a = 72 * qa + (ra : ℤ) := by omega
  have hb_eq : b = 72 * qb + (rb : ℤ) := by omega
  have h1 : Congr 19 ((R.e1U ^ (72 * qa) : Rˣ).val) 1 := by
    rw [zpow_mul]
    have h72 : Congr 19 ((R.e1U ^ (72 : ℕ) : Rˣ).val) 1 := e1_pow72_mod19
    simpa [zpow_natCast] using congr_zpow_one (u := R.e1U ^ (72 : ℕ)) h72 qa
  have h2 : Congr 19 ((R.e2U ^ (72 * qb) : Rˣ).val) 1 := by
    rw [zpow_mul]
    have h72 : Congr 19 ((R.e2U ^ (72 : ℕ) : Rˣ).val) 1 := e2_pow72_mod19
    simpa [zpow_natCast] using congr_zpow_one (u := R.e2U ^ (72 : ℕ)) h72 qb
  have hu_congr : Congr 19 ((R.e1U ^ a * R.e2U ^ b : Rˣ).val) (1 * R.e1 ^ ra * R.e2 ^ rb) := by
    rw [ha_eq, hb_eq, zpow_add, zpow_add, zpow_natCast, zpow_natCast]
    have hmul : ((R.e1U ^ (72 * qa) * R.e1U ^ ra * (R.e2U ^ (72 * qb) * R.e2U ^ rb) : Rˣ).val) =
        (R.e1U ^ (72 * qa) : Rˣ).val * R.e1 ^ ra * ((R.e2U ^ (72 * qb) : Rˣ).val * R.e2 ^ rb) := by
      simp [R.e1U, R.e2U]
    rw [hmul]
    have hc1 := congr_mul h1 (congr_refl 19 (R.e1 ^ ra))
    have hc2 := congr_mul h2 (congr_refl 19 (R.e2 ^ rb))
    have hc3 := congr_mul hc1 hc2
    simpa [one_mul, mul_assoc] using hc3
  have hcm := congr_trans hu_congr (congr_symm (congr_modR 19 (1 * R.e1 ^ ra * R.e2 ^ rb)))
  rw [congr_iff_coords] at hcm
  obtain ⟨_, d1, d2, d3, d4⟩ := hcm
  have htrue : cond19B (modR 19 (1 * R.e1 ^ ra * R.e2 ^ rb)) = true := by
    dsimp only at hc
    obtain ⟨hc1, hc2, hc3⟩ := hc
    obtain ⟨t1, ht1⟩ := d1; obtain ⟨t2, ht2⟩ := d2; obtain ⟨t3, ht3⟩ := d3; obtain ⟨t4, ht4⟩ := d4
    simp only [cond19B, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hspec := mod19_outer_spec 72 1 le_rfl checkMod19Loop_true ra rb hra hrb
  simp only [Nat.sub_self, zero_add] at hspec
  rcases hspec with ⟨hra0, hrb0⟩ | hfalse
  · constructor
    · exact ⟨qa, by omega⟩
    · exact ⟨qb, by omega⟩
  · rw [htrue] at hfalse; cases hfalse

/-! ### Elementary 19-adic lifting lemma and v_19 descent -/

lemma congr_pow_19 {k : ℕ} {h β : R} (hk : 1 ≤ k)
    (hh : Congr (19 ^ (k + 1)) h (1 + (19 ^ k : R) * β)) :
    Congr (19 ^ (k + 2)) (h ^ 19) (1 + (19 ^ (k + 1) : R) * β) := by
  obtain ⟨c, hc⟩ := hh
  have hEq : h = 1 + (19 ^ k : R) * (β + (19 : R) * c) := by
    have hpow : ((19 ^ (k + 1) : ℤ) : R) = (19 ^ k : R) * (19 : R) := by
      push_cast; rw [pow_succ]
    linear_combination hc + c * hpow
  let δ : R := β + (19 : R) * c
  rw [hEq, add_comm 1, add_pow]
  have hsplit : ∑ i ∈ Finset.range 20, ((19 ^ k : R) * δ) ^ i * 1 ^ (19 - i) * (Nat.choose 19 i : R) =
      1 + (19 ^ (k + 1) : R) * β + (19 ^ (k + 2) : R) * c +
      ∑ i ∈ (Finset.range 20).filter (fun i => 2 ≤ i),
        ((19 ^ k : R) * δ) ^ i * (Nat.choose 19 i : R) := by
    have hrange : Finset.range 20 = {0, 1} ∪ (Finset.range 20).filter (fun i => 2 ≤ i) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter]; omega
    conv_lhs => rw [hrange, Finset.sum_union (by decide)]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, Nat.cast_ofNat]
    simp only [δ, pow_succ]
    ring
  change Congr (19 ^ (k + 2)) (∑ i ∈ Finset.range 20, ((19 ^ k : R) * δ) ^ i * 1 ^ (19 - i) * (Nat.choose 19 i : R)) _
  rw [hsplit]
  unfold Congr
  have hcast : ((19 ^ (k + 2) : ℤ) : R) = (19 : R) ^ (k + 2) := by push_cast; rfl
  rw [hcast]
  have hsub : (1 + (19 : R) ^ (k + 1) * β + (19 : R) ^ (k + 2) * c +
      ∑ i ∈ (Finset.range 20).filter (fun i => 2 ≤ i),
        ((19 : R) ^ k * δ) ^ i * (Nat.choose 19 i : R)) - (1 + (19 : R) ^ (k + 1) * β) =
      (19 : R) ^ (k + 2) * c +
      ∑ i ∈ (Finset.range 20).filter (fun i => 2 ≤ i),
        ((19 : R) ^ k * δ) ^ i * (Nat.choose 19 i : R) := by ring
  rw [hsub]
  refine dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hi20, hi2⟩ := hi
  by_cases hi19 : i = 19
  · subst hi19
    rw [mul_pow, ← pow_mul]
    have hle : k + 2 ≤ k * 19 := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (19 : R) hle) _) _
  · have hdvd19_all : ∀ j < 19, 2 ≤ j → (19 : ℕ) ∣ Nat.choose 19 j := by decide
    have hdvd19 : (19 : ℕ) ∣ Nat.choose 19 i := hdvd19_all i (by omega) hi2
    obtain ⟨t, ht⟩ := hdvd19
    rw [ht, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← pow_mul]
    have hle : k + 1 ≤ k * i := by nlinarith
    have hpow : (19 : R) ^ (k + 2) ∣ (19 : R) ^ (k * i) * (19 : R) := by
      rw [← pow_succ]
      exact pow_dvd_pow (19 : R) (by omega)
    have hrearr : (19 : R) ^ (k * i) * δ ^ i * (19 * (t : R)) =
        ((19 : R) ^ (k * i) * 19) * (δ ^ i * (t : R)) := by ring
    rw [hrearr]
    exact dvd_mul_of_dvd_left hpow _

lemma congr_pow_19k (g α : R) (hg : Congr 361 g (1 + (19 : R) * α)) :
    ∀ k : ℕ, Congr (19 ^ (k + 2)) (g ^ (19 ^ k)) (1 + (19 ^ (k + 1) : R) * α) := by
  intro k
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have hpow : g ^ 19 ^ (k + 1) = (g ^ 19 ^ k) ^ 19 := by rw [← pow_mul, ← pow_succ]
    rw [hpow]
    exact congr_pow_19 (Nat.succ_pos k) ih

lemma congr_zpow_linear {k : ℕ} {h : Rˣ} {β : R} (hk : 1 ≤ k)
    (hh : Congr (19 ^ (k + 1)) h.val (1 + (19 ^ k : R) * β)) (t : ℤ) :
    Congr (19 ^ (k + 1)) ((h ^ t : Rˣ).val) (1 + (19 ^ k : R) * ((t : R) * β)) := by
  have hnat : ∀ (w β' : R), Congr (19 ^ (k + 1)) w (1 + (19 ^ k : R) * β') →
      ∀ n : ℕ, Congr (19 ^ (k + 1)) (w ^ n) (1 + (19 ^ k : R) * ((n : R) * β')) := by
    intro w β' hw n
    induction n with
    | zero => simp; exact congr_refl _ 1
    | succ n ih =>
      rw [pow_succ]
      have h1 := congr_mul ih hw
      refine congr_trans h1 ?_
      change (((19 : ℤ) ^ (k + 1) : ℤ) : R) ∣ _
      have hcast : (((19 : ℤ) ^ (k + 1) : ℤ) : R) = (19 : R) ^ (k + 1) := by push_cast; rfl
      rw [hcast]
      have hsub : (1 + (19 : R) ^ k * ((n : R) * β')) * (1 + (19 : R) ^ k * β') -
          (1 + (19 : R) ^ k * (((n + 1 : ℕ) : R) * β')) =
          (19 : R) ^ (2 * k) * ((n : R) * β' ^ 2) := by
        push_cast; rw [two_mul, pow_add]; ring
      rw [hsub]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (19 : R) (by omega)) _
  have hinv : Congr (19 ^ (k + 1)) h.inv (1 + (19 ^ k : R) * (-β)) := by
    have h1 := congr_mul hh (congr_refl (19 ^ (k + 1)) h.inv)
    rw [h.val_inv] at h1
    have h2 := congr_mul h1 (congr_refl (19 ^ (k + 1)) (1 + (19 ^ k : R) * (-β)))
    rw [one_mul] at h2
    refine congr_trans (congr_symm ?_) (congr_symm h2)
    unfold Congr
    have hcast : ((19 ^ (k + 1) : ℤ) : R) = (19 : R) ^ (k + 1) := by push_cast; rfl
    rw [hcast]
    have hsub : (1 + (19 : R) ^ k * β) * h.inv * (1 + (19 : R) ^ k * (-β)) - h.inv =
        (19 : R) ^ (2 * k) * (-β ^ 2 * h.inv) := by
      rw [two_mul, pow_add]; ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (19 : R) (by omega)) _
  cases t with
  | ofNat n =>
    change Congr _ (h.val ^ n) _
    simpa using hnat h.val β hh n
  | negSucc n =>
    change Congr _ (h.inv ^ (n + 1)) _
    have := hnat h.inv (-β) hinv (n + 1)
    convert this using 2
    push_cast; ring

lemma skolem_19_descent {a b : ℤ}
    (hc : let u := (R.e1U ^ (72 * a) * R.e2U ^ (72 * b) : Rˣ).val
          u.c1 + u.c2 = 0 ∧ u.c1 - u.c3 = 0 ∧ u.c1 + u.c4 = 0) :
    a = 0 ∧ b = 0 := by
  by_contra hne
  have hsum_pos : 0 < a.natAbs + b.natAbs := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    exact hne ⟨ha0, hb0⟩
  -- Pull out maximal common power of 19 dividing both a and b
  have hex : ∃ (k : ℕ) (a' b' : ℤ),
      a = (19 ^ k : ℤ) * a' ∧ b = (19 ^ k : ℤ) * b' ∧ ¬ ((19 : ℤ) ∣ a' ∧ (19 : ℤ) ∣ b') := by
    suffices ∀ (N : ℕ) (x y : ℤ), x.natAbs + y.natAbs ≤ N → 0 < x.natAbs + y.natAbs →
        ∃ (k : ℕ) (x' y' : ℤ),
          x = (19 ^ k : ℤ) * x' ∧ y = (19 ^ k : ℤ) * y' ∧ ¬ ((19 : ℤ) ∣ x' ∧ (19 : ℤ) ∣ y') by
      exact this (a.natAbs + b.natAbs) a b le_rfl hsum_pos
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x y hle hpos
      by_cases hd : (19 : ℤ) ∣ x ∧ (19 : ℤ) ∣ y
      · obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hd
        have hlt : x1.natAbs + y1.natAbs < N := by
          have h1 : x.natAbs = 19 * x1.natAbs := by rw [hx1, Int.natAbs_mul]; rfl
          have h2 : y.natAbs = 19 * y1.natAbs := by rw [hy1, Int.natAbs_mul]; rfl
          omega
        have hpos1 : 0 < x1.natAbs + y1.natAbs := by
          have h1 : x.natAbs = 19 * x1.natAbs := by rw [hx1, Int.natAbs_mul]; rfl
          have h2 : y.natAbs = 19 * y1.natAbs := by rw [hy1, Int.natAbs_mul]; rfl
          omega
        obtain ⟨k, x', y', hx', hy', hnd⟩ := ih (x1.natAbs + y1.natAbs) hlt x1 y1 le_rfl hpos1
        exact ⟨k + 1, x', y', by rw [hx1, hx', pow_succ]; ring, by rw [hy1, hy', pow_succ]; ring, hnd⟩
      · exact ⟨0, x, y, by simp, by simp, hd⟩
  obtain ⟨k, a', b', ha', hb', hnd⟩ := hex
  let g1U : Rˣ := R.e1U ^ (72 : ℕ)
  let g2U : Rˣ := R.e2U ^ (72 : ℕ)
  let α1 : R := ⟨0, 3, 9, 1, 9⟩
  let α2 : R := ⟨0, 18, 7, 4, 10⟩
  have hg1 : Congr 361 g1U.val (1 + (19 : R) * α1) := by
    have heq : (1 : R) + (19 : R) * α1 = ⟨1, 57, 171, 19, 171⟩ := by decide
    rw [heq]; exact e1_pow72_mod361
  have hg2 : Congr 361 g2U.val (1 + (19 : R) * α2) := by
    have heq : (1 : R) + (19 : R) * α2 = ⟨1, 342, 133, 76, 190⟩ := by decide
    rw [heq]; exact e2_pow72_mod361
  let h1U : Rˣ := g1U ^ (19 ^ k : ℕ)
  let h2U : Rˣ := g2U ^ (19 ^ k : ℕ)
  have hh1 : Congr (19 ^ (k + 2)) h1U.val (1 + (19 ^ (k + 1) : R) * α1) :=
    congr_pow_19k g1U.val α1 hg1 k
  have hh2 : Congr (19 ^ (k + 2)) h2U.val (1 + (19 ^ (k + 1) : R) * α2) :=
    congr_pow_19k g2U.val α2 hg2 k
  have hp1 := congr_zpow_linear (k := k + 1) (Nat.succ_pos k) hh1 a'
  have hp2 := congr_zpow_linear (k := k + 1) (Nat.succ_pos k) hh2 b'
  have hprod := congr_mul hp1 hp2
  have hu_eq : (R.e1U ^ (72 * a) * R.e2U ^ (72 * b) : Rˣ) = h1U ^ a' * h2U ^ b' := by
    simp only [h1U, h2U, g1U, g2U, ← zpow_natCast, ← zpow_mul, ha', hb']
    congr 2 <;> push_cast <;> ring
  have hlin : Congr (19 ^ (k + 2)) ((R.e1U ^ (72 * a) * R.e2U ^ (72 * b) : Rˣ).val)
      (1 + (19 ^ (k + 1) : R) * ((a' : R) * α1 + (b' : R) * α2)) := by
    rw [hu_eq]
    refine congr_trans hprod ?_
    unfold Congr
    have hcast : ((19 ^ (k + 2) : ℤ) : R) = (19 : R) ^ (k + 2) := by push_cast; rfl
    rw [hcast]
    have hsub : (1 + (19 : R) ^ (k + 1) * ((a' : R) * α1)) * (1 + (19 : R) ^ (k + 1) * ((b' : R) * α2)) -
        (1 + (19 : R) ^ (k + 1) * ((a' : R) * α1 + (b' : R) * α2)) =
        (19 : R) ^ (2 * (k + 1)) * (((a' : R) * α1) * ((b' : R) * α2)) := by
      rw [two_mul, pow_add]; ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (19 : R) (by omega)) _
  rw [congr_iff_coords] at hlin
  obtain ⟨_, d1, d2, d3, d4⟩ := hlin
  dsimp only at hc
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hrhs_c :
      (1 + (19 ^ (k + 1) : R) * ((a' : R) * α1 + (b' : R) * α2)).c1 = (19 : ℤ) ^ (k + 1) * (3 * a' + 18 * b') ∧
      (1 + (19 ^ (k + 1) : R) * ((a' : R) * α1 + (b' : R) * α2)).c2 = (19 : ℤ) ^ (k + 1) * (9 * a' + 7 * b') ∧
      (1 + (19 ^ (k + 1) : R) * ((a' : R) * α1 + (b' : R) * α2)).c3 = (19 : ℤ) ^ (k + 1) * (1 * a' + 4 * b') ∧
      (1 + (19 ^ (k + 1) : R) * ((a' : R) * α1 + (b' : R) * α2)).c4 = (19 : ℤ) ^ (k + 1) * (9 * a' + 10 * b') := by
    have h19 : ((19 : R) ^ (k + 1)) = ⟨(19 : ℤ) ^ (k + 1), 0, 0, 0, 0⟩ := by
      have : ((19 : R) ^ (k + 1)) = (((19 : ℤ) ^ (k + 1) : ℤ) : R) := by push_cast; rfl
      rw [this, R.intCast_eq]
    rw [h19, R.intCast_eq a', R.intCast_eq b']
    simp [α1, α2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [hrhs_c.1] at d1
  rw [hrhs_c.2.1] at d2
  rw [hrhs_c.2.2.1] at d3
  rw [hrhs_c.2.2.2] at d4
  have hF1 : (19 : ℤ) ^ (k + 2) ∣ ((19 : ℤ) ^ (k + 1) * (12 * a' + 25 * b')) := by
    obtain ⟨t1, ht1⟩ := d1; obtain ⟨t2, ht2⟩ := d2
    refine ⟨-(t1 + t2), ?_⟩
    linear_combination -ht1 - ht2 + hc1
  have hF2 : (19 : ℤ) ^ (k + 2) ∣ ((19 : ℤ) ^ (k + 1) * (2 * a' + 14 * b')) := by
    obtain ⟨t1, ht1⟩ := d1; obtain ⟨t3, ht3⟩ := d3
    refine ⟨-(t1 - t3), ?_⟩
    linear_combination -ht1 + ht3 + hc2
  have hpos19 : (0 : ℤ) < 19 ^ (k + 1) := by positivity
  have h19_F1 : (19 : ℤ) ∣ (12 * a' + 25 * b') := by
    obtain ⟨t, ht⟩ := hF1
    refine ⟨t, ?_⟩
    have hpow : (19 : ℤ) ^ (k + 2) = (19 : ℤ) ^ (k + 1) * 19 := pow_succ 19 (k + 1)
    rw [hpow] at ht
    nlinarith
  have h19_F2 : (19 : ℤ) ∣ (2 * a' + 14 * b') := by
    obtain ⟨t, ht⟩ := hF2
    refine ⟨t, ?_⟩
    have hpow : (19 : ℤ) ^ (k + 2) = (19 : ℤ) ^ (k + 1) * 19 := pow_succ 19 (k + 1)
    rw [hpow] at ht
    nlinarith
  have hd_a : (19 : ℤ) ∣ a' := by
    obtain ⟨t1, ht1⟩ := h19_F1; obtain ⟨t2, ht2⟩ := h19_F2
    -- 14*(12a' + 25b') - 25*(2a' + 14b') = 118*a', and 118 = 6*19 + 4, 5*4 = 20 = 19 + 1
    refine ⟨5 * (14 * t1 - 25 * t2) - 31 * a', ?_⟩
    linear_combination 70 * ht1 - 125 * ht2
  have hd_b : (19 : ℤ) ∣ b' := by
    obtain ⟨t1, ht1⟩ := h19_F1; obtain ⟨t2, ht2⟩ := h19_F2
    -- 12*(2a' + 14b') - 2*(12a' + 25b') = 118*b'
    refine ⟨5 * (12 * t2 - 2 * t1) - 31 * b', ?_⟩
    linear_combination 60 * ht2 - 10 * ht1
  exact hnd ⟨hd_a, hd_b⟩

/-! ## Section 5: Main theorem -/

theorem main_proof : OMA.R_mo_481127_R3.H1 := by
  intro x y _ _ hmod5 _ heq
  have hd5_diff : (5 : ℤ) ∣ (y - x) := by
    have h0 : ((y - x : ℤ) : ZMod 5) = 0 := by
      push_cast; rw [hmod5]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y - x) 5).mp h0
  have hd5_sum : (5 : ℤ) ∣ (2 * x + 3 * y) := by
    obtain ⟨t, ht⟩ := hd5_diff
    exact ⟨x + 3 * t, by linarith⟩
  obtain ⟨A, hA⟩ := hd5_sum
  obtain ⟨B, hB⟩ := hd5_diff
  let u : R := ⟨A, B, -B, B, -B⟩
  have hprod : (⟨2, 1, 0, 0, 0⟩ : R) * u = ⟨2 * x, y, 0, 0, 0⟩ := by
    apply R.ext' <;> simp [u] <;> linarith
  have hnorm_lhs : R.normPoly (⟨2, 1, 0, 0, 0⟩ : R) = 80 := by decide
  have hnorm_rhs : R.normPoly (⟨2 * x, y, 0, 0, 0⟩ : R) = 80 := by
    simp only [R.normPoly]
    linear_combination 16 * heq
  have hnorm_u : R.normPoly u = 1 := by
    have h := congrArg R.normPoly hprod
    rw [R.normPoly_mul, hnorm_lhs, hnorm_rhs] at h
    omega
  have hu_unit : IsUnit u := R.isUnit_of_normPoly_eq_one u hnorm_u
  obtain ⟨uU, huU⟩ := hu_unit
  have huU_norm : R.normPoly uU.val = 1 := by rwa [huU]
  obtain ⟨a, b, hab⟩ := unit_eq_e1_e2 uU huU_norm
  have hcond : let w := (R.e1U ^ a * R.e2U ^ b : Rˣ).val
      w.c1 + w.c2 = 0 ∧ w.c1 - w.c3 = 0 ∧ w.c1 + w.c4 = 0 := by
    rw [← hab, huU]
    simp [u]
  obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := mod19_forces_dvd72 hcond
  have hcond2 : let w := (R.e1U ^ (72 * a1) * R.e2U ^ (72 * b1) : Rˣ).val
      w.c1 + w.c2 = 0 ∧ w.c1 - w.c3 = 0 ∧ w.c1 + w.c4 = 0 := by
    rwa [← ha1, ← hb1]
  obtain ⟨ha0, hb0⟩ := skolem_19_descent hcond2
  have hu1 : u = 1 := by
    rw [← huU, hab, ha1, hb1, ha0, hb0]
    simp
  have hA1 : A = 1 := by simpa [u] using congrArg R.c0 hu1
  have hB0 : B = 0 := by simpa [u] using congrArg R.c1 hu1
  constructor <;> linarith

end Thue2x5_3y5

theorem OMA.solution : OMA.R_mo_481127_R3.H1 :=
  Thue2x5_3y5.main_proof

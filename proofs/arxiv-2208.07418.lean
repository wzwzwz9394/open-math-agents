import OMAStatements.S_arxiv_2208_07418

/-!
# Mixed identities in the projective special orthogonal group

This is the type D case of Bradford, Ersoy, Schneider and Thom, *Mixed identities
for simple locally finite groups*, arXiv:2608.14537, Corollary 4.13. We specialize
the complexification and critical-constant argument to matrices.

Replace each variable by two involutions. Each involution negates the span of
two vectors a + t b and c + t d in a real orthonormal four-frame. Clearing its
denominator 1 + t² gives a polynomial matrix H. At t = I it factors as -2 F Fᵀ,
where the columns of F span a totally isotropic complex plane.

A constant projective word would give a zero matrix at I, by continuing the
squares of individual entries. But each factor can pass its two-dimensional
image through the preceding factor if the intervening 2 by 2 compression is
invertible. We show that these finitely many determinants can all be made
nonzero. The crucial case is the same frame on both sides of a coefficient.
There we diagonalize its symmetric part and test signed coordinate frames.
-/

namespace DWord
noncomputable section
open Matrix

/-! ## A reduced expression and the substitution by pairs of involutions -/

section Words
open Monoid.Coprod
variable {G : Type} [Group G] {d : ℕ}

abbrev Key (d : ℕ) := Fin d × Bool

def flipK (i : Key d) : Key d := (i.1, !i.2)

theorem flipK_flip (i : Key d) : flipK (flipK i) = i := by simp [flipK]
theorem ne_flip (i : Key d) : i ≠ flipK i := by
  rcases i with ⟨i,_|_⟩ <;> simp [flipK]

def gen (i : Key d) : FreeGroup (Fin d) :=
  if i.2 then FreeGroup.of i.1 else (FreeGroup.of i.1)⁻¹

theorem gen_flip (i : Key d) : gen (flipK i) = (gen i)⁻¹ := by
  rcases i with ⟨i,_|_⟩ <;> simp [gen, flipK]

def letters : List (Key d × G) → Monoid.Coprod G (FreeGroup (Fin d))
  | [] => 1
  | (i, g) :: l => inr (gen i) * (inl g * letters l)

def allows (i : Key d) (g : G) : List (Key d × G) → Prop
  | [] => True
  | (j, _) :: _ => g ≠ 1 ∨ flipK i ≠ j

def reduced : List (Key d × G) → Prop
  | [] => True
  | (i,g) :: l => allows i g l ∧ reduced l

def express (w : Monoid.Coprod G (FreeGroup (Fin d))) :=
  ∃ g l, reduced l ∧ w = inl g * letters l

theorem prepend (i : Key d) {w : Monoid.Coprod G (FreeGroup (Fin d))}
    (h : express w) : express (inr (gen i) * w) := by
  obtain ⟨g,l,h,rfl⟩ := h
  by_cases a : allows i g l
  · exact ⟨1,(i,g)::l,⟨a,h⟩,by rw [map_one, one_mul, letters]⟩
  cases l with
  | nil => exact (a trivial).elim
  | cons j l =>
    obtain ⟨j,b⟩ := j
    simp only [allows, not_or, not_not] at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨b,l,h.2,by rw [letters, gen_flip, map_one, one_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, one_mul]⟩

theorem express_all (w : Monoid.Coprod G (FreeGroup (Fin d))) : express w := by
  induction w using Monoid.Coprod.induction_on' with
  | one => exact ⟨1,[],trivial,by simp [letters]⟩
  | inl_mul a x ih =>
    obtain ⟨g,l,h,rfl⟩ := ih
    exact ⟨a*g,l,h,by rw [map_mul, mul_assoc]⟩
  | inr_mul n x ih =>
    induction n using FreeGroup.induction_on generalizing x with
    | C1 => simpa using ih
    | of i => exact prepend (i,true) ih
    | inv_of i _ => exact prepend (i,false) ih
    | mul a b ha hb => rw [map_mul, mul_assoc]; exact ha _ (hb _ ih)

/-- Replace a generator by two involutions in order, and its inverse in reverse order. -/
def doubleL : List (Key d × G) → List (Key d × G)
  | [] => []
  | (i,g)::l => (i,1)::(flipK i,g)::doubleL l

def clean : List (Key d × G) → Prop
  | [] => True
  | (i,g)::l => (∀ j h t, l = (j,h)::t → g ≠ 1 ∨ i ≠ j) ∧ clean l

theorem double_clean {l : List (Key d × G)} (h : reduced l) : clean (doubleL l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    refine ⟨?_,?_,ih h.2⟩
    · intro j b t e
      simp only [List.cons.injEq, Prod.mk.injEq] at e
      exact Or.inr (e.1.1 ▸ ne_flip i)
    · intro j b t e
      cases l with
      | nil => cases e
      | cons a l =>
        obtain ⟨k,c⟩ := a
        simp only [doubleL, List.cons.injEq, Prod.mk.injEq] at e
        rw [← e.1.1]
        exact h.1

def evalL {M : Type} [Monoid M] (c : G → M) (x : Key d → M) :
    List (Key d × G) → M
  | [] => 1
  | (i,g)::l => x i * (c g * evalL c x l)

def sub (x : Key d → G) (i : Fin d) := x (i,true) * x (i,false)

theorem eval_double (x : Key d → G) (hx : ∀ i, (x i)⁻¹ = x i)
    (l : List (Key d × G)) :
    lift (MonoidHom.id G) (FreeGroup.lift (sub x)) (letters l) = evalL id x (doubleL l) := by
  induction l with
  | nil => simp [letters, doubleL, evalL]
  | cons a l ih =>
    obtain ⟨⟨i,_|_⟩,g⟩ := a <;>
      simp [letters, doubleL, evalL, ih, gen, sub, flipK, hx, mul_assoc]

end Words

/-! ## Orthogonal matrices and Householder reflections -/

abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev ZM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev SO (n : ℕ) := ↥(specialOrthogonalGroup (Fin n) ℝ)
abbrev Proj (n : ℕ) := SO n ⧸ Subgroup.center (SO n)
variable {n : ℕ}

def πs (n : ℕ) : SO n →* Proj n := QuotientGroup.mk' _
def rep (g : Proj n) : SO n := (QuotientGroup.mk'_surjective (Subgroup.center (SO n)) g).choose
theorem πrep (g : Proj n) : πs n (rep g) = g :=
  (QuotientGroup.mk'_surjective (Subgroup.center (SO n)) g).choose_spec

def Orth (U : M n) := Uᵀ * U = 1

theorem Orth.other {U : M n} (h : Orth U) : U * Uᵀ = 1 := by
  exact (mem_orthogonalGroup_iff _ _).mp ((mem_orthogonalGroup_iff' _ _).mpr h)

theorem Orth.tr {U : M n} (h : Orth U) : Orth Uᵀ := by
  rw [Orth, transpose_transpose]; exact h.other

theorem Orth.mul {U W : M n} (h : Orth U) (k : Orth W) : Orth (U*W) := by
  rw [Orth, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h, one_mul]
  exact k

theorem soOrth (g : SO n) : Orth g.val :=
  (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp g.property).1

theorem soDet (g : SO n) : g.val.det = 1 :=
  (mem_specialOrthogonalGroup_iff.mp g.property).2

theorem Orth.dot {U : M n} (h : Orth U) (x y : V n) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

theorem colDot {ι κ R : Type} [CommRing R] (U : Matrix (Fin n) ι R)
    (W : Matrix (Fin n) κ R) (i : ι) (j : κ) :
    U.col i ⬝ᵥ W.col j = (Uᵀ * W) i j := rfl

theorem Orth.cols {U : M n} (h : Orth U) (i j : Fin n) :
    U.col i ⬝ᵥ U.col j = if i = j then 1 else 0 := by
  rw [colDot, h, Matrix.one_apply]

theorem colMV {ι R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (U : Matrix (Fin n) ι R) (j : ι) : (A * U).col j = A *ᵥ U.col j := rfl

def ref (u : V n) : M n := 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

theorem ref_symm (u : V n) : (ref u)ᵀ = ref u := by
  simp [ref, transpose_sub, transpose_smul, transpose_vecMulVec]

theorem ref_apply (u v : V n) :
    ref u *ᵥ v = v - (2 / (u ⬝ᵥ u) * (u ⬝ᵥ v)) • u := by
  rw [ref, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp [mul_assoc, mul_comm]

theorem ref_sq (u : V n) : ref u * ref u = 1 := by
  by_cases h : u ⬝ᵥ u = 0
  · simp [ref, h]
  rw [ref, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
    smul_smul]
  rw [show (2 / (u ⬝ᵥ u)) * (2 / (u ⬝ᵥ u)) * (u ⬝ᵥ u) =
    2 / (u ⬝ᵥ u) + 2 / (u ⬝ᵥ u) by field_simp; ring, add_smul]
  abel

theorem ref_orth (u : V n) : Orth (ref u) := by rw [Orth, ref_symm, ref_sq]

theorem ref_det {u : V n} (h : u ≠ 0) : (ref u).det = -1 := by
  have hq : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp h
  have he : ref u = 1 + replicateCol Unit ((-(2 / (u ⬝ᵥ u))) • u) * replicateRow Unit u := by
    ext i j
    simp [ref, Matrix.mul_apply, vecMulVec_apply, sub_eq_add_neg, mul_assoc]
  rw [he, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem ref_send {u v : V n} (h : u ⬝ᵥ u = v ⬝ᵥ v) : ref (u-v) *ᵥ u = v := by
  rw [ref_apply]
  by_cases hv : u = v
  · simp [hv]
  have hn : (u-v) ⬝ᵥ (u-v) ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hv)
  rw [show 2 / ((u-v) ⬝ᵥ (u-v)) * ((u-v) ⬝ᵥ u) = 1 by
        field_simp
        simp only [sub_dotProduct, dotProduct_sub, h, dotProduct_comm u v]
        ring, one_smul, sub_sub_cancel]

theorem two_ref {u v : V n} (h : u ≠ 0) (k : v ≠ 0) :
    ref u * ref v ∈ specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', det_mul, ref_det h, ref_det k]
  exact ⟨(ref_orth u).mul (ref_orth v), by norm_num⟩

/-! ## Central elements are diagonal by commutation with double sign changes -/

theorem spare (hn : 8 ≤ n) (s : Finset (Fin n)) (h : s.card < 8) :
    ∃ i : Fin n, i ∉ s := by
  by_contra! H
  have he : s = Finset.univ := Finset.eq_univ_of_forall H
  simp [he] at h
  omega

theorem ref_diag (k : Fin n) : ref (Pi.single k 1) =
    diagonal (fun i => if i = k then (-1 : ℝ) else 1) := by
  ext i j
  by_cases a : i = k <;> by_cases b : j = k <;> by_cases c : i = j <;>
    simp_all [ref, dotProduct_single, vecMulVec_apply]
  all_goals norm_num

theorem cent_diag (hn : 8 ≤ n) (g : SO n) (hg : πs n g = 1)
    (i j : Fin n) (h : i ≠ j) : g.val i j = 0 := by
  obtain ⟨k,hk⟩ := spare hn {i,j} (by
    have := Finset.card_insert_le i ({j} : Finset (Fin n))
    simp at this
    omega)
  simp at hk
  let t : SO n := ⟨_,two_ref (u:=Pi.single i 1) (v:=Pi.single k 1)
    (by simp) (by simp)⟩
  have hc := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff g).mp hg) t
  have he : (ref (Pi.single i 1) * ref (Pi.single k 1) * g.val) i j =
      (g.val * (ref (Pi.single i 1) * ref (Pi.single k 1))) i j :=
    congrArg (fun z : SO n => z.val i j) hc
  rw [ref_diag, ref_diag, diagonal_mul_diagonal, diagonal_mul, mul_diagonal] at he
  simp [Ne.symm hk.1, Ne.symm hk.2, Ne.symm h] at he
  linarith

/-! ## Four reflections suffice to prescribe the first four columns -/

abbrev Frame (n : ℕ) := Fin 4 → V n

def ON (B : Frame n) := ∀ i j, B i ⬝ᵥ B j = if i = j then 1 else 0

theorem ON.map {B : Frame n} (h : ON B) {U : M n} (hu : Orth U) :
    ON (fun i => U *ᵥ B i) := fun i j => (hu.dot _ _).trans (h i j)

def idx (hn : 8 ≤ n) (i : Fin 4) : Fin n := ⟨i.val,by omega⟩

theorem idx_inj (hn : 8 ≤ n) : Function.Injective (idx hn) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)

def frameOf (hn : 8 ≤ n) (U : M n) : Frame n := fun i => U.col (idx hn i)

theorem Orth.frame (hn : 8 ≤ n) {U : M n} (h : Orth U) : ON (frameOf hn U) := by
  intro i j
  simp [frameOf, h.cols, (idx_inj hn).eq_iff]

abbrev Params (n : ℕ) := ℕ → V n

def param (p : Params n) : ℕ → M n
  | 0 => 1
  | k+1 => ref (p k) * param p k

theorem paramOrth (p : Params n) (k : ℕ) : Orth (param p k) := by
  induction k with
  | zero => simp [Orth,param]
  | succ k ih => exact (ref_orth _).mul ih

theorem param_congr (p q : Params n) (k : ℕ) (h : ∀ l < k, p l = q l) :
    param p k = param q k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [param, param, h k (by omega), ih (fun l hl => h l (by omega))]

theorem exists_param (hn : 8 ≤ n) {B : Frame n} (h : ON B) (k : ℕ) (hk : k ≤ 4) :
    ∃ p : Params n, (∀ l < k, p l ≠ 0) ∧
      ∀ j : Fin 4, j.val < k → frameOf hn (param p k) j = B j := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,hB⟩ := ih (by omega)
    let U := param p k
    have hu : Orth U := paramOrth p k
    let i : Fin 4 := ⟨k,by omega⟩
    let x := frameOf hn U i
    let y := B i
    obtain ⟨v,hv,hx,hfix⟩ : ∃ v : V n, v ≠ 0 ∧ ref v *ᵥ x = y ∧
        ∀ j : Fin 4, j.val < k → v ⬝ᵥ frameOf hn U j = 0 := by
      by_cases he : x = y
      · let m : Fin n := ⟨4,by omega⟩
        have hm : ∀ j : Fin 4, U.col m ⬝ᵥ frameOf hn U j = 0 := by
          intro j
          have hne : m ≠ idx hn j := by
            intro hj
            have : 4 = j.val := congrArg Fin.val hj
            omega
          simp [frameOf, hu.cols, hne]
        refine ⟨U.col m, ?_, ?_, fun j _ => hm j⟩
        · intro hz
          have := hu.cols m m
          simp [hz] at this
        · rw [ref_apply, show U.col m ⬝ᵥ x = 0 from hm i, mul_zero, zero_smul, sub_zero, he]
      refine ⟨x-y,sub_ne_zero.mpr he,ref_send ?_,?_⟩
      · exact (hu.frame hn i i).trans (h i i).symm
      · intro j hj
        have hij : i ≠ j := by intro e; have : k = j.val := congrArg Fin.val e; omega
        rw [sub_dotProduct, show x ⬝ᵥ frameOf hn U j = _ from hu.frame hn i j,
          show frameOf hn U j = B j from hB j hj, show y ⬝ᵥ B j = _ from h i j, sub_self]
    let q := Function.update p k v
    have hq : param q k = U := param_congr q p k fun l hl => Function.update_of_ne hl.ne _ _
    have hqk : q k = v := Function.update_self ..
    refine ⟨q,?_,?_⟩
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl|rfl
      · simpa [q,hl.ne] using hp l hl
      · rwa [hqk]
    · intro j hj
      rw [frameOf, param, hq, hqk, colMV]
      change ref v *ᵥ frameOf hn U j = B j
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|hj
      · rw [ref_apply, hfix j hj, mul_zero, zero_smul, sub_zero]
        exact hB j hj
      · rw [show j = i from Fin.ext hj]
        exact hx

/-! ## Complex planes and the determinant between two independent frames -/

def cm {ι κ : Type} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ := A.map Complex.ofRealHom

theorem cm_mul {ι κ μ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    cm (A*B) = cm A * cm B := Matrix.map_mul

theorem cm_one : cm (1 : M n) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem cm_smul {ι κ : Type} (c : ℝ) (A : Matrix ι κ ℝ) :
    cm (c • A) = (c:ℂ) • cm A := by ext; simp [cm]

def cv (x : V n) : Fin n → ℂ := fun i => x i

theorem cv_dot (x y : V n) : cv x ⬝ᵥ cv y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [cv,dotProduct]

theorem cv_mv (A : M n) (x : V n) : cm A *ᵥ cv x = cv (A *ᵥ x) := by
  ext; simp [cm,cv,mulVec,dotProduct]

def evenIdx (j : Fin 2) : Fin 4 := ⟨2*j.val, by omega⟩
def oddIdx (j : Fin 2) : Fin 4 := ⟨2*j.val+1, by omega⟩

abbrev PairM (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ

def F (B : Frame n) (z : ℂ) : PairM n := Matrix.of fun i j =>
  (B (evenIdx j) i : ℂ) + z * (B (oddIdx j) i : ℂ)

theorem Fcol (B : Frame n) (z : ℂ) (j : Fin 2) :
    (F B z).col j = cv (B (evenIdx j)) + z • cv (B (oddIdx j)) := rfl

theorem Fmap (B : Frame n) (z : ℂ) (A : M n) :
    F (fun i => A *ᵥ B i) z = cm A * F B z := by
  ext i j
  change (F (fun i => A *ᵥ B i) z).col j i = (cm A * F B z).col j i
  rw [Fcol, colMV, Fcol, mulVec_add, mulVec_smul, cv_mv, cv_mv]

theorem Fscale (B : Frame n) (z : ℂ) (a : ℝ) :
    F (a • B) z = (a:ℂ) • F B z := by
  ext i j
  simp [F]
  ring

theorem ON.gram {B : Frame n} (h : ON B) (z w : ℂ) :
    (F B z)ᵀ * F B w = (1+z*w) • (1 : ZM 2) := by
  ext i j
  rw [← colDot, Fcol, Fcol, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  unfold ON at h
  simp only [cv_dot, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num [evenIdx,oddIdx]

open Complex in
def edge (A : M n) (B D : Frame n) := ((F B I)ᵀ * cm A * F D I).det

open Complex in
theorem edge_move (A : M n) (ha : Orth A) {B : Frame n} (hb : ON B) :
    ∃ D : Frame n, ON D ∧ edge A B D ≠ 0 := by
  let s : Fin 4 → ℝ := ![1,-1,1,-1]
  let C : Frame n := fun i => s i • B i
  have hc : ON C := by
    intro i j
    unfold ON at hb
    simp only [C,smul_dotProduct,dotProduct_smul,hb,smul_eq_mul]
    by_cases e : i = j
    · subst j; fin_cases i <;> norm_num [s]
    · simp [e]
  have hf : F C I = F B (-I) := by
    ext i j
    fin_cases j <;> simp [F,C,s,evenIdx,oddIdx]
  refine ⟨_,hc.map ha.tr,?_⟩
  rw [edge, Fmap, hf, ← Matrix.mul_assoc, Matrix.mul_assoc _ (cm A), ← cm_mul,
    ha.other, cm_one, Matrix.mul_one, hb.gram, mul_neg, I_mul_I, det_smul]
  norm_num

/-! ## Polynomial curves, continuation and finite exceptional sets -/

section Curves
open Polynomial Filter
variable {α : Type} {z : α → ℂ} {f g : α → ℂ}

def PC (z : α → ℂ) (f : α → ℂ) := ∃ p : ℂ[X], ∀ t, p.eval (z t) = f t

theorem pcConst (z : α → ℂ) (c : ℂ) : PC z (fun _ => c) :=
  ⟨C c, fun _ => eval_C⟩

theorem pcVar (z : α → ℂ) : PC z z := ⟨X, fun _ => eval_X⟩

theorem PC.add (a : PC z f) (b : PC z g) : PC z (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q,fun t => by rw [eval_add, hp, hq]⟩

theorem PC.sub (a : PC z f) (b : PC z g) : PC z (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p-q,fun t => by rw [eval_sub, hp, hq]⟩

theorem PC.mul (a : PC z f) (b : PC z g) : PC z (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p*q,fun t => by rw [eval_mul, hp, hq]⟩

theorem PC.pow (a : PC z f) (k : ℕ) : PC z (fun t => f t ^ k) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p^k,fun t => by rw [eval_pow, hp]⟩

theorem pcSum {ι : Type} [Fintype ι] {u : α → ι → ℂ}
    (h : ∀ i, PC z (fun t => u t i)) : PC z (fun t => ∑ i, u t i) := by
  choose p hp using h
  exact ⟨∑ i, p i, fun t => by simp [eval_finsetSum, hp]⟩

theorem PC.continueReal {f : ℂ → ℂ} (a : PC id f) (h : ∀ t : ℝ, f t = 0)
    (z : ℂ) : f z = 0 := by
  obtain ⟨p,hp⟩ := a
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨t,rfl⟩
    change p.eval (id (t:ℂ)) = eval _ 0
    rw [hp, h, eval_zero]
  rw [← hp, he, eval_zero]

theorem PC.avoid {f : ℝ → ℂ} (a : PC Complex.ofReal f) {x : ℝ} (hx : f x ≠ 0) :
    ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨p,hp⟩ := a
  have hn : p ≠ 0 := by intro e; apply hx; rw [← hp, e, eval_zero]
  apply Filter.mem_cofinite.mpr
  refine ((finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn).subset ?_
  intro t ht
  change ¬f t ≠ 0 at ht
  change p.eval (↑t) = 0
  exact (hp t).trans (not_not.mp ht)

def PM {ι κ : Type} (z : α → ℂ) (U : α → Matrix ι κ ℂ) :=
  ∀ i j, PC z (fun t => U t i j)

theorem pmConst {ι κ : Type} (z : α → ℂ) (A : Matrix ι κ ℂ) :
    PM z (fun _ => A) := fun _ _ => pcConst _ _

theorem PM.mul {ι κ μ : Type} [Fintype κ] {U : α → Matrix ι κ ℂ} {W : α → Matrix κ μ ℂ}
    (a : PM z U) (b : PM z W) : PM z (fun t => U t * W t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact pcSum (fun k => (a i k).mul (b k j))

theorem PM.tr {ι κ : Type} {U : α → Matrix ι κ ℂ}
    (a : PM z U) : PM z (fun t => (U t)ᵀ) := fun i j => a j i

theorem PM.det {U : α → ZM 2} (h : PM z U) : PC z (fun t => (U t).det) := by
  simp only [det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

end Curves

/-! ## The polynomial family of scaled involutions -/

def H (B : Frame n) (z : ℂ) : ZM n :=
  (1+z^2) • (1 : ZM n) - (2 : ℂ) • (F B z * (F B z)ᵀ)

theorem Hpoly (B : Frame n) : PM id (H B) := by
  have hf : PM id (F B) := fun i j =>
    (pcConst _ _).add ((pcVar _).mul (pcConst _ _))
  intro i j
  simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((pcConst _ _).add ((pcVar _).pow 2)).mul (pcConst _ _)).sub
    ((pcConst _ _).mul ((hf.mul hf.tr) i j))

theorem scale_ref {u v : V n} {q : ℝ} (hq : q ≠ 0) (hu : u ⬝ᵥ u = q)
    (hv : v ⬝ᵥ v = q) (ho : u ⬝ᵥ v = 0) :
    q • (ref u * ref v) = q • (1 : M n) - (2 : ℝ) •
      (vecMulVec u u + vecMulVec v v) := by
  rw [ref, ref, hu, hv, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul,
    mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, ho, zero_smul,
    vecMulVec_zero, smul_zero, smul_zero, sub_zero, smul_sub, smul_sub, smul_smul, smul_smul,
    show q * (2/q) = 2 by field_simp, smul_add]
  abel

theorem ref_invol {u v : V n} (ho : u ⬝ᵥ v = 0) :
    ref u * ref v * (ref u * ref v) = 1 := by
  have h : ∀ x y : V n, x ⬝ᵥ y = 0 → ref x * ref y =
      1 - (2 / (x ⬝ᵥ x)) • vecMulVec x x - (2 / (y ⬝ᵥ y)) • vecMulVec y y := by
    intro x y e
    rw [ref, ref, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, e, zero_smul,
      vecMulVec_zero, smul_zero, smul_zero, sub_zero]
    abel
  have c : ref u * ref v = ref v * ref u := by
    rw [h _ _ ho, h _ _ ((dotProduct_comm v u).trans ho)]
    abel
  conv_lhs => lhs; rw [c]
  rw [mul_assoc, ← mul_assoc (ref u), ref_sq, one_mul, ref_sq]

theorem Hreal {B : Frame n} (hb : ON B) (t : ℝ) :
    ∃ g : SO n, g⁻¹ = g ∧ H B t = (1+(t:ℂ)^2) • cm g.val := by
  let u := B 0 + t • B 1
  let v := B 2 + t • B 3
  let q := 1+t^2
  have hq : q ≠ 0 := by unfold q; positivity
  unfold ON at hb
  have hu : u ⬝ᵥ u = q := by
    simp [u,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,hb,q,pow_two]
  have hv : v ⬝ᵥ v = q := by
    simp [v,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,hb,q,pow_two]
  have ho : u ⬝ᵥ v = 0 := by
    simp [u,v,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,hb]
  have hu' : u ≠ 0 := by intro e; apply hq; rw [← hu,e,zero_dotProduct]
  have hv' : v ≠ 0 := by intro e; apply hq; rw [← hv,e,zero_dotProduct]
  refine ⟨⟨_,two_ref hu' hv'⟩, inv_eq_of_mul_eq_one_right ?_,?_⟩
  · exact Subtype.ext (ref_invol ho)
  change H B t = _ • cm (ref u * ref v)
  rw [show (1+(t:ℂ)^2) = (q:ℂ) by simp [q], ← cm_smul, scale_ref hq hu hv ho]
  ext i j
  simp [H,F,evenIdx,oddIdx, Matrix.mul_apply,Fin.sum_univ_two,cm,vecMulVec_apply,u,v,q,
    Matrix.one_apply]
  split <;> push_cast <;> ring

/-! ## Clearing denominators in the frame parameters -/

def rawRef (v : V n) := (v ⬝ᵥ v) • (1 : M n) - (2 : ℝ) • vecMulVec v v

theorem rawRef_eq (v : V n) : rawRef v = (v ⬝ᵥ v) • ref v := by
  by_cases h : v ⬝ᵥ v = 0
  · have := dotProduct_self_eq_zero.mp h
    simp [this,rawRef]
  rw [rawRef,ref,smul_sub,smul_smul, show v ⬝ᵥ v * (2 / (v ⬝ᵥ v)) = 2 by field_simp]

def raw (p : Params n) : ℕ → M n
  | 0 => 1
  | k+1 => rawRef (p k) * raw p k

def fac (p : Params n) : ℕ → ℝ
  | 0 => 1
  | k+1 => (p k ⬝ᵥ p k) * fac p k

theorem raw_eq (p : Params n) (k : ℕ) : raw p k = fac p k • param p k := by
  induction k with
  | zero => simp [raw,fac,param]
  | succ k ih =>
    rw [raw,fac,param,rawRef_eq,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem fac_ne (p : Params n) (k : ℕ) (h : ∀ l < k, p l ≠ 0) : fac p k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    exact mul_ne_zero (mt dotProduct_self_eq_zero.mp (h k (by omega)))
      (ih fun l hl => h l (by omega))

def interpolate {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ) :=
  (1-t) • x + t • y

theorem rawPoly (p q : Params n) (k : ℕ) :
    PM Complex.ofReal (fun t => cm (raw (interpolate p q t) k)) := by
  induction k with
  | zero => simp only [raw]; exact pmConst _ _
  | succ k ih =>
    have hv : ∀ i, PC Complex.ofReal (fun t => (interpolate p q t k i : ℂ)) := by
      intro i
      simp only [interpolate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,
        Complex.ofReal_mul,Complex.ofReal_sub]
      exact (((pcConst _ _).sub (pcVar _)).mul (pcConst _ _)).add
        ((pcVar _).mul (pcConst _ _))
    simp only [raw,cm_mul]
    refine PM.mul ?_ ih
    intro i j
    simp only [rawRef,cm,Matrix.map_apply, Complex.ofRealHom_eq_coe,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,dotProduct,Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_sum]
    exact ((pcSum (fun l => (hv l).mul (hv l))).mul (pcConst _ _)).sub
      ((pcConst _ _).mul ((hv i).mul (hv j)))

open Complex in
theorem framePoly (hn : 8 ≤ n) (p q : Params n) :
    PM Complex.ofReal (fun t => F (frameOf hn (raw (interpolate p q t) 4)) I) := by
  intro i j
  have h := rawPoly p q 4
  exact (h i (idx hn (evenIdx j))).add ((pcConst _ I).mul (h i (idx hn (oddIdx j))))

def rEdge (hn : 8 ≤ n) (A : M n) (p q : Params n) :=
  edge A (frameOf hn (raw p 4)) (frameOf hn (raw q 4))

theorem rEdgePoly (hn : 8 ≤ n) (A : M n) (p q r s : Params n) :
    PC Complex.ofReal (fun t => rEdge hn A (interpolate p q t) (interpolate r s t)) :=
  (((framePoly hn p q).tr.mul (pmConst _ (cm A))).mul (framePoly hn r s)).det

theorem rEdge_eq (hn : 8 ≤ n) (A : M n) (p q : Params n) :
    rEdge hn A p q = (fac p 4 : ℂ)^2 * ((fac q 4 : ℂ)^2 *
      edge A (frameOf hn (param p 4)) (frameOf hn (param q 4))) := by
  rw [rEdge,raw_eq,raw_eq,edge,edge]
  change ((F (fac p 4 • frameOf hn (param p 4)) _)ᵀ * cm A *
    F (fac q 4 • frameOf hn (param q 4)) _).det = _
  rw [Fscale,Fscale,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    det_smul,det_smul,Fintype.card_fin]

theorem liftFrame (hn : 8 ≤ n) {B : Frame n} (hb : ON B) :
    ∃ p : Params n, fac p 4 ≠ 0 ∧ frameOf hn (param p 4) = B := by
  obtain ⟨p,hp,h⟩ := exists_param hn hb 4 le_rfl
  exact ⟨p,fac_ne p 4 hp,funext fun j => h j j.isLt⟩

/-! ## An orthogonal change of basis makes off-diagonal entries skew -/

def Sk (A : M n) := ∀ i j, i ≠ j → A j i = -A i j

theorem skew_basis (A : M n) :
    ∃ U : M n, Orth U ∧ Sk (Uᵀ * A * U) := by
  have h : (A + Aᵀ).IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial, transpose_add,
      transpose_transpose, add_comm]
  let W := h.eigenvectorUnitary
  let U : M n := W.val
  have hu : Orth U := by
    simpa [Orth, U, star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self W
  refine ⟨U,hu,?_⟩
  have e := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at e
  change star U * (A + Aᵀ) * star (star U) = _ at e
  rw [star_star] at e
  change star U * (A + Aᵀ) * U = _ at e
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.mul_add,
    Matrix.add_mul, show Uᵀ * Aᵀ * U = (Uᵀ * A * U)ᵀ by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]] at e
  intro i j hij
  have hij' := congrArg (fun T : M n => T i j) e
  simp only [Matrix.add_apply,transpose_apply, diagonal_apply, if_neg hij] at hij'
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hij')

theorem conj_det {U : M n} (hu : Orth U) (A : M n) : (Uᵀ * A * U).det = A.det := by
  rw [det_mul,det_mul,mul_right_comm,← det_mul,hu,det_one,one_mul]

theorem scalar_central {U : M n} (hu : Orth U) (g : SO n) {c : ℝ}
    (h : Uᵀ * g.val * U = c • (1 : M n)) : πs n g = 1 := by
  have hg : g.val = c • (1 : M n) := by
    have h' := congrArg (fun T : M n => U * T * Uᵀ) h
    rwa [← mul_assoc, ← mul_assoc, hu.other, one_mul, mul_assoc, hu.other, mul_one,
      Matrix.mul_smul, mul_one, Matrix.smul_mul, hu.other] at h'
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [Subgroup.mem_center_iff]
  intro w
  apply Subtype.ext
  change w.val * g.val = g.val * w.val
  rw [hg, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

/-! ## Vanishing determinants force the off-diagonal support to be a single pair at most -/

/-- The real and imaginary equations extracted from two choices of signs. -/
def Rel (A : M n) := ∀ a b c d : Fin n,
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  A a c * A b c = A a d * A b d ∧
  A a c * A b d + A b c * A a d = 0 ∧
  (A a a - A b b)*(A c c - A d d) + (A a c - A b d)^2 - (A b c + A a d)^2 = 0

open Complex in
theorem sign_eq {x y u v w t : ℝ}
    (h : (x:ℂ) * y + ((u:ℂ)-v + I*(w+t))^2 = 0)
    (k : (x:ℂ) * y + ((u:ℂ)+v + I*(w-t))^2 = 0) :
    u*w = t*v ∧ u*v+w*t = 0 ∧ x*y + (u-v)^2 - (w+t)^2 = 0 := by
  have hr := congrArg re h
  have kr := congrArg re k
  have hi := congrArg im h
  have ki := congrArg im k
  simp [pow_two] at hr kr hi ki
  exact ⟨by linarith only [hi,ki], by linarith only [hr,kr], by linarith only [hr]⟩

theorem Rel.noFork {A : M n} (r : Rel A) (s : Sk A) {a b c d : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : A a b ≠ 0) : A a c = 0 := by
  have h := (r a b c d ab ac ad bc bd cd).1
  have i := (r a c b d ac ab ad bc.symm cd bd).1
  have j := (r a d b c ad ab ac bd.symm cd.symm bc).1
  rw [s b c bc] at i
  rw [s b d bd,s c d cd] at j
  have e : A a b * A a c * A b c = 0 := by
    linear_combination (A a b / 2) * h - (A a c / 2) * i - (A a d / 2) * j
  by_contra q
  have z := (mul_eq_zero.mp e).resolve_left (mul_ne_zero p q)
  have k := (r a b c d ab ac ad bc bd cd).2.1
  rw [z,zero_mul,add_zero] at k
  have m := (r b c a d bc ab.symm bd ac.symm cd ad).1
  rw [s a b ab,s a c ac,(mul_eq_zero.mp k).resolve_left q,zero_mul] at m
  exact mul_ne_zero (neg_ne_zero.mpr p) (neg_ne_zero.mpr q) m

theorem Rel.isolated {A : M n} (r : Rel A) (s : Sk A) {a b c d : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (p : A a b ≠ 0) : A c d = 0 := by
  have h := (r a c b d ac ab ad bc.symm cd bd).2.1
  rw [r.noFork s ab ad ac bd bc cd.symm p,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left p

/-! ## Extracting the three equations by varying signs -/

open Complex

def std (a : Fin n) : V n := Pi.single a 1

theorem stdDot (a b : Fin n) : std a ⬝ᵥ std b = if a=b then 1 else 0 := by
  simp [std,dotProduct_single,Pi.single_apply, eq_comm]

theorem stdMat (A : M n) (a b : Fin n) :
    cv (std a) ⬝ᵥ cm A *ᵥ cv (std b) = (A a b : ℂ) := by
  rw [cv_mv,cv_dot,std,std,mulVec_single_one,single_dotProduct,one_mul,col_apply]

def testFrame (a b c d : Fin n) (t : ℝ) : Frame n :=
  ![std a, std b, std c, t • std d]

set_option maxHeartbeats 800000 in
theorem testON {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (t : ℝ) (ht : t*t = 1) :
    ON (testFrame a b c d t) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [testFrame,smul_dotProduct,dotProduct_smul,stdDot,
    ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm,ht]

theorem pairEntry (A : M n) (a b c d : Fin n) (s t : ℂ) :
    (cv (std a) + s • cv (std b)) ⬝ᵥ cm A *ᵥ (cv (std c) + t • cv (std d)) =
      (A a c : ℂ) + t*A a d + s*(A b c + t*A b d) := by
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,stdMat,smul_eq_mul]
  ring

theorem pairSelf (A : M n) (sk : Sk A) {a b : Fin n} (h : a ≠ b)
    (s : ℂ) (hs : s*s = -1) :
    (cv (std a) + s • cv (std b)) ⬝ᵥ cm A *ᵥ (cv (std a) + s • cv (std b)) =
      (A a a:ℂ) - A b b := by
  rw [pairEntry, sk a b h, Complex.ofReal_neg]
  linear_combination (A b b : ℂ) * hs

set_option maxHeartbeats 800000 in
theorem testEdge (A : M n) (sk : Sk A) {a b c d : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (t : ℝ) (ht : t*t = 1) :
    edge A (testFrame a b c d t) (testFrame a b c d t) =
      ((A a a:ℂ)-A b b)*((A c c:ℂ)-A d d) +
        ((A a c:ℂ)-t*A b d+I*(A b c + t*A a d))^2 := by
  let X := F (testFrame a b c d t) I
  have h0 : X.col 0 = cv (std a) + I • cv (std b) := rfl
  have h1 : X.col 1 = cv (std c) + (I*t) • cv (std d) := by
    unfold X; rw [Fcol]
    ext i
    simp [evenIdx,oddIdx,testFrame,cv,mul_assoc]
  have hi : I*t*(I*t) = -1 := by
    rw [mul_mul_mul_comm,I_mul_I,← Complex.ofReal_mul, ht, Complex.ofReal_one,mul_one]
  change (Xᵀ * cm A * X).det = _
  rw [Matrix.mul_assoc,det_fin_two]
  simp only [← colDot,colMV,h0,h1,pairSelf A sk ab I I_mul_I,pairSelf A sk cd (I*t) hi]
  rw [pairEntry,pairEntry,sk a c ac,sk b c bc,sk a d ad,sk b d bd]
  simp only [Complex.ofReal_neg]
  ring_nf
  all_goals simp [I_sq]; ring

theorem edge_rel {A : M n} (sk : Sk A)
    (h : ∀ B : Frame n, ON B → edge A B B = 0) : Rel A := by
  intro a b c d ab ac ad bc bd cd
  have z (t : ℝ) (ht : t*t = 1) := (testEdge A sk ab ac ad bc bd cd t ht).symm.trans
    (h _ (testON ab ac ad bc bd cd t ht))
  apply sign_eq
  · simpa using z 1 (by norm_num)
  · simpa [sub_eq_add_neg] using z (-1) (by norm_num)

theorem edge_conj (A U : M n) (B : Frame n) : edge (Uᵀ * A * U) B B =
    edge A (fun i => U *ᵥ B i) (fun i => U *ᵥ B i) := by
  rw [edge,edge,Fmap,transpose_mul,cm_mul,cm_mul,show cm Uᵀ = (cm U)ᵀ from rfl]
  simp only [Matrix.mul_assoc]

/-! ## Three spare axes give two equal signs and rule out the remaining pair -/

theorem diag_bound {A : M n} (h : Orth A) (a : Fin n) :
    -1 ≤ A a a ∧ A a a ≤ 1 := by
  have H := h.cols a a
  rw [if_pos rfl,dotProduct] at H
  have t : A a a * A a a ≤ 1 := by
    rw [← H]
    exact Finset.single_le_sum (f:=fun j => A j a * A j a)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
  constructor <;> nlinarith

theorem diag_sign {A : M n} (h : Orth A) (a : Fin n) (ha : ∀ i, i ≠ a → A i a = 0) :
    A a a = 1 ∨ A a a = -1 := by
  have H := h.cols a a
  rw [if_pos rfl,dotProduct,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    (fun i _ hi => by simp [ha i hi])] at H
  simp only [col_apply] at H
  exact sq_eq_one_iff.mp (by rw [sq,H])

theorem spare3 (hn : 8 ≤ n) (a b : Fin n) :
    ∃ c d e : Fin n, a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have sp (s : Finset (Fin n)) (hs : s.card < 8) := spare hn s hs
  have h1 := Finset.card_insert_le a ({b} : Finset (Fin n))
  rw [Finset.card_singleton] at h1
  obtain ⟨c,hc⟩ := sp {a,b} (by omega)
  have h2 := Finset.card_insert_le c ({a,b} : Finset (Fin n))
  obtain ⟨d,hd⟩ := sp {c,a,b} (by omega)
  have h3 := Finset.card_insert_le d ({c,a,b} : Finset (Fin n))
  obtain ⟨e,he⟩ := sp {d,c,a,b} (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hc hd he
  exact ⟨c,d,e,(Ne.symm hc.1),(Ne.symm hd.2.1),(Ne.symm he.2.2.1),(Ne.symm hc.2),(Ne.symm hd.2.2),
    (Ne.symm he.2.2.2),(Ne.symm hd.1),(Ne.symm he.2.1),(Ne.symm he.1)⟩

theorem Rel.diagonal (hn : 8 ≤ n) {A : M n} (r : Rel A) (s : Sk A) (h : Orth A)
    (a b : Fin n) (ab : a ≠ b) : A a b = 0 := by
  by_contra p
  have iso (c : Fin n) (ac : a ≠ c) (bc : b ≠ c) (i : Fin n) (ic : i ≠ c) :
      A i c = 0 := by
    obtain ⟨j,k,l,aj,ak,al,bj,bk,bl,jk,jl,kl⟩ := spare3 hn a b
    obtain ⟨d,ad,bd,cd⟩ : ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
      by_cases cj : c = j
      · exact ⟨k,ak,bk,cj.symm ▸ jk⟩
      · exact ⟨j,aj,bj,cj⟩
    by_cases ia : i = a
    · subst i; exact r.noFork s ab ac ad bc bd cd p
    by_cases ib : i = b
    · subst i
      exact r.noFork s ab.symm bc bd ac ad cd (by rw [s a b ab]; exact neg_ne_zero.mpr p)
    exact r.isolated s ab (Ne.symm ia) ac (Ne.symm ib) bc ic p
  have sign (c : Fin n) (ac : a ≠ c) (bc : b ≠ c) :=
    diag_sign h c (iso c ac bc)
  have contra (c d : Fin n) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
      (bd : b ≠ d) (cd : c ≠ d) (eq : A c c = A d d) : False := by
    have m := (r a c b d ac ab ad bc.symm cd bd).2.2
    rw [iso d ad bd c cd,s b c bc,iso c ac bc b bc,iso d ad bd a ad,← eq] at m
    have ha := diag_bound h a
    have hb := diag_bound h b
    have hpos := sq_pos_of_ne_zero p
    rcases sign c ac bc with t|t <;> rw [t] at m
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)]
  obtain ⟨c,d,e,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := spare3 hn a b
  have h1 := contra c d ac ad bc bd cd
  have h2 := contra c e ac ae bc be ce
  have h3 := contra d e ad ae bd be de
  rcases sign c ac bc with hc|hc <;> rcases sign d ad bd with hd|hd <;>
    rcases sign e ae be with he|he <;> solve
      | exact h1 (hc.trans hd.symm)
      | exact h2 (hc.trans he.symm)
      | exact h3 (hd.trans he.symm)

/-! ## Even dimension and determinant one exclude a single exceptional sign -/

theorem no_exception (ev : Even n) {A : M n} (detA : A.det = 1)
    (off : ∀ i j, i ≠ j → A i j = 0) (a : Fin n) (c : ℝ) (hc : c=1 ∨ c= -1)
    (he : A a a = -c) (h : ∀ i, i ≠ a → A i i = c) : False := by
  have e : A = c • ref (Pi.single a 1) := by
    rw [ref_diag]
    ext i j
    by_cases ij : i = j
    · subst j
      by_cases ia : i = a
      · simp [ia,he]
      · simp [ia,h i ia]
    · simp [ij,off i j ij]
  have hp : c^n = 1 := by
    rcases hc with rfl|rfl
    · simp
    · exact ev.neg_one_pow
  rw [e,det_smul,ref_det (by simp),Fintype.card_fin,hp] at detA
  norm_num at detA

theorem Rel.scalar (hn : 8 ≤ n) (ev : Even n) {A : M n} (r : Rel A) (s : Sk A)
    (h : Orth A) (detA : A.det = 1) : ∃ c : ℝ, A = c • (1 : M n) := by
  have off := r.diagonal hn s h
  have sign (i : Fin n) := diag_sign h i (fun j hj => off j i hj)
  have pairs (a b c d : Fin n) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
      (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
      A a a = A b b ∨ A c c = A d d := by
    have t := (r a b c d ab ac ad bc bd cd).2.2
    simpa [off a c ac,off b d bd,off b c bc,off a d ad,sub_eq_zero] using t
  have allEq (a b : Fin n) : A a a = A b b := by
    by_contra ne
    have ab : a ≠ b := by rintro rfl; contradiction
    obtain ⟨c,d,_,ac,ad,_,bc,bd,_,cd,_⟩ := spare3 hn a b
    have same (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) : A i i = A c c := by
      by_cases ic : i = c
      · rw [ic]
      exact (pairs a b i c ab ia.symm ac ib.symm bc ic).resolve_left ne
    have opp : A a a = - A b b := by
      rcases sign a with e|e <;> rcases sign b with f|f <;> first | exact (ne (e.trans f.symm)).elim | simp [e,f]
    rcases pairs a c b d ac ab ad bc.symm cd bd with e|e
    · apply no_exception ev detA off b (A c c) (sign c) (by rw [← e,opp,neg_neg])
      intro i ib
      by_cases ia : i = a
      · rwa [ia]
      exact same i ia ib
    · have f := e.trans (same d ad.symm bd.symm)
      apply no_exception ev detA off a (A c c) (sign c) (by rw [← f,opp])
      intro i ia
      by_cases ib : i = b
      · rwa [ib]
      exact same i ia ib
  let a : Fin n := ⟨0,by omega⟩
  refine ⟨A a a,?_⟩
  ext i j
  by_cases ij : i = j
  · subst j; simp [allEq i a]
  · simp [ij,off i j ij]

theorem crit (hn : 8 ≤ n) (ev : Even n) (g : SO n) (hg : πs n g ≠ 1) :
    ∃ B : Frame n, ON B ∧ edge g.val B B ≠ 0 := by
  obtain ⟨U,hu,sk⟩ := skew_basis g.val
  by_contra! h
  have r := edge_rel sk fun B hb => (edge_conj g.val U B).trans (h _ (hb.map hu))
  obtain ⟨c,hc⟩ := r.scalar hn ev sk ((hu.tr.mul (soOrth g)).mul hu)
    ((conj_det hu _).trans (soDet g))
  exact hg (scalar_central hu g hc)

/-! ## Choosing frames simultaneously by polynomial interpolation -/

section Selection

variable {d : ℕ}
abbrev Link (n d : ℕ) := Key d × Proj n × Key d

def edges : List (Key d × Proj n) → Set (Link n d)
  | [] => ∅
  | (i,g)::l => {e | ∃ j h u, l = (j,h)::u ∧ e=(i,g,j)} ∪ edges l

theorem finiteEdges (l : List (Key d × Proj n)) : (edges l).Finite := by
  induction l with
  | nil => exact Set.finite_empty
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    refine Set.Finite.union ?_ ih
    cases l with
    | nil => simp
    | cons a l =>
      obtain ⟨j,h⟩ := a
      refine (Set.finite_singleton (i,g,j)).subset ?_
      rintro e ⟨k,x,t,e',rfl⟩
      cases e'; rfl

theorem clean_edges {l : List (Key d × Proj n)} (hl : clean l) :
    ∀ e ∈ edges l, e.2.1 ≠ 1 ∨ e.1 ≠ e.2.2 := by
  induction l with
  | nil => simp [edges]
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    rintro e (⟨j,h,t,e',rfl⟩|he)
    · exact hl.1 j h t e'
    · exact ih hl.2 e he

theorem selectPC {E ι : Type} [AddCommGroup E] [Module ℝ E] {s : Set ι} (hs : s.Finite)
    (f : ι → E → ℂ)
    (poly : ∀ i x y, PC Complex.ofReal (fun t => f i (interpolate x y t)))
    (ok : ∀ i ∈ s, ∃ x, f i x ≠ 0) : ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi hs ih =>
    obtain ⟨x,hx⟩ := ok i (Set.mem_insert _ _)
    obtain ⟨y,hy⟩ := ih (fun j hj => ok j (Set.mem_insert_of_mem _ hj))
    have h : ∀ᶠ t in Filter.cofinite, ∀ j ∈ insert i s, f j (interpolate x y t) ≠ 0 := by
      rw [Filter.eventually_all_finite (hs.insert i)]
      intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl|hj
      · exact (poly j x y).avoid (x:=0) (by simpa [interpolate] using hx)
      · exact (poly j x y).avoid (x:=1) (by simpa [interpolate] using hy j hj)
    obtain ⟨t,ht⟩ := h.exists
    exact ⟨_,ht⟩

theorem select (hn : 8 ≤ n) (ev : Even n) {l : List (Key d × Proj n)} (hl : clean l) :
    ∃ B : Key d → Frame n, (∀ i, ON (B i)) ∧ ∀ e ∈ edges l,
      edge (rep e.2.1).val (B e.1) (B e.2.2) ≠ 0 := by
  let f := fun (e : Link n d) (p : Key d → Params n) =>
    rEdge hn (rep e.2.1).val (p e.1) (p e.2.2)
  have ok : ∀ e ∈ edges l, ∃ p, f e p ≠ 0 := by
    rintro ⟨i,g,j⟩ he
    by_cases h : i = j
    · subst j
      have hg : g ≠ 1 := (clean_edges hl _ he).resolve_right (not_not.mpr rfl)
      obtain ⟨B,hb,hne⟩ := crit hn ev (rep g) (by rwa [πrep])
      obtain ⟨p,hp,e⟩ := liftFrame hn hb
      refine ⟨fun _ => p, ?_⟩
      change rEdge hn (rep g).val p p ≠ 0
      rw [rEdge_eq,e]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp))
        (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp)) hne)
    · have hI : Orth (1 : M n) := by simp [Orth]
      obtain ⟨D,hd,hne⟩ := edge_move _ (soOrth (rep g)) (hI.frame hn)
      obtain ⟨p,hp,a⟩ := liftFrame hn (hI.frame hn)
      obtain ⟨q,hq,b⟩ := liftFrame hn hd
      refine ⟨fun k => if k=i then p else q,?_⟩
      simp only [f,if_true,if_neg (Ne.symm h),rEdge_eq,a,b]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp))
        (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hq)) hne)
  obtain ⟨p,hp⟩ := selectPC (finiteEdges l) f (fun e x y =>
    rEdgePoly hn _ (x e.1) (y e.1) (x e.2.2) (y e.2.2)) ok
  refine ⟨fun i => frameOf hn (param (p i) 4),fun i => (paramOrth _ _).frame hn,?_⟩
  intro e he h
  have hh := hp e he
  unfold f at hh
  rw [rEdge_eq, h, mul_zero, mul_zero] at hh
  exact hh rfl

end Selection

/-! ## Propagating the two-dimensional image through the whole product -/

section Products
variable {d : ℕ}

def Y (B : Key d → Frame n) (l : List (Key d × Proj n)) (z : ℂ) :=
  evalL (fun g => cm (rep g).val) (fun i => H (B i) z) l

theorem Ycons (B : Key d → Frame n) (l : List (Key d × Proj n))
    (i : Key d) (g : Proj n) (z : ℂ) :
    Y B ((i,g)::l) z = H (B i) z * (cm (rep g).val * Y B l z) := rfl

theorem Ypoly (B : Key d → Frame n) (l : List (Key d × Proj n)) : PM id (Y B l) := by
  induction l with
  | nil => exact pmConst id (1 : ZM n)
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    exact (Hpoly (B i)).mul ((pmConst id (cm (rep g).val)).mul ih)

theorem Yreal (B : Key d → Frame n) (l : List (Key d × Proj n)) (t : ℝ)
    (x : Key d → SO n) (h : ∀ i, H (B i) t = (1+(t:ℂ)^2) • cm (x i).val) :
    Y B l t = ((1+(t:ℂ)^2)^l.length) • cm (evalL rep x l).val := by
  induction l with
  | nil =>
    change (1 : ZM n) = _ • cm (1 : M n)
    simp [cm_one]
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    rw [Ycons,h,ih,List.length_cons,pow_succ' _ l.length,evalL]
    change _ = _ • cm ((x i).val * ((rep g).val * (evalL rep x l).val))
    rw [cm_mul,cm_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem Yproj (l : List (Key d × Proj n)) (x : Key d → SO n) :
    πs n (evalL rep x l) = evalL id (fun i => πs n (x i)) l := by
  induction l with
  | nil => simp [evalL]
  | cons a l ih =>
    obtain ⟨i,g⟩ := a
    rw [evalL,evalL,map_mul,map_mul,πrep,ih,id]

open Complex in
theorem HI (B : Frame n) : H B I = (-2:ℂ) • (F B I * (F B I)ᵀ) := by
  simp [H, I_sq]

theorem reach (X R : PairM n) (A : ZM n) (h : (Xᵀ * A * R).det ≠ 0) :
    ∃ S : PairM n, ((-2:ℂ) • (X * Xᵀ)) * A * S = X := by
  let T := (-2:ℂ) • (Xᵀ * A * R)
  have ht : IsUnit T.det := by
    rw [isUnit_iff_ne_zero]
    unfold T
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h
  refine ⟨R * T⁻¹,?_⟩
  have e : ((-2:ℂ) • (X * Xᵀ)) * A * R = X * T := by
    unfold T
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ht,Matrix.mul_one]

open Complex in
theorem Yreach (B : Key d → Frame n) (hb : ∀ i, ON (B i))
    (l : List (Key d × Proj n)) (i : Key d) (g : Proj n)
    (he : ∀ e ∈ edges ((i,g)::l), edge (rep e.2.1).val (B e.1) (B e.2.2) ≠ 0) :
    ∃ R : PairM n, Y B ((i,g)::l) I * R = F (B i) I := by
  induction l generalizing i g with
  | nil =>
    obtain ⟨D,_,hd⟩ := edge_move _ (soOrth (rep g)) (hb i)
    rw [Ycons,HI,show Y B [] I = 1 from rfl, mul_one]
    exact reach _ (F D I) _ hd
  | cons a l ih =>
    obtain ⟨j,h⟩ := a
    obtain ⟨R,hr⟩ := ih j h (fun e ee => he e (Or.inr ee))
    have hm : edge (rep g).val (B i) (B j) ≠ 0 :=
      he (i,g,j) (Or.inl ⟨j,h,l,rfl,rfl⟩)
    rw [Ycons,HI]
    apply reach _ R
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (Y B _ _),hr]
    exact hm

open Complex in
theorem Yne (B : Key d → Frame n) (hb : ∀ i, ON (B i))
    (l : List (Key d × Proj n)) (i : Key d) (g : Proj n)
    (he : ∀ e ∈ edges ((i,g)::l), edge (rep e.2.1).val (B e.1) (B e.2.2) ≠ 0) :
    Y B ((i,g)::l) I ≠ 0 := by
  obtain ⟨R,hr⟩ := Yreach B hb l i g he
  intro hz
  rw [hz, Matrix.zero_mul] at hr
  have e := (hb i).gram (-I) I
  rw [← hr,Matrix.mul_zero,neg_mul,I_mul_I] at e
  have := congrArg (fun T : ZM 2 => T 0 0) e
  norm_num at this

end Products

/-! ## Continuing the entry squares contradicts the nonzero image -/

theorem square_entry (hn : 8 ≤ n) (a b : SO n) (h : πs n a = πs n b)
    (i j : Fin n) : (a.val i j)^2 = (b.val i j)^2 := by
  let t := a * b⁻¹
  have ht : πs n t = 1 := by unfold t; rw [map_mul,map_inv,h,mul_inv_cancel]
  have hd := cent_diag hn t ht
  have hs := diag_sign (soOrth t) i (fun k hk => hd k i hk)
  have ha : a.val = t.val * b.val :=
    congrArg (fun g : SO n => g.val) (show a = t*b by simp [t])
  rw [ha,Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun k _ hk => by rw [hd i k (Ne.symm hk),zero_mul]),mul_pow]
  rcases hs with e|e <;> rw [e] <;> ring

variable {d : ℕ}

open Complex in
theorem constant_zero (hn : 8 ≤ n) (B : Key d → Frame n) (hb : ∀ i, ON (B i))
    (l : List (Key d × Proj n)) (hl : l ≠ []) (b : SO n)
    (h : ∀ x : Key d → Proj n, (∀ i, (x i)⁻¹ = x i) → evalL id x l = πs n b) :
    Y B l I = 0 := by
  ext i j
  let f : ℂ → ℂ := fun z => (Y B l z i j)^2 - ((1+z^2)^l.length * (b.val i j:ℂ))^2
  have hp : PC id f := ((Ypoly B l i j).pow 2).sub
    (((((pcConst id 1).add ((pcVar id).pow 2)).pow l.length).mul (pcConst id _)).pow 2)
  have hz (t : ℝ) : f t = 0 := by
    choose x hx he using fun k => Hreal (hb k) t
    have hh := h (fun k => πs n (x k)) (fun k => by rw [← map_inv,hx])
    rw [← Yproj] at hh
    have sq : ((evalL rep x l).val i j:ℂ)^2 = (b.val i j:ℂ)^2 := by
      exact_mod_cast square_entry hn _ _ hh i j
    unfold f
    rw [Yreal B l t x he,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_pow _ (b.val i j:ℂ)]
    change _ * ((evalL rep x l).val i j:ℂ)^2 - _ = _
    rw [sq,sub_self]
  have hi := hp.continueReal hz I
  have hnz : l.length ≠ 0 := by simpa using hl
  simpa [f,I_sq,zero_pow hnz] using hi

open Monoid.Coprod in
theorem no_constant (hn : 8 ≤ n) (ev : Even n)
    (w : Monoid.Coprod (Proj n) (FreeGroup (Fin d)))
    (hw : w ∉ Set.range (inl : Proj n →* Monoid.Coprod (Proj n) (FreeGroup (Fin d)))) :
    ∃ x y : Fin d → Proj n,
      lift (MonoidHom.id (Proj n)) (FreeGroup.lift x) w ≠
      lift (MonoidHom.id (Proj n)) (FreeGroup.lift y) w := by
  obtain ⟨a,l,hl,rfl⟩ := express_all w
  have hnz : doubleL l ≠ [] := by
    cases l with
    | nil => exact (hw ⟨a,by simp [letters]⟩).elim
    | cons j l => obtain ⟨i,g⟩ := j; simp [doubleL]
  obtain ⟨B,hb,he⟩ := select hn ev (double_clean hl)
  by_contra! h
  let v := lift (MonoidHom.id (Proj n)) (FreeGroup.lift (1 : Fin d → Proj n)) (letters l)
  have hz : Y B (doubleL l) I = 0 := by
    apply constant_zero hn B hb _ hnz (rep v)
    intro x hx
    rw [πrep,← eval_double x hx]
    have hh := h (sub x) 1
    rw [map_mul,map_mul, lift_apply_inl,lift_apply_inl] at hh
    exact mul_left_cancel hh
  generalize doubleL l = L at he hnz hz
  cases L with
  | nil => contradiction
  | cons j u =>
    obtain ⟨i,g⟩ := j
    exact Yne B hb u i g he hz

end
end DWord

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_07418.main := by
  intro r d hr w hw
  exact DWord.no_constant (n:=2*r) (d:=d) (by omega) (even_two_mul r) w hw

import OMAReductions.R_unitriangular_conjugacy_class_asymptotics_R1
import Mathlib

/-!
Lower bound for the number of conjugacy classes of `UT n F`:
`N_n(q) ≥ K_n * (q - 1) ^ nu(n)` for every `n ≥ 1` and every finite field `F` of size `q`,
implying `OMA.R_unitriangular_conjugacy_class_asymptotics_R1.H2`.

Method:
1. Via Burnside's lemma and `Matrix.rank_transpose`, the number of conjugacy classes of `UT n F`
   (adjoint orbits on strictly upper triangular matrices `ut_n(F)`) equals the number of
   coadjoint orbits of `UT n F` on `ut_n(F)` (`A ↦ π_ut((g⁻¹)ᵀ A gᵀ)`).
2. For any 3-noncrossing, 2-chain-free arc set `G` on `Fin n`, the matrices `A(G, c, d)`
   supported on `G.arcs` (with `c : G.arcs → Fˣ`) and `G.crSet` (with `d : G.crSet → F`)
   lie in pairwise distinct coadjoint orbits across distinct `(G, c, d)`, proved by
   elementary descending induction on the linear system `(A L)_{i,j} = (L B)_{i,j}` (`i < j`).
3. Using the extremal 3-noncrossing, 2-chain-free set partitions of Ming Yean Lim
   (arXiv:2612.04923, Tables 1–2), we construct `K n` distinct arc sets each satisfying
   `|Arc| + |Cr| = nu n`, yielding `K n * (q - 1) ^ nu n ≤ Nat.card (ConjClasses (UT n F))`.
4. Bernoulli's inequality yields `(1 - ε) * K n * q ^ nu n ≤ K n * (q - 1) ^ nu n` for large `q`.
-/

namespace UnitriangularLowerBound

open OMA.S_unitriangular_conjugacy_class_asymptotics
open Finset Matrix

section BurnsideDualOrbit

/-- Strictly upper triangular matrix coordinates on `Fin n`. -/
private abbrev UIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private def toMat {n : ℕ} {F : Type} [Zero F] (v : UIdx n → F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if h : i < j then v ⟨(i, j), h⟩ else 0

private def ofMat {n : ℕ} {F : Type} (M : Matrix (Fin n) (Fin n) F) : UIdx n → F :=
  fun p => M p.1.1 p.1.2

private lemma ofMat_toMat {n : ℕ} {F : Type} [Zero F] (v : UIdx n → F) :
    ofMat (toMat v) = v := by
  funext ⟨⟨i, j⟩, h⟩
  simp [ofMat, toMat, h]

private lemma toMat_strictUpper {n : ℕ} {F : Type} [Zero F] (v : UIdx n → F)
    {i j : Fin n} (h : ¬ i < j) : toMat v i j = 0 := by
  simp [toMat, h]

private lemma toMat_ofMat_of_strictUpper {n : ℕ} {F : Type} [Zero F]
    (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i j : Fin n, ¬ i < j → M i j = 0) :
    toMat (ofMat M) = M := by
  ext i j
  by_cases hij : i < j
  · simp [toMat, ofMat, hij]
  · simp [toMat, hij, hM i j hij]

private lemma strictUpper_mul_upper {n : ℕ} {F : Type} [CommRing F]
    {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i j : Fin n, ¬ i < j → A i j = 0)
    (hB : B.IsUpperTriangular) :
    ∀ i j : Fin n, ¬ i < j → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i < k
  · have hjk : j < k := lt_of_le_of_lt (not_lt.mp hij) hik
    rw [hB hjk, mul_zero]
  · rw [hA i k hik, zero_mul]

private lemma upper_mul_strictUpper {n : ℕ} {F : Type} [CommRing F]
    {A B : Matrix (Fin n) (Fin n) F}
    (hA : A.IsUpperTriangular)
    (hB : ∀ i j : Fin n, ¬ i < j → B i j = 0) :
    ∀ i j : Fin n, ¬ i < j → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkj : k < j
  · have hki : k < i := lt_of_lt_of_le hkj (not_lt.mp hij)
    rw [hA hki, zero_mul]
  · rw [hB k j hkj, mul_zero]

private lemma lower_mul_lower {n : ℕ} {F : Type} [CommRing F]
    {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i j : Fin n, i < j → A i j = 0)
    (hB : ∀ i j : Fin n, i < j → B i j = 0) :
    ∀ i j : Fin n, i < j → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i < k
  · rw [hA i k hik, zero_mul]
  · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
    rw [hB k j hkj, mul_zero]

private lemma ut_mat_upper {n : ℕ} {F : Type} [Field F] (g : UT n F) :
    ((g : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F).IsUpperTriangular :=
  g.2.1

private lemma ut_mat_diag {n : ℕ} {F : Type} [Field F] (g : UT n F) (i : Fin n) :
    ((g : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = 1 :=
  g.2.2 i

private lemma ut_mat_transpose_lower {n : ℕ} {F : Type} [Field F] (g : UT n F) :
    ∀ i j : Fin n, i < j →
      (((g : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F)ᵀ) i j = 0 := by
  intro i j hij
  exact g.2.1 hij

/-- Matrix of `g : UT n F`. -/
private def utM {n : ℕ} {F : Type} [Field F] (g : UT n F) : Matrix (Fin n) (Fin n) F :=
  (g : Matrix.GeneralLinearGroup (Fin n) F)

private lemma utM_one {n : ℕ} {F : Type} [Field F] : utM (1 : UT n F) = 1 := rfl

private lemma utM_mul {n : ℕ} {F : Type} [Field F] (g h : UT n F) :
    utM (g * h) = utM g * utM h := rfl

private lemma utM_mul_inv {n : ℕ} {F : Type} [Field F] (g : UT n F) :
    utM g * utM g⁻¹ = 1 := by
  rw [← utM_mul, mul_inv_cancel, utM_one]

private lemma utM_inv_mul {n : ℕ} {F : Type} [Field F] (g : UT n F) :
    utM g⁻¹ * utM g = 1 := by
  rw [← utM_mul, inv_mul_cancel, utM_one]

/-- Adjoint action of `UT n F` on strictly upper triangular coordinates. -/
private def adjAct {n : ℕ} {F : Type} [Field F] (g : UT n F) (v : UIdx n → F) : UIdx n → F :=
  ofMat (utM g * toMat v * utM g⁻¹)

private lemma toMat_adjAct {n : ℕ} {F : Type} [Field F] (g : UT n F) (v : UIdx n → F) :
    toMat (adjAct g v) = utM g * toMat v * utM g⁻¹ := by
  apply toMat_ofMat_of_strictUpper
  exact strictUpper_mul_upper
    (upper_mul_strictUpper (ut_mat_upper g) (fun _ _ h => toMat_strictUpper v h))
    (ut_mat_upper g⁻¹)

/-- Coadjoint action of `UT n F` on strictly upper triangular coordinates. -/
private def coadjAct {n : ℕ} {F : Type} [Field F] (g : UT n F) (v : UIdx n → F) : UIdx n → F :=
  ofMat ((utM g⁻¹)ᵀ * toMat v * (utM g)ᵀ)

/-- Wrapper types to attach distinct `MulAction` instances to `UIdx n → F`. -/
private structure AdjVec (n : ℕ) (F : Type) where
  val : UIdx n → F

private structure CoadjVec (n : ℕ) (F : Type) where
  val : UIdx n → F

private lemma AdjVec.ext {n : ℕ} {F : Type} {a b : AdjVec n F} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private lemma CoadjVec.ext {n : ℕ} {F : Type} {a b : CoadjVec n F} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private instance {n : ℕ} {F : Type} [Fintype F] : Fintype (AdjVec n F) :=
  Fintype.ofEquiv (UIdx n → F) ⟨AdjVec.mk, AdjVec.val, fun _ => rfl, fun _ => rfl⟩

private instance {n : ℕ} {F : Type} [Fintype F] : Fintype (CoadjVec n F) :=
  Fintype.ofEquiv (UIdx n → F) ⟨CoadjVec.mk, CoadjVec.val, fun _ => rfl, fun _ => rfl⟩

private instance adjMulAction {n : ℕ} {F : Type} [Field F] : MulAction (UT n F) (AdjVec n F) where
  smul g v := ⟨adjAct g v.val⟩
  one_smul v := by
    apply AdjVec.ext
    show ofMat (utM (1 : UT n F) * toMat v.val * utM (1 : UT n F)⁻¹) = v.val
    simp [utM_one, ofMat_toMat]
  mul_smul g h v := by
    apply AdjVec.ext
    show ofMat (utM (g * h) * toMat v.val * utM (g * h)⁻¹) =
      ofMat (utM g * toMat (adjAct h v.val) * utM g⁻¹)
    rw [toMat_adjAct, utM_mul, _root_.mul_inv_rev, utM_mul]
    congr 1
    simp only [Matrix.mul_assoc]

private instance coadjMulAction {n : ℕ} {F : Type} [Field F] : MulAction (UT n F) (CoadjVec n F) where
  smul g v := ⟨coadjAct g v.val⟩
  one_smul v := by
    apply CoadjVec.ext
    show ofMat ((utM (1 : UT n F)⁻¹)ᵀ * toMat v.val * (utM (1 : UT n F))ᵀ) = v.val
    simp [utM_one, ofMat_toMat]
  mul_smul g h v := by
    apply CoadjVec.ext
    show coadjAct (g * h) v.val = coadjAct g (coadjAct h v.val)
    unfold coadjAct
    set M := (utM h⁻¹)ᵀ * toMat v.val * (utM h)ᵀ
    set R := M - toMat (ofMat M)
    have hR : ∀ i j : Fin n, i < j → R i j = 0 := by
      intro i j hij
      simp [R, toMat, ofMat, hij]
    have hconjR : ∀ i j : Fin n, i < j → ((utM g⁻¹)ᵀ * R * (utM g)ᵀ) i j = 0 :=
      lower_mul_lower (lower_mul_lower (ut_mat_transpose_lower g⁻¹) hR)
        (ut_mat_transpose_lower g)
    have hEq : (utM (g * h)⁻¹)ᵀ * toMat v.val * (utM (g * h))ᵀ -
        (utM g⁻¹)ᵀ * toMat (ofMat M) * (utM g)ᵀ = (utM g⁻¹)ᵀ * R * (utM g)ᵀ := by
      rw [_root_.mul_inv_rev, utM_mul, utM_mul, Matrix.transpose_mul, Matrix.transpose_mul]
      dsimp only [R, M]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    funext ⟨⟨i, j⟩, hij⟩
    have h0 := hconjR i j hij
    rw [← hEq] at h0
    simp only [Matrix.sub_apply, sub_eq_zero] at h0
    exact h0

/-- Equivariant bijection `AdjVec n F ≃ UT n F` sending `v ↦ 1 + toMat v`. -/
private noncomputable def toUT {n : ℕ} {F : Type} [Field F] (v : AdjVec n F) : UT n F := by
  let M : Matrix (Fin n) (Fin n) F := 1 + toMat v.val
  have hup : M.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ i < j := not_lt.mpr (le_of_lt hij)
    simp [M, Matrix.one_apply_ne hne, toMat, hnot]
  have hdiag : ∀ i, M i i = 1 := by
    intro i
    simp [M, toMat]
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular hup]
    simp [hdiag]
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet.ne_zero, hup, hdiag⟩

private lemma utM_toUT {n : ℕ} {F : Type} [Field F] (v : AdjVec n F) :
    utM (toUT v) = 1 + toMat v.val := rfl

private lemma toUT_bijective {n : ℕ} {F : Type} [Field F] : Function.Bijective (@toUT n F _) := by
  constructor
  · intro u v huv
    have hM : utM (toUT u) = utM (toUT v) := congrArg utM huv
    rw [utM_toUT, utM_toUT] at hM
    have h2 : toMat u.val = toMat v.val := add_left_cancel hM
    apply AdjVec.ext
    rw [← ofMat_toMat u.val, ← ofMat_toMat v.val, h2]
  · intro g
    refine ⟨⟨ofMat (utM g - 1)⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change utM (toUT ⟨ofMat (utM g - 1)⟩) = utM g
    rw [utM_toUT]
    have hsu : ∀ i j : Fin n, ¬ i < j → (utM g - 1) i j = 0 := by
      intro i j hij
      rcases eq_or_lt_of_le (not_lt.mp hij) with rfl | hgt
      · simp [utM, ut_mat_diag g j]
      · have h0 : utM g i j = 0 := ut_mat_upper g hgt
        simp [Matrix.one_apply_ne (ne_of_gt hgt), h0]
    rw [toMat_ofMat_of_strictUpper (utM g - 1) hsu]
    abel

private lemma toUT_smul {n : ℕ} {F : Type} [Field F] (g : UT n F) (v : AdjVec n F) :
    toUT (g • v) = g * toUT v * g⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change utM (toUT (g • v)) = utM (g * toUT v * g⁻¹)
  rw [utM_toUT, utM_mul, utM_mul, utM_toUT]
  change 1 + toMat (adjAct g v.val) = utM g * (1 + toMat v.val) * utM g⁻¹
  rw [toMat_adjAct, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, utM_mul_inv]

/-- `ConjClasses (UT n F)` is in bijection with adjoint orbits on `AdjVec n F`. -/
private noncomputable def conjClassesEquivAdjOrbits (n : ℕ) (F : Type) [Field F] :
    ConjClasses (UT n F) ≃ Quotient (MulAction.orbitRel (UT n F) (AdjVec n F)) := by
  let e : AdjVec n F ≃ UT n F := Equiv.ofBijective toUT toUT_bijective
  refine
    { toFun := Quot.lift (fun g => Quotient.mk _ (e.symm g)) ?_
      invFun := Quotient.lift (fun v => ConjClasses.mk (toUT v)) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro a b hab
    apply Quotient.sound
    rcases isConj_iff.mp hab with ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    apply e.injective
    have h1 : toUT (e.symm b) = b := e.apply_symm_apply b
    have h2 : toUT (e.symm a) = a := e.apply_symm_apply a
    change toUT (c⁻¹ • e.symm b) = toUT (e.symm a)
    rw [toUT_smul, h1, h2, ← hc]
    group
  · intro u v huv
    rcases huv with ⟨c, rfl⟩
    change ConjClasses.mk (toUT (c • v)) = ConjClasses.mk (toUT v)
    rw [toUT_smul, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨c⁻¹, by group⟩
  · intro x
    refine Quot.inductionOn x fun g => ?_
    change ConjClasses.mk (toUT (e.symm g)) = ConjClasses.mk g
    rw [show toUT (e.symm g) = g from e.apply_symm_apply g]
  · intro x
    refine Quotient.inductionOn x fun v => ?_
    change Quotient.mk _ (e.symm (toUT v)) = Quotient.mk _ v
    have hv : e.symm (toUT v) = v := e.symm_apply_apply v
    rw [hv]

/-- Trace pairing identity between `adjAct` and `coadjAct`. -/
private lemma dot_coadj_eq_dot_adj {n : ℕ} {F : Type} [Field F]
    (g : UT n F) (u v : UIdx n → F) :
    (∑ p : UIdx n, coadjAct g u p * v p) = ∑ p : UIdx n, u p * adjAct g⁻¹ v p := by
  have hpair : ∀ (M : Matrix (Fin n) (Fin n) F) (w : UIdx n → F),
      (∑ p : UIdx n, ofMat M p * w p) = (Mᵀ * toMat w).trace := by
    intro M w
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, M j i * toMat w j i) =
        ∑ x : Fin n × Fin n, if h : x.1 < x.2 then M x.1 x.2 * w ⟨x, h⟩ else 0 := by
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 < x.2
      · simp [toMat, hx]
      · simp [toMat, hx]
    rw [h1]
    have h2 : (∑ x : Fin n × Fin n, if h : x.1 < x.2 then M x.1 x.2 * w ⟨x, h⟩ else 0) =
        ∑ p : UIdx n, M p.1.1 p.1.2 * w p := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Fin n × Fin n => x.1 < x.2)]
      have hz : (∑ x : { x : Fin n × Fin n // ¬ x.1 < x.2 },
          if h : x.1.1 < x.1.2 then M x.1.1 x.1.2 * w ⟨x.1, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => dif_neg x.2
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun p _ => dif_pos p.2
    simpa [ofMat] using h2.symm
  unfold coadjAct
  rw [hpair ((utM g⁻¹)ᵀ * toMat u * (utM g)ᵀ) v,
    show (∑ p : UIdx n, u p * adjAct g⁻¹ v p) =
      ∑ p : UIdx n, ofMat (toMat u) p * adjAct g⁻¹ v p by simp [ofMat_toMat],
    hpair (toMat u) (adjAct g⁻¹ v), toMat_adjAct, inv_inv]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  calc
    (utM g * ((toMat u)ᵀ * utM g⁻¹) * toMat v).trace
        = (toMat v * utM g * ((toMat u)ᵀ * utM g⁻¹)).trace := Matrix.trace_mul_cycle _ _ _
    _ = ((toMat v * utM g) * (toMat u)ᵀ * utM g⁻¹).trace := by simp only [Matrix.mul_assoc]
    _ = (utM g⁻¹ * (toMat v * utM g) * (toMat u)ᵀ).trace := Matrix.trace_mul_cycle _ _ _
    _ = ((toMat u)ᵀ * (utM g⁻¹ * toMat v * utM g)).trace := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Linear maps of `adjAct` and `coadjAct` on `UIdx n → F`. -/
private def adjLin {n : ℕ} {F : Type} [Field F] (g : UT n F) :
    (UIdx n → F) →ₗ[F] (UIdx n → F) where
  toFun := adjAct g
  map_add' u v := by
    funext ⟨⟨i, j⟩, hij⟩
    have hto : toMat (u + v) = toMat u + toMat v := by
      ext a b; by_cases hab : a < b <;> simp [toMat, hab]
    simp [adjAct, ofMat, hto, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    funext ⟨⟨i, j⟩, hij⟩
    have hto : toMat (c • v) = c • toMat v := by
      ext a b; by_cases hab : a < b <;> simp [toMat, hab]
    simp [adjAct, ofMat, hto]

private def coadjLin {n : ℕ} {F : Type} [Field F] (g : UT n F) :
    (UIdx n → F) →ₗ[F] (UIdx n → F) where
  toFun := coadjAct g
  map_add' u v := by
    funext ⟨⟨i, j⟩, hij⟩
    have hto : toMat (u + v) = toMat u + toMat v := by
      ext a b; by_cases hab : a < b <;> simp [toMat, hab]
    simp [coadjAct, ofMat, hto, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    funext ⟨⟨i, j⟩, hij⟩
    have hto : toMat (c • v) = c • toMat v := by
      ext a b; by_cases hab : a < b <;> simp [toMat, hab]
    simp [coadjAct, ofMat, hto]

private lemma card_fixedBy_coadj_eq_adj {n : ℕ} {F : Type} [Field F] [Fintype F]
    (g : UT n F) :
    Nat.card (MulAction.fixedBy (CoadjVec n F) g) =
      Nat.card (MulAction.fixedBy (AdjVec n F) g⁻¹) := by
  classical
  let fA : (UIdx n → F) →ₗ[F] (UIdx n → F) := adjLin g⁻¹ - LinearMap.id
  let fB : (UIdx n → F) →ₗ[F] (UIdx n → F) := coadjLin g - LinearMap.id
  let A : Matrix (UIdx n) (UIdx n) F := LinearMap.toMatrix' fA
  let B : Matrix (UIdx n) (UIdx n) F := LinearMap.toMatrix' fB
  have hA_lin : A.mulVecLin = fA := LinearMap.toMatrix'.symm_apply_apply fA
  have hB_lin : B.mulVecLin = fB := LinearMap.toMatrix'.symm_apply_apply fB
  have hBA : B = Aᵀ := by
    ext p q
    simp only [A, B, fA, fB, Matrix.transpose_apply, LinearMap.toMatrix'_apply,
      LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply]
    have hdot := dot_coadj_eq_dot_adj g
      (Pi.single (M := fun _ => F) q (1 : F)) (Pi.single (M := fun _ => F) p (1 : F))
    have hL : (∑ r : UIdx n, coadjAct g (Pi.single (M := fun _ => F) q 1) r *
        Pi.single (M := fun _ => F) p 1 r) =
        coadjAct g (Pi.single (M := fun _ => F) q 1) p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Pi.single_eq_of_ne hrp]
      · intro h; exact absurd (Finset.mem_univ p) h
    have hR : (∑ r : UIdx n, Pi.single (M := fun _ => F) q 1 r *
        adjAct g⁻¹ (Pi.single (M := fun _ => F) p 1) r) =
        adjAct g⁻¹ (Pi.single (M := fun _ => F) p 1) q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hL, hR] at hdot
    change coadjAct g (Pi.single (M := fun _ => F) q 1) p - Pi.single (M := fun _ => F) q (1 : F) p =
      adjAct g⁻¹ (Pi.single (M := fun _ => F) p 1) q - Pi.single (M := fun _ => F) p (1 : F) q
    rw [hdot]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Pi.single_eq_of_ne hpq, Pi.single_eq_of_ne (Ne.symm hpq)]
  have hkerA : Nat.card (LinearMap.ker A.mulVecLin) =
      Nat.card (MulAction.fixedBy (AdjVec n F) g⁻¹) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1⟩, ?_⟩
        invFun := fun y => ⟨y.1.val, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hx : fA x.1 = 0 := by simpa [hA_lin] using x.2
      apply AdjVec.ext
      exact sub_eq_zero.mp hx
    · have hy : adjAct g⁻¹ y.1.val = y.1.val := congrArg AdjVec.val y.2
      show A.mulVecLin y.1.val = 0
      rw [hA_lin]
      exact sub_eq_zero.mpr hy
  have hkerB : Nat.card (LinearMap.ker B.mulVecLin) =
      Nat.card (MulAction.fixedBy (CoadjVec n F) g) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1⟩, ?_⟩
        invFun := fun y => ⟨y.1.val, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hx : fB x.1 = 0 := by simpa [hB_lin] using x.2
      apply CoadjVec.ext
      exact sub_eq_zero.mp hx
    · have hy : coadjAct g y.1.val = y.1.val := congrArg CoadjVec.val y.2
      show B.mulVecLin y.1.val = 0
      rw [hB_lin]
      exact sub_eq_zero.mpr hy
  have hcardA := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker A.mulVecLin)
  have hcardB := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker B.mulVecLin)
  rw [← hkerA, ← hkerB, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardA, hcardB]
  congr 1
  have hrA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrank : Module.finrank F (LinearMap.range B.mulVecLin) =
      Module.finrank F (LinearMap.range A.mulVecLin) := by
    change B.rank = A.rank
    rw [hBA, Matrix.rank_transpose]
  omega

/-- Number of conjugacy classes of `UT n F` equals number of coadjoint orbits on `CoadjVec n F`. -/
private lemma card_conjClasses_eq_card_coadjOrbits (n : ℕ) (F : Type) [Field F] [Fintype F] :
    Nat.card (ConjClasses (UT n F)) =
      Nat.card (Quotient (MulAction.orbitRel (UT n F) (CoadjVec n F))) := by
  classical
  have h1 : Nat.card (ConjClasses (UT n F)) =
      Fintype.card (Quotient (MulAction.orbitRel (UT n F) (AdjVec n F))) := by
    rw [Nat.card_congr (conjClassesEquivAdjOrbits n F), Nat.card_eq_fintype_card]
  rw [h1, Nat.card_eq_fintype_card]
  have hGpos : 0 < Fintype.card (UT n F) := Fintype.card_pos
  have hburnA := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (UT n F) (AdjVec n F)
  have hburnC := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (UT n F) (CoadjVec n F)
  have hsum :
      (∑ g : UT n F, Fintype.card (MulAction.fixedBy (CoadjVec n F) g)) =
        ∑ g : UT n F, Fintype.card (MulAction.fixedBy (AdjVec n F) g) := by
    calc
      (∑ g : UT n F, Fintype.card (MulAction.fixedBy (CoadjVec n F) g))
          = ∑ g : UT n F, Fintype.card (MulAction.fixedBy (AdjVec n F) g⁻¹) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            simpa [Nat.card_eq_fintype_card] using card_fixedBy_coadj_eq_adj g
      _ = ∑ g : UT n F, Fintype.card (MulAction.fixedBy (AdjVec n F) g) := by
            exact Fintype.sum_equiv (Equiv.inv (UT n F)) _ _ (fun _ => rfl)
  rw [hburnA, hburnC] at hsum
  exact Nat.eq_of_mul_eq_mul_right hGpos hsum.symm

/-- Linear intertwining consequence of being in the same coadjoint orbit. -/
private lemma exists_lowerUnitri_of_coadj_rel {n : ℕ} {F : Type} [Field F]
    {u v : CoadjVec n F} (h : (MulAction.orbitRel (UT n F) (CoadjVec n F)).r u v) :
    ∃ L : Matrix (Fin n) (Fin n) F,
      (∀ i, L i i = 1) ∧ (∀ i j : Fin n, i < j → L i j = 0) ∧
      ∀ i j : Fin n, i < j → (toMat u.val * L) i j = (L * toMat v.val) i j := by
  rcases h with ⟨g, hg⟩
  -- hg : g • v = u, so (utM g⁻¹)ᵀ * toMat v * (utM g)ᵀ ≡ toMat u (mod lower tri)
  -- Take L := (utM g⁻¹)ᵀ (so L⁻¹ = (utM g)ᵀ); then L⁻¹ * toMat u * L ≡ toMat v (mod lower tri)
  -- Wait: simpler! From hg : g • v = u, we have g⁻¹ • u = v, so
  -- (utM g)ᵀ * toMat u * (utM g⁻¹)ᵀ ≡ toMat v (mod lower tri).
  -- Let L := (utM g⁻¹)ᵀ; then L⁻¹ = (utM g)ᵀ, so L * (L⁻¹ * toMat u * L - toMat v) = toMat u * L - L * toMat v
  -- is lower triangular!
  have hgv : g⁻¹ • u = v := by rw [← hg, inv_smul_smul]
  have hmat : ofMat ((utM g)ᵀ * toMat u.val * (utM g⁻¹)ᵀ) = v.val := by
    have := congrArg CoadjVec.val hgv
    simpa [HSMul.hSMul, SMul.smul, coadjAct] using this
  let L : Matrix (Fin n) (Fin n) F := (utM g⁻¹)ᵀ
  have hL_diag : ∀ i, L i i = 1 := fun i => ut_mat_diag g⁻¹ i
  have hL_low : ∀ i j : Fin n, i < j → L i j = 0 := ut_mat_transpose_lower g⁻¹
  have hR_low : ∀ i j : Fin n, i < j →
      ((utM g)ᵀ * toMat u.val * L - toMat v.val) i j = 0 := by
    intro i j hij
    have hEntry := congrFun hmat ⟨(i, j), hij⟩
    simp only [Matrix.sub_apply, sub_eq_zero]
    simpa [ofMat, toMat, hij, L] using hEntry
  have hLR_low := lower_mul_lower hL_low hR_low
  refine ⟨L, hL_diag, hL_low, fun i j hij => ?_⟩
  have h0 := hLR_low i j hij
  have hmul : L * ((utM g)ᵀ * toMat u.val * L - toMat v.val) = toMat u.val * L - L * toMat v.val := by
    rw [Matrix.mul_sub]
    congr 1
    have hinv : L * (utM g)ᵀ = 1 := by
      dsimp only [L]
      rw [← Matrix.transpose_mul, utM_mul_inv, Matrix.transpose_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [hmul, Matrix.sub_apply, sub_eq_zero] at h0
  exact h0

end BurnsideDualOrbit

section CoadjointSeparation

/-- A 3-noncrossing, 2-chain-free set of arcs on `Fin n`. -/
private structure GoodArcs (n : ℕ) where
  arcs : Finset (Fin n × Fin n)
  lt_of_mem : ∀ p ∈ arcs, p.1 < p.2
  left_inj : ∀ i j₁ j₂, (i, j₁) ∈ arcs → (i, j₂) ∈ arcs → j₁ = j₂
  right_inj : ∀ i₁ i₂ j, (i₁, j) ∈ arcs → (i₂, j) ∈ arcs → i₁ = i₂
  nc3 : ∀ i j k i' j' k',
    (i, i') ∈ arcs → (j, j') ∈ arcs → (k, k') ∈ arcs →
    i < j → j < k → k < i' → i' < j' → j' < k' → False
  no2chain : ∀ i₀ i₁ i₂ i₃ i₄,
    (i₀, i₂) ∈ arcs → (i₁, i₃) ∈ arcs → (i₂, i₄) ∈ arcs →
    i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → False

/-- Starting points of crossings of `G`. -/
private def GoodArcs.crSet {n : ℕ} (G : GoodArcs n) : Finset (Fin n × Fin n) :=
  ((G.arcs ×ˢ G.arcs).filter fun pq =>
    pq.1.1 < pq.2.1 ∧ pq.2.1 < pq.1.2 ∧ pq.1.2 < pq.2.2).image fun pq => (pq.1.1, pq.2.1)

private lemma mem_crSet_iff {n : ℕ} {G : GoodArcs n} {i k : Fin n} :
    (i, k) ∈ G.crSet ↔
      ∃ j l : Fin n, (i, j) ∈ G.arcs ∧ (k, l) ∈ G.arcs ∧ i < k ∧ k < j ∧ j < l := by
  simp only [GoodArcs.crSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a, j⟩, ⟨b, l⟩⟩, ⟨⟨ha, hb⟩, h1, h2, h3⟩, rfl, rfl⟩
    exact ⟨j, l, ha, hb, h1, h2, h3⟩
  · rintro ⟨j, l, ha, hb, h1, h2, h3⟩
    exact ⟨((i, j), (k, l)), ⟨⟨ha, hb⟩, h1, h2, h3⟩, rfl, rfl⟩

private lemma crSet_disjoint_arcs {n : ℕ} (G : GoodArcs n) : Disjoint G.arcs G.crSet := by
  rw [Finset.disjoint_left]
  rintro ⟨i, k⟩ hik hcr
  obtain ⟨j, -, hij, -, -, hkj, -⟩ := mem_crSet_iff.mp hcr
  have := G.left_inj i k j hik hij
  exact (ne_of_lt hkj) this

/-- Matrix vector `A(G, c, d)` supported on `G.arcs ∪ G.crSet`. -/
private def matOf {n : ℕ} {F : Type} [Field F] (G : GoodArcs n)
    (c : G.arcs → Units F) (d : G.crSet → F) : CoadjVec n F :=
  ⟨fun p =>
    if h1 : p.1 ∈ G.arcs then (c ⟨p.1, h1⟩ : F)
    else if h2 : p.1 ∈ G.crSet then d ⟨p.1, h2⟩
    else 0⟩

private lemma toMat_matOf_arc {n : ℕ} {F : Type} [Field F] (G : GoodArcs n)
    (c : G.arcs → Units F) (d : G.crSet → F) {i j : Fin n} (h : (i, j) ∈ G.arcs) :
    toMat (matOf G c d).val i j = (c ⟨(i, j), h⟩ : F) := by
  have hlt := G.lt_of_mem (i, j) h
  simp [toMat, matOf, hlt, h]

private lemma toMat_matOf_cr {n : ℕ} {F : Type} [Field F] (G : GoodArcs n)
    (c : G.arcs → Units F) (d : G.crSet → F) {i k : Fin n} (h : (i, k) ∈ G.crSet) :
    toMat (matOf G c d).val i k = d ⟨(i, k), h⟩ := by
  obtain ⟨j, l, -, -, hik, -, -⟩ := mem_crSet_iff.mp h
  have hnot : (i, k) ∉ G.arcs := Finset.disjoint_right.mp (crSet_disjoint_arcs G) h
  simp [toMat, matOf, hik, hnot, h]

private lemma toMat_matOf_ne_zero {n : ℕ} {F : Type} [Field F] {G : GoodArcs n}
    {c : G.arcs → Units F} {d : G.crSet → F} {i j : Fin n}
    (hne : toMat (matOf G c d).val i j ≠ 0) :
    (i, j) ∈ G.arcs ∨ (i, j) ∈ G.crSet := by
  by_cases hlt : i < j
  · simp only [toMat, matOf, hlt, dite_true] at hne
    by_cases h1 : (i, j) ∈ G.arcs
    · exact Or.inl h1
    · simp only [h1, dite_false] at hne
      by_cases h2 : (i, j) ∈ G.crSet
      · exact Or.inr h2
      · simp [h2] at hne
  · simp [toMat, hlt] at hne

private lemma toMat_matOf_zero_of_gt_arc {n : ℕ} {F : Type} [Field F] {G : GoodArcs n}
    {c : G.arcs → Units F} {d : G.crSet → F} {i j t : Fin n}
    (hij : (i, j) ∈ G.arcs) (hjt : j < t) :
    toMat (matOf G c d).val i t = 0 := by
  by_contra hne
  rcases toMat_matOf_ne_zero hne with h1 | h2
  · have := G.left_inj i j t hij h1
    exact (ne_of_lt hjt) this
  · obtain ⟨j', -, hij', -, -, htj', -⟩ := mem_crSet_iff.mp h2
    have := G.left_inj i j j' hij hij'
    subst this
    exact lt_asymm hjt htj'

/-- Helper: expand `(A * L) i j = (L * B) i j` for lower unitriangular `L`. -/
private lemma expand_intertwine {n : ℕ} {F : Type} [Field F]
    {A B L : Matrix (Fin n) (Fin n) F}
    (hLd : ∀ i, L i i = 1) (hLl : ∀ i j : Fin n, i < j → L i j = 0)
    (hEq : ∀ i j : Fin n, i < j → (A * L) i j = (L * B) i j)
    {i j : Fin n} (hij : i < j) :
    A i j + ∑ t ∈ Finset.univ.filter (fun t : Fin n => j < t), A i t * L t j =
      B i j + ∑ s ∈ Finset.univ.filter (fun s : Fin n => s < i), L i s * B s j := by
  have h := hEq i j hij
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have hL : (∑ t : Fin n, A i t * L t j) =
      A i j + ∑ t ∈ Finset.univ.filter (fun t : Fin n => j < t), A i t * L t j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hLd j, mul_one]
    congr 1
    rw [Finset.sum_filter]
    rw [← Finset.sum_erase_add _ (fun t => if j < t then A i t * L t j else 0) (Finset.mem_univ j)]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : t ≠ j := (Finset.mem_erase.mp ht).1
    by_cases hjt : j < t
    · simp [hjt]
    · have hlt : t < j := lt_of_le_of_ne (not_lt.mp hjt) hne
      simp [hjt, hLl t j hlt]
  have hR : (∑ s : Fin n, L i s * B s j) =
      B i j + ∑ s ∈ Finset.univ.filter (fun s : Fin n => s < i), L i s * B s j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hLd i, one_mul]
    congr 1
    rw [Finset.sum_filter]
    rw [← Finset.sum_erase_add _ (fun s => if s < i then L i s * B s j else 0) (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hne : s ≠ i := (Finset.mem_erase.mp hs).1
    by_cases hsi : s < i
    · simp [hsi]
    · have hgt : i < s := lt_of_le_of_ne (not_lt.mp hsi) (Ne.symm hne)
      simp [hsi, hLl i s hgt]
  rw [← hL, ← hR]
  exact h

/-- Claim 1 (descending induction on column `j'`): if `G₁` and `G₂` agree on all columns `≥ j'`,
`(s, j') ∈ G₂.arcs`, `s < i < j'`, and row `i` of `A` vanishes on all columns `≥ j'`, then `L i s = 0`. -/
private lemma zero_L_of_agree_ge {n : ℕ} {F : Type} [Field F]
    {G₁ G₂ : GoodArcs n} {c₁ : G₁.arcs → Units F} {d₁ : G₁.crSet → F}
    {c₂ : G₂.arcs → Units F} {d₂ : G₂.crSet → F}
    {L : Matrix (Fin n) (Fin n) F}
    (hLd : ∀ i, L i i = 1) (hLl : ∀ i j : Fin n, i < j → L i j = 0)
    (hEq : ∀ i j : Fin n, i < j →
      (toMat (matOf G₁ c₁ d₁).val * L) i j = (L * toMat (matOf G₂ c₂ d₂).val) i j) :
    ∀ (m : ℕ) (j' : Fin n), n - 1 - j'.val = m →
      (∀ a b : Fin n, j' ≤ b → ((a, b) ∈ G₁.arcs ↔ (a, b) ∈ G₂.arcs)) →
      ∀ s i : Fin n, s < i → i < j' → (s, j') ∈ G₂.arcs →
        (∀ t : Fin n, j' ≤ t → toMat (matOf G₁ c₁ d₁).val i t = 0) →
        L i s = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j' hmj hagree s i hsi hij' hsj' hrowA
    have hexp := expand_intertwine hLd hLl hEq hij'
    have hA0 : toMat (matOf G₁ c₁ d₁).val i j' = 0 := hrowA j' le_rfl
    have hAsum0 :
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => j' < t),
          toMat (matOf G₁ c₁ d₁).val i t * L t j') = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : j' < t := (Finset.mem_filter.mp ht).2
      rw [hrowA t (le_of_lt hgt), zero_mul]
    have hB0 : toMat (matOf G₂ c₂ d₂).val i j' = 0 := by
      by_contra hne
      rcases toMat_matOf_ne_zero hne with h1 | h2
      · have := G₂.right_inj s i j' hsj' h1
        exact (ne_of_lt hsi) this
      · obtain ⟨j'', -, hij'', -, -, hj'j'', -⟩ := mem_crSet_iff.mp h2
        have hij''1 : (i, j'') ∈ G₁.arcs := (hagree i j'' (le_of_lt hj'j'')).mpr hij''
        have hnz : toMat (matOf G₁ c₁ d₁).val i j'' ≠ 0 := by
          rw [toMat_matOf_arc G₁ c₁ d₁ hij''1]
          exact Units.ne_zero _
        exact hnz (hrowA j'' (le_of_lt hj'j''))
    have hBsum :
        (∑ u ∈ Finset.univ.filter (fun u : Fin n => u < i),
          L i u * toMat (matOf G₂ c₂ d₂).val u j') =
        L i s * (c₂ ⟨(s, j'), hsj'⟩ : F) := by
      rw [Finset.sum_eq_single s]
      · rw [toMat_matOf_arc G₂ c₂ d₂ hsj']
      · intro u hu hus
        have hui : u < i := (Finset.mem_filter.mp hu).2
        by_cases hBu : toMat (matOf G₂ c₂ d₂).val u j' = 0
        · rw [hBu, mul_zero]
        · rcases toMat_matOf_ne_zero hBu with h1 | h2
          · exact absurd (G₂.right_inj u s j' h1 hsj') hus
          · obtain ⟨j'', -, huj'', -, -, hj'j'', -⟩ := mem_crSet_iff.mp h2
            have hm' : n - 1 - j''.val < m := by omega
            have hagree' : ∀ a b : Fin n, j'' ≤ b → ((a, b) ∈ G₁.arcs ↔ (a, b) ∈ G₂.arcs) :=
              fun a b hb => hagree a b (le_trans (le_of_lt hj'j'') hb)
            have hrowA' : ∀ t : Fin n, j'' ≤ t → toMat (matOf G₁ c₁ d₁).val i t = 0 :=
              fun t ht => hrowA t (le_trans (le_of_lt hj'j'') ht)
            have hLu0 : L i u = 0 :=
              ih (n - 1 - j''.val) hm' j'' rfl hagree' u i hui (lt_trans hij' hj'j'') huj'' hrowA'
            rw [hLu0, zero_mul]
      · intro hsnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsi⟩) hsnot
    rw [hA0, hAsum0, zero_add, hB0, zero_add, hBsum] at hexp
    have hmul0 : L i s * (c₂ ⟨(s, j'), hsj'⟩ : F) = 0 := hexp.symm
    exact (mul_eq_zero.mp hmul0).resolve_right (Units.ne_zero _)

/-- Claim 2: Matrices from distinct `GoodArcs` are in distinct coadjoint orbits. -/
private lemma arcs_eq_of_coadj {n : ℕ} {F : Type} [Field F]
    {G₁ G₂ : GoodArcs n} {c₁ : G₁.arcs → Units F} {d₁ : G₁.crSet → F}
    {c₂ : G₂.arcs → Units F} {d₂ : G₂.crSet → F}
    (hrel : (MulAction.orbitRel (UT n F) (CoadjVec n F)).r (matOf G₁ c₁ d₁) (matOf G₂ c₂ d₂)) :
    G₁.arcs = G₂.arcs := by
  by_contra hne
  let D : Finset (Fin n × Fin n) := (G₁.arcs \ G₂.arcs) ∪ (G₂.arcs \ G₁.arcs)
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : G₁.arcs \ G₂.arcs = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_left)
    have h2 : G₂.arcs \ G₁.arcs = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_right)
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2))
  let jMax : Fin n := (D.image Prod.snd).max' (hDne.image Prod.snd)
  let Dj : Finset (Fin n) := (D.filter fun p => p.2 = jMax).image Prod.fst
  have hDjne : Dj.Nonempty := by
    obtain ⟨p, hpD, hpj⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.snd) (hDne.image Prod.snd))
    exact ⟨p.1, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpD, hpj⟩, rfl⟩⟩
  let iMin : Fin n := Dj.min' hDjne
  have hijD : (iMin, jMax) ∈ D := by
    obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp (Finset.min'_mem Dj hDjne)
    have hp' := Finset.mem_filter.mp hp
    have hpEq : p = (iMin, jMax) := Prod.ext hpi hp'.2
    exact hpEq ▸ hp'.1
  have hagree_gt : ∀ a b : Fin n, jMax < b → ((a, b) ∈ G₁.arcs ↔ (a, b) ∈ G₂.arcs) := by
    intro a b hb
    constructor <;> intro hmem
    · by_contra hnot
      have hDmem : (a, b) ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
      have hle : b ≤ jMax := Finset.le_max' (D.image Prod.snd) b (Finset.mem_image.mpr ⟨(a, b), hDmem, rfl⟩)
      exact not_lt.mpr hle hb
    · by_contra hnot
      have hDmem : (a, b) ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
      have hle : b ≤ jMax := Finset.le_max' (D.image Prod.snd) b (Finset.mem_image.mpr ⟨(a, b), hDmem, rfl⟩)
      exact not_lt.mpr hle hb
  have hagree_lt_i : ∀ s : Fin n, s < iMin → ((s, jMax) ∈ G₁.arcs ↔ (s, jMax) ∈ G₂.arcs) := by
    intro s hs
    constructor <;> intro hmem
    · by_contra hnot
      have hDmem : (s, jMax) ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
      have hge : iMin ≤ s := Finset.min'_le Dj s
        (Finset.mem_image.mpr ⟨(s, jMax), Finset.mem_filter.mpr ⟨hDmem, rfl⟩, rfl⟩)
      exact not_lt.mpr hge hs
    · by_contra hnot
      have hDmem : (s, jMax) ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
      have hge : iMin ≤ s := Finset.min'_le Dj s
        (Finset.mem_image.mpr ⟨(s, jMax), Finset.mem_filter.mpr ⟨hDmem, rfl⟩, rfl⟩)
      exact not_lt.mpr hge hs
  -- Helper proving contradiction if (iMin, jMax) ∈ H1.arcs \ H2.arcs
  have hcontra :
      ∀ (H₁ H₂ : GoodArcs n) (ca : H₁.arcs → Units F) (da : H₁.crSet → F)
        (cb : H₂.arcs → Units F) (db : H₂.crSet → F),
        (MulAction.orbitRel (UT n F) (CoadjVec n F)).r (matOf H₁ ca da) (matOf H₂ cb db) →
        (iMin, jMax) ∈ H₁.arcs → (iMin, jMax) ∉ H₂.arcs →
        (∀ a b : Fin n, jMax < b → ((a, b) ∈ H₁.arcs ↔ (a, b) ∈ H₂.arcs)) →
        (∀ s : Fin n, s < iMin → ((s, jMax) ∈ H₁.arcs ↔ (s, jMax) ∈ H₂.arcs)) → False := by
    intro H₁ H₂ ca da cb db hrel' hin1 hnot2 hgt hlti
    obtain ⟨L, hLd, hLl, hEq⟩ := exists_lowerUnitri_of_coadj_rel hrel'
    have hij : iMin < jMax := H₁.lt_of_mem (iMin, jMax) hin1
    have hexp := expand_intertwine hLd hLl hEq hij
    have hA_val : toMat (matOf H₁ ca da).val iMin jMax = (ca ⟨(iMin, jMax), hin1⟩ : F) :=
      toMat_matOf_arc H₁ ca da hin1
    have hAsum0 :
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => jMax < t),
          toMat (matOf H₁ ca da).val iMin t * L t jMax) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [toMat_matOf_zero_of_gt_arc hin1 (Finset.mem_filter.mp ht).2, zero_mul]
    have hB0 : toMat (matOf H₂ cb db).val iMin jMax = 0 := by
      by_contra hnz
      rcases toMat_matOf_ne_zero hnz with h1 | h2
      · exact hnot2 h1
      · obtain ⟨j', -, hij', -, -, hjj', -⟩ := mem_crSet_iff.mp h2
        have hij'1 : (iMin, j') ∈ H₁.arcs := (hgt iMin j' hjj').mpr hij'
        exact (ne_of_lt hjj') (H₁.left_inj iMin jMax j' hin1 hij'1)
    have hBsum0 :
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < iMin),
          L iMin s * toMat (matOf H₂ cb db).val s jMax) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsi : s < iMin := (Finset.mem_filter.mp hs).2
      by_cases hBs : toMat (matOf H₂ cb db).val s jMax = 0
      · rw [hBs, mul_zero]
      · rcases toMat_matOf_ne_zero hBs with h1 | h2
        · have hs1 : (s, jMax) ∈ H₁.arcs := (hlti s hsi).mpr h1
          exact absurd (H₁.right_inj s iMin jMax hs1 hin1) (ne_of_lt hsi)
        · obtain ⟨j', -, hsj', -, -, hjj', -⟩ := mem_crSet_iff.mp h2
          have hagree' : ∀ a b : Fin n, j' ≤ b → ((a, b) ∈ H₁.arcs ↔ (a, b) ∈ H₂.arcs) :=
            fun a b hb => hgt a b (lt_of_lt_of_le hjj' hb)
          have hrowA' : ∀ t : Fin n, j' ≤ t → toMat (matOf H₁ ca da).val iMin t = 0 :=
            fun t ht => toMat_matOf_zero_of_gt_arc hin1 (lt_of_lt_of_le hjj' ht)
          have hLs0 : L iMin s = 0 :=
            zero_L_of_agree_ge hLd hLl hEq (n - 1 - j'.val) j' rfl hagree' s iMin hsi
              (lt_trans hij hjj') hsj' hrowA'
          rw [hLs0, zero_mul]
    rw [hA_val, hAsum0, add_zero, hB0, hBsum0, add_zero] at hexp
    exact Units.ne_zero _ hexp
  rcases Finset.mem_union.mp hijD with h1 | h2
  · rw [Finset.mem_sdiff] at h1
    exact hcontra G₁ G₂ c₁ d₁ c₂ d₂ hrel h1.1 h1.2 hagree_gt hagree_lt_i
  · rw [Finset.mem_sdiff] at h2
    exact hcontra G₂ G₁ c₂ d₂ c₁ d₁ ((MulAction.orbitRel (UT n F) (CoadjVec n F)).symm hrel)
      h2.1 h2.2 (fun a b hb => (hagree_gt a b hb).symm) (fun s hs => (hagree_lt_i s hs).symm)

/-- Claim 3 & 4: For fixed `G : GoodArcs n`, `(c, d) ↦ orbit(matOf G c d)` is injective. -/
private lemma params_eq_of_coadj {n : ℕ} {F : Type} [Field F]
    {G : GoodArcs n} {c₁ c₂ : G.arcs → Units F} {d₁ d₂ : G.crSet → F}
    (hrel : (MulAction.orbitRel (UT n F) (CoadjVec n F)).r (matOf G c₁ d₁) (matOf G c₂ d₂)) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  obtain ⟨L, hLd, hLl, hEq⟩ := exists_lowerUnitri_of_coadj_rel hrel
  have hagree : ∀ (j' a b : Fin n), j' ≤ b → ((a, b) ∈ G.arcs ↔ (a, b) ∈ G.arcs) :=
    fun _ _ _ _ => Iff.rfl
  -- Step 1: c₁ = c₂
  have hc : c₁ = c₂ := by
    funext ⟨⟨i, j⟩, hij⟩
    apply Units.ext
    have hlt := G.lt_of_mem (i, j) hij
    have hexp := expand_intertwine hLd hLl hEq hlt
    rw [toMat_matOf_arc G c₁ d₁ hij, toMat_matOf_arc G c₂ d₂ hij] at hexp
    have hAsum0 :
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => j < t),
          toMat (matOf G c₁ d₁).val i t * L t j) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [toMat_matOf_zero_of_gt_arc hij (Finset.mem_filter.mp ht).2, zero_mul]
    have hBsum0 :
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < i),
          L i s * toMat (matOf G c₂ d₂).val s j) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsi : s < i := (Finset.mem_filter.mp hs).2
      by_cases hBs : toMat (matOf G c₂ d₂).val s j = 0
      · rw [hBs, mul_zero]
      · rcases toMat_matOf_ne_zero hBs with h1 | h2
        · exact absurd (G.right_inj s i j h1 hij) (ne_of_lt hsi)
        · obtain ⟨j', -, hsj', -, -, hjj', -⟩ := mem_crSet_iff.mp h2
          have hrowA' : ∀ t : Fin n, j' ≤ t → toMat (matOf G c₁ d₁).val i t = 0 :=
            fun t ht => toMat_matOf_zero_of_gt_arc hij (lt_of_lt_of_le hjj' ht)
          have hLs0 : L i s = 0 :=
            zero_L_of_agree_ge hLd hLl hEq (n - 1 - j'.val) j' rfl (hagree j') s i hsi
              (lt_trans hlt hjj') hsj' hrowA'
          rw [hLs0, zero_mul]
    rw [hAsum0, hBsum0, add_zero, add_zero] at hexp
    exact hexp
  -- Step 2: d₁ = d₂
  have hd : d₁ = d₂ := by
    funext ⟨⟨i, k⟩, hik⟩
    obtain ⟨j, l, hij, hkl, hik_lt, hkj, hjl⟩ := mem_crSet_iff.mp hik
    -- Substep 2a: row j vanishes on all columns ≥ l (by no2chain)
    have hrowj : ∀ t : Fin n, l ≤ t → toMat (matOf G c₁ d₁).val j t = 0 := by
      intro t hlt
      by_contra hnz
      rcases toMat_matOf_ne_zero hnz with h1 | h2
      · rcases eq_or_lt_of_le hlt with rfl | hgt
        · exact (ne_of_lt hkj) (G.right_inj k j l hkl h1)
        · exact G.no2chain i k j l t hij hkl h1 hik_lt hkj hjl hgt
      · obtain ⟨w, -, hjw, -, -, htw, -⟩ := mem_crSet_iff.mp h2
        exact G.no2chain i k j l w hij hkl hjw hik_lt hkj hjl (lt_of_le_of_lt hlt htw)
    -- Substep 2b: equation at (j, l) forces L j k = 0
    have hLjk : L j k = 0 := by
      have hexp := expand_intertwine hLd hLl hEq hjl
      have hA0 : toMat (matOf G c₁ d₁).val j l = 0 := hrowj l le_rfl
      have hAsum0 :
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l < t),
            toMat (matOf G c₁ d₁).val j t * L t l) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [hrowj t (le_of_lt (Finset.mem_filter.mp ht).2), zero_mul]
      have hB0 : toMat (matOf G c₂ d₂).val j l = 0 := by
        by_contra hnz
        rcases toMat_matOf_ne_zero hnz with h1 | h2
        · exact (ne_of_lt hkj) (G.right_inj k j l hkl h1)
        · obtain ⟨w, -, hjw, -, -, hlw, -⟩ := mem_crSet_iff.mp h2
          exact G.no2chain i k j l w hij hkl hjw hik_lt hkj hjl hlw
      have hBsum :
          (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < j),
            L j s * toMat (matOf G c₂ d₂).val s l) =
          L j k * (c₂ ⟨(k, l), hkl⟩ : F) := by
        rw [Finset.sum_eq_single k]
        · rw [toMat_matOf_arc G c₂ d₂ hkl]
        · intro s hs hsk
          have hsj : s < j := (Finset.mem_filter.mp hs).2
          by_cases hBs : toMat (matOf G c₂ d₂).val s l = 0
          · rw [hBs, mul_zero]
          · rcases toMat_matOf_ne_zero hBs with h1 | h2
            · exact absurd (G.right_inj s k l h1 hkl) hsk
            · obtain ⟨w, -, hsw, -, -, hlw, -⟩ := mem_crSet_iff.mp h2
              have hrowj' : ∀ t : Fin n, w ≤ t → toMat (matOf G c₁ d₁).val j t = 0 :=
                fun t ht => hrowj t (le_trans (le_of_lt hlw) ht)
              have hLjs : L j s = 0 :=
                zero_L_of_agree_ge hLd hLl hEq (n - 1 - w.val) w rfl (hagree w) s j hsj
                  (lt_trans hjl hlw) hsw hrowj'
              rw [hLjs, zero_mul]
        · intro hknot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩) hknot
      rw [hA0, hAsum0, zero_add, hB0, zero_add, hBsum] at hexp
      exact (mul_eq_zero.mp hexp.symm).resolve_right (Units.ne_zero _)
    -- Substep 2c: equation at (i, k) collapses to d₁(i, k) = d₂(i, k)
    have hexp := expand_intertwine hLd hLl hEq hik_lt
    rw [toMat_matOf_cr G c₁ d₁ hik, toMat_matOf_cr G c₂ d₂ hik] at hexp
    have hAsum0 :
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => k < t),
          toMat (matOf G c₁ d₁).val i t * L t k) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hkt : k < t := (Finset.mem_filter.mp ht).2
      by_cases htj : t = j
      · subst htj; rw [hLjk, mul_zero]
      · by_cases hAt : toMat (matOf G c₁ d₁).val i t = 0
        · rw [hAt, zero_mul]
        · rcases toMat_matOf_ne_zero hAt with h1 | h2
          · exact absurd (G.left_inj i t j h1 hij) htj
          · obtain ⟨j', l', hij', htl', -, htj', hj'l'⟩ := mem_crSet_iff.mp h2
            rcases (G.left_inj i j j' hij hij') with rfl
            rcases lt_trichotomy l l' with hll' | hll' | hl'l
            · exact (G.nc3 i k t j l l' hij hkl htl' hik_lt hkt htj' hjl hll').elim
            · subst hll'
              exact absurd (G.right_inj k t l hkl htl') (ne_of_lt hkt)
            · have hrowt : ∀ u : Fin n, l ≤ u → toMat (matOf G c₁ d₁).val t u = 0 :=
                fun u hu => toMat_matOf_zero_of_gt_arc htl' (lt_of_lt_of_le hl'l hu)
              have hLtk : L t k = 0 :=
                zero_L_of_agree_ge hLd hLl hEq (n - 1 - l.val) l rfl (hagree l) k t hkt
                  (lt_trans htj' hjl) hkl hrowt
              rw [hLtk, mul_zero]
    have hBsum0 :
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < i),
          L i s * toMat (matOf G c₂ d₂).val s k) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsi : s < i := (Finset.mem_filter.mp hs).2
      by_cases hBs : toMat (matOf G c₂ d₂).val s k = 0
      · rw [hBs, mul_zero]
      · rcases toMat_matOf_ne_zero hBs with h1 | h2
        · exact (G.no2chain s i k j l h1 hij hkl hsi hik_lt hkj hjl).elim
        · obtain ⟨js, ls, hsjs, hkls, -, hkj_s, hjs_ls⟩ := mem_crSet_iff.mp h2
          rcases (G.left_inj k l ls hkl hkls) with rfl
          rcases lt_trichotomy js j with hjsj | hjsj | hjjs
          · exact (G.nc3 s i k js j l hsjs hij hkl hsi hik_lt hkj_s hjsj hjl).elim
          · subst hjsj
            exact absurd (G.right_inj s i js hsjs hij) (ne_of_lt hsi)
          · have hrowi : ∀ u : Fin n, js ≤ u → toMat (matOf G c₁ d₁).val i u = 0 :=
              fun u hu => toMat_matOf_zero_of_gt_arc hij (lt_of_lt_of_le hjjs hu)
            have hLis : L i s = 0 :=
              zero_L_of_agree_ge hLd hLl hEq (n - 1 - js.val) js rfl (hagree js) s i hsi
                (lt_trans (lt_trans hik_lt hkj) hjjs) hsjs hrowi
            rw [hLis, zero_mul]
    rw [hAsum0, hBsum0, add_zero, add_zero] at hexp
    exact hexp
  exact ⟨hc, hd⟩

/-- Main orbit-counting lower bound from any finite indexed family of `GoodArcs n` with distinct `.arcs`. -/
private theorem card_conjClasses_ge_of_goodFamily {n : ℕ} {F : Type} [Field F] [Fintype F]
    {ι : Type} [Fintype ι] (fam : ι → GoodArcs n)
    (hinj : Function.Injective (fun idx => (fam idx).arcs))
    (hnu : ∀ idx, nu n ≤ (fam idx).arcs.card + (fam idx).crSet.card) :
    Fintype.card ι * (Fintype.card F - 1) ^ nu n ≤ Nat.card (ConjClasses (UT n F)) := by
  classical
  rw [card_conjClasses_eq_card_coadjOrbits n F, Nat.card_eq_fintype_card]
  let ParamTuple := Σ idx : ι, ((fam idx).arcs → Units F) × ((fam idx).crSet → F)
  let φ : ParamTuple → Quotient (MulAction.orbitRel (UT n F) (CoadjVec n F)) :=
    fun x => Quotient.mk _ (matOf (fam x.1) x.2.1 x.2.2)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, c₁, d₁⟩ ⟨i₂, c₂, d₂⟩ hEq
    have hrel := Quotient.exact hEq
    have harcs := arcs_eq_of_coadj hrel
    have hi : i₁ = i₂ := hinj harcs
    subst hi
    obtain ⟨hc, hd⟩ := params_eq_of_coadj hrel
    subst hc; subst hd
    rfl
  have hcard_le : Fintype.card ParamTuple ≤
      Fintype.card (Quotient (MulAction.orbitRel (UT n F) (CoadjVec n F))) :=
    Fintype.card_le_of_injective φ hφ_inj
  have hcard_units : Fintype.card (Units F) = Fintype.card F - 1 := Fintype.card_units F
  have hSigma : Fintype.card ParamTuple =
      ∑ idx : ι, (Fintype.card F - 1) ^ (fam idx).arcs.card *
        (Fintype.card F) ^ (fam idx).crSet.card := by
    simp [ParamTuple, Fintype.card_sigma, Fintype.card_prod, hcard_units]
  have hlower : Fintype.card ι * (Fintype.card F - 1) ^ nu n ≤ Fintype.card ParamTuple := by
    rw [hSigma]
    calc Fintype.card ι * (Fintype.card F - 1) ^ nu n
        = ∑ _idx : ι, (Fintype.card F - 1) ^ nu n := by simp [Finset.sum_const]
      _ ≤ ∑ idx : ι, (Fintype.card F - 1) ^ (fam idx).arcs.card *
            (Fintype.card F) ^ (fam idx).crSet.card := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have h1 : (Fintype.card F - 1) ^ nu n ≤
              (Fintype.card F - 1) ^ ((fam idx).arcs.card + (fam idx).crSet.card) := by
            have hge1 : 1 ≤ Fintype.card F - 1 := by
              have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
              omega
            exact Nat.pow_le_pow_right hge1 (hnu idx)
          rw [pow_add] at h1
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ 1) _))
  exact hlower.trans hcard_le

end CoadjointSeparation

section ExtremalSmall

/-- Computable decidable check for a finite list of arcs on `Fin n`. -/
private def arcsOfList (n : ℕ) (L : List (ℕ × ℕ)) : Finset (Fin n × Fin n) :=
  (L.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n then some (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none).toFinset

private def crList (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (L.flatMap fun p => L.filterMap fun q =>
    if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then some (p.1, q.1) else none).dedup

private def isGoodList (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide L.Nodup &&
  (L.all fun p => decide (p.1 < p.2 ∧ p.2 < n)) &&
  (L.all fun p => L.all fun q => decide (p.1 = q.1 → p.2 = q.2)) &&
  (L.all fun p => L.all fun q => decide (p.2 = q.2 → p.1 = q.1)) &&
  (L.all fun p => L.all fun q => L.all fun r =>
    decide (¬ (p.1 < q.1 ∧ q.1 < r.1 ∧ r.1 < p.2 ∧ p.2 < q.2 ∧ q.2 < r.2))) &&
  (L.all fun p => L.all fun q => L.all fun r =>
    decide (¬ (p.2 = r.1 ∧ p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 ∧ q.2 < r.2))) &&
  decide (nu n ≤ L.length + (crList L).length)

private lemma mem_arcsOfList_iff {n : ℕ} {L : List (ℕ × ℕ)} {a b : Fin n} :
    (a, b) ∈ arcsOfList n L ↔ (a.val, b.val) ∈ L := by
  simp only [arcsOfList, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hEq⟩
    by_cases h : p.1 < n ∧ p.2 < n
    · rw [dif_pos h] at hEq
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
      have hpEq : p = (a.val, b.val) := Prod.ext hEq.1 hEq.2
      exact hpEq ▸ hp
    · simp [h] at hEq
  · intro h
    refine ⟨(a.val, b.val), h, ?_⟩
    simp [a.isLt, b.isLt]

private def goodArcsOfList {n : ℕ} (L : List (ℕ × ℕ)) (hok : isGoodList n L = true) :
    GoodArcs n where
  arcs := arcsOfList n L
  lt_of_mem := by
    simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    rintro ⟨a, b⟩ h
    exact (hok.1.1.1.1.1.2 (a.val, b.val) (mem_arcsOfList_iff.mp h)).1
  left_inj := by
    simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    intro i j₁ j₂ h1 h2
    exact Fin.ext (hok.1.1.1.1.2 (i.val, j₁.val) (mem_arcsOfList_iff.mp h1)
      (i.val, j₂.val) (mem_arcsOfList_iff.mp h2) rfl)
  right_inj := by
    simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    intro i₁ i₂ j h1 h2
    exact Fin.ext (hok.1.1.1.2 (i₁.val, j.val) (mem_arcsOfList_iff.mp h1)
      (i₂.val, j.val) (mem_arcsOfList_iff.mp h2) rfl)
  nc3 := by
    simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    intro i j k i' j' k' h1 h2 h3 c1 c2 c3 c4 c5
    exact hok.1.1.2 (i.val, i'.val) (mem_arcsOfList_iff.mp h1)
      (j.val, j'.val) (mem_arcsOfList_iff.mp h2)
      (k.val, k'.val) (mem_arcsOfList_iff.mp h3) ⟨c1, c2, c3, c4, c5⟩
  no2chain := by
    simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    intro i₀ i₁ i₂ i₃ i₄ h1 h2 h3 c1 c2 c3 c4
    exact hok.1.2 (i₀.val, i₂.val) (mem_arcsOfList_iff.mp h1)
      (i₁.val, i₃.val) (mem_arcsOfList_iff.mp h2)
      (i₂.val, i₄.val) (mem_arcsOfList_iff.mp h3) ⟨rfl, c1, c2, c3, c4⟩

private lemma goodArcsOfList_nu {n : ℕ} (L : List (ℕ × ℕ)) (hok : isGoodList n L = true) :
    nu n ≤ (goodArcsOfList L hok).arcs.card + (goodArcsOfList L hok).crSet.card := by
  have hok' := hok
  simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨hnd, hlt⟩, _⟩, _⟩, _⟩, _⟩, hnu⟩
  have harc_card : L.length ≤ (arcsOfList n L).card := by
    let fm : ℕ × ℕ → Option (Fin n × Fin n) := fun p =>
      if h : p.1 < n ∧ p.2 < n then some (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none
    have hfm : ∀ M : List (ℕ × ℕ), (∀ p ∈ M, p.1 < p.2 ∧ p.2 < n) →
        (M.filterMap fm).length = M.length := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        have hx : x.1 < x.2 ∧ x.2 < n := hM x List.mem_cons_self
        have hxn : x.1 < n ∧ x.2 < n := ⟨lt_trans hx.1 hx.2, hx.2⟩
        simp only [List.filterMap_cons, fm, hxn, and_self, ↓reduceDIte, List.length_cons]
        congr 1
        exact ih fun p hp => hM p (List.mem_cons_of_mem x hp)
    have hnd2 : (L.filterMap fm).Nodup := by
      refine List.Nodup.filterMap (fun a b x ha hb => ?_) hnd
      by_cases ha' : a.1 < n ∧ a.2 < n <;> by_cases hb' : b.1 < n ∧ b.2 < n
      · dsimp only [fm] at ha hb
        rw [dif_pos ha'] at ha; rw [dif_pos hb'] at hb
        simp only [Option.mem_some_iff] at ha hb
        have hEq := ha.trans hb.symm
        simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext hEq.1 hEq.2
      · dsimp only [fm] at hb; rw [dif_neg hb'] at hb; cases hb
      · dsimp only [fm] at ha; rw [dif_neg ha'] at ha; cases ha
      · dsimp only [fm] at ha; rw [dif_neg ha'] at ha; cases ha
    rw [← hfm L hlt]
    change (L.filterMap fm).length ≤ (L.filterMap fm).toFinset.card
    rw [List.toFinset_card_of_nodup hnd2]
  have hcr_card : (crList L).length ≤ (goodArcsOfList L hok).crSet.card := by
    let C := crList L
    have hCnd : C.Nodup := List.nodup_dedup _
    have hCin : ∀ p ∈ C, p.1 < n ∧ p.2 < n ∧
        ∃ hp : p.1 < n ∧ p.2 < n, (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) ∈ (goodArcsOfList L hok).crSet := by
      intro p hp
      simp only [C, crList, List.mem_dedup, List.mem_flatMap, List.mem_filterMap] at hp
      rcases hp with ⟨a, haL, b, hbL, hab⟩
      by_cases hc : a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2
      · rw [if_pos hc] at hab
        simp only [Option.some.injEq] at hab
        subst hab
        have ha := hlt a haL
        have hb := hlt b hbL
        have hp1 : a.1 < n := lt_trans ha.1 ha.2
        have hp2 : b.1 < n := lt_trans hb.1 hb.2
        refine ⟨hp1, hp2, ⟨hp1, hp2⟩, ?_⟩
        rw [mem_crSet_iff]
        refine ⟨⟨a.2, ha.2⟩, ⟨b.2, hb.2⟩, mem_arcsOfList_iff.mpr haL, mem_arcsOfList_iff.mpr hbL,
          hc.1, hc.2.1, hc.2.2⟩
      · simp [hc] at hab
    match hCeq : C with
    | [] =>
      change C.length ≤ _
      rw [hCeq]
      exact Nat.zero_le _
    | p0 :: rest =>
      have hp0 : p0 ∈ C := hCeq ▸ List.mem_cons_self
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hCin p0 hp0).1
      have hcard_eq : C.length = C.toFinset.card := (List.toFinset_card_of_nodup hCnd).symm
      change C.length ≤ _
      rw [hcard_eq]
      refine Finset.card_le_card_of_injOn
        (fun p => if h : p.1 < n ∧ p.2 < n then (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else (⟨0, hn0⟩, ⟨0, hn0⟩)) ?_ ?_
      · intro p hp
        have hp' := List.mem_toFinset.mp hp
        obtain ⟨h1, h2, h3, hmem⟩ := hCin p hp'
        simpa [h1, h2] using hmem
      · intro p1 hp1 p2 hp2 hEq
        have h1 := hCin p1 (List.mem_toFinset.mp hp1)
        have h2 := hCin p2 (List.mem_toFinset.mp hp2)
        have h1' : p1.1 < n ∧ p1.2 < n := ⟨h1.1, h1.2.1⟩
        have h2' : p2.1 < n ∧ p2.2 < n := ⟨h2.1, h2.2.1⟩
        dsimp only at hEq
        rw [dif_pos h1', dif_pos h2'] at hEq
        simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext hEq.1 hEq.2
  change nu n ≤ (arcsOfList n L).card + (goodArcsOfList L hok).crSet.card
  omega

private def smallTable : ℕ → List (List (ℕ × ℕ))
  | 1 => [[]]
  | 2 => [[(0, 1)]]
  | 3 => [[(0, 1), (1, 2)]]
  | 4 => [[(0, 1), (1, 2), (2, 3)], [(0, 2), (1, 3)]]
  | 5 => [
      [(0, 1), (1, 2), (2, 3), (3, 4)],
      [(0, 1), (1, 3), (2, 4)],
      [(0, 2), (1, 3), (3, 4)],
      [(0, 2), (2, 3), (1, 4)],
      [(0, 3), (1, 2), (2, 4)]
    ]
  | 6 => [[(0, 2), (2, 3), (3, 5), (1, 4)]]
  | 7 => [
      [(0, 1), (1, 3), (3, 4), (4, 6), (2, 5)],
      [(0, 2), (2, 3), (3, 4), (4, 6), (1, 5)],
      [(0, 2), (2, 3), (3, 5), (5, 6), (1, 4)],
      [(0, 2), (2, 3), (3, 6), (1, 4), (4, 5)],
      [(0, 2), (2, 4), (1, 5), (3, 6)],
      [(0, 3), (1, 5), (2, 4), (4, 6)],
      [(0, 3), (3, 4), (4, 6), (1, 2), (2, 5)],
      [(0, 4), (1, 3), (3, 5), (2, 6)]
    ]
  | _ => []

private def listDistinct (L₁ L₂ : List (ℕ × ℕ)) : Bool :=
  !(L₁.all fun p => L₂.contains p) || !(L₂.all fun p => L₁.contains p)

private def allPairwiseDistinct : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | x :: xs => (xs.all (listDistinct x)) && allPairwiseDistinct xs

private def checkSmall (n : ℕ) : Bool :=
  let Ls := smallTable n
  decide (Ls.length = K n) &&
  Ls.all (isGoodList n) &&
  allPairwiseDistinct Ls

private lemma checkSmall_1 : checkSmall 1 = true := by decide
private lemma checkSmall_2 : checkSmall 2 = true := by decide
private lemma checkSmall_3 : checkSmall 3 = true := by decide
private lemma checkSmall_4 : checkSmall 4 = true := by decide
private lemma checkSmall_5 : checkSmall 5 = true := by decide
private lemma checkSmall_6 : checkSmall 6 = true := by decide
private lemma checkSmall_7 : checkSmall 7 = true := by decide

private lemma allPairwiseDistinct_spec : ∀ (Ls : List (List (ℕ × ℕ))),
    allPairwiseDistinct Ls = true →
    ∀ (i j : ℕ) (hi : i < Ls.length) (hj : j < Ls.length), i < j →
      listDistinct Ls[i] Ls[j] = true
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, h, 0, j + 1, _, hj, _ => by
    simp only [allPairwiseDistinct, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1 (xs[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | x :: xs, h, i + 1, j + 1, hi, hj, hij => by
    simp only [allPairwiseDistinct, Bool.and_eq_true] at h
    exact allPairwiseDistinct_spec xs h.2 i j (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
  | _ :: _, _, _, 0, _, _, hij => absurd hij (Nat.not_lt_zero _)

private theorem small_lower_bound {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (F : Type) [Field F] [Fintype F] :
    K n * (Fintype.card F - 1) ^ nu n ≤ Nat.card (ConjClasses (UT n F)) := by
  have hok : checkSmall n = true := by
    interval_cases n
    · exact checkSmall_1
    · exact checkSmall_2
    · exact checkSmall_3
    · exact checkSmall_4
    · exact checkSmall_5
    · exact checkSmall_6
    · exact checkSmall_7
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨hlen, hall⟩, hdist⟩
  let Ls := smallTable n
  let fam : Fin Ls.length → GoodArcs n := fun i =>
    goodArcsOfList Ls[i] (hall Ls[i] (List.getElem_mem i.isLt))
  have hinj : Function.Injective (fun i => (fam i).arcs) := by
    intro i j hEq
    by_contra hne
    have hlt : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcontra : ∀ (a b : Fin Ls.length), a.val < b.val →
        arcsOfList n Ls[a] = arcsOfList n Ls[b] → False := by
      intro a b hab hAeq
      have hld := allPairwiseDistinct_spec Ls hdist a.val b.val a.isLt b.isLt hab
      have ha_ok := hall Ls[a] (List.getElem_mem a.isLt)
      have hb_ok := hall Ls[b] (List.getElem_mem b.isLt)
      simp only [isGoodList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha_ok hb_ok
      simp only [listDistinct, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false] at hld
      rcases hld with ⟨p, hp, hnot⟩ | ⟨p, hp, hnot⟩
      · have hpn := ha_ok.1.1.1.1.1.2 p hp
        have hmem : (⟨p.1, lt_trans hpn.1 hpn.2⟩, ⟨p.2, hpn.2⟩) ∈ arcsOfList n Ls[a] :=
          mem_arcsOfList_iff.mpr hp
        rw [hAeq, mem_arcsOfList_iff] at hmem
        simp only [List.contains_iff_mem] at hnot
        exact hnot hmem
      · have hpn := hb_ok.1.1.1.1.1.2 p hp
        have hmem : (⟨p.1, lt_trans hpn.1 hpn.2⟩, ⟨p.2, hpn.2⟩) ∈ arcsOfList n Ls[b] :=
          mem_arcsOfList_iff.mpr hp
        rw [← hAeq, mem_arcsOfList_iff] at hmem
        simp only [List.contains_iff_mem] at hnot
        exact hnot hmem
    rcases hlt with h1 | h2
    · exact hcontra i j h1 hEq
    · exact hcontra j i h2 hEq.symm
  have hnu : ∀ i, nu n ≤ (fam i).arcs.card + (fam i).crSet.card :=
    fun i => goodArcsOfList_nu Ls[i] (hall Ls[i] (List.getElem_mem i.isLt))
  have hbound := card_conjClasses_ge_of_goodFamily (F := F) fam hinj hnu
  rw [Fintype.card_fin, hlen] at hbound
  exact hbound

end ExtremalSmall

section ExtremalLarge

/-- Parameters `λ = (l1, l2, l3, l4, l5)` for a 4-rainbow extremal set partition on `[n]`. -/
private structure RainbowParam (n : ℕ) where
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  l4 : ℕ
  l5 : ℕ
  hsum : l1 + l2 + l3 + l4 + l5 = n
  h12 : l1 < l2
  h23 : l2 ≤ l3
  h43 : l4 ≤ l3
  h54 : l5 < l4
  hnu3 : l3 < l2 + l4
  h04 : l1 = 0 → l4 < l3

private lemma RainbowParam.ext {n : ℕ} {P Q : RainbowParam n}
    (h1 : P.l1 = Q.l1) (h2 : P.l2 = Q.l2) (h3 : P.l3 = Q.l3)
    (h4 : P.l4 = Q.l4) (h5 : P.l5 = Q.l5) : P = Q := by
  cases P; cases Q; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-- The 4 rainbow arc subsets on `Fin n`. -/
private def r1Arcs {n : ℕ} (P : RainbowParam n) : Finset (Fin n × Fin n) :=
  (Finset.range P.l1).attach.image fun ⟨i, hi⟩ =>
    (⟨i, by have := Finset.mem_range.mp hi; have := P.hsum; omega⟩,
     ⟨P.l1 + P.l2 - 1 - i, by have := Finset.mem_range.mp hi; have := P.hsum; omega⟩)

private def r2Arcs {n : ℕ} (P : RainbowParam n) : Finset (Fin n × Fin n) :=
  (Finset.range P.l2).attach.image fun ⟨i, hi⟩ =>
    (⟨P.l1 + i, by have := Finset.mem_range.mp hi; have := P.hsum; omega⟩,
     ⟨P.l1 + P.l2 + P.l3 - 1 - i, by have := Finset.mem_range.mp hi; have := P.hsum; omega⟩)

private def r3Arcs {n : ℕ} (P : RainbowParam n) : Finset (Fin n × Fin n) :=
  (Finset.range P.l4).attach.image fun ⟨i, hi⟩ =>
    (⟨P.l1 + P.l2 + i, by have := Finset.mem_range.mp hi; have := P.hsum; have := P.h43; omega⟩,
     ⟨P.l1 + P.l2 + P.l3 + P.l4 - 1 - i, by have := Finset.mem_range.mp hi; have := P.hsum; omega⟩)

private def r4Arcs {n : ℕ} (P : RainbowParam n) : Finset (Fin n × Fin n) :=
  (Finset.range P.l5).attach.image fun ⟨i, hi⟩ =>
    (⟨P.l1 + P.l2 + P.l3 + i, by
        have := Finset.mem_range.mp hi; have := P.hsum; have := P.h54; omega⟩,
     ⟨n - 1 - i, by have := Finset.mem_range.mp hi; have := P.hsum; have := P.h54; omega⟩)

private def rainbowArcs {n : ℕ} (P : RainbowParam n) : Finset (Fin n × Fin n) :=
  r1Arcs P ∪ r2Arcs P ∪ r3Arcs P ∪ r4Arcs P

private lemma mem_r1Arcs {n : ℕ} {P : RainbowParam n} {a b : Fin n} :
    (a, b) ∈ r1Arcs P ↔ a.val < P.l1 ∧ a.val + b.val = P.l1 + P.l2 - 1 := by
  simp only [r1Arcs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨i, hi, rfl, hb⟩
    have := P.h12
    exact ⟨hi, by omega⟩
  · rintro ⟨ha, hsum⟩
    refine ⟨a.val, ha, rfl, ?_⟩
    have := P.h12
    omega

private lemma mem_r2Arcs {n : ℕ} {P : RainbowParam n} {a b : Fin n} :
    (a, b) ∈ r2Arcs P ↔ P.l1 ≤ a.val ∧ a.val < P.l1 + P.l2 ∧
      a.val + b.val = 2 * P.l1 + P.l2 + P.l3 - 1 := by
  simp only [r2Arcs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    have := P.h23; have := P.h12
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, hsum⟩
    refine ⟨a.val - P.l1, by omega, by omega, ?_⟩
    have := P.h23; have := P.h12
    omega

private lemma mem_r3Arcs {n : ℕ} {P : RainbowParam n} {a b : Fin n} :
    (a, b) ∈ r3Arcs P ↔ P.l1 + P.l2 ≤ a.val ∧ a.val < P.l1 + P.l2 + P.l4 ∧
      a.val + b.val = 2 * P.l1 + 2 * P.l2 + P.l3 + P.l4 - 1 := by
  simp only [r3Arcs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    have := P.h43; have := P.h54
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, hsum⟩
    refine ⟨a.val - (P.l1 + P.l2), by omega, by omega, ?_⟩
    have := P.h43; have := P.h54
    omega

private lemma mem_r4Arcs {n : ℕ} {P : RainbowParam n} {a b : Fin n} :
    (a, b) ∈ r4Arcs P ↔ P.l1 + P.l2 + P.l3 ≤ a.val ∧ a.val < P.l1 + P.l2 + P.l3 + P.l5 ∧
      a.val + b.val = n + P.l1 + P.l2 + P.l3 - 1 := by
  simp only [r4Arcs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    have := P.hsum; have := P.h54
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, hsum⟩
    refine ⟨a.val - (P.l1 + P.l2 + P.l3), by omega, by omega, ?_⟩
    have := P.hsum; have := P.h54
    omega

private lemma mem_rainbowArcs_cases {n : ℕ} {P : RainbowParam n} {a b : Fin n}
    (h : (a, b) ∈ rainbowArcs P) :
    (a, b) ∈ r1Arcs P ∨ (a, b) ∈ r2Arcs P ∨ (a, b) ∈ r3Arcs P ∨ (a, b) ∈ r4Arcs P := by
  simp only [rainbowArcs, Finset.mem_union] at h
  tauto

/-- Block index `0, 1, 2, 3` of an arc `(a, b) ∈ rainbowArcs P` (determined by `a.val`). -/
private lemma r1_bounds {n : ℕ} {P : RainbowParam n} {a b : Fin n} (h : (a, b) ∈ r1Arcs P) :
    a.val < P.l1 ∧ P.l2 ≤ b.val ∧ b.val < P.l1 + P.l2 ∧ a.val + b.val = P.l1 + P.l2 - 1 := by
  obtain ⟨ha, hs⟩ := mem_r1Arcs.mp h
  have := P.h12
  exact ⟨ha, by omega, by omega, hs⟩

private lemma r2_bounds {n : ℕ} {P : RainbowParam n} {a b : Fin n} (h : (a, b) ∈ r2Arcs P) :
    P.l1 ≤ a.val ∧ a.val < P.l1 + P.l2 ∧ P.l1 + P.l3 ≤ b.val ∧
      b.val < P.l1 + P.l2 + P.l3 ∧ a.val + b.val = 2 * P.l1 + P.l2 + P.l3 - 1 := by
  obtain ⟨h1, h2, hs⟩ := mem_r2Arcs.mp h
  have := P.h12; have := P.h23
  exact ⟨h1, h2, by omega, by omega, hs⟩

private lemma r3_bounds {n : ℕ} {P : RainbowParam n} {a b : Fin n} (h : (a, b) ∈ r3Arcs P) :
    P.l1 + P.l2 ≤ a.val ∧ a.val < P.l1 + P.l2 + P.l4 ∧ P.l1 + P.l2 + P.l3 ≤ b.val ∧
      b.val < P.l1 + P.l2 + P.l3 + P.l4 ∧
      a.val + b.val = 2 * P.l1 + 2 * P.l2 + P.l3 + P.l4 - 1 := by
  obtain ⟨h1, h2, hs⟩ := mem_r3Arcs.mp h
  have := P.h43; have := P.h54
  exact ⟨h1, h2, by omega, by omega, hs⟩

private lemma r4_bounds {n : ℕ} {P : RainbowParam n} {a b : Fin n} (h : (a, b) ∈ r4Arcs P) :
    P.l1 + P.l2 + P.l3 ≤ a.val ∧ a.val < P.l1 + P.l2 + P.l3 + P.l5 ∧
      P.l1 + P.l2 + P.l3 + P.l4 ≤ b.val ∧ b.val < n ∧
      a.val + b.val = n + P.l1 + P.l2 + P.l3 - 1 := by
  obtain ⟨h1, h2, hs⟩ := mem_r4Arcs.mp h
  have := P.hsum; have := P.h54
  exact ⟨h1, h2, by omega, by omega, hs⟩

private def rainbowGoodArcs {n : ℕ} (P : RainbowParam n) : GoodArcs n where
  arcs := rainbowArcs P
  lt_of_mem := by
    rintro ⟨a, b⟩ h
    change a.val < b.val
    have := P.h12; have := P.h23; have := P.h43; have := P.h54; have := P.hsum
    rcases mem_rainbowArcs_cases h with h1 | h2 | h3 | h4
    · have := r1_bounds h1; omega
    · have := r2_bounds h2; omega
    · have := r3_bounds h3; omega
    · have := r4_bounds h4; omega
  left_inj := by
    intro a b₁ b₂ h1 h2
    apply Fin.ext
    have := P.h12; have := P.h23; have := P.h43; have := P.h54; have := P.hsum
    rcases mem_rainbowArcs_cases h1 with a1 | a2 | a3 | a4 <;>
    rcases mem_rainbowArcs_cases h2 with b1 | b2 | b3 | b4
    all_goals
      try (have := r1_bounds a1)
      try (have := r2_bounds a2)
      try (have := r3_bounds a3)
      try (have := r4_bounds a4)
      try (have := r1_bounds b1)
      try (have := r2_bounds b2)
      try (have := r3_bounds b3)
      try (have := r4_bounds b4)
      omega
  right_inj := by
    intro a₁ a₂ b h1 h2
    apply Fin.ext
    have := P.h12; have := P.h23; have := P.h43; have := P.h54; have := P.hsum
    rcases mem_rainbowArcs_cases h1 with a1 | a2 | a3 | a4 <;>
    rcases mem_rainbowArcs_cases h2 with b1 | b2 | b3 | b4
    all_goals
      try (have := r1_bounds a1)
      try (have := r2_bounds a2)
      try (have := r3_bounds a3)
      try (have := r4_bounds a4)
      try (have := r1_bounds b1)
      try (have := r2_bounds b2)
      try (have := r3_bounds b3)
      try (have := r4_bounds b4)
      omega
  nc3 := by
    intro i j k i' j' k' h1 h2 h3 c1 c2 c3 c4 c5
    have hi : i.val < j.val := c1
    have hj : j.val < k.val := c2
    have hk : k.val < i'.val := c3
    have hi' : i'.val < j'.val := c4
    have hj' : j'.val < k'.val := c5
    have := P.h12; have := P.h23; have := P.h43; have := P.h54; have := P.hsum
    rcases mem_rainbowArcs_cases h1 with a1 | a2 | a3 | a4 <;>
    rcases mem_rainbowArcs_cases h2 with b1 | b2 | b3 | b4 <;>
    rcases mem_rainbowArcs_cases h3 with d1 | d2 | d3 | d4
    all_goals
      try (have := r1_bounds a1)
      try (have := r2_bounds a2)
      try (have := r3_bounds a3)
      try (have := r4_bounds a4)
      try (have := r1_bounds b1)
      try (have := r2_bounds b2)
      try (have := r3_bounds b3)
      try (have := r4_bounds b4)
      try (have := r1_bounds d1)
      try (have := r2_bounds d2)
      try (have := r3_bounds d3)
      try (have := r4_bounds d4)
      omega
  no2chain := by
    intro i₀ i₁ i₂ i₃ i₄ h1 h2 h3 c1 c2 c3 c4
    have h01 : i₀.val < i₁.val := c1
    have h12 : i₁.val < i₂.val := c2
    have h23 : i₂.val < i₃.val := c3
    have h34 : i₃.val < i₄.val := c4
    have := P.h12; have := P.h23; have := P.h43; have := P.h54; have := P.hsum
    rcases mem_rainbowArcs_cases h1 with a1 | a2 | a3 | a4 <;>
    rcases mem_rainbowArcs_cases h2 with b1 | b2 | b3 | b4 <;>
    rcases mem_rainbowArcs_cases h3 with d1 | d2 | d3 | d4
    all_goals
      try (have := r1_bounds a1)
      try (have := r2_bounds a2)
      try (have := r3_bounds a3)
      try (have := r4_bounds a4)
      try (have := r1_bounds b1)
      try (have := r2_bounds b2)
      try (have := r3_bounds b3)
      try (have := r4_bounds b4)
      try (have := r1_bounds d1)
      try (have := r2_bounds d2)
      try (have := r3_bounds d3)
      try (have := r4_bounds d4)
      omega

private lemma card_r1Arcs {n : ℕ} (P : RainbowParam n) : (r1Arcs P).card = P.l1 := by
  unfold r1Arcs
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨i, _⟩ ⟨j, _⟩ h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    exact Subtype.ext h.1

private lemma card_r2Arcs {n : ℕ} (P : RainbowParam n) : (r2Arcs P).card = P.l2 := by
  unfold r2Arcs
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨i, _⟩ ⟨j, _⟩ h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    apply Subtype.ext; dsimp only; omega

private lemma card_r3Arcs {n : ℕ} (P : RainbowParam n) : (r3Arcs P).card = P.l4 := by
  unfold r3Arcs
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨i, _⟩ ⟨j, _⟩ h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    apply Subtype.ext; dsimp only; omega

private lemma card_r4Arcs {n : ℕ} (P : RainbowParam n) : (r4Arcs P).card = P.l5 := by
  unfold r4Arcs
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨i, _⟩ ⟨j, _⟩ h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    apply Subtype.ext; dsimp only; omega

private lemma card_rainbowArcs {n : ℕ} (P : RainbowParam n) :
    (rainbowArcs P).card = P.l1 + P.l2 + P.l4 + P.l5 := by
  have d12 : Disjoint (r1Arcs P) (r2Arcs P) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    have := r1_bounds h1; have := r2_bounds h2; omega
  have d123 : Disjoint (r1Arcs P ∪ r2Arcs P) (r3Arcs P) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h12 h3
    have := r3_bounds h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := r1_bounds h1; omega
    · have := r2_bounds h2; omega
  have d1234 : Disjoint (r1Arcs P ∪ r2Arcs P ∪ r3Arcs P) (r4Arcs P) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h123 h4
    have := r4_bounds h4; have := P.h43
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := r1_bounds h1; omega
      · have := r2_bounds h2; omega
    · have := r3_bounds h3; omega
  unfold rainbowArcs
  rw [Finset.card_union_of_disjoint d1234, Finset.card_union_of_disjoint d123,
    Finset.card_union_of_disjoint d12, card_r1Arcs, card_r2Arcs, card_r3Arcs, card_r4Arcs]

/-- Triangle sum helper: `2 * ∑_{i < m} i = m * (m - 1)` and `2 * #{(i, j) ∈ [0,a)×[0,b) : i+j+1 < c}`. -/
private lemma card_lt_sum_rect (a b c : ℕ) (hac : a ≤ c) (hbc : b ≤ c) (habc : c ≤ a + b) :
    2 * ((Finset.range a ×ˢ Finset.range b).filter fun p => p.1 + p.2 + 1 < c).card +
      (a + b - c) * (a + b - c + 1) = 2 * (a * b) := by
  let R := Finset.range a ×ˢ Finset.range b
  let Good := R.filter fun p => p.1 + p.2 + 1 < c
  let Bad := R.filter fun p => ¬ (p.1 + p.2 + 1 < c)
  have hsplit : Good.card + Bad.card = a * b := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Good, Bad, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hunion : Good ∪ Bad = R := by
      ext x
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [R]
  let m := a + b - c
  have hBad : Bad.card = (Finset.range m).sum (fun i => m - i) := by
    let T := (Finset.range m).sigma fun i => Finset.range (m - i)
    have hbij : Bad.card = T.card := by
      refine Finset.card_bij (fun p _ => ⟨a - 1 - p.1, b - 1 - p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Bad, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [T, Finset.mem_sigma, Finset.mem_range, m]
        omega
      · intro p1 hp1 p2 hp2 hEq
        simp only [Bad, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        ext <;> omega
      · rintro ⟨q1, q2⟩ hq
        simp only [T, Finset.mem_sigma, Finset.mem_range, m] at hq
        refine ⟨(a - 1 - q1, b - 1 - q2), ?_, ?_⟩
        · simp only [Bad, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · dsimp only
          congr 1 <;> omega
    rw [hbij, Finset.card_sigma]
    simp
  have htri : ∀ k : ℕ, 2 * (Finset.range k).sum (fun i => k - i) = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (Finset.range (k + 1)).sum (fun i => k + 1 - i) =
          (k + 1) + (Finset.range k).sum (fun i => k - i) := by
        rw [Finset.sum_range_succ']
        simp [Nat.succ_sub_succ_eq_sub, add_comm]
      rw [hstep, Nat.mul_add, ih]
      ring
  have h2Bad := htri m
  rw [← hBad] at h2Bad
  change 2 * Good.card + m * (m + 1) = 2 * (a * b)
  omega

/-- Lower bound on `crSet.card` for `rainbowGoodArcs P`:
`2 * (|Arc| + |Cr|) ≥ 2*(l1+l2+l4+l5) + 2*(l1*l2 + l2*l4 + l4*l5) - l1*(l1+1) - (l2+l4-l3)*(l2+l4-l3+1) - l5*(l5+1)`. -/
private lemma rainbow_crSet_card_ge {n : ℕ} (P : RainbowParam n) :
    2 * (rainbowGoodArcs P).crSet.card +
      P.l1 * (P.l1 + 1) + (P.l2 + P.l4 - P.l3) * (P.l2 + P.l4 - P.l3 + 1) + P.l5 * (P.l5 + 1) ≥
      2 * (P.l1 * P.l2 + P.l2 * P.l4 + P.l4 * P.l5) := by
  let S1 : Finset (Fin n × Fin n) :=
    ((Finset.range P.l1 ×ˢ Finset.range P.l2).filter fun p => p.1 + p.2 + 1 < P.l2).attach.image
      fun ⟨p, hp⟩ =>
        (⟨p.1, by simp at hp; have := P.hsum; omega⟩,
         ⟨P.l1 + p.2, by simp at hp; have := P.hsum; omega⟩)
  let S2 : Finset (Fin n × Fin n) :=
    ((Finset.range P.l2 ×ˢ Finset.range P.l4).filter fun p => p.1 + p.2 + 1 < P.l3).attach.image
      fun ⟨p, hp⟩ =>
        (⟨P.l1 + p.1, by simp at hp; have := P.hsum; omega⟩,
         ⟨P.l1 + P.l2 + p.2, by simp at hp; have := P.hsum; have := P.h43; omega⟩)
  let S3 : Finset (Fin n × Fin n) :=
    ((Finset.range P.l4 ×ˢ Finset.range P.l5).filter fun p => p.1 + p.2 + 1 < P.l4).attach.image
      fun ⟨p, hp⟩ =>
        (⟨P.l1 + P.l2 + p.1, by simp at hp; have := P.hsum; have := P.h43; omega⟩,
         ⟨P.l1 + P.l2 + P.l3 + p.2, by simp at hp; have := P.hsum; have := P.h54; omega⟩)
  have hS1_sub : S1 ⊆ (rainbowGoodArcs P).crSet := by
    intro q hq
    simp only [S1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    rcases hq with ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    rw [mem_crSet_iff]
    have := P.h12; have := P.h23; have := P.hsum
    refine ⟨⟨P.l1 + P.l2 - 1 - i, by omega⟩, ⟨P.l1 + P.l2 + P.l3 - 1 - j, by omega⟩, ?_, ?_,
      by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_r1Arcs.mpr ⟨hi, by dsimp; omega⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_r2Arcs.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
  have hS2_sub : S2 ⊆ (rainbowGoodArcs P).crSet := by
    intro q hq
    simp only [S2, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    rcases hq with ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    rw [mem_crSet_iff]
    have := P.h12; have := P.h23; have := P.h43; have := P.hsum
    refine ⟨⟨P.l1 + P.l2 + P.l3 - 1 - i, by omega⟩,
      ⟨P.l1 + P.l2 + P.l3 + P.l4 - 1 - j, by omega⟩, ?_, ?_,
      by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_r2Arcs.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_r3Arcs.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
  have hS3_sub : S3 ⊆ (rainbowGoodArcs P).crSet := by
    intro q hq
    simp only [S3, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    rcases hq with ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    rw [mem_crSet_iff]
    have := P.h12; have := P.h23; have := P.h43; have := P.h54; have := P.hsum
    refine ⟨⟨P.l1 + P.l2 + P.l3 + P.l4 - 1 - i, by omega⟩,
      ⟨n - 1 - j, by omega⟩, ?_, ?_,
      by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega, by simp [Fin.lt_def]; omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_r3Arcs.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
    · exact Finset.mem_union_right _
        (mem_r4Arcs.mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S1, S2, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq1 hq2
    rcases hq1 with ⟨p1, ⟨⟨h1, _⟩, _⟩, rfl⟩
    rcases hq2 with ⟨p2, _, hEq⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
    omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro q hq12 hq3
    simp only [S3, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq3
    rcases hq3 with ⟨p3, _, rfl⟩
    rcases Finset.mem_union.mp hq12 with hq1 | hq2
    · simp only [S1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq1
      rcases hq1 with ⟨p1, ⟨⟨h1, _⟩, _⟩, hEq⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at hEq; omega
    · simp only [S2, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq2
      rcases hq2 with ⟨p2, ⟨⟨h2, _⟩, _⟩, hEq⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at hEq; omega
  have hcard_le : S1.card + S2.card + S3.card ≤ (rainbowGoodArcs P).crSet.card := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub)
  have hS1_c : S1.card = ((Finset.range P.l1 ×ˢ Finset.range P.l2).filter fun p => p.1 + p.2 + 1 < P.l2).card := by
    unfold S1
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨⟨a1, b1⟩, _⟩ ⟨⟨a2, b2⟩, _⟩ h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      apply Subtype.ext; dsimp only; exact Prod.ext h.1 (by omega)
  have hS2_c : S2.card = ((Finset.range P.l2 ×ˢ Finset.range P.l4).filter fun p => p.1 + p.2 + 1 < P.l3).card := by
    unfold S2
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨⟨a1, b1⟩, _⟩ ⟨⟨a2, b2⟩, _⟩ h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      apply Subtype.ext; dsimp only; exact Prod.ext (by omega) (by omega)
  have hS3_c : S3.card = ((Finset.range P.l4 ×ˢ Finset.range P.l5).filter fun p => p.1 + p.2 + 1 < P.l4).card := by
    unfold S3
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨⟨a1, b1⟩, _⟩ ⟨⟨a2, b2⟩, _⟩ h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      apply Subtype.ext; dsimp only; exact Prod.ext (by omega) (by omega)
  have hc1 := card_lt_sum_rect P.l1 P.l2 P.l2 (le_of_lt P.h12) le_rfl (Nat.le_add_left _ _)
  have hc2 := card_lt_sum_rect P.l2 P.l4 P.l3 P.h23 P.h43 (le_of_lt P.hnu3)
  have hc3 := card_lt_sum_rect P.l4 P.l5 P.l4 le_rfl (le_of_lt P.h54) (Nat.le_add_right _ _)
  have hsimp1 : P.l1 + P.l2 - P.l2 = P.l1 := Nat.add_sub_cancel _ _
  have hsimp3 : P.l4 + P.l5 - P.l4 = P.l5 := Nat.add_sub_cancel_left _ _
  rw [hsimp1] at hc1
  rw [hsimp3] at hc3
  rw [← hS1_c] at hc1
  rw [← hS2_c] at hc2
  rw [← hS3_c] at hc3
  omega

/-- Injectivity of `P ↦ rainbowArcs P` via anti-diagonal sums `a.val + b.val`. -/
private lemma rainbowArcs_injective {n : ℕ} :
    Function.Injective (fun P : RainbowParam n => rainbowArcs P) := by
  intro P Q hEq
  -- Recover l3 from |Arc| = n - l3
  have hl3 : P.l3 = Q.l3 := by
    have hcP := card_rainbowArcs P
    have hcQ := card_rainbowArcs Q
    have hcard : (rainbowArcs P).card = (rainbowArcs Q).card := congrArg Finset.card hEq
    have := P.hsum; have := Q.hsum
    omega
  -- Anti-diagonal sum set and multiplicities
  let sumOf : Fin n × Fin n → ℕ := fun p => p.1.val + p.2.val
  let S (R : RainbowParam n) : Finset ℕ := (rainbowArcs R).image sumOf
  let cnt (R : RainbowParam n) (s : ℕ) : ℕ := ((rainbowArcs R).filter fun p => sumOf p = s).card
  have hS_eq : S P = S Q := by simp only [S, hEq]
  have hcnt_eq : ∀ s, cnt P s = cnt Q s := fun s => by simp only [cnt, hEq]
  -- Exact value of S R and cnt R on each rainbow sum
  let s1 (R : RainbowParam n) := R.l1 + R.l2 - 1
  let s2 (R : RainbowParam n) := 2 * R.l1 + R.l2 + R.l3 - 1
  let s3 (R : RainbowParam n) := 2 * R.l1 + 2 * R.l2 + R.l3 + R.l4 - 1
  let s4 (R : RainbowParam n) := n + R.l1 + R.l2 + R.l3 - 1
  have hlt12 : ∀ R : RainbowParam n, s1 R < s2 R := fun R => by
    dsimp only [s1, s2]; have := R.h12; have := R.h23; have := R.h43; have := R.h54; have := R.hnu3; omega
  have hlt23 : ∀ R : RainbowParam n, s2 R < s3 R := fun R => by
    dsimp only [s2, s3]; have := R.h12; have := R.h23; have := R.h43; have := R.h54; have := R.hnu3; omega
  have hlt34 : ∀ R : RainbowParam n, s3 R < s4 R := fun R => by
    dsimp only [s3, s4]; have := R.hsum; have := R.h12; have := R.h23; have := R.h43; have := R.h54; have := R.hnu3; omega
  have hS_mem : ∀ (R : RainbowParam n) (s : ℕ), s ∈ S R ↔
      (0 < R.l1 ∧ s = s1 R) ∨ s = s2 R ∨ s = s3 R ∨ (0 < R.l5 ∧ s = s4 R) := by
    intro R s
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rcases mem_rainbowArcs_cases hab with h1 | h2 | h3 | h4
      · obtain ⟨ha, _, _, hs⟩ := r1_bounds h1
        exact Or.inl ⟨by omega, hs⟩
      · obtain ⟨_, _, _, _, hs⟩ := r2_bounds h2
        exact Or.inr (Or.inl hs)
      · obtain ⟨_, _, _, _, hs⟩ := r3_bounds h3
        exact Or.inr (Or.inr (Or.inl hs))
      · obtain ⟨h1', h2', _, _, hs⟩ := r4_bounds h4
        exact Or.inr (Or.inr (Or.inr ⟨by omega, hs⟩))
    · rintro (⟨h1, rfl⟩ | rfl | rfl | ⟨h5, rfl⟩)
      · have := R.hsum; have := R.h12
        refine ⟨(⟨0, by omega⟩, ⟨R.l1 + R.l2 - 1, by omega⟩), ?_, by simp [sumOf, s1]⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_r1Arcs.mpr ⟨h1, by dsimp; omega⟩)))
      · have := R.hsum; have := R.h12; have := R.h23
        refine ⟨(⟨R.l1, by omega⟩, ⟨R.l1 + R.l2 + R.l3 - 1, by omega⟩), ?_, by simp [sumOf, s2]; omega⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_r2Arcs.mpr ⟨le_rfl, by dsimp; omega, by dsimp; omega⟩)))
      · have := R.hsum; have := R.h12; have := R.h23; have := R.h43; have := R.h54
        refine ⟨(⟨R.l1 + R.l2, by omega⟩, ⟨R.l1 + R.l2 + R.l3 + R.l4 - 1, by omega⟩), ?_,
          by simp [sumOf, s3]; omega⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_r3Arcs.mpr ⟨le_rfl, by dsimp; omega, by dsimp; omega⟩))
      · have := R.hsum; have := R.h12; have := R.h23; have := R.h43; have := R.h54
        refine ⟨(⟨R.l1 + R.l2 + R.l3, by omega⟩, ⟨n - 1, by omega⟩), ?_,
          by simp [sumOf, s4]; omega⟩
        exact Finset.mem_union_right _
          (mem_r4Arcs.mpr ⟨le_rfl, by dsimp; omega, by dsimp; omega⟩)
  have hcnt_r1 : ∀ R : RainbowParam n, cnt R (s1 R) = R.l1 := fun R => by
    have hfilt : (rainbowArcs R).filter (fun p => sumOf p = s1 R) = r1Arcs R := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hab, hs⟩
        have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
        rcases mem_rainbowArcs_cases hab with h1 | h2 | h3 | h4
        · exact h1
        · have h := (r2_bounds h2).2.2.2.2; change a.val + b.val = s1 R at hs; change a.val + b.val = s2 R at h; omega
        · have h := (r3_bounds h3).2.2.2.2; change a.val + b.val = s1 R at hs; change a.val + b.val = s3 R at h; omega
        · have h := (r4_bounds h4).2.2.2.2; change a.val + b.val = s1 R at hs; change a.val + b.val = s4 R at h; omega
      · intro h1
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)),
          (r1_bounds h1).2.2.2⟩
    simp only [cnt, hfilt, card_r1Arcs]
  have hcnt_r2 : ∀ R : RainbowParam n, cnt R (s2 R) = R.l2 := fun R => by
    have hfilt : (rainbowArcs R).filter (fun p => sumOf p = s2 R) = r2Arcs R := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hab, hs⟩
        have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
        rcases mem_rainbowArcs_cases hab with h1 | h2 | h3 | h4
        · have h := (r1_bounds h1).2.2.2; change a.val + b.val = s2 R at hs; change a.val + b.val = s1 R at h; omega
        · exact h2
        · have h := (r3_bounds h3).2.2.2.2; change a.val + b.val = s2 R at hs; change a.val + b.val = s3 R at h; omega
        · have h := (r4_bounds h4).2.2.2.2; change a.val + b.val = s2 R at hs; change a.val + b.val = s4 R at h; omega
      · intro h2
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2)),
          (r2_bounds h2).2.2.2.2⟩
    simp only [cnt, hfilt, card_r2Arcs]
  have hcnt_r3 : ∀ R : RainbowParam n, cnt R (s3 R) = R.l4 := fun R => by
    have hfilt : (rainbowArcs R).filter (fun p => sumOf p = s3 R) = r3Arcs R := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hab, hs⟩
        have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
        rcases mem_rainbowArcs_cases hab with h1 | h2 | h3 | h4
        · have h := (r1_bounds h1).2.2.2; change a.val + b.val = s3 R at hs; change a.val + b.val = s1 R at h; omega
        · have h := (r2_bounds h2).2.2.2.2; change a.val + b.val = s3 R at hs; change a.val + b.val = s2 R at h; omega
        · exact h3
        · have h := (r4_bounds h4).2.2.2.2; change a.val + b.val = s3 R at hs; change a.val + b.val = s4 R at h; omega
      · intro h3
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h3), (r3_bounds h3).2.2.2.2⟩
    simp only [cnt, hfilt, card_r3Arcs]
  have hcnt_r4 : ∀ R : RainbowParam n, cnt R (s4 R) = R.l5 := fun R => by
    have hfilt : (rainbowArcs R).filter (fun p => sumOf p = s4 R) = r4Arcs R := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hab, hs⟩
        have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
        rcases mem_rainbowArcs_cases hab with h1 | h2 | h3 | h4
        · have h := (r1_bounds h1).2.2.2; change a.val + b.val = s4 R at hs; change a.val + b.val = s1 R at h; omega
        · have h := (r2_bounds h2).2.2.2.2; change a.val + b.val = s4 R at hs; change a.val + b.val = s2 R at h; omega
        · have h := (r3_bounds h3).2.2.2.2; change a.val + b.val = s4 R at hs; change a.val + b.val = s3 R at h; omega
        · exact h4
      · intro h4
        exact ⟨Finset.mem_union_right _ h4, (r4_bounds h4).2.2.2.2⟩
    simp only [cnt, hfilt, card_r4Arcs]
  -- Helper: minimum and maximum of S R
  have hSne : ∀ R : RainbowParam n, (S R).Nonempty := fun R =>
    ⟨s2 R, (hS_mem R (s2 R)).mpr (Or.inr (Or.inl rfl))⟩
  have hmin : ∀ R : RainbowParam n, (S R).min' (hSne R) = if 0 < R.l1 then s1 R else s2 R := by
    intro R
    have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
    split_ifs with h1
    · apply le_antisymm
      · exact Finset.min'_le _ _ ((hS_mem R _).mpr (Or.inl ⟨h1, rfl⟩))
      · refine Finset.le_min' _ _ _ fun s hs => ?_
        rcases (hS_mem R s).mp hs with ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ <;> omega
    · apply le_antisymm
      · exact Finset.min'_le _ _ ((hS_mem R _).mpr (Or.inr (Or.inl rfl)))
      · refine Finset.le_min' _ _ _ fun s hs => ?_
        rcases (hS_mem R s).mp hs with ⟨h1', _⟩ | rfl | rfl | ⟨_, rfl⟩ <;> omega
  have hmax : ∀ R : RainbowParam n, (S R).max' (hSne R) = if 0 < R.l5 then s4 R else s3 R := by
    intro R
    have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
    split_ifs with h5
    · apply le_antisymm
      · refine Finset.max'_le _ _ _ fun s hs => ?_
        rcases (hS_mem R s).mp hs with ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ <;> omega
      · exact Finset.le_max' _ _ ((hS_mem R _).mpr (Or.inr (Or.inr (Or.inr ⟨h5, rfl⟩))))
    · apply le_antisymm
      · refine Finset.max'_le _ _ _ fun s hs => ?_
        rcases (hS_mem R s).mp hs with ⟨_, rfl⟩ | rfl | rfl | ⟨h5', _⟩ <;> omega
      · exact Finset.le_max' _ _ ((hS_mem R _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hScard : ∀ R : RainbowParam n,
      (S R).card = 2 + (if 0 < R.l1 then 1 else 0) + (if 0 < R.l5 then 1 else 0) := by
    intro R
    have h12 := hlt12 R; have h23 := hlt23 R; have h34 := hlt34 R
    by_cases h1 : 0 < R.l1 <;> by_cases h5 : 0 < R.l5
    · have hset : S R = {s1 R, s2 R, s3 R, s4 R} := by
        ext s; simp only [hS_mem, Finset.mem_insert, Finset.mem_singleton, h1, h5, true_and]
      rw [hset, if_pos h1, if_pos h5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    · have hset : S R = {s1 R, s2 R, s3 R} := by
        ext s; simp only [hS_mem, Finset.mem_insert, Finset.mem_singleton, h1, h5, true_and, false_and, or_false]
      rw [hset, if_pos h1, if_neg h5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    · have hset : S R = {s2 R, s3 R, s4 R} := by
        ext s; simp only [hS_mem, Finset.mem_insert, Finset.mem_singleton, h1, h5, true_and, false_and, false_or]
      rw [hset, if_neg h1, if_pos h5]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    · have hset : S R = {s2 R, s3 R} := by
        ext s; simp only [hS_mem, Finset.mem_insert, Finset.mem_singleton, h1, h5, false_and, false_or, or_false]
      rw [hset, if_neg h1, if_neg h5]
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; omega
  have hmin_eq : (S P).min' (hSne P) = (S Q).min' (hSne Q) := by
    congr 1
  have hmax_eq : (S P).max' (hSne P) = (S Q).max' (hSne Q) := by
    congr 1
  have hcard_S : (S P).card = (S Q).card := congrArg Finset.card hS_eq
  rw [hmin P, hmin Q] at hmin_eq
  rw [hmax P, hmax Q] at hmax_eq
  rw [hScard P, hScard Q] at hcard_S
  have h12P := hlt12 P; have h23P := hlt23 P; have h34P := hlt34 P
  have h12Q := hlt12 Q; have h23Q := hlt23 Q; have h34Q := hlt34 Q
  -- Case split on positivity of l1, l5 for P and Q
  by_cases hP1 : 0 < P.l1 <;> by_cases hP5 : 0 < P.l5 <;>
  by_cases hQ1 : 0 < Q.l1 <;> by_cases hQ5 : 0 < Q.l5
  -- First eliminate mismatched cardinality cases
  all_goals simp only [hP1, hP5, hQ1, hQ5, ↓reduceIte] at hmin_eq hmax_eq hcard_S
  all_goals try omega
  · -- P1>0, P5>0, Q1>0, Q5>0
    have hc1 : P.l1 = Q.l1 := by
      have := hcnt_eq (s1 P); rw [hcnt_r1 P, hmin_eq, hcnt_r1 Q] at this; exact this
    have hc5 : P.l5 = Q.l5 := by
      have := hcnt_eq (s4 P); rw [hcnt_r4 P, hmax_eq, hcnt_r4 Q] at this; exact this
    have hl2 : P.l2 = Q.l2 := by dsimp [s1] at hmin_eq; have := P.h12; have := Q.h12; omega
    have hl4 : P.l4 = Q.l4 := by have := P.hsum; have := Q.hsum; omega
    exact RainbowParam.ext hc1 hl2 hl3 hl4 hc5
  · -- P1>0, P5=0, Q1>0, Q5=0
    have hl5P : P.l5 = 0 := by omega
    have hl5Q : Q.l5 = 0 := by omega
    have hc1 : P.l1 = Q.l1 := by
      have := hcnt_eq (s1 P); rw [hcnt_r1 P, hmin_eq, hcnt_r1 Q] at this; exact this
    have hl2 : P.l2 = Q.l2 := by dsimp [s1] at hmin_eq; have := P.h12; have := Q.h12; omega
    have hl4 : P.l4 = Q.l4 := by have := P.hsum; have := Q.hsum; omega
    exact RainbowParam.ext hc1 hl2 hl3 hl4 (by omega)
  · -- P1>0, P5=0, Q1=0, Q5>0 : IMPOSSIBLE by Q.h04!
    have hQ10 : Q.l1 = 0 := by omega
    have hcA : P.l1 = Q.l2 := by
      have := hcnt_eq (s1 P); rw [hcnt_r1 P, hmin_eq, hcnt_r2 Q] at this; exact this
    have hl2P : P.l2 = Q.l3 := by
      dsimp [s1, s2] at hmin_eq; have := P.h12; have := Q.h12; have := Q.h23; omega
    -- Middle element of S P is s2 P, of S Q is s3 Q
    have hmid : s2 P = s3 Q := by
      have hmem : s2 P ∈ S Q := hS_eq ▸ (hS_mem P (s2 P)).mpr (Or.inr (Or.inl rfl))
      rcases (hS_mem Q (s2 P)).mp hmem with ⟨h, _⟩ | hEq2 | hEq3 | ⟨_, hEq4⟩
      · omega
      · omega
      · exact hEq3
      · omega
    have hcB : P.l2 = Q.l4 := by
      have := hcnt_eq (s2 P); rw [hcnt_r2 P, hmid, hcnt_r3 Q] at this; exact this
    have hlt43 := Q.h04 hQ10
    omega
  · -- P1=0, P5>0, Q1>0, Q5=0 : IMPOSSIBLE by P.h04!
    have hP10 : P.l1 = 0 := by omega
    have hcA : P.l2 = Q.l1 := by
      have := hcnt_eq (s2 P); rw [hcnt_r2 P, hmin_eq, hcnt_r1 Q] at this; exact this
    have hl2Q : Q.l2 = P.l3 := by
      dsimp [s1, s2] at hmin_eq; have := P.h12; have := P.h23; have := Q.h12; omega
    have hmid : s3 P = s2 Q := by
      have hmem : s3 P ∈ S Q := hS_eq ▸ (hS_mem P (s3 P)).mpr (Or.inr (Or.inr (Or.inl rfl)))
      rcases (hS_mem Q (s3 P)).mp hmem with ⟨_, hEq1⟩ | hEq2 | hEq3 | ⟨h, _⟩
      · omega
      · exact hEq2
      · omega
      · omega
    have hcB : P.l4 = Q.l2 := by
      have := hcnt_eq (s3 P); rw [hcnt_r3 P, hmid, hcnt_r2 Q] at this; exact this
    have hlt43 := P.h04 hP10
    omega
  · -- P1=0, P5>0, Q1=0, Q5>0
    have hc2 : P.l2 = Q.l2 := by
      have := hcnt_eq (s2 P); rw [hcnt_r2 P, hmin_eq, hcnt_r2 Q] at this; exact this
    have hc5 : P.l5 = Q.l5 := by
      have := hcnt_eq (s4 P); rw [hcnt_r4 P, hmax_eq, hcnt_r4 Q] at this; exact this
    have hl4 : P.l4 = Q.l4 := by have := P.hsum; have := Q.hsum; omega
    exact RainbowParam.ext (by omega) hc2 hl3 hl4 hc5
  · -- P1=0, P5=0, Q1=0, Q5=0
    have hc2 : P.l2 = Q.l2 := by
      have := hcnt_eq (s2 P); rw [hcnt_r2 P, hmin_eq, hcnt_r2 Q] at this; exact this
    have hl4 : P.l4 = Q.l4 := by have := P.hsum; have := Q.hsum; omega
    exact RainbowParam.ext (by omega) hc2 hl3 hl4 (by omega)

/-- Build a `RainbowParam` from `t = n/6`, `u = n%6`, offset `Δ`, and `a` with side checks. -/
private def mkLargeParam {n : ℕ} (l1 l2 l3 l4 l5 : ℕ)
    (hsum : l1 + l2 + l3 + l4 + l5 = n)
    (h12 : l1 < l2) (h23 : l2 ≤ l3) (h43 : l4 ≤ l3) (h54 : l5 < l4)
    (hnu3 : l3 < l2 + l4) (h04 : l1 = 0 → l4 < l3) : RainbowParam n :=
  ⟨l1, l2, l3, l4, l5, hsum, h12, h23, h43, h54, hnu3, h04⟩

/-- Helper: verify `nu n ≤ |Arc| + |Cr|` from the quadratic rainbow identity. -/
private lemma rainbow_nu_le {n : ℕ} (P : RainbowParam n)
    (hquad : 2 * nu n + P.l1 * (P.l1 + 1) +
        (P.l2 + P.l4 - P.l3) * (P.l2 + P.l4 - P.l3 + 1) + P.l5 * (P.l5 + 1) ≤
        2 * (P.l1 + P.l2 + P.l4 + P.l5) + 2 * (P.l1 * P.l2 + P.l2 * P.l4 + P.l4 * P.l5)) :
    nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have harc : (rainbowGoodArcs P).arcs.card = P.l1 + P.l2 + P.l4 + P.l5 := card_rainbowArcs P
  have hcr := rainbow_crSet_card_ge P
  omega

private def rowTag {n : ℕ} (P : RainbowParam n) : ℕ × ℕ × ℕ × ℕ :=
  (P.l3, P.l2 - P.l1, P.l4 + P.l1, P.l5 + P.l1)

private def mkBlock {n : ℕ} (k : ℕ) (f : Fin k → RainbowParam n) : List (RainbowParam n) :=
  (List.finRange k).map f

private lemma nodup_mkBlock {n k : ℕ} (f : Fin k → RainbowParam n)
    (hf : ∀ i j : Fin k, (f i).l1 = (f j).l1 → i = j) :
    (mkBlock k f).Nodup :=
  (List.nodup_finRange k).map fun i j h => hf i j (congrArg RainbowParam.l1 h)

private lemma nodup_tagged_blocks {α β : Type} (tag : α → β) :
    ∀ (blocks : List (β × List α)),
      (blocks.map Prod.fst).Nodup →
      (∀ b ∈ blocks, b.2.Nodup ∧ ∀ x ∈ b.2, tag x = b.1) →
      (blocks.flatMap Prod.snd).Nodup
  | [], _, _ => List.nodup_nil
  | (t, xs) :: rest, hkeys, hblocks => by
    rw [List.flatMap_cons, List.nodup_append]
    simp only [List.map_cons, List.nodup_cons] at hkeys
    have hhead := hblocks (t, xs) List.mem_cons_self
    have hrest : ∀ b ∈ rest, b.2.Nodup ∧ ∀ x ∈ b.2, tag x = b.1 :=
      fun b hb => hblocks b (List.mem_cons_of_mem _ hb)
    refine ⟨hhead.1, nodup_tagged_blocks tag rest hkeys.2 hrest, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
    have ht1 : tag x = t := hhead.2 x hx
    have ht2 : tag x = b.1 := (hrest b hb).2 x hxb
    exact hkeys.1 (List.mem_map.mpr ⟨b, hb, ht2.symm.trans ht1⟩)

private lemma exists_large_family_u0 {n t : ℕ} (hn8 : 8 ≤ n) (hdiv : 6 * t = n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have ht2 : 2 ≤ t := by omega
  have hK : K n = t := by
    have hne7 : n ≠ 7 := by omega
    have hgcd : Nat.gcd n 6 = 6 := Nat.gcd_eq_right ⟨t, by omega⟩
    simp [K, hne7, hgcd]; omega
  have hnu : nu n = 3 * t * t + 3 * t := by
    unfold nu
    have : n * (n + 6) = 12 * (3 * t * t + 3 * t) := by rw [← hdiv]; ring
    rw [this, Nat.mul_div_right _ (by decide)]
  let f0 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t) (2 * t - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨mkBlock t f0, ?_, ?_, ?_⟩
  · simp [mkBlock, hK]
  · exact nodup_mkBlock f0 fun i j h => Fin.ext (by dsimp [f0, mkLargeParam] at h; omega)
  · intro P hP
    rcases List.mem_map.mp hP with ⟨i, -, rfl⟩
    apply rainbow_nu_le
    dsimp only [f0, mkLargeParam]
    have hi : i.val < t := i.isLt
    have hnu3 : i.val + 1 + t + (2 * t - (i.val + 1)) - 2 * t = t := by omega
    rw [hnu, hnu3]
    zify [show i.val + 1 ≤ 2 * t by omega, show i.val + 1 ≤ t by omega]
    ring_nf; linarith

private lemma exists_large_family_u1 {n t : ℕ} (hn8 : 8 ≤ n) (hdiv : 6 * t + 1 = n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have ht2 : 2 ≤ t := by omega
  have hK : K n = 6 * t + 1 := by
    have hne7 : n ≠ 7 := by omega
    have hgcd : Nat.gcd n 6 = 1 := by
      rw [show n = 6 * t + 1 by omega, Nat.gcd_comm]
      rw [show 6 * t + 1 = 1 + t * 6 by ring, Nat.gcd_add_mul_right_right]
      decide
    simp [K, hne7, hgcd]; omega
  have hnu : nu n = 3 * t * t + 4 * t := by
    unfold nu
    have : n * (n + 6) = 12 * (3 * t * t + 4 * t) + 7 := by rw [← hdiv]; ring
    omega
  let f1 : Fin (t - 1) → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t + 1) (2 * t) (2 * t - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f2 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t) (2 * t - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f3 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t) (2 * t + 1 - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f4 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t - 1) (2 * t) (2 * t + 1 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f5 : Fin t → RainbowParam n := fun i =>
    let a := i.val
    mkLargeParam a (a + t + 1) (2 * t + 1) (2 * t - a) (t - 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f6 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val
    mkLargeParam a (a + t) (2 * t + 1) (2 * t - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let blocks : List ((ℕ × ℕ × ℕ × ℕ) × List (RainbowParam n)) := [
    ((2 * t, t + 1, 2 * t, t), mkBlock (t - 1) f1),
    ((2 * t, t, 2 * t, t + 1), mkBlock t f2),
    ((2 * t, t, 2 * t + 1, t), mkBlock t f3),
    ((2 * t, t - 1, 2 * t + 1, t + 1), mkBlock (t + 1) f4),
    ((2 * t + 1, t + 1, 2 * t, t - 1), mkBlock t f5),
    ((2 * t + 1, t, 2 * t, t), mkBlock (t + 1) f6)
  ]
  refine ⟨blocks.flatMap Prod.snd, ?_, ?_, ?_⟩
  · simp only [blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, mkBlock, List.length_map, List.length_finRange, hK]
    omega
  · refine nodup_tagged_blocks rowTag blocks ?_ ?_
    · simp only [blocks, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, not_false_eq_true, and_true]
      repeat' constructor
      all_goals (intro h; omega)
    · intro b hb
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨nodup_mkBlock f1 (fun i j h => Fin.ext (by dsimp [f1, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f1, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f2 (fun i j h => Fin.ext (by dsimp [f2, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f2, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f3 (fun i j h => Fin.ext (by dsimp [f3, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f3, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f4 (fun i j h => Fin.ext (by dsimp [f4, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f4, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f5 (fun i j h => Fin.ext (by dsimp [f5, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f5, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f6 (fun i j h => Fin.ext (by dsimp [f6, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f6, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
  · intro P hP
    rcases List.mem_flatMap.mp hP with ⟨b, hb, hPb⟩
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f1, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + 1 + (2 * t - (i.val + 1)) - 2 * t = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t by omega, show i.val + 1 ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f2, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t - (i.val + 1)) - 2 * t = t := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f3, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 1 - (i.val + 1)) - 2 * t = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f4, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t - 1 + (2 * t + 1 - (i.val + 1)) - 2 * t = t := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t + 1 by omega, show 1 ≤ i.val + 1 + t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f5, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + t + 1 + (2 * t - i.val) - (2 * t + 1) = t := by omega
      rw [hnu, hnu3]; zify [show i.val ≤ 2 * t by omega, show i.val ≤ t - 1 by omega, show 1 ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f6, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + t + (2 * t - i.val) - (2 * t + 1) = t - 1 := by omega
      rw [hnu, hnu3]; zify [show i.val ≤ 2 * t by omega, show i.val ≤ t by omega, show 1 ≤ t by omega]; ring_nf; linarith

private lemma exists_large_family_u2 {n t : ℕ} (hn8 : 8 ≤ n) (hdiv : 6 * t + 2 = n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have ht1 : 1 ≤ t := by omega
  have hK : K n = 3 * t + 1 := by
    have hne7 : n ≠ 7 := by omega
    have hgcd : Nat.gcd n 6 = 2 := by
      rw [show n = 6 * t + 2 by omega, Nat.gcd_comm]
      rw [show 6 * t + 2 = 2 + t * 6 by ring, Nat.gcd_add_mul_right_right]
      decide
    simp [K, hne7, hgcd]; omega
  have hnu : nu n = 3 * t * t + 5 * t + 1 := by
    unfold nu
    have : n * (n + 6) = 12 * (3 * t * t + 5 * t + 1) + 4 := by rw [← hdiv]; ring
    omega
  let f1 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t + 1) (2 * t + 1 - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f2 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val
    mkLargeParam a (a + t + 1) (2 * t + 1) (2 * t - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f3 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t) (2 * t + 1 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let blocks : List ((ℕ × ℕ × ℕ × ℕ) × List (RainbowParam n)) := [
    ((2 * t + 1, t, 2 * t + 1, t), mkBlock t f1),
    ((2 * t + 1, t + 1, 2 * t, t), mkBlock (t + 1) f2),
    ((2 * t, t, 2 * t + 1, t + 1), mkBlock t f3)
  ]
  refine ⟨blocks.flatMap Prod.snd, ?_, ?_, ?_⟩
  · simp only [blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, mkBlock, List.length_map, List.length_finRange, hK]
    omega
  · refine nodup_tagged_blocks rowTag blocks ?_ ?_
    · simp only [blocks, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, not_false_eq_true, and_true]
      repeat' constructor
      all_goals (intro h; omega)
    · intro b hb
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · refine ⟨nodup_mkBlock f1 (fun i j h => Fin.ext (by dsimp [f1, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f1, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f2 (fun i j h => Fin.ext (by dsimp [f2, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f2, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f3 (fun i j h => Fin.ext (by dsimp [f3, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f3, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
  · intro P hP
    rcases List.mem_flatMap.mp hP with ⟨b, hb, hPb⟩
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f1, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 1 - (i.val + 1)) - (2 * t + 1) = t := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f2, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + t + 1 + (2 * t - i.val) - (2 * t + 1) = t := by omega
      rw [hnu, hnu3]; zify [show i.val ≤ 2 * t by omega, show i.val ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f3, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 1 - (i.val + 1)) - 2 * t = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith

private lemma exists_large_family_u3 {n t : ℕ} (hn8 : 8 ≤ n) (hdiv : 6 * t + 3 = n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have ht1 : 1 ≤ t := by omega
  have hK : K n = 2 * t + 1 := by
    have hne7 : n ≠ 7 := by omega
    have hgcd : Nat.gcd n 6 = 3 := by
      rw [show n = 6 * t + 3 by omega, Nat.gcd_comm]
      rw [show 6 * t + 3 = 3 + t * 6 by ring, Nat.gcd_add_mul_right_right]
      decide
    simp [K, hne7, hgcd]; omega
  have hnu : nu n = 3 * t * t + 6 * t + 2 := by
    unfold nu
    have : n * (n + 6) = 12 * (3 * t * t + 6 * t + 2) + 3 := by rw [← hdiv]; ring
    omega
  let f1 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t + 1) (2 * t + 1) (2 * t + 1 - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f2 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t + 1) (2 * t + 1 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let blocks : List ((ℕ × ℕ × ℕ × ℕ) × List (RainbowParam n)) := [
    ((2 * t + 1, t + 1, 2 * t + 1, t), mkBlock t f1),
    ((2 * t + 1, t, 2 * t + 1, t + 1), mkBlock (t + 1) f2)
  ]
  refine ⟨blocks.flatMap Prod.snd, ?_, ?_, ?_⟩
  · simp only [blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, mkBlock, List.length_map, List.length_finRange, hK]
    omega
  · refine nodup_tagged_blocks rowTag blocks ?_ ?_
    · simp only [blocks, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_false_eq_true, and_true]
      intro h; omega
    · intro b hb
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · refine ⟨nodup_mkBlock f1 (fun i j h => Fin.ext (by dsimp [f1, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f1, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f2 (fun i j h => Fin.ext (by dsimp [f2, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f2, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
  · intro P hP
    rcases List.mem_flatMap.mp hP with ⟨b, hb, hPb⟩
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f1, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + 1 + (2 * t + 1 - (i.val + 1)) - (2 * t + 1) = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f2, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 1 - (i.val + 1)) - (2 * t + 1) = t := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith

private lemma exists_large_family_u4 {n t : ℕ} (hn8 : 8 ≤ n) (hdiv : 6 * t + 4 = n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have ht1 : 1 ≤ t := by omega
  have hK : K n = 3 * t + 2 := by
    have hne7 : n ≠ 7 := by omega
    have hgcd : Nat.gcd n 6 = 2 := by
      rw [show n = 6 * t + 4 by omega, Nat.gcd_comm]
      rw [show 6 * t + 4 = 4 + t * 6 by ring, Nat.gcd_add_mul_right_right]
      decide
    simp [K, hne7, hgcd]; omega
  have hnu : nu n = 3 * t * t + 7 * t + 3 := by
    unfold nu
    have : n * (n + 6) = 12 * (3 * t * t + 7 * t + 3) + 4 := by rw [← hdiv]; ring
    omega
  let f1 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t + 1) (2 * t + 1) (2 * t + 1 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f2 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t + 1) (2 * t + 2 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f3 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val
    mkLargeParam a (a + t + 1) (2 * t + 2) (2 * t + 1 - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let blocks : List ((ℕ × ℕ × ℕ × ℕ) × List (RainbowParam n)) := [
    ((2 * t + 1, t + 1, 2 * t + 1, t + 1), mkBlock t f1),
    ((2 * t + 1, t, 2 * t + 2, t + 1), mkBlock (t + 1) f2),
    ((2 * t + 2, t + 1, 2 * t + 1, t), mkBlock (t + 1) f3)
  ]
  refine ⟨blocks.flatMap Prod.snd, ?_, ?_, ?_⟩
  · simp only [blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, mkBlock, List.length_map, List.length_finRange, hK]
    omega
  · refine nodup_tagged_blocks rowTag blocks ?_ ?_
    · simp only [blocks, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, not_false_eq_true, and_true]
      repeat' constructor
      all_goals (intro h; omega)
    · intro b hb
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · refine ⟨nodup_mkBlock f1 (fun i j h => Fin.ext (by dsimp [f1, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f1, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f2 (fun i j h => Fin.ext (by dsimp [f2, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f2, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f3 (fun i j h => Fin.ext (by dsimp [f3, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f3, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
  · intro P hP
    rcases List.mem_flatMap.mp hP with ⟨b, hb, hPb⟩
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f1, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + 1 + (2 * t + 1 - (i.val + 1)) - (2 * t + 1) = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 1 by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f2, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 2 - (i.val + 1)) - (2 * t + 1) = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 2 by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f3, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + t + 1 + (2 * t + 1 - i.val) - (2 * t + 2) = t := by omega
      rw [hnu, hnu3]; zify [show i.val ≤ 2 * t + 1 by omega, show i.val ≤ t by omega]; ring_nf; linarith

private lemma exists_large_family_u5 {n t : ℕ} (hn8 : 8 ≤ n) (hdiv : 6 * t + 5 = n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have ht1 : 1 ≤ t := by omega
  have hK : K n = 6 * t + 5 := by
    have hne7 : n ≠ 7 := by omega
    have hgcd : Nat.gcd n 6 = 1 := by
      rw [show n = 6 * t + 5 by omega, Nat.gcd_comm]
      rw [show 6 * t + 5 = 5 + t * 6 by ring, Nat.gcd_add_mul_right_right]
      decide
    simp [K, hne7, hgcd]; omega
  have hnu : nu n = 3 * t * t + 8 * t + 4 := by
    unfold nu
    have : n * (n + 6) = 12 * (3 * t * t + 8 * t + 4) + 7 := by rw [← hdiv]; ring
    omega
  let f1 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t + 1) (2 * t + 2) (2 * t + 2 - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f2 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t + 2) (2 * t + 2 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f3 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val
    mkLargeParam a (a + t + 2) (2 * t + 2) (2 * t + 1 - a) (t - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f4 : Fin (t + 2) → RainbowParam n := fun i =>
    let a := i.val
    mkLargeParam a (a + t + 1) (2 * t + 2) (2 * t + 1 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f5 : Fin t → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t + 1) (2 * t + 1) (2 * t + 2 - a) (t + 1 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let f6 : Fin (t + 1) → RainbowParam n := fun i =>
    let a := i.val + 1
    mkLargeParam a (a + t) (2 * t + 1) (2 * t + 2 - a) (t + 2 - a)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let blocks : List ((ℕ × ℕ × ℕ × ℕ) × List (RainbowParam n)) := [
    ((2 * t + 2, t + 1, 2 * t + 2, t), mkBlock t f1),
    ((2 * t + 2, t, 2 * t + 2, t + 1), mkBlock (t + 1) f2),
    ((2 * t + 2, t + 2, 2 * t + 1, t), mkBlock (t + 1) f3),
    ((2 * t + 2, t + 1, 2 * t + 1, t + 1), mkBlock (t + 2) f4),
    ((2 * t + 1, t + 1, 2 * t + 2, t + 1), mkBlock t f5),
    ((2 * t + 1, t, 2 * t + 2, t + 2), mkBlock (t + 1) f6)
  ]
  refine ⟨blocks.flatMap Prod.snd, ?_, ?_, ?_⟩
  · simp only [blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, mkBlock, List.length_map, List.length_finRange, hK]
    omega
  · refine nodup_tagged_blocks rowTag blocks ?_ ?_
    · simp only [blocks, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq, not_false_eq_true, and_true]
      repeat' constructor
      all_goals (intro h; omega)
    · intro b hb
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨nodup_mkBlock f1 (fun i j h => Fin.ext (by dsimp [f1, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f1, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f2 (fun i j h => Fin.ext (by dsimp [f2, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f2, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f3 (fun i j h => Fin.ext (by dsimp [f3, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f3, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f4 (fun i j h => Fin.ext (by dsimp [f4, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f4, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f5 (fun i j h => Fin.ext (by dsimp [f5, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f5, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
      · refine ⟨nodup_mkBlock f6 (fun i j h => Fin.ext (by dsimp [f6, mkLargeParam] at h; omega)), ?_⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨i, -, rfl⟩
        have := i.isLt; simp only [rowTag, f6, mkLargeParam, Prod.mk.injEq]; refine ⟨trivial, by omega, by omega, by omega⟩
  · intro P hP
    rcases List.mem_flatMap.mp hP with ⟨b, hb, hPb⟩
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f1, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + 1 + (2 * t + 2 - (i.val + 1)) - (2 * t + 2) = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 2 by omega, show i.val + 1 ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f2, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 2 - (i.val + 1)) - (2 * t + 2) = t := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 2 by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f3, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + t + 2 + (2 * t + 1 - i.val) - (2 * t + 2) = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val ≤ 2 * t + 1 by omega, show i.val ≤ t by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f4, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + t + 1 + (2 * t + 1 - i.val) - (2 * t + 2) = t := by omega
      rw [hnu, hnu3]; zify [show i.val ≤ 2 * t + 1 by omega, show i.val ≤ t + 1 by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f5, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + 1 + (2 * t + 2 - (i.val + 1)) - (2 * t + 1) = t + 2 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 2 by omega, show i.val + 1 ≤ t + 1 by omega]; ring_nf; linarith
    · rcases List.mem_map.mp hPb with ⟨i, -, rfl⟩
      apply rainbow_nu_le; dsimp only [f6, mkLargeParam]; have := i.isLt
      have hnu3 : i.val + 1 + t + (2 * t + 2 - (i.val + 1)) - (2 * t + 1) = t + 1 := by omega
      rw [hnu, hnu3]; zify [show i.val + 1 ≤ 2 * t + 2 by omega, show i.val + 1 ≤ t + 2 by omega]; ring_nf; linarith

/-- Auxiliary: list of `RainbowParam n` with length `K n`, Nodup, and each attaining `nu n`. -/
private lemma exists_large_family (n : ℕ) (hn8 : 8 ≤ n) :
    ∃ (L : List (RainbowParam n)),
      L.length = K n ∧ L.Nodup ∧
      ∀ P ∈ L, nu n ≤ (rainbowGoodArcs P).arcs.card + (rainbowGoodArcs P).crSet.card := by
  have hu6 : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases hu : n % 6
  · exact exists_large_family_u0 (t := n / 6) hn8 (by omega)
  · exact exists_large_family_u1 (t := n / 6) hn8 (by omega)
  · exact exists_large_family_u2 (t := n / 6) hn8 (by omega)
  · exact exists_large_family_u3 (t := n / 6) hn8 (by omega)
  · exact exists_large_family_u4 (t := n / 6) hn8 (by omega)
  · exact exists_large_family_u5 (t := n / 6) hn8 (by omega)

private theorem large_lower_bound {n : ℕ} (hn8 : 8 ≤ n)
    (F : Type) [Field F] [Fintype F] :
    K n * (Fintype.card F - 1) ^ nu n ≤ Nat.card (ConjClasses (UT n F)) := by
  obtain ⟨L, hlen, hnd, hnu⟩ := exists_large_family n hn8
  let fam : Fin L.length → GoodArcs n := fun i => rainbowGoodArcs L[i]
  have hinj : Function.Injective (fun i => (fam i).arcs) := by
    intro i j hEq
    have hP : L[i] = L[j] := rainbowArcs_injective hEq
    exact List.nodup_iff_injective_getElem.mp hnd hP
  have hbound := card_conjClasses_ge_of_goodFamily (F := F) fam hinj
    (fun i => hnu L[i] (List.getElem_mem i.isLt))
  simpa [Fintype.card_fin, hlen] using hbound

end ExtremalLarge

section MainTheorem

private lemma bernoulli_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hmx : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

private theorem H2_proof : OMA.R_unitriangular_conjugacy_class_asymptotics_R1.H2 := by
  intro n hn ε hε
  refine ⟨max 2 (Nat.ceil ((nu n : ℝ) / ε) + 1), ?_⟩
  intro F _ _ hQ
  have hexact : K n * (Fintype.card F - 1) ^ nu n ≤ Nat.card (ConjClasses (UT n F)) := by
    by_cases h7 : n ≤ 7
    · exact small_lower_bound hn h7 F
    · exact large_lower_bound (by omega) F
  have hq2 : 2 ≤ Fintype.card F := le_trans (le_max_left _ _) hQ
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (show 0 < Fintype.card F by omega)
  have hq_big : (nu n : ℝ) / ε ≤ (Fintype.card F : ℝ) := by
    have h1 : Nat.ceil ((nu n : ℝ) / ε) ≤ Fintype.card F := by
      have := le_trans (le_max_right 2 _) hQ
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hnu_div : (nu n : ℝ) / (Fintype.card F : ℝ) ≤ ε :=
    (div_le_iff₀ hq_pos).mpr (by have := (div_le_iff₀ hε).mp hq_big; linarith)
  have hinv0 : 0 ≤ (1 : ℝ) / (Fintype.card F : ℝ) := by positivity
  have hinv1 : (1 : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]; exact_mod_cast (show 1 ≤ Fintype.card F by omega)
  have hbern : 1 - (nu n : ℝ) * (1 / (Fintype.card F : ℝ)) ≤
      (1 - 1 / (Fintype.card F : ℝ)) ^ nu n := bernoulli_sub hinv0 hinv1 (nu n)
  have h1eps : 1 - ε ≤ (1 - 1 / (Fintype.card F : ℝ)) ^ nu n := by
    have : (nu n : ℝ) * (1 / (Fintype.card F : ℝ)) = (nu n : ℝ) / (Fintype.card F : ℝ) := by ring
    linarith
  have hK0 : (0 : ℝ) ≤ (K n : ℝ) * (Fintype.card F : ℝ) ^ nu n := by positivity
  have hmul := mul_le_mul_of_nonneg_right h1eps hK0
  have hrhs_eq :
      (1 - 1 / (Fintype.card F : ℝ)) ^ nu n * ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n) =
        (K n : ℝ) * ((Fintype.card F : ℝ) - 1) ^ nu n := by
    have hsub : (1 - 1 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) = (Fintype.card F : ℝ) - 1 := by
      field_simp [hq_pos.ne']
    calc (1 - 1 / (Fintype.card F : ℝ)) ^ nu n * ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n)
        = (K n : ℝ) * ((1 - 1 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ)) ^ nu n := by
          rw [mul_pow]; ring
      _ = (K n : ℝ) * ((Fintype.card F : ℝ) - 1) ^ nu n := by rw [hsub]
  rw [hrhs_eq] at hmul
  have hexactR : (K n : ℝ) * ((Fintype.card F : ℝ) - 1) ^ nu n ≤
      (Nat.card (ConjClasses (UT n F)) : ℝ) := by
    have hcast : ((K n * (Fintype.card F - 1) ^ nu n : ℕ) : ℝ) ≤
        (Nat.card (ConjClasses (UT n F)) : ℝ) := by exact_mod_cast hexact
    push_cast [Nat.cast_sub (show 1 ≤ Fintype.card F by omega)] at hcast
    exact hcast
  exact hmul.trans hexactR

end MainTheorem

end UnitriangularLowerBound

theorem OMA.solution : OMA.R_unitriangular_conjugacy_class_asymptotics_R1.H2 :=
  UnitriangularLowerBound.H2_proof

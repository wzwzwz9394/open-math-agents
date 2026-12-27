import OMAStatements.S_arxiv_2610_37207
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The nilpotent Kac polynomial and its constant coefficient

The counting argument uses joint nilpotence, throughout, for the algebra generated
by all arrows. It computes masses by decomposition and by Jordan types. For the
constant term we compare the resulting rational identities at arbitrarily large
primes. A finite auxiliary quiver allows the loop-only nilpotence calculation to
be used without assuming a formula for counts of simple representations.

* Polynomiality and specialization in `polynomiality`, `ModZero.pass_zero`.
* Denominator of the presented Lie algebra in `WB.denZ_rec`, `WB.skew`, `WB.denZ_ch`.
* Approximation of the twisted inverse by finitely many weights in `Hall.alphabet`.
* Projected coefficients and induction in `Hall.Alpha.compare`, `Hall.nil_den`.
-/

namespace NilKac
noncomputable section

lemma pow_idem {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ m : ℕ, 0 < m ∧ IsIdempotentElem (x ^ m) := by
  have h : ∃ i j : ℕ, i < j ∧ x^i = x^j := by
    obtain ⟨i,j,hne,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^i)
    exact (lt_or_gt_of_ne hne).elim (fun hij => ⟨i,j,hij,h⟩) (fun hji => ⟨j,i,hji,h.symm⟩)
  obtain ⟨i,j,hij,h⟩ := h
  let k := j-i
  have hk : 0 < k := by unfold k; omega
  let m := k*(i+1)
  have h1 : x^i * x^k = x^i := by rw [← pow_add,show i+k=j by unfold k; omega,h]
  have h2 : x^m * x^k = x^m := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show i ≤ m by unfold m; nlinarith)
    rw [hs,add_comm i,pow_add,mul_assoc,h1]
  have h3 (n : ℕ) : x^m * (x^k)^n = x^m := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,h2]
  exact ⟨m,by unfold m; positivity,by simpa only [IsIdempotentElem,← pow_mul] using h3 (i+1)⟩

/- The endomorphism criterion. Finite local rings have nilpotent radical.
We descend the geometric condition by extending the simultaneous centralizer. -/
def LocalEnd (R : Type) [Ring R] : Prop :=
  ∀ x : R, x*x = x → x = 0 ∨ x = 1

section
variable {R : Type} [Ring R] [Finite R] [Nontrivial R]

omit [Nontrivial R] in
lemma LocalEnd.nil (h : LocalEnd R) {x : R} (hx : ¬IsUnit x) : IsNilpotent x := by
  obtain ⟨m,hm,he⟩ := pow_idem x
  exact ⟨m,(h _ he).resolve_right (fun e => hx (IsUnit.of_pow_eq_one e hm.ne'))⟩

abbrev Resid (R : Type) [Ring R] := R ⧸ Ring.jacobson R
abbrev red (R : Type) [Ring R] := Ideal.Quotient.mk (Ring.jacobson R)

omit [Nontrivial R] in
lemma jac_nil {x : R} (hx : x ∈ Ring.jacobson R) : IsNilpotent x := by
  obtain ⟨k,hk⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  refine ⟨k,?_⟩
  have h := Ideal.pow_mem_pow hx k
  rw [hk] at h
  exact h

lemma LocalEnd.zero_iff (h : LocalEnd R) {x : R} :
    red R x = 0 ↔ ¬IsUnit x := by
  rw [red,Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun hx => (jac_nil hx).not_isUnit,fun hx => ?_⟩
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  have hu := (h.nil (show ¬ IsUnit (y*x) from fun hy => hx (isUnit_of_mul_isUnit_right hy))).isUnit_one_add
  obtain ⟨u,he⟩ := hu
  refine ⟨↑(u⁻¹),?_⟩
  have hh := Units.inv_mul u
  rw [he,mul_add,mul_one] at hh
  rw [mul_assoc,add_comm,hh,sub_self]
  exact Ideal.zero_mem _

lemma LocalEnd.field (h : LocalEnd R) : IsField (Resid R) := by
  let : Nontrivial (Resid R) :=
    ⟨red R 1,0,fun he => (h.zero_iff.mp he) isUnit_one⟩
  have hu (a : Resid R) (ha : a ≠ 0) : IsUnit a := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (not_not.mp (mt h.zero_iff.mpr ha)).map (red R)
  let : NoZeroDivisors (Resid R) := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    exact Or.inr ((hu a ha).mul_right_eq_zero.mp hab)⟩
  let : IsDomain (Resid R) := NoZeroDivisors.to_isDomain _
  let : Finite (Resid R) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson R))
  exact Finite.isDomain_to_isField _

end

open TensorProduct
open scoped TensorProduct

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {U : Type} [Fintype U] [DecidableEq U]

abbrev Cent (S : Set (Matrix U U K)) := Subalgebra.centralizer K S

def extended (L : Type) [Field L] [Algebra K L] (S : Set (Matrix U U K)) :=
  (fun x : Matrix U U K => x.map (algebraMap K L)) '' S

def rawMap (L : Type) [Field L] [Algebra K L] (S : Set (Matrix U U K)) :=
  Algebra.TensorProduct.map (AlgHom.id K L) (Cent S).val

lemma raw_inj (S : Set (Matrix U U K)) : Function.Injective (rawMap L S) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := L) (Cent S).val.toLinearMap
    Subtype.val_injective

lemma raw_mem (S : Set (Matrix U U K)) (x : Matrix U U L) :
    x ∈ Cent (extended L S) ↔ matrixEquivTensor U K L x ∈ (rawMap L S).range := by
  rw [rawMap,Cent,Cent,← Subalgebra.centralizer_coe_image_includeRight_eq_center_tensorProduct]
  simp only [Subalgebra.mem_centralizer_iff,extended,Set.forall_mem_image]
  have he (y : Matrix U U K) :
      Algebra.TensorProduct.includeRight y =
        matrixEquivTensor U K L (y.map (algebraMap K L)) := by
    apply (matrixEquivTensor U K L).symm.injective
    change (matrixEquivTensor U K L).symm (1 ⊗ₜ[K] y) = _
    rw [matrixEquivTensor_apply_symm,one_smul,AlgEquiv.symm_apply_apply]
  simp_rw [he,← map_mul,(matrixEquivTensor U K L).injective.eq_iff]

def scalarCent (L : Type) [Field L] [Algebra K L] (S : Set (Matrix U U K)) :
    L ⊗[K] Cent S ≃ₐ[K] Cent (extended L S) := by
  let f := (matrixEquivTensor U K L).symm.toAlgHom.comp (rawMap L S)
  let g : L ⊗[K] Cent S →ₐ[K] Cent (extended L S) :=
    f.codRestrict ((Cent (extended L S)).restrictScalars K) (fun x => by
      change f x ∈ Cent (extended L S)
      rw [raw_mem]
      exact ⟨x, (AlgEquiv.apply_symm_apply _ _).symm⟩)
  apply AlgEquiv.ofBijective g
  constructor
  · exact fun x y h => raw_inj S ((matrixEquivTensor U K L).symm.injective
      (congrArg (fun z : Cent (extended L S) => z.val) h))
  intro y
  obtain ⟨x,hx⟩ := (raw_mem S y.val).mp y.property
  change rawMap L S x = matrixEquivTensor U K L y.val at hx
  exact ⟨x,Subtype.ext (show (matrixEquivTensor U K L).symm (rawMap L S x) = y.val by
    rw [hx,AlgEquiv.symm_apply_apply])⟩

lemma scalarCent_tmul (S : Set (Matrix U U K)) (x : Cent S) (a : L) :
    (scalarCent L S (a ⊗ₜ[K] x)).val = a • x.val.map (algebraMap K L) := rfl

end

section Scalar
open scoped Pointwise
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [Ring R] [Algebra K R]

def bad (K L R : Type) [Field K] [Field L] [Algebra K L] [Ring R] [Algebra K R] :
    Submodule L (L ⊗[K] R) :=
  Submodule.span L ((Algebra.TensorProduct.includeRight (A := L) (R := K)) ''
    (Ring.jacobson R : Set R))

lemma bad_tmul {x : R} (hx : x ∈ Ring.jacobson R) (a : L) :
    a ⊗ₜ[K] x ∈ bad K L R := by
  have h : (1 : L) ⊗ₜ[K] x ∈ bad K L R := Submodule.subset_span ⟨x,hx,rfl⟩
  simpa only [smul_tmul',smul_eq_mul,mul_one] using (bad K L R).smul_mem a h

lemma bad_nil [Finite R] {t : L ⊗[K] R} (ht : t ∈ bad K L R) : IsNilpotent t := by
  obtain ⟨m,hm⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have hh := Submodule.pow_mem_pow _ ht m
  unfold bad at hh
  rw [Submodule.span_pow,← Set.image_pow] at hh
  have he : ((Ring.jacobson R : Set R)^m) ⊆ ((Ring.jacobson R ^ m : Ideal R) : Set R) :=
    Submodule.pow_subset_pow _
  rw [hm] at he
  refine ⟨m,?_⟩
  apply (Submodule.mem_bot L).mp
  refine (Submodule.span_le.mpr ?_) hh
  rintro _ ⟨x,hx,rfl⟩
  have hz : x = 0 := he hx
  rw [hz,map_zero]
  exact Submodule.zero_mem _

lemma absolute_of_residue [Finite R] [Nontrivial R] (h : LocalEnd R)
    (f : R →ₐ[K] K) : LocalEnd (L ⊗[K] R) := by
  have hv (t : L ⊗[K] R) : ∃ a : L, t - algebraMap L _ a ∈ bad K L R := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ ha hb⟩
    | tmul a x =>
      have hn : ¬IsUnit (x - algebraMap K R (f x)) := fun hu =>
        (hu.map f).ne_zero (by simp)
      have hh := bad_tmul (K := K) (Ideal.Quotient.eq_zero_iff_mem.mp (h.zero_iff.mpr hn)) a
      refine ⟨(f x) • a,?_⟩
      rw [tmul_sub,Algebra.algebraMap_eq_smul_one,← smul_tmul] at hh
      exact hh
  intro t ht
  have hi : IsIdempotentElem t := ht
  obtain ⟨a,ha⟩ := hv t
  have hn := bad_nil ha
  by_cases hz : a = 0
  · rw [hz,map_zero,sub_zero] at hn
    obtain ⟨m,hm⟩ := hn
    exact Or.inl (by rw [← hi.pow_succ_eq m,pow_succ,hm,zero_mul])
  have hu := (isUnit_iff_ne_zero.mpr hz).map (algebraMap L (L ⊗[K] R))
  have unit : IsUnit t := by
    have hc : Commute (algebraMap L (L ⊗[K] R) a) (t - algebraMap L _ a) :=
      Algebra.commutes _ _
    simpa using hn.isUnit_add_right_of_commute hu hc.symm
  exact Or.inr (unit.mul_right_cancel (ht.trans (one_mul t).symm))
end Scalar

section Chars
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [Ring R] [Algebra K R]

lemma LocalEnd.pull {T : Type} [Ring T] (h : LocalEnd T)
    (f : R →+* T) (hf : Function.Injective f) : LocalEnd R := by
  intro x hx
  have hh := h (f x) (by rw [← map_mul,hx])
  simpa only [← map_zero f,← map_one f,hf.eq_iff] using hh

lemma LocalEnd.unique [Finite R] (h : LocalEnd R) (f g : R →ₐ[K] K) : f = g := by
  ext x
  have hn : ¬ IsUnit (x - algebraMap K R (g x)) := fun hu => (hu.map g).ne_zero (by simp)
  have hz := ((h.nil hn).map f).eq_zero
  simpa only [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] using hz

lemma LocalEnd.descend (h : LocalEnd (L ⊗[K] R)) : LocalEnd R :=
  h.pull Algebra.TensorProduct.includeRight.toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective)

lemma LocalEnd.count [Finite R] [Finite L] (h : LocalEnd (L ⊗[K] R)) :
    Subsingleton (R →ₐ[K] L) := by
  let : Module.Finite K R := Module.Finite.of_finite
  let : Finite (L ⊗[K] R) := Module.finite_of_finite L
  exact ⟨fun f g => (AlgHom.liftEquiv K L R L).injective (h.unique _ _)⟩

lemma LocalEnd.finrank [Finite R] [Nontrivial R] [IsAlgClosed L]
    (h : LocalEnd (L ⊗[K] R)) : Module.finrank K (Resid R) = 1 := by
  let : Field (Resid R) := h.descend.field.toField
  let : Finite (Resid R) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson R))
  let : Module.Finite K (Resid R) := Module.Finite.of_finite
  let f : Resid R →ₐ[K] L := IsAlgClosed.lift
  have hf : Function.Injective (Algebra.TensorProduct.map f (AlgHom.id K R)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := R) f.toLinearMap f.injective
  have hh : LocalEnd (Resid R ⊗[K] R) := h.pull
    (Algebra.TensorProduct.map f (AlgHom.id K R)).toRingHom hf
  let : Subsingleton (Resid R →ₐ[K] Resid R) := by
    refine ⟨fun a b => ?_⟩
    let π := Ideal.Quotient.mkₐ K (Ring.jacobson R)
    have he := @Subsingleton.elim _ hh.count (a.comp π) (b.comp π)
    ext x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun he y
  rw [← FiniteField.natCard_algHom_of_finrank_dvd
    (show Module.finrank K (Resid R) ∣ Module.finrank K (Resid R) from dvd_refl _)]
  let : Nonempty (Resid R →ₐ[K] Resid R) := ⟨AlgHom.id _ _⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

lemma scalar_criterion [Finite R] [Finite K] [Nontrivial R] [IsAlgClosed L] :
    LocalEnd (L ⊗[K] R) ↔ LocalEnd R ∧ Module.finrank K (Resid R) = 1 := by
  refine ⟨fun h => ⟨h.descend,h.finrank⟩,?_⟩
  rintro ⟨h,hf⟩
  let : Field (Resid R) := h.field.toField
  let : Finite (Resid R) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson R))
  have hv : Nonempty (Resid R →ₐ[K] K) :=
    FiniteField.nonempty_algHom_iff_finrank_dvd.mpr (by rw [hf]; exact one_dvd _)
  exact absolute_of_residue h (hv.some.comp (Ideal.Quotient.mkₐ _ _))

end Chars

section Matrices
open OMA.S_arxiv_2610_37207 Matrix
variable {n : ℕ} {K : Type} [Field K] {A : Fin n → Fin n → ℕ} {d : Dimensions n}

def vertex (K : Type) [Field K] (d : Dimensions n) (i : Fin n) : RepMatrix d K :=
  diagonal (fun j : Coordinates d => if j.1 = i then 1 else 0)

def ops (M : Arrow A → RepMatrix d K) : Set (RepMatrix d K) :=
  Set.range M ∪ Set.range (vertex K d)

abbrev EndQ (M : Arrow A → RepMatrix d K) := Cent (ops M)

lemma memEnd {P : RepMatrix d K} {M : Arrow A → RepMatrix d K} :
    P ∈ EndQ M ↔ IsBlockDiagonal P ∧ ∀ a, P * M a = M a * P := by
  rw [EndQ,Cent,Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨?_,fun a => (h _ (Or.inl (Set.mem_range_self a))).symm⟩
    intro i j hij
    have hh := congrArg (fun B : RepMatrix d K => B i j)
      (h _ (Or.inr (Set.mem_range_self i.1)))
    simpa [vertex,diagonal_mul,mul_diagonal,hij.symm] using hh
  rintro ⟨hd,h⟩ _ (⟨a,rfl⟩|⟨i,rfl⟩)
  · exact (h a).symm
  ext j k
  by_cases hj : j.1 = k.1
  · simp [vertex,diagonal_mul,mul_diagonal,hj]
  simp [vertex,diagonal_mul,mul_diagonal,hd j k hj]

lemma ops_map (M : Arrow A → RepMatrix d K) (L : Type) [Field L] [Algebra K L] :
    extended L (ops M) = ops (fun a => (M a).map (algebraMap K L)) := by
  have h : (fun x : RepMatrix d K => x.map (algebraMap K L)) ∘ vertex K d = vertex L d := by
    funext i
    ext j k
    simp [vertex,diagonal_apply,apply_ite (algebraMap K L)]
  rw [extended,ops,Set.image_union,← Set.range_comp,← Set.range_comp,h]
  rfl

lemma local_iff (M : Arrow A → RepMatrix d K) :
    LocalEnd (EndQ M) ↔ ∀ P : RepMatrix d K, IsBlockDiagonal P →
      P * P = P → (∀ a, P * M a = M a * P) → P = 0 ∨ P = 1 := by
  constructor
  · intro h P hp hh hm
    rcases h ⟨P,memEnd.mpr ⟨hp,hm⟩⟩ (Subtype.ext hh) with h0|h1
    · exact Or.inl (congrArg Subtype.val h0)
    exact Or.inr (congrArg Subtype.val h1)
  intro h P hp
  obtain ⟨hd,hm⟩ := memEnd.mp P.property
  exact (h _ hd (congrArg Subtype.val hp) hm).imp Subtype.ext Subtype.ext

def rdeg (M : Arrow A → RepMatrix d K) := Module.finrank K (Resid (EndQ M))

lemma absolute [Finite K] (M : Arrow A → RepMatrix d K) :
    IsAbsolutelyIndecomposable M ↔ (∃ i, 0 < d i) ∧ LocalEnd (EndQ M) ∧ rdeg M = 1 := by
  unfold IsAbsolutelyIndecomposable
  apply and_congr_right
  intro hd
  have h : Nonempty (Coordinates d) := by
    obtain ⟨i,hi⟩ := hd
    exact ⟨⟨i,0,hi⟩⟩
  let L := AlgebraicClosure K
  let F := scalarCent L (ops M)
  rw [← local_iff,EndQ,← ops_map]
  refine Iff.trans ?_ (scalar_criterion (K := K) (L := L) (R := EndQ M))
  exact ⟨fun h => h.pull F.toAlgHom.toRingHom F.injective,
    fun h => h.pull F.symm.toAlgHom.toRingHom F.symm.injective⟩
end Matrices

open OMA.S_arxiv_2610_37207 Matrix
variable {n : ℕ} {K : Type} [Field K] {A : Fin n → Fin n → ℕ}
    {d c b : Dimensions n}

abbrev Rect (d c : Dimensions n) (K : Type) := Matrix (Coordinates d) (Coordinates c) K

def graded (x : Rect d c K) := ∀ i j, i.1 ≠ j.1 → x i j = 0

lemma block_recover {x : Rect d c K} (h : graded x) :
    blockDiagonal' (blockDiag' x) = x := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hij : i = j
  · subst j; simp [blockDiag'_apply]
  exact (blockDiagonal'_apply_ne _ _ _ hij).trans (h _ _ hij).symm

lemma graded_block (x : ∀ i, Matrix (Fin (d i)) (Fin (c i)) K) :
    graded (blockDiagonal' x) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  exact blockDiagonal'_apply_ne _ _ _ h

lemma graded.mul {x : Rect d c K} {y : Rect c b K} (hx : graded x) (hy : graded y) :
    graded (x*y) := by
  rw [← block_recover hx,← block_recover hy,← blockDiagonal'_mul]
  exact graded_block _

lemma block_mul {x : Rect d c K} {y : Rect c b K} (hx : graded x) (hy : graded y) (i : Fin n) :
    blockDiag' (x*y) i = blockDiag' x i * blockDiag' y i := by
  simpa only [blockDiagonal'_mul, block_recover hx, block_recover hy] using
    congrFun (blockDiag'_blockDiagonal' (fun j => blockDiag' x j * blockDiag' y j)) i

lemma split_sq {J : Type} [Fintype J] [DecidableEq J] (x : Matrix J J K) (hx : x*x=x) :
    ∃ (r : ℕ) (u : Matrix J (Fin r) K) (v : Matrix (Fin r) J K), u*v=x ∧ v*u=1 := by
  let f := x.mulVecLin
  let B := Module.finBasis K (LinearMap.range f)
  let u := (LinearMap.range f).subtype.comp B.equivFun.symm.toLinearMap
  let v := B.equivFun.toLinearMap.comp f.rangeRestrict
  refine ⟨_,LinearMap.toMatrix' u,LinearMap.toMatrix' v,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have he : u.comp v = f := by ext y; simp [u,v]
    rw [he]; exact LinearMap.toMatrix'_toLin' x
  rw [← LinearMap.toMatrix'_comp]
  have hh (w : LinearMap.range f) : f.rangeRestrict w = w := by
    obtain ⟨_,a,rfl⟩ := w
    apply Subtype.ext
    change x *ᵥ (x *ᵥ a) = x *ᵥ a
    rw [mulVec_mulVec,hx]
  have he : v.comp u = LinearMap.id := by
    apply LinearMap.ext; intro y
    change B.equivFun (f.rangeRestrict (B.equivFun.symm y)) = y
    rw [hh,LinearEquiv.apply_symm_apply]
  rw [he,LinearMap.toMatrix'_id]

lemma split_graded {P : RepMatrix d K} (hp : IsBlockDiagonal P) (hh : P * P = P) :
    ∃ (c : Dimensions n) (u : Rect d c K) (v : Rect c d K),
      graded u ∧ graded v ∧ u*v=P ∧ v*u=1 := by
  have h (i : Fin n) : blockDiag' P i * blockDiag' P i = blockDiag' P i := by
    rw [← block_mul hp hp,hh]
  choose c u v huv hvu using fun i => split_sq _ (h i)
  refine ⟨c,blockDiagonal' u,blockDiagonal' v,graded_block _,graded_block _,?_,?_⟩
  · rw [← blockDiagonal'_mul,funext huv]
    exact block_recover hp
  rw [← blockDiagonal'_mul,funext hvu]
  exact blockDiagonal'_one

lemma split_dim {u : Rect d c K} {v : Rect c d K} (hu : graded u) (hv : graded v)
    (h : v*u = 1) : c ≤ d := by
  intro i
  have hh := block_mul hv hu i
  rw [h,blockDiag'_one] at hh
  have he := (rank_mul_le_left (blockDiag' v i) (blockDiag' u i)).trans
    (rank_le_card_width _)
  rw [← hh] at he
  simpa using he

lemma split_strict {u : Rect d c K} {v : Rect c d K} (hu : graded u) (hv : graded v)
    (h : v*u = 1) (hne : u*v ≠ 1) : c < d := by
  apply lt_of_le_of_ne (split_dim hu hv h)
  rintro rfl
  exact hne (mul_eq_one_comm.mp h)

structure Obj (K : Type) [Field K] (A : Fin n → Fin n → ℕ) where
  d : Dimensions n
  a : Arrow A → RepMatrix d K
  rep : IsRepresentation a
  nil : IsNilpotentRepresentation a

namespace Obj
variable {X Y Z : Obj K A}

abbrev Mat (Y X : Obj K A) := Rect Y.d X.d K
abbrev E (X : Obj K A) := EndQ X.a
def ok (x : Mat Y X) := graded x ∧ ∀ a, x * X.a a = Y.a a * x

lemma ok.mul {x : Mat Z Y} {y : Mat Y X} (hx : ok x) (hy : ok y) : ok (x*y : Mat Z X) :=
  ⟨hx.1.mul hy.1,fun i => by rw [Matrix.mul_assoc,hy.2,← Matrix.mul_assoc,hx.2,Matrix.mul_assoc]⟩
lemma ok_one (X : Obj K A) : ok (X := X) (Y := X) 1 := by
  refine ⟨fun i j h => ?_,fun i => by simp⟩
  rw [one_apply_ne (fun h' => h (congrArg Sigma.fst h'))]
lemma okE (x : X.E) : ok (X := X) (Y := X) x.val := memEnd.mp x.property

lemma supported {M : Arrow A → RepMatrix d K} (hm : IsRepresentation M)
    {x : Rect c d K} {y : Rect d c K} (hx : graded x) (hy : graded y) :
    IsRepresentation (fun i => x * M i * y) := by
  rintro a i j (hi|hj)
  all_goals change (x * M a * y) i j = 0
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.mul_apply]
    have h : ∀ l, x i l * M a l k = 0 := fun l => by
      by_cases e : i.1 = l.1
      · rw [hm a l k (.inl (e ▸ hi)),mul_zero]
      rw [hx i l e,zero_mul]
    simp [h]
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : k.1 = j.1
  · have h : ∀ l, M a l k = 0 := fun l => hm _ _ _ (.inr (e.symm ▸ hj))
    simp [Matrix.mul_apply,h]
  rw [hy k j e,mul_zero]

lemma nil_of_mono {M : Arrow A → RepMatrix d K} {N : Arrow A → RepMatrix c K}
    (hm : IsNilpotentRepresentation M) {x : Rect d c K} {y : Rect c d K}
    (h : ∀ i, x*N i = M i*x) (hy : y*x = 1) : IsNilpotentRepresentation N := by
  have hw (l : List (Arrow A)) : x * (l.map N).prod = (l.map M).prod * x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,ih,Matrix.mul_assoc]
  intro m hm' w
  obtain ⟨k,hk⟩ := hm m hm' w
  have he := hw (List.ofFn w)
  rw [List.map_ofFn,List.map_ofFn] at he
  let a := (List.ofFn fun i => M (w i)).prod
  let b := (List.ofFn fun i => N (w i)).prod
  have e (l : ℕ) : x * b^l = a^l * x := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,
        show x * b = a * x from he,Matrix.mul_assoc]
  refine ⟨k,?_⟩
  change a^k = 0 at hk
  have h0 := congrArg (y * ·) (e k)
  rwa [← Matrix.mul_assoc,hy,one_mul,hk,Matrix.zero_mul,Matrix.mul_zero] at h0

structure Part (Y X : Obj K A) where
  i : Mat X Y
  r : Mat Y X
  inc : ok (X := Y) (Y := X) i
  ret : ok (X := X) (Y := Y) r
  ri : r*i = 1

lemma cut (X : Obj K A) (p : X.E) (h : p*p=p) :
    ∃ (Y : Obj K A) (s : Part Y X), s.i*s.r=p.val := by
  obtain ⟨c,u,v,hu,hv,huv,hvu⟩ := split_graded (okE p).1 (congrArg Subtype.val h)
  let a (i : Arrow A) := v * X.a i * u
  have hi (i) : u * a i = X.a i * u := by
    unfold a
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,huv,(okE p).2,Matrix.mul_assoc,← huv,
      Matrix.mul_assoc,hvu,Matrix.mul_one]
  have hr (i) : v * X.a i = a i * v := by
    unfold a
    rw [Matrix.mul_assoc,huv,Matrix.mul_assoc,← (okE p).2,← Matrix.mul_assoc,← huv,
      ← Matrix.mul_assoc,hvu,Matrix.one_mul]
  exact ⟨⟨c,a,supported X.rep hv hu,nil_of_mono X.nil hi hvu⟩,⟨u,v,⟨hu,hi⟩,⟨hv,hr⟩,hvu⟩,huv⟩

end Obj

namespace Obj
variable {X Y Z : Obj K A}

def Nonzero (X : Obj K A) := ∃ i, 0 < X.d i
def Ind (X : Obj K A) := X.Nonzero ∧ LocalEnd X.E

lemma nontriv (h : X.Nonzero) : Nontrivial X.E := by
  obtain ⟨i,hi⟩ := h
  let : Nonempty (Coordinates X.d) := ⟨⟨i,0,hi⟩⟩
  infer_instance

def Part.refl (X : Obj K A) : Part X X := ⟨1,1,ok_one _,ok_one _,Matrix.one_mul _⟩
def Part.trans (s : Part Y X) (t : Part Z Y) : Part Z X :=
  ⟨s.i*t.i,t.r*s.r,s.inc.mul t.inc,t.ret.mul s.ret,
    by rw [Matrix.mul_assoc,← Matrix.mul_assoc s.r,s.ri,Matrix.one_mul,t.ri]⟩

/- A decomposition includes both inclusions and retractions. This makes the
Krull–Schmidt argument and the later orbit counts use the same matrices. -/
structure Pieces (X : Obj K A) where
  I : Type
  [ft : Fintype I]
  y : I → Obj K A
  s : ∀ i, Part (y i) X
  ind : ∀ i, Ind (y i)
  total : ∑ j, ((s j).i * (s j).r) = 1
  diff : ∀ i j, i ≠ j → (s i).r * (s j).i = 0
instance (U : Pieces X) : Fintype U.I := U.ft

lemma zero_pieces (h : ¬X.Nonzero) : Nonempty (Pieces X) := by
  have hem : IsEmpty (Coordinates X.d) :=
    ⟨fun i => h ⟨i.1, Nat.zero_lt_of_lt i.2.isLt⟩⟩
  exact ⟨{ I := Empty
           y := Empty.elim
           s := fun i => i.elim
           ind := fun i => i.elim
           total := by ext i; exact isEmptyElim i
           diff := fun i => i.elim }⟩

lemma Part.cross (s : Part Y X) (t : Part Z X)
    (h : s.i*s.r + t.i*t.r = 1) : s.r*t.i = 0 := by
  have e := congrArg (fun P : X.Mat X => s.r * P) h
  change s.r * (s.i*s.r + t.i*t.r) = s.r * 1 at e
  rw [Matrix.mul_add,← Matrix.mul_assoc,s.ri,Matrix.one_mul,Matrix.mul_one,
    add_eq_left] at e
  have f := congrArg (fun P => P * t.i) e
  simpa only [Matrix.mul_assoc,t.ri,Matrix.mul_one,Matrix.zero_mul] using f

lemma total_trans (s : Part Y X) (U : Pieces Y) :
    (∑ j, (s.trans (U.s j)).i * (s.trans (U.s j)).r) = s.i * s.r := by
  simp only [Part.trans,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (U.s _).i _ s.r]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,U.total, Matrix.one_mul]

def combine (s : Part Y X) (t : Part Z X) (h : s.i*s.r+t.i*t.r = 1)
    (U : Pieces Y) (V : Pieces Z) : Pieces X where
  I := U.I ⊕ V.I
  y := Sum.elim U.y V.y
  s := fun j => match j with
    | .inl i => s.trans (U.s i)
    | .inr i => t.trans (V.s i)
  ind := fun j => by cases j with
    | inl i => exact U.ind i
    | inr i => exact V.ind i
  total := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (total_trans s U) (total_trans t V)).trans h
  diff := by
    rintro (i|i) (j|j) hij
    · have hn : i ≠ j := fun e => hij (congrArg Sum.inl e)
      simp only [Part.trans,Matrix.mul_assoc,← Matrix.mul_assoc s.r s.i,s.ri,Matrix.one_mul]
      exact U.diff i j hn
    · simp only [Part.trans,Matrix.mul_assoc,← Matrix.mul_assoc s.r t.i,s.cross t h,
        Matrix.zero_mul,Matrix.mul_zero]
    · simp only [Part.trans,Matrix.mul_assoc,← Matrix.mul_assoc t.r s.i,t.cross s ((add_comm _ _).trans h),
        Matrix.zero_mul,Matrix.mul_zero]
    have hn : i ≠ j := fun e => hij (congrArg Sum.inr e)
    simp only [Part.trans,Matrix.mul_assoc,← Matrix.mul_assoc t.r t.i,t.ri,Matrix.one_mul]
    exact V.diff i j hn

lemma small_sum (h : c < d) : (∑ i, c i) < ∑ i, d i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.ne
  exact Finset.sum_lt_sum (fun i _ => h.le i) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (h.le i) hi⟩

lemma pieces (X : Obj K A) : Nonempty (Pieces X) := by
  by_cases hx : X.Nonzero
  · by_cases h : LocalEnd X.E
    · exact ⟨{ I := Unit
               y := fun _ => X
               s := fun _ => Part.refl X
               ind := fun _ => ⟨hx,h⟩
               total := by simp [Part.refl]
               diff := by simp }⟩
    unfold LocalEnd at h
    push Not at h
    obtain ⟨p,hp,h0,h1⟩ := h
    obtain ⟨Y,s,hs⟩ := cut X p hp
    obtain ⟨Z,t,ht⟩ := cut X (1-p) (by rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero])
    have hsum : s.i*s.r+t.i*t.r=1 := by rw [hs,ht]; exact add_sub_cancel _ _
    have hy : Y.d < X.d := split_strict s.inc.1 s.ret.1 s.ri (by
      rw [hs]; exact fun h' => h1 (Subtype.ext h'))
    have hz : Z.d < X.d := split_strict t.inc.1 t.ret.1 t.ri (by
      rw [ht]; intro h'
      have he : 1-p = (1 : X.E) := Subtype.ext h'
      exact h0 (sub_eq_self.mp he))
    exact ⟨combine s t hsum (pieces Y).some (pieces Z).some⟩
  exact zero_pieces hx
termination_by ∑ i, X.d i
decreasing_by all_goals apply small_sum; assumption
end Obj

namespace Obj
variable {X Y Z : Obj K A}

def Iso (X Y : Obj K A) := ∃ s : Part X Y, s.i*s.r = 1

lemma Iso.refl (X : Obj K A) : Iso X X := ⟨Part.refl _, Matrix.one_mul _⟩
lemma Iso.symm : Iso X Y → Iso Y X := fun ⟨s,h⟩ => ⟨⟨s.r,s.i,s.ret,s.inc,h⟩,s.ri⟩
lemma Iso.trans : Iso X Y → Iso Y Z → Iso X Z := by
  rintro ⟨s,h⟩ ⟨t,k⟩
  exact ⟨t.trans s,by simp only [Part.trans,Matrix.mul_assoc,← Matrix.mul_assoc s.i s.r,
    h,Matrix.one_mul,k]⟩

lemma Part.le (s : Part X Y) : X.d ≤ Y.d := split_dim s.inc.1 s.ret.1 s.ri
lemma Iso.dim (h : Iso X Y) : X.d = Y.d := le_antisymm h.choose.le h.symm.choose.le

lemma ok.sum {I : Type} [Fintype I] {f : I → Mat Y X}
    (h : ∀ i, ok (Y := Y) (X := X) (f i)) : ok (Y := Y) (X := X) (∑ i, f i) := by
  refine ⟨fun i j hij => ?_,fun a => ?_⟩
  · rw [Matrix.sum_apply]; exact Finset.sum_eq_zero (fun l _ => (h l).1 i j hij)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (h i).2 a

abbrev bar (X : Obj K A) (x : Mat X X) (h : ok (X := X) (Y := X) x) :=
  red X.E ⟨x,memEnd.mpr h⟩

lemma bar_zero (h : ok (X := X) (Y := X) 0) : bar X 0 h = 0 := map_zero (red X.E)
lemma bar_one (X : Obj K A) : bar X 1 (ok_one X) = 1 := map_one (red X.E)
lemma bar_eq {x y : X.Mat X} {hx : ok (X := X) (Y := X) x} {hy : ok (X := X) (Y := X) y}
    (h : x = y) : bar X x hx = bar X y hy := by subst y; rfl
lemma bar_sum {I : Type} [Fintype I] {f : I → Mat X X}
    (h : ∀ i, ok (Y := X) (X := X) (f i)) :
    bar X _ (ok.sum h) = ∑ i, bar X _ (h i) := by
  let g (i : I) : X.E := ⟨f i,memEnd.mpr (h i)⟩
  have he : (∑ i, g i).val = ∑ i, f i := map_sum X.E.val g _
  exact (congrArg (red X.E) (show (⟨_,memEnd.mpr (ok.sum h)⟩ : X.E) =
    ∑ i, g i from Subtype.ext he.symm)).trans (map_sum (red X.E) g Finset.univ)

lemma Part.full (s : Part X Y) (hx : X.Nonzero) (hy : Y.Ind) : s.i*s.r = 1 := by
  let p : Y.E := ⟨s.i*s.r,memEnd.mpr (s.inc.mul s.ret)⟩
  have h : p*p=p := Subtype.ext (show s.i*s.r*(s.i*s.r) = _ by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc s.r,s.ri,Matrix.one_mul])
  refine congrArg Subtype.val ((hy.2 p h).resolve_left (fun he => ?_))
  have he' : s.i*s.r=0 := congrArg Subtype.val he
  have hh := congrArg (fun u => s.r*u*s.i) he'
  simp only [← Matrix.mul_assoc,s.ri,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul] at hh
  let := nontriv hx
  exact one_ne_zero (α := X.E) (Subtype.ext hh)

variable [Finite K]

lemma factor {u : X.Mat Y} {v : Y.Mat X} (hu : ok (X := Y) (Y := X) u)
    (hv : ok (X := X) (Y := Y) v) (hx : X.Ind)
    (h : bar X _ (hu.mul hv) ≠ 0) : Nonempty (Part X Y) := by
  let := nontriv hx.1
  obtain ⟨w,hw⟩ := not_not.mp (mt hx.2.zero_iff.mpr h)
  refine ⟨⟨v,(↑w⁻¹ : X.E).val*u,hv,(okE _).mul hu,?_⟩⟩
  rw [Matrix.mul_assoc]
  have hh := Units.inv_mul w
  rw [hw] at hh
  exact congrArg Subtype.val hh

lemma off {u : X.Mat Y} {v : Y.Mat X} (hu : ok (X := Y) (Y := X) u)
    (hv : ok (X := X) (Y := Y) v) (hx : X.Ind) (hy : Y.Ind) (hne : ¬Iso X Y) :
    bar X _ (hu.mul hv) = 0 := by
  by_contra h
  let s := (factor hu hv hx h).some
  exact hne ⟨s,s.full hx.1 hy⟩
end Obj

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l : I → ℕ}

structure Types (F : I → Obj K A) : Prop where
  ind : ∀ i, (F i).Ind
  sep : ∀ i j, Iso (F i) (F j) → i = j

structure Blocks (X : Obj K A) (F : I → Obj K A) (m : I → ℕ) where
  s : ∀ i, Fin (m i) → Part (F i) X
  total : (∑ i, ∑ j, (s i j).i * (s i j).r) = 1
  diff : ∀ i j k t, (i ≠ j ∨ ¬HEq k t) → (s i k).r * (s j t).i = 0

abbrev pair {u : X.Mat Y} {v : Y.Mat X} (hu : ok (X := Y) (Y := X) u)
    (hv : ok (X := X) (Y := Y) v) := bar X _ (hu.mul hv)

lemma pair_mul {u v : X.Mat X} (hu : ok (X := X) (Y := X) u)
    (hv : ok (X := X) (Y := X) v) : pair hu hv = bar X _ hu * bar X _ hv :=
  map_mul (red X.E) ⟨u,memEnd.mpr hu⟩ ⟨v,memEnd.mpr hv⟩

lemma expand (U : Blocks Y F m) {u : Z.Mat Y} {v : Y.Mat X}
    (_hu : ok (X := Y) (Y := Z) u) (_hv : ok (X := X) (Y := Y) v) :
    u*v = ∑ i, ∑ j, u*(U.s i j).i*((U.s i j).r*v) := by
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul]
  simp_rw [Matrix.mul_assoc u,← Matrix.mul_sum]
  rw [U.total,Matrix.mul_one]

variable [Finite K]
set_option maxHeartbeats 800000 in
lemma resolve (T : Types F) (U : Blocks X F m) (i : I) {u : (F i).Mat X} {v : X.Mat (F i)}
    (hu : ok (X := X) (Y := F i) u) (hv : ok (X := F i) (Y := X) v) :
    pair hu hv = ∑ j, pair hu (U.s i j).inc * pair (U.s i j).ret hv := by
  let b (k : I) (t : Fin (m k)) := hu.mul (U.s k t).inc
  let c (k : I) (t : Fin (m k)) := (U.s k t).ret.mul hv
  have h (k : I) (t : Fin (m k)) := (b k t).mul (c k t)
  refine (bar_eq (hy := ok.sum fun k => ok.sum (h k)) (expand U hu hv)).trans ?_
  rw [bar_sum (fun k => ok.sum (h k)),Finset.sum_eq_single i]
  · rw [bar_sum (h i)]
    exact Finset.sum_congr rfl fun t _ => pair_mul (b i t) (c i t)
  · intro k _ hk
    rw [bar_sum (h k)]
    exact Finset.sum_eq_zero fun t _ => off (b k t) (c k t) (T.ind _) (T.ind _)
      (fun e => hk (T.sep _ _ e).symm)
  simp

end Obj

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l o : I → ℕ}

abbrev Bl (F : I → Obj K A) (m l : I → ℕ) :=
  ∀ i, Matrix (Fin (m i)) (Fin (l i)) (Resid (F i).E)
def blocks (U : Blocks Y F m) (V : Blocks X F l) {u : Y.Mat X}
    (hu : ok (X := X) (Y := Y) u) : Bl F m l :=
  fun i => Matrix.of fun j k => pair ((U.s i j).ret.mul hu) (V.s i k).inc

lemma blocks_one (U : Blocks X F m) : blocks U U (ok_one X) = 1 := by
  funext i
  ext j k
  simp only [blocks, Matrix.of_apply, pair, Pi.one_apply]
  rw [Matrix.one_apply]
  split
  · subst k
    exact (bar_eq (hx := ((U.s i j).ret.mul (ok_one X)).mul (U.s i j).inc) (hy := ok_one (F i)) (by rw [Matrix.mul_one,(U.s i j).ri])).trans (bar_one _)
  next h =>
    have hz := U.diff i i j k (.inr (fun e => h (eq_of_heq e)))
    have he : (U.s i j).r * (1 : X.Mat X) * (U.s i k).i = 0 := by rw [Matrix.mul_one,hz]
    have hh := ((U.s i j).ret.mul (ok_one X)).mul (U.s i k).inc
    exact (bar_eq (hx := hh) (hy := he ▸ hh) he).trans (bar_zero _)

variable [Finite K]

lemma blocks_mul (T : Types F) (U : Blocks Z F m) (V : Blocks Y F l) (W : Blocks X F o)
    {u : Z.Mat Y} {v : Y.Mat X} (hu : ok (X := Y) (Y := Z) u)
    (hv : ok (X := X) (Y := Y) v) (i : I) :
    blocks U W (hu.mul hv) i = blocks U V hu i * blocks V W hv i := by
  ext j k
  rw [Matrix.mul_apply]
  refine (bar_eq (hx := ((U.s i j).ret.mul (hu.mul hv)).mul (W.s i k).inc) (hy := (((U.s i j).ret.mul hu).mul (hv.mul (W.s i k).inc)))
    (by simp [Matrix.mul_assoc])).trans ?_
  refine (resolve T V i ((U.s i j).ret.mul hu) (hv.mul (W.s i k).inc)).trans ?_
  refine Finset.sum_congr rfl fun t _ => congrArg (blocks U V hu i j t * ·) ?_
  exact bar_eq (hx := (V.s i t).ret.mul (hv.mul (W.s i k).inc)) (hy := ((V.s i t).ret.mul hv).mul (W.s i k).inc) (Matrix.mul_assoc _ _ _).symm

end Obj

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l : I → ℕ} [Finite K]

lemma blocks_cancel (T : Types F) (U : Blocks X F m) (V : Blocks Y F l) (s : Part X Y)
    (i : I) : blocks U V s.ret i * blocks V U s.inc i = 1 := by
  rw [← blocks_mul T U V U]
  refine Eq.trans ?_ (congrFun (blocks_one U) i)
  ext j k
  exact bar_eq (hx := ((U.s i j).ret.mul (s.ret.mul s.inc)).mul (U.s i k).inc)
    (hy := ((U.s i j).ret.mul (ok_one X)).mul (U.s i k).inc) (by rw [s.ri])

lemma Blocks.le (T : Types F) (U : Blocks X F m) (V : Blocks Y F l) (s : Part X Y) :
    m ≤ l := by
  intro i
  let := nontriv (T.ind i).1
  let : Field (Resid (F i).E) := (T.ind i).2.field.toField
  have h := (rank_mul_le_left (blocks U V s.ret i) (blocks V U s.inc i)).trans
    (rank_le_card_width _)
  rw [blocks_cancel T U V s i] at h
  simpa using h

lemma unique (T : Types F) (U : Blocks X F m) (V : Blocks Y F l) (h : Iso X Y) :
    m = l := le_antisymm (U.le T V h.choose) (V.le T U h.symm.choose)

lemma red_add {R : Type} [Ring R] (a b : R) : red R (a+b) = red R a + red R b :=
  map_add (red R) a b

def collapse (T : Types F) (U : Blocks X F m) : X.E →+* Bl F m m where
  toFun x := blocks U U (okE x)
  map_one' := blocks_one U
  map_zero' := by
    funext i
    ext j k
    refine Eq.trans ?_ (map_zero (red (F i).E))
    apply bar_eq (hx := ((U.s i j).ret.mul (okE (0 : X.E))).mul (U.s i k).inc) (hy := okE (0 : (F i).E))
    change (U.s i j).r * (0 : X.Mat X) * (U.s i k).i = 0
    rw [Matrix.mul_zero,Matrix.zero_mul]
  map_mul' x y := funext (blocks_mul T U U U (okE x) (okE y))
  map_add' x y := by
    funext i
    ext j k
    simp only [blocks, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, pair, bar]
    rw [← red_add]
    apply congrArg (red (F i).E); apply Subtype.ext
    change (U.s i j).r * (x.val+y.val) * (U.s i k).i =
      (U.s i j).r * x.val * (U.s i k).i + (U.s i j).r * y.val * (U.s i k).i
    rw [Matrix.mul_add,Matrix.add_mul]

end Obj

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l : I → ℕ}

def joinB (U : Blocks Y F m) (V : Blocks X F m) : Y.Mat X :=
  ∑ i, ∑ j, (U.s i j).i * (V.s i j).r

lemma join_ok (U : Blocks Y F m) (V : Blocks X F m) :
    ok (X := X) (Y := Y) (joinB U V) :=
  ok.sum fun i => ok.sum fun j => (U.s i j).inc.mul (V.s i j).ret

lemma Blocks.left (U : Blocks X F m) (f : ∀ i, Fin (m i) → (F i).Mat Y)
    (i : I) (k : Fin (m i)) :
    (U.s i k).r * (∑ a, ∑ b, (U.s a b).i * f a b) = f i k := by
  simp only [Matrix.mul_sum,← Matrix.mul_assoc]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [(U.s i k).ri,Matrix.one_mul]
    · intro j _ hj
      rw [U.diff i i k j (.inr (fun e => hj (eq_of_heq e).symm)), Matrix.zero_mul]
    simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun l _ => by rw [U.diff _ _ _ _ (.inl hj.symm), Matrix.zero_mul]
  simp

lemma joinB_mul (U : Blocks Y F m) (V : Blocks X F m) : joinB U V * joinB V U = 1 := by
  unfold joinB
  rw [Matrix.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) U.total
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc,V.left (fun i j => (U.s i j).r)]

lemma Blocks.iso (U : Blocks X F m) (V : Blocks Y F m) : Iso X Y :=
  ⟨⟨_,_,join_ok V U,join_ok U V,joinB_mul U V⟩,joinB_mul V U⟩

def liftB (U : Blocks X F m) (a : ∀ i, Fin (m i) → Fin (m i) → (F i).E) : X.E :=
  ⟨∑ i, ∑ j, (U.s i j).i * (∑ k, (a i j k).val * (U.s i k).r),memEnd.mpr
    (ok.sum fun i => ok.sum fun j => (U.s i j).inc.mul
      (ok.sum fun k => (okE (a i j k)).mul (U.s i k).ret))⟩

lemma liftB_entry (U : Blocks X F m) (a : ∀ i, Fin (m i) → Fin (m i) → (F i).E)
    (i : I) (j k : Fin (m i)) :
    (U.s i j).r * (liftB U a).val * (U.s i k).i = (a i j k).val := by
  unfold liftB
  dsimp only
  rw [U.left (fun i j => ∑ k, (a i j k).val * (U.s i k).r),Matrix.sum_mul,
    Finset.sum_eq_single k]
  · rw [Matrix.mul_assoc,(U.s i k).ri,Matrix.mul_one]
  · intro t _ ht
    rw [Matrix.mul_assoc,U.diff i i t k (.inr (fun e => ht (eq_of_heq e))),Matrix.mul_zero]
  simp

lemma onto [Finite K] (T : Types F) (U : Blocks X F m) : Function.Surjective (collapse T U) := by
  intro a
  choose f hf using fun i j k => Ideal.Quotient.mk_surjective (a i j k)
  refine ⟨liftB U f,?_⟩
  funext i
  ext j k
  refine Eq.trans ?_ (hf i j k)
  exact congrArg (red (F i).E) (Subtype.ext (liftB_entry U f i j k))

end Obj

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l : I → ℕ}

def Cover (F : I → Obj K A) (d : Dimensions n) :=
  ∀ Y : Obj K A, Y.d ≤ d → Y.Ind → ∃ i, Iso (F i) Y

lemma label (H : Cover F d) (U : Pieces X) (hd : X.d ≤ d) : ∃ m, Nonempty (Blocks X F m) := by
  classical
  choose f hf using fun j => H (U.y j) ((U.s j).le.trans hd) (U.ind j)
  let B (i : I) := {j // f j = i}
  let m (i : I) := Fintype.card (B i)
  let e : (Σ i, Fin (m i)) ≃ U.I :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin (B i)).symm).trans
      (Equiv.sigmaFiberEquiv f)
  have he (i) (k : Fin (m i)) : f (e ⟨i,k⟩) = i :=
    ((Fintype.equivFin (B i)).symm k).property
  have hi (i) (k : Fin (m i)) : Iso (F i) (U.y (e ⟨i,k⟩)) :=
    by have h := hf (e ⟨i,k⟩); rw [he i k] at h; exact h
  choose t ht using hi
  refine ⟨m,⟨⟨fun i k => (U.s (e ⟨i,k⟩)).trans (t i k),?_,?_⟩⟩⟩
  · refine Eq.trans ?_ U.total
    rw [← Equiv.sum_comp e (fun j => (U.s j).i*(U.s j).r), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Part.trans,Matrix.mul_assoc,← Matrix.mul_assoc (t i j).i (t i j).r,ht,Matrix.one_mul]
  intro i j k l h
  have hne : e ⟨i,k⟩ ≠ e ⟨j,l⟩ := by
    intro heq
    obtain ⟨rfl,h'⟩ := Sigma.mk.inj (e.injective heq)
    exact h.elim (fun a => a rfl) (fun a => a h')
  dsimp only [Part.trans]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (U.s _).r,U.diff _ _ hne,
    Matrix.zero_mul,Matrix.mul_zero]

end Obj

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l : I → ℕ} [Finite K]

lemma idem_zero (T : Types F) (U : Blocks X F m) (H : Cover F d) (hd : X.d ≤ d)
    (p : X.E) (h : p*p=p) (hp : collapse T U p = 0) : p=0 := by
  obtain ⟨Y,s,hs⟩ := cut X p h
  obtain ⟨l,⟨V⟩⟩ := label H (pieces Y).some (s.le.trans hd)
  have hz (i : I) : IsEmpty (Fin (l i)) := by
    let := nontriv (T.ind i).1
    let : Field (Resid (F i).E) := (T.ind i).2.field.toField
    have hh : blocks U V s.inc i = 0 := by
      have e : blocks U V s.inc i = blocks U V ((okE p).mul s.inc) i := by
        ext j k
        exact bar_eq (hx := ((U.s i j).ret.mul s.inc).mul (V.s i k).inc)
          (hy := ((U.s i j).ret.mul ((okE p).mul s.inc)).mul (V.s i k).inc)
          (by rw [← hs,Matrix.mul_assoc s.i s.r,s.ri,Matrix.mul_one])
      rw [e,blocks_mul T U U V (okE p) s.inc]
      have hpi : blocks U U (okE p) i = 0 := congrFun hp i
      rw [hpi,Matrix.zero_mul]
    have hh' := blocks_cancel T V U s i
    rw [hh,Matrix.mul_zero] at hh'
    exact ⟨fun j => zero_ne_one (α := Resid (F i).E)
      (by simpa using congrArg (fun a => a j j) hh')⟩
  have h0 : (1 : Y.Mat Y) = 0 := V.total.symm.trans
    (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => (hz i).false j |>.elim)
  apply Subtype.ext
  rw [← hs,← Matrix.mul_one s.i,h0,Matrix.mul_zero,Matrix.zero_mul]
  rfl

lemma ker_nil (T : Types F) (U : Blocks X F m) (H : Cover F d) (hd : X.d ≤ d)
    (x : X.E) (hx : collapse T U x = 0) : IsNilpotent x := by
  obtain ⟨k,hk,h⟩ := pow_idem x
  exact ⟨k,idem_zero T U H hd _ h (by rw [map_pow,hx,zero_pow hk.ne'])⟩
end Obj

variable {J : Type} [Fintype J]

structure Chart (K : Type) [Field K] (d : Dimensions n) (f : J → Dimensions n) where
  u : ∀ i, Rect d (f i) K
  v : ∀ i, Rect (f i) d K
  gu : ∀ i, graded (u i)
  gv : ∀ i, graded (v i)
  vu : ∀ i, v i * u i = 1
  cross : ∀ i j, i ≠ j → v i * u j = 0
  sum : ∑ i, u i * v i = 1

variable {f : J → Dimensions n}

lemma chart (K : Type) [Field K] (hd : ∀ i, d i = ∑ j, f j i) :
    Nonempty (Chart K d f) := by
  classical
  let e (i) : (Σ j, Fin (f j i)) ≃ Fin (d i) := Fintype.equivOfCardEq
    (by simp only [Fintype.card_sigma,Fintype.card_fin,hd])
  let g : (Σ j, Coordinates (f j)) → Coordinates d :=
    fun ⟨j,i,k⟩ => ⟨i,e i ⟨j,k⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨j,i,k⟩ ⟨l,a,b⟩ he
      obtain ⟨rfl,h⟩ := Sigma.mk.inj he
      obtain ⟨rfl,rfl⟩ := Sigma.mk.inj ((e i).injective (eq_of_heq h))
      rfl
    rintro ⟨i,k⟩
    obtain ⟨⟨j,l⟩,h⟩ := (e i).surjective k
    exact ⟨⟨j,i,l⟩,Sigma.ext rfl (heq_of_eq h)⟩
  let a (i) (x : Coordinates (f i)) := g ⟨i,x⟩
  let u (i) : Rect d (f i) K := Matrix.of fun x y => if x = a i y then 1 else 0
  let v (i) : Rect (f i) d K := Matrix.of fun x y => if a i x = y then 1 else 0
  have hc (i j) (x : Coordinates (f i)) (y : Coordinates (f j)) :
      (v i * u j) x y = if a i x = a j y then 1 else 0 := by
    simp [u,v,Matrix.mul_apply]
  refine ⟨⟨u,v,?_,?_,?_,?_,?_⟩⟩
  · exact fun i x y h => if_neg (fun he => h (congrArg Sigma.fst he))
  · exact fun i x y h => if_neg (fun he => h (congrArg Sigma.fst he))
  · intro i
    ext x y
    rw [hc,Matrix.one_apply]
    simp [a,hg.1.eq_iff]
  · intro i j h
    ext x y
    rw [hc,if_neg (fun he => h (Sigma.mk.inj (hg.1 he)).1)]
    rfl
  ext x y
  rw [Matrix.sum_apply,Matrix.one_apply]
  simp only [u,v,a,Matrix.mul_apply,of_apply]
  have he := Equiv.sum_comp (Equiv.ofBijective g hg) (fun z => (if x=z then (1:K) else 0) *
    (if z=y then 1 else 0))
  rw [Fintype.sum_sigma] at he
  refine he.trans ?_
  simp

lemma nil_pi {R : J → Type} [∀ i, MonoidWithZero (R i)] {x : ∀ i, R i} :
    IsNilpotent x ↔ ∀ i, IsNilpotent (x i) := by
  constructor
  · rintro ⟨k,h⟩ i
    exact ⟨k,by simpa using congrFun h i⟩
  intro h
  choose k hk using h
  refine ⟨Finset.univ.sup k,?_⟩
  funext i
  rw [Pi.pow_apply]
  exact pow_eq_zero_of_le (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)

namespace Chart
variable (C : Chart K d f)

def diagFun (x : ∀ i, RepMatrix (f i) K) : RepMatrix d K :=
  ∑ i, C.u i * x i * C.v i

lemma diag_left (x : ∀ i, RepMatrix (f i) K) (i : J) :
    C.v i * C.diagFun x = x i * C.v i := by
  rw [diagFun,Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.vu,Matrix.one_mul]
  · intro j _ hj
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.cross i j hj.symm,Matrix.zero_mul,Matrix.zero_mul]
  simp

lemma diag_right (x : ∀ i, RepMatrix (f i) K) (i : J) :
    C.diagFun x * C.u i = C.u i * x i := by
  rw [diagFun,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc,C.vu,Matrix.mul_one]
  · intro j _ hj
    rw [Matrix.mul_assoc,C.cross j i hj,Matrix.mul_zero]
  simp

def diagHom : (∀ i, RepMatrix (f i) K) →+* RepMatrix d K where
  toFun := C.diagFun
  map_zero' := by simp [diagFun]
  map_one' := by simpa [diagFun] using C.sum
  map_add' x y := by simp [diagFun,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_mul' x y := by
    change C.diagFun (x*y) = C.diagFun x * C.diagFun y
    conv => rhs; lhs; unfold diagFun
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_assoc _ (C.v i) (C.diagFun y),C.diag_left]; simp [Matrix.mul_assoc]

lemma diag_nil (M : Arrow A → ∀ i, RepMatrix (f i) K)
    (h : ∀ i, IsNilpotentRepresentation fun a => M a i) :
    IsNilpotentRepresentation (fun a => C.diagFun (M a)) := by
  intro l hl w
  have hn : IsNilpotent (List.ofFn (fun j => M (w j))).prod := by
    apply nil_pi.mpr
    intro i
    change IsNilpotent ((Pi.evalRingHom (fun i => RepMatrix (f i) K) i)
      (List.ofFn (fun j => M (w j))).prod)
    rw [map_list_prod,List.map_ofFn]
    exact h i l hl w
  have he := hn.map C.diagHom
  rw [map_list_prod,List.map_ofFn] at he
  exact he

end Chart

namespace Obj
variable {X : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m : I → ℕ}

def dimB (F : I → Obj K A) (m : I → ℕ) : Dimensions n := ∑ i, m i • (F i).d

lemma realize (F : I → Obj K A) (m : I → ℕ) :
    ∃ X : Obj K A, X.d = dimB F m ∧ Nonempty (Blocks X F m) := by
  let f : (Σ i, Fin (m i)) → Dimensions n := fun j => (F j.1).d
  have hd : ∀ i, dimB F m i = ∑ j, f j i := by
    intro i
    simp [f,dimB,Finset.sum_apply,Fintype.sum_sigma]
  let C := (chart K hd).some
  let M (a : Arrow A) (j : Σ i, Fin (m i)) := (F j.1).a a
  let N (a : Arrow A) := C.diagFun (M a)
  have hr : IsRepresentation N := by
    intro a i j hij
    change C.diagFun (M a) i j = 0
    rw [Chart.diagFun,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ =>
      supported (F k.1).rep (C.gu k) (C.gv k) a i j hij
  let X : Obj K A := ⟨_,N,hr,C.diag_nil M (fun k => (F k.1).nil)⟩
  let s (j : Σ i, Fin (m i)) : Part (F j.1) X :=
    ⟨C.u j,C.v j,⟨C.gu j,fun a => (C.diag_right (M a) j).symm⟩,
      ⟨C.gv j,fun a => C.diag_left (M a) j⟩,C.vu j⟩
  refine ⟨X,rfl,⟨⟨fun i k => s ⟨i,k⟩,?_,?_⟩⟩⟩
  · exact (Fintype.sum_sigma (fun j => C.u j*C.v j)).symm.trans C.sum
  intro i j k l h
  apply C.cross
  intro e
  exact h.elim (fun a => a (Sigma.mk.inj e).1) (fun a => a (Sigma.mk.inj e).2)

lemma Blocks.dim (U : Blocks X F m) : X.d = dimB F m := by
  obtain ⟨Y,h,⟨V⟩⟩ := realize F m
  exact (U.iso V).dim.trans h

end Obj

def amount {R : Type} (P : R → Prop) := (Nat.card {x // P x} : ℚ)

lemma amount_congr {R : Type} {P Q : R → Prop} (h : ∀ x, P x ↔ Q x) :
    amount P = amount Q := congrArg amount (funext fun x => propext (h x))

lemma amount_pi {R : J → Type} (p : ∀ i, R i → Prop) :
    amount (fun x : ∀ i, R i => ∀ i, p i (x i)) = ∏ i, amount (p i) := by
  unfold amount
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := p)), Nat.card_pi,Nat.cast_prod]

def mass (R : Type) [Ring R] :=
  amount (IsNilpotent (R := R)) / amount (IsUnit (M := R))

lemma mass_pi (R : J → Type) [∀ i, Ring (R i)] :
    mass (∀ i, R i) = ∏ i, mass (R i) := by
  unfold mass
  rw [amount_congr (fun x => nil_pi (x := x)), amount_congr (fun x => Pi.isUnit_iff (x := x)),
    amount_pi (fun i => fun x : R i => IsNilpotent x),amount_pi (fun i => @IsUnit (R i) _),
    Finset.prod_div_distrib]

section Mass
variable {R S : Type} [Ring R] [Ring S] [Finite R] [Finite S]
    (p : R →+* S) (hp : Function.Surjective p)
    (hn : ∀ x, p x = 0 → IsNilpotent x)
include hp in
omit [Finite R] [Finite S] in
lemma amount_pull (P : R → Prop) (Q : S → Prop) (h : ∀ x, P x ↔ Q (p x)) :
    amount P = amount Q * amount (fun x => p x = 0) := by
  choose f hf using hp
  let e : {x // P x} ≃ {y // Q y} × {x // p x = 0} :=
    { toFun := fun x => (⟨p x.val,(h _).mp x.property⟩,
        ⟨x.val - f (p x.val), by simp [hf]⟩)
      invFun := fun y => ⟨y.2.val + f y.1.val, (h _).mpr (by
        rw [map_add,hf,y.2.property,zero_add]; exact y.1.property)⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => by
        apply Prod.ext <;> apply Subtype.ext <;> simp [hf,y.2.property] }
  unfold amount
  rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul]

include hp hn in
omit [Finite S] in
lemma mass_of_onto : mass R = mass S := by
  have hnil (x : R) : IsNilpotent x ↔ IsNilpotent (p x) := by
    refine ⟨fun h => h.map p,?_⟩
    rintro ⟨m,hm⟩
    obtain ⟨k,hk⟩ := hn (x^m) (by rwa [map_pow])
    exact ⟨m*k,by rwa [pow_mul]⟩
  have hun (x : R) : IsUnit x ↔ IsUnit (p x) := by
    refine ⟨fun h => h.map p,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := hp (↑y⁻¹)
    have he := (hn (x*z-1) (by rw [map_sub,map_mul,hz,← hy,Units.mul_inv,map_one,sub_self])).isUnit_one_add
    apply isUnit_of_mul_isUnit_left (y := z)
    simpa [add_comm] using he
  have h0 : amount (fun x => p x = 0) ≠ 0 := by
    let : Nonempty {x // p x = 0} := ⟨⟨0,map_zero _⟩⟩
    unfold amount
    exact_mod_cast Nat.card_pos.ne'
  unfold mass
  rw [amount_pull p hp _ _ hnil,amount_pull p hp _ _ hun,mul_div_mul_right _ _ h0]
end Mass

namespace Obj

lemma mult_mass {X : Obj K A} {I : Type} [Fintype I] {F : I → Obj K A} {m : I → ℕ}
    [Finite K] (T : Types F) (U : Blocks X F m) (H : Cover F d) (hd : X.d ≤ d) :
    mass X.E = ∏ i, mass (Matrix (Fin (m i)) (Fin (m i)) (Resid (F i).E)) := by
  refine (mass_of_onto (collapse T U) (onto T U) (ker_nil T U H hd)).trans ?_
  exact mass_pi fun i => Matrix (Fin (m i)) (Fin (m i)) (Resid (F i).E)
end Obj

namespace Obj

def indSet (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  {X : Obj K A // X.d ≤ d ∧ X.Ind}

instance indFinite [Finite K] : Finite (indSet K A d) := by
  let T := Set.Iic d
  let g : indSet K A d → (Σ c : T, Arrow A → RepMatrix c.val K) :=
    fun X => ⟨⟨X.val.d,X.property.1⟩,X.val.a⟩
  apply Finite.of_injective g
  rintro ⟨⟨x,u,_,_⟩,_⟩ ⟨⟨y,v,_,_⟩,_⟩ h
  obtain ⟨he,hu⟩ := Sigma.mk.inj h
  obtain rfl : x = y := congrArg Subtype.val he
  obtain rfl := eq_of_heq hu
  rfl

def indRel (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    Setoid (indSet K A d) :=
  ⟨fun X Y => Iso X.val Y.val,fun _ => Iso.refl _,fun h => h.symm,fun h k => h.trans k⟩

abbrev Labels (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  Quotient (indRel K A d)

def repOf (i : Labels K A d) : Obj K A := i.out.val

lemma types : Types (repOf (K := K) (A := A) (d := d)) := by
  refine ⟨fun i => i.out.property.2,?_⟩
  intro i j hij
  exact i.out_eq.symm.trans ((Quotient.sound hij).trans j.out_eq)

lemma cover : Cover (repOf (K := K) (A := A) (d := d)) d := by
  intro X hd hx
  let x : indSet K A d := ⟨X,hd,hx⟩
  let i := Quotient.mk (indRel K A d) x
  exact ⟨i,Quotient.exact (show Quotient.mk _ i.out = Quotient.mk _ x from i.out_eq)⟩

end Obj

abbrev G (K : Type) [Field K] (d : Dimensions n) :=
  {x : RepMatrix d K × RepMatrix d K // graded x.1 ∧ graded x.2 ∧ x.2*x.1=1}

abbrev Reps (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  {M : Arrow A → RepMatrix d K // IsRepresentation M ∧ IsNilpotentRepresentation M}

abbrev asObj (M : Reps K A d) : Obj K A := ⟨d,M.val,M.property.1,M.property.2⟩
abbrev tpt (X Y : Reps K A d) := Obj.Part (asObj X) (asObj Y)

namespace Obj
variable {X Y Z : Obj K A}

lemma Part.ext {s t : Part X Y} (h : s.i = t.i) (k : s.r = t.r) : s = t := by
  cases s; cases t; congr

instance partFinite [Finite K] : Finite (Part X Y) :=
  Finite.of_injective (fun s => (s.i,s.r)) (fun _ _ h => Part.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

def aut : Part X X ≃ X.Eˣ where
  toFun s := ⟨⟨s.i,memEnd.mpr s.inc⟩,⟨s.r,memEnd.mpr s.ret⟩,Subtype.ext (mul_eq_one_comm.mp s.ri),
    Subtype.ext s.ri⟩
  invFun g := ⟨_,_,okE g.val,okE g.inv,congrArg Subtype.val g.inv_val⟩
  left_inv _ := rfl
  right_inv _ := rfl

def back (s : Part X Y) (h : s.i*s.r=1) : Part Y X := ⟨_,_,s.ret,s.inc,h⟩

def cost (s : Part X Y) (h : s.i*s.r=1) : Part X Y ≃ Y.Eˣ :=
  Equiv.trans
    { toFun := fun t => t.trans (back s h)
      invFun := fun t => t.trans s
      left_inv := by
        intro t
        apply Part.ext <;> simp only [back,Part.trans,Matrix.mul_assoc,s.ri,Matrix.mul_one,
          ← Matrix.mul_assoc s.r s.i,Matrix.one_mul]
      right_inv := by
        intro t
        apply Part.ext <;> simp only [back,Part.trans,Matrix.mul_assoc,h,Matrix.mul_one,
          ← Matrix.mul_assoc s.i s.r,Matrix.one_mul] }
    aut

end Obj

def forget (X : Reps K A d) : (Σ Y, tpt X Y) → G K d :=
  fun ⟨_,s⟩ => ⟨(s.i,s.r),s.inc.1,s.ret.1,s.ri⟩

lemma forget_bij (X : Reps K A d) : Function.Bijective (forget X) := by
  have h (Y : Reps K A d) (s : tpt X Y) : Y.val =
      fun a => (s.i : RepMatrix d K) * X.val a * s.r := by
    funext a
    have hh : (s.i : RepMatrix d K) * s.r = 1 := mul_eq_one_comm.mp s.ri
    change (asObj Y).a a = s.i * (asObj X).a a * s.r
    rw [s.inc.2,Matrix.mul_assoc,hh,Matrix.mul_one]
  constructor
  · rintro ⟨Y,s⟩ ⟨Z,t⟩ he
    obtain ⟨hi,hr⟩ := Prod.mk.inj (congrArg Subtype.val he)
    have hy : Y=Z := by
      apply Subtype.ext
      rw [h Y s,h Z t]
      exact funext fun a => congrArg₂ (· * ·) (congrArg (· * X.val a) hi) hr
    subst Z
    exact congrArg (Sigma.mk Y) (Obj.Part.ext hi hr)
  rintro ⟨⟨u,v⟩,gu,gv,hvu⟩
  change v*u = 1 at hvu
  have hh (a) : v*(u*X.val a*v)=X.val a*v := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hvu,one_mul]
  let Y : Reps K A d := ⟨_,Obj.supported X.property.1 gu gv,Obj.nil_of_mono X.property.2 hh
    (mul_eq_one_comm.mp hvu)⟩
  refine ⟨⟨Y,⟨u,v,⟨gu,?_⟩,⟨gv,hh⟩,hvu⟩⟩,rfl⟩
  intro a
  change u*X.val a=u*X.val a*v*u
  rw [mul_assoc,hvu,mul_one]

def unitsEquiv (R : Type) [Monoid R] : Rˣ ≃ {x : R // IsUnit x} :=
  Equiv.ofBijective (fun g => ⟨g,g.isUnit⟩) ⟨fun _ _ h => Units.ext (congrArg Subtype.val h),
    fun x => ⟨x.property.unit,Subtype.ext x.property.unit_spec⟩⟩

lemma tpt_card (X Y : Reps K A d) (s : tpt X Y) :
    (Nat.card (tpt X Y) : ℚ) = amount (IsUnit (M := (asObj Y).E)) := by
  have h : s.i*s.r = 1 := mul_eq_one_comm.mp (show (s.r : RepMatrix d K) * s.i = 1 from s.ri)
  exact congrArg Nat.cast (Nat.card_congr ((Obj.cost s h).trans (unitsEquiv _)))

open scoped Classical in
/- H counts pairs of a representation and a commuting nilpotent endomorphism,
divided by the order of the full group of changes of basis. -/
def volumeH (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  (∑ X : Reps K A d, amount (IsNilpotent (R := (asObj X).E))) / Nat.card (G K d)

lemma aut_ne (R : Type) [Monoid R] [Finite R] : amount (IsUnit (M := R)) ≠ 0 := by
  have : Nonempty {x : R // IsUnit x} := ⟨⟨1,isUnit_one⟩⟩
  unfold amount
  exact_mod_cast Nat.card_pos.ne'

instance : Nonempty (G K d) :=
  ⟨⟨(1,1),fun _ _ h => Matrix.one_apply_ne (fun he => h (congrArg Sigma.fst he)),
    fun _ _ h => Matrix.one_apply_ne (fun he => h (congrArg Sigma.fst he)),one_mul _⟩⟩

namespace Obj
variable {X : Obj K A} {I : Type} [Fintype I] {F : I → Obj K A}

abbrev Mult (F : I → Obj K A) (d : Dimensions n) := {m : I → ℕ // dimB F m = d}

lemma coords (F : I → Obj K A) (m : Mult F d) :
    ∃ X : Reps K A d, Nonempty (Blocks (asObj X) F m.val) := by
  obtain ⟨⟨x,N,r,h⟩,hd,U⟩ := realize F m.val
  obtain rfl : x=d := hd.trans m.property
  exact ⟨⟨N,r,h⟩,U⟩

lemma normal [Finite K] (T : Types F) (H : Cover F d)
    (X : Reps K A d) : ∃! m : Mult F d, Nonempty (Blocks (asObj X) F m.val) := by
  obtain ⟨m,⟨U⟩⟩ := label H (pieces (asObj X)).some le_rfl
  exact ⟨⟨m,U.dim.symm⟩,⟨U⟩,fun _ V => Subtype.ext (unique T V.some U (Iso.refl _))⟩

lemma finite_mult [Finite K] (T : Types F) (H : Cover F d) : Finite (Mult F d) := by
  choose f hf using fun X => (normal T H X).exists
  refine Finite.of_surjective f fun m => ?_
  obtain ⟨X,hX⟩ := coords F m
  exact ⟨X,(normal T H X).unique (hf X) hX⟩

def weightM (F : I → Obj K A) (m : I → ℕ) : ℚ :=
  ∏ i, mass (Matrix (Fin (m i)) (Fin (m i)) (Resid (F i).E))

lemma orbitH [Fintype K] (T : Types F) (H : Cover F d) [Fintype (Mult F d)] :
    volumeH K A d = ∑ m : Mult F d, weightM F m.val := by
  classical
  choose R hR using coords (d := d) F
  have horb (m : Mult F d) : (Nat.card (G K d) : ℚ) =
      ∑ X : Reps K A d, (Nat.card (tpt (R m) X) : ℚ) := by
    rw [← Nat.cast_sum,← Nat.card_sigma,Nat.card_congr (Equiv.ofBijective _ (forget_bij (R m)))]
  unfold volumeH
  rw [div_eq_iff (by exact_mod_cast (Nat.card_pos (α := G K d)).ne'),Finset.sum_mul]
  conv => rhs; arg 2; ext m; rw [horb m,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  obtain ⟨m,⟨U⟩,_⟩ := normal T H X
  rw [Finset.sum_eq_single m]
  · rw [tpt_card _ _ ((hR m).some.iso U).choose,← show mass (asObj X).E = weightM F m.val from
      mult_mass T U H le_rfl]
    exact (div_mul_cancel₀ _ (aut_ne _)).symm
  · intro j _ hj
    have hem : IsEmpty (tpt (R j) X) := ⟨fun s => hj (Subtype.ext (unique T (hR j).some U
      ⟨s,mul_eq_one_comm.mp s.ri⟩))⟩
    simp
  simp

end Obj

namespace Obj
variable {L : Type} [Field L] {X Y : Obj K A}

abbrev push (f : K →+* L) (X : Obj K A) : Obj L A where
  d := X.d
  a j := (X.a j).map f
  rep j x y h := by simp [X.rep j x y h]
  nil l hl w := by
    have he := (X.nil l hl w).map f.mapMatrix
    rw [map_list_prod,List.map_ofFn] at he
    exact he

lemma ok.push (f : K →+* L) {u : X.Mat Y} (h : ok (X := Y) (Y := X) u) :
    ok (X := Y.push f) (Y := X.push f) (u.map f) := by
  refine ⟨fun i j e => ?_,fun a => ?_⟩
  · simp [h.1 i j e]
  exact (Matrix.map_mul (f := f)).symm.trans
    ((congrArg (fun m => Matrix.map m f) (h.2 a)).trans Matrix.map_mul)

def Part.push (s : Part X Y) (f : K →+* L) : Part (X.push f) (Y.push f) :=
  ⟨_,_,s.inc.push f,s.ret.push f,by rw [← Matrix.map_mul,s.ri]; simp⟩

abbrev extK (L : Type) [Field L] [Algebra K L] (X : Obj K A) := X.push (algebraMap K L)

def changeE (L : Type) [Field L] [Algebra K L] (X : Obj K A) :
    L ⊗[K] X.E ≃ₐ[L] (X.extK L).E := by
  let g : Cent (extended L (ops X.a)) ≃ₐ[L] (X.extK L).E :=
    Subalgebra.equivOfEq _ _ (congrArg Cent (ops_map X.a L))
  apply AlgEquiv.ofRingEquiv (f := (scalarCent L (ops X.a)).toRingEquiv.trans g.toRingEquiv)
  intro a
  apply Subtype.ext
  change a • (1 : X.Mat X).map (algebraMap K L) = algebraMap L (RepMatrix X.d L) a
  rw [Algebra.algebraMap_eq_smul_one]
  simp

lemma changeE_tmul [Algebra K L] (a : L) (x : X.E) :
    (changeE L X (a ⊗ₜ[K] x)).val = a • x.val.map (algebraMap K L) := rfl
end Obj

section
variable {R L : Type} [Ring R] [Algebra K R] [Field L] [Algebra K L]

def redHom [Finite R] : (Resid R →ₐ[K] L) ≃ (R →ₐ[K] L) where
  toFun f := f.comp (Ideal.Quotient.mkₐ K (Ring.jacobson R))
  invFun g := Ideal.Quotient.liftₐ _ g (fun x hx => ((jac_nil hx).map g).eq_zero)
  left_inv f := by
    ext x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  right_inv _ := rfl

lemma numHom [Finite R] [Nontrivial R] [Finite L] (h : LocalEnd R) :
    Nat.card (R →ₐ[K] L) =
      if Module.finrank K (Resid R) ∣ Module.finrank K L then Module.finrank K (Resid R) else 0 := by
  let : Field (Resid R) := h.field.toField
  let : Finite (Resid R) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson R))
  let : Module.Finite K (Resid R) := Module.Finite.of_finite
  let : Module.Finite K L := Module.Finite.of_finite
  rw [← Nat.card_congr (redHom (R := R) (K := K) (L := L))]
  split
  next hd => exact FiniteField.natCard_algHom_of_finrank_dvd hd
  next hd =>
    have : IsEmpty (Resid R →ₐ[K] L) :=
      not_nonempty_iff.mp (mt FiniteField.nonempty_algHom_iff_finrank_dvd.mp hd)
    simp

lemma bad_comm [Finite R] [Nontrivial R] (h : LocalEnd R) (x y : L ⊗[K] R) :
    x*y-y*x ∈ bad K L R := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul,mul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul,mul_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | tmul b s =>
      let : Field (Resid R) := h.field.toField
      have he : r*s-s*r ∈ Ring.jacobson R :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,map_mul,mul_comm,sub_self])
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm b a,← tmul_sub]
      exact bad_tmul he _
end

namespace Obj
variable {L : Type} [Field L] [Algebra K L] {X Y Z : Obj K A}

def NC (X : Obj K A) := ∀ a b : X.E, IsNilpotent (a*b-b*a)
lemma nc [Finite K] (hx : X.Ind) : NC (X.extK L) := by
  let := nontriv hx.1
  intro a b
  obtain ⟨x,rfl⟩ := (changeE L X).surjective a
  obtain ⟨y,rfl⟩ := (changeE L X).surjective b
  rw [← map_mul,← map_mul,← map_sub]
  exact (bad_nil (bad_comm hx.2 x y)).map (changeE L X)

lemma unrepeat (h : X.NC) (s t : Part Y X) (hy : Y.Nonzero) 
    (hts : t.r*s.i=0) : False := by
  let x : X.E := ⟨s.i*t.r,memEnd.mpr (s.inc.mul t.ret)⟩
  let y : X.E := ⟨t.i*s.r,memEnd.mpr (t.inc.mul s.ret)⟩
  have he : (x*y-y*x).val * s.i = s.i := by
    change (s.i*t.r*(t.i*s.r) - t.i*s.r*(s.i*t.r))*s.i = s.i
    simp only [Matrix.sub_mul,Matrix.mul_assoc,s.ri,hts,Matrix.mul_zero,Matrix.mul_one,
      t.ri,sub_zero]
  have he' (k : ℕ) : ((x*y-y*x)^k).val * s.i = s.i := by
    induction k with
    | zero => rw [pow_zero]; exact Matrix.one_mul _
    | succ k ih =>
      rw [pow_succ,Subalgebra.coe_mul,Matrix.mul_assoc,he,ih]
  obtain ⟨k,hk⟩ := h x y
  have hi := he' k
  rw [hk,Subalgebra.coe_zero,Matrix.zero_mul] at hi
  have hh := s.ri
  rw [← hi,Matrix.mul_zero] at hh
  let := nontriv hy
  exact zero_ne_one (α := Y.E) (Subtype.ext hh)

lemma Pieces.sep (U : Pieces X) (h : X.NC) (i j : U.I) (e : Iso (U.y i) (U.y j)) :
    i = j := by
  by_contra hij
  apply unrepeat h (U.s i) ((U.s j).trans e.choose) (U.ind i).1
  dsimp only [Part.trans]; rw [Matrix.mul_assoc,U.diff _ _ (Ne.symm hij),Matrix.mul_zero]
end Obj

namespace Obj
variable {X Y Z : Obj K A}

abbrev Char (X : Obj K A) := X.E →ₐ[K] K
abbrev Part.up (s : Part Y X) (x : Y.E) : X.E :=
  ⟨s.i*x.val*s.r,memEnd.mpr ((s.inc.mul (okE x)).mul s.ret)⟩
abbrev Part.down (s : Part Y X) (x : X.E) : Y.E :=
  ⟨s.r*x.val*s.i,memEnd.mpr ((s.ret.mul (okE x)).mul s.inc)⟩
abbrev Part.p (s : Part Y X) : X.E := ⟨s.i*s.r,memEnd.mpr (s.inc.mul s.ret)⟩

lemma Part.up_mul (s : Part Y X) (x y : Y.E) : s.up (x*y) = s.up x * s.up y := by
  apply Subtype.ext
  change s.i*(x.val*y.val)*s.r = s.i*x.val*s.r*(s.i*y.val*s.r)
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc s.r s.i,s.ri,Matrix.one_mul]

lemma Part.up_down (s : Part Y X) (x : X.E) : s.up (s.down x) = s.p * x * s.p := by
  apply Subtype.ext
  change s.i*(s.r*x.val*s.i)*s.r = s.i*s.r*x.val*(s.i*s.r)
  simp only [Matrix.mul_assoc]

lemma Part.down_p (s : Part Y X) : s.down s.p = 1 := by
  apply Subtype.ext
  change s.r*(s.i*s.r)*s.i = 1
  rw [← Matrix.mul_assoc,s.ri,Matrix.one_mul,s.ri]

def Part.restrict (s : Part Y X) (f : X.Char) (h : f s.p = 1) : Y.Char where
  toFun x := f (s.up x)
  map_mul' x y := by rw [s.up_mul,map_mul]
  map_add' x y := by
    rw [← map_add]
    apply congrArg f; apply Subtype.ext
    change s.i*(x.val+y.val)*s.r = s.i*x.val*s.r+s.i*y.val*s.r
    rw [Matrix.mul_add,Matrix.add_mul]
  map_zero' := by
    rw [show s.up 0 = 0 from Subtype.ext (by simp),map_zero]
  map_one' := by
    rw [show s.up 1 = s.p from Subtype.ext (by simp),h]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    have he : s.up (a • 1) = a • s.p := by
      apply Subtype.ext
      change s.i * (a • (1 : Y.Mat Y)) * s.r = a • (s.i*s.r)
      rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    rw [he,map_smul,h,Algebra.algebraMap_self_apply,smul_eq_mul,mul_one]

lemma Part.idem (s : Part Y X) : s.p*s.p=s.p := by
  apply Subtype.ext
  change s.i*s.r*(s.i*s.r)=_
  rw [Matrix.mul_assoc,← Matrix.mul_assoc s.r,s.ri,Matrix.one_mul]

lemma Pieces.p_sum (U : Pieces X) : ∑ i, (U.s i).p = 1 := by
  apply Subtype.ext
  rw [show (∑ i, (U.s i).p).val = ∑ i, (U.s i).p.val from map_sum X.E.val _ _]
  exact U.total

lemma Pieces.mark (U : Pieces X) (f : X.Char) : ∃! i, f (U.s i).p = 1 := by
  have ha : ∃ i, f (U.s i).p ≠ 0 := by
    by_contra! h
    have hh := congrArg f U.p_sum
    rw [map_sum,map_one,Finset.sum_eq_zero (fun i _ => h i)] at hh
    exact zero_ne_one hh
  obtain ⟨i,hi⟩ := ha
  have hh : f (U.s i).p = 1 := by
    apply mul_left_cancel₀ hi
    rw [← map_mul,Part.idem,mul_one]
  refine ⟨i,hh,fun j hj => ?_⟩
  by_contra hji
  have hz : (U.s j).p*(U.s i).p=0 := by
    apply Subtype.ext
    change (U.s j).i*(U.s j).r*((U.s i).i*(U.s i).r) = 0
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (U.s j).r,U.diff _ _ hji,Matrix.zero_mul,Matrix.mul_zero]
  have he := congrArg f hz
  rw [map_mul,hh,hj,one_mul,map_zero] at he
  exact one_ne_zero he

lemma Part.determine [Finite K] (s : Part Y X) (hy : Y.Ind)
    (f g : X.Char) (hf : f s.p = 1) (hg : g s.p = 1) : f=g := by
  ext x
  have he := DFunLike.congr_fun (hy.2.unique (s.restrict f hf) (s.restrict g hg)) (s.down x)
  change f (s.up (s.down x)) = g (s.up (s.down x)) at he
  simpa only [s.up_down,map_mul,hf,hg,one_mul,mul_one] using he

end Obj

namespace Obj
variable {X Y Z : Obj K A} [Finite K]

lemma char_zero {u : X.Mat Y} {v : Y.Mat X} (hu : ok (X := Y) (Y := X) u)
    (hv : ok (X := X) (Y := Y) v) (hx : X.Ind) (hy : Y.Ind)
    (hne : ¬Iso X Y) (f : X.Char) : f ⟨u*v,memEnd.mpr (hu.mul hv)⟩ = 0 := by
  let := nontriv hx.1
  exact ((hx.2.nil (hx.2.zero_iff.mp (off hu hv hx hy hne))).map f).eq_zero

def Pieces.prolong (U : Pieces X) (h : X.NC) (i : U.I) (f : (U.y i).Char) : X.Char where
  toFun x := f ((U.s i).down x)
  map_one' := by
    have he : (U.s i).down 1 = 1 :=
      Subtype.ext (by simp [Part.ri])
    rw [he,map_one]
  map_zero' := by
    have he : (U.s i).down 0 = 0 := Subtype.ext (by simp)
    rw [he,map_zero]
  map_add' x y := by
    rw [← map_add]
    apply congrArg f; apply Subtype.ext
    change (U.s i).r*(x.val+y.val)*(U.s i).i = (U.s i).r*x.val*(U.s i).i+(U.s i).r*y.val*(U.s i).i
    rw [Matrix.mul_add,Matrix.add_mul]
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    have he : (U.s i).down (a • 1) = a • 1 := by
      apply Subtype.ext
      change (U.s i).r * (a • (1 : X.Mat X)) * (U.s i).i = a • (1 : (U.y i).Mat (U.y i))
      rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Part.ri]
    rw [he,map_smul,map_one,Algebra.algebraMap_self_apply,smul_eq_mul,mul_one]
  map_mul' x y := by
    let w (j : U.I) : (U.y i).E :=
      ⟨_,memEnd.mpr ((((U.s i).ret.mul (okE x)).mul (U.s j).inc).mul
        (((U.s j).ret.mul (okE y)).mul (U.s i).inc))⟩
    have he : (U.s i).down (x*y) = ∑ j, w j := by
      apply Subtype.ext
      rw [show (∑ j, w j).val = ∑ j, (w j).val from map_sum (U.y i).E.val w _]
      change (U.s i).r * (x.val*y.val) * (U.s i).i = ∑ j, (U.s i).r * x.val * (U.s j).i *
        ((U.s j).r * y.val * (U.s i).i)
      simp only [Matrix.mul_assoc]
      simp_rw [← Matrix.mul_assoc (U.s _).i (U.s _).r,← Matrix.mul_sum,← Matrix.sum_mul,U.total,
        Matrix.one_mul]
    rw [he,map_sum,Finset.sum_eq_single i]
    · exact map_mul f ((U.s i).down x) ((U.s i).down y)
    · intro j _ hj
      exact char_zero (((U.s i).ret.mul (okE x)).mul (U.s j).inc) (((U.s j).ret.mul (okE y)).mul (U.s i).inc) (U.ind i) (U.ind j) (fun he => hj (U.sep h i j he).symm) f
    simp

def Pieces.absEquiv (U : Pieces X) (h : X.NC) :
    {i // Nonempty (Char (U.y i))} ≃ X.Char := by
  let g : {i // Nonempty (Char (U.y i))} → X.Char := fun i => U.prolong h i.val i.property.some
  have hm (i) : g i (U.s i.val).p = 1 := by
    change i.property.some ((U.s i.val).down (U.s i.val).p) = _
    rw [Part.down_p,map_one]
  apply Equiv.ofBijective g
  constructor
  · intro i j hij
    apply Subtype.ext
    exact (U.mark (g i)).unique (hm i) (by rw [hij]; exact hm j)
  intro f
  obtain ⟨i,hi,_⟩ := U.mark f
  let j : {i // Nonempty (Char (U.y i))} := ⟨i,⟨(U.s i).restrict f hi⟩⟩
  exact ⟨j,(U.s i).determine (U.ind i) _ _ (hm j) hi⟩
end Obj

namespace Obj
variable {X Y : Obj K A} {L : Type} [Field L] [Algebra K L]

def Abs (X : Obj K A) := X.Ind ∧ Nonempty X.Char

lemma abs_iff [Finite K] (X : Obj K A) :
    IsAbsolutelyIndecomposable X.a ↔ X.Abs := by
  rw [absolute,Abs,Ind,and_comm (a := X.Nonzero)]
  change X.Nonzero ∧ LocalEnd X.E ∧ rdeg X.a = 1 ↔
    (LocalEnd X.E ∧ X.Nonzero) ∧ Nonempty X.Char
  suffices ∀ h : X.Ind, rdeg X.a = 1 ↔ Nonempty X.Char by
    constructor
    · exact fun ⟨hn,hi,he⟩ => ⟨⟨hi,hn⟩,(this ⟨hn,hi⟩).mp he⟩
    exact fun ⟨⟨hi,hn⟩,he⟩ => ⟨hn,hi,(this ⟨hn,hi⟩).mpr he⟩
  intro h
  let := nontriv h.1
  let : Field (Resid X.E) := h.2.field.toField
  let : Finite (Resid X.E) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson X.E))
  let : Module.Finite K (Resid X.E) := Module.Finite.of_finite
  rw [← (redHom (R := X.E) (L := K) (K := K)).nonempty_congr,
    FiniteField.nonempty_algHom_iff_finrank_dvd,Module.finrank_self,Nat.dvd_one]
  rfl

def charEquiv (X : Obj K A) (L : Type) [Field L] [Algebra K L] :
    (X.extK L).Char ≃ (X.E →ₐ[K] L) :=
  Equiv.trans
    { toFun f := f.comp (X.changeE L).toAlgHom
      invFun f := f.comp (X.changeE L).symm.toAlgHom
      left_inv f := by ext x; simp
      right_inv f := by ext x; simp }
    (AlgHom.liftEquiv K L X.E L).symm

lemma abs_card [Finite K] [Finite L] (hx : X.Ind) (U : (X.extK L).Pieces) :
    Nat.card {i // Nonempty (Char (U.y i))} =
      if rdeg X.a ∣ Module.finrank K L then rdeg X.a else 0 := by
  let := nontriv hx.1
  rw [Nat.card_congr ((U.absEquiv (nc hx)).trans (charEquiv X L))]
  exact numHom hx.2

lemma Iso.char (h : Iso X Y) (f : Y.Char) : Nonempty X.Char := by
  obtain ⟨s,hs⟩ := h
  have he : s.p = 1 := Subtype.ext hs
  exact ⟨s.restrict f (by rw [he,map_one])⟩

lemma Ind.factor_sum [Finite K] (h : X.Ind) (s : Part X Y)
    {J : Type} [Fintype J] {F : J → Obj K A}
    (t : ∀ j, Part (F j) Y) (he : ∑ j, (t j).i * (t j).r = 1) :
    ∃ j, Nonempty (Part X (F j)) := by
  by_contra hn
  have hn := not_exists.mp hn
  let := nontriv h.1
  have hi : (∑ j, (s.r * (t j).i) * ((t j).r * s.i)) = 1 := by
    simp only [Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (t _).i (t _).r]
    rw [← Matrix.mul_sum,← Matrix.sum_mul,he,Matrix.one_mul,s.ri]
  let g (j : J) := (s.ret.mul (t j).inc).mul ((t j).ret.mul s.inc)
  have hz := bar_sum g
  have h0 (j : J) : bar X _ (g j) = 0 :=
    not_ne_iff.mp fun hh => hn j ⟨(factor (s.ret.mul (t j).inc) ((t j).ret.mul s.inc) h hh).some⟩
  rw [Finset.sum_eq_zero (fun j _ => h0 j)] at hz
  have h0 : red X.E 1 = 0 := (bar_eq (hx := ok_one X) (hy := ok.sum g) hi.symm).trans hz
  exact h.2.zero_iff.mp h0 isUnit_one

lemma Ind.summand [Finite K] (h : X.Ind) (s : Part X Y) (U : Pieces Y) :
    ∃ j, Iso X (U.y j) := by
  obtain ⟨j,⟨t⟩⟩ := h.factor_sum s U.s U.total
  exact ⟨j,t,t.full h.1 (U.ind j)⟩

end Obj

namespace Obj
variable {L : Type} [Field L] [Algebra K L] {X Y : Obj K A}

lemma unpack (b : L →ₗ[K] K) {x : Rect X.d Y.d L}
    (hx : ok (Y := X.extK L) (X := Y.extK L) x) :
    ok (X := Y) (Y := X) (x.map b) := by
  refine ⟨fun i j h => by simp [hx.1 i j h],fun a => ?_⟩
  have h₁ (u : L) (k : K) : b (u*algebraMap K L k) = b u * k := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have h₂ (u : L) (k : K) : b (algebraMap K L k*u) = k*b u := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  ext i j
  have he := congrArg (fun v => b (v i j)) (hx.2 a)
  change b ((x*(Y.a a).map (algebraMap K L)) i j) =
    b (((X.a a).map (algebraMap K L)*x) i j) at he
  simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,h₁,h₂] using he

lemma expandK {J : Type} [Fintype J] (b : Module.Basis J K L) (x : Rect d c L) :
    ∑ j, b j • (x.map (b.coord j)).map (algebraMap K L) = x := by
  ext i k
  simpa only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,Module.Basis.coord_apply,
    smul_eq_mul,mul_comm,Algebra.smul_def] using b.sum_repr (x i k)

lemma shared [Finite K] [Finite L] {W : Obj L A} (hw : W.Nonzero) (hx : X.Ind)
    (s : Part W (X.extK L)) (t : Part W (Y.extK L)) : Nonempty (Part X Y) := by
  let := nontriv hx.1
  let : Module.Finite K L := Module.Finite.of_finite
  let b := Module.finBasis K L
  let u := s.i * t.r
  let v := t.i * s.r
  let g (i j : Fin (Module.finrank K L)) : X.E :=
    ⟨_,memEnd.mpr ((unpack (b.coord i) (s.inc.mul t.ret)).mul
      (unpack (b.coord j) (t.inc.mul s.ret)))⟩
  by_contra h
  have hg (i j) : g i j ∈ Ring.jacobson X.E := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact not_ne_iff.mp fun hh => h (factor (unpack (b.coord i) (s.inc.mul t.ret))
      (unpack (b.coord j) (t.inc.mul s.ret)) hx hh)
  let p := ∑ i, ∑ j, (b i*b j) ⊗ₜ[K] g i j
  have hp : p ∈ bad K L X.E :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => bad_tmul (hg i j) _
  have he : changeE L X p = s.p := by
    apply Subtype.ext
    change (X.extK L).E.val (changeE L X p) = s.i*s.r
    have huv : u*v=s.i*s.r := by
      unfold u v
      rw [Matrix.mul_assoc,← Matrix.mul_assoc t.r,t.ri,Matrix.one_mul]
    rw [← huv,← expandK b u,← expandK b v]
    simp only [Matrix.sum_mul]
    simp only [p,map_sum,Subalgebra.val_apply,changeE_tmul,Matrix.mul_sum,Matrix.smul_mul]
    simp only [
      Matrix.mul_smul,smul_smul,g,Matrix.map_mul,u,v]
  obtain ⟨k,hk⟩ := (bad_nil hp).map (changeE L X)
  rw [he] at hk
  have hz : s.p = 0 := by
    have hi : IsIdempotentElem s.p := s.idem
    rw [← hi.pow_succ_eq k,pow_succ,hk,zero_mul]
  let := nontriv hw
  have hh := s.down_p
  rw [hz] at hh
  exact zero_ne_one (α := W.E) ((show s.down 0 = 0 from Subtype.ext (by simp)).symm.trans hh)
end Obj

section
variable {L : Type} [Field L] [Algebra K L] {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma graded_mix (u : I → Rect d c K) (h : ∀ i, graded (u i)) (a : I → L) :
    graded (∑ i, a i • (u i).map (algebraMap K L)) := by
  intro x y hxy
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [h i x y hxy]

def Chart.rotate (C : Chart K d (fun _ : I => c)) (B D : Matrix I I L) (h : B*D=1) :
    Chart L d (fun _ : I => c) where
  u i := ∑ j, B j i • (C.u j).map (algebraMap K L)
  v i := ∑ j, D i j • (C.v j).map (algebraMap K L)
  gu i := graded_mix C.u C.gu _
  gv i := graded_mix C.v C.gv _
  vu i := by
    have he : (∑ j, D i j * B j i) = 1 := by
      rw [← Matrix.mul_apply,mul_eq_one_comm.mp h,Matrix.one_apply_eq]
    simp only [Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.smul_mul]
    simp only [Matrix.mul_smul,smul_smul]
    refine Eq.trans ?_ (show (∑ j, (D i j * B j i) • (1 : RepMatrix c L)) = 1 by
      rw [← Finset.sum_smul,he,one_smul])
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [← Matrix.map_mul,C.vu]; simp
    · intro k _ hk; rw [← Matrix.map_mul,C.cross _ _ hk.symm]; simp
    simp
  cross i j hij := by
    have he : (∑ k, D i k * B k j) = 0 := by
      rw [← Matrix.mul_apply,mul_eq_one_comm.mp h,Matrix.one_apply_ne hij]
    simp only [Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.smul_mul]
    simp only [Matrix.mul_smul,smul_smul]
    refine Eq.trans ?_ (show (∑ k, (D i k * B k j) • (1 : RepMatrix c L)) = 0 by
      rw [← Finset.sum_smul,he,zero_smul])
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [← Matrix.map_mul,C.vu]; simp
    · intro t _ ht; rw [← Matrix.map_mul,C.cross _ _ ht.symm]; simp
    simp
  sum := by
    have ht := congrArg (algebraMap K L).mapMatrix C.sum
    rw [map_sum,map_one] at ht
    refine Eq.trans ?_ ht
    simp only [Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.smul_mul]
    simp only [Matrix.mul_smul,smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,← Matrix.mul_apply,h,Matrix.one_apply]
    simp [ite_smul]

end

section
variable {L : Type} [Field L] [Algebra K L] [Finite K] [Finite L] [Module.Finite K L]
open scoped Classical
abbrev GalI (K L : Type) [Field K] [Field L] [Algebra K L] := L ≃ₐ[K] L

lemma galChart (K : Type) [Field K] [Finite K] [Algebra K L] [Module.Finite K L]
    (d : Dimensions n) : ∃ (c : Dimensions n) (C : Chart L c (fun _ : GalI K L => d)),
      ∀ σ : GalI K L, (C.u 1).map σ.toRingEquiv.toRingHom = C.u σ ∧
        (C.v 1).map σ.toRingEquiv.toRingHom = C.v σ := by
  let I := GalI K L
  let h : Fintype.card I = Module.finrank K L :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)
  let b : Module.Basis (GalI K L) K L := (Module.finBasis K L).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin,h]))
  let c := Fintype.card I • d
  let C : Chart K c (fun _ : GalI K L => d) :=
    (chart K (by intro i; simp [c,I])).some
  let B : Matrix I I L := Matrix.of fun i σ => σ (b i)
  let D : Matrix I I L := Matrix.of fun σ i => σ (b.traceDual i)
  have he : B * D = 1 := by
    ext i j
    have ht := trace_eq_sum_automorphisms (K := K) (b i*b.traceDual j)
    rw [Module.Basis.trace_mul_traceDual] at ht
    simp only [map_mul] at ht
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine ht.symm.trans ?_
    split <;> simp
  refine ⟨c,C.rotate B D he,fun σ => ?_⟩
  have ho (x : L) : (1 : GalI K L) x = x := rfl
  constructor
  · ext i j
    simp [Chart.rotate,B,Matrix.sum_apply,Matrix.smul_apply,ho]
  ext i j
  simp [Chart.rotate,D,Matrix.sum_apply,Matrix.smul_apply,ho]

end

namespace Obj
variable {L : Type} [Field L] [Algebra K L]

omit [Algebra K L] in
lemma nil_pull (f : K →+* L) (M : Arrow A → RepMatrix d K)
    (h : IsNilpotentRepresentation (fun a => (M a).map f)) :
    IsNilpotentRepresentation M := by
  intro k hk w
  obtain ⟨m,hm⟩ := h k hk w
  refine ⟨m,?_⟩
  have hh : f.mapMatrix ((List.ofFn (fun j => M (w j))).prod ^ m) = 0 := by
    rw [map_pow,map_list_prod,List.map_ofFn]
    exact hm
  ext i j
  apply f.injective
  rw [Matrix.zero_apply,map_zero]
  exact congrArg (fun x : RepMatrix d L => x i j) hh

open scoped Classical in
lemma restrictExists [Finite K] [Finite L] [Module.Finite K L] (Y : Obj L A) :
    ∃ (X : Obj K A) (s : ∀ σ : GalI K L,
      Part (Y.push σ.toRingEquiv.toRingHom) (X.extK L)),
      (∑ σ, (s σ).i * (s σ).r) = 1 ∧ ∀ σ τ, σ ≠ τ → (s σ).r * (s τ).i = 0 := by
  obtain ⟨c,C,hC⟩ := galChart (L := L) K Y.d
  let Z (σ : GalI K L) := Y.push σ.toRingEquiv.toRingHom
  let M (a : Arrow A) := (C.u 1 * Y.a a * C.v 1).map (Algebra.trace K L)
  let N (a : Arrow A) (σ : GalI K L) := (Z σ).a a
  have he (a : Arrow A) : (M a).map (algebraMap K L) = C.diagFun (N a) := by
    ext i j
    rw [Chart.diagFun,Matrix.sum_apply]
    change algebraMap K L (Algebra.trace K L ((C.u 1 * Y.a a * C.v 1) i j)) = _
    rw [trace_eq_sum_automorphisms]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((C.u 1 * Y.a a * C.v 1).map σ.toRingEquiv.toRingHom) i j = _
    rw [Matrix.map_mul,Matrix.map_mul,(hC σ).1,(hC σ).2]
  have hr : IsRepresentation M := by
    intro a i j h
    change Algebra.trace K L ((C.u 1 * Y.a a * C.v 1) i j) = 0
    exact (congrArg (Algebra.trace K L) (supported Y.rep (C.gu 1) (C.gv 1) a i j h)).trans (map_zero _)
  have hn : IsNilpotentRepresentation M := by
    apply nil_pull (algebraMap K L)
    simp_rw [he]
    exact C.diag_nil N fun σ => (Z σ).nil
  let X : Obj K A := ⟨c,M,hr,hn⟩
  have hx (a : Arrow A) : (X.extK L).a a = C.diagFun (N a) := he _
  let s (σ : GalI K L) : Part (Z σ) (X.extK L) :=
    ⟨C.u σ,C.v σ,⟨C.gu σ,fun a => by rw [hx]; exact (C.diag_right (N a) σ).symm⟩,
      ⟨C.gv σ,fun a => by rw [hx]; exact C.diag_left (N a) σ⟩,C.vu σ⟩
  exact ⟨X,s,C.sum,C.cross⟩
end Obj

namespace Obj
variable {L : Type} [Field L] [Algebra K L]

abbrev twist (Y : Obj L A) (σ : GalI K L) := Y.push σ.toRingEquiv.toRingHom

def pullTwist (Y : Obj L A) (σ : GalI K L) :
    (Y.twist σ).E →+* Y.E :=
  let f := σ.symm.toRingEquiv.toRingHom
  ((f.mapMatrix.comp (Y.twist σ).E.val.toRingHom)).codRestrict Y.E.toSubring
    (fun x => by
      apply memEnd.mpr
      have h := (okE x).push f
      refine ⟨h.1,fun a => ?_⟩
      have he : ((Y.twist σ).a a).map f = Y.a a := by
        ext i j
        exact σ.symm_apply_apply _
      exact (congrArg (x.val.map f * ·) he.symm).trans
        ((h.2 a).trans (congrArg (· * x.val.map f) he)))

lemma Abs.twist {Y : Obj L A} (h : Y.Abs) (σ : GalI K L) : (Y.twist σ).Abs := by
  let g := pullTwist Y σ
  have hi : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    ext i j
    exact σ.symm.injective (congrArg (fun t : Y.E => t.val i j) e)
  refine ⟨⟨h.1.1,h.1.2.pull g hi⟩,?_⟩
  let f := h.2.some
  let l := σ.toRingEquiv.toRingHom.comp (f.toRingHom.comp g)
  refine ⟨{ l with commutes' := ?_ }⟩
  intro a
  have he : g (algebraMap L _ a) = algebraMap L Y.E (σ.symm a) := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    change (a • (1 : RepMatrix Y.d L)).map σ.symm.toRingEquiv.toRingHom =
      σ.symm a • (1 : RepMatrix Y.d L)
    ext i j
    simp [Matrix.one_apply,apply_ite σ.symm]
  change σ (f (g (algebraMap L _ a))) = _
  rw [he,AlgHom.commutes,Algebra.algebraMap_self_apply,AlgEquiv.apply_symm_apply]
  rfl

lemma induced [Finite K] [Finite L] (Y : Obj L A) (hy : Y.Abs) :
    ∃ (X : Obj K A) (U : (X.extK L).Pieces),
      Nonempty (Part Y (X.extK L)) ∧ (∀ i, Abs (U.y i)) ∧ (∀ i, (U.y i).d = Y.d) := by
  let : Module.Finite K L := Module.Finite.of_finite
  obtain ⟨X,s,h,diff⟩ := restrictExists (K := K) Y
  let U : (X.extK L).Pieces :=
    ⟨GalI K L,fun σ => Y.twist σ,s,fun σ => (hy.twist σ).1,h,diff⟩
  have h1 : Y.twist (1 : GalI K L) = Y := by cases Y; rfl
  exact ⟨X,U,by rw [← h1]; exact ⟨s 1⟩,fun σ => hy.twist σ,fun _ => rfl⟩
end Obj

namespace Obj
variable {L : Type} [Field L] [Algebra K L] [Finite K] [Finite L]
    {X : Obj K A} {Y : Obj L A}

lemma source (hy : Y.Abs) : ∃ Z : Obj K A, Z.Ind ∧ Nonempty (Part Y (Z.extK L)) := by
  obtain ⟨W,_,⟨s⟩,_⟩ := induced (K := K) Y hy
  let U := (pieces W).some
  let t (i : U.I) := (U.s i).push (algebraMap K L)
  have he : (∑ i, (t i).i * (t i).r) = 1 := by
    have h := congrArg (algebraMap K L).mapMatrix U.total
    rw [map_sum,map_one] at h
    simpa only [t,Part.push,RingHom.mapMatrix_apply,← Matrix.map_mul] using h
  obtain ⟨i,hi⟩ := hy.1.factor_sum s t he
  exact ⟨U.y i,U.ind i,hi⟩

lemma orbit (hy : Y.Abs) (hx : X.Ind) (s : Part Y (X.extK L))
    (U : (X.extK L).Pieces) (i : U.I) :
    (U.y i).Abs ∧ (U.y i).d = Y.d := by
  obtain ⟨W,V,⟨t⟩,hv,hd⟩ := induced (K := K) Y hy
  let r := (shared hy.1.1 hx s t).some
  obtain ⟨j,hj⟩ := (U.ind i).summand ((r.push (algebraMap K L)).trans (U.s i)) V
  exact ⟨⟨U.ind i,hj.char (hv j).2.some⟩,hj.dim.trans (hd j)⟩

lemma rdeg_pos (hx : X.Ind) : 0 < rdeg X.a := by
  let := nontriv hx.1
  let : Field (Resid X.E) := hx.2.field.toField
  let : Finite (Resid X.E) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson X.E))
  let : Module.Finite K (Resid X.E) := Module.Finite.of_finite
  exact Module.finrank_pos

end Obj

namespace Obj
variable {L : Type} [Field L] [Algebra K L] {X : Obj K A} {Y : Obj L A}

lemma Pieces.dim (U : Pieces X) : X.d = ∑ i, (U.y i).d := by
  let V : Blocks X U.y (fun _ => 1) :=
    { s := fun i _ => U.s i
      total := by simpa using U.total
      diff := fun i j k l h => by
        apply U.diff
        rintro rfl
        exact h.elim (fun e => e rfl) (fun e => e (heq_of_eq (Subsingleton.elim _ _))) }
  simpa [dimB] using V.dim

variable [Finite K] [Finite L]

lemma lift_dim (hx : X.Ind) (hy : Y.Abs) (s : Part Y (X.extK L)) :
    rdeg X.a ∣ Module.finrank K L ∧ X.d = rdeg X.a • Y.d := by
  let U := (pieces (X.extK L)).some
  have ho := orbit hy hx s U
  let e : {i // Nonempty (Char (U.y i))} ≃ U.I :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i,(ho i).1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := abs_card hx U
  rw [Nat.card_congr e,Nat.card_eq_fintype_card] at hc
  obtain ⟨j,_⟩ := hy.1.summand s U
  let : Nonempty U.I := ⟨j⟩
  split at hc
  next hd =>
    refine ⟨hd,U.dim.trans ?_⟩
    simp_rw [fun i => (ho i).2,Finset.sum_const,Finset.card_univ,hc]
  exact False.elim ((Fintype.card_pos (α := U.I)).ne' hc)

lemma lift_count (hx : X.Ind) (U : (X.extK L).Pieces) (d : Dimensions n) :
    Nat.card {i // (U.y i).d = d ∧ (U.y i).Abs} =
      if rdeg X.a ∣ Module.finrank K L ∧ X.d = rdeg X.a • d then rdeg X.a else 0 := by
  split
  next h =>
    have he (i : U.I) : (U.y i).d = d ∧ (U.y i).Abs ↔ Nonempty (Char (U.y i)) := by
      refine ⟨fun hh => hh.2.2,fun hc => ?_⟩
      have ha : (U.y i).Abs := ⟨U.ind i,hc⟩
      have hh := (lift_dim hx ha (U.s i)).2.symm.trans h.2
      refine ⟨?_,ha⟩
      funext j
      have hj := congrFun hh j
      simp only [Pi.smul_apply,smul_eq_mul] at hj
      exact Nat.eq_of_mul_eq_mul_left (rdeg_pos hx) hj
    rw [Nat.card_congr (Equiv.subtypeEquivRight he),abs_card hx U,if_pos h.1]
  next h =>
    have : IsEmpty {i // (U.y i).d = d ∧ (U.y i).Abs} := by
      refine ⟨fun i => h ?_⟩
      have hh := lift_dim hx i.property.2 (U.s i.val)
      rwa [i.property.1] at hh
    simp
end Obj

lemma inv_graded [Finite K] (g : (RepMatrix d K)ˣ) (h : graded g.val) :
    graded (↑g⁻¹ : RepMatrix d K) := by
  obtain ⟨m,hm,hg⟩ := pow_idem g
  have he : g^m = 1 := mul_left_cancel (show g^m*g^m = g^m*1 by rw [hg.eq,mul_one])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh : g⁻¹ = g^k := by rw [pow_succ] at he; exact inv_eq_of_mul_eq_one_left he
  rw [hh,Units.val_pow_eq_pow_val]
  clear he hh hm hg
  induction k with
  | zero =>
    rw [pow_zero]
    exact fun i j e => Matrix.one_apply_ne (fun he => e (congrArg Sigma.fst he))
  | succ k ih => rw [pow_succ]; exact ih.mul h

abbrev AbsRep {n : ℕ} (A : Fin n → Fin n → ℕ) (d : Dimensions n) (K : Type) [Field K] :=
  NilpotentIndecomposableRep A d K

abbrev ofAbs (M : AbsRep A d K) : Obj K A :=
  ⟨d,M.val,M.property.1,M.property.2.1⟩

lemma iso_form [Finite K] {M N : AbsRep A d K} :
    AreIsomorphic M N ↔ Obj.Iso (ofAbs M) (ofAbs N) := by
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨⟨g.val,g.inv,⟨hg,h⟩,⟨inv_graded g hg,fun a => ?_⟩,g.inv_val⟩,g.val_inv⟩
    change g.inv*N.val a = M.val a*g.inv
    apply g.isUnit.mul_right_inj.mp
    rw [← mul_assoc,g.val_inv,one_mul,← mul_assoc,h,mul_assoc,g.val_inv,mul_one]
  rintro ⟨s,hs⟩
  exact ⟨⟨s.i,s.r,hs,s.ri⟩,s.inc⟩

def absCount (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  Nat.card (Quot (fun M N : AbsRep A d K => AreIsomorphic M N))

lemma count_reps [Finite K] {B : Type} (Y : B → Obj K A)
    (hy : ∀ i, (Y i).d=d ∧ (Y i).Abs) (sep : ∀ i j, Obj.Iso (Y i) (Y j) → i=j)
    (cover : ∀ X : Obj K A, X.d=d → X.Abs → ∃ i, Obj.Iso X (Y i)) :
    absCount K A d = Nat.card B := by
  have hc (M : AbsRep A d K) := cover (ofAbs M) rfl ((Obj.abs_iff _).mp M.property.2.2)
  choose f hf using hc
  let P := fun M N : AbsRep A d K => AreIsomorphic M N
  let g : Quot P → B := Quot.lift f (fun a b h => sep _ _
    ((hf a).symm.trans ((iso_form.mp h).trans (hf b))))
  apply Nat.card_congr
  apply Equiv.ofBijective g
  constructor
  · intro a b
    induction a using Quot.inductionOn with
    | _ a =>
      induction b using Quot.inductionOn with
      | _ b =>
        intro h
        change f a=f b at h
        have ha := hf a
        rw [h] at ha
        exact Quot.sound (iso_form.mpr (ha.trans (hf b).symm))
  intro i
  suffices ∃ M : AbsRep A d K, Obj.Iso (ofAbs M) (Y i) by
    obtain ⟨M,hM⟩ := this
    exact ⟨Quot.mk P M,sep (f M) i ((hf M).symm.trans hM)⟩
  obtain ⟨hi,ha⟩ := hy i
  generalize Y i = Z at *
  obtain ⟨c,M,h1,h2⟩ := Z
  obtain rfl : c = d := hi
  exact ⟨⟨M,h1,h2,(Obj.abs_iff _).mpr ha⟩,Obj.Iso.refl _⟩

namespace Obj
variable {L : Type} [Field L] [Algebra K L] [Finite K] [Finite L]
    {I : Type} [Fintype I] {F : I → Obj K A}

lemma descend (T : Types F) (H : Cover F c) (hd : Module.finrank K L • d ≤ c) :
    absCount L A d = ∑ i, if rdeg (F i).a ∣ Module.finrank K L ∧
        (F i).d = rdeg (F i).a • d then rdeg (F i).a else 0 := by
  classical
  let U i := (pieces ((F i).extK L)).some
  let B (i : I) := {j // ((U i).y j).d = d ∧ ((U i).y j).Abs}
  let Y (z : Σ i, B i) := (U z.1).y z.2.val
  have sep (x y : Σ i, B i) (h : Iso (Y x) (Y y)) : x = y := by
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := y
    let s := (shared j.property.2.1.1 (T.ind i) ((U i).s j.val)
      (((U k).s l.val).trans h.choose)).some
    have he := T.sep i k ⟨s,s.full (T.ind i).1 (T.ind k)⟩
    subst k
    exact congrArg (Sigma.mk i) (Subtype.ext ((U i).sep (nc (T.ind i)) _ _ h))
  have cov (X : Obj L A) (hx : X.d=d) (ha : X.Abs) : ∃ z, Iso X (Y z) := by
    obtain ⟨Z,hz,⟨s⟩⟩ := source (K := K) ha
    obtain ⟨hr,he⟩ := lift_dim hz ha s
    let : Module.Finite K L := Module.Finite.of_finite
    have hle : Z.d ≤ c := by
      rw [he,hx]
      refine le_trans ?_ hd
      exact fun j => Nat.mul_le_mul_right (d j) (Nat.le_of_dvd Module.finrank_pos hr)
    obtain ⟨i,hi⟩ := H Z hle hz
    obtain ⟨j,hj⟩ := ha.1.summand ((hi.symm.choose.push (algebraMap K L)).trans s) (U i)
    exact ⟨⟨i,⟨j,hj.dim.symm.trans hx,(U i).ind j,hj.symm.char ha.2.some⟩⟩,hj⟩
  rw [count_reps Y (fun z => z.2.property) sep cov,Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => lift_count (T.ind i) (U i) d
end Obj
open Finset
def wt (p r n : ℕ) : ℚ := ∏ k ∈ range n, (1-(p : ℚ)^(r*(k+1)))⁻¹
variable {q : ℕ}

def falling (q r k : ℕ) := ∏ i ∈ range k, ((q:ℚ)^r - q^i)
def qBin (q r k : ℕ) := falling q r k * wt q 1 k

lemma falling_head (q r k : ℕ) : falling q (r+1) (k+1) =
    ((q:ℚ)^(r+1)-1)*q^k*falling q r k := by
  rw [falling,prod_range_succ',pow_zero]
  simp_rw [pow_succ,← sub_mul,prod_mul_distrib,prod_const,card_range,falling]
  ring

lemma falling_zero (q r k : ℕ) (h : r < k) : falling q r k = 0 :=
  prod_eq_zero (mem_range.mpr h) (sub_self _)

lemma qBin_step (hq : 1 < q) (r k : ℕ) :
    qBin q (r+1) (k+1) = (q:ℚ)^(k+1)*qBin q r (k+1) - q^k*qBin q r k := by
  have hn : 1 - (q:ℚ)^(k+1) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀ (by exact_mod_cast hq) (Nat.succ_ne_zero k)))
  rw [qBin,falling_head,qBin,qBin]
  rw [show falling q r (k+1) = falling q r k * ((q:ℚ)^r-q^k) from prod_range_succ _ _]
  rw [show wt q 1 (k+1) = wt q 1 k * (1-(q:ℚ)^(k+1))⁻¹ by
    simp only [wt,prod_range_succ,one_mul]]
  field_simp
  ring

lemma gaussian (hq : 1 < q) (r : ℕ) (t : ℚ) :
    (∑ k ∈ range (r+1), qBin q r k * t^k) =
    ∏ j ∈ range r, (1-(q:ℚ)^j*t) := by
  induction r generalizing t with
  | zero => simp [qBin,falling,wt]
  | succ r ih =>
    rw [prod_range_succ',pow_zero,one_mul]
    have h (j : ℕ) : 1-(q:ℚ)^(j+1)*t = 1-q^j*(q*t) := by ring
    simp_rw [h]
    rw [← ih (q*t),mul_comm _ (1-t),sub_mul,one_mul,Finset.mul_sum]
    have hs : (∑ k ∈ range (r+1),qBin q r k*(q*t)^k) =
        (∑ k ∈ range (r+1),qBin q r (k+1)*(q*t)^(k+1)) + qBin q r 0*(q*t)^0 := by
      rw [← sum_range_succ' (fun k => qBin q r k*(q*t)^k) (r+1),sum_range_succ _ (r+1)]
      simp [qBin,falling_zero q r (r+1) (Nat.lt_succ_self r)]
    rw [sum_range_succ',hs,add_sub_right_comm,← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [qBin_step hq,mul_pow,mul_pow]
      ring
    simp [qBin,falling,wt]

lemma mobius (hq : 1 < q) (r n : ℕ) (hr : r ≤ n) :
    (∑ k ∈ range (n+1), qBin q r k) = if r = 0 then 1 else 0 := by
  have he := gaussian hq r 1
  simp only [one_pow,mul_one] at he
  rw [← sum_subset (range_mono (Nat.succ_le_succ hr)) (fun j _ hj => by
    rw [qBin,falling_zero _ _ _ (by simp only [mem_range] at hj; omega),zero_mul]),he]
  split
  next h => simp [h]
  next h => exact prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero h)) (by simp)

lemma falling_split (q n e : ℕ) : falling q (e+n) (e+n) =
    falling q (e+n) e * (q:ℚ)^(e*n) * falling q n n := by
  unfold falling
  rw [prod_range_add]
  have h (i) : (q:ℚ)^(e+n)-q^(e+i) = q^e*((q:ℚ)^n-q^i) := by rw [mul_sub,pow_add,pow_add]
  simp_rw [h,prod_mul_distrib,prod_const,card_range,← pow_mul]
  ring

lemma gl_wt (hq : 1 < q) (n : ℕ) :
    (q:ℚ)^(n.choose 2) / falling q n n = (-1:ℚ)^n * wt q 1 n := by
  induction n with
  | zero => simp [falling,wt]
  | succ n ih =>
    rw [falling_head,Nat.choose_succ_succ,Nat.choose_one_right,pow_add,pow_succ (-1:ℚ),
        show wt q 1 (n+1) = wt q 1 n * (1-(q:ℚ)^(n+1))⁻¹ by simp [wt,prod_range_succ,mul_comm]]
    have hp : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [show (-1:ℚ)^n * -1 * (wt q 1 n * (1-(q:ℚ)^(n+1))⁻¹) =
      (-1:ℚ)^n * wt q 1 n * (-1) * (1-(q:ℚ)^(n+1))⁻¹ by ring,← ih]
    rw [show (q:ℚ)^(n+1)-1 = -(1-(q:ℚ)^(n+1)) by ring]
    simp only [div_eq_mul_inv,mul_inv,inv_neg]
    have hx : (q:ℚ)^n * ((q:ℚ)^n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp)
    linear_combination -((q:ℚ)^(n.choose 2) * (1-(q:ℚ)^(n+1))⁻¹ * (falling q n n)⁻¹) * hx

abbrev Frames (K : Type) [Field K] (d c : Dimensions n) :=
  ∀ i, {x : Fin (c i) → Fin (d i) → K // LinearIndependent K x}

def cols (x : Frames K d c) : Rect d c K :=
  blockDiagonal' fun i => (Matrix.of (x i).val)ᵀ

lemma cols_graded (x : Frames K d c) : graded (cols x) := graded_block _

lemma cols_left (x : Frames K d c) :
    ∃ y : Rect c d K, graded y ∧ y * cols x = 1 := by
  have he (i) : ∃ v : Matrix (Fin (c i)) (Fin (d i)) K, v * (Matrix.of (x i).val)ᵀ = 1 := by
    let M := (Matrix.of (x i).val)ᵀ
    obtain ⟨g,hg⟩ := M.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((Matrix.mulVec_injective_iff (M := M)).mpr (x i).property))
    refine ⟨LinearMap.toMatrix' g,?_⟩
    have h := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at h
    rw [show LinearMap.toMatrix' M.mulVecLin = M from LinearMap.toMatrix'_toLin' M] at h
    exact h
  choose v hv using he
  refine ⟨blockDiagonal' v,graded_block _,?_⟩
  rw [cols,← blockDiagonal'_mul,funext hv]
  exact blockDiagonal'_one

lemma complement_dim {u : Rect d c K} {v : Rect c d K} {w : Rect d b K} {r : Rect b d K}
    (hu : graded u) (hv : graded v) (hw : graded w) (hr : graded r)
    (h1 : v*u=1) (h2 : r*w=1) (h3 : u*v+w*r=1) (h4 : v*w=0) (h5 : r*u=0) :
    d = c+b := by
  funext i
  have hx := congrArg (fun x => blockDiag' x i) h3
  simp only [blockDiag'_add,Pi.add_apply,Pi.one_apply,block_mul hu hv,block_mul hw hr,blockDiag'_one] at hx
  let P := fromCols (blockDiag' u i) (blockDiag' w i)
  let Q := fromRows (blockDiag' v i) (blockDiag' r i)
  have hp : P*Q = 1 := (fromCols_mul_fromRows _ _ _ _).trans hx
  have hq : Q*P = 1 := by
    rw [show Q*P = _ from fromRows_mul_fromCols _ _ _ _,← block_mul hv hu,
      ← block_mul hv hw,← block_mul hr hu,← block_mul hr hw,h1,h2,h4,h5]
    simp [fromBlocks_one]
  have a := (rank_mul_le_left P Q).trans (rank_le_card_width _)
  have z := (rank_mul_le_left Q P).trans (rank_le_card_width _)
  rw [hp] at a
  rw [hq] at z
  simp at a z
  exact le_antisymm a z

structure PairCut (u : Rect d c K) (b : Dimensions n) where
  v : Rect c d K
  w : Rect d b K
  r : Rect b d K
  hu : graded u
  hv : graded v
  hw : graded w
  hr : graded r
  vu : v*u=1
  rw1 : r*w=1
  total : u*v+w*r=1
  vw : v*w=0
  ru : r*u=0

lemma complement_of {u : Rect d c K} {v : Rect c d K} (hu : graded u) (hv : graded v)
    (hvu : v*u=1) : Nonempty (PairCut u (d-c)) := by
  have he : IsBlockDiagonal (1-u*v) := by
    intro i j h
    rw [Matrix.sub_apply,one_apply_ne (fun e => h (congrArg Sigma.fst e)),(hu.mul hv) i j h,sub_zero]
  obtain ⟨b,w,r,hw,hr,hwr,hrw⟩ := split_graded he (by
    rw [sub_mul,one_mul,mul_sub,mul_one,Matrix.mul_assoc u v,← Matrix.mul_assoc v,
      hvu,Matrix.one_mul,sub_self,sub_zero])
  have ht : u*v+w*r=1 := by rw [hwr,add_sub_cancel]
  have hvw : v*w=0 := by
    have h : v*(w*r)=0 := by rw [hwr,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hvu,
      Matrix.one_mul,sub_self]
    simpa only [Matrix.mul_assoc,hrw,Matrix.mul_one,Matrix.zero_mul] using congrArg (· * w) h
  have hru : r*u=0 := by
    have h : (w*r)*u=0 := by rw [hwr,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hvu,
      Matrix.mul_one,sub_self]
    simpa only [← Matrix.mul_assoc,hrw,Matrix.one_mul,Matrix.mul_zero] using congrArg (r * ·) h
  have hb : d-c=b := by rw [complement_dim hu hv hw hr hvu hrw ht hvw hru,add_tsub_cancel_left]
  rw [hb]
  exact ⟨⟨v,w,r,hu,hv,hw,hr,hvu,hrw,ht,hvw,hru⟩⟩
lemma complement (x : Frames K d c) : Nonempty (PairCut (cols x) (d-c)) := by
  let u := cols x
  have hu : graded u := cols_graded x
  obtain ⟨v,hv,hvu⟩ := cols_left x
  exact complement_of hu hv hvu
section

variable [Fintype K]

lemma indep_card {V : Type} [AddCommGroup V] [Module K V] [Finite V] (k : ℕ) :
    (Nat.card {x : Fin k → V // LinearIndependent K x} : ℚ) =
      falling (Fintype.card K) (Module.finrank K V) k := by
  by_cases h : k ≤ Module.finrank K V
  · rw [card_linearIndependent h,Nat.cast_prod,falling,← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (Fintype.card_pos) (i.isLt.le.trans h)),
      Nat.cast_pow,Nat.cast_pow]
  have : IsEmpty {x : Fin k → V // LinearIndependent K x} := by
    let : Module.Finite K V := Module.Finite.of_finite
    exact ⟨fun x => h (by simpa using x.property.fintype_card_le_finrank)⟩
  rw [falling_zero _ _ _ (lt_of_not_ge h)]
  simp

lemma frames_card (K : Type) [Field K] [Fintype K] (d c : Dimensions n) :
    (Nat.card (Frames K d c) : ℚ) = ∏ i, falling (Fintype.card K) (d i) (c i) := by
  rw [Frames,Nat.card_pi,Nat.cast_prod]
  exact prod_congr rfl fun i _ => by simp [indep_card]

def gEquiv (K : Type) [Field K] (d : Dimensions n) :
    G K d ≃ ∀ i, (Matrix (Fin (d i)) (Fin (d i)) K)ˣ where
  toFun x i :=
    ⟨blockDiag' x.val.1 i,blockDiag' x.val.2 i,
      by rw [← block_mul x.property.1 x.property.2.1,mul_eq_one_comm.mp x.property.2.2,
        blockDiag'_one]; rfl,
      by rw [← block_mul x.property.2.1 x.property.1,x.property.2.2,blockDiag'_one]; rfl⟩
  invFun g :=
    ⟨(blockDiagonal' fun i => (g i).val,blockDiagonal' fun i => (g i).inv),
      graded_block (fun i => (g i).val),graded_block (fun i => (g i).inv),by
        rw [← blockDiagonal'_mul,funext (fun i => (g i).inv_val)]
        exact blockDiagonal'_one⟩
  left_inv x := Subtype.ext (Prod.ext (block_recover x.property.1) (block_recover x.property.2.1))
  right_inv g := funext fun i => Units.ext (congrFun (blockDiag'_blockDiagonal' (fun i => (g i).val)) i)

def glSize (q : ℕ) (d : Dimensions n) := ∏ i, falling q (d i) (d i)

lemma g_card (K : Type) [Field K] [Fintype K] (d : Dimensions n) :
    (Nat.card (G K d) : ℚ) = glSize (Fintype.card K) d := by
  rw [Nat.card_congr (gEquiv K d),Nat.card_pi,Nat.cast_prod,glSize]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.card_congr (Matrix.equiv_GL_linearindependent (𝔽 := K) (d i))]
  simp [indep_card]
end
section
variable {B R : Type} [MonoidWithZero R] {f : B → R}
lemma repeat_zero {P D : R} (he : P = P * D) (hn : IsNilpotent D) : P = 0 := by
  have h (k : ℕ) : P * D^k = P := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, ← he]
  obtain ⟨k,hk⟩ := hn
  simpa [hk] using (h k).symm

lemma uniform_nil [Fintype R]
    (hn : ∀ l : List B, 0 < l.length → IsNilpotent (l.map f).prod)
    (l : List B) (hl : Fintype.card R ≤ l.length) : (l.map f).prod = 0 := by
  let P (i : ℕ) := ((l.take i).map f).prod
  have hz (i j : ℕ) (hij : i < j) (hj : j ≤ l.length) (he : P i = P j) :
      (l.map f).prod = 0 := by
    have hk := hn ((l.take j).drop i) (by simp [min_eq_left hj,hij])
    have heq : P i = P i * (((l.take j).drop i).map f).prod := by
      calc
        _ = P j := he
        _ = _ := by
          have e := congrArg (fun w : List B => (w.map f).prod)
            (List.take_append_drop i (l.take j))
          simpa [P, List.take_take, min_eq_left hij.le] using e.symm
    have eq := repeat_zero heq hk
    calc
      _ = ((l.take i ++ l.drop i).map f).prod := by rw [List.take_append_drop]
      _ = 0 := by rw [List.map_append, List.prod_append, show ((l.take i).map f).prod = 0 from eq, zero_mul]
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (l.length+1) => P i)
    (by simpa using hl)
  rcases lt_or_gt_of_ne ne with h|h
  · exact hz i j h (Nat.le_of_lt_succ j.isLt) he
  · exact hz j i h (Nat.le_of_lt_succ i.isLt) he.symm
end

lemma uniform_words {M : Arrow A → RepMatrix d K} [Fintype K] (hn : IsNilpotentRepresentation M) :
    ∃ N : ℕ, ∀ l : List (Arrow A), N ≤ l.length → (l.map M).prod = 0 := by
  classical
  refine ⟨Fintype.card (RepMatrix d K),uniform_nil ?_⟩
  intro l h
  have e := hn l.length h l.get
  rw [← List.ofFn_get l, List.map_ofFn]
  exact e

variable {M : Arrow A → RepMatrix d K}

def soc (M : Arrow A → RepMatrix d K) (i : Fin n) : Submodule K (Fin (d i) → K) where
  carrier := {x | ∀ a j, ∑ l, M a j ⟨i,l⟩ * x l = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y hx hy a j
    simp only [Pi.add_apply,mul_add,sum_add_distrib,hx a j,hy a j,add_zero]
  smul_mem' := by
    rintro a x hx b j
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← mul_sum,hx b j,mul_zero]

lemma soc_some [Fintype K] (h : IsRepresentation M) (hn : IsNilpotentRepresentation M)
    (hd : d ≠ 0) : ∃ i, 0 < Module.finrank K (soc M i) := by
  by_contra! h0
  have hz (i) : soc M i = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (h0 i))
  have kill (P : RepMatrix d K) (hp : ∀ a, M a * P = 0) : P=0 := by
    ext ⟨i,k⟩ t
    have he : (fun l => P ⟨i,l⟩ t) ∈ soc M i := by
      intro a j
      by_cases e : a.1=i
      · have hx := congrArg (fun u : RepMatrix d K => u j t) (hp a)
        simp only [Matrix.mul_apply,Fintype.sum_sigma,Matrix.zero_apply] at hx
        rw [Finset.sum_eq_single i] at hx
        · exact hx
        · intro z _ hzi
          exact Finset.sum_eq_zero fun l _ => by rw [h a j ⟨z,l⟩ (.inr (e.symm ▸ hzi)),zero_mul]
        simp
      exact Finset.sum_eq_zero fun l _ => by rw [h a j ⟨i,l⟩ (.inr (Ne.symm e)),zero_mul]
    rw [hz,Submodule.mem_bot] at he
    exact congrFun he k
  obtain ⟨k,hk⟩ := uniform_words hn
  have hh (l : List (Arrow A)) : (l.map M).prod = 0 := by
    induction k generalizing l with
    | zero => exact hk l (Nat.zero_le _)
    | succ k ih =>
      apply ih
      intro w hw
      apply kill
      intro a
      exact hk (a::w) (Nat.succ_le_succ hw)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  let : Nonempty (Coordinates d) := ⟨⟨i,0,Nat.pos_of_ne_zero hi⟩⟩
  exact one_ne_zero (α := RepMatrix d K) (hh [])

lemma kernel_iff (x : Frames K d c) :
    (∀ a, M a * cols x = 0) ↔ ∀ i k, (x i).val k ∈ soc M i := by
  have he (a j i k) : (M a * cols x) j ⟨i,k⟩ =
      ∑ l, M a j ⟨i,l⟩ * (x i).val k l := by
    rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single i]
    · simp [cols]
    · intro z _ hzi
      exact Finset.sum_eq_zero fun l _ => by
        rw [cols,blockDiagonal'_apply_ne _ _ _ hzi,mul_zero]
    simp
  constructor
  · intro h i k a j
    rw [← he,h,Matrix.zero_apply]
  intro h a
  ext j ⟨i,k⟩
  rw [he]
  exact h i k a j

def box (d : Dimensions n) := Fintype.piFinset (fun i => range (d i+1))

lemma mem_box {d c : Dimensions n} : c ∈ box d ↔ c ≤ d := by
  simp only [box,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
  rfl

abbrev killed (M : Arrow A → RepMatrix d K) (c : Dimensions n) :=
  {x : Frames K d c // ∀ a, M a * cols x = 0}

def kerEquiv (M : Arrow A → RepMatrix d K) (c : Dimensions n) :
    killed M c ≃ ∀ i, {x : Fin (c i) → soc M i // LinearIndependent K x} where
  toFun x i := ⟨fun j => ⟨(x.val i).val j,(kernel_iff x.val).mp x.property i j⟩,
    LinearIndependent.of_comp (soc M i).subtype (x.val i).property⟩
  invFun f :=
    ⟨fun i => ⟨(soc M i).subtype ∘ (f i).val,(f i).property.map' _
      (LinearMap.ker_eq_bot.mpr (soc M i).subtype_injective)⟩,
      (kernel_iff _).mpr fun i j => ((f i).val j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Möbius cancellation in the common kernel of the arrows. Dividing by the
change of basis groups produces the twist given by the negative Euler form. -/
def rho (q : ℕ) (c : Dimensions n) := ∏ i, wt q 1 (c i)

lemma emptyKernel [Fintype K] (h : IsRepresentation M) (hn : IsNilpotentRepresentation M)
    (hd : d≠0) :
    (∑ c ∈ box d, rho (Fintype.card K) c * Nat.card (killed M c)) = 0 := by
  let r i := Module.finrank K (soc M i)
  have he (i) : r i ≤ d i := by simpa [r] using (soc M i).finrank_le
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hb (c : Dimensions n) : rho (Fintype.card K) c * Nat.card (killed M c) =
      ∏ i, qBin (Fintype.card K) (r i) (c i) := by
    rw [Nat.card_congr (kerEquiv M c),Nat.card_pi,Nat.cast_prod,mul_comm,rho,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [indep_card]; rfl
  simp_rw [hb]
  rw [box,← prod_univ_sum (fun i => range (d i+1)) (fun i j => qBin (Fintype.card K) (r i) j)]
  obtain ⟨i,hi⟩ := soc_some h hn hd
  exact prod_eq_zero (mem_univ i) ((mobius hq _ _ (he i)).trans (if_neg hi.ne'))

abbrev Supported (A : Fin n → Fin n → ℕ) (H : Arrow A → Rect c b K) :=
  ∀ a i j, i.1 ≠ a.2.1 ∨ j.1 ≠ a.1 → H a i j = 0
abbrev Arr (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (c b : Dimensions n) :=
  {H : Arrow A → Rect c b K // Supported A H}

lemma sup_left {H : Arrow A → Rect c b K} {x : Rect d c K}
    (hx : graded x) (h : Supported A H) : Supported A fun a => x * H a := by
  intro a i j e
  dsimp only
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases he : i.1 = k.1
  · rw [h a k j (e.imp_left (he ▸ ·)),mul_zero]
  rw [hx i k he,zero_mul]

lemma sup_right {H : Arrow A → Rect c b K} {x : Rect b d K}
    (h : Supported A H) (hx : graded x) : Supported A fun a => H a * x := by
  intro a i j e
  dsimp only
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases he : k.1 = j.1
  · rw [h a i k (e.imp_right (he.symm ▸ ·)),zero_mul]
  rw [hx k j he,mul_zero]

lemma nil_swap (x : Rect d c K) (y : Rect c d K) (h : IsNilpotent (x*y)) :
    IsNilpotent (y*x) := by
  obtain ⟨k,hk⟩ := h
  have he (m : ℕ) : (y*x)^(m+1) = y*(x*y)^m*x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ _ (m+1),ih,pow_succ]
      simp only [Matrix.mul_assoc]
  exact ⟨k+1,by rw [he,hk,Matrix.mul_zero,Matrix.zero_mul]⟩

lemma nil_quot (T : Arrow A → Rect d b K) (r : Rect b d K) :
    IsNilpotentRepresentation (fun a => T a * r) ↔ IsNilpotentRepresentation (fun a => r * T a) := by
  let M (a) := T a * r
  let N (a) := r * T a
  have he (l : List (Arrow A)) : r * (l.map M).prod = (l.map N).prod * r := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [show M a = T a*r from rfl,show N a=r*T a from rfl]
      simp only [Matrix.mul_assoc,ih]
  have hf (l : List (Arrow A)) (hl : 0 < l.length) :
      IsNilpotent (l.map M).prod ↔ IsNilpotent (l.map N).prod := by
    cases l with
    | nil => simp at hl
    | cons a l =>
      let u := T a * (l.map N).prod
      have hm : M a * (l.map M).prod = u * r := by
        unfold u M; rw [Matrix.mul_assoc]
        exact (congrArg (T a * ·) (he l)).trans (Matrix.mul_assoc _ _ _).symm
      have hn : N a * (l.map N).prod = r * u := Matrix.mul_assoc _ _ _
      simp only [List.map_cons,List.prod_cons,hm,hn]
      exact ⟨nil_swap u r,nil_swap r u⟩
  apply forall_congr'; intro l
  apply forall_congr'; intro hl
  apply forall_congr'; intro w
  simpa only [List.map_ofFn,Function.comp_def] using hf (List.ofFn w) (by simpa)

abbrev arrBlocks (K : Type) (A : Fin n → Fin n → ℕ) (c b : Dimensions n) :=
  ∀ a : Arrow A, Matrix (Fin (c a.2.1)) (Fin (b a.1)) K

def getArr (x : Arr K A c b) : arrBlocks K A c b :=
  fun a => Matrix.of fun i j => x.val a ⟨_,i⟩ ⟨_,j⟩

def putArr (x : arrBlocks K A c b) : Arr K A c b :=
  ⟨fun a => Matrix.of fun i j =>
    if h : i.1=a.2.1 ∧ j.1=a.1 then x a (Fin.cast (congrArg c h.1) i.2)
      (Fin.cast (congrArg b h.2) j.2) else 0,fun _ _ _ h =>
        dif_neg (fun e => h.elim (· e.1) (· e.2))⟩

def arrEquiv (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (c b : Dimensions n) :
    Arr K A c b ≃ arrBlocks K A c b where
  toFun := getArr
  invFun := putArr
  left_inv x := by
    apply Subtype.ext
    funext a
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : i = a.2.1 ∧ j = a.1
    · obtain ⟨h1,h2⟩ := h; subst i; subst j
      simp [putArr,getArr]
    push Not at h
    by_cases hi : i = a.2.1
    · simp [putArr,hi,h hi,x.property a ⟨i,k⟩ ⟨j,l⟩ (.inr (h hi))]
    simp [putArr,hi,x.property a ⟨i,k⟩ ⟨j,l⟩ (.inl hi)]
  right_inv x := by funext a; ext i j; simp [putArr,getArr]

def arDim (A : Fin n → Fin n → ℕ) (b c : Dimensions n) :=
  ∑ i, ∑ j, A i j*b i*c j

lemma arr_card (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (c b : Dimensions n) :
    Nat.card (Arr K A c b) = Fintype.card K ^ arDim A b c := by
  rw [Nat.card_congr (arrEquiv K A c b),arrBlocks,Nat.card_pi]
  have hm (x y : ℕ) : Nat.card (Matrix (Fin x) (Fin y) K) =
      Fintype.card K ^ (y*x) := by
    rw [← Nat.card_congr Matrix.of]
    simp [Nat.card_eq_fintype_card,← pow_mul]
  simp only [hm,Finset.prod_pow_eq_pow_sum]
  congr 1
  simp [Arrow, Fintype.sum_sigma,arDim,mul_comm,mul_left_comm]

abbrev KillReps (A : Fin n → Fin n → ℕ) (u : Rect d c K) :=
  {X : Reps K A d // ∀ a, X.val a * u = 0}

namespace PairCut
variable {u : Rect d c K} (C : PairCut u b)

lemma cut_eq (X : KillReps A u) (a : Arrow A) : X.val.val a * C.w * C.r = X.val.val a := by
  have he := congrArg (X.val.val a * ·) C.total
  rwa [Matrix.mul_add,← Matrix.mul_assoc,X.property,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,
    Matrix.mul_one] at he

def cut (X : KillReps A u) : Reps K A b × Arr K A c b :=
  let T := fun a => X.val.val a * C.w
  have hT : Supported A T := sup_right X.val.property.1 C.hw
  (⟨_,sup_left C.hr hT,(nil_quot T C.r).mp (by
    have he : (fun a => T a * C.r) = X.val.val := funext (C.cut_eq X)
    rw [he]; exact X.val.property.2)⟩,
   ⟨_,sup_left C.hv hT⟩)

def paste (P : Reps K A b × Arr K A c b) : KillReps A u :=
  let T := fun a => u * P.2.val a + C.w * P.1.val a
  have hT : Supported A T := by
    intro a i j h
    exact (Matrix.add_apply _ _ _ _).trans
      ((congrArg₂ (· + ·) (sup_left C.hu P.2.property a i j h)
        (sup_left C.hw P.1.property.1 a i j h)).trans (zero_add _))
  have hr : (fun a => C.r*T a) = P.1.val := by
    funext a
    unfold T; rw [Matrix.mul_add,← Matrix.mul_assoc,C.ru,Matrix.zero_mul,
      ← Matrix.mul_assoc,C.rw1,Matrix.one_mul,zero_add]
  ⟨⟨_,sup_right hT C.hr,(nil_quot T C.r).mpr (by rw [hr]; exact P.1.property.2)⟩,
    fun a => by
      change T a*C.r*u=0
      rw [Matrix.mul_assoc,C.ru,Matrix.mul_zero]⟩

include C
def equiv (A : Fin n → Fin n → ℕ) : KillReps A u ≃ Reps K A b × Arr K A c b where
  toFun := C.cut
  invFun := C.paste
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    funext a
    change (u * (C.v * (X.val.val a * C.w)) + C.w * (C.r * (X.val.val a * C.w))) * C.r = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc C.w,← Matrix.add_mul,C.total,Matrix.one_mul,
      C.cut_eq]
  right_inv P := by
    apply Prod.ext <;> apply Subtype.ext <;> funext a
    · change C.r * ((u*P.2.val a+C.w*P.1.val a)*C.r*C.w) = _
      rw [Matrix.mul_assoc,C.rw1,Matrix.mul_one,Matrix.mul_add,← Matrix.mul_assoc,
        C.ru,Matrix.zero_mul,← Matrix.mul_assoc,C.rw1,Matrix.one_mul,zero_add]
    change C.v * ((u*P.2.val a+C.w*P.1.val a)*C.r*C.w) = _
    rw [Matrix.mul_assoc,C.rw1,Matrix.mul_one,Matrix.mul_add,← Matrix.mul_assoc,C.vu,
      Matrix.one_mul,← Matrix.mul_assoc,C.vw,Matrix.zero_mul,add_zero]
end PairCut
variable {V : Type} [Fintype V]
def twist (A : V → V → ℕ) (f e : V → ℕ) : ℤ :=
  (∑ i, ∑ j, (A i j : ℤ) * f i * e j) - ∑ i, (f i : ℤ) * e i

def countDouble (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d c : Dimensions n) :
    (Σ X : Reps K A d, killed X.val c) ≃
      (Σ x : Frames K d c, KillReps A (cols x)) where
  toFun z := ⟨z.2.val,⟨z.1,z.2.property⟩⟩
  invFun z := ⟨z.2.val,⟨z.1,z.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma hall_raw (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (hd : d ≠ 0) :
    (∑ c ∈ box d, rho (Fintype.card K) c * Nat.card (Frames K d c) *
      Nat.card (Reps K A (d-c)) * (Fintype.card K:ℚ)^arDim A (d-c) c) = 0 := by
  classical
  refine Eq.trans ?_ (Finset.sum_eq_zero (s := univ) fun X (_ : X ∈ (univ : Finset (Reps K A d))) =>
    emptyKernel X.property.1 X.property.2 hd)
  rw [Finset.sum_comm (s := (univ : Finset (Reps K A d)))]
  refine sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.card_sigma,Nat.card_congr (countDouble K A d c),
    Nat.card_sigma]
  have he (x : Frames K d c) : Nat.card (KillReps A (cols x)) =
      Nat.card (Reps K A (d-c)) * Fintype.card K ^ arDim A (d-c) c := by
    rw [Nat.card_congr ((complement x).some.equiv A),Nat.card_prod,arr_card]
  simp only [he,sum_const,card_univ,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.card_eq_fintype_card]
  ring

def vol (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) : ℚ :=
  Nat.card (Reps K A d) / (Nat.card (G K d) : ℚ)

def dot (b c : Dimensions n) := ∑ i, b i * c i

lemma g_split (K : Type) [Field K] [Fintype K] (hc : c ≤ d) :
    (Nat.card (G K d):ℚ) =
      (Nat.card (Frames K d c):ℚ) * (Fintype.card K:ℚ) ^ dot (d-c) c *
      Nat.card (G K (d-c)) := by
  rw [g_card,frames_card,g_card,glSize,glSize,dot,← Finset.prod_pow_eq_pow_sum,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simpa only [Nat.add_sub_of_le (hc i),Pi.sub_apply,Nat.mul_comm] using
    falling_split (Fintype.card K) ((d-c) i) (c i)

lemma gne (K : Type) [Field K] [Fintype K] (d : Dimensions n) :
    (Nat.card (G K d):ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G K d)).ne'

lemma vol_hall (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (hd : d ≠ 0) :
    (∑ c ∈ box d, (Fintype.card K:ℚ)^twist A (d-c) c * vol K A (d-c) *
       rho (Fintype.card K) c) = 0 := by
  apply mul_left_cancel₀ (gne K d)
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (hall_raw K A hd)
  refine sum_congr rfl fun c hc => ?_
  have he : twist A (d-c) c = (arDim A (d-c) c : ℤ) - dot (d-c) c := by
    simp [twist,arDim,dot]
  have hp : (Fintype.card K:ℚ) ≠ 0 := by positivity
  rw [he,zpow_sub₀ hp,zpow_natCast,zpow_natCast,vol,g_split K (mem_box.mp hc)]
  have hn := gne K (d-c)
  field_simp

lemma vol_zero (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) :
    vol K A 0 = 1 := by
  let : IsEmpty (Coordinates (0 : Dimensions n)) := ⟨fun i => Nat.not_lt_zero _ i.2.isLt⟩
  let : Subsingleton (RepMatrix (0 : Dimensions n) K) := ⟨fun M N => Matrix.ext fun i => isEmptyElim i⟩
  have : Nonempty (Reps K A 0) := by
    refine ⟨⟨0,fun a i => isEmptyElim i,fun _ _ _ => ⟨1,Subsingleton.elim _ _⟩⟩⟩
  rw [vol,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
  simp
def LoopRec (p g : ℕ) (N : ℕ → ℚ) : Prop :=
  N 0 = 1 ∧
  (g = 0 → ∀ k, (p : ℚ) ^ (k.choose 2) * N k = (-1 : ℚ)^k * wt p 1 k) ∧
  (g ≠ 0 → ∀ k, 0 < k → N k = 0 - ∑ i ∈ range k,
    (p : ℚ) ^ ((g-1)*i*(k-i)) * N i * wt p 1 (k-i))

abbrev loops (g : ℕ) := fun _ _ : Fin 1 => g
abbrev vec1 (k : ℕ) : Dimensions 1 := fun _ => k
def singleVol (K : Type) [Field K] (g k : ℕ) := vol K (loops g) (vec1 k)

lemma box_one {R : Type} [AddCommMonoid R] (k : ℕ) (f : Dimensions 1 → R) :
    ∑ c ∈ box (vec1 k), f c = ∑ j ∈ range (k+1), f (vec1 j) := by
  symm
  refine sum_bij' (fun j _ => vec1 j) (fun c _ => c 0) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_box.mpr fun _ => Nat.le_of_lt_succ (mem_range.mp hj)
  · intro c hc
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_box.mp hc) 0))
  · exact fun _ _ => rfl
  exact fun c _ => funext fun i => congrArg c (Subsingleton.elim _ _)

lemma single_order (K : Type) [Field K] [Fintype K] (k : ℕ) :
    (Nat.card (G K (vec1 k)):ℚ) = falling (Fintype.card K) k k := by
  rw [g_card]
  simp [glSize,vec1]

lemma no_loops (K : Type) [Field K] [Fintype K] (k : ℕ) :
    singleVol K 0 k = 1 / falling (Fintype.card K) k k := by
  let : IsEmpty (Arrow (loops 0)) := ⟨fun a => Nat.not_lt_zero _ a.2.2.isLt⟩
  have : Nonempty (Reps K (loops 0) (vec1 k)) := by
    refine ⟨⟨0,fun a => isEmptyElim a,fun l hl w => isEmptyElim (w ⟨0,hl⟩)⟩⟩
  rw [singleVol,vol,single_order,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,
    Nat.cast_one]

lemma single_rec (K : Type) [Field K] [Fintype K] (g : ℕ) :
    LoopRec (Fintype.card K) g (singleVol K g) := by
  refine ⟨vol_zero _ _,?_,?_⟩
  · rintro rfl k
    rw [no_loops,← mul_div_assoc,mul_one]
    exact gl_wt Fintype.one_lt_card _
  intro hg k hk
  have eq := vol_hall K (loops g) (show vec1 k ≠ 0 from fun h => hk.ne' (congrFun h 0))
  rw [box_one] at eq
  let term (i : ℕ) := (Fintype.card K:ℚ)^((g-1)*i*(k-i)) *
      singleVol K g i * wt (Fintype.card K) 1 (k-i)
  have hsum : ∑ i ∈ range (k+1), term i = 0 := by
    rw [← sum_range_reflect]
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i hi
    have hl : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hx : twist (loops g) (vec1 k - vec1 i) (vec1 i) =
        (((g-1)*(k-i)*i : ℕ):ℤ) := by
      simp [twist,loops,vec1,Nat.cast_sub hl,Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    unfold term
    rw [show k+1-1-i=k-i by omega,tsub_tsub_cancel_of_le hl,hx,zpow_natCast]
    rw [show vec1 k - vec1 i = vec1 (k-i) from rfl]
    simp [singleVol,rho,vec1]
  rw [sum_range_succ] at hsum
  have he : term k = singleVol K g k := by simp [term,wt]
  rw [he,add_comm] at hsum
  exact eq_sub_of_add_eq hsum

def coord1 (k : ℕ) : Fin k ≃ Coordinates (vec1 k) where
  toFun i := ⟨0,i⟩
  invFun i := i.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,k⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

def singleEquiv (K : Type) [Field K] (k : ℕ) :
    {x : Matrix (Fin k) (Fin k) K // IsNilpotent x} ≃ Reps K (loops 1) (vec1 k) := by
  let a : Arrow (loops 1) := ⟨0,0,0⟩
  let e : Fin k ≃ Coordinates (vec1 k) := coord1 k
  let E := Matrix.reindexRingEquiv K e
  have hr (x : RepMatrix (vec1 k) K) : IsRepresentation (A := loops 1) (fun _ => x) := by
    intro _ _ _ h
    exact (h.elim (fun h => h (Subsingleton.elim _ _)) (fun h => h (Subsingleton.elim _ _))).elim
  have hn (x : Matrix (Fin k) (Fin k) K) (h : IsNilpotent x) :
      IsNilpotentRepresentation (A := loops 1) (d := vec1 k) (fun _ => E x) := by
    intro l hl w
    obtain ⟨m,hm⟩ := h.map E
    have hx : IsNilpotent (E x ^ l) := ⟨m,by rw [← pow_mul,mul_comm,pow_mul,hm,zero_pow hl.ne']⟩
    simpa [List.ofFn_const] using hx
  have hp (M : Reps K (loops 1) (vec1 k)) : IsNilpotent (M.val a) := by
    simpa using M.property.2 1 one_pos (fun _ => a)
  refine ⟨fun x => ⟨fun _ => E x.val,hr _,hn _ x.property⟩,
    fun M => ⟨_,(hp M).map E.symm⟩,?_,?_⟩
  · exact fun x => Subtype.ext (E.symm_apply_apply _)
  intro M
  apply Subtype.ext; funext j
  have he : j = a := by
    obtain ⟨i,j,k⟩ := j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : k = (0:Fin 1) := Subsingleton.elim _ _
    rfl
  subst j
  exact E.apply_symm_apply _

lemma single_mass (K : Type) [Field K] [Fintype K] (k : ℕ) :
    mass (Matrix (Fin k) (Fin k) K) = singleVol K 1 k := by
  unfold singleVol vol mass amount
  rw [Nat.card_congr (singleEquiv K k),← Nat.card_congr (unitsEquiv _),single_order,
    Nat.card_congr (Matrix.equiv_GL_linearindependent (𝔽 := K) k)]
  simp [indep_card]

namespace Jordan
open Finset
abbrev loops1 := fun _ _ : Fin 1 => 1
abbrev O (K : Type) [Field K] := Obj K loops1
abbrev Ix (l : ℕ) := Coordinates (fun _ : Fin 1 => l)
abbrev atI {l : ℕ} (a : ℕ) (h : a<l) : Ix l := ⟨0,a,h⟩
abbrev pos {l : ℕ} (i : Ix l) := i.2.val
variable {l s : ℕ}
lemma ix_inj {i j : Ix l} : pos i = pos j → i=j := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  obtain rfl : i=j := Subsingleton.elim _ _
  exact fun he => congrArg (Sigma.mk i) (Fin.ext he)
lemma lt (i : Ix l) : pos i < l := i.2.isLt

def step (K : Type) [Field K] (l : ℕ) : Matrix (Ix l) (Ix l) K :=
  Matrix.of fun i j => if pos i = pos j + 1 then 1 else 0

lemma step_pow (k : ℕ) (i j : Ix l) :
    (step K l ^ k) i j = if pos i = pos j+k then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply,Nat.add_zero]
    exact if_congr ⟨fun e => e ▸ rfl,ix_inj⟩ rfl rfl
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    have hi := lt i
    by_cases h : pos j+k < l
    · rw [sum_eq_single (atI _ h)]
      · rw [ih,if_pos rfl,mul_one]
        change (if pos i = pos j+k+1 then (1:K) else 0) = _
        rw [Nat.add_assoc]
      · intro y _ hy
        rw [ih,if_neg (fun e => hy (ix_inj e)),mul_zero]
      simp
    rw [if_neg (by omega)]
    exact sum_eq_zero fun y _ => by rw [ih,if_neg (ne_of_lt ((lt y).trans_le (not_lt.mp h))),mul_zero]

lemma step_nil (K : Type) [Field K] (l : ℕ) : step K l ^ l = 0 := by
  ext i j
  rw [step_pow,if_neg (by have := lt i; omega),Matrix.zero_apply]

abbrev chain (K : Type) [Field K] (l : ℕ) : O K where
  d _ := l
  a _ := step K l
  rep _ _ _ h := (h.elim (fun h => h (Subsingleton.elim _ _)) (fun h => h (Subsingleton.elim _ _))).elim
  nil k hk w := by
    have hx : IsNilpotent (step K l ^ k) :=
      ⟨l,by rw [← pow_mul,mul_comm,pow_mul,step_nil,zero_pow hk.ne']⟩
    simpa [List.ofFn_const] using hx

lemma mul_step {J : Type} (u : Matrix J (Ix l) K) (i : J) (j : Ix l) :
    (u*step K l) i j = if h : pos j+1 < l then u i (atI _ h) else 0 := by
  rw [Matrix.mul_apply]
  split
  next h =>
    rw [sum_eq_single (atI _ h)]
    · simp [step,pos]
    · intro k _ hk
      exact mul_eq_zero_of_right _ (if_neg (fun e => hk (ix_inj e)))
    simp
  next h =>
    exact sum_eq_zero fun k _ => mul_eq_zero_of_right _ (if_neg (fun (e : pos k = pos j+1) => h (e ▸ lt k)))

lemma step_mul {J : Type} (u : Matrix (Ix s) J K) (i : Ix s) (j : J) :
    (step K s*u) i j = if h : 0 < pos i then u (atI (pos i-1) (by have := lt i; omega)) j else 0 := by
  rw [Matrix.mul_apply]
  split
  next h =>
    have hi := lt i
    rw [sum_eq_single (atI (pos i-1) (by omega : pos i-1<s))]
    · rw [show step K s i (atI (pos i-1) (by omega : pos i-1<s)) = 1 from if_pos (Nat.sub_add_cancel h).symm,one_mul]
    · intro k _ hk
      have hne : pos i ≠ pos k + 1 := fun e => hk (ix_inj (by change pos k=pos i-1; omega))
      exact mul_eq_zero_of_left (if_neg hne) _
    simp
  next h =>
    exact sum_eq_zero fun k _ => mul_eq_zero_of_left (if_neg (show pos i ≠ pos k+1 by omega)) _
end Jordan

namespace Jordan
open Finset
variable {l s : ℕ} {u : Matrix (Ix s) (Ix l) K}

def toe (l s : ℕ) (v : ℕ → K) : Matrix (Ix s) (Ix l) K :=
  Matrix.of fun i j => if pos j ≤ pos i then v (pos i-pos j) else 0

def first (hl : 0<l) (u : Matrix (Ix s) (Ix l) K) (k : ℕ) : K :=
  if h : k<s then u (atI k h) (atI 0 hl) else 0

lemma from_first (hl : 0<l) (hu : u * step K l = step K s * u) :
    ∀ (i : Ix s) (j : Ix l), u i j = toe l s (first hl u) i j := by
  intro i j
  by_cases h : pos j = 0
  · have hj : j = atI 0 hl := ix_inj h
    rw [hj]
    simp only [toe,of_apply,show pos (atI 0 hl)=0 from rfl,Nat.zero_le,if_true,tsub_zero,
      first,dif_pos (lt i)]
    exact congrArg (fun x => u x (atI 0 hl)) (ix_inj rfl)
  have hj := lt j
  let k := atI (pos j-1) (by omega : pos j-1<l)
  have hk : pos k = pos j-1 := rfl
  have h' : pos k + 1 < l := by omega
  have he := congrArg (fun z : Matrix (Ix s) (Ix l) K => z i k) hu
  change (u*step K l) i k = (step K s*u) i k at he
  rw [mul_step,dif_pos h',show atI _ h'=j from ix_inj (by change pos k+1=pos j; omega),
    step_mul] at he
  rw [he]
  split
  next hi =>
    let y := atI (pos i-1) (by have := lt i; omega : pos i-1<s)
    have hy : pos y=pos i-1 := rfl
    change u y k = _
    rw [from_first hl hu y k]
    simp only [toe,of_apply]
    exact if_congr (by omega) (congrArg (first hl u) (by omega)) rfl
  next hi => simp [toe,show ¬pos j ≤ pos i by omega]
termination_by _ j => pos j
decreasing_by change pos j - 1 < pos j; omega

lemma first_low (hl : 0<l) (hu : u * step K l = step K s * u)
    (k : ℕ) (hk : k+l<s) : first hl u k = 0 := by
  let i := atI (k+l) hk
  let j := atI (l-1) (by omega : l-1<l)
  have hi : pos i = k+l := rfl
  have hj : pos j = l-1 := rfl
  have he := congrArg (fun z : Matrix (Ix s) (Ix l) K => z i j) hu
  change (u*step K l) i j = (step K s*u) i j at he
  rw [mul_step,dif_neg (by omega),step_mul,dif_pos (by omega),from_first hl hu] at he
  simp only [toe,of_apply,show pos (atI (pos i-1) (by omega : pos i-1<s))=pos i-1 from rfl,
    if_pos (by omega : pos j ≤ pos i-1),show pos i-1-pos j=k by omega] at he
  exact he.symm

lemma toe_ok (v : ℕ → K) (hv : ∀ k, k+l<s → v k = 0) :
    toe l s v * step K l = step K s * toe l s v := by
  ext i j
  rw [mul_step,step_mul]
  have hi := lt i
  have hj := lt j
  by_cases he : pos j+1<l
  · rw [dif_pos he]
    split
    next h =>
      simp only [toe,of_apply,show pos (atI _ he)=pos j+1 from rfl,
        show pos (atI (pos i-1) (by omega : pos i-1<s))=pos i-1 from rfl]
      exact if_congr (by omega) (congrArg v (by omega)) rfl
    next h => simp [toe,show ¬pos (atI _ he) ≤ pos i by change ¬pos j+1 ≤ pos i; omega]
  rw [dif_neg he]
  split
  next h =>
    simp only [toe,of_apply,show pos (atI (pos i-1) (by omega : pos i-1<s))=pos i-1 from rfl]
    split
    · exact (hv _ (by omega)).symm
    rfl
  rfl
end Jordan

def Obj.homG (X Y : Obj K A) : AddSubgroup (Y.Mat X) where
  carrier := {u | Obj.ok (X := X) (Y := Y) u}
  zero_mem' := ⟨fun _ _ _ => rfl,fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨fun i j h => by simp [hx i j h,hy i j h],fun a => by
      rw [Matrix.add_mul,Matrix.mul_add,fx,fy]⟩
  neg_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨fun i j h => by simp [hx i j h],fun a => by simp [fx]⟩

abbrev Obj.Hom (X Y : Obj K A) := ↥(Obj.homG X Y)
lemma Obj.Hom.ok {X Y : Obj K A} (x : Obj.Hom X Y) : Obj.ok (X := X) (Y := Y) x.val := x.property
namespace Jordan
open Finset
variable {l s : ℕ}

def a0 : Arrow loops1 := ⟨0,0,0⟩
lemma ok_iff {u : Matrix (Ix s) (Ix l) K} :
    Obj.ok (X := chain K l) (Y := chain K s) u ↔ u * step K l = step K s * u :=
  ⟨fun h => h.2 a0,fun h => ⟨fun _ _ e => (e (Subsingleton.elim _ _)).elim,fun _ => h⟩⟩

def params (v : Fin (min l s) → K) (k : ℕ) :=
  if h : s-l ≤ k ∧ k < s then v ⟨k-(s-l),by omega⟩ else 0

def toeEquiv (K : Type) [Field K] (s : ℕ) (hl : 0<l) :
    (Fin (min l s) → K) ≃ (chain K l).Hom (chain K s) where
  toFun v := ⟨toe l s (params v),ok_iff.mpr (toe_ok _ fun k h =>
    dif_neg (by omega : ¬(s-l ≤ k ∧ k < s)))⟩
  invFun u j := first hl u.val (s-l+j.val)
  left_inv v := by
    funext j
    have hj := j.isLt
    change first hl (toe l s (params v)) (s-l+j.val) = v j
    simp only [first,dif_pos (show s-l+j.val<s by omega),toe,of_apply,
      show pos (atI 0 hl)=0 from rfl,Nat.zero_le,if_true,tsub_zero]
    change params v (s-l+j.val)=_
    rw [params,dif_pos (by omega)]
    exact congrArg v (Fin.ext (by simp))
  right_inv u := by
    apply Subtype.ext
    have he : params (fun j : Fin (min l s) => first hl u.val (s-l+j.val)) = first hl u.val := by
      funext k
      rw [params]
      split
      next h => simp only [Nat.add_sub_of_le h.1]
      next h =>
        by_cases hk : k < s
        · exact (first_low hl (ok_iff.mp u.property) _ (by omega)).symm
        simp [first,hk]
    change toe _ _ _ = u.val
    rw [he]
    exact Matrix.ext fun i j => (from_first hl (ok_iff.mp u.property) i j).symm

lemma hom_card [Fintype K] (s : ℕ) (hl : 0<l) :
    Nat.card ((chain K l).Hom (chain K s)) = Fintype.card K ^ min l s := by
  rw [← Nat.card_congr (toeEquiv K s hl)]
  simp [Nat.card_eq_fintype_card]
end Jordan

namespace Jordan
open Finset
variable {l : ℕ}

lemma above (hl : 0<l) (u : (chain K l).E) {i j : Ix l} (h : pos i ≤ pos j) :
    u.val i j = if i=j then u.val (atI 0 hl) (atI 0 hl) else 0 := by
  rw [from_first hl (ok_iff.mp (Obj.okE u))]
  simp only [toe,of_apply]
  by_cases e : i=j
  · subst j
    rw [if_pos (le_refl _),if_pos rfl,tsub_self,first,dif_pos hl]
  rw [if_neg e,if_neg (fun h' => e (ix_inj (le_antisymm h h')))]

def epsilon (K : Type) [Field K] (hl : 0<l) : (chain K l).E →ₐ[K] K where
  toFun u := u.val (atI 0 hl) (atI 0 hl)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := Matrix.one_apply_eq _
  map_mul' u v := by
    change (u.val*v.val) (atI 0 hl) (atI 0 hl) = _
    rw [Matrix.mul_apply,sum_eq_single (atI 0 hl)]
    · intro j _ hj
      rw [above hl u (Nat.zero_le _ : pos (atI 0 hl) ≤ pos j),if_neg hj.symm,zero_mul]
    simp
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    change (a • (1 : Matrix (Ix l) (Ix l) K)) (atI 0 hl) (atI 0 hl) = a
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

lemma idem0 (hl : 0<l) (u : (chain K l).E) (hu : u*u=u) (h : epsilon K hl u = 0) :
    u = 0 := by
  have hz (i j : Ix l) : u.val i j=0 := by
    induction i using (measure (@pos l)).wf.induction with
    | h i ih =>
      have he : u.val*u.val = u.val := congrArg Subtype.val hu
      rw [← he,Matrix.mul_apply]
      refine sum_eq_zero fun k _ => ?_
      by_cases hki : pos k < pos i
      · rw [ih k hki,mul_zero]
      rw [above hl u (not_lt.mp hki),show u.val (atI 0 hl) (atI 0 hl) = 0 from h,
        ite_self,zero_mul]
  exact Subtype.ext (Matrix.ext hz)

lemma chain_ind (K : Type) [Field K] (hl : 0<l) : (chain K l).Ind := by
  refine ⟨⟨0,hl⟩,fun x hx => ?_⟩
  have he := congrArg (epsilon K hl) hx
  rw [map_mul] at he
  by_cases h : epsilon K hl x = 0
  · exact Or.inl (idem0 hl x hx h)
  have h1 := mul_left_cancel₀ h (he.trans (mul_one _).symm)
  have h0 := idem0 hl (1-x) (by rw [sub_mul,one_mul,mul_sub,mul_one,hx,sub_self,sub_zero])
    (by rw [map_sub,map_one,h1,sub_self])
  exact Or.inr (sub_eq_zero.mp h0).symm
end Jordan

namespace Jordan
open Finset Obj
variable {l : ℕ} {X : O K}

abbrev op (X : O K) := X.a a0
lemma op_all (X : O K) (a) : X.a a = op X := by
  obtain ⟨i,j,k⟩ := a
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rfl

lemma hom_iff {Y : O K} {u : X.Mat Y} :
    ok (X := Y) (Y := X) u ↔ u * op Y = op X * u :=
  ⟨fun h => h.2 a0,fun h => ⟨fun _ _ e => (e (Subsingleton.elim _ _)).elim,
    fun a => by rw [op_all,op_all]; exact h⟩⟩

lemma jordan [Finite K] (h : X.Ind) : ∃ k, Iso (chain K (k+1)) X := by
  classical
  let T := op X
  have hn : ∃ l : ℕ, T^l = 0 := by
    simpa [T,op,IsNilpotent] using X.nil 1 one_pos (fun _ => a0)
  have hpos : Nat.find hn ≠ 0 := by
    intro he
    have hz := Nat.find_spec hn
    rw [he,pow_zero] at hz
    let := nontriv h.1
    exact one_ne_zero (α := X.E) (Subtype.ext hz)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have ht : T^(m+1)=0 := by simpa only [hm] using Nat.find_spec hn
  have hnz : T^m ≠ 0 := Nat.find_min hn (by omega)
  obtain ⟨a,b,hab⟩ : ∃ a b, (T^m) a b ≠ 0 := by
    by_contra! he
    exact hnz (Matrix.ext he)
  let u : X.Mat (chain K (m+1)) := Matrix.of fun i j => (T^pos j) i b
  let v : (chain K (m+1)).Mat X := Matrix.of fun i j => (T^(m-pos i)) a j
  have hu : ok (Y := X) (X := chain K (m+1)) u := by
    apply hom_iff.mpr
    ext i j
    change Ix (m+1) at j
    change (u * step K (m+1)) i j = (T*u) i j
    have he : (T*u) i j = (T^(pos j+1)) i b := by rw [pow_succ']; rfl
    have hj := lt j
    rw [he,mul_step]
    split
    · rfl
    next h => change ¬pos j+1 < m+1 at h; rw [show pos j+1=m+1 by omega,ht,Matrix.zero_apply]
  have hv : ok (Y := chain K (m+1)) (X := X) v := by
    apply hom_iff.mpr
    ext i j
    change Ix (m+1) at i
    change (v*T) i j = (step K (m+1)*v) i j
    have he : (v*T) i j = (T^(m-pos i+1)) a j := by rw [pow_succ]; rfl
    have hi : pos i < m+1 := lt i
    rw [he,step_mul]
    split
    next h =>
      change 0 < pos i at h
      change _ = (T^(m-(pos i-1))) a j
      rw [show m-pos i+1=m-(pos i-1) by omega]
    next h => change ¬0 < pos i at h; rw [show m-pos i+1=m+1 by omega,ht,Matrix.zero_apply]
  have hi := chain_ind K (Nat.succ_pos m)
  have he : bar (chain K (m+1)) _ (hv.mul hu) ≠ 0 := by
    let := nontriv hi.1
    intro hz
    have hnil := jac_nil (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have he := (hnil.map (epsilon K (Nat.succ_pos m))).eq_zero
    let i : Ix (m+1) := atI 0 (Nat.succ_pos m)
    change (v*u) i i = 0 at he
    change (T^(m-0)*T^0) a b = 0 at he
    exact hab (by simpa using he)
  let s := (factor hv hu hi he).some
  exact ⟨m,s,s.full hi.1 h⟩
end Jordan

namespace Jordan
open Obj
variable {D : ℕ}
abbrev chains (K : Type) [Field K] (D : ℕ) := fun i : Fin D => chain K (i.val+1)

lemma jtypes : Types (chains K D) := by
  refine ⟨fun i => chain_ind K (Nat.succ_pos i.val),?_⟩
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrFun h.dim 0))
lemma jcover [Finite K] : Cover (chains K D) (fun _ => D) := by
  intro X hd hx
  obtain ⟨k,hk⟩ := jordan hx
  have he : k+1 = X.d 0 := congrFun hk.dim 0
  exact ⟨⟨k,he.trans_le (hd 0)⟩,hk⟩
end Jordan

namespace Obj
variable {X Y Z : Obj K A} {I : Type} [Fintype I]
    {F : I → Obj K A} {m l : I → ℕ}

abbrev Entries (F : I → Obj K A) (m l : I → ℕ) :=
  ∀ i, Fin (m i) → ∀ j, Fin (l j) → Hom (F j) (F i)

def entry (U : Blocks Y F m) (V : Blocks X F l) (x : Hom X Y) : Entries F m l :=
  fun i a j b => ⟨_,((U.s i a).ret.mul x.ok).mul (V.s j b).inc⟩

def mergeH (U : Blocks Y F m) (V : Blocks X F l) (f : Entries F m l) : Hom X Y :=
  ⟨_,ok.sum fun i => ok.sum fun a => (U.s i a).inc.mul (ok.sum fun j => ok.sum fun b =>
    (f i a j b).ok.mul (V.s j b).ret)⟩

lemma Blocks.right (V : Blocks X F l) (f : ∀ i, Fin (l i) → Y.Mat (F i))
    (j : I) (b : Fin (l j)) :
    (∑ i, ∑ a, f i a * (V.s i a).r) * (V.s j b).i = f j b := by
  simp only [Matrix.sum_mul,Matrix.mul_assoc]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b]
    · rw [(V.s j b).ri,Matrix.mul_one]
    · intro a _ ha; rw [V.diff _ _ _ _ (.inr (fun e => ha (eq_of_heq e))),Matrix.mul_zero]
    simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun a _ => by rw [V.diff _ _ _ _ (.inl hi),Matrix.mul_zero]
  simp

def entries (U : Blocks Y F m) (V : Blocks X F l) : Hom X Y ≃ Entries F m l where
  toFun := entry U V
  invFun := mergeH U V
  left_inv x := by
    apply Subtype.ext
    dsimp only [mergeH,entry]
    have he (i a) :
        (∑ j, ∑ b, (U.s i a).r * x.val * (V.s j b).i * (V.s j b).r) =
        (U.s i a).r * x.val := by
      simp only [Matrix.mul_assoc,← Matrix.mul_sum,V.total,Matrix.mul_one]
    simp_rw [he]
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul,U.total,Matrix.one_mul]
  right_inv f := by
    funext i a j b
    apply Subtype.ext
    dsimp only [mergeH,entry]
    rw [U.left (fun i a => ∑ j, ∑ b, (f i a j b).val * (V.s j b).r),
      V.right (fun j b => (f i a j b).val)]

end Obj

namespace Jordan
open Obj
variable {D l : ℕ} {m a b : Fin D → ℕ} {X Y Z : O K}

def scalar [Finite K] (hl : 0<l) : Resid (chain K l).E →+* K :=
  Ideal.Quotient.lift _ (epsilon K hl).toRingHom (fun _ hx => ((jac_nil hx).map (epsilon K hl)).eq_zero)

lemma scalar_zero [Finite K] (hl : 0<l) (x : Resid (chain K l).E)
    (hx : scalar hl x = 0) : x = 0 := by
  let := nontriv (chain_ind K hl).1
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (chain_ind K hl).2.zero_iff.mpr fun hu => (hu.map (epsilon K hl)).ne_zero hx

abbrev posI (i : Fin D) := atI 0 (Nat.succ_pos i.val)
abbrev grids (K : Type) {D : ℕ} (m a : Fin D → ℕ) :=
  ∀ i, Matrix (Fin (m i)) (Fin (a i)) K

def project (U : Blocks Y (chains K D) m) (V : Blocks X (chains K D) a) :
    Hom X Y →+ grids K m a where
  toFun x i := Matrix.of fun j k => (entry U V x i j i k).val (posI i) (posI i)
  map_zero' := by
    funext i; ext j k
    change ((U.s i j).r*(0 : Y.Mat X)*(V.s i k).i) (posI i) (posI i) = 0
    rw [Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
  map_add' x y := by
    funext i; ext j k
    dsimp only [entry,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    rw [show (x+y).val=x.val+y.val from rfl,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]

lemma project_eq [Finite K] (U : Blocks Y (chains K D) m) (V : Blocks X (chains K D) a)
    (x : Hom X Y) (i : Fin D) :
    project U V x i = (blocks U V x.ok i).map (scalar (Nat.succ_pos i.val)) := rfl

lemma project_mul [Finite K] (U : Blocks Z (chains K D) m) (V : Blocks Y (chains K D) b)
    (W : Blocks X (chains K D) a) (x : Hom Y Z) (y : Hom X Y) (i : Fin D) :
    project U W ⟨x.val*y.val,x.ok.mul y.ok⟩ i = project U V x i * project V W y i := by
  rw [project_eq,project_eq,project_eq,← Matrix.map_mul,← blocks_mul jtypes U V W x.ok y.ok]

lemma project_onto (U : Blocks Y (chains K D) m) (V : Blocks X (chains K D) a) :
    Function.Surjective (project U V) := by
  intro g
  let f : Entries (chains K D) m a := fun i j k l => by
    by_cases h : i = k
    · subst k
      let z : (chains K D i).E := algebraMap K _ (g i j l)
      exact ⟨z.val,okE z⟩
    exact 0
  refine ⟨(entries U V).symm f,?_⟩
  funext i
  ext j k
  change ((entries U V ((entries U V).symm f)) i j i k).val (posI i) (posI i) = _
  rw [Equiv.apply_symm_apply]
  simp [f,Algebra.algebraMap_eq_smul_one]
end Jordan

namespace Jordan
open Obj Finset
variable {D : ℕ} {m a : Fin D → ℕ} {X Y : O K}

def hdim (m a : Fin D → ℕ) :=
  ∑ i, ∑ j, m i * a j * min (i.val+1) (j.val+1)

lemma hom_num [Fintype K] (U : Blocks Y (chains K D) m) (V : Blocks X (chains K D) a) :
    Nat.card (Hom X Y) = Fintype.card K ^ hdim m a := by
  rw [Nat.card_congr (entries U V)]
  simp only [Entries,chains,Nat.card_pi,hom_card _ (Nat.succ_pos _),prod_pow_eq_pow_sum]
  congr 1
  simp [hdim,Nat.mul_assoc,min_comm,Finset.mul_sum]

def homEnd (x : X.E) : Hom X X := ⟨x.val,okE x⟩

def endProj [Finite K] (U : Blocks X (chains K D) m) : X.E →+* grids K m m where
  toFun x := project U U (homEnd x)
  map_one' := by
    funext i
    rw [project_eq]
    change ((blocks U U (ok_one X)) i).map (scalar _) = _
    rw [blocks_one,Pi.one_apply]
    simp
  map_zero' := map_zero (project U U)
  map_add' x y := map_add (project U U) (homEnd x) (homEnd y)
  map_mul' x y := funext (project_mul U U U (homEnd x) (homEnd y))

lemma end_onto [Finite K] (U : Blocks X (chains K D) m) : Function.Surjective (endProj U) := by
  intro y
  obtain ⟨x,hx⟩ := project_onto U U y
  exact ⟨⟨x.val,memEnd.mpr x.ok⟩,hx⟩

lemma end_nil [Finite K] (U : Blocks X (chains K D) m) (hd : X.d ≤ fun _ => D)
    (x : X.E) (hx : endProj U x=0) : IsNilpotent x := by
  apply ker_nil jtypes U jcover hd
  funext i
  ext j k
  apply scalar_zero (Nat.succ_pos i.val)
  exact congrArg (fun a : grids K m m => a i j k) hx

lemma detect [Finite K] (U : Blocks X (chains K D) m) (hd : X.d ≤ fun _ => D)
    (x : Hom X X) : IsNilpotent x.val ↔ ∀ i, IsNilpotent (project U U x i) := by
  let z : X.E := ⟨x.val,memEnd.mpr x.ok⟩
  constructor
  · rintro ⟨k,hk⟩ i
    have he : z^k=0 := by
      apply Subtype.ext
      change X.E.val (z^k) = 0
      rw [map_pow]
      exact hk
    have hh := congrFun (congrArg (endProj U) he) i
    rw [map_zero,map_pow,Pi.pow_apply] at hh
    exact ⟨k,hh⟩
  intro h
  have hh : IsNilpotent (endProj U z) := nil_pi.mpr h
  obtain ⟨k,hk⟩ := hh
  obtain ⟨l,hl⟩ := end_nil U hd (z^k) (by rwa [map_pow])
  exact (show IsNilpotent z from ⟨k*l,by rwa [pow_mul]⟩).map X.E.val
end Jordan

lemma portion {R S : Type} [AddCommGroup R] [AddCommGroup S] (p : R →+ S)
    (hp : Function.Surjective p) (P : R → Prop) (Q : S → Prop) (h : ∀ x, P x ↔ Q (p x)) :
    amount P * Nat.card S = amount Q * Nat.card R := by
  choose f hf using hp
  let e : {x // P x} ≃ {y // Q y} × {x // p x = 0} :=
    { toFun := fun x => (⟨p x.val,(h _).mp x.property⟩,
        ⟨x.val - f (p x.val), by simp [hf]⟩)
      invFun := fun y => ⟨y.2.val + f y.1.val, (h _).mpr (by
        rw [map_add,hf,y.2.property,zero_add]; exact y.1.property)⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => by
        apply Prod.ext <;> apply Subtype.ext <;> simp [hf,y.2.property] }
  let g : R ≃ S × {x // p x = 0} :=
    { toFun := fun x => (p x,⟨x - f (p x),by simp [hf]⟩)
      invFun := fun y => y.2.val + f y.1
      left_inv := fun x => sub_add_cancel _ _
      right_inv := fun y => by
        apply Prod.ext
        · simp [hf,y.2.property]
        apply Subtype.ext; simp [hf,y.2.property] }
  unfold amount
  rw [Nat.card_congr e,Nat.card_congr g,Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  ring

lemma units_portion {R S : Type} [Ring R] [Ring S] [Finite R]
    (p : R →+* S) (hp : Function.Surjective p) (hn : ∀ x, p x = 0 → IsNilpotent x) :
    amount (IsUnit (M := R)) * Nat.card S = amount (IsUnit (M := S)) * Nat.card R := by
  apply portion p.toAddMonoidHom hp
  intro x
  change IsUnit x ↔ IsUnit (p x)
  refine ⟨fun h => h.map p,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hp (↑y⁻¹)
  have he := (hn (x*z-1) (by rw [map_sub,map_mul,hz,← hy,Units.mul_inv,map_one,sub_self])).isUnit_one_add
  apply isUnit_of_mul_isUnit_left (y := z)
  simpa [add_comm] using he

lemma rect_card (K : Type) [Field K] [Fintype K] (x y : ℕ) :
    Nat.card (Matrix (Fin x) (Fin y) K) = Fintype.card K ^ (y*x) := by
  rw [← Nat.card_congr Matrix.of]
  simp [Nat.card_eq_fintype_card,← pow_mul]

def gl (K : Type) [Field K] (k : ℕ) := amount (IsUnit (M := Matrix (Fin k) (Fin k) K))

namespace Jordan
open Obj Finset
variable {D : ℕ} {m : Fin D → ℕ} {X : O K}

def diagDim (m a : Fin D → ℕ) : ℕ := ∑ i, m i * a i
def extra (m a : Fin D → ℕ) : ℤ := (hdim m a : ℤ) - diagDim m a

lemma end_num [Fintype K] (U : Blocks X (chains K D) m) :
    Nat.card X.E = Fintype.card K ^ hdim m m := by
  let e : X.E ≃ Hom X X :=
    ⟨homEnd,fun x => ⟨x.val,memEnd.mpr x.ok⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans (hom_num U U)

lemma aut_num [Fintype K] (U : Blocks X (chains K D) m) (hd : X.d ≤ fun _ => D) :
    amount (IsUnit (M := X.E)) =
    (Fintype.card K:ℚ)^extra m m * ∏ i, gl K (m i) := by
  have he := units_portion (endProj U) (end_onto U) (end_nil U hd)
  have hn : Nat.card (grids K m m) = Fintype.card K ^ diagDim m m := by
    simp only [grids,Nat.card_pi,rect_card,prod_pow_eq_pow_sum,diagDim]
  have hu : amount (IsUnit (M := grids K m m)) = ∏ i, gl K (m i) := by
    unfold amount gl
    simp only [amount,Pi.isUnit_iff]
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i => @IsUnit
      (Matrix (Fin (m i)) (Fin (m i)) K) _)),Nat.card_pi,Nat.cast_prod]
  rw [hu,hn,end_num U,Nat.cast_pow,Nat.cast_pow] at he
  rw [extra,zpow_sub₀ (by positivity),zpow_natCast,zpow_natCast,div_mul_eq_mul_div,
    eq_div_iff (by positivity),mul_comm ((Fintype.card K:ℚ) ^ hdim m m)]
  exact he
end Jordan

namespace Jordan
open Finset

structure Port (d : Dimensions n) (I : Fin n → Type) where
  e : ∀ i, I i ≃ Fin (d i)

variable {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {i j k t : Fin n}

namespace Port
variable (P : Port d I)
def atV (i : Fin n) (a : I i) : Coordinates d := ⟨i,P.e i a⟩
def u (K : Type) [Field K] (i : Fin n) : Matrix (Coordinates d) (I i) K :=
  Matrix.of fun a b => if a=P.atV i b then 1 else 0
def r (K : Type) [Field K] (i : Fin n) : Matrix (I i) (Coordinates d) K :=
  Matrix.of fun a b => if P.atV i a=b then 1 else 0

omit [∀ i, Fintype (I i)] in
lemma ru (K : Type) [Field K] (i : Fin n) : P.r K i * P.u K i = 1 := by
  ext a b
  simp only [r,u,Matrix.mul_apply,of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  simp [Matrix.one_apply,atV]

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
lemma diff (K : Type) [Field K] (h : i ≠ j) : P.r K i * P.u K j = 0 := by
  ext a b
  simp only [r,u,Matrix.mul_apply,of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  exact if_neg (fun he => h (congrArg Sigma.fst he))

omit [∀ i, DecidableEq (I i)] in
lemma total (K : Type) [Field K] : ∑ i, P.u K i * P.r K i = 1 := by
  let e := Equiv.sigmaCongrRight P.e
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,u,r,of_apply]
  have he := Equiv.sum_comp e (fun z => (if a=z then (1:K) else 0)*(if z=b then 1 else 0))
  rw [Fintype.sum_sigma] at he
  refine he.trans ?_
  simp [Matrix.one_apply]

def put (x : Matrix (I i) (I j) K) : RepMatrix d K := P.u K i * x * P.r K j
def get (i j : Fin n) (x : RepMatrix d K) : Matrix (I i) (I j) K := P.r K i * x * P.u K j

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
lemma get_apply (x : RepMatrix d K) (a : I i) (b : I j) :
    P.get i j x a b = x (P.atV i a) (P.atV j b) := by
  simp [get,r,u,Matrix.mul_apply]

lemma get_put (x : Matrix (I i) (I j) K) : P.get i j (P.put x) = x := by
  simp only [get,put,Matrix.mul_assoc,P.ru,Matrix.mul_one,← Matrix.mul_assoc (P.r K i)
    (P.u K i),Matrix.one_mul]

omit [∀ i, DecidableEq (I i)] in
lemma supported (x : Matrix (I i) (I j) K) (a b : Coordinates d)
    (h : a.1 ≠ i ∨ b.1 ≠ j) : P.put x a b = 0 := by
  rcases h with h|h
  · have hz (k : I i) : P.u K i a k = 0 := if_neg (fun he => h (congrArg Sigma.fst he))
    simp [put,Matrix.mul_apply,hz]
  have hz (k : I j) : P.r K j k b = 0 := if_neg (fun he => h (congrArg Sigma.fst he.symm))
  simp [put,Matrix.mul_apply,hz]

lemma put_get (x : RepMatrix d K) (h : ∀ a b : Coordinates d, a.1 ≠ i ∨ b.1 ≠ j → x a b = 0) :
    P.put (P.get i j x) = x := by
  ext ⟨a,k⟩ ⟨b,l⟩
  by_cases he : a=i ∧ b=j
  · obtain ⟨rfl,rfl⟩ := he
    have hh := congrArg (fun z => z ((P.e a).symm k) ((P.e b).symm l)) (P.get_put (P.get a b x))
    simpa only [P.get_apply,atV,Equiv.apply_symm_apply] using hh
  have he' : a ≠ i ∨ b ≠ j := not_and_or.mp he
  exact (P.supported _ _ _ he').trans (h _ _ he').symm

lemma put_mul (x : Matrix (I i) (I j) K) (y : Matrix (I j) (I k) K) :
    P.put x * P.put y = P.put (x*y) := by
  simp only [put,Matrix.mul_assoc,← Matrix.mul_assoc (P.r K j) (P.u K j),P.ru,Matrix.one_mul]
omit [∀ i, DecidableEq (I i)] in
lemma put_diff (x : Matrix (I i) (I j) K) (y : Matrix (I t) (I k) K) (h : j ≠ t) :
    P.put x * P.put y = 0 := by
  simp only [put,Matrix.mul_assoc,← Matrix.mul_assoc (P.r K j) (P.u K t),P.diff K h,
    Matrix.zero_mul,Matrix.mul_zero]
end Port
end Jordan

namespace Jordan.Port
open Finset
variable {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {i j k t : Fin n} (P : Port d I)

lemma put_nil (x : Matrix (I i) (I i) K) :
    IsNilpotent (P.put x) ↔ IsNilpotent x := by
  have he (l : ℕ) : (P.put x)^(l+1) = P.put (x^(l+1)) := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ _ (l+1),ih,P.put_mul,pow_succ _ (l+1)]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l+1,?_⟩
    rw [← P.get_put (x^(l+1)),← he,pow_succ,h,zero_mul]
    simp [get]
  rintro ⟨l,h⟩
  exact ⟨l+1,by rw [he,pow_succ,h,zero_mul]; simp [put]⟩

abbrev dia (x : ∀ i, Matrix (I i) (I i) K) := ∑ i, P.put (x i)

lemma dia_put (x : ∀ i, Matrix (I i) (I i) K) (u : Matrix (I i) (I j) K) :
    P.dia x * P.put u = P.put (x i * u) := by
  rw [dia,Matrix.sum_mul,sum_eq_single i]
  · exact P.put_mul _ _
  · exact fun k _ h => P.put_diff _ _ h
  simp
lemma put_dia (x : ∀ i, Matrix (I i) (I i) K) (u : Matrix (I i) (I j) K) :
    P.put u * P.dia x = P.put (u * x j) := by
  rw [dia,Matrix.mul_sum,sum_eq_single j]
  · exact P.put_mul _ _
  · exact fun k _ h => P.put_diff _ _ h.symm
  simp

def dhi (K : Type) [Field K] : (∀ i, Matrix (I i) (I i) K) →+* RepMatrix d K where
  toFun := P.dia
  map_one' := by simpa [dia,put] using P.total K
  map_zero' := by simp [dia,put]
  map_add' _ _ := by simp [dia,put,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
  map_mul' x y := by
    change P.dia (x*y) = P.dia x * ∑ i, P.put (y i)
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun i _ => (P.dia_put _ _).symm

lemma get_dia (x : ∀ i, Matrix (I i) (I i) K) (i : Fin n) :
    P.get i i (P.dia x) = x i := by
  rw [get,dia,Matrix.mul_sum,Matrix.sum_mul,sum_eq_single i]
  · exact P.get_put _
  · intro k _ hk
    rw [put,← Matrix.mul_assoc,← Matrix.mul_assoc,P.diff _ hk.symm,Matrix.zero_mul,
      Matrix.zero_mul,Matrix.zero_mul]
  simp

omit [∀ i, DecidableEq (I i)] in
lemma gd (x : ∀ i, Matrix (I i) (I i) K) : graded (P.dia x) := by
  intro a b h
  rw [dia,Matrix.sum_apply]
  refine sum_eq_zero fun j _ => P.supported _ _ _ ?_
  by_cases e : a.1=j
  · exact Or.inr (fun he => h (e.trans he.symm))
  exact Or.inl e

omit [∀ i, DecidableEq (I i)] in
lemma dia_get (x : RepMatrix d K) (h : graded x) :
    P.dia (fun i => P.get i i x) = x := by
  have hv (i j) (hne : i ≠ j) : P.get i j x = 0 := by
    ext a b
    rw [P.get_apply]
    exact h _ _ hne
  have hh : (∑ i, P.u K i * P.r K i)*x*(∑ j, P.u K j * P.r K j) = x := by
    rw [P.total,one_mul,mul_one]
  refine Eq.trans ?_ hh
  rw [Matrix.sum_mul,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,sum_eq_single i]
  · simp only [put,get,Matrix.mul_assoc]
  · intro j _ hij
    have he := congrArg (fun z => P.u K i * z * P.r K j) (hv i j hij.symm)
    simpa only [get, Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc] using he
  simp
end Jordan.Port

namespace Jordan
open Finset
variable {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {i j k : Fin n} (P : Port d I)

abbrev AB (K : Type) (A : Fin n → Fin n → ℕ) (I : Fin n → Type) :=
  ∀ a : Arrow A, Matrix (I a.2.1) (I a.1) K

def Port.mat (x : AB K A I) : Arrow A → RepMatrix d K := fun a => P.put (x a)

omit [∀ i, DecidableEq (I i)] in
lemma Port.isRep (x : AB K A I) : IsRepresentation (P.mat x) :=
  fun a => P.supported (x a)

def Port.repEq (A : Fin n → Fin n → ℕ) (K : Type) [Field K] :
    AB K A I ≃ {x : Arrow A → RepMatrix d K // IsRepresentation x} where
  toFun x := ⟨_,P.isRep x⟩
  invFun y a := P.get a.2.1 a.1 (y.val a)
  left_inv _ := funext fun _ => P.get_put _
  right_inv y := Subtype.ext (funext fun a => P.put_get _ (y.property a))

omit [∀ i, DecidableEq (I i)] in
lemma Port.nil_diff (x : Matrix (I i) (I j) K) (h : i ≠ j) :
    IsNilpotent (P.put x) := ⟨2,by rw [pow_two,P.put_diff x x h.symm]⟩

lemma match_words {D : ℕ} {m : Fin D → Dimensions n}
    (R : RepMatrix d K → (∀ l, RepMatrix (m l) K) → Prop)
    (M : Arrow A → RepMatrix d K) (N : ∀ l, Arrow A → RepMatrix (m l) K)
    (base : ∀ a, R (M a) (fun l => N l a))
    (mul : ∀ x y z t, R x y → R z t → R (x*z) (fun l => y l * t l))
    (nil : ∀ x y, R x y → (IsNilpotent x ↔ ∀ l, IsNilpotent (y l))) :
    IsNilpotentRepresentation M ↔ ∀ l, IsNilpotentRepresentation (N l) := by
  have h (w : List (Arrow A)) (hw : 0<w.length) :
      R (w.map M).prod (fun l => (w.map (N l)).prod) := by
    induction w with
    | nil => simp at hw
    | cons a w ih =>
      by_cases he : w = []
      · subst w; simpa using base a
      exact mul _ _ _ _ (base a) (ih (List.length_pos_iff.mpr he))
  have eq (k : ℕ) (hk : 0<k) (w : Fin k → Arrow A) :=
    nil _ _ (h (List.ofFn w) (by simpa using hk))
  simp only [List.map_ofFn,Function.comp_def] at eq
  exact ⟨fun hh l k hk w => (eq k hk w).mp (hh _ hk w) l,
    fun hh k hk w => (eq k hk w).mpr fun l => hh l k hk w⟩

end Jordan

namespace Jordan
open Obj Finset
variable {D : ℕ} {m : Fin D → Dimensions n}
variable {X : Fin n → O K}

abbrev row (m : Fin D → Dimensions n) (i : Fin n) := fun l => m l i
abbrev Sol (A : Fin n → Fin n → ℕ) (X : Fin n → O K) :=
  ∀ a : Arrow A, Hom (X a.1) (X a.2.1)
abbrev arr (x : Sol A X) : AB K A (fun i => Coordinates (X i).d) := fun a => (x a).val
abbrev splitSol (A : Fin n → Fin n → ℕ) (K : Type) (m : Fin D → Dimensions n) :=
  ∀ l, AB K A (fun i => Fin (m l i))

def allProj (U : ∀ i, Blocks (X i) (chains K D) (row m i)) :
    Sol A X →+ splitSol A K m where
  toFun x l a := project (U a.2.1) (U a.1) (x a) l
  map_zero' := by funext l a; simp
  map_add' x y := by funext l a; simp

lemma all_onto (U : ∀ i, Blocks (X i) (chains K D) (row m i)) :
    Function.Surjective (allProj (A := A) U) := by
  intro g
  choose f hf using fun a : Arrow A =>
    project_onto (U a.2.1) (U a.1) (fun l => g l a)
  exact ⟨f,funext fun l => funext fun a => congrFun (hf a) l⟩

def std (d : Dimensions n) : Port d (fun i => Fin (d i)) := ⟨fun _ => Equiv.refl _⟩

lemma sol_nil [Finite K] (P : Port d (fun i => Coordinates (X i).d))
    (U : ∀ i, Blocks (X i) (chains K D) (row m i))
    (hd : ∀ i, (X i).d ≤ fun _ => D) (x : Sol A X) :
    IsNilpotentRepresentation (P.mat (arr x)) ↔
      ∀ l, IsNilpotentRepresentation ((std (m l)).mat (allProj U x l)) := by
  let R (z : RepMatrix d K) (t : ∀ l, RepMatrix (m l) K) :=
    (z=0 ∧ t=0) ∨ ∃ (i j : Fin n) (y : Hom (X j) (X i)), z=P.put y.val ∧
      t = fun l => (std (m l)).put (project (U i) (U j) y l)
  apply match_words R
  · intro a
    exact Or.inr ⟨_,_,x a,rfl,rfl⟩
  · rintro z t z' t' (⟨rfl,rfl⟩|⟨i,j,y,rfl,rfl⟩) (⟨rfl,rfl⟩|⟨k,o,w,rfl,rfl⟩)
    · exact Or.inl ⟨zero_mul _,funext fun _ => zero_mul _⟩
    · exact Or.inl ⟨zero_mul _,funext fun _ => zero_mul _⟩
    · exact Or.inl ⟨mul_zero _,funext fun _ => mul_zero _⟩
    by_cases e : j=k
    · subst k
      refine Or.inr ⟨i,o,⟨_,y.ok.mul w.ok⟩,P.put_mul _ _,?_⟩
      funext l
      rw [project_mul (U i) (U j) (U o) y w]
      exact (std _).put_mul _ _
    exact Or.inl ⟨P.put_diff _ _ e,funext fun _ => (std _).put_diff _ _ e⟩
  rintro z t (⟨rfl,rfl⟩|⟨i,j,y,rfl,rfl⟩)
  · simp
  by_cases h : i=j
  · subst j
    simp only [Port.put_nil]
    exact detect (U i) (hd i) y
  exact iff_of_true (P.nil_diff _ h) (fun l => (std _).nil_diff _ h)

end Jordan

namespace Jordan
open Obj Finset

abbrev Reps1 (K : Type) [Field K] (k : ℕ) := Reps K loops1 (fun _ => k)
abbrev Tup (K : Type) [Field K] (d : Dimensions n) := ∀ i, Reps1 K (d i)
abbrev each (X : Tup K d) := fun i => asObj (X i)
def pc (d : Dimensions n) : Port d (fun i => Ix (d i)) :=
  ⟨fun i => ⟨fun j => j.2,fun j => ⟨0,j⟩,by
    rintro ⟨a,b⟩; obtain rfl : a = 0 := Subsingleton.elim _ _; rfl,fun _ => rfl⟩⟩

abbrev NT (K : Type) [Field K] (d : Dimensions n) :=
  {x : RepMatrix d K // graded x ∧ IsNilpotent x}

def nm (K : Type) [Field K] (k : ℕ) :
    Reps1 K k ≃ {x : Matrix (Ix k) (Ix k) K // IsNilpotent x} where
  toFun X := ⟨op (asObj X),by simpa [op,asObj] using X.property.2 1 one_pos (fun _ => a0)⟩
  invFun x := ⟨fun _ => x.val,fun _ _ _ h =>
    (h.elim (fun e => e (Subsingleton.elim _ _)) (fun e => e (Subsingleton.elim _ _))).elim,by
    intro l hl w
    obtain ⟨m,hm⟩ := x.property
    have he : IsNilpotent (x.val ^ l) := ⟨m,by
      rw [← pow_mul,mul_comm,pow_mul,hm,zero_pow hl.ne']⟩
    simpa [List.ofFn_const] using he⟩
  left_inv X := Subtype.ext (funext fun a => (op_all (asObj X) a).symm)
  right_inv x := rfl

lemma Port.dia_nil {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (P : Port d I) (x : ∀ i, Matrix (I i) (I i) K) :
    IsNilpotent (P.dia x) ↔ ∀ i, IsNilpotent (x i) := by
  rw [← nil_pi]
  refine ⟨?_,fun h => h.map (P.dhi K)⟩
  rintro ⟨k,hk⟩
  refine ⟨k,?_⟩
  have hz : P.dhi K (x^k)=0 := by rw [map_pow]; exact hk
  funext i
  have he := P.get_dia (x^k) i
  change P.dia (x^k)=0 at hz
  rw [hz] at he
  simpa [Port.get] using he.symm

set_option maxHeartbeats 600000 in
def Port.nt {I : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (P : Port d I) (K : Type) [Field K] :
    (∀ i, {x : Matrix (I i) (I i) K // IsNilpotent x}) ≃ NT K d where
  toFun x := ⟨_,P.gd (fun i => (x i).val),(P.dia_nil _).mpr fun i => (x i).property⟩
  invFun y := by
    let x i := P.get i i y.val
    have he : P.dia x = y.val := P.dia_get y.val y.property.1
    have hh := (P.dia_nil x).mp (by rw [he]; exact y.property.2)
    exact fun i => ⟨_,hh i⟩
  left_inv x := funext fun i => Subtype.ext (P.get_dia (fun j => (x j).val) i)
  right_inv y := by
    apply Subtype.ext
    change P.dia (fun i => P.get i i y.val) = y.val
    exact P.dia_get _ y.property.1

def ntEquiv (K : Type) [Field K] (d : Dimensions n) : Tup K d ≃ NT K d :=
  (Equiv.piCongrRight fun i => nm K (d i)).trans ((pc d).nt K)
end Jordan

namespace Jordan
open Obj
abbrev good (A : Fin n → Fin n → ℕ) (z : RepMatrix d K) :=
  {M : Reps K A d // ∀ a, z*M.val a = M.val a*z}

def swapPair (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    (Σ M : Reps K A d, {x : (asObj M).E // IsNilpotent x}) ≃
      (Σ z : NT K d, good A z.val) where
  toFun x :=
    ⟨⟨x.2.val.val,(okE x.2.val).1,x.2.property.map (asObj x.1).E.val⟩,⟨x.1,(okE x.2.val).2⟩⟩
  invFun y :=
    let M := asObj y.2.val
    let t : M.E := ⟨y.1.val,memEnd.mpr ⟨y.1.property.1,y.2.property⟩⟩
    ⟨y.2.val,⟨t,by
      obtain ⟨l,hl⟩ := y.1.property.2
      refine ⟨l,Subtype.ext ?_⟩
      change M.E.val (t^l) = 0
      rw [map_pow]; exact hl⟩⟩
  left_inv x := rfl
  right_inv y := rfl

open scoped Classical in
lemma swap_sum (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    (∑ M : Reps K A d, amount (IsNilpotent (R := (asObj M).E))) =
      ∑ X : Tup K d, (Nat.card (good A (ntEquiv K d X).val) : ℚ) := by
  unfold amount
  rw [← Nat.cast_sum,← Nat.card_sigma,Nat.card_congr (swapPair K A d),Nat.card_sigma,Nat.cast_sum]
  exact (Equiv.sum_comp (ntEquiv K d) (fun z => (Nat.card (good A z.val):ℚ))).symm
end Jordan

namespace Jordan
open Obj
variable {X : Fin n → O K} (P : Port d (fun i => Coordinates (X i).d))

lemma ok_put {i j : Fin n} (x : (X j).Mat (X i)) :
    let z := P.dia (fun i => op (X i))
    z * P.put x = P.put x * z ↔ ok (Y := X j) (X := X i) x := by
  dsimp only
  rw [hom_iff,Port.dia_put,Port.put_dia]
  constructor
  · intro h
    simpa only [Port.get_put] using congrArg (P.get j i) h.symm
  exact fun h => congrArg (P.put (i := j) (j := i)) h.symm

def solEquiv (A : Fin n → Fin n → ℕ) :
    {x : Sol A X // IsNilpotentRepresentation (P.mat (arr x))} ≃
      good A (P.dia (fun i => op (X i))) where
  toFun x := ⟨⟨_,P.isRep (arr x.val),x.property⟩,fun a => (ok_put P _).mpr (x.val a).ok⟩
  invFun y :=
    let g (a : Arrow A) := P.get a.2.1 a.1 (y.val.val a)
    have hg (a) : P.put (g a) = y.val.val a := P.put_get _ (y.val.property.1 a)
    let f : Sol A X := fun a => ⟨g a,(ok_put P (i := a.1) (j := a.2.1) (g a)).mp (by
      rw [hg]; exact y.property a)⟩
    ⟨f,by rw [show P.mat (arr f) = y.val.val from funext hg]; exact y.val.property.2⟩
  left_inv x := Subtype.ext (funext fun a => Subtype.ext (P.get_put (x.val a).val))
  right_inv y := Subtype.ext (Subtype.ext (funext fun a => P.put_get _ (y.val.property.1 a)))

def stdEquiv (K : Type) [Field K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    {x : AB K A (fun i => Fin (d i)) // IsNilpotentRepresentation ((std d).mat x)} ≃
      Reps K A d where
  toFun x := ⟨_,(std d).isRep x.val,x.property⟩
  invFun y :=
    let f (a : Arrow A) := (std d).get a.2.1 a.1 (y.val a)
    have he : (std d).mat f = y.val := funext fun a => (std d).put_get _ (y.property.1 a)
    ⟨f,by rw [he]; exact y.property.2⟩
  left_inv x := Subtype.ext (funext fun a => (std d).get_put (x.val a))
  right_inv y := Subtype.ext (funext fun a => (std d).put_get _ (y.property.1 a))

end Jordan

lemma prodZ {x : ℚ} (h : x ≠ 0) {I : Type} {s : Finset I} {f : I → ℤ} :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ h,ih]

namespace Jordan
open Obj Finset
variable {D : ℕ} {m : Fin D → Dimensions n} {X : Fin n → O K}

def exponent (A : Fin n → Fin n → ℕ) (m : Fin D → Dimensions n) :=
  ∑ a : Arrow A, extra (row m a.2.1) (row m a.1)

lemma split_amount (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (m : Fin D → Dimensions n) :
    amount (fun g : splitSol A K m => ∀ l, IsNilpotentRepresentation ((std (m l)).mat (g l))) =
      ∏ l, (Nat.card (Reps K A (m l)):ℚ) := by
  let e : {g : splitSol A K m // ∀ l, IsNilpotentRepresentation ((std (m l)).mat (g l))} ≃
      (∀ l, Reps K A (m l)) :=
    Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun l => stdEquiv K A (m l))
  rw [amount,Nat.card_congr e,Nat.card_pi,Nat.cast_prod]

lemma sol_ratio [Fintype K] (A : Fin n → Fin n → ℕ)
    (U : ∀ i, Blocks (X i) (chains K D) (row m i)) :
    (Nat.card (Sol A X):ℚ) = (Fintype.card K:ℚ) ^ exponent A m * Nat.card (splitSol A K m) := by
  have hp : (Fintype.card K:ℚ) ≠ 0 := by positivity
  rw [Sol,Nat.card_pi,splitSol,Nat.card_pi,Nat.cast_prod,Nat.cast_prod,exponent,
    ← prodZ hp]
  simp only [AB,Nat.card_pi,Nat.cast_prod]
  rw [prod_comm (s := (univ : Finset (Fin D))),← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  simp only [hom_num (U a.2.1) (U a.1),rect_card,Nat.cast_pow,prod_pow_eq_pow_sum]
  rw [extra,zpow_sub₀ hp,zpow_natCast,zpow_natCast]
  unfold diagDim row
  simp_rw [mul_comm (m _ a.1)]
  exact (div_mul_cancel₀ _ (by positivity)).symm

set_option maxHeartbeats 800000 in
lemma good_count [Fintype K] (A : Fin n → Fin n → ℕ) (Y : Tup K d)
    (U : ∀ i, Blocks (each Y i) (chains K D) (row m i))
    (hd : ∀ i, d i ≤ D) :
    (Nat.card (good A (ntEquiv K d Y).val):ℚ) =
      (Fintype.card K:ℚ) ^ exponent A m * ∏ l, (Nat.card (Reps K A (m l)):ℚ) := by
  have he := portion (allProj (A := A) U) (all_onto U)

    (fun x => IsNilpotentRepresentation ((pc d).mat (arr x)))
    (fun g => ∀ l, IsNilpotentRepresentation ((std (m l)).mat (g l)))
    (fun x => sol_nil (A := A) (X := each Y) (m := m) (pc d) U (fun i _ => hd i) x)
  rw [split_amount,sol_ratio A U] at he
  have hp : (Nat.card (splitSol A K m):ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := splitSol A K m)).ne'
  have hc := Nat.card_congr (solEquiv (X := each Y) (pc d) A)
  unfold amount at he
  rw [hc] at he
  apply mul_right_cancel₀ hp
  refine he.trans ?_
  ring
end Jordan

open Finset
variable {D : ℕ}

def pile (m : Fin D → Dimensions n) : Dimensions n := ∑ l, (l.val+1) • m l
abbrev Layers (D : ℕ) (d : Dimensions n) := {m : Fin D → Dimensions n // pile m = d}

lemma pile_le (m : Fin D → Dimensions n) (l : Fin D) : m l ≤ pile m := by
  exact le_trans (show m l ≤ (l.val+1) • m l from
    fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (single_le_sum (f := fun l : Fin D => (l.val+1) • m l) (fun _ _ => bot_le) (mem_univ l))

instance layersFinite : Finite (Layers D d) := by
  let f (m : Layers D d) (l : Fin D) (i : Fin n) : Fin (d i+1) :=
    ⟨m.val l i,Nat.lt_succ_of_le ((pile_le m.val l i).trans_eq (congrFun m.property i))⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext (funext fun l => funext fun i =>
    congrArg Fin.val (congrFun (congrFun he l) i)))

instance layersFintype : Fintype (Layers D d) := Fintype.ofFinite _

/- In the second computation of H, a layer records the multiplicity vector
of all Jordan blocks of one length. The diagonal contributions are already
counted by the volume at each layer. -/
def layerPower (A : Fin n → Fin n → ℕ) (m : Fin D → Dimensions n) : ℤ :=
  (∑ l, ∑ k, (min (l.val+1) (k.val+1) : ℕ) * twist A (m l) (m k)) -
    ∑ l, twist A (m l) (m l)

def hua (q : ℕ) (A : Fin n → Fin n → ℕ) (V : Dimensions n → ℚ) (D : ℕ) (d : Dimensions n) :=
  ∑ m : Layers D d, (q:ℚ)^layerPower A m.val * ∏ l, V (m.val l)

namespace Jordan
open Obj Finset

lemma row_dim (K : Type) [Field K] (m : Fin D → Dimensions n) (i : Fin n) (j : Fin 1) :
    dimB (chains K D) (row m i) j = pile m i := by
  simp only [dimB,pile,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun k _ => Nat.mul_comm (m k i) (k.val+1)

lemma jnormal [Finite K] (X : Tup K d) (hd : ∀ i, d i ≤ D) :
    ∃ m : Layers D d, Nonempty (∀ i, Blocks (each X i) (chains K D) (row m.val i)) := by
  choose f hf using fun i => label (jcover (D := D)) (pieces (each X i)).some (fun _ => hd i)
  let m : Fin D → Dimensions n := fun l i => f i l
  have h : pile m = d := funext fun i => (row_dim K m i 0).symm.trans
    (congrFun (hf i).some.dim.symm 0)
  exact ⟨⟨m,h⟩,⟨fun i => (hf i).some⟩⟩

lemma jcoords (K : Type) [Field K] (m : Layers D d) :
    ∃ Y : Tup K d, Nonempty (∀ i, Blocks (each Y i) (chains K D) (row m.val i)) := by
  have h (i : Fin n) : dimB (chains K D) (row m.val i) = fun _ => d i :=
    funext fun j => (row_dim K m.val i j).trans (congrFun m.property i)
  choose Y hY using fun i => coords (chains K D) ⟨_,h i⟩
  exact ⟨Y,⟨fun i => (hY i).some⟩⟩

lemma gl_card (K : Type) [Field K] [Fintype K] (d : Dimensions n) :
    (Nat.card (G K d) : ℚ) = ∏ i, gl K (d i) := by
  rw [Nat.card_congr (gEquiv K d),Nat.card_pi,Nat.cast_prod]
  exact prod_congr rfl fun i _ => congrArg Nat.cast (Nat.card_congr (unitsEquiv _))

open scoped Classical in
lemma each_card [Fintype K] (X : Tup K d) :
    (Nat.card (G K d) : ℚ) =
      ∑ Y : Tup K d, ∏ i, (Nat.card (tpt (X i) (Y i)) : ℚ) := by
  classical
  let e : (Σ Y : Tup K d, ∀ i, tpt (X i) (Y i)) ≃ (∀ i, Σ Z, tpt (X i) Z) :=
    ⟨fun y i => ⟨y.1 i,y.2 i⟩,fun z => ⟨fun i => (z i).1,fun i => (z i).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := Nat.card_congr (e.trans (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ (forget_bij (X i))))
  rw [Nat.card_sigma,Nat.card_pi] at h
  simp only [← Nat.cast_prod,← Nat.card_pi,← Nat.cast_sum]
  rw [h,Nat.cast_prod,gl_card]
  simp only [gl_card,
    Fintype.prod_unique]
end Jordan

namespace Jordan
lemma twist_sum (A : Fin n → Fin n → ℕ) (b c : Dimensions n) : twist A b c =
    (∑ a : Arrow A, (b a.1:ℤ) * c a.2.1) - ∑ i, (b i:ℤ) * c i := by
  simp [twist,Arrow,Fintype.sum_sigma,mul_assoc]

lemma exponent_eq (A : Fin n → Fin n → ℕ) (m : Fin D → Dimensions n) :
    exponent A m - ∑ i, extra (row m i) (row m i) = layerPower A m := by
  have e (i j) : extra (row m j) (row m i) =
      (∑ l, ∑ k, ((min (l.val+1) (k.val+1) : ℕ):ℤ) * (m l i * (m k j:ℤ))) -
      ∑ l, (m l i:ℤ) * m l j := by
    rw [extra,hdim,diagDim,sum_comm]
    simp only [row,Nat.cast_sum,Nat.cast_mul,min_comm,mul_comm,mul_assoc]
  simp only [layerPower,twist_sum,mul_sub,mul_sum,sum_sub_distrib,exponent,e]
  have eq {I : Type} [Fintype I] (u v : I → Fin n) :
      (∑ i, ∑ l, ∑ k, ((min (l.val+1) (k.val+1) : ℕ):ℤ) *
        (m l (u i) * (m k (v i):ℤ))) =
        ∑ l, ∑ k, ∑ i, ((min (l.val+1) (k.val+1) : ℕ):ℤ) *
        (m l (u i) * (m k (v i):ℤ)) := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_comm
  rw [eq (fun a : Arrow A => a.1) (fun a => a.2.1),eq (fun i : Fin n => i) (fun i => i),
    sum_comm (s := (univ : Finset (Arrow A))),sum_comm (s := (univ : Finset (Fin n)))]
  ring
end Jordan

namespace Jordan
open Obj Finset

lemma share [Fintype K] {m : Layers D d} (A : Fin n → Fin n → ℕ) (X Y : Tup K d)
    (U : ∀ i, Blocks (each X i) (chains K D) (row m.val i))
    (V : ∀ i, Blocks (each Y i) (chains K D) (row m.val i)) (hd : ∀ i, d i ≤ D) :
    (Nat.card (good A (ntEquiv K d X).val):ℚ) =
    (Fintype.card K:ℚ)^layerPower A m.val * (∏ l, vol K A (m.val l)) *
      ∏ i, (Nat.card (tpt (Y i) (X i)):ℚ) := by
  have h (i) : (Nat.card (tpt (Y i) (X i)):ℚ) =
      (Fintype.card K:ℚ)^extra (row m.val i) (row m.val i) * ∏ l, gl K (m.val l i) :=
    (tpt_card _ _ ((V i).iso (U i)).choose).trans (aut_num (U i) (fun _ => hd i))
  have hp : (Fintype.card K:ℚ) ≠ 0 := by positivity
  have hn : (∏ l, ∏ i, gl K (m.val l i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => aut_ne _
  rw [good_count A X U hd,← exponent_eq]
  simp only [h,vol,gl_card,prod_div_distrib,prod_mul_distrib,prodZ hp,zpow_sub₀ hp]
  rw [prod_comm (s := (univ : Finset (Fin n)))]
  field_simp

theorem hua_count (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ)
    (hd : ∀ i, d i ≤ D) :
    volumeH K A d = hua (Fintype.card K) A (vol K A) D d := by
  classical
  choose R hR using jcoords (D := D) (d := d) K
  unfold volumeH hua
  rw [swap_sum,div_eq_iff (by exact_mod_cast (Nat.card_pos (α := G K d)).ne'),sum_mul]
  conv => rhs; arg 2; ext m; rw [each_card (R m),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  obtain ⟨m,⟨U⟩⟩ := jnormal X hd
  rw [sum_eq_single m]
  · exact share (m := m) A X (R m) U (hR m).some hd
  · intro j _ hj
    suffices hz : ∃ i, IsEmpty (tpt (R j i) (X i)) by
      obtain ⟨i,hi⟩ := hz
      rw [prod_eq_zero (mem_univ i) (by simp),mul_zero]
    by_contra h
    apply hj
    apply Subtype.ext
    funext l i
    have s := (not_isEmpty_iff.mp (fun hi => h ⟨i,hi⟩ : ¬ IsEmpty (tpt (R j i) (X i)))).some
    exact congrFun (unique jtypes ((hR j).some i) (U i) ⟨s,mul_eq_one_comm.mp s.ri⟩) l
  simp
end Jordan

namespace Ser
open Finset
variable {q : ℕ} {W : ℕ → ℚ}

lemma pq (h : 1 < q) (n : ℕ) : (q:ℚ)^(n+1)-1 ≠ 0 :=
  (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast h : (1:ℚ)<q) (Nat.succ_ne_zero n))).ne'

lemma wt_step (hq : 1 < q) (k : ℕ) :
    ((q:ℚ)^(k+1)-1)*wt q 1 (k+1) = -wt q 1 k := by
  rw [wt,prod_range_succ,one_mul,show 1-(q:ℚ)^(k+1) = -((q:ℚ)^(k+1)-1) by ring]
  have hn := pq hq k
  unfold wt
  field_simp

lemma cancel_W (h : LoopRec q 1 W) (k : ℕ) :
    (∑ i ∈ range (k+1+1), W i * wt q 1 (k+1-i)) = 0 := by
  rw [sum_range_succ,Nat.sub_self,show wt q 1 0 = 1 by simp [wt],mul_one,
    h.2.2 one_ne_zero (k+1) (by omega)]
  simp

lemma W_step (hq : 1 < q) (h : LoopRec q 1 W) (k : ℕ) :
    ((q:ℚ)^(k+1)-1)*W (k+1) = (q:ℚ)^k*W k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let L (i : ℕ) := ((q:ℚ)^i-1)*W i*wt q 1 (k+1-i)
    let R (i : ℕ) := (q:ℚ)^i*W i*wt q 1 (k-i)
    have he (i) (hi : i ∈ range (k+1)) :
        ((q:ℚ)^(k+1)-1)*(W i*wt q 1 (k+1-i)) = L i - R i := by
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold L R
      rw [show k+1-i=k-i+1 by omega,show (q:ℚ)^(k+1) = q^i*(q:ℚ)^(k-i+1) by
        rw [← pow_add,show i+(k-i+1)=k+1 by omega]]
      linear_combination (q:ℚ)^i * W i * wt_step hq (k-i)
    have hz := congrArg (((q:ℚ)^(k+1)-1) * ·) (cancel_W h k)
    rw [sum_range_succ,mul_add,mul_sum,sum_congr rfl he,sum_sub_distrib,
      sum_range_succ' L,sum_range_succ R] at hz
    have he' (i) (hi : i ∈ range k) : L (i+1) = R i := by
      unfold L R
      rw [ih i (mem_range.mp hi),Nat.succ_sub_succ_eq_sub]
    rw [sum_congr rfl he'] at hz
    simp only [show L 0 = 0 by simp [L],show R k = (q:ℚ)^k*W k by simp [R,wt],
      Nat.sub_self,show wt q 1 0 = 1 by simp [wt]] at hz
    linarith
end Ser

/- Coefficientwise logarithmic derivative, stated after clearing the series
denominator. Only finitely many labels occur at each bounded degree. -/
def DLog {R : Type} [CommRing R] (W L : ℕ → R) :=
  ∀ n : ℕ, (n:R)*W n = ∑ k ∈ range n, L k * W (n-(k+1))

namespace Ser
open Finset
variable {q : ℕ} {W : ℕ → ℚ}

lemma W_sum (hq : 1 < q) (h : LoopRec q 1 W) (k : ℕ) :
    (∑ i ∈ range (k+1), W i) = (q:ℚ)^k*W k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,← W_step hq h k]; ring

lemma W_log (hq : 1 < q) (h : LoopRec q 1 W) :
    DLog W (fun i => ((q:ℚ)^(i+1)-1)⁻¹) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let L (i : ℕ) := ((q:ℚ)^(i+1)-1)⁻¹
    let R (i : ℕ) := (q:ℚ)^n*(L i * W (n-(i+1)))
    let f (i : ℕ) := ((q:ℚ)^(n+1)-1)*(L i*W (n-i))
    have he (i) (hi : i ∈ range n) : f i = W (n-i)+R i := by
      have hil := mem_range.mp hi
      let j := n-(i+1)
      have hj : n-i = j+1 := by unfold j; omega
      have ht : (q:ℚ)^(n+1)-1 = (q^(i+1)-1)+(q:ℚ)^(i+1)*(q^(j+1)-1) := by
        rw [mul_sub,← pow_add,show i+1+(j+1) = n+1 by omega]; ring
      have hn : (q:ℚ)^n = (q:ℚ)^(i+1)*q^j := by
        rw [← pow_add,show i+1+j=n by omega]
      unfold f R
      rw [hj,ht,hn,add_mul,← mul_assoc,show ((q:ℚ)^(i+1)-1)*L i=1 from
        mul_inv_cancel₀ (pq hq i),one_mul]
      linear_combination (q:ℚ)^(i+1)*L i * W_step hq h j
    have hf : f n = W (n-n) := by
      unfold f L; rw [← mul_assoc,mul_inv_cancel₀ (pq hq n),one_mul]
    apply mul_left_cancel₀ (pq hq n)
    simp only [Nat.succ_sub_succ_eq_sub,Finset.mul_sum]
    change _ = ∑ i ∈ range (n+1), f i
    rw [sum_range_succ f,hf,sum_congr rfl he,sum_add_distrib,add_right_comm,
      ← sum_range_succ (fun i => W (n-i))]
    have hsum : (∑ i ∈ range (n+1), W (n-i)) = (q:ℚ)^n*W n := by
      simpa using (sum_range_reflect W (n+1)).trans (W_sum hq h n)
    rw [hsum,show (∑ i ∈ range n, R i) = (q:ℚ)^n*(n*W n) by rw [ih,mul_sum]]
    push_cast
    linear_combination (n+1:ℚ)*W_step hq h n

end Ser
def size (d : Dimensions n) := ∑ i, d i

lemma size_add (d e : Dimensions n) : size (d+e) = size d + size e := by
  simp [size,Finset.sum_add_distrib]

namespace Ser
open Finset
variable {I : Type} [Fintype I] {u : I → Dimensions n}
  {R : Type} [CommRing R]

def liftW (u : I → Dimensions n) (m : I → ℕ) := ∑ i, m i • u i

lemma size_lift (u : I → Dimensions n) (m : I → ℕ) :
    size (liftW u m) = ∑ i, m i * size (u i) := by
  simp only [size,liftW,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]

lemma size_pos {d : Dimensions n} (hd : d ≠ 0) : 0 < size d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,Nat.pos_of_ne_zero hi⟩

lemma bound (hu : ∀ i, u i ≠ 0) (m : I → ℕ) : (∑ i, m i) ≤ size (liftW u m) := by
  rw [size_lift]
  exact sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (size_pos (hu i))

open scoped Classical in
def bins (u : I → Dimensions n) (d : Dimensions n) :=
  (Fintype.piFinset (fun _ : I => range (size d+1))).filter fun m => liftW u m = d

lemma counted (hu : ∀ i, u i ≠ 0) {m : I → ℕ} (he : liftW u m = d) (i : I) :
    m i ≤ size d :=
  (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((bound hu m).trans_eq (congrArg size he))

lemma mem_bins (hu : ∀ i, u i ≠ 0) {m : I → ℕ} : m ∈ bins u d ↔ liftW u m = d := by
  classical
  simp only [bins,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]
  exact and_iff_right_of_imp (counted hu)

def projectSum (u : I → Dimensions n) (f : (I → ℕ) → R) (d : Dimensions n) :=
  ∑ m ∈ bins u d, f m

def cf (u : I → Dimensions n) (W : I → ℕ → R) :=
  projectSum u (fun m => ∏ i, W i (m i))

lemma bumpW [DecidableEq I] (u : I → Dimensions n) (m : I → ℕ) (i : I) (k : ℕ) :
    liftW u (Function.update m i (m i+k)) = liftW u m + k • u i := by
  rw [liftW,liftW,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => m j • u j) (mem_univ i),Function.update_self,add_smul,add_assoc]
  exact congrArg (· + _) (sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

lemma bump_mem [DecidableEq I] (hu : ∀ i, u i ≠ 0) (m : I → ℕ) (i : I) (k : ℕ) :
    Function.update m i (m i+k) ∈ bins u d ↔
      k • u i ≤ d ∧ m ∈ bins u (d-k • u i) := by
  rw [mem_bins hu,bumpW,mem_bins hu]
  constructor
  · intro h
    rw [← h]
    simp
  rintro ⟨hle,he⟩
  rw [he,tsub_add_cancel_of_le hle]
end Ser

namespace Ser
open Finset
variable {I : Type} [Fintype I] {u : I → Dimensions n}
  {R : Type} [CommRing R] {W L : I → ℕ → R}

open scoped Classical in
def below (F : Dimensions n → R) (d b : Dimensions n) := if b ≤ d then F (d-b) else 0

lemma take_out [DecidableEq I] (hu : ∀ i, u i ≠ 0) (W : I → ℕ → R) (i : I) (k : ℕ) :
    (∑ m ∈ bins u d with k ≤ m i,
      W i (m i-k) * ∏ j ∈ univ.erase i, W j (m j)) =
        below (cf u W) d (k • u i) := by
  classical
  let cut (m : I → ℕ) := Function.update m i (m i-k)
  let put (m : I → ℕ) := Function.update m i (m i+k)
  have hc (m) (hm : k ≤ m i) : put (cut m) = m := by
    simp [put,cut,Nat.sub_add_cancel hm]
  have he (m : I → ℕ) (hm : m ∈ bins u d ∧ k ≤ m i) :
      k • u i ≤ d ∧ cut m ∈ bins u (d-k • u i) :=
    (bump_mem hu _ i k).mp (by rw [show Function.update (cut m) i (cut m i+k) = m from hc m hm.2]; exact hm.1)
  rw [below]
  split
  next hl =>
    refine sum_bij' (fun m _ => cut m) (fun m _ => put m)
      (fun m hm => (he m (mem_filter.mp hm)).2)
      (fun m hm => mem_filter.mpr ⟨(bump_mem hu _ i k).mpr ⟨hl,hm⟩,by simp [put]⟩)
      (fun m hm => hc m (mem_filter.mp hm).2) (fun m _ => by simp [cut,put]) ?_
    intro m _
    rw [← mul_prod_erase _ (fun j => W j (cut m j)) (mem_univ i)]
    simp only [cut,Function.update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  next hl => exact sum_eq_zero fun m hm => (hl (he m (mem_filter.mp hm)).1).elim

lemma deriv (hu : ∀ i, u i ≠ 0) (h : ∀ i, DLog (W i) (L i)) (d : Dimensions n) :
    (size d:R)*cf u W d = ∑ i, (size (u i):R) *
      ∑ k ∈ range (size d), L i k * below (cf u W) d ((k+1) • u i) := by
  classical
  change (size d:R) * (∑ m ∈ bins u d, ∏ i, W i (m i)) = _
  rw [mul_sum]
  have hd (m) (hm : m ∈ bins u d) : (size d:R) = ∑ i, (size (u i):R) * (m i:R) := by
    rw [← (mem_bins hu).mp hm,size_lift,Nat.cast_sum]
    simp [mul_comm]
  simp_rw [← take_out hu W]
  simp only [mul_sum,sum_filter,mul_ite,mul_zero]
  conv => rhs; arg 2; ext i; rw [sum_comm]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun m hm => ?_
  rw [hd m hm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ (fun j => W j (m j)) (mem_univ i),mul_assoc,← mul_assoc (m i:R),h i,
    sum_mul,mul_sum,← sum_filter]
  have he : {k ∈ range (size d) | k+1 ≤ m i} = range (m i) := by
    ext k; simp only [mem_filter,mem_range]
    have := counted hu ((mem_bins hu).mp hm) i
    omega
  rw [he]
  exact sum_congr rfl fun k _ => by ring
end Ser

namespace Ser
open Finset
variable {I : Type} [Fintype I] {u : I → Dimensions n}
  {W : I → ℕ → ℚ} {s : I → ℕ} {q : ℕ}

open scoped Classical in
def terms (d : Dimensions n) :=
  (Icc 1 (size d) ×ˢ (box d).erase 0).filter fun t => t.1 • t.2 ≤ d

lemma size_smul (k : ℕ) (b : Dimensions n) : size (k • b) = k * size b := by
  simp [size,Finset.mul_sum]

lemma size_le {b : Dimensions n} (h : b ≤ d) : size b ≤ size d :=
  sum_le_sum fun i _ => h i

lemma mem_terms {t : ℕ × Dimensions n} :
    t ∈ terms d ↔ 0<t.1 ∧ t.2 ≠ 0 ∧ t.1 • t.2 ≤ d := by
  classical
  simp only [terms,mem_filter,mem_product,mem_Icc,mem_erase,mem_box]
  refine ⟨fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩,fun ⟨hp,hn,hl⟩ =>
    ⟨⟨⟨hp,?_⟩,hn,fun i => (Nat.le_mul_of_pos_left _ hp).trans (hl i)⟩,hl⟩⟩
  have h := size_le hl
  rw [size_smul] at h
  exact (Nat.le_mul_of_pos_right _ (size_pos hn)).trans h

lemma shrink {t : ℕ × Dimensions n} (ht : t ∈ terms d) (h : t ≠ (1,d)) :
    size t.2 < size d := by
  obtain ⟨hp,hn,hl⟩ := mem_terms.mp ht
  by_cases e : t.1=1
  · rw [e,one_smul] at hl
    have hh : t.2 ≠ d := fun he => h (Prod.ext e he)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
    exact sum_lt_sum (fun j _ => hl j) ⟨i,mem_univ _,lt_of_le_of_ne (hl i) hi⟩
  have hh := size_le hl
  rw [size_smul] at hh
  exact (lt_mul_of_one_lt_left (size_pos hn) (by omega)).trans_le hh

def summand (q : ℕ) (H : Dimensions n → ℚ) (d : Dimensions n) (t : ℕ × Dimensions n) :=
  (size t.2:ℚ) * ((q:ℚ)^t.1-1)⁻¹ * H (d-t.1 • t.2)

lemma vec_cancel {s : ℕ} (hs : 0 < s) {x y : Dimensions n} (h : s • x = s • y) : x=y :=
  funext fun j => Nat.eq_of_mul_eq_mul_left hs (congrFun h j)

lemma rec_label (q s : ℕ) (H : Dimensions n → ℚ) (d b : Dimensions n) (hs : 0 < s)
    (hb : b ≠ 0) (a : Dimensions n) (ha : b = s • a) :
    (size b:ℚ) * (∑ k ∈ range (size d), (((q:ℚ)^s)^(k+1)-1)⁻¹ * below H d ((k+1) • b)) =
    ∑ t ∈ terms d, (if s ∣ t.1 ∧ b = s • t.2 then (s:ℚ) else 0) * summand q H d t := by
  classical
  simp only [mul_sum,below,mul_ite,ite_mul,mul_zero,zero_mul,← sum_filter]
  refine sum_bij (fun k _ => ((k+1)*s,a)) ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_terms.mpr ⟨Nat.mul_pos (Nat.succ_pos _) hs,
      fun h => hb (by change a = 0 at h; rw [ha,h,smul_zero]),?_⟩,dvd_mul_left _ _,ha⟩
    rw [mul_smul,← ha]
    exact (mem_filter.mp hk).2
  · exact fun k _ j _ he => Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hs (Prod.mk.inj he).1)
  · rintro ⟨l,c⟩ ht
    obtain ⟨ht,⟨k,hk⟩,he⟩ := mem_filter.mp ht
    change l = s*k at hk
    obtain ⟨hp,_,hl⟩ := mem_terms.mp ht
    change 0 < l at hp
    have hca : c=a := vec_cancel hs (he.symm.trans ha)
    subst c
    cases k with
    | zero => simp [hk] at hp
    | succ k =>
      have hle := (mem_Icc.mp (mem_product.mp (mem_filter.mp ht).1).1).2
      change l ≤ size d at hle
      rw [mul_comm] at hk
      refine ⟨k,mem_filter.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_right _ hs).trans (hk ▸ hle)),?_⟩,
        Prod.ext hk.symm rfl⟩
      change l • a ≤ d at hl
      rwa [ha,← mul_smul,← hk]
  intro k _
  simp only [summand,ha,size_smul,Nat.cast_mul,mul_smul,← pow_mul,mul_comm s (k+1)]
  ring
end Ser

namespace Ser
open Finset
variable {I : Type} [Fintype I] {u : I → Dimensions n}
  {W : I → ℕ → ℚ} {s : I → ℕ} {q : ℕ}

lemma assemble (hu : ∀ i, u i ≠ 0) (hs : ∀ i, 0<s i) (ha : ∀ i, ∃ a, u i = s i • a)
    (hw : ∀ i, DLog (W i) (fun k => (((q:ℚ)^s i)^(k+1)-1)⁻¹))
    (d : Dimensions n) (H : Dimensions n → ℚ) (hH : ∀ b ≤ d, H b = cf u W b)
    (A : ℕ × Dimensions n → ℚ)
    (hv : ∀ t ∈ terms d, A t = ∑ i, if s i ∣ t.1 ∧ u i = s i • t.2 then (s i:ℚ) else 0) :
    (size d:ℚ)*H d = ∑ t ∈ terms d, A t * summand q H d t := by
  classical
  rw [hH _ le_rfl,deriv hu hw]
  have he (i) := rec_label q (s i) (cf u W) d (u i) (hs i) (hu i) _ (ha i).choose_spec
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [hv _ ht,sum_mul,summand,summand,hH _ tsub_le_self]
end Ser

namespace Obj
open Ser Finset
variable {X : Obj K A} {I : Type} [Fintype I] {F : I → Obj K A} [Fintype K]

lemma divides_dim (hx : X.Ind) : ∃ a, X.d = rdeg X.a • a := by
  let := nontriv hx.1
  let : Field (Resid X.E) := hx.2.field.toField
  let : Finite (Resid X.E) := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ring.jacobson X.E))
  let U := (pieces (X.extK (Resid X.E))).some
  have h := abs_card hx U
  rw [if_pos (show rdeg X.a ∣ Module.finrank K (Resid X.E) from dvd_refl _)] at h
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp ((rdeg_pos hx).trans_eq h.symm : 0 <
    Nat.card {i // Nonempty (Char (U.y i))})).1
  exact ⟨_,(lift_dim hx ⟨U.ind i.val,i.property⟩ (U.s i.val)).2⟩

lemma nz_label (T : Types F) (i : I) : (F i).d ≠ 0 := by
  obtain ⟨j,hj⟩ := (T.ind i).1
  exact fun h => hj.ne' (congrFun h j)

abbrev partsW (F : I → Obj K A) (i : I) (k : ℕ) :=
  mass (Matrix (Fin k) (Fin k) (Resid (F i).E))

lemma as_cf (T : Types F) (H : Cover F d) (b : Dimensions n) (hb : b ≤ d) :
    volumeH K A b = cf (fun i => (F i).d) (partsW F) b := by
  classical
  have hc : Cover F b := fun Y hy => H Y (hy.trans hb)
  have := finite_mult T hc
  let := Fintype.ofFinite (Mult F b)
  rw [orbitH T hc]
  refine sum_bij' (fun m _ => m.val)
    (fun m hm => ⟨m,(mem_bins (nz_label T)).mp hm⟩)
    (fun m _ => (mem_bins (nz_label T)).mpr m.property) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def MatLog := ∀ (L : Type) [Field L] [Fintype L],
  DLog (fun k => mass (Matrix (Fin k) (Fin k) L)) (fun k => ((Fintype.card L:ℚ)^(k+1)-1)⁻¹)

lemma parts_log (hm : MatLog) (T : Types F) (i : I) :
    DLog (partsW F i) (fun k => (((Fintype.card K:ℚ)^rdeg (F i).a)^(k+1)-1)⁻¹) := by
  let := nontriv (T.ind i).1
  let : Field (Resid (F i).E) := (T.ind i).2.field.toField
  let : Finite (Resid (F i).E) := Finite.of_surjective _
    (Ideal.Quotient.mk_surjective (I := Ring.jacobson (F i).E))
  let := Fintype.ofFinite (Resid (F i).E)
  let : Module.Finite K (Resid (F i).E) := Module.Finite.of_finite
  have he : Fintype.card (Resid (F i).E) = Fintype.card K ^ rdeg (F i).a :=
    Module.card_eq_pow_finrank (K := K) (V := Resid (F i).E)
  have hh := hm (Resid (F i).E)
  rw [he,Nat.cast_pow] at hh
  exact hh

lemma total_rec (hm : MatLog) (B : ℕ × Dimensions n → ℚ)
    (hv : ∀ t ∈ terms d, ∀ (L : Type) [Field L] [Fintype L] [Algebra K L],
      Module.finrank K L = t.1 → B t = absCount L A t.2) :
    (size d:ℚ)*volumeH K A d =
      ∑ t ∈ terms d, B t * summand (Fintype.card K) (volumeH K A) d t := by
  classical
  let := Fintype.ofFinite (Labels K A d)
  let F := repOf (K := K) (A := A) (d := d)
  have T : Types F := types
  have H : Cover F d := cover
  refine assemble (nz_label T) (fun i => rdeg_pos (T.ind i)) (fun i => divides_dim (T.ind i))
    (parts_log hm T) d _ (as_cf T H) B ?_
  intro t ht
  let ⟨p,hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero t.1 := ⟨(mem_terms.mp ht).1.ne'⟩
  let L := FiniteField.Extension K p t.1
  let := Fintype.ofFinite L
  have hr : Module.finrank K L = t.1 := FiniteField.finrank_extension K p t.1
  have hl : Module.finrank K L • t.2 ≤ d := hr.symm ▸ (mem_terms.mp ht).2.2
  rw [hv t ht L hr,descend T H hl,hr,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]

end Obj

namespace Obj
open Ser Finset Polynomial

lemma same_count (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (hl : Module.finrank K L = 1) (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    absCount K A d = absCount L A d := by
  classical
  let := Fintype.ofFinite (Labels K A d)
  let F := repOf (K := K) (A := A) (d := d)
  have T : Types F := types
  have H : Cover F d := cover
  have he : Module.finrank K K • d ≤ d := by simp
  have hh : Module.finrank K L • d ≤ d := by simp [hl]
  rw [descend T H he,descend T H hh,hl,Module.finrank_self]

abbrev proper (d : Dimensions n) := (terms d).erase (1,d)

def restSum (q : ℕ) (H : Dimensions n → ℚ) (P : Dimensions n → ℚ[X]) (d : Dimensions n) :=
  ∑ t ∈ proper d, (P t.2).eval ((q:ℚ)^t.1) * summand q H d t

lemma head_rec (hm : MatLog) (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ)
    (hd : d ≠ 0) (h0 : volumeH K A 0 = 1) {P : Dimensions n → ℚ[X]}
    (h : ∀ b, size b < size d → IsCountingPolynomial A b (P b)) :
    (absCount K A d : ℚ) = ((size d:ℚ)*volumeH K A d -
      restSum (Fintype.card K) (volumeH K A) P d) * ((Fintype.card K:ℚ)-1) * (size d:ℚ)⁻¹ := by
  classical
  let B (t : ℕ × Dimensions n) : ℚ :=
    if t=(1,d) then absCount K A d else (P t.2).eval ((Fintype.card K:ℚ)^t.1)
  have hv : ∀ t ∈ terms d, ∀ (L : Type) [Field L] [Fintype L] [Algebra K L],
      Module.finrank K L = t.1 → B t = absCount L A t.2 := by
    intro t ht L _ _ _ hl
    unfold B
    split
    next e => subst t; rw [same_count K L hl]
    next e =>
      have : Module.Finite K L := Module.Finite.of_finite
      rw [← Nat.cast_pow,← hl,← Module.card_eq_pow_finrank (K := K) (V := L)]
      exact h _ (shrink ht e) L
  have hh := total_rec hm B hv
  have h1 : (1,d) ∈ terms d := mem_terms.mpr ⟨one_pos,hd,by simp⟩
  rw [← add_sum_erase _ _ h1] at hh
  have he : restSum (Fintype.card K) (volumeH K A) P d =
      ∑ t ∈ proper d, B t * summand (Fintype.card K) (volumeH K A) d t :=
    sum_congr rfl fun t ht => by rw [show B t = _ from if_neg (mem_erase.mp ht).1]
  rw [hh,he,add_sub_cancel_right]
  have hs : (size d:ℚ) ≠ 0 := by exact_mod_cast (size_pos hd).ne'
  have hp : (Fintype.card K:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast
    (Fintype.one_lt_card (α := K))))
  simp only [B,if_true,summand,pow_one,one_smul,tsub_self,h0]
  field_simp

end Obj

namespace Regular
open Polynomial Filter Topology

lemma den (P : ℚ[X]) : ∃ m : ℕ, m ≠ 0 ∧ ∀ q : ℕ, ∃ z : ℤ, m * P.eval (q:ℚ) = (z:ℚ) := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨a.den,a.den_ne_zero,fun q => ⟨a.num*(q:ℤ)^n,?_⟩⟩
    rw [eval_monomial,← mul_assoc,Rat.den_mul_eq_num]
    push_cast; rfl
  | add P Q h k =>
    obtain ⟨m,hm,f⟩ := h
    obtain ⟨n,hn,g⟩ := k
    refine ⟨m*n,mul_ne_zero hm hn,fun q => ?_⟩
    obtain ⟨x,hx⟩ := f q
    obtain ⟨y,hy⟩ := g q
    refine ⟨n*x+m*y,?_⟩
    rw [eval_add]
    push_cast
    linear_combination n*hx + m*hy

lemma rem_zero (P Q : ℚ[X]) (hn : ∀ p : ℕ, p.Prime → Q.eval (p:ℚ) ≠ 0)
    (hi : ∀ p : ℕ, p.Prime → ∃ z : ℕ, P.eval (p:ℚ) / Q.eval (p:ℚ) = z) :
    P % Q = 0 := by
  have hq : Q ≠ 0 := fun h => hn 2 Nat.prime_two (by simp [h])
  obtain ⟨m,hm,fg⟩ := den (P / Q)
  have ht := ((P%Q).div_tendsto_atTop_zero_of_degree_lt Q (degree_mod_lt P hq)).const_mul (m:ℚ)
  rw [mul_zero] at ht
  by_contra h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℚ)).eventually
    ((((tendsto_order.mp ht).1 (-1) (by norm_num)).and
      ((tendsto_order.mp ht).2 1 one_pos)).and ((P%Q).eventually_atTop_not_isRoot h)))
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes N
  obtain ⟨⟨hl,hr⟩,hx⟩ := hN p hp
  obtain ⟨k,hk⟩ := hi p pp
  obtain ⟨z,hz⟩ := fg p
  have e := congrArg (eval (p:ℚ)) (EuclideanDomain.mod_add_div P Q)
  rw [eval_add,eval_mul,(div_eq_iff (hn p pp)).mp hk] at e
  have he : (m:ℚ)*((P%Q).eval (p:ℚ) / Q.eval (p:ℚ)) = ((m*k-z:ℤ):ℚ) := by
    push_cast
    rw [← hz,← mul_div_assoc,div_eq_iff (hn p pp)]
    linear_combination m*e
  rw [he] at hr hl
  have hl' : -1 < (m:ℤ)*k-z := by exact_mod_cast hl
  have hr' : (m:ℤ)*k-z < 1 := by exact_mod_cast hr
  rw [show (m:ℤ)*k-z=0 by omega,Int.cast_zero] at he
  exact hx ((div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left
    (by exact_mod_cast hm))).resolve_right (hn p pp))

abbrev Quantity := ∀ (K : Type) [Field K] [Fintype K], ℚ

def RF (f : Quantity) := ∃ P Q : ℚ[X], ∀ (K : Type) [Field K] [Fintype K],
  Q.eval (Fintype.card K:ℚ) ≠ 0 ∧
  P.eval (Fintype.card K:ℚ) = f K * Q.eval (Fintype.card K:ℚ)

variable {f g : Quantity}

lemma RF.polynomial (hf : RF f) (hi : ∀ (K : Type) [Field K] [Fintype K], ∃ z : ℕ, f K = z) :
    ∃ P : ℚ[X], ∀ (K : Type) [Field K] [Fintype K], P.eval (Fintype.card K:ℚ) = f K := by
  obtain ⟨P,Q,h⟩ := hf
  have hp (p : ℕ) (pp : p.Prime) :
      Q.eval (p:ℚ) ≠ 0 ∧ ∃ z : ℕ, P.eval (p:ℚ) / Q.eval (p:ℚ) = z := by
    let : Fact p.Prime := ⟨pp⟩
    have hh := h (ZMod p)
    rw [ZMod.card] at hh
    rw [div_eq_of_eq_mul hh.1 hh.2]
    exact ⟨hh.1,hi _⟩
  have he := EuclideanDomain.mod_add_div P Q
  rw [rem_zero P Q (fun p h => (hp p h).1) (fun p h => (hp p h).2),zero_add] at he
  refine ⟨P/Q,fun K _ _ => mul_right_cancel₀ (h K).1 ?_⟩
  rw [mul_comm,← eval_mul,he,(h K).2]
end Regular

namespace Regular
open Polynomial Finset
variable {f g : Quantity}

lemma RF.congr (hf : RF f) (h : ∀ (K : Type) [Field K] [Fintype K], f K = g K) : RF g :=
  (show f=g by funext K _ _; exact h K) ▸ hf

lemma const (x : ℚ) : RF (fun _ _ _ => x) := ⟨C x,1,by simp⟩
lemma cardQ : RF (fun K _ _ => (Fintype.card K:ℚ)) := ⟨X,1,by simp⟩

lemma RF.add (hf : RF f) (hg : RF g) : RF (fun K _ _ => f K + g K) := by
  obtain ⟨P,Q,h⟩ := hf
  obtain ⟨R,S,k⟩ := hg
  refine ⟨P*S+Q*R,Q*S,fun K _ _ => ?_⟩
  simp only [eval_add,eval_mul,(h K).2,(k K).2]
  exact ⟨mul_ne_zero (h K).1 (k K).1,by ring⟩

lemma RF.mul (hf : RF f) (hg : RF g) : RF (fun K _ _ => f K * g K) := by
  obtain ⟨P,Q,h⟩ := hf
  obtain ⟨R,S,k⟩ := hg
  refine ⟨P*R,Q*S,fun K _ _ => ?_⟩
  simp only [eval_mul,(h K).2,(k K).2]
  exact ⟨mul_ne_zero (h K).1 (k K).1,by ring⟩

lemma RF.sub (hf : RF f) (hg : RF g) : RF (fun K _ _ => f K - g K) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma RF.inv (hf : RF f) (h : ∀ (K : Type) [Field K] [Fintype K], f K ≠ 0) :
    RF (fun K _ _ => (f K)⁻¹) := by
  obtain ⟨P,Q,k⟩ := hf
  refine ⟨Q,P,fun K _ _ => ?_⟩
  rw [(k K).2,inv_mul_cancel_left₀ (h K)]
  exact ⟨mul_ne_zero (h K) (k K).1,rfl⟩

lemma RF.pow (hf : RF f) (n : ℕ) : RF (fun K _ _ => f K ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma cardZ (z : ℤ) : RF (fun K _ _ => (Fintype.card K:ℚ)^z) := by
  cases z with
  | ofNat n => simpa using cardQ.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (cardQ.pow _).inv fun K _ _ => by positivity

lemma RF.eval (hf : RF f) (P : ℚ[X]) : RF (fun K _ _ => P.eval (f K)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using hp.add hq
  | monomial n a => simpa using (const a).mul (hf.pow n)

lemma rsum {I : Type} {s : Finset I} {F : ∀ (K : Type) [Field K] [Fintype K], I → ℚ}
    (h : ∀ i ∈ s, RF (fun K _ _ => F K i)) :
    RF (fun K _ _ => ∑ i ∈ s, F K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simpa only [sum_insert ha] using (h a (mem_insert_self ..)).add
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma rprod {I : Type} {s : Finset I} {F : ∀ (K : Type) [Field K] [Fintype K], I → ℚ}
    (h : ∀ i ∈ s, RF (fun K _ _ => F K i)) :
    RF (fun K _ _ => ∏ i ∈ s, F K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih =>
    simpa only [prod_insert ha] using (h a (mem_insert_self ..)).mul
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma qinv {n : ℕ} (hn : 0<n) : RF (fun K _ _ => ((Fintype.card K:ℚ)^n-1)⁻¹) := by
  apply ((cardQ.pow n).sub (const 1)).inv
  exact fun K _ _ => sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀
    (by exact_mod_cast Fintype.one_lt_card : (1:ℚ) < Fintype.card K) hn.ne'))

end Regular

lemma size_sub_lt (hc : c ≤ d) (hn : c ≠ 0) : size (d-c) < size d := by
  have h := size_add (d-c) c
  rw [tsub_add_cancel_of_le hc] at h
  have := Ser.size_pos hn
  omega

namespace Regular
open Finset

lemma wtRF (n : ℕ) : RF (fun K _ _ => wt (Fintype.card K) 1 n) := by
  unfold wt
  apply rprod
  intro k _
  rw [one_mul]
  apply ((const 1).sub (cardQ.pow _)).inv
  exact fun K _ _ => sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀
    (by exact_mod_cast Fintype.one_lt_card : (1:ℚ) < Fintype.card K) (Nat.succ_ne_zero k)))

lemma rhoRF (d : Dimensions n) : RF (fun K _ _ => rho (Fintype.card K) d) := by
  unfold rho
  exact rprod fun i _ => wtRF (d i)

lemma volRF (A : Fin n → Fin n → ℕ) (d : Dimensions n) : RF (fun K _ _ => vol K A d) := by
  classical
  by_cases hd : d=0
  · subst d; exact (const 1).congr fun K _ _ => (vol_zero K A).symm
  have h : RF (fun K _ _ => ∑ c ∈ (box d).erase 0,
      (Fintype.card K:ℚ)^twist A (d-c) c * vol K A (d-c) * rho (Fintype.card K) c) := by
    apply rsum
    intro c hc
    exact ((cardZ _).mul (volRF A (d-c))).mul (rhoRF _)
  refine ((const 0).sub h).congr fun K _ _ => ?_
  have hh := vol_hall K A hd
  rw [← add_sum_erase _ _ (show 0 ∈ box d from mem_box.mpr bot_le)] at hh
  rw [tsub_zero,show twist A d 0 = 0 by simp [twist],zpow_zero,one_mul,
    show rho (Fintype.card K) (0 : Dimensions n) = 1 by simp [rho,wt],mul_one] at hh
  exact (eq_sub_of_add_eq hh).symm
termination_by size d
decreasing_by exact size_sub_lt (mem_box.mp (mem_erase.mp hc).2) (mem_erase.mp hc).1

lemma huaRF (A : Fin n → Fin n → ℕ) (D : ℕ) (d : Dimensions n) :
    RF (fun K _ _ => hua (Fintype.card K) A (vol K A) D d) := by
  unfold hua
  apply rsum
  intro m _
  apply (cardZ _).mul
  apply rprod
  exact fun l _ => volRF A (m.val l)
end Regular

namespace Regular
open Ser Obj Polynomial Finset

lemma abs_zero (K : Type) [Field K] (A : Fin n → Fin n → ℕ) : absCount K A 0 = 0 := by
  have : IsEmpty (AbsRep A 0 K) := ⟨fun M => by
    obtain ⟨i,hi⟩ := M.property.2.2.1
    exact lt_irrefl 0 hi⟩
  unfold absCount
  have : IsEmpty (Quot (fun M N : AbsRep A 0 K => AreIsomorphic M N)) :=
    ⟨fun x => Quot.inductionOn x (fun m => isEmptyElim m)⟩
  simp

lemma exist_poly (hm : MatLog) (A : Fin n → Fin n → ℕ)
    (hr : ∀ b, RF (fun K _ _ => volumeH K A b))
    (hz : ∀ (K : Type) [Field K] [Fintype K], volumeH K A 0 = 1)
    (d : Dimensions n) : ∃ P, IsCountingPolynomial A d P := by
  classical
  by_cases hd : d=0
  · subst d
    refine ⟨0,fun K _ _ => ?_⟩
    change (0:ℚ[X]).eval _ = (absCount K A 0:ℚ)
    rw [abs_zero,eval_zero,Nat.cast_zero]
  choose! P hp using fun b (hb : size b < size d) => exist_poly hm A hr hz b
  have hrest : RF (fun K _ _ => restSum (Fintype.card K) (volumeH K A) P d) := by
    unfold restSum summand
    apply rsum
    intro t ht
    have ht' := (mem_terms.mp (mem_erase.mp ht).2).1
    exact ((cardQ.pow _).eval (P t.2)).mul (((const _).mul (qinv ht')).mul (hr _))
  have hh : RF (fun K _ _ => (absCount K A d:ℚ)) := by
    refine (((((const (size d)).mul (hr d)).sub hrest).mul (cardQ.sub (const 1))).mul
      (const ((size d:ℚ)⁻¹))).congr ?_
    exact fun K _ _ => (head_rec hm K A hd (hz K) hp).symm
  exact hh.polynomial fun K _ _ => ⟨absCount K A d,rfl⟩
termination_by size d

end Regular

lemma matrix_log : Obj.MatLog := by
  intro K _ _
  simp_rw [single_mass]
  exact Ser.W_log Fintype.one_lt_card (single_rec K 1)

lemma pile_snoc (m : Fin D → Dimensions n) (b : Dimensions n) :
    pile (Fin.snoc m b) = pile m + (D+1) • b := by
  rw [pile,Fin.sum_univ_castSucc]
  simp [pile]

lemma twist_pile (A : Fin n → Fin n → ℕ) (m : Fin D → Dimensions n) (b : Dimensions n) :
    twist A b (pile m) = ∑ l, ((l.val+1 : ℕ):ℤ) * twist A b (m l) ∧
    twist A (pile m) b = ∑ l, ((l.val+1 : ℕ):ℤ) * twist A (m l) b := by
  simp only [Jordan.twist_sum,pile,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Nat.cast_sum,Nat.cast_mul,mul_sub,sum_sub_distrib,sum_mul,mul_sum]
  constructor <;> congr 1 <;> rw [sum_comm] <;>
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma layer_snoc (A : Fin n → Fin n → ℕ) (m : Fin D → Dimensions n) (b : Dimensions n) :
    layerPower A (Fin.snoc m b) = layerPower A m +
      (twist A b (pile m) + twist A (pile m) b + D * twist A b b) := by
  unfold layerPower
  have le (l : Fin D) : l.val+1 ≤ D+1 := by omega
  simp only [Fin.sum_univ_castSucc (n := D), Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last,
    Fin.val_castSucc,min_eq_left (le _),min_eq_right (le _),min_self,sum_add_distrib,
    (twist_pile A m b).1,(twist_pile A m b).2]
  push_cast
  ring

open scoped Classical in
def tops (l : ℕ) (d : Dimensions n) := (box d).filter fun b => l • b ≤ d

lemma tops_iff {l : ℕ} (hl : 0 < l) : b ∈ tops l d ↔ l • b ≤ d := by
  simp only [tops,mem_filter,mem_box]
  exact and_iff_right_of_imp fun h i => (Nat.le_mul_of_pos_left _ hl).trans (h i)

lemma unpile (m : Layers (D+1) d) :
    pile (Fin.init m.val) + (D+1) • m.val (Fin.last D) = d := by
  rw [← pile_snoc,Fin.snoc_init_self,m.property]

def hterm (q : ℕ) (A : Fin n → Fin n → ℕ) (V : Dimensions n → ℚ) (l : ℕ)
    (b x : Dimensions n) : ℚ :=
  (q:ℚ)^(twist A b x + twist A x b + (l-1:ℕ) * twist A b b) * V b *
    hua q A V (l-1) x

lemma hua_succ {q : ℕ} (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (V : Dimensions n → ℚ)
    (D : ℕ) (d : Dimensions n) :
    hua q A V (D+1) d = ∑ b ∈ tops (D+1) d, hterm q A V (D+1) b (d-(D+1) • b) := by
  classical
  have h (m : Layers (D+1) d) (_ : m ∈ univ) : m.val (Fin.last D) ∈ tops (D+1) d :=
    (tops_iff (by omega)).mpr ((le_add_self).trans_eq (unpile m))
  rw [hua,← sum_fiberwise_of_maps_to h]
  symm
  refine sum_congr rfl fun b hb => ?_
  have hl := (tops_iff (by omega)).mp hb
  rw [hterm,Nat.add_sub_cancel,hua,mul_sum]
  refine sum_bij' (fun m _ => ⟨Fin.snoc m.val b,by rw [pile_snoc,m.property,tsub_add_cancel_of_le hl]⟩)
    (fun m hm => ⟨Fin.init m.val,by
      rw [← (mem_filter.mp hm).2]
      exact eq_tsub_of_add_eq (unpile m)⟩)
    (fun m _ => mem_filter.mpr ⟨mem_univ _,Fin.snoc_last (α := fun _ => Dimensions n) b m.val⟩)
    (fun _ _ => mem_univ _) (fun m _ => Subtype.ext (Fin.init_snoc (α := fun _ => Dimensions n) b m.val)) ?_ ?_
  · intro m hm
    apply Subtype.ext
    exact (congrArg (Fin.snoc (Fin.init m.val)) (mem_filter.mp hm).2.symm).trans
      (Fin.snoc_init_self _)
  intro m _
  dsimp only
  rw [layer_snoc,m.property,zpow_add₀ (by exact_mod_cast hq : (q:ℚ) ≠ 0),Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,zpow_add₀ (by exact_mod_cast hq : (q:ℚ) ≠ 0)]
  ring

lemma hua_nil (q : ℕ) (A : Fin n → Fin n → ℕ) (V : Dimensions n → ℚ) (d : Dimensions n) :
    hua q A V 0 d = if d=0 then 1 else 0 := by
  classical
  by_cases hd : d=0
  · subst d
    let : Unique (Layers 0 (0 : Dimensions n)) :=
      { default := ⟨0,by simp [pile]⟩
        uniq := fun m => Subtype.ext (Subsingleton.elim _ _) }
    simp [hua,layerPower]
  have : IsEmpty (Layers 0 d) := ⟨fun m => hd (m.property.symm.trans (by simp [pile]))⟩
  simp [hua,hd]

lemma hua_diff {q : ℕ} (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) {V : Dimensions n → ℚ}
    (hv : V 0 = 1) (D : ℕ) (d : Dimensions n) :
    hua q A V (D+1) d - hua q A V D d =
    ∑ b ∈ (tops (D+1) d).erase 0, hterm q A V (D+1) b (d-(D+1) • b) := by
  have h0 : 0 ∈ tops (D+1) d := (tops_iff (by omega)).mpr (by simp)
  rw [hua_succ hq,← add_sum_erase _ _ h0]
  simp only [hterm,smul_zero,tsub_zero,hv,show ∀ x, twist A 0 x = 0 by simp [twist],
    show ∀ x, twist A x 0 = 0 by simp [twist]]
  simp

lemma hua_stable {q : ℕ} (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) {V : Dimensions n → ℚ}
    (hv : V 0 = 1) (hd : ∀ i, d i ≤ D) {k : ℕ} (hk : D ≤ k) :
    hua q A V k d = hua q A V D d := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih,← sub_eq_zero,hua_diff hq _ hv]
    apply sum_eq_zero
    intro b hb
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hh := ((tops_iff (by omega)).mp hb i).trans ((hd i).trans hk)
    have hp : k+1 ≤ (k+1)*b i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
    exact (Nat.not_succ_le_self k (hp.trans hh)).elim
lemma le_size (d : Dimensions n) (i : Fin n) : d i ≤ size d :=
  single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma volume_zero (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) :
    volumeH K A 0 = 1 := by
  rw [Jordan.hua_count K A (D := 0) (d := 0) (fun _ => le_rfl),hua_nil,if_pos rfl]

theorem polynomiality (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    ∃ P, IsCountingPolynomial A d P :=
  Regular.exist_poly matrix_log A
    (fun b => (Regular.huaRF A (size b) b).congr (fun K _ _ =>
      (Jordan.hua_count K A (le_size b)).symm)) (fun K _ _ => volume_zero K A) d
section
variable {V : Type} [Fintype V] [DecidableEq V]
def cross (A : V → V → ℕ) (e : V → ℕ) : ℤ :=
  ∑ j, ∑ i ∈ univ.erase j, (A i j : ℤ) * e i * e j
end
section
open Finset
variable {p : ℕ}

/-- A rational number with specified residue. No rational-to-field cast. -/
def Res (p : ℕ) (q : ℚ) (u : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q * b = a ∧ (a : ZMod p) = u * b

variable [Fact p.Prime] {x y : ℚ} {u v : ZMod p}

lemma Res.int (n : ℤ) : Res p n n := ⟨n,1,by simp⟩
lemma Res.nat (n : ℕ) : Res p n n := by simpa using (Res.int (p := p) (n : ℤ))
lemma Res.zero : Res p 0 0 := by simpa using (Res.int (p := p) 0)
lemma Res.one : Res p 1 1 := by simpa using (Res.int (p := p) 1)
lemma Res.prime : Res p p 0 := by simpa using (Res.nat (p := p) p)

lemma Res.unique (h : Res p x u) (k : Res p x v) : u = v := by
  obtain ⟨a,b,hb,eq,le⟩ := h
  obtain ⟨c,d,hd,eq',le'⟩ := k
  have z : a * d = c * b := by
    have z' : (a : ℚ) * d = (c : ℚ) * b := by rw [← eq, ← eq']; ring
    exact_mod_cast z'
  have z' := congrArg (fun n : ℤ => (n : ZMod p)) z
  simp only [Int.cast_mul, le, le'] at z'
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  linear_combination z'

lemma Res.add (h : Res p x u) (k : Res p y v) : Res p (x+y) (u+v) := by
  obtain ⟨a,b,hb,eq,le⟩ := h
  obtain ⟨c,d,hd,eq',le'⟩ := k
  refine ⟨a*d+c*b,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast; rw [← eq, ← eq']; ring
  · push_cast; rw [le,le']; ring

lemma Res.mul (h : Res p x u) (k : Res p y v) : Res p (x*y) (u*v) := by
  obtain ⟨a,b,hb,eq,le⟩ := h
  obtain ⟨c,d,hd,eq',le'⟩ := k
  refine ⟨a*c,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast; rw [← eq, ← eq']; ring
  · push_cast; rw [le,le']; ring

lemma Res.sub (h : Res p x u) (k : Res p y v) : Res p (x-y) (u-v) := by
  simpa [sub_eq_add_neg] using h.add ((Res.int (-1)).mul k)

lemma Res.inv (h : Res p x u) (hu : u ≠ 0) : Res p x⁻¹ u⁻¹ := by
  obtain ⟨a,b,hb,eq,le⟩ := h
  have ha : (a : ZMod p) ≠ 0 := le.symm ▸ mul_ne_zero hu hb
  have hx : x ≠ 0 := by
    intro he
    rw [he,zero_mul] at eq
    have hz : a = 0 := by exact_mod_cast eq.symm
    exact ha (by rw [hz,Int.cast_zero])
  refine ⟨b,a,ha,?_,?_⟩
  · rw [← eq, inv_mul_cancel_left₀ hx]
  · rw [le, inv_mul_cancel_left₀ hu]

lemma Res.pow (h : Res p x u) (n : ℕ) : Res p (x^n) (u^n) := by
  induction n with
  | zero => simpa using (Res.one (p := p))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Res.posPower {z : ℤ} (hz : 0 < z) : Res p ((p : ℚ)^z) 0 := by
  have he : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  rw [← he, zpow_natCast]
  simpa [zero_pow (show z.toNat ≠ 0 by omega)] using (Res.prime (p := p)).pow z.toNat

variable {J : Type} {S : Finset J} {f : J → ℚ} {g : J → ZMod p}

lemma Res.sum (h : ∀ i ∈ S, Res p (f i) (g i)) : Res p (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Res.zero
  | @insert a t ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma Res.prod (h : ∀ i ∈ S, Res p (f i) (g i)) : Res p (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Res.one
  | @insert a t ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma wt_res {r : ℕ} (hr : 0 < r) (n : ℕ) : Res p (wt p r n) 1 := by
  have h : ∀ k ∈ range n, Res p ((1-(p : ℚ)^(r*(k+1)))⁻¹) 1 := by
    intro k _
    have z : Res p ((p : ℚ)^(r*(k+1))) 0 := by
      have he : r*(k+1) ≠ 0 := by positivity
      simpa [zero_pow he] using (Res.prime (p := p)).pow (r*(k+1))
    have l : Res p (1-(p : ℚ)^(r*(k+1))) 1 := by simpa using Res.one.sub z
    simpa using l.inv one_ne_zero
  simpa [wt] using Res.prod (g := fun _ => 1) h
def offset (g x : ℕ) : ℕ := if g = 0 then x.choose 2 else 0
def place (g x y z : ℕ) : ℤ :=
  (x : ℤ)*z + ((g : ℤ)-1)*y*x - offset g x

lemma place_lower (g x y z : ℕ) (hz : 0 < z) (h : g = 0 → x+y ≤ z) :
    (x : ℤ) ≤ place g x y z := by
  unfold place offset
  by_cases hg : g = 0
  · rw [if_pos hg, Nat.choose_two_right]
    have hs : (x * (x-1) / 2 : ℕ) + x ≤ x * x := by
      cases x with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one]; nlinarith [Nat.div_le_self ((k+1)*k) 2]
    have h1 : ((x * (x-1) / 2 : ℕ) : ℤ) + x ≤ (x : ℤ)*x := by exact_mod_cast hs
    have h2 : (x : ℤ) + y ≤ z := by exact_mod_cast h hg
    rw [hg, Nat.cast_zero]
    nlinarith
  · rw [if_neg hg,Nat.cast_zero]
    have hg' : 0 ≤ (g : ℤ) - 1 := by omega
    have hh : 0 ≤ ((g : ℤ) - 1)*y*x := by positivity
    have hz' : (1 : ℤ) ≤ z := by omega
    nlinarith

variable {V : Type} [Fintype V] [DecidableEq V]
def otherIn (A : V → V → ℕ) (d : V → ℕ) (j : V) :=
  ∑ i ∈ univ.erase j, A i j * d i
def shift (A : V → V → ℕ) (e : V → ℕ) := ∑ i, offset (A i i) (e i)

lemma exp_identity (A : V → V → ℕ) (f e : V → ℕ) :
    twist A f e + cross A e - shift A e =
    ∑ j, place (A j j) (e j) (f j) (otherIn A (e+f) j) := by
  unfold twist cross shift
  rw [sum_comm (s := univ) (t := univ), Nat.cast_sum,
    ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_erase_add univ (fun i => (A i j : ℤ)*f i*e j) (mem_univ j)]
  unfold place otherIn
  simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, mul_sum]
  have h :
      (∑ i ∈ univ.erase j, (e j : ℤ) * (A i j * ((e i : ℤ) + f i))) =
      (∑ i ∈ univ.erase j, (A i j : ℤ)*e i*e j) +
      (∑ i ∈ univ.erase j, (A i j : ℤ)*f i*e j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

lemma exp_pos {A : V → V → ℕ} {f e : V → ℕ}
    (hz : ∀ j, 0 < (e+f) j → 0 < otherIn A (e+f) j)
    (hin : ∀ j, (e+f) j ≤ ∑ i, A i j * (e+f) i)
    (he : e ≠ 0) : 0 < twist A f e + cross A e - shift A e := by
  have le (j : V) : (e j : ℤ) ≤ place (A j j) (e j) (f j) (otherIn A (e+f) j) := by
    rcases Nat.eq_zero_or_pos (e j) with h|h
    · simp [place,h,offset]
    refine place_lower _ _ _ _ (hz j (h.trans_le (Nat.le_add_right ..))) ?_
    intro hg
    have h := hin j
    rw [← sum_erase_add univ _ (mem_univ j), hg, zero_mul, add_zero] at h
    exact h
  rw [exp_identity]
  apply sum_pos' (fun j _ => le_trans (Int.natCast_nonneg _) (le j))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact ⟨j,mem_univ _,lt_of_lt_of_le (by simp; exact Nat.pos_of_ne_zero hj) (le j)⟩
lemma loop_normalize {g : ℕ} {N : ℕ → ℚ} (h : LoopRec p g N) (k : ℕ) :
    ∃ u, Res p ((p : ℚ) ^ offset g k * N k) u := by
  rcases h with ⟨h0, hgl, hr⟩
  by_cases hg : g = 0
  · rw [offset, if_pos hg, hgl hg]
    have hn : Res p (-1) (-1) := by simpa using (Res.int (p := p) (-1))
    exact ⟨_, (hn.pow k).mul (wt_res one_pos k)⟩
  rw [offset, if_neg hg, pow_zero, one_mul]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · rw [hk, h0]; exact ⟨_, Res.one⟩
    rw [hr hg k (Nat.pos_of_ne_zero hk)]
    have hh : ∀ i ∈ range k, ∃ u,
        Res p ((p : ℚ)^((g-1)*i*(k-i)) * N i * wt p 1 (k-i)) u := by
      intro i hi
      obtain ⟨a,ha⟩ := ih i (mem_range.mp hi)
      exact ⟨_, ((Res.prime.pow _).mul ha).mul (wt_res one_pos _)⟩
    choose! F hF using hh
    exact ⟨_, Res.zero.sub (Res.sum (g := F) hF)⟩

def stack (p : ℕ) (A : V → V → ℕ) (R : (V → ℕ) → ℚ)
    (N : V → ℕ → ℚ) (d e : V → ℕ) : ℚ :=
  R (d-e) * (p : ℚ) ^ twist A (d-e) e * (p : ℚ) ^ cross A e * ∏ i, N i (e i)

lemma negligible {A : V → V → ℕ} {d e : V → ℕ} {R : (V → ℕ) → ℚ}
    {N : V → ℕ → ℚ}
    (hz : ∀ j, 0 < d j → 0 < otherIn A d j)
    (hin : ∀ j, d j ≤ ∑ i, A i j * d i)
    (he : e ≠ 0) (hle : e ≤ d)
    (hR : ∃ u, Res p (R (d-e)) u)
    (hN : ∀ i, ∃ u, Res p ((p : ℚ) ^ offset (A i i) (e i) * N i (e i)) u) :
    Res p (stack p A R N d e) 0 := by
  obtain ⟨u,hu⟩ := hR
  choose v hv using hN
  have ht : e + (d-e) = d := add_tsub_cancel_of_le hle
  have hp : 0 < twist A (d-e) e + cross A e - shift A e :=
    exp_pos (by rwa [ht]) (by rwa [ht]) he
  have hprod := Res.prod (S := univ) (p := p) (g := v) (fun i _ => hv i)
  have h := (hu.mul (Res.posPower hp)).mul hprod
  rw [mul_zero,zero_mul] at h
  have nz : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, zpow_sub₀ nz, zpow_add₀ nz,
    zpow_natCast] at h
  change Res p (_ * (_ / (p : ℚ)^shift A e) * ((p : ℚ)^shift A e * _)) 0 at h
  convert h using 1
  unfold stack
  field_simp
end

namespace ModZero
open Filter Finset Polynomial

def AtZero (f : ℕ → ℚ) (x : ℚ) :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ r, Res p (f p) r ∧ Res p x r

lemma large_den (x : ℚ) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ r, Res p x r := by
  filter_upwards [eventually_gt_atTop x.den] with p hp
  intro pp
  have h : (x.den : ZMod p) ≠ 0 :=
    fun he => hp.not_ge (Nat.le_of_dvd x.den_pos ((ZMod.natCast_eq_zero_iff ..).mp he))
  exact ⟨(x.num:ZMod p) / x.den,x.num,x.den,by simpa using h,by simpa using x.mul_den_eq_num,
    by rw [Int.cast_natCast]; exact (div_mul_cancel₀ _ h).symm⟩

lemma vanishing {x : ℚ} (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Res p x 0) : x = 0 := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (max n (x.num.natAbs+1))
  let : Fact p.Prime := ⟨pp⟩
  have he := (hn p ((le_max_left ..).trans hp)).mul (Res.nat x.den)
  rw [x.mul_den_eq_num,zero_mul] at he
  have hx := (Res.int x.num).unique he
  have hz : x.num = 0 := by
    by_contra hz
    have hv : (x.num.natAbs : ZMod p) = 0 := by
      rw [← sq_eq_zero_iff,← Nat.cast_pow,← Int.cast_natCast,Int.natCast_pow,Int.natCast_natAbs, sq_abs,
        Int.cast_pow,hx,zero_pow (by decide : 2 ≠ 0)]
    exact (Nat.not_succ_le_self _)
      (((le_max_right ..).trans hp).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
        ((ZMod.natCast_eq_zero_iff ..).mp hv)))
  exact Rat.num_eq_zero.mp hz

variable {f g : ℕ → ℚ} {x y : ℚ}

lemma AtZero.unique (h : AtZero f x) (k : AtZero f y) : x=y := by
  apply sub_eq_zero.mp
  apply vanishing
  filter_upwards [h,k] with p hf hg
  intro pp
  obtain ⟨u,hu,hx⟩ := hf
  obtain ⟨v,hv,hy⟩ := hg
  simpa only [hu.unique hv,sub_self] using hx.sub hy

lemma AtZero.const (x : ℚ) : AtZero (fun _ => x) x := by
  filter_upwards [large_den x] with p hp
  intro pp
  obtain ⟨u,hu⟩ := hp
  exact ⟨u,hu,hu⟩

lemma AtZero.var : AtZero (fun p => p) 0 :=
  Eventually.of_forall (fun _ _ => ⟨_,Res.prime,Res.zero⟩)

lemma AtZero.mul (h : AtZero f x) (k : AtZero g y) : AtZero (fun p => f p * g p) (x*y) := by
  filter_upwards [h,k] with p hf hg
  intro pp
  obtain ⟨u,hu,hx⟩ := hf
  obtain ⟨v,hv,hy⟩ := hg
  exact ⟨_,hu.mul hv,hx.mul hy⟩

lemma AtZero.add (h : AtZero f x) (k : AtZero g y) : AtZero (fun p => f p + g p) (x+y) := by
  filter_upwards [h,k] with p hf hg
  intro pp
  obtain ⟨u,hu,hx⟩ := hf
  obtain ⟨v,hv,hy⟩ := hg
  exact ⟨_,hu.add hv,hx.add hy⟩

lemma AtZero.pow (h : AtZero f x) (n : ℕ) : AtZero (fun p => f p ^ n) (x^n) := by
  induction n with
  | zero => simpa using AtZero.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma AtZero.eval (h : AtZero f x) (P : ℚ[X]) :
    AtZero (fun p => P.eval (f p)) (P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using hp.add hq
  | monomial n a => simpa using (AtZero.const a).mul (h.pow n)

lemma AtZero.sum {I : Type} {s : Finset I} {f : ℕ → I → ℚ} {y : I → ℚ}
    (h : ∀ i ∈ s, AtZero (fun p => f p i) (y i)) :
    AtZero (fun p => ∑ i ∈ s, f p i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AtZero.const 0
  | insert a s ha ih =>
    simpa only [sum_insert ha] using (h a (mem_insert_self ..)).add
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma AtZero.pole {r : ℕ} (h : 0 < r) :
    AtZero (fun p => ((p:ℚ)^r-1)⁻¹) (((0:ℕ):ℚ)^r-1)⁻¹ := by
  refine Eventually.of_forall fun p _ => ?_
  have hh : Res p ((p:ℚ)^r) 0 := by simpa [h.ne'] using (Res.prime (p := p)).pow r
  simp only [Nat.cast_zero,zero_pow h.ne']
  exact ⟨_,(hh.sub Res.one).inv (by simp),(Res.zero.sub Res.one).inv (by simp)⟩
end ModZero

namespace ModZero
open Filter Ser Obj Polynomial Finset

def primeVolume (A : Fin n → Fin n → ℕ) (p : ℕ) (d : Dimensions n) : ℚ :=
  if h : p.Prime then
    let := Fact.mk h
    volumeH (ZMod p) A d
  else 0

lemma prime_eq (A : Fin n → Fin n → ℕ) (p : ℕ) [hp : Fact p.Prime] (d : Dimensions n) :
    primeVolume A p d = volumeH (ZMod p) A d := dif_pos hp.out

lemma pass_zero (A : Fin n → Fin n → ℕ) (D : Dimensions n → ℤ)
    (hD : ∀ d p, ∀ [Fact (Nat.Prime p)], size d < p →
      Res p (volumeH (ZMod p) A d) (D d))
    (P : Dimensions n → ℚ[X]) (hp : ∀ d, IsCountingPolynomial A d (P d)) (d : Dimensions n) :
    (size d:ℚ)*D d =
      ∑ t ∈ terms d, (P t.2).eval 0 * summand 0 (fun c => (D c:ℚ)) d t := by
  have hv (c) : AtZero (fun p => primeVolume A p c) (D c) := by
    filter_upwards [eventually_gt_atTop (size c)] with p h
    intro _
    rw [prime_eq]
    exact ⟨_,hD c p h,Res.int _⟩
  let f (p : ℕ) (t : ℕ × Dimensions n) :=
    (P t.2).eval ((p:ℚ)^t.1) * summand p (primeVolume A p) d t
  have hr : AtZero (fun p => ∑ t ∈ terms d, f p t)
      (∑ t ∈ terms d, (P t.2).eval 0 * summand 0 (fun c => (D c:ℚ)) d t) := by
    apply AtZero.sum
    intro t ht
    have h := (mem_terms.mp ht).1
    have he := (AtZero.var.pow t.1).eval (P t.2)
    rw [zero_pow h.ne'] at he
    exact he.mul (((AtZero.const _).mul (AtZero.pole h)).mul (hv _))
  apply AtZero.unique ((AtZero.const (size d)).mul (hv d))
  filter_upwards [hr] with p h
  intro _
  have he : (size d:ℚ)*primeVolume A p d = ∑ t ∈ terms d, f p t := by
    have hb : ∀ t ∈ terms d, ∀ (L : Type) [Field L] [Fintype L] [Algebra (ZMod p) L],
        Module.finrank (ZMod p) L = t.1 → (P t.2).eval ((p:ℚ)^t.1) = absCount L A t.2 := by
      intro t _ L _ _ _ hl
      have : Module.Finite (ZMod p) L := Module.Finite.of_finite
      have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
      rw [hl,ZMod.card] at hcard
      rw [← Nat.cast_pow,← hcard]
      exact hp _ L
    have hh := total_rec (K := ZMod p) matrix_log (fun t => (P t.2).eval ((p:ℚ)^t.1)) hb
    rw [ZMod.card] at hh
    simpa only [f,summand,prime_eq] using hh
  rw [he]
  exact h

lemma identify (D : Dimensions n → ℤ) (h0 : D 0 = 1) (P Q : Dimensions n → ℚ)
    (ha : ∀ d, (size d:ℚ)*D d =
      ∑ t ∈ terms d, P t.2 * summand 0 (fun c => (D c:ℚ)) d t)
    (hb : ∀ d, (size d:ℚ)*D d =
      ∑ t ∈ terms d, Q t.2 * summand 0 (fun c => (D c:ℚ)) d t)
    (d : Dimensions n) (hd : d ≠ 0) : P d = Q d := by
  have he := (ha d).symm.trans (hb d)
  have h1 : (1,d) ∈ terms d := mem_terms.mpr ⟨one_pos,hd,by simp⟩
  rw [← add_sum_erase _ _ h1,← add_sum_erase _ (fun t => Q t.2 *
    summand 0 (fun c => (D c:ℚ)) d t) h1] at he
  have h : ∀ t ∈ (terms d).erase (1,d), P t.2 = Q t.2 := by
    intro t ht
    exact identify D h0 P Q ha hb t.2 (mem_terms.mp (mem_erase.mp ht).2).2.1
  have hh := add_right_cancel (he.trans (congrArg (_ + ·) (sum_congr rfl fun t ht =>
    congrArg (· * summand 0 (fun c => (D c:ℚ)) d t) (h t ht).symm)))
  exact mul_right_cancel₀ (by simp [summand,h0,(size_pos hd).ne']) hh
termination_by size d
decreasing_by exact shrink (mem_erase.mp ht).2 (mem_erase.mp ht).1
end ModZero
end
end NilKac

namespace NilKac
noncomputable section
open OMA.S_arxiv_2610_37207 Finset
variable {n D : ℕ} {A : Fin n → Fin n → ℕ} {d b c : Dimensions n}
variable {K : Type} [Field K]
open Matrix

namespace Wall
open Matrix Finset
abbrev DimV (k : ℕ) := Coordinates (vec1 k)
abbrev M (K : Type) (m n : ℕ) := Matrix (DimV m) (DimV n) K
variable {m r s k : ℕ} {T : M K m m}

abbrev Inc (x : M K m r) := Function.Injective x.mulVec

lemma gr (x : M K m r) : graded (d := vec1 m) (c := vec1 r) x :=
  fun _ _ h => (h (Subsingleton.elim _ _)).elim

lemma left {x : M K m r} : Inc x ↔ ∃ y : M K r m, y*x = 1 := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := x.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    refine ⟨LinearMap.toMatrix' g,?_⟩
    have he := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,
      show LinearMap.toMatrix' x.mulVecLin = x from LinearMap.toMatrix'_toLin' x] at he
    exact he
  rintro ⟨y,hy⟩
  exact Function.LeftInverse.injective (g := y.mulVec) fun v => by
    rw [mulVec_mulVec,hy,one_mulVec]

lemma split {x : M K m r} (h : Inc x) : Nonempty (PairCut (d := vec1 m) (c := vec1 r)
    x (vec1 (m-r))) := by
  obtain ⟨y,hy⟩ := left.mp h
  exact complement_of (gr x) (gr y) hy

@[simp] lemma card_v (n : ℕ) : Fintype.card (DimV n) = n :=
  (Fintype.card_congr (coord1 n)).symm.trans (Fintype.card_fin n)

lemma inc_le {x : M K m r} (h : Inc x) : r ≤ m := by
  simpa using (Matrix.mulVec_injective_iff.mp h).fintype_card_le_finrank

abbrev Frame (K : Type) [Field K] (n k : ℕ) := {u : M K n k // Inc u}

abbrev Maps (T : M K m m) (n : ℕ) :=
  {x : M K n n × M K m n // IsNilpotent x.1 ∧ x.2 * x.1 = T * x.2}

abbrev Pin (T : M K m m) (n : ℕ) := {x : Maps T n // Inc x.val.2}

def cap (x : Maps T n) :=
  LinearMap.ker x.val.1.mulVecLin ⊓ LinearMap.ker x.val.2.mulVecLin

lemma cap_bot (x : Maps T n) : cap x = ⊥ ↔ Inc x.val.2 := by
  refine ⟨fun h => ?_,fun h => by rw [cap,LinearMap.ker_eq_bot.mpr
    (show Function.Injective x.val.2.mulVecLin from h),inf_bot_eq]⟩
  change Function.Injective x.val.2.mulVecLin
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro v hv
  have hz : x.val.2 *ᵥ v = 0 := hv
  obtain ⟨l,hl⟩ := x.property.1
  have he (k : ℕ) : (x.val.1^k) *ᵥ v = 0 → v = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hd
      rw [pow_succ',← mulVec_mulVec] at hd
      apply ih
      have e : x.val.2 * x.val.1^k = T^k * x.val.2 := by
        clear hd ih
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ,pow_succ T,← Matrix.mul_assoc,ih,Matrix.mul_assoc,x.property.2,
            ← Matrix.mul_assoc]
      have hmem : (x.val.1^k) *ᵥ v ∈ cap x :=
        ⟨hd,show x.val.2 *ᵥ _ = 0 by rw [mulVec_mulVec,e,← mulVec_mulVec,hz,mulVec_zero]⟩
      rwa [h,Submodule.mem_bot] at hmem
  exact he l (by rw [hl,zero_mulVec])

abbrev Inside (S : Submodule K (DimV n → K)) (k : ℕ) :=
  {u : Frame K n k // ∀ j, u.val.col j ∈ S}

def insideEq (S : Submodule K (DimV n → K)) (k : ℕ) :
    Inside S k ≃ {v : Fin k → S // LinearIndependent K v} where
  toFun u :=
    let v (i) : S := ⟨u.val.val.col i,u.property i⟩
    ⟨v ∘ coord1 k,(linearIndependent_equiv _).mpr <| LinearIndependent.of_comp S.subtype
      (Matrix.mulVec_injective_iff.mp u.val.property)⟩
  invFun v :=
    let w := v.val ∘ (coord1 k).symm
    ⟨⟨(Matrix.of fun i => (w i).val)ᵀ,Matrix.mulVec_injective_iff.mpr
      (((linearIndependent_equiv _).mpr v.property).map' S.subtype
        (LinearMap.ker_eq_bot.mpr S.subtype_injective))⟩,fun i => (w i).property⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext; ext i j; simp
  right_inv v := by
    apply Subtype.ext; funext i; apply Subtype.ext; ext j; simp

lemma inside_card [Fintype K] (S : Submodule K (DimV n → K)) (k : ℕ) :
    (Nat.card (Inside S k):ℚ) = falling (Fintype.card K) (Module.finrank K S) k := by
  rw [Nat.card_congr (insideEq S k),indep_card]

lemma frame_card (K : Type) [Field K] [Fintype K] (n k : ℕ) :
    (Nat.card (Frame K n k):ℚ) = falling (Fintype.card K) n k := by
  let e : Frame K n k ≃ Inside (⊤ : Submodule K (DimV n → K)) k :=
    ⟨fun u => ⟨u,fun _ => Submodule.mem_top⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,inside_card,finrank_top,Module.finrank_pi,card_v]

end Wall

namespace Wall
open Matrix Finset
variable {m r s k : ℕ} {T : M K m m}

lemma cap_iff (x : Maps T n) (u : M K n k) :
    (∀ j, u.col j ∈ cap x) ↔ x.val.1 * u = 0 ∧ x.val.2 * u = 0 :=
  ⟨fun h => ⟨Matrix.ext fun i j => congrFun (show x.val.1 *ᵥ u.col j = 0 from (h j).1) i,
    Matrix.ext fun i j => congrFun (show x.val.2 *ᵥ u.col j = 0 from (h j).2) i⟩,
    fun h j => ⟨funext fun i => congrArg (fun z : M K n k => z i j) h.1,
      funext fun i => congrArg (fun z : M K m k => z i j) h.2⟩⟩

abbrev Elim (T : M K m m) (u : M K n k) := {x : Maps T n // ∀ j, u.col j ∈ cap x}

variable {u : M K n k} (C : PairCut (d := vec1 n) (c := vec1 k) u (vec1 r))

lemma drop_eq {z : ℕ} {f : M K z n} (h : f*u = 0) :
    f*C.w*C.r = f := by
  have he := congrArg (f * ·) C.total
  rwa [Matrix.mul_add,← Matrix.mul_assoc,h,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,
    Matrix.mul_one] at he

def cutF (x : Elim T u) : Maps T r × M K k r :=
  let a := x.val.val.1
  let f := x.val.val.2
  have hx : a*C.w*C.r = a := drop_eq C ((cap_iff _ _).mp x.property).1
  (⟨(C.r*(a*C.w),f*C.w),nil_swap _ _ (hx.symm ▸ x.val.property.1 : IsNilpotent (a*C.w*C.r)),by
    change f*C.w*(C.r*(a*C.w)) = T*(f*C.w)
    rw [← Matrix.mul_assoc,drop_eq C ((cap_iff _ _).mp x.property).2,← Matrix.mul_assoc,
      x.val.property.2,Matrix.mul_assoc]⟩,C.v*(a*C.w))

def pasteF (x : Maps T r × M K k r) : Elim T u :=
  let a := u*x.2+C.w*x.1.val.1
  have ha : C.r*a = x.1.val.1 := by
    unfold a
    rw [Matrix.mul_add,← Matrix.mul_assoc,C.ru,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,
      C.rw1,Matrix.one_mul]
  ⟨⟨(a*C.r,x.1.val.2*C.r),nil_swap C.r a (by rw [ha]; exact x.1.property.1),by
    change x.1.val.2*C.r*(a*C.r) = T*(x.1.val.2*C.r)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc C.r,ha,← Matrix.mul_assoc,x.1.property.2,
      Matrix.mul_assoc]⟩,(cap_iff _ _).mpr (by
        dsimp only
        rw [Matrix.mul_assoc,C.ru,Matrix.mul_zero,Matrix.mul_assoc,C.ru,Matrix.mul_zero]
        exact ⟨rfl,rfl⟩)⟩

def cutEq (T : M K m m) : Elim T u ≃ Maps T r × M K k r where
  toFun := cutF C
  invFun := pasteF C
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · dsimp only [cutF,pasteF]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc C.w,← Matrix.add_mul,C.total,Matrix.one_mul]
      exact drop_eq C ((cap_iff _ _).mp x.property).1
    exact drop_eq C ((cap_iff _ _).mp x.property).2
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · dsimp only [cutF,pasteF]
        rw [Matrix.mul_assoc,C.rw1,Matrix.mul_one,Matrix.mul_add,← Matrix.mul_assoc,
          C.ru,Matrix.zero_mul,← Matrix.mul_assoc,C.rw1,Matrix.one_mul,zero_add]
      dsimp only [cutF,pasteF]
      rw [Matrix.mul_assoc,C.rw1,Matrix.mul_one]
    dsimp only [cutF,pasteF]
    rw [Matrix.mul_assoc,C.rw1,Matrix.mul_one,Matrix.mul_add,← Matrix.mul_assoc,C.vu,
      Matrix.one_mul,← Matrix.mul_assoc,C.vw,Matrix.zero_mul,add_zero]
end Wall

namespace Wall
open Finset
variable {m k : ℕ} {T : M K m m}

def revCount (T : M K m m) (n k : ℕ) :
    (Σ x : Maps T n, Inside (cap x) k) ≃ Σ u : Frame K n k, Elim T u.val :=
  ⟨fun x => ⟨x.2.val,⟨x.1,x.2.property⟩⟩,fun u => ⟨u.2.val,⟨u.1,u.2.property⟩⟩,
    fun _ => rfl,fun _ => rfl⟩

variable [Fintype K]

lemma raw_pin (T : M K m m) (n : ℕ) :
    (Nat.card (Pin T n):ℚ) = ∑ k ∈ range (n+1), wt (Fintype.card K) 1 k *
      falling (Fintype.card K) n k * Nat.card (Maps T (n-k)) * (Fintype.card K:ℚ)^(k*(n-k)) := by
  classical
  have hm (x : Maps T n) : (if Inc x.val.2 then (1:ℚ) else 0) =
      ∑ k ∈ range (n+1), wt (Fintype.card K) 1 k * Nat.card (Inside (cap x) k) := by
    simp_rw [inside_card,mul_comm (wt _ _ _),← qBin.eq_def]
    rw [mobius Fintype.one_lt_card _ _ (by simpa using (cap x).finrank_le)]
    simp only [Submodule.finrank_eq_zero,cap_bot]
  rw [Pin,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hc : ((#{x : Maps T n | Inc x.val.2}:ℕ):ℚ) =
      ∑ x : Maps T n, if Inc x.val.2 then (1:ℚ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hc]
  simp_rw [hm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum,← Nat.cast_sum,← Nat.card_sigma,Nat.card_congr (revCount T n k),
    Nat.card_sigma]
  have he (u : Frame K n k) : Nat.card (Elim T u.val) =
      Nat.card (Maps T (n-k)) * Fintype.card K ^ (k*(n-k)) := by
    rw [Nat.card_congr (cutEq (split u.property).some T),Nat.card_prod]
    congr 1
    rw [← Nat.card_congr Matrix.of]
    simp [Nat.card_eq_fintype_card,← pow_mul,Nat.mul_comm]
  simp only [he,sum_const,card_univ,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,
    ← Nat.card_eq_fintype_card (α := Frame K n k),frame_card]
  ring

def mapsVol (T : M K m m) (n : ℕ) := (Nat.card (Maps T n):ℚ) / falling (Fintype.card K) n n
def pinVol (T : M K m m) (n : ℕ) := (Nat.card (Pin T n):ℚ) / falling (Fintype.card K) n n

lemma full_ne (K : Type) [Field K] [Fintype K] (n : ℕ) : falling (Fintype.card K) n n ≠ 0 := by
  have : Nonempty (Frame K n n) := ⟨⟨1,left.mpr ⟨1,one_mul _⟩⟩⟩
  rw [← frame_card]
  exact_mod_cast Nat.card_pos.ne'

lemma pin_conv (T : M K m m) (n : ℕ) :
    pinVol T n = ∑ k ∈ range (n+1), wt (Fintype.card K) 1 k * mapsVol T (n-k) := by
  rw [pinVol,raw_pin,Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  have he := falling_split (Fintype.card K) (n-k) k
  rw [Nat.add_sub_of_le hl] at he
  rw [mapsVol,div_eq_iff (full_ne K n),he]
  have hn := full_ne K (n-k)
  field_simp
end Wall

namespace Wall
open Matrix Finset
variable {m k : ℕ} {T : M K m m}

lemma nil_trans {A : M K m m} (h : IsNilpotent A) : IsNilpotent Aᵀ := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,by rw [← Matrix.transpose_pow,hl,transpose_zero]⟩

abbrev Opp (x : Pin T n) (k : ℕ) :=
  {y : Pin Tᵀ k // y.val.val.2ᵀ*x.val.val.2 = 0}

variable {x : Pin T n} (C : PairCut (d := vec1 m) (c := vec1 n) x.val.val.2 (vec1 k))

lemma opp_left (y : Opp x k) : (y.val.val.val.2ᵀ*C.w)*C.r = y.val.val.val.2ᵀ :=
  drop_eq C y.property

def opp_frame (y : Opp x k) : Frame K k k :=
  ⟨y.val.val.val.2ᵀ*C.w,by
    obtain ⟨z,hz⟩ := left.mp y.val.property
    apply left.mpr
    refine ⟨C.r*zᵀ,mul_eq_one_comm.mp ?_⟩
    rw [← Matrix.mul_assoc,opp_left,← transpose_mul,hz,transpose_one]⟩

lemma pin_ext {x y : Pin T n} (h : x.val.val.2 = y.val.val.2) : x=y := by
  obtain ⟨v,hv⟩ := left.mp x.property
  have he := x.val.property.2
  rw [h,← y.val.property.2,← h] at he
  apply Subtype.ext; apply Subtype.ext
  refine Prod.ext ?_ h
  simpa only [← Matrix.mul_assoc,hv,Matrix.one_mul] using congrArg (v * ·) he

lemma pin_make (ht : IsNilpotent T) {z : M K k m} {v : M K m k}
    (hv : z*v = 1) (h : z*T*v*z = z*T) :
    ∃ y : Pin Tᵀ k, y.val.val.2ᵀ = z := by
  let a := z*T*v
  have ha : a*z=z*T := h
  have he (l : ℕ) : a^l*z = z*T^l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,Matrix.mul_assoc,ha,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]
  obtain ⟨l,hl⟩ := ht
  have hn : IsNilpotent a := ⟨l,by
    rw [← Matrix.mul_one (a^l),← hv,← Matrix.mul_assoc,he,hl,Matrix.mul_zero,Matrix.zero_mul]⟩
  exact ⟨⟨⟨(aᵀ,zᵀ),nil_trans hn,by
    simpa only [transpose_mul] using congrArg Matrix.transpose ha⟩,
      left.mpr ⟨vᵀ,by rw [← transpose_mul,hv,transpose_one]⟩⟩,transpose_transpose _⟩

lemma opp_bij (ht : IsNilpotent T) : Function.Bijective (opp_frame C) := by
  constructor
  · intro a b he
    apply Subtype.ext
    apply pin_ext
    apply Matrix.transpose_injective
    rw [← opp_left C a,← opp_left C b,show a.val.val.val.2ᵀ*C.w = b.val.val.val.2ᵀ*C.w
      from congrArg Subtype.val he]
  intro g
  obtain ⟨s,hs⟩ := left.mp g.property
  have h : g.val*C.r*(C.w*s) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc C.r,C.rw1,Matrix.one_mul,mul_eq_one_comm.mp hs]
  have he : g.val*C.r*T*(C.w*s)*(g.val*C.r) = g.val*C.r*T := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc C.w,← Matrix.mul_assoc s,hs,Matrix.one_mul,
      ← Matrix.mul_assoc]
    apply drop_eq C
    rw [Matrix.mul_assoc,← x.val.property.2,← Matrix.mul_assoc,Matrix.mul_assoc g.val,C.ru,
      Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨y,hy⟩ := pin_make ht h he
  refine ⟨⟨y,by rw [hy,Matrix.mul_assoc,C.ru,Matrix.mul_zero]⟩,Subtype.ext ?_⟩
  change y.val.val.2ᵀ*C.w = g.val
  rw [hy,Matrix.mul_assoc,C.rw1,Matrix.mul_one]

end Wall

namespace Wall
open Matrix Finset
variable {m k : ℕ} {T : M K m m}

def dualPins (T : M K m m) (n k : ℕ) :
    (Σ x : Pin T n, Opp x k) ≃ (Σ y : Pin Tᵀ k, Opp y n) := by
  have h (x : Pin T n) (y : Pin Tᵀ k) :
      y.val.val.2ᵀ*x.val.val.2 = 0 ↔ x.val.val.2ᵀ*y.val.val.2 = 0 := by
    rw [← transpose_inj,transpose_mul,transpose_transpose,transpose_zero]
  exact ⟨fun u => ⟨u.2.val,⟨u.1,(h ..).mp u.2.property⟩⟩,
    fun u => ⟨u.2.val,⟨u.1,(h ..).mpr u.2.property⟩⟩,fun _ => rfl,fun _ => rfl⟩

lemma pairs [Fintype K] (ht : IsNilpotent T) (h : m-n=k) :
    (Nat.card (Σ x : Pin T n, Opp x k):ℚ) =
      Nat.card (Pin T n) * falling (Fintype.card K) k k := by
  subst k
  classical
  have hh (x : Pin T n) : Nat.card (Opp x (m-n)) = Nat.card (Frame K (m-n) (m-n)) :=
    Nat.card_congr (Equiv.ofBijective _ (opp_bij (split x.property).some ht))
  rw [Nat.card_sigma]
  simp only [hh,sum_const,card_univ,smul_eq_mul,Nat.cast_mul,frame_card,Nat.card_eq_fintype_card (α := Pin T n)]

lemma pin_pal [Fintype K] (ht : IsNilpotent T) (hn : n ≤ m) :
    pinVol T n = pinVol Tᵀ (m-n) := by
  rw [pinVol,pinVol,div_eq_div_iff (full_ne K _) (full_ne K _),← pairs ht rfl,
    Nat.card_congr (dualPins T n (m-n)),pairs (nil_trans ht) (tsub_tsub_cancel_of_le hn)]

lemma pin_zero [Fintype K] (T : M K m m) (hn : m < n) : pinVol T n = 0 := by
  have : IsEmpty (Pin T n) := ⟨fun x => hn.not_ge (inc_le x.property)⟩
  simp [pinVol]

def turn (T : M K m m) (n : ℕ) :
    Maps Tᵀ n ≃ {x : M K n n × M K n m // IsNilpotent x.1 ∧ x.2*T = x.1*x.2} where
  toFun x := ⟨(x.val.1ᵀ,x.val.2ᵀ),nil_trans x.property.1,by
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose x.property.2.symm⟩
  invFun y := ⟨(y.val.1ᵀ,y.val.2ᵀ),nil_trans y.property.1,by
    simpa only [transpose_mul] using congrArg Matrix.transpose y.property.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Wall

namespace Wall
open Finset Jordan
variable {D : ℕ}
def plen (a : Fin D → ℕ) := ∑ l, (l.val+1)*a l
abbrev Partn (D n : ℕ) := {a : Fin D → ℕ // plen a = n}

instance pfinite : Finite (Partn D n) := by
  let f (a : Partn D n) (l : Fin D) : Fin (n+1) :=
    ⟨a.val l,Nat.lt_succ_of_le <| (Nat.le_mul_of_pos_left _ (Nat.succ_pos l.val)).trans <|
      (single_le_sum (f := fun i : Fin D => (i.val+1)*a.val i) (fun _ _ => Nat.zero_le _)
        (mem_univ l)).trans_eq a.property⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext fun l => congrArg Fin.val (congrFun h l)))

instance pft : Fintype (Partn D n) := Fintype.ofFinite _

def pwt (q : ℕ) (N : ℕ → ℚ) (m : Fin D → ℕ) :=
  (q:ℚ)^(-extra m m) * ∏ i, N (m i)

def wallSum (q : ℕ) (N : ℕ → ℚ) (w : Fin D → ℕ) (n : ℕ) :=
  ∑ p : Partn D n, (q:ℚ)^hdim p.val w * pwt q N p.val

def smear (q : ℕ) (F : ℕ → ℚ) (n : ℕ) :=
  ∑ k ∈ range (n+1), wt q 1 k * F (n-k)

lemma hsym (a b : Fin D → ℕ) : hdim a b = hdim b a := by
  rw [hdim,hdim,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [min_comm,mul_comm (a j)]
end Wall

namespace Wall
open Finset Jordan Obj
variable {m : ℕ} {Y : Reps1 K m} {w : Fin D → ℕ}

lemma p_dim (K : Type) [Field K] (w : Fin D → ℕ) :
    dimB (chains K D) w = vec1 (plen w) := by
  funext j
  simp only [dimB,plen,vec1,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun l _ => Nat.mul_comm (w l) (l.val+1)

def outMap (Y : Reps1 K m) (n : ℕ) :
    Maps (K := K) (m := m) (op (asObj Y)) n ≃ Σ X : Reps1 K n, Hom (asObj X) (asObj Y) where
  toFun x := ⟨(nm K n).symm ⟨x.val.1,x.property.1⟩,⟨x.val.2,hom_iff.mpr x.property.2⟩⟩
  invFun x := ⟨(op (asObj x.1),x.2.val),(nm K n x.1).property,hom_iff.mp x.2.ok⟩
  left_inv _ := rfl
  right_inv x := by
    have he := (nm K n).symm_apply_apply x.1
    apply Sigma.ext he
    rw [Subtype.heq_iff_coe_eq]
    exact fun u => hom_iff.trans (hom_iff (X := asObj Y) (Y := asObj x.1) (u := u)).symm

def inMap (Y : Reps1 K m) (n : ℕ) :
    Maps (K := K) (m := m) (op (asObj Y))ᵀ n ≃ Σ X : Reps1 K n, Hom (asObj Y) (asObj X) :=
  (turn (op (asObj Y)) n).trans
  { toFun := fun x => ⟨(nm K n).symm ⟨x.val.1,x.property.1⟩,⟨x.val.2,hom_iff.mpr x.property.2⟩⟩
    invFun := fun x => ⟨(op (asObj x.1),x.2.val),(nm K n x.1).property,hom_iff.mp x.2.ok⟩
    left_inv := fun _ => rfl
    right_inv := fun x => by
      have he := (nm K n).symm_apply_apply x.1
      apply Sigma.ext he
      rw [Subtype.heq_iff_coe_eq]
      exact fun u => hom_iff.trans (hom_iff (X := asObj x.1) (Y := asObj Y) (u := u)).symm }

variable [Fintype K]

lemma gl_fall (K : Type) [Field K] [Fintype K] (n : ℕ) :
    gl K n = falling (Fintype.card K) n n := by
  unfold gl amount
  rw [← Nat.card_congr (unitsEquiv _),Nat.card_congr (Matrix.equiv_GL_linearindependent (𝔽 := K) n)]
  simp [indep_card]

open scoped Classical in
lemma one_orbit (K : Type) [Field K] [Fintype K] (w : Fin D → ℕ) (hn : n ≤ D)
    (f : Reps1 K n → ℚ)
    (hf : ∀ X p, Blocks (asObj X) (chains K D) p → f X = (Fintype.card K:ℚ)^hdim p w) :
    (∑ X, f X) / falling (Fintype.card K) n n =
      wallSum (Fintype.card K) (fun k => 1/falling (Fintype.card K) k k) w n := by
  classical
  have h (p : Partn D n) : dimB (chains K D) p.val = vec1 n := by rw [p_dim,p.property]
  choose R hR using fun p => coords (chains K D) ⟨_,h p⟩
  have horb (p : Partn D n) : falling (Fintype.card K) n n =
      ∑ X : Reps1 K n, (Nat.card (tpt (R p) X) : ℚ) := by
    rw [← Nat.cast_sum,← Nat.card_sigma,Nat.card_congr (Equiv.ofBijective _ (forget_bij (R p))),
      g_card]
    simp [glSize,vec1]
  rw [div_eq_iff (full_ne K _),wallSum,sum_mul]
  conv => rhs; arg 2; ext p; rw [horb p,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  obtain ⟨p,⟨U⟩⟩ := label (jcover (D := D)) (pieces (asObj X)).some (fun _ => hn)
  let a : Partn D n := ⟨p,congrFun ((p_dim K p).symm.trans U.dim.symm) 0⟩
  rw [sum_eq_single a]
  · rw [hf X p U,tpt_card _ _ ((hR a).some.iso U).choose,aut_num U (fun _ => hn)]
    have hp : (Fintype.card K:ℚ) ≠ 0 := by positivity
    have hu : (∏ l, gl K (p l)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => aut_ne _
    simp only [a,pwt,← gl_fall,one_div,prod_inv_distrib, _root_.zpow_neg]
    field_simp
  · intro b _ hne
    have : IsEmpty (tpt (R b) X) := ⟨fun s => hne (Subtype.ext (unique jtypes (hR b).some U
      ⟨s,mul_eq_one_comm.mp s.ri⟩))⟩
    simp
  simp
end Wall

open scoped Matrix

def Palin (m D : ℕ) (g : ℕ → ℚ) :=
  (∀ i j, i+j=m → i ≤ D → j ≤ D → g i = g j) ∧
  (∀ i, m < i → i ≤ D → g i = 0)

namespace Wall
open Jordan Obj Finset
variable {m : ℕ} {Y : Reps1 K m} {w : Fin D → ℕ}

theorem wall_pal (K : Type) [Field K] [Fintype K] (w : Fin D → ℕ) :
    Palin (plen w) D (smear (Fintype.card K)
      (wallSum (Fintype.card K) (fun k => 1/falling (Fintype.card K) k k) w)) := by
  classical
  obtain ⟨Y,⟨U⟩⟩ := coords (chains K D) ⟨w,p_dim K w⟩
  let T : M K (plen w) (plen w) := op (asObj Y)
  let F := wallSum (Fintype.card K) (fun k => 1/falling (Fintype.card K) k k) w
  have h (n : ℕ) (hn : n ≤ D) : F n = mapsVol T n ∧ F n = mapsVol Tᵀ n := by
    constructor
    · unfold T
      erw [mapsVol,Nat.card_congr (outMap (m := plen w) Y n),Nat.card_sigma,Nat.cast_sum]
      symm
      apply one_orbit K w hn
      intro X p V
      erw [hom_num U V,hsym,Nat.cast_pow]
    unfold T
    erw [mapsVol,Nat.card_congr (inMap (m := plen w) Y n),Nat.card_sigma,Nat.cast_sum]
    symm
    apply one_orbit K w hn
    intro X p V
    erw [hom_num V U,Nat.cast_pow]
  have e (n : ℕ) (hn : n ≤ D) : smear (Fintype.card K) F n = pinVol T n ∧
      smear (Fintype.card K) F n = pinVol Tᵀ n := by
    rw [pin_conv,pin_conv,smear]
    constructor
    · exact sum_congr rfl fun k _ => congrArg (_ * ·) (h (n-k) ((Nat.sub_le ..).trans hn)).1
    exact sum_congr rfl fun k _ => congrArg (_ * ·) (h (n-k) ((Nat.sub_le ..).trans hn)).2
  constructor
  · intro i j hij hi hj
    have hh := pin_pal (T := T) (n := i) (nm K _ Y).property (by omega)
    rw [show plen w - i = j by omega] at hh
    exact (e i hi).1.trans (hh.trans (e j hj).2.symm)
  exact fun i hmi hi => (e i hi).1.trans (pin_zero T hmi)
end Wall

end
end NilKac

/-! Largest Jordan blocks in the 1-nilpotent Hua sum. -/
namespace NilKac
open Finset
variable {V : Type} [Fintype V]
  {A : V → V → ℕ} {d c b : V → ℕ}

def energy (A : V → V → ℕ) (r : V → ℚ) (c : V → ℕ) : ℚ :=
  (∑ i, r i * (c i : ℚ)^2) - twist A c c

def drift (A : V → V → ℕ) (d : V → ℕ) (i : V) : ℚ :=
  ((∑ j, ((A i j : ℚ) + A j i) * d j) / (2 * (d i : ℚ))) - 1

lemma energy_nn (hd : c ≤ d) :
    0 ≤ energy A (drift A d) c := by
  unfold energy drift twist
  push_cast
  simp only [sub_mul, one_mul, sq, sum_sub_distrib]
  rw [sub_sub_sub_cancel_right, sub_nonneg]
  simp only [sum_div, sum_mul, add_mul, add_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => (A j i : ℚ) * d j / (2 * d i) * (c i * (c i : ℚ)))]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos (d i) with h|hi
  · simp [h,Nat.eq_zero_of_le_zero ((hd i).trans_eq h)]
  rcases Nat.eq_zero_or_pos (d j) with h|hj
  · simp [h,Nat.eq_zero_of_le_zero ((hd j).trans_eq h)]
  have hi : (0 : ℚ) < d i := by exact_mod_cast hi
  have hj : (0 : ℚ) < d j := by exact_mod_cast hj
  have h : 0 ≤ (A i j : ℚ) * ((c i : ℚ) * d j - c j * (d i : ℚ))^2 := by positivity
  field_simp
  linarith only [h]

lemma energy_self (d : V → ℕ) : energy A (drift A d) d = 0 := by
  have he (i : V) : drift A d i * (d i : ℚ)^2 =
      (∑ j, ((A i j : ℚ) * d i * d j + A j i * (d j : ℚ) * d i)) / 2 - d i * (d i : ℚ) := by
    rcases Nat.eq_zero_or_pos (d i) with h|hi
    · simp [h]
    have hi : (0 : ℚ) < d i := by exact_mod_cast hi
    unfold drift
    field_simp
    simp only [sum_add_distrib, add_mul]
    ring_nf
    simp only [mul_sum, sum_add_distrib]
    simp only [mul_comm, mul_left_comm]
    ring
  unfold energy twist
  push_cast
  simp only [he, sum_sub_distrib, sum_add_distrib, ← sum_div]
  rw [sum_comm (f := fun i j => (A j i : ℚ) * d j * d i)]
  ring

def cost (A : V → V → ℕ) (b : V → ℕ) : ℤ :=
  ∑ i, ((1 - (A i i : ℤ)) * (b i : ℤ)^2 - offset (A i i) (b i))

lemma cost_strict [DecidableEq V] (hd : b ≤ d) (hr : ∀ i, 0 < d i → 0 ≤ drift A d i)
    (he : ∀ i, 0 < d i → ∃ j, j ≠ i ∧ 0 < A i j + A j i ∧ 0 < d j) (hb : b ≠ 0) :
    0 < (cost A b : ℚ) + ∑ i, drift A d i * (b i : ℚ)^2 := by
  unfold cost
  push_cast
  rw [← sum_add_distrib]
  have h (i : V) (hi : 0 < b i) :
      0 < (1 - (A i i : ℚ)) * (b i : ℚ)^2 - offset (A i i) (b i) +
        drift A d i * (b i : ℚ)^2 := by
    by_cases hg : A i i = 0
    · have hlt : ((b i).choose 2 : ℚ) < (b i : ℚ)^2 := by
        norm_cast
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans_lt (by nlinarith [Nat.sub_add_cancel hi])
      rw [hg, offset, if_pos rfl, Nat.cast_zero, sub_zero, one_mul]
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr hlt) (mul_nonneg (hr i (hi.trans_le (hd i))) (sq_nonneg _))
    rw [offset, if_neg hg, Nat.cast_zero, sub_zero, ← add_mul]
    apply mul_pos _ (by positivity)
    obtain ⟨j,hj,hij,hdj⟩ := he i (hi.trans_le (hd i))
    have hi' : (0 : ℚ) < d i := by exact_mod_cast hi.trans_le (hd i)
    have hlt : ((A i i : ℚ) + A i i) * d i <
        ∑ k, ((A i k : ℚ) + A k i) * d k := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      refine lt_add_of_pos_left _ (sum_pos' (fun k _ => by positivity)
        ⟨j, mem_erase.mpr ⟨hj,mem_univ _⟩, ?_⟩)
      exact_mod_cast Nat.mul_pos hij hdj
    unfold drift
    field_simp
    linarith
  apply sum_pos'
  · intro i _
    rcases Nat.eq_zero_or_pos (b i) with h0|hi
    · simp [h0, offset]
    exact (h i hi).le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  exact ⟨i,mem_univ _,h _ (Nat.pos_of_ne_zero hi)⟩

def power (A : V → V → ℕ) (l : ℕ) (b x : V → ℕ) :=
  twist A b x + twist A x b + l * twist A b b

lemma twist_step (A : V → V → ℕ) (l : ℕ) (b x : V → ℕ) :
    twist A (x + l • b) (x + l • b) = twist A x x + l * power A l b x := by
  unfold power twist
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
    mul_add, mul_sub, mul_sum, add_mul, sum_add_distrib, mul_assoc, mul_left_comm, mul_comm]
  ring

lemma energy_step {r : V → ℚ} (hr : ∀ i, 0 < b i → 0 ≤ r i)
    (hb : 0 < (cost A b : ℚ) + ∑ i, r i * (b i : ℚ)^2)
    (x : V → ℕ) {l : ℕ} (hl : 0 < l) :
    energy A r x < energy A r (x + l • b) + l * ((cost A b + power A l b x : ℤ) : ℚ) := by
  unfold energy
  rw [twist_step]
  push_cast
  have hh : (∑ i, r i * (x i : ℚ)^2) + l * (∑ i, r i * (b i : ℚ)^2) ≤
      ∑ i, r i * ((x + l • b) i : ℚ)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
    rcases Nat.eq_zero_or_pos (b i) with h|h
    · simp [h]
    rw [mul_left_comm (l : ℚ), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hr i h)
    have ll : (1 : ℚ) ≤ l := by exact_mod_cast hl
    nlinarith [mul_nonneg (sub_nonneg.mpr ll) (show 0 ≤ (l : ℚ) * (b i : ℚ)^2 by positivity),
      show 0 ≤ (l : ℚ)*b i*x i by positivity]
  have hl' : (0 : ℚ) < l := by exact_mod_cast hl
  linarith only [hh, mul_pos hl' hb]

variable {p : ℕ} [Fact p.Prime]
abbrev Block (V : Type) := ℕ × (V → ℕ) × (V → ℕ)

/-- In a block (l,b,x), the largest Jordan size l has multiplicity b
and the remaining dimension is x. The loop volume is normalized by
the powers of p in the denominators at real vertices. -/
def unitVol (p : ℕ) (A : V → V → ℕ) (N : V → ℕ → ℚ) (b : V → ℕ) :=
  ∏ i, ((p : ℚ) ^ offset (A i i) (b i) * N i (b i))

def largeTerm (p : ℕ) (A : V → V → ℕ) (N : V → ℕ → ℚ)
    (F : ℕ → (V → ℕ) → ℚ) (t : Block V) :=
  (p : ℚ) ^ (cost A t.2.1 + power A t.1 t.2.1 t.2.2) *
    unitVol p A N t.2.1 * F t.1 t.2.2

structure Largest (p : ℕ) (A : V → V → ℕ) (N : V → ℕ → ℚ)
    (H : (V → ℕ) → ℚ) (F : ℕ → (V → ℕ) → ℚ)
    (S : ℕ → (V → ℕ) → Finset (Block V)) : Prop where
  loop : ∀ i, LoopRec p (A i i) (N i)
  small : ∀ c, c ≠ 0 → F 1 c = 0
  shape : ∀ L c t, t ∈ S L c → L ≤ t.1 ∧ t.2.1 ≠ 0 ∧ c = t.2.2 + t.1 • t.2.1
  split : ∀ L c, 0 < L → F L c = H c - ∑ t ∈ S L c, largeTerm p A N F t

lemma smaller {l : ℕ} (hl : 0 < l) (hb : b ≠ 0) (x : V → ℕ) :
    (∑ i, x i) < ∑ i, (x + l • b) i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  exact sum_lt_sum (fun j _ => Nat.le_add_right _ _)
    ⟨i,mem_univ _,Nat.lt_add_of_pos_right (Nat.mul_pos hl (Nat.pos_of_ne_zero hi))⟩

variable {H : (V → ℕ) → ℚ} {N : V → ℕ → ℚ}
  {F : ℕ → (V → ℕ) → ℚ} {S : ℕ → (V → ℕ) → Finset (Block V)}

/-- A single induction deals with all cutoffs and all clearing powers.
For H(c) the case of equality in the bound is needed only at the root. -/
lemma truncated [DecidableEq V] (h : Largest p A N H F S)
    (hr : ∀ i, 0 < d i → 0 ≤ drift A d i)
    (he : ∀ i, 0 < d i → ∃ j, j ≠ i ∧ 0 < A i j + A j i ∧ 0 < d j)
    (hH : ∀ x, x < d → ∃ u, Res p (H x) u)
    (c : V → ℕ) (hc : c ≤ d) (L : ℕ) (hL : 0 < L)
    (z : ℤ) (hz : energy A (drift A d) c ≤ L * (z : ℚ))
    (hlt : z ≠ 0 → c < d) (ht : z = 0 → L = 1 ∧ c ≠ 0) :
    Res p ((p : ℚ)^z * (if z = 0 then H c else F L c)) 0 := by
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hz' : 0 ≤ z := by
    have k := (energy_nn (A := A) hc).trans hz
    exact_mod_cast nonneg_of_mul_nonneg_right k (by exact_mod_cast hL)
  have hs : Res p ((p : ℚ)^z * ∑ t ∈ S L c, largeTerm p A N F t) 0 := by
    rw [mul_sum]
    suffices hsum : Res p (∑ t ∈ S L c, (p : ℚ)^z * largeTerm p A N F t)
        (∑ _ ∈ S L c, (0 : ZMod p)) by simpa using hsum
    apply Res.sum
    rintro ⟨l,b,x⟩ hmem
    obtain ⟨hl,hb,eq⟩ := h.shape _ _ _ hmem
    change L ≤ l at hl
    change c = x + l • b at eq
    have hll := lt_of_lt_of_le hL hl
    have hxc : x < c := by
      rw [eq]
      refine lt_of_le_of_ne (fun i => Nat.le_add_right _ _) ?_
      intro h'
      have hh := smaller hll hb x
      rw [← h'] at hh
      exact lt_irrefl _ hh
    let w := z + (cost A b + power A l b x)
    have hw : energy A (drift A d) x < l * (w : ℚ) := by
      have hb' : b ≤ d := by
        intro i
        apply le_trans _ (hc i)
        rw [eq]
        exact (Nat.le_mul_of_pos_left _ hll).trans (Nat.le_add_left ..)
      have e := energy_step (fun i hi => hr i (hi.trans_le (hb' i))) (cost_strict hb' hr he hb) x hll
      rw [← eq] at e
      have le : (L : ℚ) * z ≤ l * (z : ℚ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by exact_mod_cast hz')
      unfold w
      rw [Int.cast_add, mul_add]
      exact lt_of_lt_of_le e (add_le_add_left (hz.trans le) _)
    have hw0 : w ≠ 0 := by
      intro hw'
      rw [hw', Int.cast_zero, mul_zero] at hw
      exact not_lt_of_ge (energy_nn (hxc.le.trans hc)) hw
    have hi := truncated h hr he hH x (hxc.le.trans hc) l hll w hw.le
      (fun _ => hxc.trans_le hc) (fun h0 => (hw0 h0).elim)
    rw [if_neg hw0] at hi
    choose u hu using fun i => loop_normalize (h.loop i) (b i)
    have hprod := Res.prod (g := u) (S := univ) (fun i _ => hu i)
    have hh := hi.mul hprod
    rw [zero_mul] at hh
    unfold w at hh
    rw [zpow_add₀ hn] at hh
    convert hh using 1
    simp only [largeTerm, unitVol]
    ring
  split_ifs with e
  · obtain ⟨rfl,hne⟩ := ht e
    rwa [← sub_eq_zero.mp ((h.split 1 c one_pos).symm.trans (h.small c hne))] at hs
  rw [h.split L c hL, mul_sub]
  obtain ⟨u,hu⟩ := hH c (hlt e)
  simpa using ((Res.posPower (lt_of_le_of_ne hz' (Ne.symm e))).mul hu).sub hs
termination_by ∑ i, c i
decreasing_by rw [eq]; exact smaller hll hb _

/-- If the dimension lies in the fundamental chamber and there are
no isolated vertices in the support, the 1-nilpotent sum vanishes
modulo p. Only integrality in smaller dimensions is required. -/
theorem chamber [DecidableEq V] (h : Largest p A N H F S)
    (hne : d ≠ 0)
    (hch : ∀ i, 2*d i ≤ ∑ j, (A i j + A j i) * d j)
    (he : ∀ i, 0 < d i → ∃ j, j ≠ i ∧ 0 < A i j + A j i ∧ 0 < d j)
    (hH : ∀ x, x < d → ∃ u, Res p (H x) u) : Res p (H d) 0 := by
  have hr (i : V) (hi : 0 < d i) : 0 ≤ drift A d i := by
    rw [drift, sub_nonneg, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hch i
  simpa using truncated h hr he hH d le_rfl 1 one_pos 0
    (by rw [energy_self d]; simp) (by simp) (fun _ => ⟨rfl,hne⟩)

end NilKac
namespace NilKac
noncomputable section
open OMA.S_arxiv_2610_37207 Finset
variable {n D : ℕ} {A : Fin n → Fin n → ℕ} {d b c : Dimensions n}
def Hseries (q : ℕ) (A : Fin n → Fin n → ℕ) (V : Dimensions n → ℚ) (d : Dimensions n) :=
  hua q A V (size d) d

lemma hua_full {q : ℕ} (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) {V : Dimensions n → ℚ}
    (hv : V 0 = 1) (hd : ∀ i, d i ≤ D) :
    hua q A V D d = Hseries q A V d :=
  (hua_stable hq A hv hd (le_max_left D (size d))).symm.trans
    (hua_stable hq A hv (le_size d) (le_max_right _ _))

def oneVol (q : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) (b : Dimensions n) :=
  (q:ℚ)^cross A b * ∏ i, N i (b i)

variable {N : Fin n → ℕ → ℚ} {q : ℕ}

lemma oneVol_zero (h : ∀ i, LoopRec q (A i i) (N i)) : oneVol q A N 0 = 1 := by
  simp [oneVol,cross,fun i => (h i).1]

def truncH (q : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) (l : ℕ) :=
  hua q A (oneVol q A N) (l-1)

lemma cross_diag (A : Fin n → Fin n → ℕ) (b : Dimensions n) :
    cross A b = twist A b b + cost A b + shift A b := by
  unfold cross twist cost shift
  rw [sum_comm (s := univ) (t := univ),Nat.cast_sum,← sum_sub_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_erase_add univ (fun i => (A i j:ℤ) * b i * b j) (mem_univ j)]
  ring

lemma largeTerm_eq (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ)
    {l : ℕ} (hl : 0 < l) (b x : Dimensions n) :
    largeTerm q A N (truncH q A N) (l,b,x) = hterm q A (oneVol q A N) l b x := by
  have hp : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have e : cost A b + power A l b x + shift A b =
      twist A b x + twist A x b + (↑(l-1:ℕ):ℤ) * twist A b b + cross A b := by
    rw [cross_diag, Nat.cast_sub hl,Nat.cast_one,power]
    ring
  simp only [largeTerm,unitVol,prod_mul_distrib,prod_pow_eq_pow_sum,hterm,oneVol,truncH]
  rw [← shift,← zpow_natCast,← mul_assoc,← zpow_add₀ hp,e,zpow_add₀ hp]
  ring

def topSet (L : ℕ) (d : Dimensions n) : Finset (Block (Fin n)) :=
  (Ico L (max L (size d+1))).biUnion fun l =>
    ((tops l d).erase 0).image (fun b => (l,b,d-l • b))

open scoped Classical in
theorem largest_hua (hq : q ≠ 0) (h : ∀ i, LoopRec q (A i i) (N i)) :
    Largest q A N (Hseries q A (oneVol q A N)) (truncH q A N) topSet := by
  refine ⟨h,?_,?_,?_⟩
  · intro c hc
    simp [truncH,hua_nil,hc]
  · intro L c t ht
    obtain ⟨l,hl,himg⟩ := mem_biUnion.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp himg
    have he := (mem_filter.mp (mem_erase.mp hb).2).2
    exact ⟨(mem_Ico.mp hl).1,(mem_erase.mp hb).1,(tsub_add_cancel_of_le he).symm⟩
  intro L c hL
  let k := max L (size c+1)
  let f := fun l => truncH q A N l c
  have he : f k = Hseries q A (oneVol q A N) c := by
    apply hua_full hq _ (oneVol_zero h)
    intro i
    exact (le_size c i).trans (by unfold k; omega)
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm,← eq_sub_iff_add_eq,← he,show truncH q A N L c = f L from rfl,
    ← sum_Ico_sub f (show L ≤ k from le_max_left ..),topSet,sum_biUnion]
  · symm
    refine sum_congr rfl fun l hl => ?_
    have hl' := hL.trans_le (mem_Ico.mp hl).1
    rw [sum_image (fun a _ b _ he => (Prod.mk.inj (Prod.mk.inj he).2).1)]
    cases l with
    | zero => omega
    | succ l =>
      simp only [f,truncH,Nat.add_sub_cancel,hua_diff hq A (oneVol_zero h)]
      exact sum_congr rfl fun b _ => (largeTerm_eq hq A N hl' _ _).symm
  intro i _ j _ hij
  refine disjoint_left.mpr fun t hi hj => ?_
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  obtain ⟨c,_,he⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj he).1.symm

namespace Wall
open Finset Jordan
variable {i : Fin n} {t : ℕ}
def mark (i : Fin n) (k : ℕ) := k • simpleVector i
def bump (i : Fin n) (m : Fin D → Dimensions n) (a : Fin D → ℕ) :=
  fun l => m l + mark i (a l)

@[simp] lemma mark_self (i : Fin n) (k : ℕ) : mark i k i = k := by simp [mark,simpleVector]
@[simp] lemma mark_off {i j : Fin n} (k : ℕ) (h : j ≠ i) : mark i k j = 0 := by
  simp [mark,simpleVector,h]
@[simp] lemma mark_zero (i : Fin n) : mark i 0 = 0 := by simp [mark]

lemma pile_at (m : Fin D → Dimensions n) (i : Fin n) : pile m i = plen (row m i) := by
  simp [pile,plen,row,Finset.sum_apply]

lemma pile_bump (m : Fin D → Dimensions n) (i : Fin n) (a : Fin D → ℕ) :
    pile (bump i m a) = pile m + mark i (plen a) := by
  simp only [pile,bump,mark,smul_add,sum_add_distrib,smul_smul,← sum_smul,plen]

lemma lay_zero (hi : d i = 0) (m : Layers D d) (l : Fin D) : m.val l i = 0 :=
  Nat.eq_zero_of_le_zero ((pile_le _ l i).trans_eq ((congrFun m.property _).trans hi))

def strip (i : Fin n) (b : Dimensions n) := Function.update b i 0

lemma split_ly (hi : d i = 0) (m : Layers D (d + mark i t)) :
    pile (strip i ∘ m.val) = d := by
  funext j
  by_cases h : j=i
  · subst j; simp [pile,Finset.sum_apply,strip,hi]
  exact (show pile (strip i ∘ m.val) j = pile m.val j by simp [pile,Finset.sum_apply,strip,h]).trans
    ((congrFun m.property j).trans (by simp [h]))

def layered (hi : d i = 0) (D t : ℕ) :
    Layers D d × Partn D t ≃ Layers D (d+mark i t) where
  toFun x := ⟨bump i x.1.val x.2.val,by rw [pile_bump,x.1.property,x.2.property]⟩
  invFun m := (⟨_,split_ly hi m⟩,⟨row m.val i,by rw [← pile_at,m.property]; simp [hi]⟩)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · funext l j
      by_cases h : j=i
      · subst j; simp [strip,lay_zero hi]
      simp [strip,h,bump]
    funext l
    simp [row,bump,lay_zero hi]
  right_inv m := by
    apply Subtype.ext
    funext l j
    by_cases h : j=i
    · subst j; simp [strip,row,bump]
    simp [strip,h,bump]

end Wall

namespace Wall
open Jordan Finset

def outgoing (A : Fin n → Fin n → ℕ) (i : Fin n) (x : Dimensions n) :=
  ∑ j, A i j * x j
def incoming (A : Fin n → Fin n → ℕ) (i : Fin n) (x : Dimensions n) :=
  ∑ j, A j i * x j
def nearby (A : Fin n → Fin n → ℕ) (i : Fin n) (x : Dimensions n) :=
  outgoing A i x + incoming A i x

variable {i : Fin n}

lemma twist_left (A : Fin n → Fin n → ℕ) (x y z : Dimensions n) :
    twist A (x+y) z = twist A x z + twist A y z := by
  simp only [twist,Pi.add_apply,Nat.cast_add,mul_add,add_mul,sum_add_distrib]
  ring

lemma twist_right (A : Fin n → Fin n → ℕ) (x y z : Dimensions n) :
    twist A x (y+z) = twist A x y + twist A x z := by
  simp only [twist,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib]
  ring

lemma mark_left (A : Fin n → Fin n → ℕ) (i : Fin n) (s : ℕ) (x : Dimensions n) :
    twist A (mark i s) x = s * (outgoing A i x:ℤ) - s*x i := by
  unfold twist outgoing
  rw [sum_comm]
  simp [mark,simpleVector,mul_ite,ite_mul,mul_sum,mul_comm,mul_left_comm,mul_assoc]

lemma mark_right (A : Fin n → Fin n → ℕ) (i : Fin n) (s : ℕ) (x : Dimensions n) :
    twist A x (mark i s) = s * (incoming A i x:ℤ) - s*x i := by
  simp [twist,incoming,mark,simpleVector,mul_ite,ite_mul,mul_sum,mul_comm,mul_left_comm,mul_assoc]

lemma shift_pair (A : Fin n → Fin n → ℕ) (hb : b i=0) (hc : c i=0) (s t : ℕ) :
    twist A (b+mark i s) (c+mark i t) =
    twist A b c + (s:ℤ)*outgoing A i c + (t:ℤ)*incoming A i b +
      ((A i i:ℤ)-1)*s*t := by
  have h : outgoing A i (mark i t) = A i i * t := by
    simp [outgoing,mark,simpleVector,mul_ite]
  rw [twist_left,twist_right,twist_right,mark_left,mark_right,mark_left,h,mark_self,hb,hc]
  push_cast
  ring

lemma diag_rel (A : Fin n → Fin n → ℕ) (b : Dimensions n) :
    twist A b b = cross A b + ∑ j, ((A j j:ℤ)-1)*b j*b j := by
  rw [twist,cross,sum_comm (s := univ) (t := univ),← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_erase_add univ (fun i => (A i j:ℤ)*b i*b j) (mem_univ j)]
  ring

lemma shift_cross (A : Fin n → Fin n → ℕ) (hb : b i=0) (s : ℕ) :
    cross A (b+mark i s) = cross A b + s * (nearby A i b:ℤ) := by
  have he := shift_pair A hb hb s s
  rw [diag_rel,diag_rel,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => ((A j j:ℤ)-1)*b j*b j) (mem_univ i)] at he
  have e : (∑ j ∈ univ.erase i, ((A j j:ℤ)-1)*((b+mark i s) j:ℤ)*(b+mark i s) j) =
      ∑ j ∈ univ.erase i, ((A j j:ℤ)-1)*b j*b j :=
    sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [e,Pi.add_apply,mark_self,hb,zero_add] at he
  rw [nearby,Nat.cast_add]
  rw [Nat.cast_zero] at he
  linarith

end Wall

namespace Wall
open Finset Jordan
variable {i : Fin n}

lemma plen_near (A : Fin n → Fin n → ℕ) (i : Fin n) (m : Layers D d) :
    plen (nearby A i ∘ m.val) = nearby A i d := by
  refine Eq.trans ?_ (congrArg (nearby A i) m.property)
  simp only [plen,nearby,outgoing,incoming,Function.comp_apply,pile,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_add,sum_add_distrib]
  congr 1 <;> rw [sum_comm] <;>
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma bump_pow (A : Fin n → Fin n → ℕ) (hi : d i = 0) (m : Layers D d) (p : Fin D → ℕ) :
    layerPower A (bump i m.val p) + ∑ l, (p l:ℤ)*nearby A i (m.val l) =
    layerPower A m.val + hdim p (nearby A i ∘ m.val) + ((A i i:ℤ)-1)*extra p p := by
  let t (l k : Fin D) := ((min (l.val+1) (k.val+1):ℕ):ℤ)
  have hm : (∑ l, ∑ k, t l k * ((p k:ℤ)*incoming A i (m.val l))) =
      ∑ l, ∑ k, t l k * ((p l:ℤ)*incoming A i (m.val k)) := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [show t k l = t l k by simp [t,min_comm]]
  simp only [layerPower,bump,shift_pair A (lay_zero hi m _) (lay_zero hi m _),mul_add,sum_add_distrib]
  rw [hm]
  simp only [hdim,nearby,Function.comp_apply,extra,diagDim,Nat.cast_sum,Nat.cast_mul,
    t,Nat.cast_add,mul_add,add_mul,sum_add_distrib,mul_sub,mul_sum,mul_left_comm,mul_comm,mul_assoc]
  ring

end Wall

namespace Wall
open Finset Jordan
variable {i : Fin n}

def wtLay (q : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) (m : Fin D → Dimensions n) :=
  (q:ℚ)^layerPower A m * ∏ l, oneVol q A N (m l)

lemma single_add (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (h : N i 0=1)
    (hb : b i=0) (s : ℕ) : oneVol q A N (b+mark i s) =
    oneVol q A N b * (q:ℚ)^((s:ℤ)*nearby A i b) * N i s := by
  have he : (∏ j ∈ univ.erase i, N j ((b+mark i s) j)) =
      ∏ j ∈ univ.erase i, N j (b j) := prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [oneVol,oneVol,shift_cross A hb,zpow_add₀ (by exact_mod_cast hq : (q:ℚ) ≠ 0),
    ← mul_prod_erase _ _ (mem_univ i),he,← mul_prod_erase _ (fun j => N j (b j)) (mem_univ i)]
  rw [Pi.add_apply,mark_self,hb,zero_add,h]
  ring

lemma wt_bump (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (h : N i 0=1) (hi : d i = 0)
    (m : Layers D d) (p : Fin D → ℕ) :
    wtLay q A N (bump i m.val p) = wtLay q A N m.val *
      ((q:ℚ)^hdim p (nearby A i ∘ m.val) *
        ((q:ℚ)^(((A i i:ℤ)-1)*extra p p) * ∏ l, N i (p l))) := by
  have hp : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have he := congrArg (fun z : ℤ => (q:ℚ)^z) (bump_pow A hi m p)
  simp only [zpow_add₀ hp,zpow_natCast] at he
  have hv (l) := single_add hq A h (lay_zero hi m l) (p l)
  simp only [wtLay,show ∀ l, bump i m.val p l = m.val l + mark i (p l) from fun _ => rfl,
    hv,prod_mul_distrib,prodZ hp]
  linear_combination (∏ l, oneVol q A N (m.val l)) * (∏ l, N i (p l)) * he

def cursor (q g : ℕ) (N : ℕ → ℚ) (w : Fin D → ℕ) (t : ℕ) :=
  ∑ a : Partn D t, (q:ℚ)^hdim a.val w *
    ((q:ℚ)^(((g:ℤ)-1)*extra a.val a.val) * ∏ l, N (a.val l))

lemma isolate (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (h : N i 0=1) (hi : d i = 0)
    (D t : ℕ) :
    hua q A (oneVol q A N) D (d+mark i t) = ∑ m : Layers D d, wtLay q A N m.val *
      cursor q (A i i) (N i) (nearby A i ∘ m.val) t := by
  rw [hua,← Equiv.sum_comp (layered hi D t),Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [cursor,mul_sum]
  exact sum_congr rfl fun a _ => wt_bump hq A h hi m a.val
end Wall

namespace Wall
open Finset Jordan
variable {i : Fin n}

lemma cursor_loopless (A : Fin n → Fin n → ℕ) (hi : A i i=0) (q : ℕ)
    (N : ℕ → ℚ) (w : Fin D → ℕ) : cursor q (A i i) N w = wallSum q N w := by
  funext t
  simp [cursor,wallSum,hi,pwt]

lemma smear_hua (hq : q ≠ 0) (hi : d i = 0) (h : ∀ j, LoopRec q (A j j) (N j))
    (hd : ∀ j, d j ≤ D) {t : ℕ} (ht : t ≤ D) :
    smear q (fun r => Hseries q A (oneVol q A N) (d+mark i r)) t =
      ∑ m : Layers D d, wtLay q A N m.val *
        smear q (cursor q (A i i) (N i) (nearby A i ∘ m.val)) t := by
  have hD (k : ℕ) (j : Fin n) : (d+mark i (t-k)) j ≤ D := by
    by_cases e : j=i
    · subst j; simpa [hi] using (Nat.sub_le t k).trans ht
    simpa [e] using hd j
  simp only [smear,← hua_full hq A (oneVol_zero h) (hD _),isolate hq A (h i).1 hi D,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma real_pal (hq : q ≠ 0) (hi : d i = 0) (h : ∀ j, LoopRec q (A j j) (N j))
    (hd : ∀ j, d j ≤ D) (hi' : A i i = 0)
    (hs : ∀ w : Fin D → ℕ, Palin (plen w) D (smear q (wallSum q (N i) w))) :
    Palin (nearby A i d) D (smear q (fun r => Hseries q A (oneVol q A N) (d+mark i r))) := by
  have he (m : Layers D d) :
      Palin (nearby A i d) D (smear q (cursor q (A i i) (N i) (nearby A i ∘ m.val))) := by
    rw [cursor_loopless A hi']
    simpa only [plen_near] using hs (nearby A i ∘ m.val)
  constructor
  · intro u v huv hu hv
    rw [smear_hua hq hi h hd hu,smear_hua hq hi h hd hv]
    exact sum_congr rfl fun m _ => congrArg (_ * ·) ((he m).1 u v huv hu hv)
  intro u hu hD
  rw [smear_hua hq hi h hd hD]
  exact sum_eq_zero fun m _ => mul_eq_zero_of_right _ ((he m).2 _ hu hD)
end Wall

namespace Wall
open Finset
variable {p : ℕ} [Fact p.Prime] {F : ℕ → ℚ} {G : ℕ → ZMod p}

lemma rest_smear {t : ℕ} (h : ∀ k < t, Res p (F k) (G k)) :
    Res p (smear p F t - F t) (∑ k ∈ range t, G k) := by
  rw [smear,sum_range_succ',show wt p 1 0 = 1 by simp [wt],one_mul,tsub_zero,add_sub_cancel_right,
    ← sum_range_reflect G t]
  apply Res.sum
  intro k hk
  have hl : k<t := mem_range.mp hk
  rw [show t-1-k = t-(k+1) by omega]
  simpa using (wt_res (p := p) (r := 1) one_pos (k+1)).mul (h (t-(k+1)) (by omega))

lemma all_smear {t : ℕ} (h : ∀ k ≤ t, Res p (F k) (G k)) :
    Res p (smear p F t) (∑ k ∈ range (t+1), G k) := by
  rw [sum_range_succ]
  simpa only [sub_add_cancel] using
    (rest_smear (fun k (hk : k < t) => h k hk.le)).add (h t le_rfl)

lemma pal_res {m D t : ℕ} (hp : Palin m D (smear p F)) (ht : m < 2*t) (hd : t ≤ D)
    (h : ∀ k < t, Res p (F k) (G k)) :
    Res p (F t) (if 2*t=m+1 ∨ m+1<t then 0 else -G (m+1-t)) := by
  have hs := rest_smear h
  have h0 : 0<t := by omega
  have h1 := all_smear (F := F) (G := G) (t := t-1) (fun k hk => h k (by omega))
  rw [Nat.sub_add_cancel h0] at h1
  have he : Res p (smear p F (t-1) - (smear p F t - F t)) 0 := by
    simpa only [sub_self] using h1.sub hs
  have hb : Res p (F t - (smear p F t - smear p F (t-1))) 0 := by
    convert he using 1
    ring
  split
  next e =>
    have eq : smear p F t = smear p F (t-1) := by
      rcases e with e|e
      · exact hp.1 _ _ (by omega) hd (by omega)
      rw [hp.2 _ (by omega) hd,hp.2 _ (by omega) (by omega)]
    simpa [eq] using hb
  next e =>
    let r := m+1-t
    have hr : r<t := by unfold r; omega
    have ep : smear p F (t-1) = smear p F r := hp.1 _ _ (by unfold r; omega) (by omega) (by omega)
    have hv : Res p (smear p F t) (∑ k ∈ range r, G k) := by
      by_cases hz : r=0
      · have hh : m<t := by unfold r at hz; omega
        rw [hp.2 t hh hd,hz,sum_range_zero]; exact Res.zero
      rw [hp.1 t (r-1) (by unfold r at *; omega) hd (by omega)]
      have he' := all_smear (F := F) (G := G) (t := r-1) (fun k hk => h k (by omega))
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] at he'
    rw [ep] at hb
    have he' := all_smear (F := F) (G := G) (t := r) (fun k hk => h k (by omega))
    rw [sum_range_succ] at he'
    simpa only [sub_add_cancel,sub_add_cancel_left,zero_add] using hb.add (hv.sub he')
end Wall

end
end NilKac

namespace NilKac
noncomputable section
open OMA.S_arxiv_2610_37207 LieModule.Cohomology LieAlgebra TensorProduct
open scoped TensorProduct

variable {n : ℕ} {A : Fin n → Fin n → ℕ}

abbrev rel (A : Fin n → Fin n → ℕ) : LieIdeal ℂ (FreeAlgebra A) :=
  LieSubmodule.lieSpan ℂ (FreeAlgebra A) (definingRelators A)

abbrev Pos (A : Fin n → Fin n → ℕ) := FreeAlgebra A ⧸ rel A

def proj (A : Fin n → Fin n → ℕ) : FreeAlgebra A →ₗ⁅ℂ⁆ Pos A where
  toLinearMap := (rel A).toSubmodule.mkQ
  map_lie' := by intros; rfl

lemma imposed {x : FreeAlgebra A} (hx : x ∈ definingRelators A) : proj A x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (LieSubmodule.subset_lieSpan hx)

abbrev root (a : Generator A) := proj A (generator a)

section
variable {N : Type} [AddCommGroup N] [Module ℂ N]
    [LieRingModule (Pos A) N] [LieModule ℂ (Pos A) N]
    (c : twoCocycle ℂ (Pos A) N) (v : Generator A → N)

def prolong : FreeAlgebra A →ₗ⁅ℂ⁆ ofTwoCocycle c :=
  FreeLieAlgebra.lift ℂ fun a => ofProd c (root a,v a)

def first : ofTwoCocycle c →ₗ⁅ℂ⁆ Pos A where
  toFun x := ((ofProd c).symm x).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by intros; rfl

def second : ofTwoCocycle c →ₗ[ℂ] N where
  toFun x := ((ofProd c).symm x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma prolong_fst (x : FreeAlgebra A) :
    ((ofProd c).symm (prolong c v x)).1 = proj A x := by
  have he : (first c).comp (prolong c v) = proj A := by
    apply FreeLieAlgebra.hom_ext
    intro a
    rw [LieHom.comp_apply,prolong,FreeLieAlgebra.lift_of_apply]
    rfl
  exact DFunLike.congr_fun he x

def slope : FreeAlgebra A →ₗ[ℂ] N := (second c).comp (prolong c v).toLinearMap

lemma slope_of (a : Generator A) : slope c v (generator a) = v a := by
  change second c (prolong c v (FreeLieAlgebra.of ℂ a)) = _
  rw [prolong,FreeLieAlgebra.lift_of_apply]
  rfl

lemma slope_lie (x y : FreeAlgebra A) :
    slope c v ⁅x,y⁆ = c.val (proj A x) (proj A y) +
      ⁅proj A x,slope c v y⁆ - ⁅proj A y,slope c v x⁆ := by
  change second c (prolong c v ⁅x,y⁆) = _
  rw [LieHom.map_lie, ← prolong_fst c v x, ← prolong_fst c v y]
  rfl

def descend (h : ∀ x ∈ definingRelators A, slope c v x = 0) :
    Pos A →ₗ[ℂ] N :=
  (rel A).toSubmodule.liftQ (slope c v) (by
    have hh : rel A ≤ (prolong c v).ker := by
      apply LieSubmodule.lieSpan_le.mpr
      intro x hx
      apply LieHom.mem_ker.mpr
      apply (ofProd c).symm.injective
      apply Prod.ext
      · rw [prolong_fst, imposed hx]; rfl
      exact h x hx
    intro x hx
    change second c (prolong c v x) = 0
    rw [LieHom.mem_ker.mp (hh hx),map_zero])

lemma descend_lie (h : ∀ x ∈ definingRelators A, slope c v x = 0)
    (x y : Pos A) :
    descend c v h ⁅x,y⁆ = c.val x y + ⁅x,descend c v h y⁆ - ⁅y,descend c v h x⁆ := by
  obtain ⟨a,rfl⟩ := (rel A).toSubmodule.mkQ_surjective x
  obtain ⟨b,rfl⟩ := (rel A).toSubmodule.mkQ_surjective y
  exact slope_lie c v a b
end
abbrev Words (A : Fin n → Fin n → ℕ) := LieWord (Generator A)
abbrev value (x : Words A) := proj A (wordValue x)
abbrev weight (x : Words A) := wordDegree x

/- Choose homogeneous basis vectors represented by individual Lie words.
We use alternating sums over their finite subsets to compute the denominator. -/
structure WB (A : Fin n → Fin n → ℕ) where
  I : Type
  b : Module.Basis I ℂ (Pos A)
  word : I → Words A
  eq : ∀ i, value (word i) = b i

lemma basis_exists (A : Fin n → Fin n → ℕ) : Nonempty (WB A) := by
  let S := Set.range (value (A := A))
  let P := Submodule.span ℂ S
  have hbr : ∀ {x y : Pos A}, x ∈ P → y ∈ P → ⁅x,y⁆ ∈ P := by
    intro x y hx hy
    refine Submodule.span_induction₂ (p := fun x y _ _ => ⁅x,y⁆ ∈ P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact Submodule.subset_span (show ⁅value u,value v⁆ ∈ S from ⟨.bracket u v,rfl⟩)
    · intros; simp
    · intros; simp
    · intros; rw [add_lie]; apply P.add_mem <;> assumption
    · intros; rw [lie_add]; apply P.add_mem <;> assumption
    · intros; rw [smul_lie]; apply P.smul_mem; assumption
    · intros; rw [lie_smul]; apply P.smul_mem; assumption
  let T : LieSubalgebra ℂ (Pos A) := ⟨P,hbr⟩
  let f : Generator A → T := fun e =>
    ⟨root e,Submodule.subset_span (show root e ∈ S from ⟨.of e,rfl⟩)⟩
  have hh : T.incl.comp (FreeLieAlgebra.lift ℂ f) = proj A := by
    apply FreeLieAlgebra.hom_ext
    intro e
    rw [LieHom.comp_apply,FreeLieAlgebra.lift_of_apply]
    rfl
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℂ S
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range (fun i : s => (i : Pos A))) := by
    rw [Subtype.range_coe,hspan]
    intro x _
    obtain ⟨y,rfl⟩ := (rel A).toSubmodule.mkQ_surjective x
    change proj A y ∈ P
    rw [← hh]
    exact (FreeLieAlgebra.lift ℂ f y).property
  choose word hw using fun i : s => (show ∃ x, value x = (i : Pos A) from hs i.property)
  exact ⟨⟨s,Module.Basis.mk hi htop,word,fun i => (hw i).trans (Module.Basis.mk_apply hi htop i).symm⟩⟩

lemma word_pos (x : Words A) : 0 < size (weight x) := by
  induction x with
  | of e =>
    have he : ∃ i, 0 < e.val i := by
      rcases e.property with ⟨i,_,h⟩|⟨h,_⟩
      · exact ⟨i,by simp [h,simpleVector]⟩
      exact h.1
    obtain ⟨i,hi⟩ := he
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,hi⟩
  | bracket x y hx hy =>
    change 0 < size (weight x + weight y)
    rw [size_add]
    omega

lemma finite_words (k : ℕ) : {x : Words A | size (weight x) ≤ k}.Finite := by
  induction k with
  | zero =>
    apply Set.finite_empty.subset
    exact fun x h => ((word_pos x).not_ge h).elim
  | succ k ih =>
    have hg : {e : Generator A | size e.val ≤ k+1}.Finite := by
      apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
      apply (Set.finite_Iic (fun _ : Fin n => k+1)).subset
      rintro _ ⟨e,he,rfl⟩ i
      exact le_trans (Finset.single_le_sum (f := e.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) he
    apply ((hg.image LieWord.of).union (ih.image2 LieWord.bracket ih)).subset
    rintro (e|⟨x,y⟩) hx
    · exact Or.inl ⟨e,hx,rfl⟩
    change size (weight x + weight y) ≤ k + 1 at hx
    rw [size_add] at hx
    have h1 := word_pos x
    have h2 := word_pos y
    exact Or.inr ⟨x,show size (weight x) ≤ k from by omega,
      y,show size (weight y) ≤ k from by omega,rfl⟩

namespace WB
variable (C : WB A)
abbrev dim (i : C.I) := weight (C.word i)

lemma word_inj : Function.Injective C.word := by
  intro i j h
  apply C.b.injective
  rw [← C.eq,← C.eq,h]

lemma finite_box (d : Dimensions n) : {i : C.I | C.dim i ≤ d}.Finite := by
  apply Set.Finite.of_finite_image (f := C.word) _ C.word_inj.injOn
  apply (finite_words (size d)).subset
  rintro _ ⟨i,hi,rfl⟩
  exact Finset.sum_le_sum fun j _ => hi j

end WB

def tower (e f : Generator A) (m : ℕ) : FreeAlgebra A :=
  ((fun x : FreeAlgebra A => ⁅generator e,x⁆)^[m]) (generator f)

lemma tower_succ (e f : Generator A) (m : ℕ) :
    tower e f (m+1) = ⁅generator e,tower e f m⁆ := Function.iterate_succ_apply' _ _ _

variable (z : Generator A → ℂ)
abbrev diag (a : Generator A) := z a • root a
abbrev zeroC (A : Fin n → Fin n → ℕ) : twoCocycle ℂ (Pos A) (Pos A) := 0

lemma scale_tower (e f : Generator A) (m : ℕ) :
    slope (zeroC A) (diag z) (tower e f m) =
      (m * z e + z f) • proj A (tower e f m) := by
  induction m with
  | zero =>
    change slope _ _ (generator f) = _ • proj A (generator f)
    rw [slope_of]
    simp [diag]
  | succ m ih =>
    rw [tower_succ, slope_lie, ih, slope_of, LieHom.map_lie]
    change 0 + _ - ⁅_, z e • proj A (generator e)⁆ = _
    rw [zero_add,lie_smul,lie_smul,← lie_skew (proj A (tower e f m)),smul_neg,sub_neg_eq_add,
      ← add_smul,Nat.cast_succ]
    congr 1
    ring

lemma diag_rel (x : FreeAlgebra A) (hx : x ∈ definingRelators A) :
    slope (zeroC A) (diag z) x = 0 := by
  have hx0 := imposed hx
  rcases hx with ⟨e,f,_,rfl⟩|⟨e,f,_,_,rfl⟩
  · exact (scale_tower z e f 1).trans (by rw [show proj A (tower e f 1) = 0 from hx0,smul_zero])
  · exact (scale_tower z e f _).trans (by rw [show proj A (tower e f _) = 0 from hx0,smul_zero])

def grade : Pos A →ₗ[ℂ] Pos A := descend (zeroC A) (diag z) (diag_rel z)

lemma grade_root (e : Generator A) : grade z (root e) = z e • root e :=
  slope_of (zeroC A) (diag z) e

lemma grade_lie (x y : Pos A) :
    grade z ⁅x,y⁆ = ⁅x,grade z y⁆ - ⁅y,grade z x⁆ := by
  rw [grade,descend_lie]
  exact congrArg (· - _) (zero_add _)

abbrev Sq (A : Fin n → Fin n → ℕ) := Pos A ⊗[ℂ] Pos A

def cup (u v : Generator A → ℂ) : twoCochain ℂ (Pos A) (Sq A) :=
  ⟨{ toFun := fun x =>
       { toFun := fun y => grade u x ⊗ₜ[ℂ] grade v y - grade u y ⊗ₜ[ℂ] grade v x
         map_add' := by intros; simp [tmul_add,add_tmul]; abel
         map_smul' := by intros; simp [tmul_smul,smul_tmul',smul_sub] }
     map_add' := by intros; ext; simp [tmul_add,add_tmul]; abel
     map_smul' := by intros; ext; simp [tmul_smul,smul_tmul',smul_sub] },
    fun _ => sub_self _⟩

lemma cup_apply (u v : Generator A → ℂ) (x y : Pos A) :
    cup u v x y = grade u x ⊗ₜ[ℂ] grade v y - grade u y ⊗ₜ[ℂ] grade v x := rfl

def cupC (u v : Generator A → ℂ) : twoCocycle ℂ (Pos A) (Sq A) :=
  ⟨cup u v, by
    rw [mem_twoCocycle_iff]
    ext x y z
    simp only [d₂₃_apply,cup_apply,grade_lie,lie_sub,LieModule.lie_tmul_right,
      sub_tmul,tmul_sub, LinearMap.zero_apply]
    abel⟩

abbrev form (A : Fin n → Fin n → ℕ) (a b : Dimensions n) : ℂ :=
  symmetrizedEulerForm A a b

lemma fsym (A : Fin n → Fin n → ℕ) (a b : Dimensions n) : form A a b = form A b a := by
  simp only [form,symmetrizedEulerForm,add_comm]

lemma fadd (A : Fin n → Fin n → ℕ) (a b c : Dimensions n) :
    form A a (b+c) = form A a b + form A a c := by
  simp only [form,symmetrizedEulerForm,eulerForm,Pi.add_apply,Nat.cast_add,
    mul_add,add_mul,Finset.sum_add_distrib,Int.cast_add,Int.cast_sub]
  abel

lemma frow (A : Fin n → Fin n → ℕ) (i : Fin n) (b : Dimensions n) :
    symmetrizedEulerForm A (simpleVector i) b =
      2 * b i - (∑ j, A i j * (b j : ℤ)) - ∑ j, A j i * (b j : ℤ) := by
  simp [symmetrizedEulerForm,eulerForm,simpleVector,ite_mul,mul_ite]
  ring

lemma decomp (A : Fin n → Fin n → ℕ) (a b : Dimensions n) :
    (∑ i, (a i : ℂ) * form A (simpleVector i) b) = form A a b := by
  simp only [form,frow]
  simp only [symmetrizedEulerForm,eulerForm]
  push_cast
  simp only [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (a i : ℂ) * (A j i * (b j : ℂ)))]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  have e : (∑ i, (a i : ℂ)*(2*b i)) = 2 * (∑ i, (a i : ℂ)*b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_comm] at e
  linear_combination e

lemma real_diag (e : Generator A) (he : IsLooplessSimple A e.val) :
    form A e.val e.val = 2 := by
  obtain ⟨i,hi,he'⟩ := he
  rw [he',form,frow]
  simp [simpleVector,mul_ite,hi]

lemma real_off (e f : Generator A) (he : IsLooplessSimple A e.val) (hne : e ≠ f) :
    symmetrizedEulerForm A e.val f.val ≤ 0 := by
  obtain ⟨i,hi,he'⟩ := he
  rw [he']
  rcases f.property with ⟨j,hj,hf⟩ | ⟨_,hf⟩
  · have hij : i ≠ j := by
      rintro rfl
      exact hne (Subtype.ext (he'.trans hf.symm))
    rw [frow,hf]
    simp [simpleVector,hij,mul_ite]
  · exact add_nonpos (hf i).2 (hf i).1

def pairC (A : Fin n → Fin n → ℕ) : twoCocycle ℂ (Pos A) (Sq A) :=
  ∑ i : Fin n, cupC (fun a : Generator A => (a.val i : ℂ))
    (fun a : Generator A => form A (simpleVector i) a.val)

def homogeneous (x : Pos A) (d : Dimensions n) : Prop :=
  ∀ i : Fin n,
    grade (fun a : Generator A => (a.val i : ℂ)) x = (d i : ℂ) • x ∧
    grade (fun a : Generator A => form A (simpleVector i) a.val) x =
      form A (simpleVector i) d • x

lemma hom_root (a : Generator A) : homogeneous (root a) a.val :=
  fun _ => ⟨grade_root _ _,grade_root _ _⟩

lemma hom_bracket {x y : Pos A} {a b : Dimensions n}
    (hx : homogeneous x a) (hy : homogeneous y b) : homogeneous ⁅x,y⁆ (a+b) := by
  intro i
  constructor
  · rw [grade_lie,(hx i).1,(hy i).1,lie_smul,lie_smul,← lie_skew y x,smul_neg,
      sub_neg_eq_add,← add_smul,Pi.add_apply,Nat.cast_add,add_comm (b i : ℂ)]
  rw [grade_lie,(hx i).2,(hy i).2,lie_smul,lie_smul,← lie_skew y x,smul_neg,
    sub_neg_eq_add,← add_smul,fadd,add_comm (form A _ b)]

def wedge (x y : Pos A) : Sq A := x ⊗ₜ[ℂ] y - y ⊗ₜ[ℂ] x

lemma pair_eq {x y : Pos A} {a b : Dimensions n} (hx : homogeneous x a)
    (hy : homogeneous y b) :
    (pairC A).val x y = form A a b • wedge x y := by
  have h : (pairC A).val x y = ∑ i : Fin n, cup (fun t : Generator A => (t.val i : ℂ))
        (fun t : Generator A => form A (simpleVector i) t.val) x y := by
    let ev : twoCocycle ℂ (Pos A) (Sq A) →+ Sq A :=
      {toFun := fun c => c.val x y, map_zero' := rfl, map_add' := fun _ _ => rfl}
    exact map_sum ev _ _
  rw [h]
  simp_rw [cup_apply, fun i => (hx i).1, fun i => (hy i).2, fun i => (hx i).2,
    fun i => (hy i).1,smul_tmul_smul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul, decomp, decomp,
    fsym A b a, ← smul_sub]
  rfl

abbrev pre (A : Fin n → Fin n → ℕ) := slope (pairC A) (fun _ => 0)

lemma pre_bracket {x y : FreeAlgebra A} {a b : Dimensions n}
    (hx : homogeneous (proj A x) a) (hy : homogeneous (proj A y) b) :
    pre A ⁅x,y⁆ = form A a b • wedge (proj A x) (proj A y) +
      ⁅proj A x,pre A y⁆ - ⁅proj A y,pre A x⁆ := by
  rw [pre,slope_lie,pair_eq hx hy]

lemma pre_of (e : Generator A) : pre A (generator e) = 0 := slope_of _ _ _

lemma wedge_act (x y : Pos A) : ⁅x,wedge x y⁆ = wedge x ⁅x,y⁆ := by
  simp [wedge,lie_sub]

lemma tower_hom (e f : Generator A) (m : ℕ) :
    homogeneous (proj A (tower e f m)) (m • e.val + f.val) := by
  induction m with
  | zero => rw [zero_smul,zero_add]; exact hom_root _
  | succ m ih =>
    rw [tower_succ,LieHom.map_lie,succ_nsmul',add_assoc]
    exact hom_bracket (hom_root e) ih

lemma serre_coeff (e f : Generator A) (he : IsLooplessSimple A e.val) (m : ℕ) :
    pre A (tower e f (m+1)) =
      ((m+1 : ℂ) * (form A e.val f.val + m)) • wedge (root e) (proj A (tower e f m)) := by
  induction m with
  | zero =>
    rw [tower_succ,show tower e f 0 = generator f from rfl,pre_bracket (hom_root e) (hom_root f),pre_of]
    rw [pre_of,lie_zero,lie_zero,add_zero,sub_zero,Nat.cast_zero,zero_add,one_mul,add_zero]
  | succ m ih =>
    have hh (k : ℕ) : form A e.val (k • e.val + f.val) = k * 2 + form A e.val f.val := by
      induction k with
      | zero => simp
      | succ k ih' =>
        rw [succ_nsmul',add_assoc,fadd,ih',real_diag e he,Nat.cast_succ]
        ring
    rw [tower_succ e f (m+1),pre_bracket (hom_root e) (tower_hom e f (m+1)),
      pre_of,lie_zero,sub_zero,hh,ih,lie_smul]
    change _ + _ • ⁅root e,_⁆ = _
    rw [wedge_act,tower_succ,LieHom.map_lie,← add_smul,Nat.cast_succ]
    congr 1
    ring

lemma pre_rel (x : FreeAlgebra A) (hx : x ∈ definingRelators A) : pre A x = 0 := by
  rcases hx with ⟨e,f,h,rfl⟩ | ⟨e,f,he,hne,rfl⟩
  · rw [pre_bracket (hom_root e) (hom_root f),pre_of,pre_of,form,h]
    simp
  let m := (-symmetrizedEulerForm A e.val f.val).toNat
  have h := real_off e f he hne
  have hh : (1 - symmetrizedEulerForm A e.val f.val).toNat = m+1 := by unfold m; omega
  have hm : form A e.val f.val + (m : ℂ) = 0 := by
    unfold form m
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg,add_neg_cancel]
  rw [hh]
  exact (serre_coeff e f he m).trans (by rw [hm,mul_zero,zero_smul])

def delta (A : Fin n → Fin n → ℕ) := descend (pairC A) (fun _ => 0) pre_rel

lemma delta_root (e : Generator A) : delta A (root e) = 0 := pre_of e

lemma delta_lie {x y : Pos A} {a b : Dimensions n}
    (hx : homogeneous x a) (hy : homogeneous y b) :
    delta A ⁅x,y⁆ = form A a b • wedge x y + ⁅x,delta A y⁆ - ⁅y,delta A x⁆ := by
  rw [delta, descend_lie, pair_eq hx hy]

lemma hom_word (x : Words A) : homogeneous (value x) (weight x) := by
  induction x with
  | of e => exact hom_root e
  | bracket x y hx hy => exact hom_bracket hx hy

def charge : Words A → ℤ
  | .of e => symmetrizedEulerForm A e.val e.val
  | .bracket x y => charge x + charge y

abbrev refined (x : Words A) : Dimensions n × ℤ := (weight x,charge x)

def cas (A : Fin n → Fin n → ℕ) (u : Dimensions n × ℤ) :=
  form A u.1 u.1 - (u.2 : ℂ)

lemma cas_add (A : Fin n → Fin n → ℕ) (u v : Dimensions n × ℤ) :
    cas A (u+v) = cas A u + cas A v + 2 * form A u.1 v.1 := by
  simp only [cas,Prod.fst_add,Prod.snd_add,Int.cast_add,fadd]
  rw [fsym A _ u.1, fsym A (u.1+v.1) v.1, fadd, fadd,fsym A v.1 u.1]
  ring

abbrev contract (A : Fin n → Fin n → ℕ) := LieModule.toModuleHom ℂ (Pos A) (Pos A)

lemma casimir (x : Words A) :
    contract A (delta A (value x)) = cas A (refined x) • value x := by
  induction x with
  | of e =>
    change contract A (delta A (root e)) = (form A e.val e.val - form A e.val e.val) • root e
    rw [delta_root,map_zero,sub_self,zero_smul]
  | bracket x y hx hy =>
    change contract A (delta A ⁅value x,value y⁆) =
      cas A (refined x + refined y) • ⁅value x,value y⁆
    rw [delta_lie (hom_word x) (hom_word y),cas_add,map_sub,map_add,map_smul,
      LieModuleHom.map_lie, LieModuleHom.map_lie,hx,hy,lie_smul,lie_smul]
    simp only [wedge,contract,map_sub,LieModule.toModuleHom_apply]
    rw [← lie_skew (value y) (value x),sub_neg_eq_add,smul_add,smul_neg,sub_neg_eq_add]
    simp only [refined,add_smul,two_mul]
    abel

namespace WB
variable (C : WB A)

abbrev met (i : C.I) := refined (C.word i)
abbrev alpha (i j k : C.I) := C.b.coord k ⁅C.b i,C.b j⁆
abbrev tensor := C.b.tensorProduct C.b
abbrev beta (i j k : C.I) := C.tensor.coord (i,j) (delta A (C.b k))

lemma eigen (z : Generator A → ℂ) (a : C.I → ℂ) (h : ∀ i, grade z (C.b i) = a i • C.b i)
    {x : Pos A} {v : ℂ} (hx : grade z x = v • x)
    {i : C.I} (hi : C.b.coord i x ≠ 0) : a i = v := by
  have he : (C.b.coord i).comp (grade z) = a i • C.b.coord i := by
    apply C.b.ext
    intro j
    rw [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply]
    classical
    by_cases hij : i = j
    · rw [hij]
    simp [Module.Basis.coord_apply,Module.Basis.repr_self,hij]
  apply mul_right_cancel₀ hi
  change (a i • C.b.coord i) x = v • C.b.coord i x
  rw [← he,LinearMap.comp_apply,hx,map_smul]

lemma hom (i : C.I) : homogeneous (C.b i) (C.dim i) := by
  rw [← C.eq]
  exact hom_word _

lemma coord_dim {x : Pos A} {d : Dimensions n} (hx : homogeneous x d)
    {i : C.I} (hi : C.b.coord i x ≠ 0) : C.dim i = d := by
  funext j
  exact_mod_cast C.eigen _ (fun s => (C.dim s j : ℂ)) (fun t => (C.hom t j).1) (hx j).1 hi

lemma grade_charge (x : Words A) :
    grade (fun e : Generator A => form A e.val e.val) (value x) =
      (charge x : ℂ) • value x := by
  induction x with
  | of e => exact grade_root _ _
  | bracket x y hx hy =>
    change grade _ ⁅value x,value y⁆ = ((charge x + charge y : ℤ) : ℂ) • ⁅value x,value y⁆
    rw [grade_lie,hx,hy,lie_smul,lie_smul,← lie_skew (value y) (value x),smul_neg,
        sub_neg_eq_add,← add_smul,Int.cast_add,add_comm]

lemma coord_met (x : Words A) {i : C.I} (hi : C.b.coord i (value x) ≠ 0) :
    C.met i = refined x := by
  refine Prod.ext (C.coord_dim (hom_word x) hi) ?_
  have h := C.eigen _ (fun j => (charge (C.word j) : ℂ))
    (fun j => by rw [← C.eq]; exact grade_charge _) (grade_charge x) hi
  exact_mod_cast h

lemma alpha_met {i j k : C.I} (h : C.alpha i j k ≠ 0) :
    C.met k = C.met i + C.met j := by
  unfold alpha at h
  rw [← C.eq i, ← C.eq j] at h
  exact C.coord_met (.bracket (C.word i) (C.word j)) h

end WB

lemma expand_finite {J K E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [Fintype K] (b : Module.Basis J ℂ E) (e : K → J) (he : Function.Injective e)
    (x : E) (f : E →ₗ[ℂ] F)
    (hs : ∀ j, b.coord j x ≠ 0 → f (b j) ≠ 0 → ∃ k, e k = j) :
    f x = ∑ k, b.coord (e k) x • f (b (e k)) := by
  classical
  have hx := b.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
  conv_lhs => rw [← hx]
  rw [map_sum]
  simp_rw [map_smul]
  let S := (b.repr x).support
  let T := Finset.univ.image e
  let g (j : J) := b.coord j x • f (b j)
  trans ∑ j ∈ S ∪ T, g j
  · apply Finset.sum_subset Finset.subset_union_left
    intro j _ hj
    have hz : b.repr x j = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hj)
    simp [hz]
  · rw [← Finset.sum_image he.injOn (f := g)]
    symm
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro j _ hj
    by_cases h : b.coord j x = 0
    · simp only [g,h,zero_smul]
    have h' : f (b j) = 0 := by
      by_contra hn
      obtain ⟨k,hk⟩ := hs j h hn
      exact hj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩)
    simp [g,h']

namespace WB
variable (C : WB A) {D : Dimensions n}

abbrev Box (D : Dimensions n) := {i : C.I // C.dim i ≤ D}
noncomputable instance boxFintype (D : Dimensions n) : Fintype (C.Box D) := (C.finite_box D).fintype

abbrev M (s t u : C.Box D) := C.alpha s t u * C.beta s t u

lemma alpha_dim {i j k : C.I} (h : C.alpha i j k ≠ 0) :
    C.dim k = C.dim i + C.dim j := congrArg Prod.fst (C.alpha_met h)

lemma alpha_bound {i j k : C.I} (h : C.alpha i j k ≠ 0) :
    C.dim i < C.dim k ∧ C.dim j < C.dim k := by
  rw [C.alpha_dim h]
  have h1 : 0 < size (C.dim i) := word_pos _
  have h2 : 0 < size (C.dim j) := word_pos _
  constructor
  · apply lt_of_le_of_ne (fun k => Nat.le_add_right _ _)
    intro e
    have := congrArg size e
    rw [size_add] at this
    omega
  apply lt_of_le_of_ne (le_add_left le_rfl)
  intro e
  have := congrArg size e
  rw [size_add] at this
  omega

lemma support (s t u : C.Box D) (h : C.M s t u ≠ 0) :
    s ≠ t ∧ s ≠ u ∧ t ≠ u ∧ C.met s + C.met t = C.met u := by
  have hh : C.alpha s t u ≠ 0 := left_ne_zero_of_mul h
  have ht := C.alpha_bound hh
  refine ⟨?_,?_,?_,(C.alpha_met hh).symm⟩
  · rintro rfl
    simp [alpha] at hh
  · rintro rfl
    exact lt_irrefl _ ht.1
  rintro rfl
  exact lt_irrefl _ ht.2

lemma diagonal (u : C.Box D) :
    cas A (C.met u) = ∑ s : C.Box D, ∑ t : C.Box D, C.M s t u := by
  classical
  let f := (C.b.coord u.val).comp (contract A).toLinearMap
  let e (ij : C.Box D × C.Box D) := (ij.1.val, ij.2.val)
  have he : Function.Injective e := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hv (i j : C.I) : f (C.tensor (i,j)) = C.alpha i j u := by
    simp only [f,tensor,Module.Basis.tensorProduct_apply,LinearMap.comp_apply,
      contract,LieModuleHom.coe_toLinearMap,LieModule.toModuleHom_apply]
  have hc : contract A (delta A (C.b u)) = cas A (C.met u) • C.b u := by
    rw [← C.eq]
    exact casimir _
  have hh : f (delta A (C.b u)) = cas A (C.met u) := by
    change C.b.coord u.val (contract A (delta A (C.b u))) = _
    rw [hc,map_smul]
    simp [Module.Basis.coord_apply]
  rw [← hh,expand_finite C.tensor e he _ f _, Fintype.sum_prod_type]
  · simp only [e,hv,smul_eq_mul,M,beta,mul_comm]
  rintro ⟨i,j⟩ _ hn
  rw [hv] at hn
  obtain ⟨hi,hj⟩ := C.alpha_bound hn
  exact ⟨(⟨i,hi.le.trans u.property⟩,⟨j,hj.le.trans u.property⟩),rfl⟩
end WB

namespace WB
variable (C : WB A) {D : Dimensions n}
open Finset

lemma diag_zero (i j : C.I) : C.b.coord i ⁅C.b i,C.b j⁆ = 0 := by
  by_contra h
  exact lt_irrefl _ (C.alpha_bound (i := i) (j := j) (k := i) h).1

lemma left_action (s t : C.Box D) :
    C.tensor.coord (s.val,t.val) ⁅C.b s,delta A (C.b t)⁆ =
      ∑ u : C.Box D, C.M s u t := by
  classical
  let f := (C.tensor.coord (s.val,t.val)).comp
    (LieModule.toEnd ℂ (Pos A) (Sq A) (C.b s))
  let e (u : C.Box D) := (s.val,u.val)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.snd h)
  have hv (i j : C.I) : f (C.tensor (i,j)) = if i = s.val then C.alpha s j t else 0 := by
    have hz := C.diag_zero s i
    change C.b.repr ⁅C.b s,C.b i⁆ s.val = 0 at hz
    change C.tensor.coord _ ⁅C.b s,C.tensor (i,j)⁆ = _
    simp [tensor,Module.Basis.tensorProduct_apply,Module.Basis.coord_apply,
      Module.Basis.tensorProduct_repr_tmul_apply,hz,alpha,Finsupp.single_apply,mul_ite]
  change f (delta A (C.b t)) = _
  rw [expand_finite C.tensor e he _ f _]
  · simp only [e,hv, if_true,smul_eq_mul,M,beta,mul_comm]
  rintro ⟨i,j⟩ _ hn
  rw [hv] at hn
  split_ifs at hn with hi
  · exact ⟨⟨j,(C.alpha_bound hn).2.le.trans t.property⟩,Prod.ext hi.symm rfl⟩
  exact (hn rfl).elim

lemma right_action (s t : C.Box D) :
    C.tensor.coord (s.val,t.val) ⁅C.b t,delta A (C.b s)⁆ =
      - ∑ u : C.Box D, C.M u t s := by
  classical
  let f := (C.tensor.coord (s.val,t.val)).comp
    (LieModule.toEnd ℂ (Pos A) (Sq A) (C.b t))
  let e (u : C.Box D) := (u.val,t.val)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have hv (i j : C.I) : f (C.tensor (i,j)) = if j = t.val then -C.alpha i t s else 0 := by
    have hz := C.diag_zero t j
    change C.b.repr ⁅C.b t,C.b j⁆ t.val = 0 at hz
    change C.tensor.coord _ ⁅C.b t,C.tensor (i,j)⁆ = _
    rw [tensor,Module.Basis.tensorProduct_apply,LieModule.lie_tmul_right,← lie_skew (C.b t) (C.b i)]
    simp [Module.Basis.coord_apply,Module.Basis.tensorProduct_repr_tmul_apply,hz,alpha,Finsupp.single_apply,ite_mul,-lie_skew]
    split <;> simp
  change f (delta A (C.b s)) = _
  rw [expand_finite C.tensor e he _ f _]
  · simp only [e,hv, if_true,smul_eq_mul,M,beta,neg_mul,mul_comm,sum_neg_distrib]
  rintro ⟨i,j⟩ _ hn
  rw [hv] at hn
  split_ifs at hn with hj
  · exact ⟨⟨i,(C.alpha_bound (neg_ne_zero.mp hn)).1.le.trans s.property⟩,Prod.ext rfl hj.symm⟩
  exact (hn rfl).elim

lemma pair_trace (s t : C.Box D) (hne : s ≠ t) (hle : C.dim s + C.dim t ≤ D) :
    form A (C.dim s) (C.dim t) = ∑ u : C.Box D, (C.M s t u - C.M s u t - C.M u t s) := by
  classical
  have hc : C.tensor.coord (s.val,t.val) (delta A ⁅C.b s,C.b t⁆) =
      ∑ u : C.Box D, C.M s t u := by
    let f := (C.tensor.coord (s.val,t.val)).comp (delta A)
    change f ⁅C.b s,C.b t⁆ = _
    apply expand_finite C.b (fun u : C.Box D => u.val) Subtype.val_injective _ f
    intro j hj _
    have he := C.alpha_dim (i := s) (j := t) (k := j) hj
    exact ⟨⟨j,he.le.trans hle⟩,rfl⟩
  have hw : C.tensor.coord (s.val,t.val) (wedge (C.b s) (C.b t)) = 1 := by
    have hh : s.val ≠ t.val := fun h => hne (Subtype.ext h)
    simp [tensor,wedge,Module.Basis.coord_apply,Module.Basis.tensorProduct_repr_tmul_apply,hh,hh.symm]
  rw [delta_lie (C.hom s) (C.hom t),map_sub,map_add,map_smul, hw, smul_eq_mul,mul_one,
    C.left_action,C.right_action] at hc
  rw [sum_sub_distrib,sum_sub_distrib,← hc]
  abel

end WB
section
open Finset
variable {I W : Type} [Fintype I] [DecidableEq I] [AddCommMonoid W] [DecidableEq W]
  {s t u : I} {w : I → W}

def fiber (w : I → W) (D : W) := univ.filter fun X : Finset I => ∑ i ∈ X, w i = D

def bit (X : Finset I) (i : I) : ℂ := if i ∈ X then 1 else 0

def switch (X : Finset I) (s t u : I) : ℂ :=
  bit X u + bit X s * bit X t - bit X s * bit X u - bit X t * bit X u

lemma exchange (D : W) (hs : s ≠ t) (hu : s ≠ u) (hv : t ≠ u) (hw : w s + w t = w u) :
    ∑ X ∈ fiber w D, (-1 : ℂ)^X.card * switch X s t u = 0 := by
  let P (X : Finset I) := u ∈ X ∧ s ∉ X ∧ t ∉ X
  let Q (X : Finset I) := u ∉ X ∧ s ∈ X ∧ t ∈ X
  have pair : (∑ X ∈ (fiber w D).filter P, (-1 : ℂ)^X.card) =
      ∑ X ∈ (fiber w D).filter Q, -(-1 : ℂ)^X.card := by
    refine sum_nbij' (fun X => insert s (insert t (X.erase u)))
      (fun X => insert u ((X.erase s).erase t)) ?_ ?_ ?_ ?_ ?_
    · intro X h
      simp only [fiber, mem_filter, mem_univ, true_and, P] at h
      obtain ⟨hx,hux,hsx,htx⟩ := h
      have h1 : t ∉ X.erase u := by simp [htx]
      have h2 : s ∉ insert t (X.erase u) := by simp [hs,hsx]
      rw [← add_sum_erase _ _ hux] at hx
      simp [fiber,Q,sum_insert h2,sum_insert h1,← add_assoc,hw,hx,hu.symm,hv.symm]
    · intro X h
      simp only [fiber, mem_filter, mem_univ, true_and, Q] at h
      obtain ⟨hx,hux,hsx,htx⟩ := h
      have h1 : t ∈ X.erase s := by simp [htx,hs.symm]
      have h2 : u ∉ (X.erase s).erase t := by simp [hux]
      rw [← add_sum_erase _ _ hsx, ← add_sum_erase _ _ h1, ← add_assoc,hw] at hx
      simp [fiber,P,sum_insert h2,hx,hu,hv]
    · intro X h
      obtain ⟨hux,hsx,htx⟩ := (mem_filter.mp h).2
      rw [erase_insert (by simp [hs,hsx]),erase_insert (by simp [htx]),insert_erase hux]
    · intro X h
      obtain ⟨hux,hsx,htx⟩ := (mem_filter.mp h).2
      rw [erase_insert (by simp [hux]),insert_erase (mem_erase.mpr ⟨hs.symm,htx⟩),
        insert_erase hsx]
    intro X h
    obtain ⟨hux,hsx,htx⟩ := (mem_filter.mp h).2
    rw [card_insert_of_notMem (by simp [hs,hsx]), card_insert_of_notMem (by simp [htx]),
      card_erase_add_one hux, pow_succ]
    ring
  rw [← sub_eq_zero] at pair
  rw [← pair, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun X _ => ?_
  by_cases h1 : s ∈ X <;> by_cases h2 : t ∈ X <;> by_cases h3 : u ∈ X <;>
    simp [switch,bit,h1,h2,h3]

variable {D : W} {M : I → I → I → ℂ} {f : W → ℂ} {B : W → W → ℂ}

lemma open_trace (X : Finset I) :
    (∑ s, ∑ t, ∑ u, switch X s t u * M s t u) =
      (∑ u ∈ X, ∑ s, ∑ t, M s t u) +
      ∑ s ∈ X, ∑ t ∈ X, ∑ u, (M s t u - M s u t - M u t s) := by
  have trim (g : I → ℂ) : (∑ i, bit X i * g i) = ∑ i ∈ X, g i := by
    simp [bit, ite_mul]
  simp only [switch, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib]
  have e1 : (∑ s, ∑ t, ∑ u, bit X u * M s t u) = ∑ u ∈ X, ∑ s, ∑ t, M s t u := by
    simp_rw [sum_comm (f := fun t u => bit X u * M _ t u)]
    rw [sum_comm]
    simp_rw [← mul_sum,trim]
  have e2 : (∑ s, ∑ t, ∑ u, bit X s * (bit X t * M s t u)) =
      ∑ s ∈ X, ∑ t ∈ X, ∑ u, M s t u := by simp_rw [← mul_sum,trim]
  have e3 : (∑ s, ∑ t, ∑ u, bit X s * (bit X u * M s t u)) =
      ∑ s ∈ X, ∑ t ∈ X, ∑ u, M s u t := by
    simp_rw [sum_comm (f := fun t u => bit X _ * (bit X u * M _ t u))]
    simp_rw [← mul_sum,trim]
  have e4 : (∑ s, ∑ t, ∑ u, bit X t * (bit X u * M s t u)) =
      ∑ s ∈ X, ∑ t ∈ X, ∑ u, M u t s := by
    rw [sum_comm]
    simp_rw [sum_comm (f := fun s u => bit X _ * (bit X u * M s _ u))]
    simp_rw [← mul_sum,trim]
    rw [sum_comm]
  rw [e1,e2,e3,e4]
  ring

omit [Fintype I] [DecidableEq W] in
lemma quadratic_sum (hB : ∀ x y z, B x (y+z) = B x y + B x z)
    (hs : ∀ x y, B x y = B y x)
    (hf : ∀ x y, f (x+y) = f x + f y + 2*B x y)
    (X : Finset I) :
    f (∑ i ∈ X, w i) = (∑ i ∈ X, f (w i)) +
      ∑ s ∈ X, ∑ t ∈ X, if s = t then 0 else B (w s) (w t) := by
  have z (x : W) : B x 0 = 0 := by simpa using (hB x 0 0).symm
  induction X using Finset.induction_on with
  | empty => simpa [z] using (hf 0 0).symm
  | @insert a X ha ih =>
    have e : B (w a) (∑ i ∈ X, w i) = ∑ i ∈ X, B (w a) (w i) :=
      map_sum (show W →+ ℂ from ⟨⟨B (w a),z _⟩, hB (w a)⟩) w X
    have e1 : (∑ t ∈ X, if a = t then (0:ℂ) else B (w a) (w t)) =
        ∑ i ∈ X, B (w a) (w i) := sum_congr rfl fun i hi =>
      if_neg (ne_of_mem_of_not_mem hi ha).symm
    have e2 : (∑ s ∈ X, if s = a then (0:ℂ) else B (w s) (w a)) =
        ∑ i ∈ X, B (w a) (w i) := sum_congr rfl fun i hi => by
      rw [if_neg (ne_of_mem_of_not_mem hi ha),hs]
    simp only [sum_insert ha, hf, ih, e, if_true, sum_add_distrib,e1,e2]
    ring

/-- The denominator vanishes away from the Casimir quadric. In degree D
the two contraction identities are needed only inside the degree box. -/
theorem cancel (hB : ∀ x y z, B x (y+z) = B x y + B x z)
    (hs : ∀ x y, B x y = B y x)
    (hf : ∀ x y, f (x+y) = f x + f y + 2*B x y)
    (hm : ∀ s t u, M s t u ≠ 0 → s ≠ t ∧ s ≠ u ∧ t ≠ u ∧ w s + w t = w u)
    (h1 : ∀ u, f (w u) = ∑ s, ∑ t, M s t u)
    (h2 : ∀ X ∈ fiber w D, ∀ s ∈ X, ∀ t ∈ X, s ≠ t →
      B (w s) (w t) = ∑ u, (M s t u - M s u t - M u t s))
    (hne : f D ≠ 0) :
    ∑ X ∈ fiber w D, (-1 : ℂ)^X.card = 0 := by
  have van (i j k : I) :
      ∑ X ∈ fiber w D, (-1 : ℂ)^X.card * (switch X i j k * M i j k) = 0 := by
    by_cases h0 : M i j k = 0
    · simp [h0]
    obtain ⟨hij,hik,hjk,hw⟩ := hm _ _ _ h0
    simp_rw [← mul_assoc, ← sum_mul, exchange D hij hik hjk hw, zero_mul]
  have formula (X : Finset I) (hx : X ∈ fiber w D) :
      f D = ∑ i, ∑ j, ∑ k, switch X i j k * M i j k := by
    have eq := (mem_filter.mp hx).2
    rw [open_trace, ← eq, quadratic_sum hB hs hf]
    congr 1
    · exact sum_congr rfl fun i _ => h1 i
    apply sum_congr rfl
    intro s hs'
    apply sum_congr rfl
    intro t ht
    split_ifs with h
    · subst t
      have zz (i j k : I) (h : i = j ∨ i = k ∨ j = k) : M i j k = 0 := by
        by_contra hn
        obtain ⟨a,b,c,_⟩ := hm i j k hn
        tauto
      simp [zz _ _ _ (Or.inl rfl), zz _ _ _ (Or.inr (Or.inl rfl)),
        zz _ _ _ (Or.inr (Or.inr rfl))]
    exact h2 X hx s hs' t ht h
  apply (mul_eq_zero.mp (show (∑ X ∈ fiber w D, (-1 : ℂ)^X.card) * f D = 0 from ?_)).resolve_right hne
  rw [sum_mul]
  trans ∑ X ∈ fiber w D, (-1 : ℂ)^X.card * (∑ i, ∑ j, ∑ k, switch X i j k * M i j k)
  · exact sum_congr rfl fun X h => by rw [formula X h]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [sum_comm]
  exact sum_eq_zero fun k _ => van i j k

end

namespace WB
open Finset
variable (C : WB A) {D : Dimensions n}
abbrev wt (s : C.Box D) := C.met s.val

open Classical in
theorem off_quadric (D : Dimensions n) (q : ℤ)
    (h : cas A (D,q) ≠ 0) :
    ∑ X ∈ fiber (fun s : C.Box D => C.wt s) (D,q), (-1 : ℂ)^X.card = 0 := by
  refine cancel (M := C.M) (B := fun a b => form A a.1 b.1)
    (fun _ _ _ => fadd _ _ _ _) (fun _ _ => fsym _ _ _)
    (cas_add A) C.support C.diagonal ?_ h
  intro X hx s hs t ht hst
  apply C.pair_trace s t hst
  have hsum : (∑ i ∈ X, C.dim i.val) = D := by
    have hh := congrArg Prod.fst (mem_filter.mp hx).2
    rw [Prod.fst_sum] at hh
    exact hh
  apply le_trans _ hsum.le
  rw [← add_sum_erase _ _ hs]
  exact add_le_add_right (single_le_sum (f := fun i : C.Box D => C.dim i.val)
    (fun _ _ => bot_le) (mem_erase.mpr ⟨hst.symm,ht⟩)) _

end WB

namespace WB
open Submodule
variable (C : WB A)

abbrev Slice (d : Dimensions n) := {i : C.I // C.dim i = d}

noncomputable instance sliceFintype (d : Dimensions n) : Fintype (C.Slice d) :=
  ((C.finite_box d).subset (show {i : C.I | C.dim i = d} ⊆ {i | C.dim i ≤ d} from
    fun _ h => le_of_eq h)).fintype

lemma dimension (d : Dimensions n) : rootDimension A d = Fintype.card (C.Slice d) := by
  classical
  let f : C.Slice d → Pos A := fun i => C.b i
  have hi : LinearIndependent ℂ f :=
    C.b.linearIndependent.comp (fun i : C.Slice d => i.val) Subtype.val_injective
  rw [← finrank_span_eq_card hi,rootDimension]
  rw [map_span]
  apply congrArg (fun p : Submodule ℂ (Pos A) => Module.finrank ℂ p)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change value x ∈ span ℂ (Set.range f)
    have hh := expand_finite C.b (fun i : C.Slice d => i.val) Subtype.val_injective
      (value x) LinearMap.id (fun i hi' _ => ⟨⟨i,(C.coord_dim (hom_word x) hi').trans hx⟩,rfl⟩)
    rw [LinearMap.id_apply] at hh
    rw [hh]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i : f i ∈ Set.range f))
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨wordValue (C.word i),⟨C.word i,i.property,rfl⟩,C.eq _⟩
end WB

abbrev sym (A : Fin n → Fin n → ℕ) := symmetrizedEulerForm A

def imag (e : Generator A) :=
  ∀ i : Fin n, eulerForm A e.val (simpleVector i) ≤ 0 ∧ eulerForm A (simpleVector i) e.val ≤ 0

def dominant (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  ∀ i : Fin n, A i i = 0 → sym A (simpleVector i) d ≤ 0

lemma sym_add (a b c : Dimensions n) : sym A a (b+c) = sym A a b + sym A a c := by
  have := fadd A a b c
  unfold form at this
  exact_mod_cast this

lemma sym_comm (a b : Dimensions n) : sym A a b = sym A b a := add_comm _ _

lemma sym_le (e : Generator A) (h : imag e) (d : Dimensions n) : sym A e.val d ≤ 0 := by
  have h1 : sym A d e.val = ∑ i, (d i : ℤ) * sym A (simpleVector i) e.val := by
    have hh := (decomp A d e.val).symm
    unfold form at hh
    exact_mod_cast hh
  rw [sym_comm,h1]
  exact Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (by omega) (add_nonpos (h i).2 (h i).1)

lemma sym_anti {e : Generator A} (h : imag e) {d c : Dimensions n} (hc : c ≤ d) :
    sym A e.val d ≤ sym A e.val c := by
  have h' := sym_add (A := A) e.val c (d-c)
  rw [add_tsub_cancel_of_le hc] at h'
  exact h'.le.trans (add_le_of_nonpos_right (sym_le e h _))

lemma charge_ge {d : Dimensions n} (hd : dominant A d) (x : Words A) (hx : weight x ≤ d) :
    sym A (weight x) d ≤ charge x := by
  induction x with
  | of e =>
    change sym A e.val d ≤ sym A e.val e.val
    rcases e.property with ⟨i,hi,he⟩|⟨_,h⟩
    · rw [he]
      apply (hd i hi).trans
      rw [sym,frow]
      simp [simpleVector,mul_ite,hi]
    exact sym_anti (e := e) h hx
  | bracket x y h1 h2 =>
    change weight x + weight y ≤ d at hx
    change sym A (weight x + weight y) d ≤ charge x + charge y
    rw [sym_comm,sym_add,sym_comm d,sym_comm d]
    exact add_le_add (h1 (le_trans (le_self_add) hx)) (h2 (le_trans le_add_self hx))

lemma charge_eq {d : Dimensions n} (hd : dominant A d) (x : Words A) (hx : weight x ≤ d)
    (hv : value x ≠ 0) (he : sym A (weight x) d = charge x) :
    ∃ e : Generator A, x = .of e ∧ imag e := by
  induction x with
  | of e =>
    refine ⟨e,rfl,?_⟩
    rcases e.property with ⟨i,hi,hei⟩|⟨_,h⟩
    · change sym A e.val d = sym A e.val e.val at he
      have h2 : sym A e.val e.val = 2 := by
        have hh := real_diag e ⟨i,hi,hei⟩
        unfold form at hh
        exact_mod_cast hh
      rw [h2,hei] at he
      exact False.elim (by have := hd i hi; omega)
    exact h
  | bracket x y ix iy =>
    change weight x + weight y ≤ d at hx
    change ⁅value x,value y⁆ ≠ 0 at hv
    change sym A (weight x + weight y) d = charge x + charge y at he
    rw [sym_comm,sym_add,sym_comm d,sym_comm d] at he
    have hx' := le_trans le_self_add hx
    have hy' := le_trans le_add_self hx
    have wx := charge_ge hd x hx'
    have wy := charge_ge hd y hy'
    obtain ⟨e,rfl,he'⟩ := ix hx' (fun h => hv (by rw [h,zero_lie])) (by omega)
    obtain ⟨f,rfl,hf'⟩ := iy hy' (fun h => hv (by rw [h,lie_zero])) (by omega)
    have hi := sym_anti (e := e) he' hx
    change sym A e.val d ≤ sym A e.val (e.val + f.val) at hi
    rw [sym_add] at hi
    have heq : sym A e.val d = sym A e.val e.val := by
      change sym A (weight (.of e)) d = charge (.of e)
      omega
    have h0 : sym A e.val f.val = 0 := by have := sym_le e he' f.val; omega
    exact (hv (imposed (show ⁅generator e,generator f⁆ ∈ definingRelators A from
      Or.inl ⟨e,f,h0,rfl⟩))).elim

namespace WB
open Finset
open scoped Classical

variable (C : WB A) {D : Dimensions n}
abbrev deg (s : C.Box D) := C.dim s.val

def denom (D : Dimensions n) := ∑ X ∈ fiber (C.deg (D := D)) D, (-1 : ℂ)^X.card

lemma reduce_to_quadric (D : Dimensions n) :
    C.denom D = ∑ X ∈ fiber (C.wt (D := D)) (D,sym A D D), (-1 : ℂ)^X.card := by
  let F := fiber (C.deg (D := D)) D
  let g (X : Finset (C.Box D)) := (∑ i ∈ X, C.wt i).2
  have hf (q : ℤ) : F.filter (fun X => g X = q) = fiber (C.wt (D := D)) (D,q) := by
    ext X
    simp only [F,fiber,mem_filter,mem_univ,true_and,g]
    rw [Prod.ext_iff, Prod.fst_sum]
  let T := insert (sym A D D) (F.image g)
  have ht (X : Finset (C.Box D)) (hx : X ∈ F) : g X ∈ T :=
    mem_insert_of_mem (mem_image_of_mem _ hx)
  unfold denom
  rw [← sum_fiberwise_of_maps_to ht, sum_eq_single_of_mem (sym A D D) (mem_insert_self _ _)]
  · rw [hf]
  intro q _ hq
  rw [hf]
  apply C.off_quadric
  simp only [cas,form,sub_ne_zero]
  exact_mod_cast Ne.symm hq

lemma classify {X : Finset (C.Box D)} (hd : dominant A D)
    (hx : X ∈ fiber (C.wt (D := D)) (D,sym A D D)) :
    ∀ i ∈ X, ∃ e, C.word i.val = .of e ∧ imag e ∧ sym A e.val D = sym A e.val e.val := by
  have he := (mem_filter.mp hx).2
  rw [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum] at he
  have hdim : ∑ i ∈ X, C.deg i = D := he.1
  have hcharge : ∑ i ∈ X, charge (C.word i.val) = sym A D D := he.2
  have hsum : (∑ i ∈ X, sym A (C.deg i) D) = ∑ i ∈ X, charge (C.word i.val) := by
    let f : Dimensions n →+ ℤ :=
      { toFun := fun d => sym A d D
        map_zero' := by simp [sym,symmetrizedEulerForm,eulerForm]
        map_add' := fun x y => by
          rw [sym_comm,sym_add,sym_comm D,sym_comm D] }
    rw [hcharge]
    exact (map_sum f C.deg X).symm.trans (congrArg f hdim)
  have hh := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ X) =>
    charge_ge hd (C.word i.val) i.property)).mp hsum
  intro i hi
  have h := hh i hi
  obtain ⟨e,he',him⟩ := charge_eq hd (C.word i.val) i.property
    (by rw [C.eq]; exact C.b.ne_zero _) h
  refine ⟨e,he',him,?_⟩
  rw [he'] at h
  exact h

end WB

namespace WB
variable (C : WB A)

open Classical in
lemma has_letter (a : Generator A) : ∃ i, C.word i = .of a := by
  let : LieRing ℂ := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  let f : FreeAlgebra A →ₗ⁅ℂ⁆ ℂ :=
    FreeLieAlgebra.lift ℂ (fun e : Generator A => if e = a then (1:ℂ) else 0)
  have hf (x y : FreeAlgebra A) : f ⁅x,y⁆ = 0 := by
    rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,mul_comm,sub_self]
  have hker : rel A ≤ f.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    intro x hx
    apply LieHom.mem_ker.mpr
    rcases hx with ⟨e,g,_,rfl⟩|⟨e,g,he,hg,rfl⟩
    · exact hf _ _
    have h := real_off e g he hg
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (show (1 - symmetrizedEulerForm A e.val g.val).toNat ≠ 0 by omega)
    rw [hm,Function.iterate_succ_apply']
    exact hf _ _
  let F := (rel A).toSubmodule.liftQ f.toLinearMap (show (rel A).toSubmodule ≤
    LinearMap.ker f.toLinearMap from hker)
  by_contra! hn
  have hz : F = 0 := by
    apply C.b.ext
    intro i
    rw [← C.eq]
    change f (wordValue (C.word i)) = 0
    cases h : C.word i with
    | bracket x y => exact hf _ _
    | of e =>
      have he : e ≠ a := by rintro rfl; exact hn i h
      change f (FreeLieAlgebra.of ℂ e) = 0
      simp [f,he]
  have hone : F (root a) = 1 := by
    change f (FreeLieAlgebra.of ℂ a) = 1
    simp [f]
  rw [hz,LinearMap.zero_apply] at hone
  exact zero_ne_one hone

def letter (a : Generator A) := (C.has_letter a).choose
lemma word_letter (a : Generator A) : C.word (C.letter a) = .of a := (C.has_letter a).choose_spec
lemma letter_dim (a : Generator A) : C.dim (C.letter a) = a.val := by
  rw [dim,C.word_letter]; rfl
end WB

abbrev Atom (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  {e : Generator A // e.val ≤ d ∧ imag e ∧ sym A e.val d = sym A e.val e.val}

def atomDim {d : Dimensions n} (e : Atom A d) := e.val.val

noncomputable instance atomFintype (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    Fintype (Atom A d) :=
  Fintype.ofInjective (fun e => (⟨atomDim e,e.property.1⟩ : Set.Iic d))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iic d => x.val) h)))

open Classical in
def signedAtoms (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  ∑ X ∈ fiber (atomDim (A := A) (d := d)) d, (-1 : ℂ)^X.card

lemma sym_sum {J : Type} (X : Finset J) (d : Dimensions n) (w : J → Dimensions n) :
    sym A (∑ i ∈ X, w i) d = ∑ i ∈ X, sym A (w i) d := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [sym,symmetrizedEulerForm,eulerForm]
  | @insert i X h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, sym_comm, sym_add,
      sym_comm d, sym_comm d, ih]

namespace WB
open Finset
open scoped Classical
variable (C : WB A) {D : Dimensions n}

def emb (D : Dimensions n) : Atom A D ↪ C.Box D where
  toFun e := ⟨C.letter e.val, by rw [C.letter_dim]; exact e.property.1⟩
  inj' := by
    intro e f h
    have hh : C.letter e.val = C.letter f.val := congrArg Subtype.val h
    apply Subtype.ext
    exact LieWord.of.inj (by rw [← C.word_letter e.val,← C.word_letter f.val,hh])

lemma atom_sum (X : Finset (Atom A D)) :
    (∑ i ∈ X.map (C.emb D), C.wt i) =
      (∑ e ∈ X, atomDim e, sym A (∑ e ∈ X, atomDim e) D) := by
  rw [sum_map,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,sym_sum]
  constructor
  · exact sum_congr rfl fun e _ => C.letter_dim e.val
  apply sum_congr rfl
  intro e _
  change charge (C.word (C.letter e.val)) = _
  rw [C.word_letter]
  exact e.property.2.2.symm

theorem chamber_rule (hd : dominant A D) : C.denom D = signedAtoms A D := by
  rw [C.reduce_to_quadric]
  symm
  unfold signedAtoms
  refine sum_nbij (fun X => X.map (C.emb D)) ?_ (map_injective _).injOn ?_ ?_
  · intro X hx
    have h := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [C.atom_sum,h]⟩
  · intro X hx
    have h := C.classify hd hx
    have hs : ∀ i ∈ X, ∃ e : Atom A D, C.emb D e = i := by
      intro i hi
      obtain ⟨e,he,him,he'⟩ := h i hi
      have hl : e.val ≤ D := by
        have hh : weight (C.word i.val) ≤ D := i.property
        rw [he] at hh
        exact hh
      refine ⟨⟨e,hl,him,he'⟩,Subtype.ext (C.word_inj ?_)⟩
      exact (C.word_letter e).trans he.symm
    let Y := univ.filter fun e => C.emb D e ∈ X
    have hy : Y.map (C.emb D) = X := by
      ext i
      rw [mem_map]
      constructor
      · rintro ⟨e,he,rfl⟩
        exact (mem_filter.mp he).2
      intro hi
      obtain ⟨e,he⟩ := hs i hi
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hi⟩,he⟩
    refine ⟨Y,mem_filter.mpr ⟨mem_univ _,?_⟩,hy⟩
    have hh := (mem_filter.mp hx).2
    rw [← hy,C.atom_sum] at hh
    exact congrArg Prod.fst hh
  intro X _
  rw [card_map]

end WB

namespace WB
variable (C : WB A) (e : Generator A)

abbrev piE := C.b.coord (C.letter e)

lemma b_letter : C.b (C.letter e) = root e := by
  rw [← C.eq,C.word_letter]
  rfl

lemma pi_one : C.piE e (root e) = 1 := by
  rw [← C.b_letter]
  simp [piE]

lemma pi_lie (he : IsLooplessSimple A e.val) (x y : Pos A) : C.piE e ⁅x,y⁆ = 0 := by
  let : LieRing (Module.End ℂ (Pos A)) := LieRing.ofAssociativeRing
  have hz : (LieModule.toEnd ℂ (Pos A) (Pos A)).toLinearMap.compr₂ (C.piE e) = 0 := by
    apply C.b.ext
    intro i
    apply C.b.ext
    intro j
    change C.alpha i j (C.letter e) = 0
    by_contra hn
    have hdim : C.dim (C.letter e) = C.dim i + C.dim j := congrArg Prod.fst (C.alpha_met hn)
    rw [C.letter_dim] at hdim
    have h := congrArg size hdim
    obtain ⟨k,_,he'⟩ := he
    rw [size_add,he'] at h
    have hi : 0 < size (C.dim i) := word_pos _
    have hj : 0 < size (C.dim j) := word_pos _
    rw [show size (simpleVector k) = 1 by simp [size,simpleVector]] at h
    omega
  exact DFunLike.congr_fun (DFunLike.congr_fun hz x) y

def takeR : Sq A →ₗ[ℂ] Pos A :=
  (TensorProduct.rid ℂ (Pos A)).toLinearMap.comp ((C.piE e).lTensor (Pos A))

lemma takeR_apply (x y : Pos A) : C.takeR e (x ⊗ₜ[ℂ] y) = C.piE e y • x := by
  simp [takeR]

lemma takeR_lie (he : IsLooplessSimple A e.val) (x : Pos A) (t : Sq A) :
    C.takeR e ⁅x,t⁆ = ⁅x,C.takeR e t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => rw [LieModule.lie_tmul_right,map_add,C.takeR_apply,C.takeR_apply,
      C.pi_lie e he,zero_smul,add_zero,C.takeR_apply,lie_smul]
  | add x y hx hy => rw [lie_add,map_add,map_add,lie_add,hx,hy]

def down := (C.takeR e).comp (delta A)
def up (e : Generator A) := (LieModule.toEnd ℂ (Pos A) (Pos A) (root e))

lemma down_root (a : Generator A) : C.down e (root a) = 0 := by
  rw [down,LinearMap.comp_apply,delta_root,map_zero]

lemma down_lie (he : IsLooplessSimple A e.val) {x y : Pos A} {a b : Dimensions n}
    (hx : homogeneous x a) (hy : homogeneous y b) :
    C.down e ⁅x,y⁆ = form A a b • (C.piE e y • x - C.piE e x • y) +
      ⁅x,C.down e y⁆ - ⁅y,C.down e x⁆ := by
  simp only [down,LinearMap.comp_apply,delta_lie hx hy,map_add,map_sub,map_smul,wedge,
    C.takeR_apply,C.takeR_lie e he]

lemma pi_down (he : IsLooplessSimple A e.val) (x : Pos A) : C.piE e (C.down e x) = 0 := by
  have hz : (C.piE e).comp (C.down e) = 0 := by
    apply C.b.ext
    intro i
    rw [LinearMap.comp_apply,← C.eq,LinearMap.zero_apply]
    cases C.word i with
    | of a => rw [show value (.of a) = root a from rfl,C.down_root,map_zero]
    | bracket u v =>
      change C.piE e (C.down e ⁅value u,value v⁆) = 0
      rw [C.down_lie e he (hom_word u) (hom_word v)]
      simp only [map_sub,map_add,map_smul,C.pi_lie e he,smul_eq_mul]
      ring
  exact DFunLike.congr_fun hz x

end WB

namespace WB
variable (C : WB A) (e : Generator A)

def score (z : Generator A → ℂ) : Words A → ℂ
  | .of a => z a
  | .bracket x y => score z x + score z y

lemma weight_lie {z : Generator A → ℂ} {u v : ℂ} {x y : Pos A}
    (hx : grade z x = u • x) (hy : grade z y = v • y) :
    grade z ⁅x,y⁆ = (u+v) • ⁅x,y⁆ := by
  rw [grade_lie,hx,hy,lie_smul,lie_smul,← lie_skew y x,smul_neg,
    sub_neg_eq_add,← add_smul,add_comm]

lemma weight_word (z : Generator A → ℂ) (x : Words A) :
    grade z (value x) = score z x • value x := by
  induction x with
  | of a => exact grade_root _ _
  | bracket x y hx hy => exact weight_lie hx hy

lemma score_nonzero (z : Generator A → ℂ) (x : Words A) (h : C.piE e (value x) ≠ 0) :
    score z x = z e := by
  have k := C.eigen z (fun i => score z (C.word i)) (fun i => by rw [← C.eq]; exact weight_word _ _)
    (weight_word z x) h
  rw [C.word_letter] at k
  exact k.symm

lemma down_word (he : IsLooplessSimple A e.val) (z : Generator A → ℂ) (x : Words A) :
    grade z (C.down e (value x)) = (score z x - z e) • C.down e (value x) := by
  have H (u v : Words A) :
      grade z (C.piE e (value u) • value v) =
        (score z u + score z v - z e) • (C.piE e (value u) • value v) := by
    by_cases h : C.piE e (value u) = 0
    · simp [h]
    rw [map_smul, weight_word,C.score_nonzero e z u h,add_comm,add_sub_cancel_right,
      smul_comm]
  induction x with
  | of a =>
    change grade z (C.down e (root a)) = _ • C.down e (root a)
    rw [C.down_root,map_zero,smul_zero]
  | bracket x y hx hy =>
    change grade z (C.down e ⁅value x,value y⁆) =
      (score z x + score z y - z e) • C.down e ⁅value x,value y⁆
    rw [C.down_lie e he (hom_word x) (hom_word y),map_sub,map_add,map_smul,map_sub,
      weight_lie (weight_word z x) hy,weight_lie (weight_word z y) hx,H,H]
    rw [show score z y + score z x = score z x + score z y by ring,
      ← add_sub_assoc,← add_sub_assoc,add_comm (score z y)]
    rw [← smul_sub,smul_comm (form _ _ _),← smul_add,← smul_sub]

lemma down_grade (he : IsLooplessSimple A e.val) {z : Generator A → ℂ}
    {x : Pos A} {u : ℂ} (hx : grade z x = u • x) :
    grade z (C.down e x) = (u - z e) • C.down e x := by
  have h : (grade z).comp (C.down e) = (C.down e).comp (grade z) - z e • C.down e := by
    apply C.b.ext
    intro i
    rw [← C.eq,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.smul_apply,C.down_word e he,weight_word,map_smul,sub_smul]
  rw [← LinearMap.comp_apply,h,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    hx,map_smul,sub_smul]
end WB

namespace WB
variable (C : WB A) (e : Generator A)

def H (e : Generator A) := grade (fun a : Generator A => form A e.val a.val)

lemma H_word (x : Words A) : H e (value x) = form A e.val (weight x) • value x := by
  induction x with
  | of a => exact grade_root _ _
  | bracket x y hx hy =>
    change H e ⁅value x,value y⁆ = form A e.val (weight x + weight y) • ⁅value x,value y⁆
    rw [fadd]
    exact weight_lie hx hy

lemma H_basis (i : C.I) : H e (C.b i) = form A e.val (C.dim i) • C.b i := by
  rw [← C.eq]; exact H_word _ _

lemma sl (he : IsLooplessSimple A e.val) (x : Pos A) (hx : C.piE e x = 0) :
    up e (C.down e x) = C.down e (up e x) + H e x := by
  have hm : (C.down e).comp (up e) = (up e).comp (C.down e) - H e +
      (C.piE e).smulRight ((2:ℂ) • root e) := by
    apply C.b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply,LinearMap.smulRight_apply,C.H_basis e]
    change C.down e ⁅root e,C.b i⁆ = ⁅root e,C.down e (C.b i)⁆ - _ + _
    rw [C.down_lie e he (hom_root e) (C.hom i),C.down_root,lie_zero,sub_zero,
      C.pi_one,one_smul,smul_sub]
    by_cases hi : i = C.letter e
    · rw [hi,C.letter_dim,real_diag e he,smul_comm]; abel
    have hz : C.piE e (C.b i) = 0 := by simp [piE,hi]
    rw [hz,zero_smul,zero_smul,smul_zero]; abel
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply (C.down e),hm,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smulRight_apply,hx,zero_smul,add_zero,sub_add_cancel]

def P (h : ℤ) (x : Pos A) := C.piE e x = 0 ∧ H e x = (h:ℂ) • x

lemma p_up (he : IsLooplessSimple A e.val) (h : ℤ) (x : Pos A) (hx : C.P e h x) :
    C.P e (h+2) (up e x) := by
  refine ⟨C.pi_lie e he (root e) x,?_⟩
  have hh := weight_lie (grade_root (fun a : Generator A => form A e.val a.val) e) hx.2
  rw [real_diag e he,add_comm] at hh
  push_cast
  exact hh

lemma p_down (he : IsLooplessSimple A e.val) (h : ℤ) (x : Pos A) (hx : C.P e h x) :
    C.P e (h-2) (C.down e x) := by
  refine ⟨C.pi_down e he _,?_⟩
  have hh := C.down_grade e he hx.2
  rw [real_diag e he] at hh
  push_cast
  exact hh
end WB

namespace WB
variable (C : WB A) (e : Generator A)

lemma kill_lie (m k : ℕ) (x y : Pos A) (hx : (up e ^ m) x = 0) (hy : (up e ^ k) y = 0) :
    (up e ^ (m+k)) ⁅x,y⁆ = 0 := by
  induction m generalizing x k y with
  | zero =>
    change x = 0 at hx
    rw [hx,zero_lie,map_zero]
  | succ m ih =>
    induction k generalizing y with
    | zero =>
      change y = 0 at hy
      rw [hy,lie_zero,map_zero]
    | succ k ik =>
      have h : up e ⁅x,y⁆ = ⁅up e x,y⁆ + ⁅x,up e y⁆ := leibniz_lie (root e) _ _
      rw [pow_succ,Module.End.mul_apply] at hx hy
      rw [← Nat.add_assoc,pow_succ,Module.End.mul_apply,h,map_add,ik _ hy,
        add_zero,show m+1+k = m+(k+1) by omega]
      exact ih _ _ _ hx (by rw [pow_succ,Module.End.mul_apply]; exact hy)

lemma kill_word (he : IsLooplessSimple A e.val) (x : Words A) :
    ∃ m : ℕ, (up e ^ m) (value x) = 0 := by
  induction x with
  | of a =>
    by_cases ha : e = a
    · subst a
      exact ⟨1,by rw [pow_one]; exact lie_self (root e)⟩
    let k := (1 - symmetrizedEulerForm A e.val a.val).toNat
    have hh (m : ℕ) : (up e ^ m) (value (.of a)) = proj A (tower e a m) := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,tower_succ,LieHom.map_lie]; rfl
    exact ⟨k,(hh k).trans (imposed (Or.inr ⟨e,a,he,ha,rfl⟩))⟩
  | bracket x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨k,hk⟩ := hy
    exact ⟨m+k,kill_lie e m k _ _ hm hk⟩

lemma kill_up (he : IsLooplessSimple A e.val) (x : Pos A) :
    ∃ m : ℕ, (up e ^ m) x = 0 := by
  obtain ⟨B⟩ := basis_exists A
  have h : x ∈ Submodule.span ℂ (Set.range B.b) := by simp
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    rw [← B.eq]
    exact kill_word e he _
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨k,hk⟩ := hy
    refine ⟨m+k,?_⟩
    rw [map_add,pow_add,Module.End.mul_apply (up e ^ m) (up e ^ k) y,hk,map_zero,
      add_zero,← pow_add,add_comm,pow_add,Module.End.mul_apply,hm,map_zero]
  | smul a x _ hx =>
    obtain ⟨m,hm⟩ := hx
    exact ⟨m,by rw [map_smul,hm,smul_zero]⟩
end WB
section String
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  (E F : M →ₗ[ℂ] M) (P : ℤ → M → Prop)
  (he : ∀ h x, P h x → P (h+2) (E x))
  (hf : ∀ h x, P h x → P (h-2) (F x))
  (hc : ∀ h x, P h x → E (F x) = F (E x) + (h : ℂ) • x)

include hf hc in
lemma string_formula {h : ℤ} {x : M} (hx : P h x) (n : ℕ) :
    E ((F : M → M)^[n+1] x) =
      (F : M → M)^[n+1] (E x) + (((n:ℂ)+1) * ((h:ℂ)-n)) • (F : M → M)^[n] x := by
  induction n generalizing x h with
  | zero => simpa using hc h x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih (hf _ _ hx),hc _ _ hx]
    have hadd (j : ℕ) (a b : M) (t : ℂ) :
        (F : M → M)^[j] (a + t • b) = (F : M → M)^[j] a + t • (F : M → M)^[j] b := by
      induction j with
      | zero => rfl
      | succ j hj => simp only [Function.iterate_succ_apply',hj,map_add,map_smul]
    rw [hadd,← Function.iterate_succ_apply,← Function.iterate_succ_apply,
      add_assoc,← add_smul]
    push_cast
    congr 2
    ring

include he hf hc in
lemma string_inj {h : ℤ} {x : M} (hx : P h x) (m : ℕ) (hm : (E : M → M)^[m] x = 0)
    (n : ℕ) (hn : (n:ℤ) ≤ h) (hz : (F : M → M)^[n] x = 0) : x = 0 := by
  induction m generalizing x h n with
  | zero => exact hm
  | succ m ih =>
    induction n with
    | zero => exact hz
    | succ n j =>
      have hh := string_formula E F P hf hc hx n
      rw [hz,map_zero] at hh
      have h0 : E x = 0 := by
        rw [Function.iterate_succ_apply] at hm
        apply ih (he _ _ hx) hm (n+2) (by omega)
        have e := congrArg F hh
        rw [map_zero,map_add,map_smul,← Function.iterate_succ_apply' (F : M → M),
          ← Function.iterate_succ_apply' (F : M → M),hz,smul_zero,add_zero] at e
        exact e.symm
      have hh0 (k : ℕ) : (F : M → M)^[k] 0 = 0 := by
        induction k with
        | zero => rfl
        | succ k hk => rw [Function.iterate_succ_apply',hk,map_zero]
      rw [h0,hh0,zero_add] at hh
      have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h2 : (h:ℂ)-(n:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show h ≠ n by omega))
      exact j (by omega) ((smul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero h1 h2))

end String

namespace WB
variable (C : WB A) (e : Generator A)

lemma down_pow (he : IsLooplessSimple A e.val) {z : Generator A → ℂ}
    {x : Pos A} {u : ℂ} (hx : grade z x = u • x) (m : ℕ) :
    grade z ((C.down e ^ m) x) = (u - m * z e) • (C.down e ^ m) x := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,C.down_grade e he ih,Nat.cast_succ,add_mul,one_mul,
      sub_add_eq_sub_sub]

lemma up_pow {z : Generator A → ℂ} {x : Pos A} {u : ℂ} (hx : grade z x = u • x) (m : ℕ) :
    grade z ((up e ^ m) x) = (u + m * z e) • (up e ^ m) x := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ,add_mul,one_mul,← add_assoc,add_comm _ (z e)]
    exact weight_lie (grade_root _ _) ih

abbrev coordZ (A : Fin n → Fin n → ℕ) (j : Fin n) (a : Generator A) := (a.val j : ℂ)

lemma kill_down (he : IsLooplessSimple A e.val)
    {x : Pos A} {d : Dimensions n}
    (hx : ∀ j, grade (coordZ A j) x = (d j : ℂ) • x) :
    ∃ m : ℕ, (C.down e ^ m) x = 0 := by
  obtain ⟨j,_,hej⟩ := id he
  have hh : e.val j = 1 := by simp [hej,simpleVector]
  refine ⟨d j+1,C.b.ext_elem fun i => ?_⟩
  rw [map_zero,Finsupp.zero_apply]
  by_contra hn
  have hb := C.eigen _ (fun i => (C.dim i j : ℂ)) (fun i => (C.hom i j).1)
    (C.down_pow e ‹IsLooplessSimple A e.val› (hx j) (d j+1)) (i := i) hn
  rw [coordZ,hh,Nat.cast_one,mul_one,Nat.cast_succ] at hb
  have hb' : (C.dim i j : ℂ) + (d j+1) = d j := by linear_combination hb
  have : C.dim i j + (d j+1) = d j := by exact_mod_cast hb'
  omega

lemma down_inj (he : IsLooplessSimple A e.val) {x : Pos A} {m : ℕ}
    (hx : C.P e m x) (hz : (C.down e ^ m) x = 0) : x = 0 := by
  obtain ⟨k,hk⟩ := kill_up e he x
  rw [Module.End.pow_apply] at hk hz
  exact string_inj (up e) (C.down e) (C.P e) (C.p_up e he) (C.p_down e he)
    (fun _ _ h => (C.sl e he _ h.1).trans (by rw [h.2])) hx k hk m le_rfl hz

lemma up_inj (he : IsLooplessSimple A e.val) {x : Pos A} {m : ℕ}
    (hx : C.P e (-m) x) (hn : ∃ k : ℕ, (C.down e ^ k) x = 0)
    (hz : (up e ^ m) x = 0) : x = 0 := by
  obtain ⟨k,hk⟩ := hn
  rw [Module.End.pow_apply] at hk hz
  refine string_inj (C.down e) (up e) (fun h => C.P e (-h)) ?_ ?_ ?_ (h := m) hx k hk m le_rfl hz
  · intro h y hy
    rw [show -(h+2) = -h-2 by omega]
    exact C.p_down e he _ _ hy
  · intro h y hy
    rw [show -(h-2) = -h+2 by omega]
    exact C.p_up e he _ _ hy
  intro h y hy
  rw [C.sl e he _ hy.1,hy.2,Int.cast_neg,neg_smul,add_assoc,neg_add_cancel,add_zero]

end WB

abbrev ZW (n : ℕ) := Fin n → ℤ
def iz (d : Dimensions n) : ZW n := fun i => d i
def ht (e : Generator A) (w : ZW n) := ∑ i, w i * sym A (simpleVector i) e.val
def reflect (e : Generator A) : ZW n →+ ZW n where
  toFun w := w - ht e w • iz e.val
  map_add' x y := by
    simp only [ht,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_smul]; abel
  map_zero' := by simp [ht]

lemma ht_dim (e : Generator A) (d : Dimensions n) : ht e (iz d) = sym A e.val d := by
  rw [sym_comm]
  have h := decomp A d e.val
  unfold form at h
  unfold ht iz sym
  exact_mod_cast h

lemma refl_inv (e : Generator A) (he : IsLooplessSimple A e.val) :
    Function.Involutive (reflect e) := by
  intro w
  have h : ht e (iz e.val) = 2 := by
    rw [ht_dim]
    have h0 := real_diag e he
    unfold form at h0
    exact_mod_cast h0
  have h1 : ht e (reflect e w) = ht e w - ht e w * ht e (iz e.val) := by
    change ht e (w - ht e w • iz e.val) = _
    simp only [ht,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      Finset.mul_sum,mul_assoc]
  change reflect e w - ht e (reflect e w) • iz e.val = w
  rw [h1,h,show ht e w - ht e w * 2 = -ht e w by ring,neg_smul,sub_neg_eq_add]
  exact sub_add_cancel _ _

namespace WB
variable (C : WB A) (e : Generator A)
open Submodule

abbrev zd (i : C.I) := iz (C.dim i)
abbrev Str (w : ZW n) := {i : C.I // i ≠ C.letter e ∧ C.zd i = w}

noncomputable instance strFinite (w : ZW n) : Fintype (C.Str e w) :=
  Fintype.ofInjective
    (fun i : C.Str e w => (⟨i.val,by
      intro j
      have h : (C.dim i.val j : ℤ) = w j := congrFun i.property.2 j
      change _ ≤ (w j).toNat
      omega⟩ : C.Box (fun j => (w j).toNat)))
    (fun i j h => Subtype.ext (congrArg (fun x : C.Box _ => x.val) h))

def HasWt (w : ZW n) (x : Pos A) :=
  C.P e (ht e w) x ∧ ∀ j, grade (coordZ A j) x = (w j : ℂ) • x

lemma has_span (w : ZW n) {x : Pos A}
    (h : x ∈ span ℂ (Set.range (fun i : C.Str e w => C.b i.val))) : C.HasWt e w x := by
  classical
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    have he : w = iz (C.dim i.val) := i.property.2.symm
    unfold HasWt P
    refine ⟨⟨by simp [piE,i.property.1],?_⟩,?_⟩
    · rw [congrArg (ht e) he,ht_dim,C.H_basis]
    intro j
    rw [show w j = (C.dim i.val j : ℤ) from congrFun he j, Int.cast_natCast]
    exact (C.hom i.val j).1
  | zero => simp [HasWt,P]
  | add x y _ _ hx hy =>
    simp only [HasWt,P,map_add,hx.1.1,hy.1.1,hx.1.2,hy.1.2,hx.2,hy.2,smul_add,add_zero,
      implies_true,and_self]
  | smul a x _ hx =>
    refine ⟨⟨by rw [map_smul,hx.1.1,smul_zero],by rw [map_smul,hx.1.2,smul_comm]⟩,
      fun j => by rw [map_smul,hx.2,smul_comm]⟩

lemma wt_map (w v : ZW n) (f : Pos A →ₗ[ℂ] Pos A)
    (hinj : ∀ x, C.HasWt e w x → f x = 0 → x = 0)
    (hmap : ∀ x, C.HasWt e w x → C.piE e (f x) = 0 ∧
      ∀ j, grade (coordZ A j) (f x) = (v j : ℂ) • f x) :
    Fintype.card (C.Str e w) ≤ Fintype.card (C.Str e v) := by
  let b (d : ZW n) := fun i : C.Str e d => C.b i.val
  have hi (d) : LinearIndependent ℂ (b d) :=
    C.b.linearIndependent.comp (fun i : C.Str e d => i.val) Subtype.val_injective
  have hif : LinearIndependent ℂ (f ∘ b w) := by
    apply (hi w).map_injOn
    intro x hx y hy heq
    apply sub_eq_zero.mp
    apply hinj _ (C.has_span e w (sub_mem hx hy))
    rw [map_sub,heq,sub_self]
  rw [← finrank_span_eq_card hif,← finrank_span_eq_card (hi v)]
  have := Module.Finite.span_of_finite ℂ (Set.finite_range (b v))
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hh := hmap (b w i) (C.has_span e w (subset_span (Set.mem_range_self i)))
  have hco (k : C.I) (hk : C.b.coord k (f (b w i)) ≠ 0) :
      k ≠ C.letter e ∧ C.zd k = v := by
    refine ⟨fun he => hk (by rw [he]; exact hh.1),?_⟩
    funext j
    have hv := C.eigen _ (fun k => (C.dim k j : ℂ)) (fun k => (C.hom k j).1) (hh.2 j) hk
    change (C.dim k j : ℤ) = _
    exact_mod_cast hv
  have hex := expand_finite C.b (fun j : C.Str e v => j.val) Subtype.val_injective
    (f (b w i)) LinearMap.id (fun k hk _ => ⟨⟨k,hco k hk⟩,rfl⟩)
  rw [LinearMap.id_apply] at hex
  rw [Function.comp_apply,hex]
  exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self j : b v j ∈ Set.range (b v)))
end WB

namespace WB
variable (C : WB A) (e : Generator A)

lemma wt_le (he : IsLooplessSimple A e.val) (w : ZW n) :
    Fintype.card (C.Str e w) ≤ Fintype.card (C.Str e (reflect e w)) := by
  rcases le_or_gt 0 (ht e w) with h|h
  · let m := (ht e w).toNat
    have hm : (m : ℤ) = ht e w := Int.toNat_of_nonneg h
    refine C.wt_map e w _ (C.down e ^ m) ?_ ?_
    · exact fun x hx hz => C.down_inj e he (by rw [hm]; exact hx.1) hz
    intro x hx
    constructor
    · cases m with
      | zero => exact hx.1.1
      | succ k => rw [pow_succ',Module.End.mul_apply,C.pi_down e he]
    intro j
    rw [C.down_pow e he (hx.2 j)]
    change _ = ((w j - ht e w * e.val j : ℤ) : ℂ) • _
    rw [← hm]; simp [coordZ]
  let m := (-ht e w).toNat
  have hm : -(m : ℤ) = ht e w := by unfold m; omega
  refine C.wt_map e w _ (up e ^ m) ?_ ?_
  · intro x hx hz
    apply C.up_inj e he (by rw [hm]; exact hx.1) _ hz
    by_cases h0 : x = 0
    · exact ⟨0,by rw [h0,map_zero]⟩
    obtain ⟨k,hk⟩ : ∃ k, C.b.coord k x ≠ 0 := by
      by_contra! hn
      exact h0 (C.b.ext_elem fun i => (hn i).trans (by simp))
    apply C.kill_down e he (d := C.dim k)
    intro j
    have hv := C.eigen _ (fun i => (C.dim i j : ℂ)) (fun i => (C.hom i j).1) (hx.2 j) hk
    rw [hv,hx.2]
  intro x hx
  constructor
  · cases m with
    | zero => exact hx.1.1
    | succ k => rw [pow_succ',Module.End.mul_apply]; exact C.pi_lie e he (root e) _
  intro j
  rw [up_pow e (hx.2 j)]
  change _ = ((w j - ht e w * e.val j : ℤ) : ℂ) • _
  rw [← hm]; simp [coordZ]

lemma wt_equal (he : IsLooplessSimple A e.val) (w : ZW n) :
    Fintype.card (C.Str e w) = Fintype.card (C.Str e (reflect e w)) :=
  le_antisymm (C.wt_le e he w) (by simpa only [refl_inv e he w] using C.wt_le e he (reflect e w))

end WB

namespace WB
variable (C : WB A) (e : Generator A)

lemma permutes (he : IsLooplessSimple A e.val) :
    ∃ σ : Equiv.Perm C.I, σ (C.letter e) = C.letter e ∧
      ∀ i, i ≠ C.letter e → C.zd (σ i) = reflect e (C.zd i) := by
  classical
  let p := fun i : C.I => i ≠ C.letter e
  let g := fun i : Subtype p => C.zd i.val
  let f := reflect e ∘ g
  let E (w : ZW n) : {i // f i = w} ≃ {i // g i = w} :=
    (Equiv.subtypeEquivRight (p := fun i => f i = w) (q := fun i => g i = reflect e w)
      (fun i => by
        change reflect e (g i) = w ↔ g i = reflect e w
        constructor
        · intro h; rw [← h,refl_inv e he _]
        · intro h; rw [h,refl_inv e he _])).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter p (fun i => C.zd i = reflect e w)).trans
        ((Fintype.equivOfCardEq (C.wt_equal e he w).symm).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter p (fun i => C.zd i = w)).symm))
  let σ := Equiv.ofFiberEquiv E
  refine ⟨Equiv.Perm.subtypeCongr (p := p) σ (Equiv.refl _),?_,?_⟩
  · simp [p]
  intro i hi
  rw [Equiv.Perm.subtypeCongr.apply,dif_pos hi]
  exact Equiv.ofFiberEquiv_map E ⟨i,hi⟩
end WB
open Finset
variable {I W : Type} [AddCommGroup W] [DecidableEq W]

open Classical in
def flip (i : I) (X : Finset I) := if i ∈ X then X.erase i else insert i X

lemma flip_inv (i : I) : Function.Involutive (flip i) := by
  classical
  intro X
  by_cases h : i ∈ X
  · simp [flip,h,insert_erase h]
  simp [flip,h]

lemma flip_sign (i : I) (X : Finset I) : (-1:ℂ)^X.card = -(-1:ℂ)^(flip i X).card := by
  classical
  unfold flip
  split_ifs with h
  · exact (congrArg (fun n => (-1:ℂ)^n) (card_erase_add_one h).symm).trans
      (by rw [pow_succ]; ring)
  rw [card_insert_of_notMem h,pow_succ]
  ring

def detCf (w : I → W) (d : W) :=
  ∑ᶠ X : Finset I, if (∑ i ∈ X, w i) = d then (-1:ℂ)^X.card else 0

lemma toggle (w : I → W) (i : I) (r : W →+ W) (hr : Function.Involutive r)
    (hi : r (w i) = -w i) (σ : Equiv.Perm I) (hfix : σ i = i)
    (hm : ∀ j, j ≠ i → w (σ j) = r (w j)) (d : W) :
    detCf w d = -detCf w (r d + w i) := by
  classical
  unfold detCf
  rw [← finsum_neg_distrib]
  refine finsum_eq_of_bijective (fun X => σ.finsetCongr (flip i X))
    (σ.finsetCongr.bijective.comp (flip_inv i).bijective) ?_
  intro X
  have le (Y : Finset I) (h : i ∉ Y) :
      ∑ j ∈ Y, w (σ j) = r (∑ j ∈ Y, w j) := by
    rw [map_sum]
    exact sum_congr rfl fun j hj => hm _ (ne_of_mem_of_not_mem hj h)
  have hw : (∑ j ∈ flip i X, w (σ j)) = r (∑ j ∈ X, w j) + w i := by
    unfold flip
    split_ifs with hx
    · rw [le _ (notMem_erase _ _),← add_sum_erase _ w hx,map_add,hi]
      abel
    rw [sum_insert hx,hfix,le _ hx,add_comm]
  rw [Equiv.finsetCongr_apply,sum_map,card_map,Equiv.coe_toEmbedding,hw]
  simp only [add_left_inj,hr.injective.eq_iff]
  split
  · exact flip_sign i X
  simp

namespace WB
variable (C : WB A)

lemma skew (e : Generator A) (he : IsLooplessSimple A e.val) (w : ZW n) :
    detCf C.zd w = -detCf C.zd (reflect e w + iz e.val) := by
  obtain ⟨σ,hs,hσ⟩ := C.permutes e he
  have h : C.zd (C.letter e) = iz e.val := by rw [zd,C.letter_dim]
  rw [← h]
  refine toggle _ _ _ (refl_inv e he) ?_ σ hs hσ w
  have h2 : ht e (iz e.val) = 2 := by
    rw [ht_dim]; have hh := real_diag e he; unfold form at hh; exact_mod_cast hh
  rw [h]
  change iz e.val - ht e (iz e.val) • iz e.val = _
  rw [h2,two_zsmul]
  abel
end WB

namespace WB
open Finset
variable (C : WB A)
lemma iz_sum (X : Finset C.I) : (∑ i ∈ X, C.zd i) = iz (∑ i ∈ X, C.dim i) := by
  ext j
  simp [zd,iz,Finset.sum_apply]

lemma iz_inj : Function.Injective (iz (n := n)) := by
  intro a b h
  funext j
  exact_mod_cast (show (a j : ℤ) = b j from congrFun h j)

lemma detCf_dim (D : Dimensions n) : detCf C.zd (iz D) = C.denom D := by
  classical
  let e : C.Box D ↪ C.I := Function.Embedding.subtype _
  let T := fiber (C.deg (D := D)) D
  let f (X : Finset C.I) : ℂ := if ∑ i ∈ X, C.zd i = iz D then (-1)^X.card else 0
  have hm (Y : Finset (C.Box D)) :
      (∑ i ∈ Y.map e, C.zd i) = iz (∑ i ∈ Y, C.deg i) := by
    rw [C.iz_sum,sum_map]
    rfl
  have h (X : Finset C.I) (hx : f X ≠ 0) : X ∈ T.image (Finset.map e) := by
    have hs : (∑ i ∈ X, C.zd i) = iz D := by
      by_contra h; exact hx (if_neg h)
    have hh := hs
    rw [C.iz_sum,iz_inj.eq_iff] at hh
    let g : X ↪ C.Box D :=
      ⟨fun i => ⟨i.val,le_trans (single_le_sum (f := C.dim) (fun _ _ => bot_le)
        i.property) hh.le⟩, fun i j h => Subtype.ext (congrArg (fun i : C.Box D => i.val) h)⟩
    let Y := X.attach.map g
    have hy : Y.map e = X := by
      unfold Y
      rw [map_map]
      exact attach_map_val
    refine mem_image.mpr ⟨Y,mem_filter.mpr ⟨mem_univ _,iz_inj ?_⟩,hy⟩
    rw [← hm,hy,hs]
  unfold detCf
  rw [finsum_eq_sum_of_support_subset f (s := T.image (Finset.map e)) (fun X hx => h X hx),
    sum_image (map_injective e).injOn]
  apply sum_congr rfl
  intro Y hy
  have hh := (mem_filter.mp hy).2
  simp only [f,hm,hh,if_true,card_map]

end WB
open Finset
variable {d : Dimensions n}

namespace Ser
open Finset
variable {I : Type} [Fintype I] {u : I → Dimensions n}
  {R : Type} [CommRing R]

def lin (R : Type) [CommRing R] (k : ℕ) : R :=
  if k=0 then 1 else if k=1 then -1 else 0

lemma lin_log : DLog (lin ℚ) (fun k => (((0:ℚ)^1)^(k+1)-1)⁻¹) := by
  rintro (_|_|k)
  · simp
  · simp [lin]
  have he : ∑ i ∈ range (k+2), lin ℚ (k+2-(i+1)) = 0 := by
    refine Eq.trans ?_ (Eq.trans (sum_range_reflect (lin ℚ) (k+2)) ?_)
    · exact sum_congr rfl fun i _ => congrArg _ (by omega)
    rw [sum_range_succ',sum_range_succ']
    simp [lin]
  have hl : lin ℚ (k+2) = 0 := by simp [lin]
  simp only [pow_one,zero_pow (Nat.succ_ne_zero _),zero_sub,inv_neg,inv_one,neg_one_mul,
    sum_neg_distrib,he,hl,mul_zero,neg_zero]

open scoped Classical in
def signs (R : Type) [CommRing R] (u : I → Dimensions n) (d : Dimensions n) :=
  ∑ X ∈ fiber u d, (-1:R)^X.card

lemma signs_cf (hu : ∀ i, u i ≠ 0) (d : Dimensions n) :
    signs R u d = cf u (fun _ => lin R) d := by
  classical
  let f (X : Finset I) : I → ℕ := fun i => if i ∈ X then 1 else 0
  let g (m : I → ℕ) := univ.filter fun i => m i = 1
  have gf (X) : g (f X) = X := by ext; simp [f,g]
  have fg (m) (h : ∀ i, m i ≤ 1) : f (g m) = m := by
    funext i; simp [f,g]; split <;> have := h i <;> omega
  have he (X) : liftW u (f X) = ∑ i ∈ X, u i := by
    simp [liftW,f,ite_smul,← sum_filter]
  rw [cf,projectSum,← sum_subset (filter_subset (fun m => ∀ i, m i ≤ 1) (bins u d))]
  · refine sum_bij' (fun X _ => f X) (fun m _ => g m) ?_ ?_ (fun X _ => gf X)
      (fun m hm => fg m (mem_filter.mp hm).2) ?_
    · intro X hX
      exact mem_filter.mpr ⟨(mem_bins hu).mpr ((he X).trans (mem_filter.mp hX).2),by
        intro i; unfold f; split <;> omega⟩
    · intro m hm
      exact mem_filter.mpr ⟨mem_univ _,(he _).symm.trans (by
        rw [fg m (mem_filter.mp hm).2]; exact (mem_bins hu).mp (mem_filter.mp hm).1)⟩
    intro X _
    have eq (i) : lin R (f X i) = if i ∈ X then (-1:R) else 1 := by
      by_cases h : i ∈ X <;> simp [f,lin,h]
    simp [eq,← prod_filter]
  intro m hm hn
  have h : ¬ ∀ i, m i ≤ 1 := fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [lin,show m i ≠ 0 by omega,show m i ≠ 1 by omega])
end Ser

namespace Ser
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {u : I → Dimensions n} {v : J → Dimensions n}

lemma signs_map (R : Type) [CommRing R] (e : I ↪ J)
    (he : ∀ i, v (e i) = u i) (h : ∀ j, v j ≤ d → ∃ i, e i = j) :
    signs R u d = signs R v d := by
  classical
  have he' (X : Finset I) : (∑ i ∈ X.map e, v i) = ∑ i ∈ X, u i := by simp [sum_map,he]
  refine sum_bij (fun X _ => X.map e) ?_ (fun _ _ _ _ h => map_injective e h) ?_
    (fun X _ => by rw [card_map])
  · intro X hx
    exact mem_filter.mpr ⟨mem_univ _,(he' _).trans (mem_filter.mp hx).2⟩
  intro Y hy
  have hh := (mem_filter.mp hy).2
  let X := univ.filter (fun i => e i ∈ Y)
  have heq : X.map e = Y := by
    ext j
    simp only [X,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,h',rfl⟩; exact h'
    intro hj
    obtain ⟨i,rfl⟩ := h j ((single_le_sum (f := v) (fun _ _ => bot_le) hj).trans_eq hh)
    exact ⟨i,hj,rfl⟩
  exact ⟨X,mem_filter.mpr ⟨mem_univ _,by rw [← he',heq,hh]⟩,heq⟩

lemma signs_int (u : I → Dimensions n) (d : Dimensions n) (R : Type) [CommRing R] :
    (signs ℤ u d:R) = signs R u d := by
  classical
  simp [signs]
end Ser

namespace WB
open Finset Ser
variable (C : WB A) {D d : Dimensions n}

def denZ (d : Dimensions n) := signs ℤ (C.deg (D := d)) d

lemma cast_denZ (d : Dimensions n) : (C.denZ d:ℂ) = C.denom d :=
  signs_int _ _ _

lemma nonzero_deg (i : C.Box D) : C.deg i ≠ 0 := by
  have h : 0 < size (C.deg i) := word_pos (C.word i.val)
  intro he
  simp [he,size] at h

lemma denZ_cf (d : Dimensions n) (hd : d ≤ D) :
    (C.denZ d:ℚ) = cf (C.deg (D := D)) (fun _ => lin ℚ) d := by
  let e : C.Box d ↪ C.Box D := ⟨fun i => ⟨i.val,i.property.trans hd⟩,fun i j h =>
    Subtype.ext (congrArg (fun x : C.Box D => x.val) h)⟩
  rw [denZ,signs_int,← signs_cf C.nonzero_deg]
  exact signs_map _ e (fun _ => rfl) (fun j hj => ⟨⟨j.val,hj⟩,rfl⟩)

lemma denZ_zero : C.denZ 0 = 1 := by
  classical
  have : IsEmpty (C.Box 0) := ⟨fun i => C.nonzero_deg i (le_bot_iff.mp i.property)⟩
  simp [denZ,signs,fiber]
  rw [show (default : Finset (C.Box 0)) = ∅ from Subsingleton.elim _ _,card_empty,pow_zero]

include C in
lemma root_zero : rootDimension A 0 = 0 := by
  rw [C.dimension]
  have : IsEmpty (C.Slice 0) := ⟨fun i => C.nonzero_deg (D := 0) ⟨i.val,i.property.le⟩ i.property⟩
  exact Fintype.card_eq_zero

lemma denZ_rec (d : Dimensions n) :
    (size d:ℚ) * C.denZ d = ∑ t ∈ terms d, (rootDimension A t.2:ℚ) *
      summand 0 (fun c => (C.denZ c:ℚ)) d t := by
  classical
  refine assemble (C.nonzero_deg (D := d)) (s := fun _ => 1) (fun _ => one_pos)
    (fun i => ⟨C.deg i,(one_smul _ _).symm⟩) (W := fun _ => lin ℚ) (fun _ => lin_log)
    d _ (C.denZ_cf (D := d)) (fun t => (rootDimension A t.2:ℚ)) ?_
  intro t ht
  have hl := (mem_erase.mp (mem_product.mp (mem_filter.mp ht).1).2).2
  have he : C.Slice t.2 ≃ {i : C.Box d // C.deg i = t.2} :=
    ⟨fun i => ⟨⟨i.val,i.property.trans_le (mem_box.mp hl)⟩,i.property⟩,
      fun i => ⟨i.val.val,i.property⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [C.dimension,Fintype.card_congr he,Fintype.card_subtype,one_dvd,true_and,one_smul,
    Nat.cast_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
end WB

namespace WB
open Ser Finset
variable (C : WB A) {d : Dimensions n}

lemma denZ_ch (h : dominant A d) :
    C.denZ d = signs ℤ (atomDim (A := A) (d := d)) d := by
  apply Int.cast_injective (α := ℂ)
  rw [C.cast_denZ,C.chamber_rule h,signs_int]
  rfl

lemma det_neg (w : ZW n) (i : Fin n) (hi : w i < 0) : detCf C.zd w = 0 := by
  unfold detCf
  have h (X : Finset C.I) : (∑ j ∈ X, C.zd j) ≠ w := by
    intro he
    rw [← he,C.iz_sum] at hi
    exact (Int.natCast_nonneg _).not_gt hi
  simp [h]

lemma det_at (w : ZW n) :
    detCf C.zd w = if iz (fun i => (w i).toNat) = w then
      (C.denZ (fun i => (w i).toNat):ℂ) else 0 := by
  classical
  split
  next he =>
    refine (congrArg (detCf C.zd) he.symm).trans ?_
    rw [C.detCf_dim,C.cast_denZ]
  next he =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact C.det_neg _ i (lt_of_not_ge fun h => hi (Int.toNat_of_nonneg h))
end WB

end
end NilKac

namespace NilKac
noncomputable section
open OMA.S_arxiv_2610_37207 Finset
variable {n D : ℕ} {A : Fin n → Fin n → ℕ} {d b c : Dimensions n}

namespace Hall
open Finset Wall
variable {q : ℕ} {f g h : Dimensions n → ℚ}

def conv (q : ℕ) (A : Fin n → Fin n → ℕ) (f g : Dimensions n → ℚ) (d : Dimensions n) :=
  ∑ b ∈ box d, (q:ℚ)^twist A (d-b) b * f (d-b) * g b

lemma inv_box {R : Type} [AddCommMonoid R] (d : Dimensions n)
    (f : Dimensions n → Dimensions n → R) :
    ∑ b ∈ box d, f (d-b) b = ∑ b ∈ box d, f b (d-b) := by
  refine sum_bij' (fun b _ => d-b) (fun b _ => d-b)
    (fun _ _ => mem_box.mpr tsub_le_self) (fun _ _ => mem_box.mpr tsub_le_self)
    (fun b hb => tsub_tsub_cancel_of_le (mem_box.mp hb))
    (fun b hb => tsub_tsub_cancel_of_le (mem_box.mp hb)) ?_
  exact fun b hb => by rw [tsub_tsub_cancel_of_le (mem_box.mp hb)]

lemma flip (q : ℕ) (A : Fin n → Fin n → ℕ) (f g : Dimensions n → ℚ) (d : Dimensions n) :
    conv q A f g d = ∑ b ∈ box d, (q:ℚ)^twist A b (d-b) * f b * g (d-b) :=
  inv_box d (fun x y => (q:ℚ)^twist A x y * f x * g y)

lemma assoc (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (f g h : Dimensions n → ℚ) :
    conv q A (conv q A f g) h = conv q A f (conv q A g h) := by
  funext d
  have hp : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have he (z x : Dimensions n) : z ∈ box d ∧ x ∈ box (d-z) ↔ z ∈ box (d-x) ∧ x ∈ box d := by
    simp only [mem_box]
    constructor
    · rintro ⟨hz,hx⟩
      exact ⟨fun i => by have := hx i; have := hz i; simp only [Pi.sub_apply] at *; omega,
        hx.trans tsub_le_self⟩
    rintro ⟨hz,hx⟩
    exact ⟨hz.trans tsub_le_self,
      fun i => by have := hx i; have := hz i; simp only [Pi.sub_apply] at *; omega⟩
  rw [conv,flip q A f (conv q A g h)]
  simp_rw [flip q A f g]
  simp only [conv,mul_sum,sum_mul]
  rw [sum_comm' he]
  refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  obtain ⟨hz',hx'⟩ := (he z x).mpr ⟨hz,hx⟩
  have ht : twist A (d-z) z + twist A x (d-z-x) = twist A x (d-x) + twist A (d-x-z) z := by
    have h1 := twist_left A x (d-z-x) z
    have h2 := twist_right A x (d-x-z) z
    rw [add_tsub_cancel_of_le (mem_box.mp hx')] at h1
    rw [tsub_add_cancel_of_le (mem_box.mp hz)] at h2
    rw [h1,h2,show d-z-x=d-x-z from tsub_right_comm]
    ring
  have hw := congrArg (fun a : ℤ => (q:ℚ)^a) ht
  simp only [zpow_add₀ hp] at hw
  rw [show d-z-x=d-x-z from tsub_right_comm] at hw ⊢
  linear_combination f x * g (d-x-z) * h z * hw

def delta (d : Dimensions n) : ℚ := if d=0 then 1 else 0

@[simp] lemma conv_delta (q : ℕ) (A : Fin n → Fin n → ℕ) (f : Dimensions n → ℚ) :
    conv q A f delta = f := by
  funext d
  simp [conv,delta,mem_box,ite_mul,mul_ite,twist]

@[simp] lemma delta_conv (q : ℕ) (A : Fin n → Fin n → ℕ) (f : Dimensions n → ℚ) :
    conv q A delta f = f := by
  funext d
  rw [flip]
  simp [delta,mem_box,ite_mul,mul_ite,twist]
end Hall

namespace Hall
open Finset
variable {q : ℕ} {f g h : Dimensions n → ℚ}

lemma box0 : box (0 : Dimensions n) = {0} := by
  ext x; rw [mem_box,mem_singleton]; exact le_bot_iff

lemma conv0 (q : ℕ) (A : Fin n → Fin n → ℕ) (f g : Dimensions n → ℚ) :
    conv q A f g 0 = f 0 * g 0 := by simp [conv,box0,twist]

def inv (q : ℕ) (A : Fin n → Fin n → ℕ) (g : Dimensions n → ℚ) (d : Dimensions n) :=
  if d=0 then (1:ℚ) else
    - ∑ b ∈ ((box d).erase 0).attach, (q:ℚ)^twist A (d-b.val) b.val * inv q A g (d-b.val) * g b.val
termination_by size d
decreasing_by exact size_sub_lt (mem_box.mp (mem_erase.mp b.property).2) (mem_erase.mp b.property).1

lemma inv_eq (q : ℕ) (A : Fin n → Fin n → ℕ) (g : Dimensions n → ℚ) (d : Dimensions n) :
    inv q A g d = if d=0 then 1 else
      -∑ b ∈ (box d).erase 0, (q:ℚ)^twist A (d-b) b * inv q A g (d-b) * g b := by
  rw [inv.eq_def]
  rw [← sum_attach ((box d).erase 0) (fun b => (q:ℚ)^twist A (d-b) b * inv q A g (d-b) * g b)]

lemma left_id (q : ℕ) (A : Fin n → Fin n → ℕ) (hg : g 0 = 1) :
    conv q A (inv q A g) g = delta := by
  funext d
  by_cases hd : d=0
  · subst d; rw [conv0,inv_eq]; simp [delta,hg]
  rw [conv,← add_sum_erase _ _ (show 0 ∈ box d from mem_box.mpr bot_le),tsub_zero,
    show twist A d 0 = 0 by simp [twist],zpow_zero,one_mul,hg,mul_one,inv_eq q A g d,
    if_neg hd,neg_add_cancel,delta,if_neg hd]

lemma right_id (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (hg : g 0 = 1) :
    conv q A g (inv q A g) = delta := by
  have hh : inv q A g 0 = 1 := by rw [inv_eq,if_pos rfl]
  have he : g = inv q A (inv q A g) := by
    calc
      g = conv q A (conv q A (inv q A (inv q A g)) (inv q A g)) g := by rw [left_id _ _ hh,delta_conv]
      _ = _ := by rw [assoc hq,left_id q A hg,conv_delta]
  exact (congrArg (fun x => conv q A x (inv q A g)) he).trans (left_id _ _ hh)

lemma inverse_unique (hq : q ≠ 0) (hg : g 0 = 1) (hf : conv q A f g = delta) :
    f = inv q A g := by
  have h := congrArg (fun a => conv q A a (inv q A g)) hf
  simpa only [assoc hq,right_id hq A hg,conv_delta,delta_conv] using h

end Hall

namespace Hall
open Finset Wall
variable {q : ℕ} {f g : Dimensions n → ℚ} {i : Fin n}

def rev (A : Fin n → Fin n → ℕ) (i j : Fin n) := A j i
lemma flip_A (q : ℕ) (A : Fin n → Fin n → ℕ) (f g : Dimensions n → ℚ) :
    conv q (rev A) f g = conv q A g f := by
  funext d
  rw [flip,conv]
  refine sum_congr rfl fun b _ => ?_
  have ht : twist (rev A) b (d-b) = twist A (d-b) b := by
    rw [twist,twist,sum_comm]
    simp only [rev,mul_left_comm,mul_comm,mul_assoc]
  rw [ht]; ring

lemma rev_inv (hq : q ≠ 0) (A : Fin n → Fin n → ℕ) (hg : g 0=1) :
    inv q (rev A) g = inv q A g :=
  inverse_unique hq hg (by rw [← flip_A, right_id hq _ hg])

lemma inv0 (q : ℕ) (A : Fin n → Fin n → ℕ) (g : Dimensions n → ℚ) : inv q A g 0 = 1 :=
  by rw [inv_eq,if_pos rfl]

lemma inv_support (q : ℕ) (A : Fin n → Fin n → ℕ) (f : Dimensions n → ℚ)
    (P : Dimensions n → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (h : ∀ x, f x ≠ 0 → P x) (d : Dimensions n) (hn : inv q A f d ≠ 0) : P d := by
  by_cases hd : d=0
  · exact hd.symm ▸ h0
  rw [inv_eq,if_neg hd,neg_ne_zero] at hn
  obtain ⟨b,hb,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp he
  have hi := inv_support q A f P h0 ha h (d-b) (mul_ne_zero_iff.mp h1).2
  simpa only [tsub_add_cancel_of_le (mem_box.mp (mem_erase.mp hb).2)] using ha _ _ hi (h b h2)
termination_by size d
decreasing_by exact size_sub_lt (mem_box.mp (mem_erase.mp hb).2) (mem_erase.mp hb).1

def axis (i : Fin n) (w : ℕ → ℚ) (x : Dimensions n) :=
  if x = mark i (x i) then w (x i) else 0

lemma axis0 (i : Fin n) (w : ℕ → ℚ) : axis i w 0 = w 0 := by simp [axis]

lemma axis_sum (i : Fin n) (w : ℕ → ℚ) (g : Dimensions n → ℚ) (d : Dimensions n) :
    ∑ x ∈ box d, g x * axis i w x = ∑ k ∈ range (d i+1), g (mark i k)*w k := by
  simp only [axis,mul_ite,mul_zero,← sum_filter]
  symm
  refine sum_bij' (fun k _ => mark i k) (fun x _ => x i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_box.mpr ?_,by simp⟩
    intro j
    by_cases he : j=i
    · subst j; simpa using Nat.le_of_lt_succ (mem_range.mp hk)
    simp [he]
  · exact fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp (mem_filter.mp h).1 i))
  · exact fun _ _ => mark_self _ _
  · exact fun _ h => (mem_filter.mp h).2.symm
  simp

lemma right_axis (q : ℕ) (A : Fin n → Fin n → ℕ) (f : Dimensions n → ℚ) (i : Fin n)
    (w : ℕ → ℚ) (d : Dimensions n) :
    conv q A f (axis i w) d = ∑ k ∈ range (d i+1),
      (q:ℚ)^twist A (d-mark i k) (mark i k)*f (d-mark i k)*w k :=
  axis_sum i w (fun x => (q:ℚ)^twist A (d-x) x * f (d-x)) d
end Hall

namespace Hall
open Wall Finset
variable {q : ℕ} {i : Fin n} {N : Fin n → ℕ → ℚ}

lemma minus_mark (hi : d i=0) {k t : ℕ} (hk : k ≤ t) :
    d + mark i t - mark i k = d + mark i (t-k) := by
  funext j
  by_cases e : j=i
  · subst j; simp [hi]
  simp [e]

lemma shift_in (hi : A i i=0) (d : Dimensions n) (s : ℕ) :
    incoming A i (d+mark i s) = incoming A i d := by
  simp [incoming,mark,simpleVector,mul_add,mul_ite,sum_add_distrib,hi]

lemma shift_out (hi : A i i=0) (d : Dimensions n) (s : ℕ) :
    outgoing A i (d+mark i s) = outgoing A i d := by
  simp [outgoing,mark,simpleVector,mul_add,mul_ite,sum_add_distrib,hi]

lemma fall_ne (hq : 1 < q) (t : ℕ) : falling q t t ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ (by exact_mod_cast hq) (mem_range.mp hk)))

lemma left_num (hq : 1 < q) {t k : ℕ} (hk : k ≤ t) (a b : ℕ) :
    (q:ℚ)^((k:ℤ)*b - k*(t-k:ℕ)) *
      ((q:ℚ)^(((t-k:ℕ):ℤ)*(b+a:ℕ)) * (1/falling q (t-k) (t-k))) * wt q 1 k =
    (q:ℚ)^((t:ℤ)*(b+a:ℕ)) * (1/falling q t t) * (qBin q t k * ((q:ℚ)^a)⁻¹^k) := by
  have hp : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hf := falling_split q (t-k) k
  rw [Nat.add_sub_of_le hk] at hf
  have he : (k:ℤ)*b - k*(t-k:ℕ) + ((t-k:ℕ):ℤ)*(b+a:ℕ) =
      (t:ℤ)*(b+a:ℕ) - (↑(k*(t-k):ℕ):ℤ) - ↑(a*k:ℕ) := by
    simp only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_add]; ring
  rw [← mul_assoc,← mul_assoc,← zpow_add₀ hp,he,zpow_sub₀ hp,zpow_sub₀ hp,
    zpow_natCast,zpow_natCast,inv_pow,← pow_mul,qBin]
  have ht := fall_ne hq t
  have hr := fall_ne hq (t-k)
  field_simp
  rw [hf]
  ring
end Hall

namespace Hall
open Wall Finset
variable {q : ℕ} {i : Fin n} {N : Fin n → ℕ → ℚ}

lemma left_support (hq : 1<q) (hi : A i i=0)
    (hN : N i 0 = 1) (h0 : ∀ t, N i t = 1/falling q t t)
    (hd : d i=0) (t : ℕ) (ht : incoming A i d < t) :
    conv q A (axis i (wt q 1)) (oneVol q A N) (d+mark i t) = 0 := by
  let a := incoming A i d
  let b := outgoing A i d
  rw [← flip_A,right_axis,Pi.add_apply,mark_self,hd,zero_add]
  have he : (∑ k ∈ range (t+1), qBin q t k * ((q:ℚ)^a)⁻¹^k) = 0 := by
    rw [gaussian hq]
    exact prod_eq_zero (mem_range.mpr ht) (by
      have hp : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      rw [mul_inv_cancel₀ (pow_ne_zero a hp),sub_self])
  refine Eq.trans ?_ ((congrArg ((oneVol q A N d * (q:ℚ)^((t:ℤ)*(b+a:ℕ)) *
    (1/falling q t t)) * ·) he).trans (mul_zero _))
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [minus_mark hd hl,mark_right,show incoming (rev A) i = outgoing A i from rfl,
    shift_out hi,Pi.add_apply,hd,mark_self,zero_add,single_add (by omega) A hN hd,h0]
  unfold nearby
  linear_combination oneVol q A N d * left_num hq hl a b

end Hall

namespace Hall
open Wall Finset
variable {q : ℕ} {W : ℕ → ℚ}

def conjugateCoeff (q : ℕ) (W : ℕ → ℚ) (m n : ℕ) :=
  ∑ k ∈ range (n+1), W k * ((q:ℚ)^(m*(n-k)) * wt q 1 (n-k))

lemma conjugate_step (hq : 1<q) (W : ℕ → ℚ) (m n : ℕ) :
    conjugateCoeff q W (m+1) (n+1) =
    conjugateCoeff q W m (n+1) - (q:ℚ)^m*conjugateCoeff q W m n := by
  rw [conjugateCoeff,conjugateCoeff,conjugateCoeff,sum_range_succ,sum_range_succ
    (f := fun k => W k * ((q:ℚ)^(m*(n+1-k)) * wt q 1 (n+1-k))),
    Nat.sub_self,mul_zero,mul_zero,add_sub_right_comm,mul_sum,← sum_sub_distrib]
  refine congrArg (· + _) (sum_congr rfl fun k hk => ?_)
  rw [show n+1-k=n-k+1 by have := mem_range.mp hk; omega,
    add_mul,one_mul,pow_add,mul_add m,pow_add,mul_one]
  linear_combination W k * (q:ℚ)^(m*(n-k))*q^m * Ser.wt_step hq (n-k)

lemma conjugate_zero (hq : 1<q) (hw : LoopRec q 1 W) (m n : ℕ) (h : m < n) :
    conjugateCoeff q W m n = 0 := by
  induction m generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simpa [conjugateCoeff] using Ser.cancel_W hw n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => rw [conjugate_step hq,ih _ (by omega),ih _ (by omega),mul_zero,sub_zero]

lemma triangle {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ k ∈ range (n+1), ∑ l ∈ range (n-k+1), f k l =
    ∑ r ∈ range (n+1), ∑ k ∈ range (r+1), f k (r-k) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1+x.2,x.1⟩) (fun y _ => ⟨y.2,y.1-y.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_range,Sigma.mk.injEq,heq_eq_eq,and_true,true_and] at *
    first | omega | rw [Nat.add_sub_cancel_left]
end Hall

namespace Hall
open Finset Wall
variable {q : ℕ} {f : Dimensions n → ℚ} {W : ℕ → ℚ} {i : Fin n}

lemma clear_axis (hq : 1<q) (hi : A i i=0) (hw : LoopRec q 1 W)
    (hf : ∀ x, f x ≠ 0 → x i ≤ incoming A i x)
    (hd : d i=0) (t : ℕ) (ht : incoming A i d < t) :
    conv 1 A (conv q A f (axis i (wt q 1))) (axis i W) (d+mark i t) = 0 := by
  let G (k l : ℕ) :=
    let x := d + mark i (t-k-l)
    (q:ℚ)^twist A x (mark i l) * f x * wt q 1 l * W k
  rw [right_axis,Pi.add_apply,mark_self,hd,zero_add]
  refine Eq.trans ?_ ((triangle t G).trans ?_)
  · refine sum_congr rfl fun k hk => ?_
    rw [minus_mark hd (Nat.le_of_lt_succ (mem_range.mp hk)),Nat.cast_one,one_zpow,
      one_mul,right_axis,Pi.add_apply,mark_self,hd,zero_add,sum_mul]
    exact sum_congr rfl fun l hl => by rw [minus_mark hd (Nat.le_of_lt_succ (mem_range.mp hl))]
  refine sum_eq_zero fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  let x := d + mark i (t-r)
  have he (k) (hk : k ∈ range (r+1)) : t-k-(r-k) = t-r := by
    have := mem_range.mp hk; omega
  by_cases h : f x = 0
  · exact sum_eq_zero fun k hk => by simp only [G,he k hk,show f (d+mark i (t-r))=0 from h,
      mul_zero,zero_mul]
  have hl := hf x h
  have hx : x i = t-r := by simp [x,hd]
  have hm : incoming A i x = incoming A i d := shift_in hi d _
  let a := incoming A i x - x i
  have ha : a<r := by unfold a; omega
  refine Eq.trans ?_ ((congrArg (f x * ·) (conjugate_zero hq hw a r ha)).trans (mul_zero _))
  rw [conjugateCoeff,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hz : twist A x (mark i (r-k)) = ((a*(r-k):ℕ):ℤ) := by
    rw [mark_right,Nat.cast_mul,show (a:ℤ) = (incoming A i x:ℤ)-x i from Nat.cast_sub hl]
    ring
  simp only [G,he k hk]
  change (q:ℚ)^twist A x (mark i (r-k)) * f x * _ * _ = _
  rw [hz,zpow_natCast]
  ring

end Hall

namespace Hall
open Finset Wall
variable {q : ℕ} {W : ℕ → ℚ} {N : Fin n → ℕ → ℚ} {i : Fin n}

lemma mark_le (d : Dimensions n) (i : Fin n) : mark i (d i) ≤ d := by
  intro j; by_cases e : j=i
  · subst j; simp
  simp [e]

lemma axis_id (A : Fin n → Fin n → ℕ) (i : Fin n) (hw : LoopRec q 1 W) :
    conv 1 A (axis i (wt q 1)) (axis i W) = delta := by
  funext d
  by_cases hd : d=0
  · subst d; simp [delta,conv0,axis0,wt,hw.1]
  rw [right_axis,delta,if_neg hd]
  by_cases e : d = mark i (d i)
  · have h : d i ≠ 0 := fun h => hd (e.trans (by rw [h,mark_zero]))
    have ht : (∑ k ∈ range (d i+1), W k * wt q 1 (d i-k)) = 0 := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hl]; exact Ser.cancel_W hw l
    refine Eq.trans ?_ ht
    refine sum_congr rfl fun k hk => ?_
    have hh : d - mark i k = mark i (d i-k) := by
      refine (congrArg (· - mark i k) e).trans ?_
      simpa only [zero_add] using
        minus_mark (d := 0) (i := i) rfl (Nat.le_of_lt_succ (mem_range.mp hk))
    simp [hh,axis,mul_comm]
  refine sum_eq_zero fun k hk => ?_
  have he : d-mark i k ≠ mark i ((d-mark i k) i) := by
    intro h
    apply e
    funext j
    by_cases hj : j=i
    · subst j; simp
    simpa [hj] using congrFun h j
  rw [axis,if_neg he,mul_zero,zero_mul]

lemma forbidden (hq : 1<q) (hi : A i i=0) (hw : LoopRec q 1 W)
    (hn : ∀ j, LoopRec q (A j j) (N j)) (h0 : ∀ t, N i t = 1/falling q t t)
    (hd : incoming A i d < d i) :
    conv 1 A (inv q A (oneVol q A N)) (axis i W) d = 0 := by
  let V := oneVol q A N
  let Y := conv q A (axis i (wt q 1)) V
  have hv : V 0 = 1 := by simp [V,oneVol,cross,fun j => (hn j).1]
  have hy : Y 0 = 1 := by unfold Y; rw [conv0,hv,axis0]; simp [wt]
  have hh : q ≠ 0 := by omega
  have he : inv q A V = conv q A (inv q A Y) (axis i (wt q 1)) := by
    symm
    apply inverse_unique hh hv
    rw [assoc hh]
    exact left_id _ _ hy
  have hl (x : Dimensions n) : incoming A i (x-mark i (x i)) = incoming A i x :=
    (shift_in hi _ (x i)).symm.trans (congrArg (incoming A i) (tsub_add_cancel_of_le (mark_le x i)))
  have hf : ∀ x, inv q A Y x ≠ 0 → x i ≤ incoming A i x := by
    apply inv_support q A Y (fun x => x i ≤ incoming A i x) (by simp)
    · intro x y hx hy
      have h : incoming A i (x+y) = incoming A i x + incoming A i y := by
        simp [incoming,mul_add,sum_add_distrib]
      rw [h]; exact Nat.add_le_add hx hy
    intro x hx
    by_contra! h
    apply hx
    have he' := left_support hq hi (hn i).1 h0
      (d := x-mark i (x i)) (by simp) (x i) (by rwa [hl])
    rwa [tsub_add_cancel_of_le (mark_le x i)] at he'
  rw [he]
  have k := clear_axis hq hi hw hf (d := d-mark i (d i)) (by simp) (d i) (by rwa [hl])
  rwa [tsub_add_cancel_of_le (mark_le d i)] at k
end Hall

namespace Hall
open Wall Finset
variable {q : ℕ} {W : ℕ → ℚ} {N : Fin n → ℕ → ℚ} {i : Fin n}

lemma rev_vol (q : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) :
    oneVol q (rev A) N = oneVol q A N := by
  funext x
  have h : twist (rev A) x x = twist A x x := by
    rw [twist,twist,sum_comm]
    simp only [rev,mul_left_comm,mul_comm,mul_assoc]
  rw [Wall.diag_rel,Wall.diag_rel] at h
  rw [oneVol,oneVol,add_right_cancel h]

lemma forbid_out (hq : 1<q) (hi : A i i=0) (hw : LoopRec q 1 W)
    (hn : ∀ j, LoopRec q (A j j) (N j)) (h0 : ∀ t, N i t = 1/falling q t t)
    (hd : outgoing A i d < d i) :
    conv 1 A (inv q A (oneVol q A N)) (axis i W) d = 0 := by
  have hv : oneVol q A N 0 = 1 := by simp [oneVol,cross,fun j => (hn j).1]
  have hh := forbidden (A := rev A) hq (i := i) hi hw hn h0 (d := d) hd
  rw [rev_vol,rev_inv (by omega) A hv] at hh
  simpa only [conv,Nat.cast_one,one_zpow,one_mul] using hh
end Hall

namespace Hall
open Finset Wall
variable {q : ℕ} {f g : Dimensions n → ℚ}

def keep (S : Finset (Fin n)) (d : Dimensions n) : Dimensions n :=
  fun i => if i ∈ S then d i else 0

lemma keep_le (S : Finset (Fin n)) (d : Dimensions n) : keep S d ≤ d :=
  fun i => by simp [keep]; split <;> simp

lemma keep_add (S : Finset (Fin n)) (d : Dimensions n) :
    keep S d + keep Sᶜ d = d := by
  funext i; by_cases h : i ∈ S <;> simp [keep,h]

variable {S : Finset (Fin n)}
lemma keep_eq : keep S d = d ↔ ∀ i ∉ S, d i = 0 := by
  constructor
  · exact fun h i hi => (congrFun h i).symm.trans (if_neg hi)
  intro h; funext i; by_cases hi : i ∈ S <;> simp [keep,hi,h]

lemma keep_of_le (h : keep S d=d) (hl : b ≤ d) : keep S b=b :=
  keep_eq.mpr fun i hi => Nat.eq_zero_of_le_zero ((hl i).trans_eq (keep_eq.mp h _ hi))

lemma keep_sum (S : Finset (Fin n)) (x y : Dimensions n) :
    keep S (x+y) = x+y ↔ keep S x=x ∧ keep S y=y := by
  simp only [keep_eq,Pi.add_apply,Nat.add_eq_zero_iff,forall_and]

def slice (S : Finset (Fin n)) (f : Dimensions n → ℚ) (x : Dimensions n) :=
  if keep S x=x then f x else 0

lemma slice_conv (q : ℕ) (A : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (f g : Dimensions n → ℚ) :
    conv q A (slice S f) (slice S g) = slice S (conv q A f g) := by
  funext d
  rw [conv]
  conv => rhs; rw [slice]
  split
  next h =>
    refine sum_congr rfl fun b hb => ?_
    rw [slice,slice,if_pos (keep_of_le h tsub_le_self),if_pos (keep_of_le h (mem_box.mp hb))]
  next h =>
    refine sum_eq_zero fun b hb => ?_
    have he := keep_sum S (d-b) b
    rw [tsub_add_cancel_of_le (mem_box.mp hb)] at he
    simp only [slice]
    split_ifs with a c <;> first | exact (h (he.mpr ⟨a,c⟩)).elim | simp

lemma slice_id (S : Finset (Fin n)) : slice S delta = delta := by
  funext d; by_cases h : d=0 <;> simp [slice,delta,h,show keep S 0 = 0 by ext; simp [keep]]

lemma split_conv (q : ℕ) (A : Fin n → Fin n → ℕ) (S : Finset (Fin n)) (f g : Dimensions n → ℚ)
    (d : Dimensions n) :
    conv q A (slice S f) (slice Sᶜ g) d =
      (q:ℚ)^twist A (keep S d) (keep Sᶜ d) * f (keep S d) * g (keep Sᶜ d) := by
  rw [conv,sum_eq_single_of_mem (keep Sᶜ d) (mem_box.mpr (keep_le Sᶜ d))]
  · rw [← eq_tsub_of_add_eq (keep_add S d),slice,slice,
      if_pos (show keep S (keep S d) = keep S d by ext j; by_cases e : j ∈ S <;> simp [keep,e]),
      if_pos (show keep Sᶜ (keep Sᶜ d) = keep Sᶜ d by ext j; by_cases e : j ∈ S <;> simp [keep,e])]
  intro b hb hne
  simp only [slice]
  split_ifs with hx hy <;> try simp
  exfalso; apply hne
  funext i
  by_cases hi : i ∈ S
  · simp [keep,hi,keep_eq.mp hy i (by simp [hi])]
  have h := congrFun (tsub_add_cancel_of_le (mem_box.mp hb)) i
  rw [Pi.add_apply,keep_eq.mp hx i hi,zero_add] at h
  simp [keep,h,hi]
end Hall

namespace Hall
open Wall Finset
variable {q : ℕ} {N : Fin n → ℕ → ℚ} {S : Finset (Fin n)}

lemma inv_congr (q : ℕ) (A : Fin n → Fin n → ℕ) (f g : Dimensions n → ℚ) (d : Dimensions n)
    (he : ∀ x ≤ d, f x = g x) : inv q A f d = inv q A g d := by
  rw [inv_eq,inv_eq q A g d]
  split
  · rfl
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [he b (mem_box.mp (mem_erase.mp hb).2),
    inv_congr q A f g (d-b) (fun x hx => he x (hx.trans tsub_le_self))]
termination_by size d
decreasing_by exact size_sub_lt (mem_box.mp (mem_erase.mp hb).2) (mem_erase.mp hb).1

lemma cross_split (A : Fin n → Fin n → ℕ) (d : Dimensions n) (S : Finset (Fin n)) :
    cross A d = cross A (keep S d) + cross A (keep Sᶜ d) +
      twist A (keep S d) (keep Sᶜ d) + twist A (keep Sᶜ d) (keep S d) := by
  have ht := twist_left A (keep S d) (keep Sᶜ d) d
  rw [keep_add] at ht
  have he (x) := twist_right A x (keep S d) (keep Sᶜ d)
  simp only [keep_add] at he
  have ha : (∑ j, ((A j j:ℤ)-1)*d j*d j) =
      (∑ j, ((A j j:ℤ)-1)*keep S d j*keep S d j) +
      (∑ j, ((A j j:ℤ)-1)*keep Sᶜ d j*keep Sᶜ d j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ S <;> simp [keep,h]
  rw [he (keep S d),he (keep Sᶜ d),Wall.diag_rel,Wall.diag_rel A (keep S d),Wall.diag_rel A (keep Sᶜ d),ha] at ht
  linear_combination ht

def Cut (A : Fin n → Fin n → ℕ) (d : Dimensions n) (S : Finset (Fin n)) :=
  ∀ i j, i ∉ S → j ∈ S → 0 < d i → 0 < d j → A i j = 0

lemma no_cross (hc : Cut A d S) (hb : b ≤ d) :
    twist A (keep Sᶜ b) (keep S b) = 0 := by
  have h (i j) : (A i j:ℤ)*keep Sᶜ b i*keep S b j = 0 := by
    by_cases hi : i ∈ S
    · simp [keep,hi]
    by_cases hj : j ∈ S
    · rcases Nat.eq_zero_or_pos (b i) with h|h
      · simp [keep,h]
      rcases Nat.eq_zero_or_pos (b j) with e|e
      · simp [keep,e]
      rw [hc i j hi hj (h.trans_le (hb i)) (e.trans_le (hb j))]; simp
    simp [keep,hj]
  have ht (i) : (keep Sᶜ b i:ℤ)*keep S b i = 0 := by by_cases hi : i ∈ S <;> simp [keep,hi]
  simp only [twist,h,ht,sum_const_zero,sub_zero]

lemma cut_inv (hq : q ≠ 0) (hN : ∀ i, N i 0=1) (hc : Cut A d S) :
    inv q A (oneVol q A N) d = inv q A (oneVol q A N) (keep S d) *
      inv q A (oneVol q A N) (keep Sᶜ d) := by
  let f := oneVol q A N
  let R := inv q A f
  have h0 : f 0=1 := by simp [f,oneVol,cross,hN]
  have hp : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  let g := conv q A (slice S f) (slice Sᶜ f)
  have he (b) (hb : b ≤ d) : f b = g b := by
    have h (i) : N i (b i) = N i (keep S b i) * N i (keep Sᶜ b i) := by
      by_cases e : i ∈ S <;> simp [keep,e,hN]
    unfold g
    rw [split_conv]
    unfold f oneVol
    rw [cross_split A b S,no_cross hc hb,add_zero,zpow_add₀ hp,zpow_add₀ hp,
      prod_congr rfl (fun i (_ : i ∈ univ) => h i),prod_mul_distrib]
    ring
  have hg : g 0=1 := (he 0 bot_le).symm.trans h0
  have hr (T : Finset (Fin n)) :
      conv q A (slice T R) (slice T f) = delta := by
    rw [slice_conv,left_id _ _ h0,slice_id]
  have hi : conv q A (conv q A (slice Sᶜ R) (slice S R)) g = delta := by
    unfold g
    rw [assoc hq,← assoc hq A (slice S R),hr,delta_conv,hr]
  have hh := split_conv q A Sᶜ R R d
  rw [compl_compl] at hh
  rw [inv_congr q A f g d he,← inverse_unique hq hg hi,hh,
    no_cross hc le_rfl,zpow_zero,one_mul,mul_comm]
end Hall

namespace Hall
open Finset Wall
variable {q : ℕ} {N : Fin n → ℕ → ℚ} {S : Finset (Fin n)}

lemma keep_lt (h : keep Sᶜ d ≠ 0) : size (keep S d) < size d := by
  have hh := size_add (keep S d) (keep Sᶜ d)
  rw [keep_add] at hh
  have := Ser.size_pos h
  omega

def Tight (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  d ≠ 0 ∧ ∀ S, Cut A d S → keep S d = 0 ∨ keep Sᶜ d = 0

def Many (d : Dimensions n) := ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j

def Admiss (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  ∀ i, d i ≤ incoming A i d ∧ d i ≤ outgoing A i d

def Extra (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  Tight A d ∧ Admiss A d ∧ Many d

lemma many_other (h : Many d) {i : Fin n} : ∃ j, j ≠ i ∧ 0 < d j := by
  obtain ⟨j,k,hjk,hj,hk⟩ := h
  by_cases e : j=i
  · subst j; exact ⟨k,hjk.symm,hk⟩
  exact ⟨j,e,hj⟩

lemma neighbor (h : Tight A d) (hm : Many d) (i : Fin n) (hi : 0 < d i) :
    ∃ j, j ≠ i ∧ 0 < A j i ∧ 0 < d j := by
  by_contra! hn
  have hc : Cut A d {i} := by
    intro j k hj hk hd _
    rw [mem_singleton.mp hk]
    exact Nat.eq_zero_of_not_pos fun he => (hn j (mt mem_singleton.mpr hj) he).not_gt hd
  rcases h.2 _ hc with he|he
  · exact hi.ne' (by simpa [keep] using congrFun he i)
  obtain ⟨j,hj,hp⟩ := many_other (i := i) hm
  exact hp.ne' (by simpa [keep,hj] using congrFun he j)

end Hall

namespace Hall
open Finset Wall
variable {p : ℕ} [Fact p.Prime] {N : Fin n → ℕ → ℚ} {i : Fin n}

def R (p : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) := inv p A (oneVol p A N)

lemma extra_zero (h : Extra A d) (hN : ∀ i, LoopRec p (A i i) (N i))
    (hR : ∀ x, size x < size d → ∃ u, Res p (R p A N x) u) :
    Res p (R p A N d) 0 := by
  have hz (i) (hi : 0 < d i) : 0 < otherIn A d i := by
    obtain ⟨j,hj,ha,hp⟩ := neighbor h.1 h.2.2 i hi
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,Nat.mul_pos ha hp⟩
  have hh (e) (he : e ∈ (box d).erase 0) :
      Res p ((p:ℚ)^twist A (d-e) e * R p A N (d-e) * oneVol p A N e) 0 := by
    obtain ⟨hne,hb⟩ := mem_erase.mp he
    have k := mem_box.mp hb
    have z := negligible (p := p) (N := N) (R := R p A N) hz (fun i => (h.2.1 i).1)
      hne k (hR _ (size_sub_lt k hne)) (fun i => loop_normalize (hN i) _)
    convert z using 1
    unfold stack oneVol
    ring
  have hs := Res.zero.sub (Res.sum (g := fun _ => 0) hh)
  simp only [sum_const_zero,zero_sub,sub_zero] at hs
  rw [R,inv_eq,if_neg h.1.1]
  exact hs

def AxisRec (p g : ℕ) (N : ℕ → ℚ) := ∀ t : ℕ, 0<t →
    (∑ k ∈ range (t+1), (p:ℚ)^(((g:ℤ)-1)*(t-k:ℕ)*k) * N (t-k) * wt p 1 k) = 0

lemma mark_rec (h : AxisRec p (A i i) (N i)) (hn : ∀ j, N j 0=1) (t : ℕ) :
    conv p A (oneVol p A N) (axis i (wt p 1)) (mark i t) = delta (mark i t) := by
  have hn' : oneVol p A N 0 = 1 := by simp [oneVol,cross,hn]
  by_cases he : t=0
  · simp [he,conv0,axis0,wt,hn',delta]
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [right_axis,mark_self,delta,if_neg (show mark i t ≠ 0 by
    intro H; exact he (by simpa using congrFun H i)),← h t (Nat.pos_of_ne_zero he)]
  refine sum_congr rfl fun k hk => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  have hm := minus_mark (d := 0) (i := i) rfl hl
  have hv := single_add hp A (hn i) (b := 0) rfl (t-k)
  have ht := shift_pair A (b := 0) (c := 0) (i := i) rfl rfl (t-k) k
  simp [hn',nearby,outgoing,incoming,twist] at hv
  simp only [zero_add,Pi.zero_apply,show twist A 0 0 = 0 by simp [twist],
    show outgoing A i 0 = 0 by simp [outgoing],show incoming A i 0 = 0 by simp [incoming],
    Nat.cast_zero,mul_zero] at ht
  simp only [zero_add] at hm
  rw [hm,ht,hv]

end Hall

namespace Hall
open Finset Wall
variable {p : ℕ} [Fact p.Prime] {N : Fin n → ℕ → ℚ} {i : Fin n}

lemma keep_one (d : Dimensions n) (i : Fin n) : keep {i} d = mark i (d i) := by
  funext j
  by_cases h : j=i
  · subst j; simp [keep]
  simp [keep,h]

lemma lone (h : AxisRec p (A i i) (N i)) (hn : ∀ j, N j 0=1) (t : ℕ) :
    R p A N (mark i t) = wt p 1 t := by
  let V := oneVol p A N
  let W := axis i (wt p 1)
  have hv : V 0=1 := by simp [V,oneVol,cross,hn]
  have h1 : conv p A (slice {i} (R p A N)) (slice {i} V) = delta := by
    unfold R; rw [slice_conv,left_id _ _ hv,slice_id]
  have h2 : conv p A (slice {i} V) (slice {i} W) = delta := by
    rw [slice_conv,← slice_id {i}]
    funext d
    rw [slice,slice]
    split
    next he =>
      rw [← he,keep_one]; exact mark_rec h hn _
    rfl
  have he := assoc (Fact.out : p.Prime).ne_zero A (slice {i} (R p A N)) (slice {i} V) (slice {i} W)
  rw [h1,h2,delta_conv,conv_delta] at he
  simpa [slice,keep_one,W,axis] using congrFun he.symm (mark i t)

lemma not_many (h : ¬ Many d) (hd : d ≠ 0) : ∃ i, d = mark i (d i) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  refine ⟨i,funext fun j => ?_⟩
  by_cases e : j=i
  · subst j; simp
  rw [mark_off _ e]
  exact Nat.eq_zero_of_not_pos fun hj => h ⟨j,i,e,hj,Nat.pos_of_ne_zero hi⟩
end Hall

namespace Hall
open Finset Wall
variable {p : ℕ} [Fact p.Prime] {N : Fin n → ℕ → ℚ} {W : ℕ → ℚ}

structure Data (p : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) (W : ℕ → ℚ) : Prop where
  loop : ∀ i, LoopRec p (A i i) (N i)
  zero : ∀ i, A i i = 0 → ∀ t, N i t = 1/falling p t t
  recu : ∀ i, AxisRec p (A i i) (N i)
  w : LoopRec p 1 W

lemma fail_at (h : ¬Admiss A d) :
    ∃ i, A i i=0 ∧ (incoming A i d < d i ∨ outgoing A i d < d i) := by
  unfold Admiss at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨i,?_,by simpa only [not_and_or,not_le] using hi⟩
  by_contra hn
  have hh := Nat.le_mul_of_pos_left (d i) (Nat.pos_of_ne_zero hn)
  exact hi ⟨hh.trans (single_le_sum (f := fun j => A j i * d j) (fun _ _ => Nat.zero_le _)
    (mem_univ i)),hh.trans (single_le_sum (f := fun j => A i j * d j)
    (fun _ _ => Nat.zero_le _) (mem_univ i))⟩

def failSum (W : ℕ → ℚ) (i : Fin n) (f : Dimensions n → ℚ) (d : Dimensions n) :=
  - ∑ b ∈ (box d).erase 0, f (d-b) * axis i W b

lemma fail_eq (i : Fin n) (f : Dimensions n → ℚ) (d : Dimensions n) (h : W 0=1)
    (hz : conv 1 A f (axis i W) d = 0) : f d = failSum W i f d := by
  rw [conv,← add_sum_erase _ _ (show 0 ∈ box d from mem_box.mpr bot_le)] at hz
  simp only [Nat.cast_one,one_zpow,one_mul,tsub_zero,axis0,h,mul_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

lemma fail_R (h : Data p A N W) (ha : ¬ Admiss A d) :
    ∃ i, A i i=0 ∧ (incoming A i d < d i ∨ outgoing A i d < d i) ∧
      R p A N d = failSum W i (R p A N) d := by
  obtain ⟨i,hi,hx⟩ := fail_at ha
  have hq := (Fact.out : p.Prime).one_lt
  exact ⟨i,hi,hx,fail_eq (A := A) _ _ _ h.w.1 (hx.elim
    (forbidden hq hi h.w h.loop (h.zero _ hi)) (forbid_out hq hi h.w h.loop (h.zero _ hi)))⟩

lemma w_res (hw : LoopRec p 1 W) (t : ℕ) : ∃ a, Res p (W t) a := by
  simpa [offset] using loop_normalize hw t

lemma R_res (h : Data p A N W) (d : Dimensions n) : ∃ a, Res p (R p A N d) a := by
  classical
  have ih (x) (hx : size x < size d) := R_res h x
  by_cases hd : d=0
  · subst d; rw [R,inv0]; exact ⟨_,Res.one⟩
  by_cases hm : Many d
  · by_cases ht : Tight A d
    · by_cases ha : Admiss A d
      · exact ⟨_,extra_zero ⟨ht,ha,hm⟩ h.loop ih⟩
      obtain ⟨i,_,_,he⟩ := fail_R h ha
      rw [he,failSum]
      have hk (b) (hb : b ∈ (box d).erase 0) :
          ∃ u, Res p (R p A N (d-b) * axis i W b) u := by
        obtain ⟨u,hu⟩ := ih _ (size_sub_lt (mem_box.mp (mem_erase.mp hb).2) (mem_erase.mp hb).1)
        unfold axis; split
        · obtain ⟨v,hv⟩ := w_res h.w (b i)
          exact ⟨_,hu.mul hv⟩
        rw [mul_zero]; exact ⟨_,Res.zero⟩
      choose! g hg using hk
      exact ⟨_,by simpa using Res.zero.sub (Res.sum (g := g) hg)⟩
    unfold Tight at ht
    obtain ⟨S,hc,hx,hy⟩ : ∃ S, Cut A d S ∧ keep S d ≠ 0 ∧ keep Sᶜ d ≠ 0 := by
      by_contra! hh
      exact ht ⟨hd,fun S hc => or_iff_not_imp_left.mpr (hh S hc)⟩
    obtain ⟨_,h1⟩ := ih _ (keep_lt hy)
    obtain ⟨_,h2⟩ := ih (keep Sᶜ d) (keep_lt (by simpa using hx))
    rw [R,cut_inv (Fact.out : p.Prime).ne_zero (fun i => (h.loop i).1) hc]
    exact ⟨_,h1.mul h2⟩
  obtain ⟨i,he⟩ := not_many hm hd
  rw [he,lone (h.recu i) (fun j => (h.loop j).1)]
  exact ⟨_,wt_res one_pos _⟩
termination_by size d
end Hall

namespace Hall
open Finset
abbrev Good (p : ℕ) (x : ℚ) := ∃ a, Res p x a
def Near (p k : ℕ) (x y : ℚ) := ∃ z, Good p z ∧ x-y=(p:ℚ)^k*z

variable {p k : ℕ} [Fact p.Prime] {x y z w : ℚ} {u : ZMod p}

lemma Good.mul (a : Good p x) (b : Good p y) : Good p (x*y) := by
  obtain ⟨_,a⟩ := a; obtain ⟨_,b⟩ := b; exact ⟨_,a.mul b⟩
lemma Good.sub (a : Good p x) (b : Good p y) : Good p (x-y) := by
  obtain ⟨_,a⟩ := a; obtain ⟨_,b⟩ := b; exact ⟨_,a.sub b⟩

lemma digit (h : Good p x) : ∃ n : ℕ, ∃ y, Good p y ∧ x=n+(p:ℚ)*y := by
  obtain ⟨u,hu⟩ := h
  have hz : Res p (x-u.val) 0 := by simpa using hu.sub (Res.nat u.val)
  obtain ⟨a,b,hb,he,ha⟩ := hz
  rw [zero_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
  obtain ⟨c,rfl⟩ := ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hn : (b:ℚ) ≠ 0 := by exact_mod_cast hb'
  refine ⟨u.val,c/(b:ℚ),⟨(c:ZMod p)/b,c,b,hb,div_mul_cancel₀ _ hn,(div_mul_cancel₀ _ hb).symm⟩,?_⟩
  push_cast at he
  field_simp
  linear_combination he

lemma digits (h : Good p x) (k : ℕ) : ∃ m : ℕ, Near p k x m := by
  induction k generalizing x with
  | zero => exact ⟨0,x,h,by simp⟩
  | succ k ih =>
    obtain ⟨n,y,hy,rfl⟩ := digit h
    obtain ⟨m,z,hz,he⟩ := ih hy
    refine ⟨n+p*m,z,hz,?_⟩
    push_cast; rw [pow_succ]; linear_combination (p:ℚ)*he

lemma Near.refl (x : ℚ) : Near p k x x := ⟨0,⟨0,Res.zero⟩,by simp⟩

lemma Near.add (a : Near p k x y) (b : Near p k z w) : Near p k (x+z) (y+w) := by
  obtain ⟨r,⟨_,hr⟩,er⟩ := a; obtain ⟨s,⟨_,hs⟩,es⟩ := b
  exact ⟨_,⟨_,hr.add hs⟩,by linear_combination er+es⟩

lemma Near.mul (a : Near p k x y) (b : Near p k z w) (hx : Good p x) (hw : Good p w) :
    Near p k (x*z) (y*w) := by
  obtain ⟨r,⟨_,hr⟩,er⟩ := a; obtain ⟨s,⟨_,hs⟩,es⟩ := b
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hw⟩ := hw
  exact ⟨_,⟨_,(hx.mul hs).add (hr.mul hw)⟩,by linear_combination w*er+x*es⟩

lemma Near.neg (a : Near p k x y) : Near p k (-x) (-y) := by
  obtain ⟨r,⟨u,hr⟩,er⟩ := a
  exact ⟨_,⟨_,Res.zero.sub hr⟩,by linear_combination -er⟩

lemma Near.sum {I : Type} {s : Finset I} {f g : I → ℚ}
    (h : ∀ i ∈ s, Near p k (f i) (g i)) : Near p k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .refl _
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Near.mod (a : Near p k x y) (hk : 0<k) (b : Res p x u) : Res p y u := by
  obtain ⟨r,⟨_,hr⟩,er⟩ := a
  rw [show y=x-(p:ℚ)^k*r by linear_combination -er]
  simpa [zero_pow hk.ne'] using b.sub ((Res.prime.pow k).mul hr)

end Hall

namespace Hall
open Finset Ser Wall
variable {m : ℕ} {u : Fin m → Dimensions n}

lemma lift_add (u : Fin m → Dimensions n) (x y : Dimensions m) :
    liftW u (x+y) = liftW u x + liftW u y := by
  simp [liftW,add_smul,sum_add_distrib]

@[simp] lemma lift_zero (u : Fin m → Dimensions n) : liftW u 0 = 0 := by simp [liftW]
@[simp] lemma lift_mark (u : Fin m → Dimensions n) (i : Fin m) (t : ℕ) :
    liftW u (mark i t) = t • u i := by simp [liftW,mark,simpleVector,mul_ite,ite_smul]

lemma lift_sub (u : Fin m → Dimensions n) {x y : Dimensions m} (h : y ≤ x) :
    liftW u (x-y) = liftW u x - liftW u y :=
  eq_tsub_of_add_eq ((lift_add _ _ _).symm.trans (by rw [tsub_add_cancel_of_le h]))

lemma lift_mono (u : Fin m → Dimensions n) {x y : Dimensions m} (h : y ≤ x) :
    liftW u y ≤ liftW u x := by
  calc
    _ ≤ liftW u (x-y) + liftW u y := le_add_self
    _ = _ := by rw [← lift_add,tsub_add_cancel_of_le h]

lemma letter_le {x : Dimensions m} {i : Fin m} (h : 0 < x i) :
    u i ≤ liftW u x :=
  le_trans (show u i ≤ x i • u i from fun j => Nat.le_mul_of_pos_left _ h)
    (single_le_sum (f := fun j => x j • u j) (fun _ _ => bot_le) (mem_univ i))

lemma lift_nz (hu : ∀ i, u i ≠ 0) {x : Dimensions m} (h : x ≠ 0) : liftW u x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact fun e => hu i (le_bot_iff.mp ((letter_le (u := u) (Nat.pos_of_ne_zero hi)).trans_eq e))

lemma proj_conv {B : Fin m → Fin m → ℕ} {q : ℕ}
    (hu : ∀ i, u i ≠ 0) (ht : ∀ x y, (q:ℚ)^twist B x y = (q:ℚ)^twist A (liftW u x) (liftW u y))
    (f g : Dimensions m → ℚ) :
    projectSum u (conv q B f g) = conv q A (projectSum u f) (projectSum u g) := by
  funext d
  simp only [conv,projectSum,mul_sum,sum_mul]
  simp_rw [← sum_product']
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨liftW u x.2,x.2,x.1-x.2⟩)
    (fun y _ => ⟨y.2.2+y.2.1,y.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,mem_product,mem_bins hu,mem_box] at *
    exact ⟨(lift_mono u h.2).trans_eq h.1,trivial,(lift_sub u h.2).trans (by rw [h.1])⟩
  · rintro ⟨b,x,y⟩ h
    simp only [mem_sigma,mem_product,mem_bins hu,mem_box] at *
    exact ⟨by rw [lift_add,h.2.1,h.2.2,tsub_add_cancel_of_le h.1],le_add_self⟩
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,mem_box] at h
    simp [tsub_add_cancel_of_le h.2]
  · rintro ⟨b,x,y⟩ h
    simp only [mem_sigma,mem_product,mem_bins hu] at h
    simp [h.2.1]
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,mem_box] at h
    simp only [ht,lift_sub u h.2,(mem_bins hu).mp h.1]

lemma proj0 (hu : ∀ i, u i ≠ 0) {R : Type} [CommRing R] (f : Dimensions m → R) :
    projectSum u f 0 = f 0 := by
  rw [projectSum,sum_eq_single_of_mem 0 ((mem_bins hu).mpr (lift_zero u))]
  exact fun x hx h => (lift_nz hu h ((mem_bins hu).mp hx)).elim

lemma proj_id (hu : ∀ i, u i ≠ 0) : projectSum u delta = delta := by
  funext d; by_cases h : d=0
  · subst d; rw [proj0 hu]; simp [delta]
  simp [projectSum,delta,mem_bins hu,Ne.symm h,h]
end Hall

namespace Hall
open Ser Finset Wall

/- Each original vertex has one distinguished label. Additional labels must
have connected directed support, meet both Euler inequalities and involve
at least two vertices. The same weight can occur on several labels. -/
structure Alpha (A : Fin n → Fin n → ℕ) where
  m : ℕ
  v : Fin m → Dimensions n
  base : Fin n ↪ Fin m
  unit : ∀ i, v (base i) = simpleVector i
  rest : ∀ j, j ∉ Set.range base → Extra A (v j)

namespace Alpha
variable (a : Alpha A) {p : ℕ}

def start (A : Fin n → Fin n → ℕ) : Alpha A :=
  ⟨n,simpleVector,Function.Embedding.refl _,fun _ => rfl,fun j h => (h ⟨j,rfl⟩).elim⟩

lemma nz (j) : a.v j ≠ 0 := by
  by_cases hj : j ∈ Set.range a.base
  · obtain ⟨i,rfl⟩ := hj
    rw [a.unit]
    exact fun h => by simpa [simpleVector] using congrFun h i
  exact (a.rest j hj).1.1

lemma tight (j) : Tight A (a.v j) := by
  by_cases hj : j ∈ Set.range a.base
  · obtain ⟨i,rfl⟩ := hj
    refine ⟨a.nz _,fun S _ => ?_⟩
    rw [a.unit]
    by_cases hi : i ∈ S
    · right; ext k; by_cases hk : k=i <;> simp [keep,simpleVector,hk,hi]
    left; ext k; by_cases hk : k=i <;> simp [keep,simpleVector,hk,hi]
  exact (a.rest j hj).1

def Z (p : ℕ) := projectSum a.v (rho p)

lemma Z0 (p : ℕ) : a.Z p 0=1 := by rw [Z,proj0 a.nz]; simp [rho,wt]
lemma Zres [Fact p.Prime] (d : Dimensions n) : Res p (a.Z p d) ((bins a.v d).card) := by
  have h (x : Dimensions a.m) : Res p (rho p x) 1 := by
    simpa [rho] using Res.prod (S := univ) (g := fun _ => 1)
      (fun i (_ : i ∈ univ) => wt_res (p := p) one_pos (x i))
  simpa [Z,projectSum] using Res.sum (S := bins a.v d) (g := fun _ => 1) (fun x _ => h x)

lemma Zsplit (p : ℕ) (T : Finset (Fin a.m)) :
    a.Z p = conv 1 A (projectSum a.v (slice T (rho p))) (projectSum a.v (slice Tᶜ (rho p))) := by
  rw [← proj_conv (B := 0) a.nz (by simp)]
  unfold Z
  refine congrArg (projectSum a.v) (funext fun x => ?_)
  rw [split_conv,Nat.cast_one,one_zpow,one_mul,rho,rho,rho,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ T <;> simp [keep,h,wt]

lemma proj_slice {S : Finset (Fin n)} {T : Finset (Fin a.m)}
    (h : ∀ j, a.v j ≤ d → (j ∈ T ↔ keep S (a.v j)=a.v j)) (p : ℕ) :
    projectSum a.v (slice T (rho p)) d = slice S (a.Z p) d := by
  simp only [projectSum,slice,Z,ite_sum_zero]
  refine sum_congr rfl fun x hx => ?_
  have e := (mem_bins a.nz).mp hx
  suffices keep T x=x ↔ keep S d=d by simp only [this]
  constructor
  · intro ht
    apply keep_eq.mpr
    intro i hi
    rw [← e,liftW,Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : x j=0
    · simp [hj]
    have hm : j ∈ T := Classical.byContradiction fun hn => hj (keep_eq.mp ht _ hn)
    have hs := (h j ((letter_le (Nat.pos_of_ne_zero hj)).trans_eq e)).mp hm
    simp [keep_eq.mp hs _ hi]
  intro hs
  apply keep_eq.mpr
  intro j hj
  by_contra hn
  have hl := (letter_le (u := a.v) (Nat.pos_of_ne_zero hn)).trans_eq e
  exact hj ((h j hl).mpr (keep_of_le hs hl))

lemma Zcut {S : Finset (Fin n)} (hc : Cut A d S) (p : ℕ) :
    a.Z p d = a.Z p (keep S d) * a.Z p (keep Sᶜ d) := by
  let T := univ.filter fun j => keep S (a.v j) = a.v j
  have he (j) (hj : a.v j ≤ d) : j ∈ Tᶜ ↔ keep Sᶜ (a.v j) = a.v j := by
    simp only [mem_compl,T,mem_filter,mem_univ,true_and]
    have h := keep_add S (a.v j)
    rcases (a.tight j).2 S (fun i k hi hk l r => hc i k hi hk (l.trans_le (hj i)) (r.trans_le (hj k))) with e|e
    · rw [e,zero_add] at h
      simp [e,h,Ne.symm (a.nz j)]
    rw [e,add_zero] at h
    simp [e,h,Ne.symm (a.nz j)]
  refine (congrFun (a.Zsplit p T) d).trans (Eq.trans ?_
    (by simpa using split_conv 1 A S (a.Z p) (a.Z p) d :
      conv 1 A (slice S (a.Z p)) (slice Sᶜ (a.Z p)) d = _))
  refine sum_congr rfl fun b hb => ?_
  rw [a.proj_slice (d := d-b) (S := S) (T := T) (fun j _ => by simp [T]),
    a.proj_slice (T := Tᶜ) (S := Sᶜ) (fun j h => he j (h.trans (mem_box.mp hb)))]
end Alpha
end Hall

namespace Hall.Alpha
open Ser Finset Wall
variable (a : Alpha A) {p : ℕ} {W : ℕ → ℚ}

lemma rho_mark {m : ℕ} (j : Fin m) (p t : ℕ) :
    rho p (mark j t) = wt p 1 t := by
  rw [rho,prod_eq_single_of_mem j (mem_univ _),mark_self]
  exact fun i _ hi => by simp [hi,wt]

lemma proj_axis (p : ℕ) (i : Fin n) :
    projectSum a.v (slice {a.base i} (rho p)) = axis i (wt p 1) := by
  funext d
  simp only [projectSum,slice,keep_one,axis]
  have he (x) (hx : x ∈ bins a.v d) (h : mark (a.base i) (x (a.base i)) = x) :
      mark i (x (a.base i)) = d := by
    rw [← (mem_bins a.nz).mp hx]
    exact (show mark i (x (a.base i)) = liftW a.v (mark (a.base i) (x (a.base i))) by
      rw [lift_mark,a.unit]; rfl).trans (congrArg (liftW a.v) h)
  split
  next h =>
    rw [sum_eq_single_of_mem (mark (a.base i) (d i))
      ((mem_bins a.nz).mpr (by rw [lift_mark,a.unit]; exact h.symm))]
    · simp [rho_mark]
    intro x hx hn
    apply if_neg
    intro e
    have hh := congrFun (he x hx e) i
    rw [mark_self] at hh
    exact hn (e.symm.trans (by rw [hh]))
  next h =>
    refine sum_eq_zero fun x hx => if_neg fun e => h ?_
    have hh := he x hx e
    rw [← hh,mark_self]

lemma only (i : Fin n) (j) : j ∈ ({a.base i} : Finset _) ↔ keep {i} (a.v j)=a.v j := by
  rw [mem_singleton,keep_one]
  constructor
  · rintro rfl
    rw [a.unit]; simp [simpleVector,mark]
  intro h
  by_cases hj : j ∈ Set.range a.base
  · obtain ⟨k,rfl⟩ := hj
    by_contra hn
    have e : k ≠ i := fun he => hn (by rw [he])
    rw [a.unit] at h
    simpa [e,simpleVector] using congrFun h k
  obtain ⟨k,hk,hp⟩ := many_other (i := i) (a.rest j hj).2.2
  exact (hp.ne' ((congrFun h k).symm.trans (mark_off _ hk))).elim

lemma Zlone (p : ℕ) (i : Fin n) (t : ℕ) : a.Z p (mark i t) = wt p 1 t := by
  have he := a.proj_slice (S := {i}) (T := {a.base i}) (d := mark i t)
    (fun j _ => a.only i j) p
  rw [a.proj_axis] at he
  simpa [slice,keep_one,axis] using he.symm

lemma Zfail (hw : LoopRec p 1 W) (i : Fin n)
    (hf : incoming A i d < d i ∨ outgoing A i d < d i) :
    a.Z p d = failSum W i (a.Z p) d := by
  apply fail_eq (A := A) _ _ _ hw.1
  rw [a.Zsplit p {a.base i}ᶜ,compl_compl,a.proj_axis,assoc one_ne_zero,axis_id _ _ hw,conv_delta]
  refine sum_eq_zero fun x hx => ?_
  unfold slice
  split
  next h =>
    have hh (j) : x j * a.v j i ≤ x j * incoming A i (a.v j) ∧
        x j * a.v j i ≤ x j * outgoing A i (a.v j) := by
      by_cases hj : j ∈ Set.range a.base
      · obtain ⟨k,rfl⟩ := hj
        by_cases he : k=i
        · subst k; simp [keep_eq.mp h (a.base i) (by simp)]
        simp [a.unit,simpleVector,Ne.symm he]
      exact ⟨Nat.mul_le_mul_left _ (((a.rest j hj).2.1 i).1),
        Nat.mul_le_mul_left _ (((a.rest j hj).2.1 i).2)⟩
    have hl (f : Fin n → ℕ) :
        ∑ j, f j * liftW a.v x j = ∑ j, x j * ∑ k, f k * a.v j k := by
      simp only [liftW,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      rw [sum_comm]; simp [mul_left_comm]
    rw [← (mem_bins a.nz).mp hx,incoming,outgoing,hl,hl,liftW,Finset.sum_apply] at hf
    exact (hf.elim (not_lt_of_ge (sum_le_sum fun j _ => (hh j).1))
      (not_lt_of_ge (sum_le_sum fun j _ => (hh j).2))).elim
  rfl
end Hall.Alpha

namespace Hall
open Ser Finset Wall
lemma size_strict {d b : Dimensions n} (h : b ≤ d) (hs : size d ≤ size b) : b=d := by
  by_contra e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact hs.not_gt (sum_lt_sum (fun i _ => h i) ⟨i,mem_univ _,lt_of_le_of_ne (h i) hi⟩)

namespace Alpha
variable (a : Alpha A) {p : ℕ}

def more (h : Extra A b) : Alpha A where
  m := a.m+1
  v := Fin.cons b a.v
  base := ⟨fun i => (a.base i).succ,fun _ _ e => a.base.injective (Fin.succ_injective _ e)⟩
  unit := by intro i; exact (Fin.cons_succ _ _ _).trans (a.unit i)
  rest := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro _; simpa
    intro hk; rw [Fin.cons_succ]
    apply a.rest
    rintro ⟨i,rfl⟩
    exact hk ⟨i,rfl⟩

lemma Zmore (h : Extra A b) (p : ℕ) (hs : size d ≤ size b) :
    (a.more h).Z p d = a.Z p d + if b=d then wt p 1 1 else 0 := by
  let v : Fin (a.m+1) → Dimensions n := Fin.cons b a.v
  have hn : ∀ i, v i ≠ 0 := (a.more h).nz
  have hl (x : Dimensions (a.m+1)) : liftW v x = x 0 • b + liftW a.v (fun j => x j.succ) := by
    rw [liftW,Fin.sum_univ_succ]; simp [v,liftW]
  change (∑ x ∈ bins v d, rho p x) = _
  rw [← sum_filter_add_sum_filter_not _ (fun x => x 0=0)]
  congr 1
  · unfold Z projectSum
    refine sum_bij' (fun x _ j => x j.succ) (fun y _ => Fin.cons 0 y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter,mem_bins hn,hl] at hx
      rw [mem_bins a.nz]; simpa [hx.2] using hx.1
    · intro y hy
      simp [mem_bins hn,hl,(mem_bins a.nz).mp hy]
    · intro x hx; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [(mem_filter.mp hx).2]
    · intro y _; funext i; simp
    intro x hx; rw [rho,Fin.prod_univ_succ]; simp [(mem_filter.mp hx).2,wt,rho]
  have hu (x) (hx : x ∈ bins v d) (h0 : x 0 ≠ 0) :
      b=d ∧ x = mark 0 1 := by
    have he := (mem_bins hn).mp hx
    have hd : b=d := size_strict (by simpa [v] using
      ((letter_le (u := v) (Nat.pos_of_ne_zero h0)).trans_eq he)) hs
    have hy : mark 0 1 ≤ x := by
      intro j; by_cases e : j=0
      · subst j; rw [mark_self]; exact Nat.pos_of_ne_zero h0
      simp [e]
    have hz : liftW v (x-mark 0 1) = 0 := by rw [lift_sub v hy,he,lift_mark]; simp [v,hd]
    exact ⟨hd,le_antisymm (tsub_eq_zero_iff_le.mp
      (Classical.byContradiction fun hn' => lift_nz hn hn' hz)) hy⟩
  split
  next e =>
    rw [sum_eq_single_of_mem (mark 0 1) (mem_filter.mpr ⟨(mem_bins hn).mpr (by simp [v,e]),by simp⟩),rho_mark]
    exact fun x hx hne => (hne (hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2).elim
  next e =>
    exact sum_eq_zero fun x hx => (e (hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2).1).elim

lemma Zmany (h : Extra A b) (p c : ℕ) :
    ∃ a' : Alpha A, ∀ d, size d ≤ size b →
      a'.Z p d = a.Z p d + if b=d then c * wt p 1 1 else 0 := by
  induction c with
  | zero => exact ⟨a,fun d _ => by simp⟩
  | succ c ih =>
    obtain ⟨a',he⟩ := ih
    exact ⟨a'.more h,fun d hs => by rw [a'.Zmore h p hs,he d hs]; split <;> push_cast <;> ring⟩
end Alpha
end Hall

namespace Hall
open Ser Finset Wall
variable {p : ℕ} [Fact p.Prime] {W : ℕ → ℚ} {N : Fin n → ℕ → ℚ}

lemma digit_wt {x y : ℚ} (hx : Good p x) (hy : Good p y) (k : ℕ) :
    ∃ c : ℕ, Near p k x (y+c*wt p 1 1) := by
  have hg := (hx.sub hy).mul (show Good p (1-(p:ℚ)) from ⟨_,Res.one.sub Res.prime⟩)
  obtain ⟨c,hc⟩ := digits hg k
  have hh := (Near.refl y).add
    (hc.mul (Near.refl (wt p 1 1)) hg ⟨_,wt_res one_pos 1⟩)
  have hp : (1:ℚ)-p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne)
  have he : (1-(p:ℚ))*wt p 1 1=1 := by simpa [wt] using mul_inv_cancel₀ hp
  rw [mul_assoc,he,mul_one,add_sub_cancel] at hh
  exact ⟨c,hh⟩

lemma match_extra (h : Data p A N W) (k : ℕ) (s : Finset (Dimensions n)) :
    ∃ a : Alpha A, ∀ b ∈ s, Extra A b → Near p k (R p A N b) (a.Z p b) := by
  induction s using induction_on_max_value size with
  | empty => exact ⟨Alpha.start A,by simp⟩
  | insert b s hb hmax ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases he : Extra A b
    · obtain ⟨c,hc⟩ := digit_wt (R_res h b) ⟨_,a.Zres (p := p) b⟩ k
      obtain ⟨a',hh⟩ := a.Zmany he p c
      refine ⟨a',fun x hx hx' => ?_⟩
      rcases mem_insert.mp hx with rfl|hx
      · rw [hh _ le_rfl,if_pos rfl]; exact hc
      rw [hh _ (hmax _ hx),if_neg (show b≠x by rintro rfl; contradiction),add_zero]
      exact ha _ hx hx'
    refine ⟨a,fun x hx hx' => ?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · contradiction
    exact ha _ hx hx'

lemma match_box (h : Data p A N W) (k : ℕ) (d : Dimensions n) :
    ∃ a : Alpha A, ∀ b ≤ d, Near p k (R p A N b) (a.Z p b) := by
  obtain ⟨a,ha⟩ := match_extra h k (box d)
  refine ⟨a,fun b hb => ?_⟩
  induction b using (measure (fun x : Dimensions n => size x)).wf.induction with
  | h b ih =>
    by_cases hz : b=0
    · subst b; rw [R,inv0,a.Z0]; exact .refl _
    by_cases hm : Many b
    · by_cases ht : Tight A b
      · by_cases hf : Admiss A b
        · exact ha b (mem_box.mpr hb) ⟨ht,hf,hm⟩
        obtain ⟨i,_,hi,he⟩ := fail_R h hf
        rw [he,a.Zfail h.w i hi,failSum,failSum]
        refine Near.neg (Near.sum fun y hy => ?_)
        have hy' := mem_erase.mp hy
        refine (ih _ (size_sub_lt (mem_box.mp hy'.2) hy'.1) (tsub_le_self.trans hb)).mul
          (.refl _) (R_res h _) ?_
        unfold axis; split
        · exact w_res h.w _
        exact ⟨_,Res.zero⟩
      obtain ⟨S,hc,hx,hy⟩ : ∃ S, Cut A b S ∧ keep S b ≠ 0 ∧ keep Sᶜ b ≠ 0 := by
        by_contra! hh
        exact ht ⟨hz,fun S hc => or_iff_not_imp_left.mpr (hh S hc)⟩
      rw [R,cut_inv (Fact.out : p.Prime).ne_zero (fun i => (h.loop i).1) hc,a.Zcut hc]
      exact (ih _ (keep_lt hy) ((keep_le _ _).trans hb)).mul
        (ih (keep Sᶜ b) (keep_lt (by simpa using hx)) ((keep_le _ _).trans hb)) (R_res h _)
        ⟨_,a.Zres _⟩
    obtain ⟨i,he⟩ := not_many hm hz
    rw [he,lone (h.recu i) (fun j => (h.loop j).1),a.Zlone]
    exact .refl _
end Hall

namespace Hall
open Finset Ser Wall

lemma incoming_tw (A : Fin n → Fin n → ℕ) (x : Dimensions n) (i : Fin n) :
    twist A x (simpleVector i) = (incoming A i x:ℤ)-x i := by
  simpa [mark] using mark_right A i 1 x
lemma outgoing_tw (A : Fin n → Fin n → ℕ) (x : Dimensions n) (i : Fin n) :
    twist A (simpleVector i) x = (outgoing A i x:ℤ)-x i := by
  simpa [mark] using mark_left A i 1 x

lemma tw_diag (A : Fin n → Fin n → ℕ) (i j : Fin n) :
    twist A (simpleVector i) (simpleVector j) = (A i j:ℤ) - if i=j then 1 else 0 := by
  simp [outgoing_tw,outgoing,simpleVector,mul_ite,ite_mul]

lemma adm_tw (h : Admiss A b) (d : Dimensions n) :
    0 ≤ twist A b d ∧ 0 ≤ twist A d b := by
  constructor
  · rw [twist,sub_nonneg,sum_comm (s := univ) (t := univ)]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h i).1) (by positivity)
  rw [twist,sub_nonneg]
  refine sum_le_sum fun i _ => ?_
  have he : ∑ j, (A i j:ℤ)*d i*b j = d i*(outgoing A i b:ℤ) := by
    simp [outgoing,mul_sum,mul_left_comm,mul_assoc]
  rw [he]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h i).2) (by positivity)

lemma lift_tw {m : ℕ} (u : Fin m → Dimensions n) (x y : Dimensions m)
    (A : Fin n → Fin n → ℕ) :
    twist A (liftW u x) (liftW u y) = ∑ i, ∑ j, (x i:ℤ)*y j*twist A (u i) (u j) := by
  let L (b : Dimensions n) : Dimensions n →+ ℤ :=
    ⟨⟨fun d => twist A d b,by simp [twist]⟩,fun d e => twist_left A d e b⟩
  let R (b : Dimensions n) : Dimensions n →+ ℤ :=
    ⟨⟨twist A b,by simp [twist]⟩,twist_right A b⟩
  change L (liftW u y) (∑ i, x i • u i) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_nsmul]
  change x i • R (u i) (∑ j, y j • u j) = _
  rw [map_sum]
  simp_rw [map_nsmul]
  simp only [nsmul_eq_mul,mul_sum,mul_assoc]
  rfl

namespace Alpha
variable (a : Alpha A)
def B (i j : Fin a.m) := (twist A (a.v i) (a.v j) + if i=j then 1 else 0).toNat

lemma B_eq (i j) :
    (a.B i j:ℤ) = twist A (a.v i) (a.v j) + if i=j then 1 else 0 := by
  apply Int.toNat_of_nonneg
  by_cases hi : i ∈ Set.range a.base
  · by_cases hj : j ∈ Set.range a.base
    · obtain ⟨k,rfl⟩ := hi
      obtain ⟨l,rfl⟩ := hj
      simp [a.unit,tw_diag]
    exact add_nonneg (adm_tw (a.rest j hj).2.1 _).2 (by split <;> decide)
  exact add_nonneg (adm_tw (a.rest i hi).2.1 _).1 (by split <;> decide)

@[simp] lemma B_base (i j) : a.B (a.base i) (a.base j) = A i j := by
  simp [B,a.unit,tw_diag]

lemma B_extra {j} (hj : j ∉ Set.range a.base) : 0 < a.B j j := by
  have he := a.B_eq j j
  rw [if_pos rfl] at he
  have := (adm_tw (a.rest j hj).2.1 (a.v j)).1
  omega

lemma pair (x y : Dimensions a.m) :
    twist a.B x y = twist A (liftW a.v x) (liftW a.v y) := by
  rw [lift_tw,twist,sub_eq_iff_eq_add,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [a.B_eq,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  exact congrArg (· + _) (sum_congr rfl fun j _ => by ring)

lemma push_inv (p : ℕ) (hp : p ≠ 0) :
    projectSum a.v (inv p a.B (rho p)) = inv p A (a.Z p) := by
  apply inverse_unique hp (a.Z0 p)
  rw [Z,← proj_conv (B := a.B) a.nz (fun x y => by rw [a.pair]),
    left_id _ _ (by simp [rho,wt]),proj_id a.nz]
end Alpha
end Hall

namespace Hall.Alpha
open Ser Finset
variable (a : Alpha A)

lemma lift_pile (m : Fin D → Dimensions a.m) :
    pile (fun l => liftW a.v (m l)) = liftW a.v (pile m) := by
  let L : Dimensions a.m →+ Dimensions n := ⟨⟨liftW a.v,lift_zero _⟩,lift_add _⟩
  change _ = L (pile m)
  simp only [pile,map_sum,map_nsmul]
  rfl

lemma push_hua (p : ℕ) (V : Dimensions a.m → ℚ) (D : ℕ) (d : Dimensions n) :
    projectSum a.v (hua p a.B V D) d = hua p A (projectSum a.v V) D d := by
  classical
  have hl (x : Layers D d) :
      ∏ l, projectSum a.v V (x.val l) =
        ∑ y ∈ Fintype.piFinset (fun l => bins a.v (x.val l)), ∏ l, V (y l) :=
    prod_univ_sum (fun l => bins a.v (x.val l)) (fun _ => V)
  rw [projectSum,hua]
  simp_rw [hl,mul_sum,hua]
  rw [sum_sigma' (σ := fun x => Layers D x),sum_sigma']
  refine sum_bij' (fun x hx => ⟨⟨fun l => liftW a.v (x.2.val l),by
    rw [a.lift_pile,x.2.property]; exact (mem_bins a.nz).mp (mem_sigma.mp hx).1⟩,x.2.val⟩)
    (fun y _ => ⟨pile y.2,y.2,rfl⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_sigma.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun _ => (mem_bins a.nz).mpr rfl⟩
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,Fintype.mem_piFinset,mem_bins a.nz] at h
    exact mem_sigma.mpr ⟨(mem_bins a.nz).mpr (by rw [← a.lift_pile,funext h.2,x.property]),mem_univ _⟩
  · rintro ⟨x,y,hy⟩ _
    subst x; rfl
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,Fintype.mem_piFinset,mem_bins a.nz] at h
    exact Sigma.ext (Subtype.ext (funext h.2)) (heq_of_eq rfl)
  intro x hx
  simp only [layerPower,a.pair]
end Hall.Alpha

namespace Hall
open Filter Finset
variable {p : ℕ} [Fact p.Prime] {x y : ℚ} {f g : ℕ → ℚ}

lemma clear_den (p : ℕ) [Fact p.Prime] (x : ℚ) : ∃ k : ℕ, Good p ((p:ℚ)^k*x) := by
  suffices h : ∀ d : ℕ, d ≠ 0 → ∀ y : ℚ, y*d=x.num → ∃ k : ℕ, Good p ((p:ℚ)^k*y) from
    h x.den x.den_ne_zero x x.mul_den_eq_num
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd y he
    by_cases h : (d:ZMod p)=0
    · obtain ⟨c,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
      have hp := (Fact.out : p.Prime).one_lt
      have hc : c ≠ 0 := right_ne_zero_of_mul hd
      obtain ⟨k,hk⟩ := ih c (by nlinarith [Nat.pos_of_ne_zero hc]) hc (p*y) (by push_cast at he; linear_combination he)
      exact ⟨k+1,by rw [pow_succ,mul_assoc]; exact hk⟩
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul]
    have hh : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    rw [show y = (x.num:ℚ)* (d:ℚ)⁻¹ by rw [← he,mul_inv_cancel_right₀ hh]]
    exact ⟨_,(Res.int _).mul ((Res.nat _).inv h)⟩

def Approaches (p : ℕ) (f : ℕ → ℚ) (x : ℚ) :=
  ∀ k, ∀ᶠ t in atTop, Near p k x (f t)

lemma Approaches.const (x : ℚ) : Approaches p (fun _ => x) x :=
  fun _ => Eventually.of_forall fun _ => .refl _

lemma Approaches.add (h : Approaches p f x) (j : Approaches p g y) :
    Approaches p (fun i => f i+g i) (x+y) :=
  fun k => ((h k).and (j k)).mono fun _ e => e.1.add e.2

lemma Approaches.neg (h : Approaches p f x) : Approaches p (fun i => -f i) (-x) :=
  fun k => (h k).mono fun _ e => e.neg

lemma Approaches.mul (h : Approaches p f x) (j : Approaches p g y) :
    Approaches p (fun i => f i*g i) (x*y) := by
  intro k
  obtain ⟨l,⟨_,hl⟩⟩ := clear_den p x
  obtain ⟨m,⟨_,hm⟩⟩ := clear_den p y
  filter_upwards [h (k+m),j (k+l)] with t ht jt
  obtain ⟨r,⟨_,hr⟩,er⟩ := ht
  obtain ⟨s,⟨_,hs⟩,es⟩ := jt
  refine ⟨_,⟨_,((hl.mul hs).add (hm.mul hr)).sub (((Res.prime.pow (k+m+l)).mul hr).mul hs)⟩,?_⟩
  rw [pow_add] at er es
  simp only [pow_add]
  linear_combination g t*er+x*es-(p:ℚ)^k*p^m*r*es

lemma Approaches.sum {I : Type} {s : Finset I} {F : ℕ → I → ℚ} {G : I → ℚ}
    (h : ∀ i ∈ s, Approaches p (fun t => F t i) (G i)) :
    Approaches p (fun t => ∑ i ∈ s, F t i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Approaches.prod {I : Type} {s : Finset I} {F : ℕ → I → ℚ} {G : I → ℚ}
    (h : ∀ i ∈ s, Approaches p (fun t => F t i) (G i)) :
    Approaches p (fun t => ∏ i ∈ s, F t i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

variable {F : ℕ → Dimensions n → ℚ} {G : Dimensions n → ℚ}

lemma lim_inv {d : Dimensions n} (A : Fin n → Fin n → ℕ)
    (h : ∀ x ≤ d, Approaches p (fun t => F t x) (G x)) :
    Approaches p (fun t => inv p A (F t) d) (inv p A G d) := by
  simp_rw [inv_eq p A _ d]
  by_cases hd : d=0
  · simp only [if_pos hd]; exact .const _
  simp only [if_neg hd]
  refine Approaches.neg (Approaches.sum fun i hi => ?_)
  have hle := mem_box.mp (mem_erase.mp hi).2
  exact ((Approaches.const _).mul
    (lim_inv (d := d-i) A (fun x hx => h x (hx.trans tsub_le_self)))).mul (h i hle)
termination_by size d
decreasing_by exact size_sub_lt hle (mem_erase.mp hi).1

lemma lim_hua (A : Fin n → Fin n → ℕ) (D : ℕ)
    (h : ∀ x ≤ d, Approaches p (fun t => F t x) (G x)) :
    Approaches p (fun t => hua p A (F t) D d) (hua p A G D d) := by
  unfold hua
  refine Approaches.sum fun m _ => (Approaches.const _).mul (Approaches.prod fun l _ => ?_)
  exact h _ ((pile_le m.val l).trans_eq m.property)

end Hall

namespace Hall
open Ser Finset Filter
variable {p : ℕ} [Fact p.Prime] {W : ℕ → ℚ} {N : Fin n → ℕ → ℚ}

def nilH (p : ℕ) (A : Fin n → Fin n → ℕ) := Hseries p A (inv p A (rho p))
def opc (p : ℕ) (A : Fin n → Fin n → ℕ) (N : Fin n → ℕ → ℚ) := Hseries p A (oneVol p A N)

lemma Alpha.push (a : Alpha A) (p : ℕ) (hp : p ≠ 0) (d : Dimensions n) :
    projectSum a.v (nilH p a.B) d = Hseries p A (inv p A (a.Z p)) d := by
  rw [Hseries,← a.push_inv _ hp,← a.push_hua]
  refine sum_congr rfl fun x hx => ?_
  exact (hua_full hp _ (inv0 _ _ _) (counted a.nz ((mem_bins a.nz).mp hx))).symm

structure Agrees (p : ℕ) (a : Alpha A) (N : Fin n → ℕ → ℚ) (d : Dimensions n) : Prop where
  counts : ∀ b ≤ d, Extra A b → ((bins a.v b).card : ZMod p)=0
  same : ∀ b ≤ d, Near p 1 (opc p A N b) (projectSum a.v (nilH p a.B) b)

/- Approximate the inverse for loop-only nilpotence in increasing degree.
Precision is chosen before projecting the Jordan sum, so negative powers
of the prime in that sum cause no loss in the final residue. -/
lemma alphabet (h : Data p A N W) (d : Dimensions n) :
    ∃ a : Alpha A, Agrees p a N d := by
  have hp := (Fact.out : p.Prime).ne_zero
  choose a ha using fun k => match_box h k d
  have hz (b) (hb : b ≤ d) : Approaches p (fun k => (a k).Z p b) (R p A N b) := by
    intro l
    filter_upwards [eventually_ge_atTop l] with k hk
    obtain ⟨z,⟨_,hr⟩,he⟩ := ha k b hb
    exact ⟨_,⟨_,(Res.prime.pow (k-l)).mul hr⟩,by rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]⟩
  have hu : oneVol p A N = inv p A (R p A N) :=
    inverse_unique hp (inv0 _ _ _) (right_id hp _ (oneVol_zero h.loop))
  have hb : ∀ᶠ k in atTop, ∀ b ∈ box d, Near p 1 (opc p A N b)
      (projectSum (a k).v (nilH p (a k).B) b) := by
    rw [eventually_all_finset]
    intro b hb
    simp_rw [Alpha.push _ _ hp,opc,Hseries,hu]
    exact lim_hua A _ (fun x hx => lim_inv A (fun y hy => hz y
      (hy.trans (hx.trans (mem_box.mp hb))))) 1
  obtain ⟨k,hk,hk'⟩ := (hb.and (eventually_ge_atTop 1)).exists
  refine ⟨a k,fun b hle he => ?_,fun b hle => hk _ (mem_box.mpr hle)⟩
  exact ((a k).Zres b).unique ((ha k b hle).mod hk' (extra_zero he h.loop (fun x _ => R_res h x)))
end Hall

end
end NilKac

/-!
The local quiver in the noncyclic case of Gösmann's nilpotent Kac conjecture.
Every vertex under consideration belongs to the support. The two index types
are original vertices and distinct simple factors, respectively.
-/
namespace NilKac
open Finset
variable {V I : Type} [Fintype V] [Fintype I]

def Strong (A : V → V → ℕ) : Prop :=
  ∀ P : V → Prop, (∃ i, P i) → (∀ i j, P i → 0 < A i j → P j) → ∀ i, P i

def out (A : V → V → ℕ) (a : V → ℕ) (i : V) := ∑ j, A i j * a j
def inn (A : V → V → ℕ) (a : V → ℕ) (i : V) := ∑ j, A j i * a j
def orth (A : V → V → ℕ) (a b : V → ℕ) :=
  (∑ i, a i * b i) = ∑ i, a i * out A b i
def Gen [DecidableEq V] (A : V → V → ℕ) (a : V → ℕ) : Prop :=
  (∃ i, a = fun j => if j = i then 1 else 0) ∨
  ((∀ i, a i ≤ inn A a i) ∧ ∀ i, a i ≤ out A a i)

variable {A : V → V → ℕ} {a b w : V → ℕ}

lemma out_pos {i : V} : 0 < out A a i ↔ ∃ j, 0 < A i j ∧ 0 < a j := by
  simp only [out, Nat.pos_iff_ne_zero, ne_eq, sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _), mem_univ, forall_const, not_forall, mul_eq_zero, not_or]

lemma inn_le {i j : V} : A i j * a i ≤ inn A a j :=
  single_le_sum (f := fun k => A k j * a k) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma out_le {i j : V} : A i j * a j ≤ out A a i :=
  single_le_sum (f := fun k => A i k * a k) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma orth_in (ho : orth A a b) (ha : ∀ i, a i ≤ inn A a i) :
    ∀ j, 0 < b j → a j = inn A a j := by
  have e : (∑ i, a i * b i) = ∑ i, inn A a i * b i := by
    rw [show (∑ i, a i * b i) = ∑ i, a i * out A b i from ho]
    simp only [out, inn, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  intro j hj
  exact Nat.eq_of_mul_eq_mul_right hj
    ((sum_eq_sum_iff_of_le (fun i _ => Nat.mul_le_mul_right (b i) (ha i))).mp e j (mem_univ j))

lemma noEntry (hin : ∀ j, 0 < w j → a j = inn A a j)
    (hw : ∀ i, 0 < w i → 0 < out A w i) (i : V) (hi : 0 < a i)
    (hz : w i = 0) : out A w i = 0 := by
  classical
  let W := univ.filter (fun j => 0 < w j)
  let f (k : V) := if k ∈ W then a k else 0
  let g (k : V) := ∑ j ∈ W, A k j * a k
  have le : ∀ k ∈ univ, f k ≤ g k := by
    intro k _
    simp only [f]
    split_ifs with hk
    · obtain ⟨j, he, hj⟩ := out_pos.mp (hw k (mem_filter.mp hk).2)
      exact (Nat.le_mul_of_pos_left _ he).trans
        (single_le_sum (f := fun j => A k j * a k) (fun _ _ => Nat.zero_le _)
          (show j ∈ W from mem_filter.mpr ⟨mem_univ _, hj⟩))
    · exact Nat.zero_le _
  have eq : (∑ k, f k) = ∑ k, g k := by
    unfold f g
    rw [Fintype.sum_extend_by_zero, sum_comm]
    exact sum_congr rfl fun j hj => hin j (mem_filter.mp hj).2
  by_contra hn
  obtain ⟨j, he, hj⟩ := out_pos.mp (Nat.pos_of_ne_zero hn)
  have hfg := (sum_eq_sum_iff_of_le le).mp eq i (mem_univ i)
  have hf : f i = 0 := by simp [f, W, hz]
  have hg : 0 < g i := sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, Nat.mul_pos he hi⟩
  omega

lemma extra_in (hp : ∀ i, 0 < a i) (he : ∀ i, a i = inn A a i)
    (hd : ∀ i, 1 ≤ ∑ j, A i j) (hb : ∃ i, 1 < ∑ j, A i j) : False := by
  obtain ⟨i, hi⟩ := hb
  have strict : (∑ j, a j) < ∑ j, (∑ k, A j k) * a j :=
    sum_lt_sum (fun j _ => Nat.le_mul_of_pos_left _ (hd j))
      ⟨i, mem_univ i, by simpa using Nat.mul_lt_mul_of_pos_right hi (hp i)⟩
  have eq : (∑ j, a j) = ∑ j, (∑ k, A j k) * a j := by
    simp only [sum_mul]
    rw [sum_comm (s := univ) (t := univ)]
    exact sum_congr rfl fun j _ => he j
  exact strict.ne eq

lemma no_left (hs : Strong A) (ha : ∃ i, 0 < a i) (he : ∀ i, a i = inn A a i)
    (hd : ∀ i, 1 ≤ ∑ j, A i j) (hb : ∃ i, 1 < ∑ j, A i j) : False := by
  refine extra_in (A := A) (a := a) (hs (fun i => 0 < a i) ha ?_) he hd hb
  intro i j hi hij
  rw [he j]
  exact lt_of_lt_of_le (Nat.mul_pos hij hi) inn_le

lemma no_right {x : V → ℕ} (hs : Strong A) (hp : ∀ i, 0 < w i)
    (hx : ∃ i, 0 < x i)
    (hsub : ∀ i, 0 < x i → 0 < out A x i)
    (he : ∀ i, 0 < x i → w i = out A w i)
    (hb : ∃ i, 1 < ∑ j, A i j) : False := by
  classical
  let S := univ.filter (fun i => 0 < x i)
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l, hl, least⟩ := exists_min_image S w ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  have hc : ∀ i, 0 < x i ∧ w i = w l → (∑ j, A i j) = 1 ∧
      ∀ j, 0 < A i j → 0 < x j ∧ w j = w l := by
    rintro i ⟨hi, heq⟩
    obtain ⟨r, hr, hxr⟩ := out_pos.mp (hsub i hi)
    have le : w i ≤ w r := heq.le.trans (least r (mem_filter.mpr ⟨mem_univ _, hxr⟩))
    have hm : A i r * w r ≤ w i := (out_le (A := A) (j := r)).trans (he i hi).ge
    have ge := Nat.le_mul_of_pos_left (w r) hr
    have eq : A i r * w r = w r := by omega
    have hone : A i r = 1 := Nat.eq_of_mul_eq_mul_right (hp r) (by simpa using eq)
    have hzero : ∀ j, j ≠ r → A i j = 0 := by
      intro j hj
      by_contra hn
      have t := add_sum_erase univ (fun u => A i u * w u) (mem_univ r)
      have pos : 0 < ∑ u ∈ univ.erase r, A i u * w u :=
        sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, Nat.mul_pos (Nat.pos_of_ne_zero hn) (hp j)⟩
      change _ = out A w i at t
      rw [← he i hi] at t
      omega
    constructor
    · rw [sum_eq_single r (fun j _ hj => hzero j hj) (by simp)]
      exact hone
    · intro j hj
      have : j = r := by by_contra hn; exact hj.ne' (hzero j hn)
      subst j
      exact ⟨hxr, by omega⟩
  have all := hs (fun i => 0 < x i ∧ w i = w l)
    ⟨l, (mem_filter.mp hl).2, rfl⟩ (fun i j hi => (hc i hi).2 j)
  obtain ⟨i,hi⟩ := hb
  exact hi.ne (hc i (all i)).1.symm

def mix (v : I → V → ℕ) (m : I → ℕ) (S : Finset I) (i : V) :=
  ∑ t ∈ S, m t * v t i
variable {v : I → V → ℕ} {m : I → ℕ} {S : Finset I} {i : V}

omit [Fintype V] [Fintype I] in
lemma mix_pos (hm : ∀ t, 0 < m t) :
    0 < mix v m S i ↔ ∃ t ∈ S, 0 < v t i := by
  constructor
  · intro h
    by_contra! hn
    have : mix v m S i = 0 :=
      sum_eq_zero fun t ht => by rw [Nat.eq_zero_of_le_zero (hn t ht), mul_zero]
    omega
  · rintro ⟨t,ht,h⟩
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨t,ht,Nat.mul_pos (hm t) h⟩

omit [Fintype I] in
lemma out_mix (A : V → V → ℕ) (v : I → V → ℕ) (m : I → ℕ) (S : Finset I) (i : V) :
    out A (mix v m S) i = ∑ t ∈ S, m t * out A (v t) i := by
  simp only [out, mix, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
lemma orth_mix (h : ∀ t ∈ S, orth A a (v t)) : orth A a (mix v m S) := by
  unfold orth
  simp only [out_mix, mix, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := S)]
  refine sum_congr rfl ?_
  intro t ht
  have z := congrArg (fun x : ℕ => m t * x)
    (show (∑ i, a i * v t i) = ∑ i, a i * out A (v t) i from h t ht)
  simp only [mul_sum] at z
  simpa only [mul_left_comm (m t)] using z

variable [DecidableEq V]

def basis (i j : V) : ℕ := if j = i then 1 else 0
lemma orth_basis : orth A (basis i) w ↔ w i = out A w i := by
  simp [orth, basis]

lemma entry_gen (hg : Gen A a) (ho : orth A a w)
    (hw : ∀ j, 0 < w j → 0 < out A w j)
    (hi : 0 < a i) (hz : w i = 0) : out A w i = 0 := by
  rcases hg with ⟨j,rfl⟩ | ⟨ha,_⟩
  · have : i = j := by by_contra h; simp [h] at hi
    subst j
    exact (orth_basis.mp ho).symm.trans hz
  · exact noEntry (orth_in ho ha) hw i hi hz

variable {L : I → I → ℕ}

omit [Fintype V] [DecidableEq V] in
lemma source_set (hn : ¬ Strong L) (hi : ∀ s, ∃ t, 0 < L t s) :
    ∃ S : Finset I, S.Nonempty ∧ (∃ s, s ∉ S) ∧
      (∀ t ∈ S, ∀ s, 0 < L s t → s ∈ S) ∧
      (∀ s ∈ S, ∃ t ∈ S, 0 < L s t) := by
  classical
  unfold Strong at hn
  push Not at hn
  obtain ⟨P, ⟨r,hr⟩, hc, t, ht⟩ := hn
  let T := univ.filter (fun s => ¬P s)
  let closed (U : Finset I) := ∀ t ∈ U, ∀ s, 0 < L s t → s ∈ U
  let C := T.powerset.filter (fun U => U.Nonempty ∧ closed U)
  have hT : T ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩, ?_⟩
    intro j hj s h
    exact mem_filter.mpr ⟨mem_univ _, fun hp => (mem_filter.mp hj).2 (hc s j hp h)⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image C card ⟨T,hT⟩
  obtain ⟨hp,hs,hclose⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hp
  refine ⟨S, hs, ⟨r, fun h => (mem_filter.mp (hsub h)).2 hr⟩, hclose, ?_⟩
  intro s hs'
  by_contra! he
  obtain ⟨u,hu⟩ := hi s
  have hU : S.erase s ∈ C := by
    have hm := hclose s hs' u hu
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub), ⟨u, ?_⟩, ?_⟩
    · apply mem_erase.mpr
      exact ⟨fun h => by subst u; exact (he s hs').not_gt hu, hm⟩
    · intro j hj k hk
      have hj' := (mem_erase.mp hj).2
      exact mem_erase.mpr ⟨fun h => by subst k; exact (he j hj').not_gt hk,
        hclose j hj' k hk⟩
  exact (card_erase_lt_of_mem hs').not_ge (hmin _ hU)

variable [DecidableEq I]
def LocalData (A : V → V → ℕ) (v : I → V → ℕ) (L : I → I → ℕ) :=
  ∀ s t, L s t + (∑ i, v s i * v t i) =
    (if s = t then 1 else 0) + ∑ i, v s i * out A (v t) i

omit [Fintype I] in
lemma internal (hl : LocalData A v L) (hg : ∀ s, Gen A (v s)) (hm : ∀ t, 0 < m t)
    (hc : ∀ s ∈ S, ∃ t ∈ S, 0 < L s t)
    (i : V) (hi : 0 < mix v m S i) : 0 < out A (mix v m S) i := by
  obtain ⟨s,hs,hs'⟩ := (mix_pos hm).mp hi
  rcases hg s with ⟨j,hj⟩ | ⟨_,ho⟩
  · have : i = j := by by_contra hn; simp [hj,hn] at hs'
    subst j
    obtain ⟨t,ht,he⟩ := hc s hs
    have h := hl s t
    rw [hj] at h
    simp at h
    have hpos : 0 < out A (v t) i := by
      by_cases hst : s = t
      · subst t; rw [hj] at h ⊢; simp at h; omega
      · rw [if_neg hst] at h; omega
    rw [out_mix]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨t,ht,Nat.mul_pos (hm _) hpos⟩
  · rw [out_mix]
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨s,hs,Nat.mul_pos (hm _) (hs'.trans_le (ho i))⟩

omit [DecidableEq V] in
lemma localIncoming (hl : LocalData A v L) (hm : ∀ s, 0 < m s)
    (hi : ∀ i, mix v m univ i ≤ inn A (mix v m univ) i) (s : I) :
    ∃ t, 0 < L t s := by
  let d := mix v m univ
  have h1 : (∑ i, d i * v s i) ≤ ∑ i, d i * out A (v s) i := by
    refine (sum_le_sum (s := univ) fun i _ => Nat.mul_le_mul_right (v s i) (hi i)).trans ?_
    change (∑ i, inn A d i * v s i) ≤ _
    simp only [inn, out, sum_mul, mul_sum]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  by_contra! hn
  have h2 : (∑ i, d i * v s i) = m s + ∑ i, d i * out A (v s) i := by
    calc
      _ = ∑ t, m t * ∑ i, v t i * v s i := by
        simp only [d, mix, sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ = ∑ t, m t * ((if t = s then 1 else 0) + ∑ i, v t i * out A (v s) i) := by
        refine sum_congr rfl fun t _ => ?_
        have e := hl t s
        rw [Nat.eq_zero_of_le_zero (hn t), zero_add] at e
        rw [e]
      _ = _ := by
        simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
          mem_univ, if_true, d, mix, sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
  have := hm s
  omega

/-- For a strongly connected noncyclic support with an admissible total
dimension vector, the local quiver of split simple factors is strongly
connected. Formula (5) defines the local arrow counts. -/
theorem local_strong (hl : LocalData A v L)
    (hg : ∀ s, Gen A (v s)) (hv : ∀ s, ∃ i, 0 < v s i)
    (hm : ∀ s, 0 < m s)
    (hd : ∀ i, 0 < mix v m univ i)
    (hi : ∀ i, mix v m univ i ≤ inn A (mix v m univ) i)
    (ho : ∀ i, mix v m univ i ≤ out A (mix v m univ) i)
    (hs : Strong A) (hb : ∃ i, 1 < ∑ j, A i j) : Strong L := by
  by_contra hn
  obtain ⟨S,⟨r,hr⟩,⟨t,ht⟩,closed,inside⟩ := source_set hn (localIncoming hl hm hi)
  let w := mix v m S
  let x := mix v m Sᶜ
  have eq : ∀ i, mix v m univ i = w i + x i := by
    intro i
    exact (sum_add_sum_compl S (fun k => m k * v k i)).symm
  have ort : ∀ s, s ∉ S → orth A (v s) w := by
    intro s hn'
    refine orth_mix ?_
    intro u hu
    have hne : s ≠ u := fun e => hn' (e.symm ▸ hu)
    have hz : L s u = 0 := Nat.eq_zero_of_not_pos (fun hp => hn' (closed u hu s hp))
    simpa only [orth, hz, zero_add, if_neg hne] using hl s u
  have hw : ∀ i, 0 < w i → 0 < out A w i := internal hl hg hm inside
  have pos : ∀ i, 0 < w i := by
    intro k
    by_contra! hz
    have full : ∀ i, w i = 0 := by
      refine hs (fun i => w i = 0) ⟨k,Nat.eq_zero_of_le_zero hz⟩ ?_
      intro i j zi hij
      obtain ⟨s,_,hp⟩ := (mix_pos hm).mp (hd i)
      have hns : s ∉ S := fun h => (show 0 < w i from (mix_pos hm).mpr ⟨s,h,hp⟩).ne' zi
      have z := entry_gen (hg s) (ort s hns) hw hp zi
      by_contra ne
      exact (out_pos.mpr ⟨j,hij,Nat.pos_of_ne_zero ne⟩).ne' z
    obtain ⟨j,hj⟩ := hv r
    exact (show 0 < w j from (mix_pos hm).mpr ⟨r,hr,hj⟩).ne' (full j)
  have deg : ∀ i, 1 ≤ ∑ j, A i j := by
    intro i
    obtain ⟨j,hj,_⟩ := out_pos.mp (hw i (pos i))
    exact hj.trans_le (single_le_sum (f := A i) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have e : ∀ i, 0 < x i → w i = out A w i := by
    intro i h
    obtain ⟨s,hsc,hp⟩ := (mix_pos hm).mp h
    have horth := ort s (mem_compl.mp hsc)
    rcases hg s with ⟨j,hj⟩ | ⟨hin,_⟩
    · have : i = j := by by_contra hi'; simp [hj,hi'] at hp
      subst j
      rw [hj] at horth
      exact orth_basis.mp horth
    · exact (no_left hs (hv s) (fun j => orth_in horth hin j (pos j)) deg hb).elim
  obtain ⟨k,hk⟩ := hv t
  refine no_right hs pos (x := x) ⟨k,(mix_pos hm).mpr ⟨t,mem_compl.mpr ht,hk⟩⟩ ?_ e hb
  intro i h
  have z := ho i
  have add : out A (mix v m univ) i = out A w i + out A x i := by
    simp only [out, eq, mul_add, sum_add_distrib]
  rw [eq i, add, ← e i h] at z
  omega
end NilKac

namespace NilKac
noncomputable section
open OMA.S_arxiv_2610_37207 Finset
variable {n D : ℕ} {A : Fin n → Fin n → ℕ} {d b c : Dimensions n}

namespace Hall.Alpha
open Ser Finset Wall
variable (a : Alpha A)

def inc := liftW (fun i => simpleVector (a.base i))
@[simp] lemma on (d : Dimensions n) (i) : a.inc d (a.base i) = d i := by
  simp [inc,liftW,Finset.sum_apply,simpleVector,mul_ite]

lemma off {j} (h : j ∉ Set.range a.base) (d : Dimensions n) : a.inc d j = 0 := by
  have he (i) : j ≠ a.base i := fun e => h ⟨i,e.symm⟩
  simp [inc,liftW,Finset.sum_apply,simpleVector,he]

lemma inc_eq {x : Dimensions a.m} (h : ∀ j ∉ Set.range a.base, x j=0) :
    a.inc (x ∘ a.base) = x := by
  funext j
  by_cases hj : j ∈ Set.range a.base
  · obtain ⟨i,rfl⟩ := hj; simp
  rw [a.off hj,h _ hj]

lemma inc_sub {x : Dimensions a.m} (h : x ≤ a.inc d) :
    a.inc (x ∘ a.base) = x :=
  a.inc_eq fun j hj => Nat.eq_zero_of_le_zero ((h j).trans_eq (a.off hj d))

@[simp] lemma back (d : Dimensions n) : liftW a.v (a.inc d)=d := by
  have e := Fintype.sum_of_injective a.base a.base.injective (fun i => d i • simpleVector i)
    (fun j => a.inc d j • a.v j) (fun j hj => by simp [a.off hj]) (fun i => by simp [a.unit])
  rw [liftW,← e]
  ext i; simp [Finset.sum_apply,simpleVector,mul_ite]

@[simp] lemma size_inc (d : Dimensions n) : size (a.inc d) = size d := by
  rw [inc,size_lift]
  simp [size,simpleVector]

lemma below_inc {x : Dimensions a.m} (hx : liftW a.v x = d) (hne : x ≠ a.inc d) :
    size x < size d := by
  obtain ⟨j,hj,hp⟩ : ∃ j ∉ Set.range a.base, 0 < x j := by
    by_contra! h
    have he := a.inc_eq (x := x) (fun i hi => Nat.eq_zero_of_le_zero (h i hi))
    rw [← he,a.back] at hx
    exact hne (((congrArg a.inc hx.symm).trans he).symm)
  rw [← hx,size_lift]
  refine sum_lt_sum (fun i _ => Nat.le_mul_of_pos_right _ (size_pos (a.nz i))) ⟨j,mem_univ _,?_⟩
  obtain ⟨i,k,hik,hi,hk⟩ := (a.rest j hj).2.2
  have hh := sum_le_sum_of_subset (s := {i,k}) (f := a.v j) (subset_univ _)
  rw [sum_insert (by simpa using hik),sum_singleton] at hh
  exact lt_mul_of_one_lt_right hp (by unfold size; omega)

lemma nil_base (p : ℕ) (hp : p ≠ 0) (d : Dimensions n) :
    nilH p a.B (a.inc d) = nilH p A d := by
  have hi : (fun x => inv p a.B (rho p) (a.inc x)) = inv p A (rho p) := by
    apply inverse_unique hp (by simp [rho,wt])
    funext x
    have he : delta x = delta (a.inc x) := by
      have e : a.inc x = 0 ↔ x=0 := ⟨fun h => by simpa [h] using (a.back x).symm,
        by rintro rfl; exact lift_zero _⟩
      simp [delta,e]
    rw [he,← left_id p a.B (show rho p 0 = 1 by simp [rho,wt])]
    refine sum_bij' (fun y _ => a.inc y) (fun z _ => z ∘ a.base)
      (fun y hy => mem_box.mpr (lift_mono _ (mem_box.mp hy)))
      (fun z hz => mem_box.mpr fun i => (mem_box.mp hz (a.base i)).trans_eq (a.on _ i))
      (fun y _ => funext fun i => a.on _ i) (fun z hz => a.inc_sub (mem_box.mp hz)) ?_
    intro y hy
    have hr : rho p y = rho p (a.inc y) := Fintype.prod_of_injective a.base a.base.injective
      _ _ (fun j hj => by simp [a.off hj,wt]) (fun i => by simp)
    have ee : a.inc (x-y) = a.inc x - a.inc y := lift_sub _ (mem_box.mp hy)
    rw [hr,← ee,a.pair,a.back,a.back]
  unfold nilH Hseries
  rw [a.size_inc,hua,hua]
  have hl (x : Layers (size d) d) : pile (fun l => a.inc (x.val l)) = a.inc d := by
    let L : Dimensions n →+ Dimensions a.m := ⟨⟨a.inc,lift_zero _⟩,lift_add _⟩
    refine Eq.trans ?_ (congrArg a.inc x.property)
    change _ = L (pile x.val)
    simp only [pile,map_sum,map_nsmul]; rfl
  symm
  refine sum_bij' (fun x _ => ⟨_,hl x⟩) (fun y _ => ⟨fun l => liftW a.v (y.val l),by
    rw [a.lift_pile,y.property,a.back]⟩) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · exact fun x _ => Subtype.ext (funext fun l => a.back _)
  · intro y _; apply Subtype.ext; funext l
    have he := a.inc_sub ((pile_le y.val l).trans_eq y.property)
    exact (congrArg a.inc ((congrArg (liftW a.v) he.symm).trans (a.back _))).trans he
  intro x _
  simp only [layerPower,a.pair,a.back,← hi]
end Hall.Alpha

namespace Hall
open Finset

def spread (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  ∀ P : Fin n → Prop, (∃ i, 0 < d i ∧ P i) →
    (∀ i j, 0 < d i → 0 < d j → P i → 0 < A i j → P j) → ∀ j, 0 < d j → P j

lemma tight_iff : Tight A d ↔ d ≠ 0 ∧ spread A d := by
  classical
  refine and_congr_right fun hd => ⟨fun h P hp hc j hj => ?_,fun h S hs => ?_⟩
  · let S := univ.filter fun i => ¬ P i
    have cut : Cut A d S := by
      intro i k hi hk di dk
      simp [S] at hi hk
      exact Nat.eq_zero_of_not_pos fun he => hk (hc i k di dk hi he)
    obtain ⟨i,hi,hm⟩ := hp
    rcases h S cut with e|e
    · by_contra hn; exact hj.ne' (by simpa [S,keep,hn] using congrFun e j)
    exact (hi.ne' (by simpa [S,keep,hm] using congrFun e i)).elim
  by_cases hz : keep Sᶜ d=0
  · exact Or.inr hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hp : 0 < d i ∧ i ∉ S := by
    by_cases he : i ∈ S
    · simp [keep,he] at hi
    exact ⟨Nat.pos_of_ne_zero (by simpa [keep,he] using hi),he⟩
  have hh := h (fun k => k ∉ S) ⟨i,hp⟩
    (fun j k hj hk h' he h'' => he.ne' (hs j k h' h'' hj hk))
  left; ext j
  by_cases hj : d j=0
  · simp [keep,hj]
  simp [keep,hh j (Nat.pos_of_ne_zero hj)]

def path (A : Fin n → Fin n → ℕ) (d : Dimensions n) (i j : Fin n) :=
  ∃ l : ℕ, ∃ w : Fin (l+1) → Fin n, w 0=i ∧ w (Fin.last l)=j ∧
    (∀ s, 0 < d (w s)) ∧ ∀ s : Fin l, 0 < A (w s.castSucc) (w s.succ)

lemma tight_path : Tight A d ↔ HasStronglyConnectedSupport A d := by
  rw [tight_iff]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine ⟨⟨i,Nat.pos_of_ne_zero hi⟩,fun j k hj hk => h (path A d j)
      ⟨j,hj,0,fun _ => j,rfl,rfl,fun _ => hj,fun s => Fin.elim0 s⟩ ?_ k hk⟩
    rintro u v _ hv ⟨l,w,h0,rfl,hd,he⟩ ha
    refine ⟨l+1,Fin.snoc w v,?_,by simp,fun s => ?_,fun s => ?_⟩
    · simpa using h0
    · refine Fin.lastCases ?_ (fun r => ?_) s <;> simp [hd,hv]
    refine Fin.lastCases ?_ (fun r => ?_) s
    · simpa using ha
    simpa [← Fin.castSucc_succ] using he r
  rintro ⟨⟨i,hi⟩,h⟩
  refine ⟨fun e => hi.ne' (congrFun e i),fun P hP hc j hj => ?_⟩
  obtain ⟨k,hk,hp⟩ := hP
  obtain ⟨l,w,h0,hl,hd,he⟩ := h k j hk hj
  rw [← hl]
  exact Fin.induction (motive := fun s => P (w s)) (h0.symm ▸ hp)
    (fun s hs => hc _ _ (hd _) (hd _) hs (he s)) _

end Hall

namespace Hall
open Finset Ser Wall

abbrev Live (d : Dimensions n) := {i // 0 < d i}
abbrev subA (A : Fin n → Fin n → ℕ) (d : Dimensions n) (i j : Live d) := A i.val j.val

lemma sumLive {R : Type} [AddCommMonoid R] (f : Fin n → R) (h : ∀ i, d i=0 → f i=0) :
    (∑ i : Live d, f i.val) = ∑ i, f i :=
  Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j hj => h _
    (Nat.eq_zero_of_not_pos fun e => hj ⟨⟨j,e⟩,rfl⟩)) (fun _ => rfl)

lemma tight_live : Tight A d ↔ d ≠ 0 ∧ Strong (subA A d) := by
  rw [tight_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h P hp hc j
    obtain ⟨i,hi⟩ := hp
    have hh := h (fun i => ∀ hi, P ⟨i,hi⟩) ⟨i.val,i.property,fun _ => hi⟩
      (fun i k hi hk he e _ => hc ⟨i,hi⟩ ⟨k,hk⟩ (he hi) e)
    exact hh j.val j.property j.property
  intro h P hp hc j hj
  obtain ⟨i,hi,he⟩ := hp
  exact h (fun i => P i.val) ⟨⟨i,hi⟩,he⟩
    (fun i k => hc i.val k.val i.property k.property) ⟨j,hj⟩

def Branch (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  ∃ i : Live d, 1 < ∑ j, subA A d i j

lemma live_out (A : Fin n → Fin n → ℕ) (h : b ≤ d) (i : Live d) :
    out (subA A d) (fun j => b j.val) i = outgoing A i.val b :=
  sumLive (d := d) (fun j => A i.val j * b j) (fun j hj => by
    rw [Nat.eq_zero_of_le_zero ((h j).trans_eq hj),mul_zero])

lemma live_in (A : Fin n → Fin n → ℕ) (h : b ≤ d) (i : Live d) :
    inn (subA A d) (fun j => b j.val) i = incoming A i.val b :=
  sumLive (d := d) (fun j => A j i.val * b j) (fun j hj => by
    rw [Nat.eq_zero_of_le_zero ((h j).trans_eq hj),mul_zero])

lemma adm_iff : Admiss A d ↔ ∀ b, 0 ≤ twist A d b ∧ 0 ≤ twist A b d := by
  refine ⟨adm_tw,fun h i => ?_⟩
  have e := h (simpleVector i)
  rw [incoming_tw,outgoing_tw] at e
  omega

lemma tw_out (A : Fin n → Fin n → ℕ) (b c : Dimensions n) :
    twist A b c = (↑(∑ i, b i * outgoing A i c):ℤ) - ↑(∑ i, b i*c i) := by
  simp [twist,outgoing,Nat.cast_sum,mul_sum,mul_comm,mul_left_comm,mul_assoc]

namespace Alpha
variable (a : Alpha A) {x : Dimensions a.m}

lemma adm : Admiss a.B x ↔ Admiss A (liftW a.v x) := by
  rw [adm_iff,adm_iff]
  exact ⟨fun h b => by simpa only [a.pair,a.back] using h (a.inc b),
    fun h y => by rw [a.pair,a.pair]; exact h _⟩

lemma base_live {j} (hj : 0 < a.inc d j) : ∃ i, a.base i = j :=
  Classical.byContradiction fun hn => hj.ne' (a.off hn _)

lemma base_tight (h : Tight A d) : Tight a.B (a.inc d) := by
  rw [tight_iff] at *
  refine ⟨fun he => h.1 (by simpa [he] using (a.back d).symm),fun P hp hc j hj => ?_⟩
  obtain ⟨i,hi,hm⟩ := hp
  obtain ⟨k,rfl⟩ := a.base_live hi
  obtain ⟨l,rfl⟩ := a.base_live hj
  exact h.2 (P ∘ a.base) ⟨k,by simpa using hi,hm⟩
    (fun r s hr hs h' e => hc _ _ (by simpa using hr) (by simpa using hs) h'
      (by simpa using e)) l (by simpa using hj)

lemma branch_tight (he : liftW a.v x=d) (h : Tight A d) (ha : Admiss A d)
    (hb : Branch A d) : Tight a.B x := by
  rw [tight_live]
  refine ⟨fun e => h.1 (by simpa [e] using he.symm),?_⟩
  let v (t : Live x) (i : Live d) := a.v t.val i.val
  let m (t : Live x) := x t.val
  have le (t : Live x) : a.v t.val ≤ d := (letter_le t.property).trans_eq he
  have mixeq : mix v m univ = fun i => d i.val := by
    ext i
    rw [mix,sumLive (d := x) (fun j => x j*a.v j i.val) (fun j hj => by rw [hj,zero_mul])]
    simpa only [liftW,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun he i.val
  have loc : LocalData (subA A d) v (subA a.B x) := by
    intro s t
    have hh := a.B_eq s.val t.val
    rw [tw_out] at hh
    have eq : (∑ i, v s i * v t i) = ∑ i, a.v s.val i*a.v t.val i :=
      sumLive (d := d) (fun i => a.v s.val i * a.v t.val i) (fun i hi => by
        rw [Nat.eq_zero_of_le_zero ((le s i).trans_eq hi),zero_mul])
    have eq' : (∑ i, v s i * out (subA A d) (v t) i) =
        ∑ i, a.v s.val i*outgoing A i (a.v t.val) := by
      refine Eq.trans (sum_congr rfl fun i _ => congrArg (v s i * ·) (live_out A (le t) i)) ?_
      exact sumLive (d := d) (fun i => a.v s.val i * outgoing A i (a.v t.val)) (fun i hi => by
        rw [Nat.eq_zero_of_le_zero ((le s i).trans_eq hi),zero_mul])
    rw [eq,eq',subA]
    split_ifs with e
    · subst t; rw [if_pos rfl] at hh; omega
    rw [if_neg (mt Subtype.ext e)] at hh; omega
  have pos (t : Live x) : ∃ i, 0 < v t i := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (a.nz t.val)
    have hp := Nat.pos_of_ne_zero hj
    exact ⟨⟨j,hp.trans_le (le t j)⟩,hp⟩
  refine local_strong loc ?_ pos (fun t => t.property) ?_ ?_ ?_ (tight_live.mp h).2 hb
  · intro s
    by_cases hs : s.val ∈ Set.range a.base
    · obtain ⟨i,hi⟩ := hs
      have hp : 0 < d i := lt_of_lt_of_le (by rw [← hi,a.unit]; simp [simpleVector]) (le s i)
      left; refine ⟨⟨i,hp⟩,?_⟩
      ext j; simp [v,← hi,a.unit,simpleVector,Subtype.ext_iff]
    have hh := (a.rest s.val hs).2.1
    exact Or.inr ⟨fun i => (hh i.val).1.trans_eq (live_in A (le s) i).symm,
      fun i => (hh i.val).2.trans_eq (live_out A (le s) i).symm⟩
  · rw [mixeq]; exact fun i => i.property
  · rw [mixeq]; exact fun i => (ha i.val).1.trans_eq (live_in A le_rfl i).symm
  rw [mixeq]; exact fun i => (ha i.val).2.trans_eq (live_out A le_rfl i).symm
end Alpha
end Hall

namespace Hall.Alpha
open Finset Ser Wall
variable (a : Alpha A) {x : Dimensions a.m}

lemma edge {j k} (hne : j ≠ k) (h : 0 < a.B j k) :
    ∃ i l, 0 < a.v j i ∧ 0 < a.v k l ∧ 0 < A i l := by
  have he := a.B_eq j k
  rw [if_neg hne,add_zero,tw_out] at he
  have hp : 0 < ∑ i, a.v j i * outgoing A i (a.v k) := by omega
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨u,v⟩ := And.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi)
  obtain ⟨l,hl,hk⟩ := out_pos.mp (show 0 < out A (a.v k) i from v)
  exact ⟨i,l,u,hk,hl⟩

lemma covers {i} (h : 0 < liftW a.v x i) : ∃ j, 0 < x j ∧ 0 < a.v j i := by
  simp only [liftW,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨j,And.imp Nat.pos_of_ne_zero Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hj)⟩

lemma down (h : Tight a.B x) : Tight A (liftW a.v x) := by
  refine tight_iff.mpr ⟨lift_nz a.nz h.1,?_⟩
  intro P hp hc i hi
  let Q j := ∃ l, 0 < a.v j l ∧ P l
  have le (j) (hj : 0 < x j) := letter_le (u := a.v) hj
  have hh (j) (hj : 0 < x j) (hq : Q j) := (tight_iff.mp (a.tight j)).2 P hq
    (fun l r hl hr => hc l r (hl.trans_le (le j hj l)) (hr.trans_le (le j hj r)))
  obtain ⟨r,hr,he⟩ := hp
  obtain ⟨s,hs,hv⟩ := a.covers hr
  obtain ⟨j,hj,hu⟩ := a.covers hi
  refine hh j hj ((tight_iff.mp h).2 Q ⟨s,hs,r,hv,he⟩ ?_ j hj) i hu
  intro l k hl hk hq he
  by_cases hn : l=k
  · exact hn ▸ hq
  obtain ⟨u,v,hw,hz,ha⟩ := a.edge hn he
  exact ⟨v,hz,hc u v (hw.trans_le (le l hl _)) (hz.trans_le (le k hk _)) (hh l hl hq _ hw) ha⟩

lemma inc_tight : Tight a.B (a.inc d) ↔ Tight A d :=
  ⟨fun h => by simpa using a.down h,a.base_tight⟩
end Hall.Alpha

namespace Hall
open Finset Ser Wall

def ones (d : Dimensions n) : Dimensions n := fun i => if 0 < d i then 1 else 0

lemma uniform_cyc (ht : Tight A d) (hn : ¬Branch A d) (hl : b ≤ d)
    (ha : Admiss A b) {i} (hi : 0 < d i) : b = b i • ones d := by
  have step (j k) (hj : 0 < d j) (hk : 0 < d k) (he : 0 < A j k) : b j ≤ b k := by
    let u : Live d := ⟨j,hj⟩
    let v : Live d := ⟨k,hk⟩
    have hh : (∑ l, subA A d u l) ≤ 1 := le_of_not_gt (fun e => hn ⟨u,e⟩)
    rw [← add_sum_erase _ _ (mem_univ v)] at hh
    have hp : 0 < subA A d u v := he
    have hz : ∑ l ∈ univ.erase v, subA A d u l = 0 := by omega
    refine (ha j).2.trans ?_
    change outgoing A u.val b ≤ _
    rw [← live_out A hl u,out,← add_sum_erase _ _ (mem_univ v)]
    simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hz
    rw [sum_eq_zero (fun l hl => by rw [hz l hl,zero_mul]),add_zero,
      show subA A d u v=1 by omega,one_mul]
  have h (j) (hj : 0 < d j) := (tight_iff.mp ht).2 (fun k => b j ≤ b k) ⟨j,hj,le_rfl⟩
    (fun r s hr hs e he => e.trans (step r s hr hs he))
  funext k
  by_cases hk : 0 < d k
  · simp [ones,hk,le_antisymm (h k hk i hi) (h i hi k hk)]
  simp [ones,hk,Nat.eq_zero_of_not_pos (mt (fun h => h.trans_le (hl k)) hk : ¬0 < b k)]

lemma ones_extra (he : Extra A d) : Extra A (ones d) := by
  have hp (i) : 0 < ones d i ↔ 0 < d i := by simp [ones]; split <;> simp_all
  obtain ⟨j,k,hjk,hj,hk⟩ := he.2.2
  refine ⟨tight_iff.mpr ⟨fun h => ((hp j).mpr hj).ne' (congrFun h j),?_⟩,?_,
    j,k,hjk,(hp j).mpr hj,(hp k).mpr hk⟩
  · simpa only [spread,hp] using (tight_iff.mp he.1).2
  intro i
  by_cases hi : 0 < d i
  · have aux (f : Fin n → ℕ) (h : d i ≤ ∑ l, f l * d l) :
        ones d i ≤ ∑ l, f l * ones d l := by
      obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero (hi.trans_le h).ne'
      obtain ⟨hf,hd⟩ := mul_ne_zero_iff.mp hl
      rw [show ones d i=1 by simp [ones,hi]]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨l,mem_univ _,
        Nat.mul_pos (Nat.pos_of_ne_zero hf) ((hp l).mpr (Nat.pos_of_ne_zero hd))⟩
    exact ⟨aux (fun l => A l i) (he.2.1 i).1,aux (A i) (he.2.1 i).2⟩
  simp [ones,hi]

lemma mult_extra (he : Extra A b) {t : ℕ} (ht : 0 < t) : Extra A (t • b) := by
  have hp (i) : 0 < (t • b) i ↔ 0 < b i := by simp [ht]
  obtain ⟨i,j,hij,hi,hj⟩ := he.2.2
  refine ⟨tight_iff.mpr ⟨fun h => ((hp i).mpr hi).ne' (congrFun h i),?_⟩,?_,
    i,j,hij,(hp i).mpr hi,(hp j).mpr hj⟩
  · simpa only [spread,hp] using (tight_iff.mp he.1).2
  intro k
  simpa [incoming,outgoing,mul_sum,mul_left_comm] using
    And.intro (Nat.mul_le_mul_left t (he.2.1 k).1) (Nat.mul_le_mul_left t (he.2.1 k).2)

namespace Alpha
variable (a : Alpha A) {x : Dimensions a.m}

lemma cyc_node (he : Extra A d) (hn : ¬Branch A d) (hx : liftW a.v x=d)
    (ht : Tight a.B x) {j} (hj : j ∉ Set.range a.base) (hp : 0 < x j) :
    x = mark j (x j) := by
  have hl := (letter_le (u := a.v) hp).trans_eq hx
  have hz (k) (hk : 0 < x k) (hne : k ≠ j) : a.B k j = 0 := by
    have hk' := (letter_le (u := a.v) hk).trans_eq hx
    have hh := a.B_eq k j
    rw [if_neg hne,add_zero,tw_out] at hh
    suffices h : (∑ i, a.v k i * outgoing A i (a.v j)) ≤ ∑ i, a.v k i * a.v j i by omega
    refine sum_le_sum fun i _ => ?_
    by_cases hi : 0 < d i
    · let u : Live d := ⟨i,hi⟩
      have hb : (∑ l, subA A d u l) ≤ 1 := le_of_not_gt (fun e => hn ⟨u,e⟩)
      refine Nat.mul_le_mul_left _ ?_
      change outgoing A u.val (a.v j) ≤ a.v j i
      rw [← live_out A hl u,out]
      have hh' (l : Live d) : a.v j l.val = a.v j i := by
        have hu := congrFun (uniform_cyc he.1 hn hl (a.rest j hj).2.1 hi) l.val
        simpa [ones,l.property] using hu
      simp only [hh',← sum_mul]
      exact (Nat.mul_le_mul_right _ hb).trans_eq (one_mul _)
    simp [Nat.eq_zero_of_le_zero ((hk' i).trans (Nat.eq_zero_of_not_pos hi).le)]
  funext k
  by_cases e : k=j
  · subst k; simp
  rw [mark_off _ e]
  by_contra hx'
  exact (tight_iff.mp ht).2 (fun l => l ≠ j) ⟨k,Nat.pos_of_ne_zero hx',e⟩
    (fun l r hl _ hl' e' eq => e'.ne' (eq.symm ▸ hz l hl hl')) j hp rfl
end Alpha
end Hall

namespace Hall.Alpha
open Finset Ser Wall
open scoped Classical
variable (a : Alpha A) {i : Fin n} {x : Dimensions a.m}

abbrev Aux := {j // j ∉ Set.range a.base}
def extW (d : Dimensions n) : Option a.Aux → Dimensions n
  | none => ones d
  | some j => a.v j.val

lemma ext_good (he : Extra A d) (j) : Extra A (a.extW d j) := by
  cases j with
  | none => exact ones_extra he
  | some j => exact a.rest _ j.property

lemma split_lift (x : Dimensions a.m) :
    liftW a.v x = x ∘ a.base + ∑ j : a.Aux, x j.val • a.v j.val := by
  rw [liftW,← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ Set.range a.base)]
  congr 1
  suffices (∑ i, x (a.base i) • a.v (a.base i)) = x ∘ a.base by
    rw [← this]; symm
    refine sum_bij (fun i _ => ⟨a.base i,⟨i,rfl⟩⟩) (fun _ _ => by simp)
      (fun _ _ _ _ h => a.base.injective (congrArg Subtype.val h)) ?_ (fun _ _ => rfl)
    rintro ⟨j,i,rfl⟩ _; exact ⟨i,mem_univ _,rfl⟩
  ext i; simp [a.unit,Finset.sum_apply,simpleVector,mul_ite]

def expand (d : Dimensions n) (y : Option a.Aux → ℕ) : Dimensions a.m :=
  fun j => if h : j ∉ Set.range a.base then y (some ⟨j,h⟩) else a.inc (y none • ones d) j

lemma expand_on (d : Dimensions n) (y : Option a.Aux → ℕ) :
    a.expand d y ∘ a.base = y none • ones d := by
  funext j; simp [expand,Set.mem_range_self]

lemma expand_off (d : Dimensions n) (y : Option a.Aux → ℕ) (j : a.Aux) :
    a.expand d y j.val = y (some j) := dif_pos j.property

lemma expand_lift (d : Dimensions n) (y : Option a.Aux → ℕ) :
    liftW a.v (a.expand d y) = liftW (a.extW d) y := by
  rw [a.split_lift,a.expand_on,liftW,Fintype.sum_option]
  simp only [a.expand_off,extW]

lemma expand_inj (hi : 0 < d i) : Function.Injective (a.expand d) := by
  intro y z h; funext j
  cases j with
  | none =>
    have he := congrArg (fun x : Dimensions a.m => (x ∘ a.base) i) h
    simpa [expand,ones,hi,Set.mem_range_self] using he
  | some j => rw [← a.expand_off d y j,← a.expand_off d z j,h]

lemma flat_sum {I : Type} [Fintype I] (he : Extra A d) (hn : ¬Branch A d)
    (hi : 0 < d i) {u : I → Dimensions n} (hu : ∀ j, Extra A (u j)) (y : I → ℕ)
    (hl : liftW u y ≤ d) : liftW u y = (liftW u y i) • ones d := by
  rw [liftW,Finset.sum_apply,Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : y j=0
  · simp [hj]
  have le : u j ≤ d := le_trans (show u j ≤ y j • u j from fun k =>
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj))
    ((single_le_sum (f := fun r => y r • u r) (fun _ _ => bot_le) (mem_univ _)).trans hl)
  rw [Pi.smul_apply,smul_eq_mul,mul_smul,← uniform_cyc he.1 hn le (hu j).2.1 hi]

lemma cyclic_bins (he : Extra A d) (hn : ¬Branch A d) (hi : 0 < d i)
    (hb : b ≤ d) (hf : b=b i • ones d) :
    (bins (a.extW d) b).card = (bins a.v b).card := by
  have hz (j) := (a.ext_good he j).1.1
  apply card_bij (fun y _ => a.expand d y)
  · intro y hy; rw [mem_bins a.nz,a.expand_lift]; exact (mem_bins hz).mp hy
  · exact fun _ _ _ _ e => a.expand_inj hi e
  intro x hx
  have ex := (mem_bins a.nz).mp hx
  let y : Option a.Aux → ℕ := fun j => Option.elim j (x (a.base i)) (fun j => x j.val)
  have h : a.expand d y = x := by
    have eq := (a.split_lift x).symm.trans ex
    let u (j : a.Aux) := a.v j.val
    let m (j : a.Aux) := x j.val
    change x ∘ a.base + liftW u m = b at eq
    have hu := flat_sum he hn hi (u := u) (fun j => a.rest _ j.property) m
      ((le_add_self.trans_eq eq).trans hb)
    have hv : x ∘ a.base = x (a.base i) • ones d := by
      apply add_right_cancel (b := liftW u m)
      rw [eq]
      conv => rhs; arg 2; rw [hu]
      rw [← add_smul,show x (a.base i) + liftW u m i=b i from congrFun eq i,hf.symm]
    funext j
    by_cases hj : j ∈ Set.range a.base
    · obtain ⟨k,rfl⟩ := hj
      exact congrFun ((a.expand_on d y).trans hv.symm) k
    exact a.expand_off d y ⟨j,hj⟩
  exact ⟨y,(mem_bins hz).mpr (by rw [← a.expand_lift,h,ex]),h⟩
end Hall.Alpha

namespace Hall
open Finset Ser
variable {I : Type} [Fintype I] {u : I → Dimensions n} {p : ℕ}

def mult (u : I → Dimensions n) (b : Dimensions n) := (univ.filter fun i => u i=b).card

lemma grouped (u : I → Dimensions n) {R : Type} [CommRing R] (F : Dimensions n → R)
    (h : ∀ b, ¬b ≤ d → F b=0) :
    ∑ i, F (u i) = ∑ b ∈ box d, (mult u b:R)*F b := by
  have e (b) : (mult u b:R)*F b = ∑ i, if u i=b then F b else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by by_cases h' : u i ≤ d <;> simp [mem_box,h',h]

lemma zero_bins (hu : ∀ i, u i ≠ 0) : bins u 0 = {0} := by
  ext x
  rw [mem_bins hu,mem_singleton]
  exact ⟨fun e => funext fun i => Nat.eq_zero_of_le_zero (by simpa [size] using counted hu e i),
    by rintro rfl; simp [liftW]⟩

lemma below_off {R : Type} [CommRing R] (f : Dimensions n → R)
    (h : ¬ b ≤ d) (k : ℕ) : below f d ((k+1) • b)=0 :=
  if_neg fun e => h (fun i => (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (e i))

lemma size_nonzero (hd : d ≠ 0) (hp : size d < p) : (size d : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp fun h => hp.not_ge (Nat.le_of_dvd (size_pos hd) h)

lemma mult_zero [Fact p.Prime] (hu : ∀ i, u i ≠ 0) (hp : size d < p)
    (hz : ∀ b ≤ d, b ≠ 0 → ((bins u b).card:ZMod p)=0) :
    ∀ b ≤ d, (mult u b:ZMod p)=0 := by
  classical
  intro b hb
  induction b using (measure (fun b : Dimensions n => size b)).wf.induction with
  | h b ih =>
    by_cases hn : b=0
    · simp [hn,mult,hu]
    let W (_ : I) (_ : ℕ) := (1:ZMod p)
    have hw (i : I) : DLog (W i) (W i) := fun k => by simp [W]
    have hg (x) : cf u W x = ((bins u x).card:ZMod p) := by simp [cf,projectSum,W]
    let F (y : Dimensions n) := (size y:ZMod p) *
      ∑ k ∈ range (size b), below (cf u W) b ((k+1) • y)
    have he : (0:ZMod p) = ∑ i, F (u i) := by
      have e := deriv hu hw b
      rw [hg,hz b hb hn,mul_zero] at e
      simpa only [F,show ∀ i k, W i k = 1 from fun _ _ => rfl,one_mul] using e
    rw [grouped (d := b) u F (by intro y hy; simp only [F,below_off _ hy,sum_const_zero,mul_zero]),
      sum_eq_single_of_mem b (mem_box.mpr le_rfl)] at he
    · have hh : F b = size b := by
        unfold F
        rw [sum_eq_single_of_mem 0 (mem_range.mpr (size_pos hn))]
        · simp [below,hg,zero_bins hu]
        intro k hk hk'
        refine if_neg fun e => ?_
        have h := size_le e
        rw [size_smul] at h
        nlinarith [size_pos hn,Nat.pos_of_ne_zero hk']
      rw [hh] at he
      exact (mul_eq_zero.mp he.symm).resolve_right (size_nonzero hn ((size_le hb).trans_lt hp))
    intro y hy hn'
    have hle := mem_box.mp hy
    rw [ih _ (lt_of_not_ge fun e => hn' (size_strict hle e)) (hle.trans hb),zero_mul]
end Hall

namespace Hall
open Finset Ser Wall
open scoped Classical

lemma tight_mark (A : Fin n → Fin n → ℕ) (j : Fin n) {k : ℕ} (hk : 0 < k) :
    Tight A (mark j k) := by
  refine tight_iff.mpr ⟨fun h => hk.ne' (by simpa using congrFun h j),fun P h _ r hr => ?_⟩
  have e (s) (hs : 0 < mark j k s) : s=j := Classical.byContradiction
    fun he => hs.ne' (mark_off _ he)
  obtain ⟨s,hs,hp⟩ := h
  rwa [e r hr,← e s hs]

namespace Alpha
variable (a : Alpha A) {p : ℕ} [Fact p.Prime]

def hits (d : Dimensions n) := (bins a.v d).filter (Tight a.B)
def fits (d b : Dimensions n) := ∃ k : ℕ, 0 < k ∧ k • b = d

/- On a directed cycle all admissible weights are uniform. A connected lift
either uses only the original vertices or uses exactly one extra label. -/
lemma cyc_count (he : Extra A d) (hn : ¬Branch A d) :
    (a.hits d).card = (univ.filter fun j => fits d (a.extW d j)).card := by
  let S := univ.filter fun j => fits d (a.extW d j)
  have mem (j) : j ∈ S ↔ fits d (a.extW d j) := by simp [S]
  have hn' (j) (hj : j ∈ S) := (mem j).mp hj
  unfold fits at hn'
  choose! k hk heq using hn'
  let f : Option a.Aux → Dimensions a.m
    | none => a.inc d
    | some j => mark j.val (k (some j))
  have hf (j) (hj : j ∈ S) : f j ∈ a.hits d := by
    rw [hits,mem_filter,mem_bins a.nz]
    cases j with
    | none => exact ⟨a.back _,a.base_tight he.1⟩
    | some j => exact ⟨(lift_mark _ _ _).trans (heq _ hj),tight_mark _ _ (hk _ hj)⟩
  have prop (j : a.Aux) (l) (hl : l ∈ S) :
      0 < f l j.val ↔ l=some j := by
    cases l with
    | none => simp [f,a.off j.property]
    | some u =>
      by_cases hu : j=u
      · subst u; simp [f,hk _ hl]
      simp [f,mark_off _ (mt Subtype.ext hu),Ne.symm hu]
  symm
  apply card_bij (fun j _ => f j) hf
  · intro j hj l hl e
    cases j with
    | some u => exact ((prop u l hl).mp (e ▸ (prop u _ hj).mpr rfl)).symm
    | none =>
      cases l with
      | none => rfl
      | some u => have hn := (prop u _ hj).mp (e.symm ▸ (prop u _ hl).mpr rfl); contradiction
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have hh := (mem_bins a.nz).mp hx
  by_cases hb : ∀ j ∉ Set.range a.base, x j = 0
  · obtain ⟨i,_,_,hi,_⟩ := he.2.2
    have e := a.inc_eq hb
    rw [← e,a.back] at hh
    exact ⟨none,(mem _).mpr ⟨d i,hi,(uniform_cyc he.1 hn le_rfl he.2.1 hi).symm⟩,
      (congrArg a.inc hh.symm).trans e⟩
  push Not at hb
  obtain ⟨j,hj,hp⟩ := hb
  let l : a.Aux := ⟨j,hj⟩
  have h := a.cyc_node he hn hh ht hj (Nat.pos_of_ne_zero hp)
  have e : x j • a.v j = d := (lift_mark _ _ _).symm.trans ((congrArg (liftW a.v) h.symm).trans hh)
  have hm : some l ∈ S := (mem _).mpr ⟨x j,Nat.pos_of_ne_zero hp,e⟩
  have eq : k (some l) = x j := by
    have t := congrArg size (show k (some l) • a.v j = x j • a.v j from (heq _ hm).trans e.symm)
    rw [size_smul,size_smul] at t
    exact Nat.eq_of_mul_eq_mul_right (size_pos (a.nz j)) t
  exact ⟨some l,hm,(congrArg (mark j) eq).trans h.symm⟩

lemma hits_zero (hp : size d < p) (he : Extra A d)
    (hz : ∀ b ≤ d, Extra A b → ((bins a.v b).card:ZMod p)=0) :
    ((a.hits d).card:ZMod p)=0 := by
  by_cases hn : Branch A d
  · rw [hits,filter_true_of_mem (fun _ hx =>
      a.branch_tight ((mem_bins a.nz).mp hx) he.1 he.2.1 hn)]
    exact hz _ le_rfl he
  obtain ⟨i,_,_,hi,_⟩ := he.2.2
  have hu (j) := (a.ext_good he j).1.1
  have hh (b) (hb : b ≤ d) (hb' : b ≠ 0) : ((bins (a.extW d) b).card:ZMod p)=0 := by
    rcases (bins (a.extW d) b).eq_empty_or_nonempty with h|⟨y,hy⟩
    · simp [h]
    have ey := (mem_bins hu).mp hy
    have e := flat_sum he hn hi (a.ext_good he) y (ey.le.trans hb)
    rw [ey] at e
    have hn' : b i ≠ 0 := fun h => hb' (e.trans (by rw [h,zero_smul]))
    rw [a.cyclic_bins he hn hi hb e]
    exact hz _ hb (e.symm ▸ mult_extra (ones_extra he) (Nat.pos_of_ne_zero hn'))
  rw [a.cyc_count he hn]
  let F (b : Dimensions n) : ZMod p := if fits d b then 1 else 0
  have hf (b) (hl : ¬b ≤ d) : F b=0 := by
    refine if_neg ?_
    rintro ⟨k,hk,rfl⟩
    exact hl fun j => Nat.le_mul_of_pos_left _ hk
  have e := grouped (a.extW d) F hf
  rw [sum_eq_zero (s := box d) (fun b hb => by rw [mult_zero hu hp hh b (mem_box.mp hb),zero_mul])] at e
  simpa [F,← sum_filter] using e
end Alpha
end Hall

namespace Hall
open Ser Finset
variable {I J : Type} [Fintype I] [Fintype J] {u : I → Dimensions n} {v : J → Dimensions n}
  {p : ℕ} [Fact p.Prime]

lemma sign_rec (hu : ∀ i, u i ≠ 0) (d : Dimensions n) :
    (size d:ZMod p) * signs (ZMod p) u d =
      ∑ b ∈ box d, (mult u b:ZMod p) * ((size b:ZMod p) *
        ∑ k ∈ range (size d), -below (signs (ZMod p) u) d ((k+1) • b)) := by
  have hw : DLog (lin (ZMod p)) (fun _ => -1) := by
    rintro (_|_|k)
    · simp
    · simp [lin]
    have e : ∑ i ∈ range (k+2), lin (ZMod p) (k+2-(i+1)) = 0 := by
      refine Eq.trans ?_ (Eq.trans (sum_range_reflect (lin (ZMod p)) (k+2)) ?_)
      · exact sum_congr rfl fun i _ => congrArg _ (by omega)
      rw [sum_range_succ',sum_range_succ']
      simp [lin]
    simp only [neg_one_mul,sum_neg_distrib,e,neg_zero]
    simp [lin]
  rw [show signs (ZMod p) u = cf u (fun _ => lin (ZMod p)) from funext (signs_cf hu)]
  refine Eq.trans (deriv hu (fun _ => hw) d) ?_
  simp only [neg_one_mul]
  refine grouped u (fun b => (size b:ZMod p) * ∑ k ∈ range (size d), -below (cf u (fun _ => lin (ZMod p))) d ((k+1) • b)) ?_
  exact (fun y hy => by simp only [below_off _ hy,neg_zero,sum_const_zero,mul_zero])

lemma sign_eq (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (hp : size d < p)
    (hm : ∀ b ≤ d, (mult u b:ZMod p)=mult v b) :
    signs (ZMod p) u d = signs (ZMod p) v d := by
  induction d using (measure (fun d : Dimensions n => size d)).wf.induction with
  | h d ih =>
    by_cases hn : d=0
    · simp [hn,signs_cf hu,signs_cf hv,cf,projectSum,zero_bins hu,zero_bins hv,lin]
    apply mul_left_cancel₀ (size_nonzero hn hp)
    rw [sign_rec hu,sign_rec hv]
    refine sum_congr rfl fun b hb => ?_
    rw [hm b (mem_box.mp hb)]
    by_cases he : b=0
    · simp [he,size]
    refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun k hk => ?_))
    unfold below
    split
    next hl =>
      have hne : (k+1) • b ≠ 0 := by
        intro h
        have h' := congrArg size h
        rw [size_smul,show size (0 : Dimensions n)=0 by simp [size]] at h'
        exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos k) (size_pos he)) h'
      have ht := size_sub_lt hl hne
      rw [ih _ ht (ht.trans hp) (fun y hy => hm y (hy.trans tsub_le_self))]
    rfl
end Hall

namespace Hall
open Finset Ser Wall
open scoped Classical

lemma twist_e (A : Fin n → Fin n → ℕ) (b c : Dimensions n) :
    twist A b c = - eulerForm A b c := by rw [twist,eulerForm,neg_sub]
lemma sym_tw (A : Fin n → Fin n → ℕ) (b c : Dimensions n) :
    sym A b c = -(twist A b c + twist A c b) := by
  rw [twist_e,twist_e,sym,symmetrizedEulerForm]; ring

lemma simple_sym (A : Fin n → Fin n → ℕ) (i : Fin n) (d : Dimensions n) :
    sym A (simpleVector i) d = 2*(d i:ℤ) - nearby A i d := by
  rw [sym_tw,incoming_tw,outgoing_tw,nearby,Nat.cast_add]; ring

lemma imag_adm (e : Generator A) : imag e ↔ Admiss A e.val := by
  simp only [imag,Admiss,← neg_nonneg (a := eulerForm _ _ _),← twist_e,
    incoming_tw,outgoing_tw,sub_nonneg,Nat.cast_le]

lemma atom_good (x : Atom A d) : Tight A (atomDim x) ∧ Admiss A (atomDim x) := by
  have hh := (imag_adm x.val).mp x.property.2.1
  refine ⟨?_,hh⟩
  rcases x.val.property with ⟨i,hi,he⟩|h
  · have e := (hh i).1
    simp [he,simpleVector,incoming,mul_ite,hi] at e
  exact tight_path.mpr h.1

def atomOf (ht : Tight A b) (ha : Admiss A b) (hl : b ≤ d)
    (hs : sym A b d = sym A b b) : Atom A d := by
  have h : ∀ i, eulerForm A b (simpleVector i) ≤ 0 ∧ eulerForm A (simpleVector i) b ≤ 0 := by
    intro i
    have e := adm_tw ha (simpleVector i)
    simpa only [twist_e,neg_nonneg] using e
  exact ⟨⟨b,Or.inr ⟨tight_path.mp ht,h⟩⟩,hl,h,hs⟩

namespace Alpha
variable (a : Alpha A)

lemma pair_sym (x y : Dimensions a.m) :
    sym a.B x y = sym A (liftW a.v x) (liftW a.v y) := by rw [sym_tw,a.pair,a.pair,← sym_tw]

lemma simple_pair (i) (x : Dimensions a.m) :
    sym a.B (simpleVector (a.base i)) x = sym A (simpleVector i) (liftW a.v x) := by
  rw [a.pair_sym]
  have h := lift_mark a.v (a.base i) 1
  simpa [mark,a.unit] using congrArg (fun y => sym A y (liftW a.v x)) h

lemma dom (h : dominant A d) {x} (hx : liftW a.v x=d) : dominant a.B x := by
  intro j hj
  by_cases he : j ∈ Set.range a.base
  · obtain ⟨i,rfl⟩ := he
    rw [a.simple_pair,hx]
    exact h i (by simpa using hj)
  exact ((a.B_extra he).ne' hj).elim

lemma atom_base (d : Dimensions n) :
    signs ℤ (atomDim (A := A) (d := d)) d =
    signs ℤ (atomDim (A := a.B) (d := a.inc d)) (a.inc d) := by
  let f (x : Atom A d) : Atom a.B (a.inc d) :=
    atomOf (a.base_tight (atom_good x).1) (a.adm.mpr (by simpa using (atom_good x).2))
      (lift_mono _ x.property.1) (by rw [a.pair_sym,a.pair_sym,a.back,a.back]; exact x.property.2.2)
  have fe (x) : atomDim (f x) = a.inc (atomDim x) := rfl
  have hin : Function.Injective f := by
    intro x y e
    have he := congrArg atomDim e
    rw [fe,fe] at he
    exact Subtype.ext (Subtype.ext (by simpa [atomDim] using congrArg (liftW a.v) he))
  have hs : Function.Surjective f := by
    intro y
    have hy := a.inc_sub y.property.1
    have hl : a.inc (liftW a.v (atomDim y)) = atomDim y :=
      (congrArg a.inc ((congrArg (liftW a.v) hy.symm).trans (a.back _))).trans hy
    have h := y.property.2.2
    rw [a.pair_sym,a.pair_sym,a.back] at h
    exact ⟨atomOf (a.down (atom_good y).1) (a.adm.mp (atom_good y).2)
      ((lift_mono a.v y.property.1).trans_eq (a.back d)) h,Subtype.ext (Subtype.ext hl)⟩
  rw [← signs_map ℤ (u := a.inc ∘ atomDim) (v := atomDim (A := a.B) (d := a.inc d))
    ⟨f,hin⟩ fe (fun j _ => hs j)]
  unfold signs fiber
  let L : Dimensions n →+ Dimensions a.m := ⟨⟨a.inc,lift_zero _⟩,lift_add _⟩
  have h : Function.Injective L := Function.LeftInverse.injective (g := liftW a.v) a.back
  simp only [Function.comp_apply,show a.inc = L from rfl,← map_sum,h.eq_iff]
end Alpha
end Hall

namespace Hall
open Finset Ser Wall
open scoped Classical
def leaf (A : Fin n → Fin n → ℕ) (d b : Dimensions n) :=
  Tight A b ∧ Admiss A b ∧ sym A b d = sym A b b ∧ ¬Many b

abbrev Leaves (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  {b : Dimensions n // b ∈ (box d).filter (leaf A d)}

def twig (x : Leaves A d) := x.val

lemma twig_ok (x : Leaves A d) : twig x ≤ d ∧ leaf A d (twig x) := by
  simpa only [mem_filter,mem_box,twig] using x.property

lemma mult_inj {I : Type} [Fintype I] {u : I → Dimensions n} (hu : Function.Injective u)
    (b : Dimensions n) : mult u b = if b ∈ Set.range u then 1 else 0 := by
  unfold mult
  split
  next h =>
    obtain ⟨i,rfl⟩ := h
    exact card_eq_one.mpr ⟨i,by ext; simp [hu.eq_iff]⟩
  next h =>
    have he (i) : u i ≠ b := fun e => h ⟨i,e⟩
    simp [he]

lemma twig_mult (A : Fin n → Fin n → ℕ) (hl : b ≤ d) :
    mult (twig (A := A) (d := d)) b = if leaf A d b then 1 else 0 := by
  rw [mult_inj (show Function.Injective (twig (A := A) (d := d)) from fun _ _ => Subtype.ext)]
  have h : b ∈ Set.range (twig (A := A) (d := d)) ↔ leaf A d b :=
    ⟨by rintro ⟨x,rfl⟩; exact (twig_ok x).2,fun e =>
      ⟨⟨b,mem_filter.mpr ⟨mem_box.mpr hl,e⟩⟩,rfl⟩⟩
  simp only [h]

namespace Alpha
variable (a : Alpha A)

abbrev Bundle (d : Dimensions n) :=
  {x : Dimensions a.m // liftW a.v x ≤ d ∧ Tight a.B x ∧ Admiss a.B x ∧
    sym A (liftW a.v x) d = sym A (liftW a.v x) (liftW a.v x)}

instance bundles (d : Dimensions n) : Fintype (a.Bundle d) :=
  Fintype.ofInjective (fun x => (⟨x.val,show ∀ j, x.val j ≤ size d from fun j =>
    (counted a.nz rfl j).trans (size_le x.property.1)⟩ :
      Set.Iic (fun _ : Fin a.m => size d)))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Set.Iic (fun _ : Fin a.m => size d) => z.val) h))

def load (x : a.Bundle d) := liftW a.v x.val

lemma bundle_sign {m : Dimensions a.m} (hm : liftW a.v m=d) :
    signs ℤ (atomDim (A := a.B) (d := m)) m =
    signs ℤ (fun x : a.Bundle d => x.val) m := by
  let f (x : Atom a.B m) : a.Bundle d :=
    ⟨atomDim x,(lift_mono a.v x.property.1).trans_eq hm,(atom_good x).1,(atom_good x).2,by
      rw [← hm,← a.pair_sym,← a.pair_sym]; exact x.property.2.2⟩
  apply signs_map ℤ (u := atomDim (A := a.B) (d := m)) (v := fun y : a.Bundle d => y.val) (⟨f,fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : a.Bundle d => z.val) e))⟩)
    (fun _ => rfl)
  intro y hy
  exact ⟨atomOf y.property.2.1 y.property.2.2.1 hy (by rw [a.pair_sym,a.pair_sym,hm]; exact y.property.2.2.2),rfl⟩

lemma project_sign (d : Dimensions n) :
    projectSum a.v (fun m => signs ℤ (atomDim (A := a.B) (d := m)) m) d =
    signs ℤ (a.load (d := d)) d := by
  let f (X : Finset (a.Bundle d)) := ∑ x ∈ X, x.val
  have he (X : Finset (a.Bundle d)) : liftW a.v (f X) = ∑ x ∈ X, a.load x := by
    let L : Dimensions a.m →+ Dimensions n := ⟨⟨liftW a.v,lift_zero _⟩,lift_add _⟩
    exact map_sum L (fun x : a.Bundle d => x.val) X
  let T := fiber (a.load (d := d)) d
  have hf (X) (hx : X ∈ T) : f X ∈ bins a.v d :=
    (mem_bins a.nz).mpr ((he X).trans (mem_filter.mp hx).2)
  conv => rhs; unfold signs; rw [← sum_fiberwise_of_maps_to hf]
  rw [projectSum]
  refine sum_congr rfl fun m hm => ?_
  have h := (mem_bins a.nz).mp hm
  rw [a.bundle_sign h,signs]
  congr 1
  ext X
  simp only [mem_filter,T,fiber,mem_univ,true_and,← he]
  exact ⟨fun e => ⟨(congrArg (liftW a.v) e).trans h,e⟩,And.right⟩

lemma hits_one (hh : ¬Many b) (ht : Tight A b) : (a.hits b).card=1 := by
  rw [hits]
  apply card_eq_one.mpr
  refine ⟨a.inc b,?_⟩
  ext x; rw [mem_filter,mem_bins a.nz,mem_singleton]
  constructor
  · rintro ⟨hx,_⟩
    have e := a.inc_eq (x := x) (by
      intro j hj; by_contra hn
      have hl := (letter_le (u := a.v) (Nat.pos_of_ne_zero hn)).trans_eq hx
      obtain ⟨u,v,hu,hv,hw⟩ := (a.rest j hj).2.2
      exact hh ⟨u,v,hu,hv.trans_le (hl _),hw.trans_le (hl _)⟩)
    rw [← e,a.back] at hx
    rw [← hx,e]
  rintro rfl
  exact ⟨a.back _,a.base_tight ht⟩

lemma projected {p : ℕ} [Fact p.Prime] (hp : size d < p)
    (hz : ∀ b ≤ d, Extra A b → ((bins a.v b).card:ZMod p)=0) :
    signs (ZMod p) (a.load (d := d)) d = signs (ZMod p) (twig (A := A) (d := d)) d := by
  apply sign_eq (u := a.load (d := d)) (v := twig (A := A) (d := d)) (fun x => lift_nz a.nz x.property.2.1.1) (fun j => (twig_ok j).2.1.1) hp
  intro b hb
  rw [twig_mult A hb]
  by_cases hg : Tight A b ∧ Admiss A b ∧ sym A b d = sym A b b
  · have he : mult (a.load (d := d)) b = (a.hits b).card := by
      unfold mult
      refine card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ => Subtype.ext) ?_
      · intro x hx
        exact mem_filter.mpr ⟨(mem_bins a.nz).mpr (mem_filter.mp hx).2,x.property.2.1⟩
      intro x hx
      obtain ⟨hm,ht⟩ := mem_filter.mp hx
      have e := (mem_bins a.nz).mp hm
      exact ⟨⟨x,by rw [e]; exact hb,ht,a.adm.mpr (e.symm ▸ hg.2.1),by rw [e]; exact hg.2.2⟩,
        mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    rw [he]
    by_cases hm : Many b
    · rw [a.hits_zero ((size_le hb).trans_lt hp) ⟨hg.1,hg.2.1,hm⟩
        (fun y hy => hz y (hy.trans hb))]; simp [leaf,hm]
    rw [a.hits_one hm hg.1,if_pos (show leaf A d b from ⟨hg.1,hg.2.1,hg.2.2,hm⟩)]
  have ne (x : a.Bundle d) : a.load x ≠ b := by
    rintro rfl
    exact hg ⟨a.down x.property.2.1,a.adm.mp x.property.2.2.1,x.property.2.2.2⟩
  have he : ¬leaf A d b := fun e => hg ⟨e.1,e.2.1,e.2.2.1⟩
  simp [mult,ne,he]
end Alpha
end Hall

namespace Hall
open Wall Ser Finset

def den (A : Fin n → Fin n → ℕ) := (Classical.choice (basis_exists A)).denZ

lemma den_ch (h : dominant A d) :
    den A d = signs ℤ (atomDim (A := A) (d := d)) d :=
  WB.denZ_ch _ h

lemma den_shift {i : Fin n} (hi : A i i=0) {k : ℕ} (he : sym A (simpleVector i) d=k+1) :
    den A d = if k ≤ d i then -den A (d-mark i k) else 0 := by
  let C := Classical.choice (basis_exists A)
  let e : Generator A := ⟨simpleVector i,Or.inl ⟨i,hi,rfl⟩⟩
  let w := reflect e (iz d) + iz e.val
  have h (j) : w j = d j - if j=i then (k:ℤ) else 0 := by
    change (iz d j - ht e (iz d) * iz e.val j) + iz e.val j = _
    rw [ht_dim,show e.val = simpleVector i from rfl,he]
    by_cases hj : j=i <;> simp [iz,simpleVector,hj] <;> omega
  have hh : (den A d:ℂ) = -detCf C.zd w := by
    change (C.denZ d:ℂ) = _
    rw [C.cast_denZ,← C.detCf_dim]
    exact C.skew e ⟨i,hi,rfl⟩ _
  apply Int.cast_injective (α := ℂ)
  rw [hh]
  split
  next hk =>
    have hw : w=iz (d-mark i k) := by
      ext j; rw [h]; by_cases hj : j=i
      · subst j; simp [iz, Nat.cast_sub hk]
      simp [iz,hj]
    rw [hw,C.detCf_dim,Int.cast_neg]
    exact congrArg Neg.neg (C.cast_denZ _).symm
  next hk => rw [C.det_neg w i (by rw [h i,if_pos rfl]; omega),neg_zero,Int.cast_zero]

lemma den_wall {i : Fin n} (hi : A i i=0) (he : sym A (simpleVector i) d=1) :
    den A d=0 := by
  have h := den_shift (d := d) (k := 0) hi (by simpa)
  simp only [zero_le,if_true,mark_zero,tsub_zero] at h
  omega

lemma not_dom (h : ¬dominant A d) : ∃ i, A i i=0 ∧ 0 < sym A (simpleVector i) d := by
  unfold dominant at h
  push Not at h
  exact h

namespace Alpha
variable (a : Alpha A)
def PD := projectSum a.v (den a.B)

lemma den_base (d : Dimensions n) : den a.B (a.inc d) = den A d := by
  by_cases hd : dominant A d
  · rw [den_ch (a.dom hd (a.back d)),den_ch hd,a.atom_base]
  obtain ⟨i,hi,hp⟩ := not_dom hd
  obtain ⟨k,hk⟩ : ∃ k : ℕ, sym A (simpleVector i) d=k+1 :=
    ⟨(sym A (simpleVector i) d).toNat-1,by omega⟩
  have hb : a.B (a.base i) (a.base i)=0 := by simpa using hi
  have he := (a.simple_pair i (a.inc d)).trans (by rw [a.back,hk] : _ = (k:ℤ)+1)
  by_cases hz : k=0
  · subst k; rw [den_wall hb (by simpa using he),den_wall hi (by simpa using hk)]
  rw [den_shift hb he,den_shift hi hk,a.on]
  split
  next h =>
    have hl : mark i k ≤ d := by
      intro j; by_cases e : j=i
      · subst j; simpa using h
      simp [e]
    have eq : a.inc (d-mark i k) = a.inc d-mark (a.base i) k := by
      rw [inc,lift_sub _ hl,lift_mark]; rfl
    rw [← eq,den_base (d-mark i k)]
  rfl
termination_by size d
decreasing_by exact size_sub_lt hl (fun h => hz (by simpa using congrFun h i))

lemma pd_shift {i : Fin n} (hi : A i i=0) {k : ℕ} (he : sym A (simpleVector i) d=k+1) :
    a.PD d = if k ≤ d i then -a.PD (d-mark i k) else 0 := by
  have hb : a.B (a.base i) (a.base i)=0 := by simpa using hi
  have h (x) (hx : x ∈ bins a.v d) := den_shift (i := a.base i) (A := a.B) (d := x) (k := k)
    hb (by rw [a.simple_pair,(mem_bins a.nz).mp hx,he])
  unfold PD projectSum
  rw [sum_congr rfl h,← sum_filter]
  have hm (x) (hx : x ∈ bins a.v d) (hl : k ≤ x (a.base i)) :
      mark (a.base i) k ≤ x := by
    intro j; by_cases hj : j=a.base i
    · subst j; simpa using hl
    simp [hj]
  have hit : liftW a.v (mark (a.base i) k) = mark i k := by rw [lift_mark,a.unit]; rfl
  split
  next hk =>
    have hl : mark i k ≤ d := by
      intro j; by_cases hj : j=i
      · subst j; simpa using hk
      simp [hj]
    rw [sum_neg_distrib]
    apply congrArg Neg.neg
    refine sum_bij' (fun x _ => x-mark (a.base i) k) (fun y _ => y+mark (a.base i) k) ?_ ?_
      (fun x hx => tsub_add_cancel_of_le (hm x (mem_filter.mp hx).1 (mem_filter.mp hx).2))
      (fun _ _ => add_tsub_cancel_right _ _) (fun _ _ => rfl)
    · intro x hx
      obtain ⟨hx,hk'⟩ := mem_filter.mp hx
      rw [mem_bins a.nz,lift_sub _ (hm _ hx hk'),(mem_bins a.nz).mp hx,hit]
    intro y hy
    rw [mem_filter,mem_bins a.nz,lift_add,hit,(mem_bins a.nz).mp hy,tsub_add_cancel_of_le hl]
    simp
  next hk =>
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    have hh := lift_mono a.v (hm x hx hl)
    rw [hit,(mem_bins a.nz).mp hx] at hh
    exact (hk (by simpa using hh i)).elim
end Alpha
end Hall

namespace Hall
open Ser Finset Wall
open scoped Classical
variable {i : Fin n} {t k : ℕ} {p : ℕ} [Fact p.Prime]

lemma near_sum (A : Fin n → Fin n → ℕ) (i : Fin n) (b : Dimensions n) :
    nearby A i b = ∑ j, (A i j + A j i)*b j := by simp [nearby,outgoing,incoming,add_mul,sum_add_distrib]

lemma near_le (A : Fin n → Fin n → ℕ) (i : Fin n) (h : b ≤ d) :
    nearby A i b ≤ nearby A i d := by
  rw [near_sum,near_sum]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j)

lemma near_plus (A : Fin n → Fin n → ℕ) (i : Fin n) (b : Dimensions n) (k : ℕ) :
    nearby A i (b+mark i k) = nearby A i b + 2*A i i*k := by
  simp [near_sum,mark,simpleVector,mul_add,mul_ite,sum_add_distrib,two_mul]

lemma decomp_at (d : Dimensions n) (i) : strip i d + mark i (d i)=d := by
  ext j; by_cases h : j=i
  · subst j; simp [strip]
  simp [strip,h]

lemma axis_iff (hk : 0 < k) (hl : k ≤ d i) : leaf A d (mark i k) ↔
    0 < A i i ∧ nearby A i (strip i d)=0 ∧ (A i i=1 ∨ k=d i) := by
  have hn := near_plus A i (strip i d) (d i)
  rw [decomp_at] at hn
  have e (y : Dimensions n) :
      sym A (mark i k) y = k*(2*(y i:ℤ)-nearby A i y) := by
    rw [sym_tw,mark_left,mark_right,nearby,Nat.cast_add]; ring
  have en : nearby A i (mark i k) = 2*A i i*k := by
    simpa [nearby,outgoing,incoming] using near_plus A i 0 k
  have hs : sym A (mark i k) d = sym A (mark i k) (mark i k) ↔
      (nearby A i (strip i d):ℤ) + 2*((A i i:ℤ)-1)*(d i-k:ℤ)=0 := by
    rw [e,e,mark_self,en,hn,mul_right_inj' (by positivity : (k:ℤ) ≠ 0)]
    push_cast; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨_,ha,h,_⟩
    have g : 0 < A i i := by
      by_contra! hz
      have := (ha i).1
      simp [incoming,mark,simpleVector,mul_ite,Nat.eq_zero_of_le_zero hz] at this
      omega
    have hu := hs.mp h
    have h1 : 0 ≤ (A i i:ℤ)-1 := by omega
    have h2 : 0 ≤ (d i:ℤ)-k := by omega
    have h3 := mul_nonneg (mul_nonneg (by decide : (0:ℤ)≤2) h1) h2
    have h4 : 2*((A i i:ℤ)-1)*(d i-k:ℤ)=0 := by omega
    simp only [mul_eq_zero] at h4
    omega
  rintro ⟨g,hz,he⟩
  refine ⟨tight_mark A i hk,?_,hs.mpr ?_,?_⟩
  · intro j
    by_cases h : j=i
    · subst j
      simp [incoming,outgoing,mark,simpleVector,mul_ite,Nat.le_mul_of_pos_left k g]
    simp [h]
  · rcases he with h|h <;> simp [h,hz]
  intro hm
  obtain ⟨j,hj,hp⟩ := many_other (i := i) hm
  simp [hj] at hp

lemma leaf_mark (h : leaf A d b) {i} (hi : 0 < b i) : b=mark i (b i) := by
  ext j; by_cases e : j=i
  · subst j; simp
  rw [mark_off _ e]
  exact Nat.eq_zero_of_not_pos fun hj => h.2.2.2 ⟨j,i,e,hj,hi⟩

lemma sub_strip (h : b ≤ d) (hi : b i=0) : b ≤ strip i d := by
  intro j; by_cases hj : j=i
  · subst j; simp [hi]
  simpa [strip,hj] using h j

lemma strip_le (i : Fin n) (d : Dimensions n) : strip i d ≤ d :=
  le_self_add.trans_eq (decomp_at d i)

lemma drop_leaf (hz : nearby A i (strip i d)=0) (hl : b ≤ d) (hi : b i=0) :
    leaf A d b ↔ leaf A (strip i d) b := by
  have he : nearby A i b=0 := Nat.eq_zero_of_le_zero ((near_le _ _ (sub_strip hl hi)).trans_eq hz)
  have h : sym A b d = sym A b (strip i d) := by
    have h1 : sym A b (mark i (d i))=0 := by
      rw [sym_tw,mark_left,mark_right,hi]
      rw [nearby,Nat.add_eq_zero_iff] at he
      simp [he]
    calc
      sym A b d = sym A b (strip i d + mark i (d i)) := by rw [decomp_at]
      _ = _ := by rw [sym_tw,twist_left,twist_right]; rw [sym_tw] at h1 ⊢; omega
  simp only [leaf,h]

lemma sign_product {I J : Type} [Fintype I] [Fintype J] (u : I → Dimensions n)
    (v : J → Dimensions n) (hu : ∀ j, u j i=0)
    (hv : ∀ j k, k ≠ i → v j k=0) (d : Dimensions n) :
    signs (ZMod p) (Sum.elim u v) d = signs (ZMod p) u (strip i d) *
      signs (ZMod p) v (mark i (d i)) := by
  unfold signs
  rw [sum_mul_sum,← sum_product']
  symm
  refine sum_bij' (fun t _ => t.1.disjSum t.2) (fun x _ => (x.toLeft,x.toRight)) ?_ ?_
    (by simp) (fun _ _ => toLeft_disjSum_toRight) (fun _ _ => by rw [card_disjSum,pow_add])
  · rintro ⟨s,t⟩ h
    simp only [mem_product,mem_filter,fiber,mem_univ,true_and] at *
    simp only [fiber,mem_filter,mem_univ,true_and,sum_disjSum,Sum.elim_inl,Sum.elim_inr,h.1,h.2,decomp_at]
  intro X h
  have e := (mem_filter.mp h).2
  conv at e => lhs; arg 1; rw [← toLeft_disjSum_toRight (u := X)]
  simp only [sum_disjSum,Sum.elim_inl,Sum.elim_inr] at e
  have he : (∑ j ∈ X.toLeft, u j) = strip i d := by
    ext k; by_cases hk : k=i
    · subst k; simp [Finset.sum_apply,hu,strip]
    simpa [strip,hk,Finset.sum_apply,fun j => hv j k hk] using congrFun e k
  rw [he] at e
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,
    mem_filter.mpr ⟨mem_univ _,add_left_cancel (e.trans (decomp_at d i).symm)⟩⟩
end Hall

namespace Hall
open Ser Finset Wall
open scoped Classical

def leaves (p : ℕ) (A : Fin n → Fin n → ℕ) (d : Dimensions n) :=
  signs (ZMod p) (twig (A := A) (d := d)) d

variable {i : Fin n} {p : ℕ} [Fact p.Prime]

lemma leaf_split {J : Type} [Fintype J] (w : J → ℕ) (hw : ∀ j, 0 < w j)
    (hin : Function.Injective w) (hp : size d < p)
    (hg : 0 < A i i) (hz : nearby A i (strip i d)=0)
    (hr : ∀ k, 0 < k → k ≤ d i → (k ∈ Set.range w ↔ A i i=1 ∨ k=d i)) :
    leaves p A d = leaves p A (strip i d) * signs (ZMod p) (mark i ∘ w) (mark i (d i)) := by
  let u := twig (A := A) (d := strip i d)
  let v := mark i ∘ w
  have hu (x) : u x i=0 :=
    Nat.eq_zero_of_le_zero (((twig_ok x).1 i).trans_eq (by simp [strip]))
  have hv (j) : 0 < v j i := by simpa [v] using hw j
  have hh : Function.Injective (Sum.elim u v) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((hv y).ne' ((congrFun h i).symm.trans (hu x))).elim
    · exact ((hv x).ne' ((congrFun h i).trans (hu y))).elim
    exact congrArg Sum.inr (hin (by simpa [v] using (congrFun (show v x=v y from h) i)))
  unfold leaves
  rw [← sign_product u v hu (fun j k hk => mark_off _ hk)]
  refine sign_eq (fun x => (twig_ok x).2.1.1) ?_ hp ?_
  · rintro (x|j)
    · exact (twig_ok x).2.1.1
    exact fun e => (hv j).ne' (congrFun e i)
  intro b hb
  rw [twig_mult _ hb,mult_inj hh]
  have h : leaf A d b ↔ b ∈ Set.range (Sum.elim u v) := by
    constructor
    · intro h
      by_cases hi : b i=0
      · exact ⟨.inl ⟨b,mem_filter.mpr ⟨mem_box.mpr (sub_strip hb hi),(drop_leaf hz hb hi).mp h⟩⟩,rfl⟩
      have eq := leaf_mark h (Nat.pos_of_ne_zero hi)
      have he := (axis_iff (Nat.pos_of_ne_zero hi) (hb i)).mp
        (show leaf A d (mark i (b i)) from eq ▸ h)
      obtain ⟨j,hj⟩ := (hr _ (Nat.pos_of_ne_zero hi) (hb i)).mpr he.2.2
      exact ⟨.inr j,(congrArg (mark i) hj).trans eq.symm⟩
    rintro ⟨x,rfl⟩
    cases x with
    | inl x => exact (drop_leaf hz hb (hu x)).mpr (twig_ok x).2
    | inr j =>
      have hl : w j ≤ d i := by simpa [v] using hb i
      exact (axis_iff (hw j) hl).mpr ⟨hg,hz,(hr _ (hw j) hl).mp ⟨j,rfl⟩⟩
  simp only [h]

lemma leaf_vanish (hd : d ≠ 0) (h : ∀ i, 0 < d i → nearby A i (strip i d) ≠ 0) :
    leaves p A d=0 := by
  have e : IsEmpty (Leaves A d) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨hl,he⟩ := twig_ok x
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he.1.1
    have hp := Nat.pos_of_ne_zero hi
    have hh := leaf_mark he hp
    exact h i (hp.trans_le (hl i)) ((axis_iff hp (hl i)).mp
      (show leaf A d (mark i (twig x i)) from hh ▸ he)).2.1
  unfold leaves signs
  exact sum_eq_zero fun X hx =>
    (hd ((mem_filter.mp hx).2.symm.trans (by rw [Subsingleton.elim X ∅,sum_empty]))).elim
end Hall

namespace Hall
open Wall Jordan Finset Ser
variable {p g t : ℕ} [Fact p.Prime] {N : ℕ → ℚ} {i : Fin n}

lemma N_good (h : LoopRec p g N) (hg : 0 < g) (t : ℕ) : ∃ u, Res p (N t) u := by
  simpa [offset,hg.ne'] using loop_normalize h t

lemma N_one (h : LoopRec p 1 N) (t : ℕ) : Res p (N t) (lin (ZMod p) t) := by
  cases t with
  | zero => rw [h.1]; simpa [lin] using (Res.one (p := p))
  | succ k =>
    have e := W_step (Fact.out : p.Prime).one_lt h k
    obtain ⟨a,ha⟩ := N_good h one_pos (k+1)
    have hs : Res p (((p:ℚ)^(k+1)-1)*N (k+1)) (-a) := by
      simpa using (((Res.prime.pow (k+1)).sub Res.one).mul ha)
    rw [e] at hs
    cases k with
    | zero =>
      rw [pow_zero,one_mul,h.1] at hs
      have he := hs.unique Res.one
      simpa [lin,neg_eq_iff_eq_neg.mp he] using ha
    | succ k =>
      obtain ⟨_,hu⟩ := N_good h one_pos (k+1)
      have he := hs.unique ((Res.prime.pow (k+1)).mul hu)
      simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,neg_eq_zero] at he
      simpa [lin,he] using ha

lemma N_many (h : LoopRec p g N) (hg : 1 < g) (ht : 0 < t) : Res p (N t) (-1) := by
  rw [h.2.2 (by omega) _ ht]
  have he (k) (hk : k ∈ range t) :
      Res p ((p:ℚ)^((g-1)*k*(t-k)) * N k * wt p 1 (t-k)) (if k=0 then 1 else 0) := by
    split
    next e => simpa [e,h.1] using (wt_res (p := p) one_pos t)
    next e =>
      obtain ⟨_,hu⟩ := N_good h (by omega) k
      have hpos : 0 < (g-1)*k*(t-k) := by have := mem_range.mp hk; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      simpa [zero_pow hpos.ne'] using
        (((Res.prime.pow ((g-1)*k*(t-k))).mul hu).mul (wt_res one_pos (t-k)))
  simpa [ht] using Res.zero.sub (Res.sum (g := fun k => if k=0 then 1 else 0) he)

def lens (i : Fin n) (l : Fin D) := mark i (l.val+1)

lemma lens_lift (i : Fin n) (x : Fin D → ℕ) :
    liftW (lens i) x = mark i (plen x) := by
  simp only [lens,liftW,mark,plen,sum_smul,smul_smul,mul_comm]

lemma cursor_one (h : LoopRec p 1 N) (i : Fin n) (D t : ℕ) :
    Res p (cursor p 1 N (0 : Fin D → ℕ) t)
      (signs (ZMod p) (lens (D := D) i) (mark i t)) := by
  have hn (l : Fin D) : lens i l ≠ 0 := by
    intro e; simpa [lens] using congrFun e i
  rw [signs_cf hn,cf,projectSum]
  have eq : (∑ x ∈ bins (lens (D := D) i) (mark i t), ∏ l, lin (ZMod p) (x l)) =
      ∑ x : Partn D t, ∏ l, lin (ZMod p) (x.val l) := by
    symm
    refine sum_bij (fun x _ => x.val) (fun x _ => (mem_bins hn).mpr
      (by rw [lens_lift,x.property])) (fun _ _ _ _ => Subtype.ext) ?_ (fun _ _ => rfl)
    intro x hx
    rw [mem_bins hn,lens_lift] at hx
    exact ⟨⟨x,by simpa using congrFun hx i⟩,mem_univ _,rfl⟩
  rw [eq,cursor]
  apply Res.sum
  intro x _
  simp only [hdim,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,pow_zero,Nat.cast_one,
    sub_self,zpow_zero,one_mul]
  exact Res.prod (fun l _ => N_one h _)

lemma extra_pos (x : Fin D → ℕ) (l : Fin D) (hl : 0 < l.val) (hp : 0 < x l) :
    0 < extra x x := by
  have h (i : Fin D) : x i*x i*(i.val+1) ≤ ∑ j, x i*x j*min (i.val+1) (j.val+1) := by
    simpa using single_le_sum (f := fun j : Fin D => x i*x j*min (i.val+1) (j.val+1))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [extra,sub_pos,Nat.cast_lt,diagDim,hdim]
  exact sum_lt_sum (fun j _ => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (h j))
    ⟨l,mem_univ _,(lt_mul_of_one_lt_right (Nat.mul_pos hp hp) (by omega)).trans_le (h l)⟩

lemma cursor_many (h : LoopRec p g N) (hg : 1 < g) (ht : 0 < t) (hd : 0 < D) :
    Res p (cursor p g N (0 : Fin D → ℕ) t) (-1) := by
  let z : Fin D := ⟨0,hd⟩
  let y : Fin D → ℕ := fun i => if i=z then t else 0
  have hy : plen y=t := by simp [plen,y,mul_ite,z]
  let a : Partn D t := ⟨y,hy⟩
  have hr (x : Partn D t) (_ : x ∈ univ) :
      Res p ((p:ℚ)^hdim x.val 0 * ((p:ℚ)^(((g:ℤ)-1)*extra x.val x.val) *
        ∏ l, N (x.val l))) (if x=a then -1 else 0) := by
    simp only [hdim,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,pow_zero,one_mul]
    split
    next e =>
      subst x
      have he : extra y y = 0 := by simp [extra,hdim,diagDim,y,ite_mul,mul_ite,z]
      have hp : ∏ l, N (y l) = N t := by
        rw [prod_eq_single_of_mem z (mem_univ _)]
        · simp [y]
        exact fun l _ hl => by simp [y,hl,h.1]
      change Res p ((p:ℚ)^(((g:ℤ)-1)*extra y y) * ∏ l, N (y l)) _
      rw [he,mul_zero,zpow_zero,one_mul,hp]
      exact N_many h hg ht
    next e =>
      obtain ⟨l,hl,hp⟩ : ∃ l, l ≠ z ∧ 0 < x.val l := by
        by_contra! hn
        have he := x.property
        rw [plen,sum_eq_single_of_mem z (mem_univ _)] at he
        · apply e; apply Subtype.ext; change x.val=y; ext l; by_cases hl : l=z
          · subst l; simpa [y,z] using he
          simp [y,hl,Nat.eq_zero_of_le_zero (hn l hl)]
        exact fun l _ hl => by simp [Nat.eq_zero_of_le_zero (hn l hl)]
      have he := extra_pos x.val l (Nat.pos_of_ne_zero fun e' => hl (Fin.ext e')) hp
      choose u hu using fun l => N_good h (by omega) (x.val l)
      simpa only [zero_mul] using (Res.posPower (p := p)
        (mul_pos (by omega : 0 < (g:ℤ)-1) he)).mul (Res.prod (S := univ) (g := u) (fun l _ => hu l))
  simpa [cursor] using Res.sum (g := fun x => if x=a then (-1:ZMod p) else 0) hr
end Hall

namespace Hall
open Finset Ser Wall
open scoped Classical
variable {i : Fin n} {p : ℕ} [Fact p.Prime] {N : Fin n → ℕ → ℚ}

lemma dom_bound (h : dominant A d) (i : Fin n) : 2*d i ≤ nearby A i d := by
  by_cases he : A i i=0
  · have hh := h i he
    rw [simple_sym] at hh
    omega
  have hn := near_plus A i (strip i d) (d i)
  rw [decomp_at] at hn
  exact (Nat.mul_le_mul_right (d i) (show 2 ≤ 2*A i i by omega)).trans (le_add_self.trans_eq hn.symm)

lemma link_zero (h : nearby A i (strip i d)=0) {j} (hj : j ≠ i) (hp : 0 < d j) :
    A i j + A j i=0 := by
  rw [near_sum,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  exact (mul_eq_zero.mp (h j (mem_univ j))).resolve_right (by simp [strip,hj,hp.ne'])

lemma drop_dom (h : dominant A d) (hz : nearby A i (strip i d)=0) :
    dominant A (strip i d) := by
  intro j hj
  rw [simple_sym]
  by_cases he : strip i d j=0
  · rw [he]; omega
  have hn : j ≠ i := fun e => he (by simp [strip,e])
  have hv : strip i d j = d j := by simp [strip,hn]
  have hh := link_zero hz hn (Nat.pos_of_ne_zero (by rwa [← hv]))
  have ha : nearby A j (strip i d) = nearby A j d := by
    rw [near_sum,near_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k=i
    · rw [hk,add_comm (A j i),hh,zero_mul,zero_mul]
    simp [strip,hk]
  rw [hv,ha,← simple_sym]
  exact h j hj

lemma island_opc (h : ∀ j, LoopRec p (A j j) (N j)) (hz : nearby A i (strip i d)=0) :
    opc p A N d = opc p A N (strip i d) *
      cursor p (A i i) (N i) (0 : Fin (size d) → ℕ) (d i) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hs := isolate hp A (h i).1 (show strip i d i = 0 by simp [strip]) (size d) (d i)
  rw [decomp_at] at hs
  have he (m : Layers (size d) (strip i d)) : nearby A i ∘ m.val = 0 :=
    funext fun l => Nat.eq_zero_of_le_zero ((near_le _ _ ((pile_le _ l).trans_eq m.property)).trans_eq hz)
  simp_rw [he,← sum_mul] at hs
  rw [opc,← hua_full hp A (oneVol_zero h) (le_size d),← hua_full hp A (oneVol_zero h)
    (fun j => ((strip_le i d) j).trans (le_size d j))]
  exact hs

lemma one_sign (ht : 0 < d i) :
    signs (ZMod p) (mark i ∘ (fun _ : Unit => d i)) (mark i (d i)) = -1 := by
  let f : Unit → Dimensions n := fun _ => mark i (d i)
  have e : fiber f (mark i (d i)) = {univ} := by
    ext X
    rw [fiber,mem_filter,mem_singleton]
    by_cases h : () ∈ X
    · have : X=univ := by ext u; cases u; simp [h]
      simp [this,f]
    have he : X=∅ := by ext u; cases u; simp [h]
    have hn : mark i (d i) ≠ 0 := fun e => ht.ne' (by simpa using congrFun e i)
    simp [he,Ne.symm hn]
  change signs (ZMod p) f _ = _
  rw [signs,e]; simp

lemma chamber_opc {d : Dimensions n} (h : ∀ j, LoopRec p (A j j) (N j)) (hp : size d < p)
    (hd : dominant A d) (hh : ∀ x, x < d → Good p (opc p A N x)) :
    Res p (opc p A N d) (leaves p A d) := by
  by_cases he : d=0
  · subst d
    have hn (x : Leaves A 0) := (twig_ok x).2.1.1
    simp only [opc,Hseries,show size (0:Dimensions n)=0 by simp [size],hua_nil,if_true,
      leaves,signs_cf (u := twig (A := A) (d := 0)) hn,cf,projectSum,zero_bins hn]
    simp [lin]; exact Res.one
  by_cases hn : ∀ i, 0 < d i → nearby A i (strip i d) ≠ 0
  · rw [leaf_vanish he hn]
    refine chamber (largest_hua (Fact.out : p.Prime).ne_zero h) he
      (fun i => by rw [← near_sum]; exact dom_bound hd i) ?_ hh
    intro i hi
    have hx := hn i hi
    rw [near_sum] at hx
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨ha,hj⟩ := mul_ne_zero_iff.mp hj
    have hne : j ≠ i := fun e => hj (by simp [strip,e])
    exact ⟨j,hne,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero (by simpa [strip,hne] using hj)⟩
  push Not at hn
  obtain ⟨i,hi,hz⟩ := hn
  have hs : strip i d < d := lt_of_le_of_ne (strip_le i d)
    (fun e => hi.ne' (by simpa [strip] using congrFun e.symm i))
  have hl : size (strip i d) < size d := lt_of_not_ge (fun e => hs.ne (size_strict hs.le e))
  have ih := chamber_opc h (hl.trans hp) (drop_dom hd hz)
    (fun x hx => hh x (hx.trans hs))
  have hg : 0 < A i i := by
    have hb := dom_bound hd i
    have hc := near_plus A i (strip i d) (d i)
    rw [decomp_at,hz] at hc
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at hc
    omega
  rw [island_opc h hz]
  by_cases g : A i i=1
  · have hn : LoopRec p 1 (N i) := g ▸ h i
    have e (k) (hk : 0 < k) (hl : k ≤ d i) :
        k ∈ Set.range (fun l : Fin (size d) => l.val+1) ↔ A i i=1 ∨ k=d i := by
      exact ⟨fun _ => Or.inl g,fun _ => ⟨⟨k-1,by have := le_size d i; omega⟩,by simp; omega⟩⟩
    rw [leaf_split _ (fun _ => by omega)
      (fun _ _ e => Fin.ext (Nat.succ.inj e)) hp hg hz e,g]
    exact ih.mul (cursor_one hn i _ _)
  have e (k) (_ : 0 < k) (_ : k ≤ d i) : k ∈ Set.range (fun _ : Unit => d i) ↔
      A i i=1 ∨ k=d i := by simp [g,eq_comm]
  rw [leaf_split _ (fun _ => hi) (fun _ _ _ => Subsingleton.elim _ _) hp hg hz e,one_sign hi]
  exact ih.mul (cursor_many (h i) (by omega) hi (size_pos he))
termination_by size d
end Hall

namespace Hall
open Wall Finset Ser
variable {p : ℕ} [Fact p.Prime] {N : Fin n → ℕ → ℚ} {W : ℕ → ℚ}

lemma lt_mark {i : Fin n} {t : ℕ} (b : Dimensions n) (h : t < d i)
    (e : b + mark i (d i)=d) : b + mark i t < d := by
  refine lt_of_le_of_ne (le_trans (add_le_add (le_refl b) ?_) e.le) ?_
  · intro j; by_cases hj : j=i
    · subst j; simpa using h.le
    simp [hj]
  intro he
  have hh := congrFun (he.trans e.symm) i
  simp only [Pi.add_apply,mark_self] at hh
  omega

namespace Alpha
variable (a : Alpha A)
lemma pd_ch (hd : dominant A d) :
    a.PD d = signs ℤ (a.load (d := d)) d := by
  rw [← a.project_sign]
  exact sum_congr rfl fun _ hx => den_ch (a.dom hd ((mem_bins a.nz).mp hx))

lemma pd_pal {i} (hi : A i i=0) (hh : 0 < sym A (simpleVector i) d) :
    (a.PD d:ZMod p) = if 2*d i=nearby A i (strip i d)+1 ∨ nearby A i (strip i d)+1<d i
      then 0 else -(a.PD (strip i d+mark i (nearby A i (strip i d)+1-d i)):ZMod p) := by
  let m := nearby A i (strip i d)
  have hn : nearby A i d=m := by simpa [hi,decomp_at,m] using near_plus A i (strip i d) (d i)
  rw [simple_sym,hn] at hh
  let k := 2*d i-(m+1)
  have he : sym A (simpleVector i) d=k+1 := by rw [simple_sym,hn]; unfold k; omega
  have hz := a.pd_shift hi he
  change _ = if 2*d i=m+1 ∨ m+1<d i then 0 else -(a.PD (strip i d+mark i (m+1-d i)):ZMod p)
  split
  next h =>
    rcases h with h|h
    · rw [show k=0 by unfold k; omega,if_pos (Nat.zero_le _),mark_zero,tsub_zero] at hz
      rw [show a.PD d=0 by omega,Int.cast_zero]
    rw [if_neg (by unfold k; omega)] at hz
    rw [hz,Int.cast_zero]
  next h =>
    have hl : k ≤ d i := by unfold k; omega
    have eq : d - mark i k = strip i d + mark i (m+1-d i) := by
      have e := minus_mark (show strip i d i=0 by simp [strip]) hl
      rwa [decomp_at,show d i-k=m+1-d i by unfold k; omega] at e
    rw [hz,if_pos hl,eq,Int.cast_neg]

lemma compare {d : Dimensions n} {a : Alpha A} (h : Data p A N W) (hp : size d < p)
    (ha : Agrees p a N d) :
    Res p (opc p A N d) (a.PD d) := by
  have ih (x : Dimensions n) (hx : x < d) : Res p (opc p A N x) (a.PD x) :=
    compare h ((size_le hx.le).trans_lt hp)
      ⟨fun y hy => ha.counts _ (hy.trans hx.le),fun y hy => ha.same _ (hy.trans hx.le)⟩
  by_cases hd : dominant A d
  · rw [a.pd_ch hd,signs_int,a.projected hp ha.counts]
    exact chamber_opc h.loop hp hd (fun x hx => ⟨_,ih x hx⟩)
  obtain ⟨i,hi,ht⟩ := not_dom hd
  have hz : strip i d i=0 := by simp [strip]
  have he := near_plus A i (strip i d) (d i)
  rw [decomp_at,hi,mul_zero,zero_mul,add_zero] at he
  have hl : nearby A i (strip i d) < 2*d i := by
    rw [simple_sym,he] at ht
    omega
  have hs (w : Fin (size d) → ℕ) : Palin (plen w) (size d)
      (smear p (wallSum p (N i) w)) := by
    rw [funext (h.zero i hi)]
    simpa only [ZMod.card] using wall_pal (ZMod p) w
  have hr := real_pal (Fact.out : p.Prime).ne_zero hz h.loop
    (fun j => ((strip_le i d) j).trans (le_size d j)) hi hs
  have hh := pal_res (G := fun k => (a.PD (strip i d+mark i k):ZMod p)) hr hl (le_size d i)
    (fun k hk => ih _ (lt_mark _ hk (decomp_at d i)))
  rw [decomp_at] at hh
  rw [a.pd_pal hi ht]
  exact hh
termination_by size d
decreasing_by exact lt_of_not_ge fun e => hx.ne (size_strict hx.le e)
end Alpha
end Hall

namespace Hall
open Finset Ser

lemma data_K (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) :
    Data (Fintype.card K) A (fun i => singleVol K (A i i)) (singleVol K 1) := by
  refine ⟨fun _ => single_rec K _,fun i hi t => by rw [hi,no_loops],?_,single_rec K _⟩
  intro i t ht
  have e := vol_hall K (loops (A i i)) (show vec1 t ≠ 0 from fun h => ht.ne' (congrFun h 0))
  rw [box_one] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro k hk
  have h : twist (loops (A i i)) (vec1 t - vec1 k) (vec1 k) =
      ((A i i:ℤ)-1)*(t-k:ℕ)*k := by
    simp [twist,loops,vec1]; ring
  rw [h,show vec1 t - vec1 k = vec1 (t-k) from rfl]
  simp [singleVol,rho,vec1]

lemma nil_K (K : Type) [Field K] [Fintype K] (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    volumeH K A d = nilH (Fintype.card K) A d := by
  have h : vol K A = inv (Fintype.card K) A (rho (Fintype.card K)) := by
    apply inverse_unique (by positivity) (by simp [rho,wt])
    funext x
    by_cases hx : x=0
    · subst x; rw [conv0,vol_zero]; simp [rho,delta,wt]
    rw [delta,if_neg hx]
    exact vol_hall K A hx
  rw [Jordan.hua_count K A (le_size d),h]
  rfl

/- Induct simultaneously over all finite quivers. Every lift except the one
supported entirely on the original vertices has smaller total dimension.
Subtracting these terms isolates precisely the desired coefficient. -/
theorem nil_den {n : ℕ} (A : Fin n → Fin n → ℕ) (d : Dimensions n) (p : ℕ)
    [Fact p.Prime] (hp : size d < p) : Res p (nilH p A d) (den A d) := by
  have h := data_K (ZMod p) A
  rw [ZMod.card] at h
  obtain ⟨a,ha⟩ := alphabet h d
  have ht := (ha.same d le_rfl).mod one_pos (Alpha.compare h hp ha)
  let S := bins a.v d
  have he : a.inc d ∈ S := (mem_bins a.nz).mpr (a.back d)
  have hs : Res p (∑ x ∈ S.erase (a.inc d), nilH p a.B x)
      (∑ x ∈ S.erase (a.inc d), (den a.B x:ZMod p)) := by
    refine Res.sum fun x hx => ?_
    obtain ⟨hn,hy⟩ := mem_erase.mp hx
    have hl := a.below_inc ((mem_bins a.nz).mp hy) hn
    exact nil_den a.B x p (hl.trans hp)
  unfold Alpha.PD projectSum at ht
  rw [← add_sum_erase _ _ he,← add_sum_erase _ (den a.B) he,Int.cast_add,Int.cast_sum,
    a.nil_base p (Fact.out : p.Prime).ne_zero,a.den_base] at ht
  simpa only [add_sub_cancel_right] using ht.sub hs
termination_by size d

theorem final_count (A : Fin n → Fin n → ℕ) (d : Dimensions n) :
    ∃ P : Polynomial ℚ, IsCountingPolynomial A d P ∧ P.eval 0 = (rootDimension A d:ℚ) := by
  let C := Classical.choice (basis_exists A)
  by_cases hd : d=0
  · subst d
    refine ⟨0,fun K _ _ => ?_,by simp [C.root_zero]⟩
    change Polynomial.eval _ (0:Polynomial ℚ) = (absCount K A 0:ℚ)
    simp [Regular.abs_zero]
  choose P hP using polynomiality A
  have he (x : Dimensions n) (p : ℕ) [Fact p.Prime] (hp : size x < p) :
      Res p (volumeH (ZMod p) A x) (C.denZ x) := by
    rw [nil_K,ZMod.card]
    exact nil_den A x p hp
  exact ⟨P d,hP d,ModZero.identify C.denZ C.denZ_zero (fun x => (P x).eval 0)
    (fun x => rootDimension A x) (ModZero.pass_zero A C.denZ he P hP) C.denZ_rec d hd⟩
end Hall

end
end NilKac

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37207.main := by
  exact fun _ A d => NilKac.Hall.final_count A d

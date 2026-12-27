import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue

/-! Specialize local points to algebraic coordinates and apply Galois restriction. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H3

open Field Matrix
open scoped Classical

private abbrev Five := Fin 5
private abbrev Forms := Five → Matrix Five Five ℚ

private def pencil (K : Type) [Field K] [CharZero K] (v : Forms) (x : Five → K) :
    Matrix Five Five K :=
  ∑ i, x i • (v i).map (Rat.castHom K)

private def soluble (K : Type) [Field K] [CharZero K] (v : Forms) : Prop :=
  ∃ x : Five → K, x ≠ 0 ∧ (pencil K v x).rank ≤ 2

private lemma rank_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    (A : Matrix Five Five K) : (A.map f).rank = A.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form A
  let d : Five → K := fun i => Sum.elim (fun _ => 1) (fun _ => 0) (e i)
  have hd : (fromBlocks 1 0 0 0 : Matrix _ _ K).submatrix e e = diagonal d := by
    rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv]
    rfl
  rw [hd] at h
  have hm := congrArg (fun M : Matrix Five Five K => M.map f) h
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map f.map_zero] at hm
  have hV' := (Matrix.isUnit_iff_isUnit_det _).mp (hV.map (f.mapMatrix))
  have hU' := (Matrix.isUnit_iff_isUnit_det _).mp (hU.map (f.mapMatrix))
  have hr (A' V' U' : Matrix Five Five L) (hV' : IsUnit V'.det) (hU' : IsUnit U'.det) :
      (V' * A' * U').rank = A'.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU',
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hV']
  calc
    (A.map f).rank = (V.map f * A.map f * U.map f).rank := (hr _ _ _ hV' hU').symm
    _ = (diagonal (f ∘ d)).rank := congrArg Matrix.rank hm
    _ = (diagonal d).rank := by
      rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
        change f (d i) ≠ 0 ↔ d i ≠ 0
        simp)
    _ = A.rank := by
      rw [← h, Matrix.rank_mul_eq_left_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp hU),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp hV)]

private lemma pencil_map {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) (v : Forms) (x : Five → K) :
    (pencil K v x).map f = pencil L v (fun i => f (x i)) := by
  ext r s
  simp [pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma soluble_map {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) {v : Forms} (h : soluble K v) : soluble L v := by
  obtain ⟨x, hx, hr⟩ := h
  refine ⟨fun i => f (x i), ?_, ?_⟩
  · intro he
    apply hx
    funext i
    apply f.injective
    simpa using congrFun he i
  · rwa [← pencil_map, rank_map]

set_option maxHeartbeats 3000000 in
private lemma fixed_point (K : Type) [Field K] [CharZero K]
    (f : ℚ →+* K) (v : Forms) (hs : soluble (algebraicClosure ℚ K) v) :
    ∃ x : Five → (AlgebraicClosure ℚ), x ≠ 0 ∧ (pencil (AlgebraicClosure ℚ) v x).rank ≤ 2 ∧
      ∀ τ : absoluteGaloisGroup K,
        ∃ c : (AlgebraicClosure ℚ), c ≠ 0 ∧
          (fun i => (absoluteGaloisGroup.map f τ).toAlgHom (x i)) = c • x := by
  have hf : f = Rat.castHom K := Subsingleton.elim _ _
  subst f
  letI : Algebra ℚ K := (Rat.castHom K).toAlgebra
  letI : Algebra ℚ ℚ := Algebra.id ℚ
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  let g : (AlgebraicClosure ℚ) →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := g.toAlgebra
  let L := algebraicClosure ℚ K
  let j : L →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp L.toSubfield.subtype
  let T := algebraicClosure (AlgebraicClosure ℚ) (AlgebraicClosure K)
  have hInt (z : L) : j z ∈ T := by
    apply mem_algebraicClosure_iff'.2
    apply IsIntegral.tower_top (R := ℚ)
    have hz : IsIntegral ℚ z.1 := mem_algebraicClosure_iff'.1 z.2
    exact hz.map (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
  have hT : T = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic T
  have hLift (z : L) : ∃ a : (AlgebraicClosure ℚ), g a = j z :=
    IntermediateField.mem_bot.mp (hT ▸ hInt z)
  let preimage (z : L) : (AlgebraicClosure ℚ) := (hLift z).choose
  have hpreimage (z : L) : g (preimage z) = j z := (hLift z).choose_spec
  let lift : L →+* (AlgebraicClosure ℚ) :=
    { toFun := preimage
      map_one' := by
        apply g.injective
        change g (preimage 1) = g 1
        rw [hpreimage, map_one, map_one]
      map_zero' := by
        apply g.injective
        change g (preimage 0) = g 0
        rw [hpreimage, map_zero, map_zero]
      map_mul' := fun a b => by
        apply g.injective
        change g (preimage (a * b)) = g (preimage a * preimage b)
        simp only [map_mul, hpreimage]
      map_add' := fun a b => by
        apply g.injective
        change g (preimage (a + b)) = g (preimage a + preimage b)
        simp only [map_add, hpreimage] }
  change soluble L v at hs
  obtain ⟨x, hx, hr⟩ := hs
  have hx' : (fun i => lift (x i)) ≠ 0 := by
    intro he
    apply hx
    funext i
    apply lift.injective
    change lift (x i) = lift 0
    rw [map_zero]
    exact congrFun he i
  have hr' : (pencil (AlgebraicClosure ℚ) v (fun i => lift (x i))).rank ≤ 2 := by
    rw [← pencil_map lift v x, rank_map]
    exact hr
  refine ⟨fun i => lift (x i), hx', hr', fun τ => ⟨1, one_ne_zero, ?_⟩⟩
  funext i
  rw [one_smul]
  apply g.injective
  let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := τ
  have hcomm := (σ.restrictScalarsHom ℚ).restrictNormal_commutes (AlgebraicClosure ℚ) (preimage (x i))
  change g ((absoluteGaloisGroup.map (Rat.castHom K) τ).toAlgHom (preimage (x i))) =
    σ (g (preimage (x i))) at hcomm
  change g ((absoluteGaloisGroup.map (Rat.castHom K) τ).toAlgHom (preimage (x i))) =
    g (preimage (x i))
  exact hcomm.trans (by rw [hpreimage]; exact σ.commutes (x i).1)

private def mapAlgebraic {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (e : K ≃+* L) : algebraicClosure ℚ K →+* algebraicClosure ℚ L :=
  let f := e.toRingHom.toRatAlgHom
  (((f.comp (algebraicClosure ℚ K).val).codRestrict (algebraicClosure ℚ L).toSubalgebra)
    fun x => (map_mem_algebraicClosure_iff f).2 x.2).toRingHom
open Algebra Polynomial

/-- A simple root with one nonvanishing condition survives rational specialization. -/
private def RootTransfer (K : Type) [Field K] [CharZero K] : Prop :=
  ∀ (n : ℕ) (p g : (MvPolynomial (Fin n) ℚ)[X]) (u : Fin n → K) (x : K),
    p.eval₂ (MvPolynomial.eval₂Hom (Rat.castHom K) u) x = 0 →
    p.derivative.eval₂ (MvPolynomial.eval₂Hom (Rat.castHom K) u) x ≠ 0 →
    g.eval₂ (MvPolynomial.eval₂Hom (Rat.castHom K) u) x ≠ 0 →
    ∃ (q : Fin n → ℚ) (y : algebraicClosure ℚ K),
      aeval y (p.map (MvPolynomial.eval q)) = 0 ∧ aeval y (g.map (MvPolynomial.eval q)) ≠ 0

private theorem finiteType_algebraic_point (K S : Type) [Field K] [CharZero K]
    [CommRing S] [IsDomain S] [Algebra ℚ S] [Algebra.FiniteType ℚ S]
    (j : S →ₐ[ℚ] K) (hj : Function.Injective j) (htransfer : RootTransfer K) :
    Nonempty (S →ₐ[ℚ] algebraicClosure ℚ K) := by
  let P : Ideal S := ⊥
  letI : P.IsPrime := Ideal.isPrime_bot
  let A := Localization.AtPrime P
  letI : IsFractionRing S A := by
    change IsLocalization _ A
    rw [← Ideal.primeCompl_bot]
    exact (inferInstance : IsLocalization P.primeCompl A)
  letI : Field A := IsFractionRing.toField S
  haveI : Algebra.EssFiniteType S A := Algebra.EssFiniteType.of_isLocalization A P.primeCompl
  haveI : Algebra.EssFiniteType ℚ A := Algebra.EssFiniteType.comp ℚ S A
  haveI : Algebra.IsSmoothAt ℚ P := (inferInstance : Algebra.FormallySmooth ℚ A)
  haveI : Algebra.FinitePresentation ℚ S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, n, hAlg, hTower, hEt⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℚ) (p := P)
  let T := Localization.Away f
  let R := MvPolynomial (Fin n) ℚ
  letI : Algebra R T := hAlg
  letI : IsScalarTower ℚ R T := hTower
  letI : IsStandardEtale R T := hEt
  let data := IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := T) |>.some
  have hjf : IsUnit (j f) :=
    isUnit_iff_ne_zero.mpr (fun hz => hf (by simpa [P] using hj (hz.trans j.map_zero.symm)))
  let jT : T →ₐ[ℚ] K := IsLocalization.Away.liftAlgHom f hjf
  let ev : R →ₐ[ℚ] K := jT.comp (IsScalarTower.toAlgHom ℚ R T)
  let u : Fin n → K := fun i => ev (MvPolynomial.X i)
  have hev : ev.toRingHom = MvPolynomial.eval₂Hom (Rat.castHom K) u := by
    ext i <;> simp [u]
  let pair := data.P
  let x := jT data.x
  have hp (p : R[X]) :
      jT (aeval data.x p) = p.eval₂ (MvPolynomial.eval₂Hom (Rat.castHom K) u) x := by
    rw [← hev]
    change jT.toRingHom (p.eval₂ (algebraMap R T) data.x) =
      p.eval₂ (jT.toRingHom.comp (algebraMap R T)) (jT.toRingHom data.x)
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, map_mul, map_pow,
      RingHom.comp_apply]
  obtain ⟨q, y, hy, hyg⟩ := htransfer n data.f data.g u x
    (by rw [← hp, data.hasMap.1, map_zero])
    (by rw [← hp]; exact isUnit_iff_ne_zero.mp ((StandardEtalePair.HasMap.isUnit_derivative_f pair
      data.hasMap).map jT))
    (by rw [← hp]; exact isUnit_iff_ne_zero.mp (data.hasMap.2.map jT))
  let L := algebraicClosure ℚ K
  let eqv : R →ₐ[ℚ] L := (Algebra.ofId ℚ L).comp (MvPolynomial.aeval q)
  letI : Algebra R L := eqv.toRingHom.toAlgebra
  letI : IsScalarTower ℚ R L := IsScalarTower.of_algebraMap_eq' eqv.comp_algebraMap.symm
  have heval (p : R[X]) : aeval y p = aeval y (p.map (MvPolynomial.eval q)) := by
    exact Polynomial.aeval_eq_aeval_map rfl p y
  have hY : pair.HasMap y :=
    ⟨by rwa [heval], isUnit_iff_ne_zero.mpr (by rwa [heval])⟩
  let jL : T →ₐ[R] L := (pair.lift y hY).comp data.equivRing.toAlgHom
  exact ⟨(jL.restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ S T)⟩
private def pencilAlg (K : Type) [CommRing K] [Algebra ℚ K]
    (v : Forms) (x : Five → K) : Matrix Five Five K :=
  ∑ i, x i • (v i).map (algebraMap ℚ K)

private lemma mapPencil {K L : Type} [CommRing K] [CommRing L] [Algebra ℚ K] [Algebra ℚ L]
    (f : K →ₐ[ℚ] L) (v : Forms) (x : Five → K) :
    (pencilAlg K v x).map f.toRingHom = pencilAlg L v (fun i => f (x i)) := by
  ext r s
  simp [pencilAlg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma rankFactor {K : Type} [Field K] (A : Matrix Five Five K) :
    ∃ (U : Matrix Five (Fin A.rank) K) (V : Matrix (Fin A.rank) Five K), A = U * V := by
  let S : Submodule K (Five → K) := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) K S := Module.finBasis K S
  let U : Matrix Five (Fin A.rank) K := fun r j => (b j).1 r
  have hcol (s : Five) : (fun r => A r s) ∈ S := by
    refine ⟨Pi.single s 1, ?_⟩
    funext r
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let V : Matrix (Fin A.rank) Five K := fun j s => b.repr ⟨_, hcol s⟩ j
  refine ⟨U, V, ?_⟩
  ext r s
  have he := congrFun (congrArg Subtype.val (b.sum_repr ⟨_, hcol s⟩)) r
  rw [Submodule.coe_sum, Finset.sum_apply] at he
  rw [Matrix.mul_apply]
  simpa [U, V, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    using he.symm

private theorem algebraic_rank_point {K : Type} [Field K] [CharZero K]
    (h : RootTransfer K) (v : Forms) (x : Five → K) (hx : x ≠ 0)
    (hr : (pencilAlg K v x).rank ≤ 2) :
    ∃ y : Five → algebraicClosure ℚ K, y ≠ 0 ∧
      (pencilAlg (algebraicClosure ℚ K) v y).rank ≤ 2 := by
  let A := pencilAlg K v x
  obtain ⟨U, V, hA⟩ := rankFactor A
  have hi : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨i, hi⟩ := hi
  let ens : Set K :=
    Set.range x ∪ Set.range (Function.uncurry U) ∪ Set.range (Function.uncurry V) ∪ { (x i)⁻¹ }
  let S := Algebra.adjoin ℚ ens
  letI : Algebra.FiniteType ℚ S :=
    Algebra.FiniteType.adjoin_of_finite
      (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
        |>.union (Set.finite_singleton _))
  let j : S →ₐ[ℚ] K := S.val
  have hj : Function.Injective j := Subtype.val_injective
  let x' (k : Five) : S := ⟨x k, Algebra.subset_adjoin (by
    exact Or.inl (Or.inl (Or.inl ⟨k, rfl⟩)))⟩
  let U' : Matrix Five (Fin A.rank) S := fun r c => ⟨U r c, Algebra.subset_adjoin (by
    exact Or.inl (Or.inl (Or.inr ⟨(r,c), rfl⟩)))⟩
  let V' : Matrix (Fin A.rank) Five S := fun r c => ⟨V r c, Algebra.subset_adjoin (by
    exact Or.inl (Or.inr ⟨(r,c), rfl⟩))⟩
  let z : S := ⟨(x i)⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩
  have hz : x' i * z = 1 := by
    apply hj
    exact mul_inv_cancel₀ hi
  have hfact : pencilAlg S v x' = U' * V' := by
    apply Matrix.map_injective hj
    change (pencilAlg S v x').map j.toRingHom = (U' * V').map j.toRingHom
    rw [mapPencil, Matrix.map_mul]
    exact hA
  obtain ⟨f⟩ := finiteType_algebraic_point K S j hj h
  let y (k : Five) := f (x' k)
  have hy : y ≠ 0 := by
    intro h0
    have hzero : f (x' i) = 0 := congrFun h0 i
    have he := congrArg f hz
    rw [map_mul, map_one, hzero, zero_mul] at he
    exact zero_ne_one he
  refine ⟨y, hy, ?_⟩
  have he := congrArg (fun M => Matrix.map M f.toRingHom) hfact
  change (pencilAlg S v x').map f.toRingHom = (U' * V').map f.toRingHom at he
  rw [mapPencil, Matrix.map_mul] at he
  change (pencilAlg _ v (fun k => f (x' k))).rank ≤ 2
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans hr)
open NumberField IsDedekindDomain

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

private abbrev FinitePlace := HeightOneSpectrum (RingOfIntegers ℚ)

private def Places : Prop :=
  (∀ w : InfinitePlace ℚ, Nonempty (ℝ ≃+* w.Completion)) ∧
  ∀ w : FinitePlace, ∃ p : Nat.Primes, Nonempty (Padic p ≃+* w.adicCompletion ℚ)

private theorem places : Places := by
  constructor
  · intro w
    have hw : w.IsReal := Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace
    exact ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm⟩
  · intro w
    exact ⟨Rat.HeightOneSpectrum.primesEquiv w,
      ⟨(Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).symm.toAlgEquiv.toRingEquiv⟩⟩

private theorem algebraic_point {K : Type} [Field K] [CharZero K]
    (h : RootTransfer K) {v : Forms} (hs : soluble K v) :
    soluble (algebraicClosure ℚ K) v := by
  obtain ⟨x, hx, hr⟩ := hs
  exact algebraic_rank_point h v x hx hr

set_option maxHeartbeats 1500000 in
private theorem assembled (hreal : RootTransfer ℝ)
    (hpadic : ∀ p [Fact p.Prime], RootTransfer (Padic p)) : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2.H3 := by
  intro E v hskew horbit hR hP
  obtain ⟨hinf, hfin⟩ := places
  constructor
  · intro w
    let completionMap := algebraMap ℚ w.Completion
    letI : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap ℚ w.Completion).injective
    obtain ⟨e⟩ := hinf w
    exact fixed_point w.Completion completionMap v (soluble_map (mapAlgebraic e) (algebraic_point hreal hR))
  · intro w
    let completionMap := algebraMap ℚ (w.adicCompletion ℚ)
    letI : CharZero (w.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (w.adicCompletion ℚ)).injective
    obtain ⟨p, ⟨e⟩⟩ := hfin w
    exact fixed_point (w.adicCompletion ℚ) completionMap v
      (soluble_map (mapAlgebraic e) (algebraic_point (hpadic p) (hP p)))
open Polynomial Filter Set
open scoped Topology

private theorem real_sign_change {P : ℝ[X]} {r : ℝ} (hP : P.eval r = 0)
    (hd : P.derivative.eval r ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 r) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ V ∧ P.eval a * P.eval b < 0 := by
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hP
  have hn : Q.eval r ≠ 0 := by simpa [Polynomial.derivative_mul] using hd
  have hc : Continuous fun u : ℝ => Q.eval u * Q.eval r :=
    Q.continuous.mul continuous_const
  have he : ∀ᶠ u in 𝓝 r, 0 < Q.eval u * Q.eval r :=
    hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.mp (he.and hV)
  have ha : dist (r - δ / 2) r < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hb : dist (r + δ / 2) r < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have haq := (hδc ha).1
  have hbq := (hδc hb).1
  have hqs : 0 < Q.eval (r - δ / 2) * Q.eval (r + δ / 2) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left haq h.le)
        (neg_of_mul_pos_left hbq h.le)
    · exact mul_pos (pos_of_mul_pos_left haq h.le) (pos_of_mul_pos_left hbq h.le)
  refine ⟨r - δ / 2, r + δ / 2, by linarith, ?_, ?_⟩
  · intro t ht
    apply (hδc (y := t) ?_).2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hqs

private noncomputable def specializeEval {ι : Type} (P : (MvPolynomial ι ℚ)[X])
    (u : ι → ℝ) (x : ℝ) : ℝ :=
  P.eval₂ (MvPolynomial.eval₂Hom (Rat.castHom ℝ) u) x

private theorem specializeEval_continuous {ι : Type} (P : (MvPolynomial ι ℚ)[X]) :
    Continuous fun u : (ι → ℝ) × ℝ => specializeEval P u.1 u.2 := by
  classical
  simp only [specializeEval, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem specializeEval_rat {ι : Type} (P : (MvPolynomial ι ℚ)[X])
    (q : ι → ℚ) (t : ℝ) :
    specializeEval P (fun i => (q i : ℝ)) t = aeval t (P.map (MvPolynomial.eval q)) := by
  have hcomm : (Rat.castHom ℝ).comp (MvPolynomial.eval q) =
      MvPolynomial.eval₂Hom (Rat.castHom ℝ) (fun i => (q i : ℝ)) := by
    ext i <;> simp
  change P.eval₂ _ _ = (P.map _).eval₂ _ _
  rw [Polynomial.eval₂_map, ← hcomm]
  rfl

theorem real_specialize {ι : Type} (P G : (MvPolynomial ι ℚ)[X])
    (z : ι → ℝ) (r : ℝ)
    (hz : specializeEval P z r = 0)
    (hd : specializeEval P.derivative z r ≠ 0)
    (hg : specializeEval G z r ≠ 0) :
    ∃ (q : ι → ℚ) (y : algebraicClosure ℚ ℝ),
      aeval y (P.map (MvPolynomial.eval q)) = 0 ∧ aeval y (G.map (MvPolynomial.eval q)) ≠ 0 := by
  have hnear : {u : (ι → ℝ) × ℝ | specializeEval G u.1 u.2 ≠ 0} ∈ 𝓝 (z, r) :=
    ((isOpen_ne (x := (0 : ℝ))).preimage (specializeEval_continuous G)).mem_nhds hg
  obtain ⟨U, V, hU, hzU, hV, hrV, hsub⟩ := mem_nhds_prod_iff'.mp hnear
  let Pz := P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z)
  have hPz : Pz.eval r = 0 := by rwa [eval_map]
  have hPz' : Pz.derivative.eval r ≠ 0 := by
    rwa [show Pz.derivative = P.derivative.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z)
      from Polynomial.derivative_map P _, eval_map]
  obtain ⟨a, b, hab, habV, hsign⟩ := real_sign_change hPz hPz' (hV.mem_nhds hrV)
  have hza : specializeEval P z a * specializeEval P z b < 0 := by
    simpa only [Pz, Polynomial.eval_map, specializeEval] using hsign
  let good : Set (ι → ℝ) := {u |
    specializeEval P u a * specializeEval P u b < 0} ∩ U
  have hc (t : ℝ) : Continuous fun u => specializeEval P u t :=
    (specializeEval_continuous P).comp (continuous_id.prodMk continuous_const)
  have hgood : IsOpen good := (isOpen_lt ((hc a).mul (hc b)) continuous_const).inter hU
  have hdense : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.exists_mem_open hgood ⟨z, hza, hzU⟩
  let Q := P.map (MvPolynomial.eval q)
  let Gq := G.map (MvPolynomial.eval q)
  have hsignq : aeval a Q * aeval b Q < (0 : ℝ) := by
    rw [← specializeEval_rat, ← specializeEval_rat]
    exact hq.1
  have hQ : Q ≠ 0 := by
    intro he
    simp [he] at hsignq
  have hcon : ContinuousOn (fun y : ℝ => aeval y Q) (Icc a b) :=
    Q.continuous_aeval.continuousOn
  have hY : ∃ y ∈ Icc a b, aeval y Q = 0 := by
    rcases mul_neg_iff.mp hsignq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le hcon ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le hcon ⟨ha.le, hb.le⟩
  obtain ⟨y, hyab, hy⟩ := hY
  have hyG : aeval y Gq ≠ 0 := by
    rw [← specializeEval_rat]
    exact hsub (a := ((fun i => (q i : ℝ)), y)) ⟨hq.2, habV hyab⟩
  let L := algebraicClosure ℚ ℝ
  let y' : L := ⟨y, mem_algebraicClosure_iff.mpr ⟨Q, hQ, hy⟩⟩
  refine ⟨q, y', L.val.injective ?_, ?_⟩
  · change L.val (aeval y' Q) = L.val 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact hy
  · intro he
    apply hyG
    have hm : L.val (aeval y' Gq) = L.val 0 := congrArg L.val he
    rw [← Polynomial.aeval_algHom_apply, map_zero] at hm
    exact hm
open Polynomial Filter Set
open scoped Topology

private theorem padic_normalized_root {p : ℕ} [Fact p.Prime] (F : (Padic p)[X])
    (hb : ∀ i, ‖F.coeff i‖ ≤ 1) (h0 : ‖F.coeff 0‖ < 1) (h1 : ‖F.coeff 1‖ = 1) :
    ∃ x, F.eval x = 0 ∧ ‖x‖ < 1 := by
  classical
  let j : PadicInt p →+* Padic p := (PadicInt.subring p).subtype
  have hfmap : F ∈ (Polynomial.mapRingHom j).rangeS :=
    (Polynomial.mem_map_rangeS j).2 (fun i => ⟨⟨F.coeff i, hb i⟩, rfl⟩)
  obtain ⟨f, hf⟩ := hfmap
  change f.map j = F at hf
  have hc (i : ℕ) : ‖f.coeff i‖ = ‖F.coeff i‖ := by
    rw [← hf, coeff_map]
    rfl
  have hn : ‖f.aeval (0 : PadicInt p)‖ < ‖f.derivative.aeval (0 : PadicInt p)‖ ^ 2 := by
    rw [← coeff_zero_eq_aeval_zero, ← coeff_zero_eq_aeval_zero]
    simpa [Polynomial.coeff_derivative, hc, h1] using h0
  obtain ⟨y, hy, hyd, _⟩ := hensels_lemma hn
  refine ⟨j y, ?_, ?_⟩
  · rw [← hf, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have hy' : j (f.eval y) = j 0 := congrArg j hy
    rwa [map_zero] at hy'
  · rw [sub_zero, ← coeff_zero_eq_aeval_zero] at hyd
    have hD : f.derivative.coeff 0 = f.coeff 1 := by
      rw [Polynomial.coeff_derivative]
      simp only [Nat.cast_zero, zero_add, mul_one]
    rw [hD, hc, h1] at hyd
    change ‖y‖ < (1 : ℝ)
    exact hyd

private noncomputable def padicEval {p : ℕ} [Fact p.Prime] {ι : Type}
    (P : (MvPolynomial ι ℚ)[X]) (u : ι → Padic p) (x : Padic p) : Padic p :=
  P.eval₂ (MvPolynomial.eval₂Hom (Rat.castHom (Padic p)) u) x

private theorem padicEval_continuous {p : ℕ} [Fact p.Prime] {ι : Type}
    (P : (MvPolynomial ι ℚ)[X]) :
    Continuous fun u : (ι → Padic p) × Padic p => padicEval P u.1 u.2 := by
  classical
  simp only [padicEval, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem padicEval_rat {p : ℕ} [Fact p.Prime] {ι : Type}
    (P : (MvPolynomial ι ℚ)[X]) (q : ι → ℚ) (y : Padic p) :
    padicEval P (fun i => (q i : Padic p)) y = aeval y (P.map (MvPolynomial.eval q)) := by
  have hcomm : (Rat.castHom (Padic p)).comp (MvPolynomial.eval q) =
      MvPolynomial.eval₂Hom (Rat.castHom (Padic p)) (fun i => (q i : Padic p)) := by
    ext i <;> simp
  change P.eval₂ _ _ = (P.map _).eval₂ _ _
  rw [Polynomial.eval₂_map, ← hcomm]
  rfl

theorem padic_specialize {p : ℕ} [Fact p.Prime] {ι : Type} (P G : (MvPolynomial ι ℚ)[X])
    (u : ι → Padic p) (x : Padic p)
    (hp : padicEval P u x = 0) (hd : padicEval P.derivative u x ≠ 0)
    (hg : padicEval G u x ≠ 0) :
    ∃ (q : ι → ℚ) (y : algebraicClosure ℚ (Padic p)),
      aeval y (P.map (MvPolynomial.eval q)) = 0 ∧ aeval y (G.map (MvPolynomial.eval q)) ≠ 0 := by
  classical
  let K := Padic p
  let ev := fun z : ι → K => MvPolynomial.eval₂Hom (Rat.castHom K) z
  let B := (P.map (MvPolynomial.map (Rat.castHom K))).taylor (MvPolynomial.C x)
  let b (z : ι → K) (i : ℕ) := MvPolynomial.eval z (B.coeff i)
  have hmap (z : ι → K) : B.map (MvPolynomial.eval z) = (P.map (ev z)).taylor x := by
    simp only [B, Polynomial.map_taylor, MvPolynomial.eval_C, Polynomial.map_map]
    congr 1
    ext i <;> simp [ev]
  have hb (z : ι → K) (i : ℕ) : b z i = ((P.map (ev z)).taylor x).coeff i := by
    rw [← hmap, coeff_map]
  have h0 : b u 0 = 0 := by rwa [hb, taylor_coeff_zero, eval_map]
  let d := b u 1
  have hd' : d ≠ 0 := by
    change b u 1 ≠ 0
    rwa [hb, taylor_coeff_one, derivative_map, eval_map]
  have hnear : {t : (ι → K) × K | padicEval G t.1 t.2 ≠ 0} ∈ 𝓝 (u, x) :=
    (isOpen_ne_fun (padicEval_continuous G) continuous_const).mem_nhds hg
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨δ, hδ, hVδ⟩ := Metric.mem_nhds_iff.mp hV
  let N := B.natDegree + 2
  have heu : ∀ᶠ e : K in 𝓝 0, ∀ i ∈ Finset.range N, 2 ≤ i →
      ‖b u i / d * e ^ (i - 1)‖ < 1 := by
    rw [eventually_all_finset]
    intro i hi
    by_cases h2 : 2 ≤ i
    · have hcont : Continuous fun e : K => ‖b u i / d * e ^ (i - 1)‖ :=
        (continuous_const.mul (continuous_id.pow _)).norm
      have hval : ‖b u i / d * (0 : K) ^ (i - 1)‖ < 1 := by
        simp [zero_pow (by omega : i - 1 ≠ 0)]
      exact (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hval)).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall fun _ hi => (h2 hi).elim
  have hpow : Tendsto (fun n : ℕ => (p : K) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  have heδ : ∀ᶠ e : K in 𝓝 0, ‖e‖ < δ := by
    change {e : K | ‖e‖ < δ} ∈ 𝓝 0
    convert Metric.ball_mem_nhds (0 : K) hδ using 1
    ext a
    simp [Metric.mem_ball, dist_eq_norm]
  obtain ⟨m, hm⟩ := (hpow.eventually (heu.and heδ)).exists
  let e := (p : K) ^ m
  have he : e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hde : d * e ≠ 0 := mul_ne_zero hd' he
  let F (z : ι → K) := C (d * e)⁻¹ * ((B.map (MvPolynomial.eval z)).comp (C e * X))
  have hF (z : ι → K) (i : ℕ) : (F z).coeff i = (d * e)⁻¹ * (b z i * e ^ i) := by
    change (C (d * e)⁻¹ * ((B.map (MvPolynomial.eval z)).comp (C e * X))).coeff i = _
    rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, coeff_map]
  have hFc (i : ℕ) : Continuous fun z => (F z).coeff i := by
    simp_rw [hF]
    exact continuous_const.mul ((MvPolynomial.continuous_eval _).mul continuous_const)
  have hF0 : (F u).coeff 0 = 0 := by simp [hF, h0]
  have hF1 : (F u).coeff 1 = 1 := by
    rw [hF, pow_one]
    exact inv_mul_cancel₀ hde
  have hFn i (hi : i ∈ Finset.range N) (h2 : 2 ≤ i) : ‖(F u).coeff i‖ < 1 := by
    have hepow : e ^ i = e ^ (i - 1) * e := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    have heq : (d * e)⁻¹ * (b u i * e ^ i) = b u i / d * e ^ (i - 1) := by
      rw [hepow, _root_.mul_inv_rev, div_eq_mul_inv]
      calc
        e⁻¹ * d⁻¹ * (b u i * (e ^ (i - 1) * e)) =
            (e⁻¹ * e) * (b u i * d⁻¹ * e ^ (i - 1)) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel₀ he, one_mul]
    rw [hF, heq]
    exact hm.1 i hi h2
  have hCoeffs : ∀ᶠ z in 𝓝 u, ∀ i ∈ Finset.range N, 2 ≤ i → ‖(F z).coeff i‖ < 1 := by
    rw [eventually_all_finset]
    intro i hi
    by_cases h2 : 2 ≤ i
    · exact ((hFc i).norm.continuousAt.eventually (isOpen_Iio.mem_nhds (hFn i hi h2))).mono
        (fun _ h _ => h)
    · exact Filter.Eventually.of_forall fun _ hi => (h2 hi).elim
  have h0n : ∀ᶠ z in 𝓝 u, ‖(F z).coeff 0‖ < 1 :=
    (hFc 0).norm.continuousAt.eventually (isOpen_Iio.mem_nhds (by simp [hF0]))
  have h1n : ∀ᶠ z in 𝓝 u, ‖(F z).coeff 1 - 1‖ < 1 :=
    ((hFc 1).sub continuous_const).norm.continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simp [hF1]))
  have hdense : DenseRange (fun q : ι → ℚ => fun i => (q i : K)) :=
    DenseRange.piMap fun _ => Padic.denseRange_ratCast p
  obtain ⟨q, hq0, hq1, hqn, hqU⟩ :=
    hdense.mem_nhds (h0n.and (h1n.and (hCoeffs.and hU)))
  let z : ι → K := fun i => q i
  have h1 : ‖(F z).coeff 1‖ = 1 := by
    have heq : ‖(F z).coeff 1 - 1 + 1‖ = max ‖(F z).coeff 1 - 1‖ ‖(1 : K)‖ :=
      Padic.add_eq_max_of_ne (by rw [norm_one]; exact hq1.ne)
    rw [sub_add_cancel, norm_one] at heq
    have hle : ‖(F z).coeff 1 - 1‖ ≤ 1 := hq1.le
    rwa [max_eq_right hle] at heq
  have hbound : (F z).natDegree < N := by
    apply (natDegree_C_mul_le _ _).trans_lt
    apply natDegree_comp_le.trans_lt
    apply lt_of_le_of_lt (Nat.mul_le_mul natDegree_map_le (by
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le))
    simpa [N]
  obtain ⟨t, ht, ht1⟩ := padic_normalized_root (F z) (fun i => by
    rcases i with _ | _ | i
    · exact hq0.le
    · exact h1.le
    · by_cases hi : i + 2 < N
      · exact (hqn _ (Finset.mem_range.mpr hi) (by omega)).le
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : (F z).natDegree < i + 2)]) hq0 h1
  let y := e * t + x
  have hyV : y ∈ V := by
    apply hVδ
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [y, add_sub_cancel_right, norm_mul]
    calc ‖e‖ * ‖t‖ ≤ ‖e‖ * 1 := mul_le_mul_of_nonneg_left ht1.le (norm_nonneg _)
      _ < δ := by rw [mul_one]; exact hm.2
  have hyP : padicEval P z y = 0 := by
    change (F z).eval t = 0 at ht
    simp only [F, hmap, eval_mul, eval_C, eval_comp, eval_X, taylor_apply, eval_add,
      Polynomial.eval_map] at ht
    exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero hde)
  have hyG : padicEval G z y ≠ 0 := hUV (a := (z, y)) ⟨hqU, hyV⟩
  let Q := P.map (MvPolynomial.eval q)
  let Gq := G.map (MvPolynomial.eval q)
  have hQ : Q ≠ 0 := by
    intro hq
    have heq : P.map (ev z) = 0 := by
      have hhom : (Rat.castHom K).comp (MvPolynomial.eval q) = ev z := by
        ext i <;> simp [z, ev]
      rw [← hhom, ← Polynomial.map_map]
      simp [Q, hq]
    have hFz : F z = 0 := by simp [F, hmap, heq]
    simpa [hFz] using h1
  have hQy : Q.aeval y = 0 := (padicEval_rat P q y).symm.trans hyP
  let L := algebraicClosure ℚ K
  let y' : L := ⟨y, mem_algebraicClosure_iff.mpr ⟨Q, hQ, hQy⟩⟩
  refine ⟨q, y', Subtype.val_injective ?_, ?_⟩
  · change L.val (aeval y' Q) = L.val 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact hQy
  · intro hbad
    apply hyG
    rw [padicEval_rat G q y]
    have hbad' : L.val (aeval y' Gq) = L.val 0 := congrArg L.val hbad
    rw [← Polynomial.aeval_algHom_apply, map_zero] at hbad'
    exact hbad'

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2.H3 := by
  apply OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H3.assembled
  · exact fun _ P G => OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H3.real_specialize P G
  · intro p hp n
    exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H3.padic_specialize

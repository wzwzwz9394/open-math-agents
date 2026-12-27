import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Compatible arithmetic Frobenius elements

The profinite decomposition group acts onto the automorphisms of the
residue field. A lift in the absolute group therefore works on every
finite subfield at once. At a finite Galois layer, the norms of finitely
many nonzero differences give an explicit bound for ramification.
-/

namespace CompatibleFrobenius

open Ideal NumberField
open scoped Classical Pointwise

abbrev A := AlgebraicClosure ℚ
abbrev G := Gal(A/ℚ)

private lemma closure_galois : IsGalois ℚ A := by
  haveI : IsAlgClosure ℚ A := by
    have h : @IsAlgClosure ℚ A _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  exact ⟨⟩

private lemma invariant : Algebra.IsInvariant ℤ (𝓞 A) G := by
  haveI : IsGalois ℚ A := closure_galois
  refine ⟨fun x hx => ?_⟩
  have fixed (s : G) : s (x : A) = (x : A) :=
    congrArg (algebraMap (𝓞 A) A) (hx s)
  obtain ⟨q,hq⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : A)).mpr fixed
  have hint : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ A).injective).mp
    rw [hq]
    exact RingOfIntegers.isIntegral_coe x
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℤ ℚ A, hn]
  exact hq

private lemma action [TopologicalSpace (𝓞 A)] [DiscreteTopology (𝓞 A)] :
    ContinuousSMul G (𝓞 A) := by
  haveI : IsGalois ℚ A := closure_galois
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have h : (MulAction.stabilizer G x : Set G) =
      (MulAction.stabilizer G (x : A) : Set G) := by
    ext s
    change s • x = x ↔ s (x : A) = (x : A)
    exact RingOfIntegers.ext_iff
  rw [h]
  exact stabilizer_isOpen_of_isIntegral (K := ℚ) (x : A)

set_option maxHeartbeats 1200000 in
theorem lift {l : ℕ} (hl : l.Prime) (P : Ideal (𝓞 A)) [P.IsPrime]
    [P.LiesOver (span {(l:ℤ)})] : ∃ s : G, IsArithFrobAt ℤ s P := by
  haveI : IsGalois ℚ A := closure_galois
  haveI : Fact l.Prime := ⟨hl⟩
  let p : Ideal ℤ := span {(l:ℤ)}
  haveI : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hl).irreducible
  haveI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  letI : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  letI : Field (𝓞 A ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (ℤ ⧸ p) :=
    Fintype.ofEquiv (ZMod l) (Int.quotientSpanNatEquivZMod l).symm.toEquiv
  letI : TopologicalSpace (𝓞 A) := ⊥
  haveI : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  haveI : ContinuousSMul G (𝓞 A) := action
  haveI : Algebra.IsInvariant ℤ (𝓞 A) G := invariant
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ p) (𝓞 A ⧸ P)
  obtain ⟨s,hs⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) p P F
  refine ⟨s.val, ?_⟩
  intro x
  change s.val • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P
  rw [← Ideal.Quotient.eq, map_pow, ← P.over_def p, Nat.card_eq_fintype_card]
  exact DFunLike.congr_fun hs (Ideal.Quotient.mk P x)

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem restrict [Algebra L A] [IsScalarTower ℚ L A]
    {s : G} {P : Ideal (𝓞 A)} (h : IsArithFrobAt ℤ s P) :
    IsArithFrobAt ℤ (s.restrictNormal L) (P.under (𝓞 L)) := by
  intro x
  have he : algebraMap (𝓞 L) (𝓞 A) (s.restrictNormal L • x) =
      s • algebraMap (𝓞 L) (𝓞 A) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes s L (x : L))
  change s.restrictNormal L • x - x ^ Nat.card (ℤ ⧸ (P.under (𝓞 L)).under ℤ) ∈ P.under (𝓞 L)
  rw [Ideal.under_under, Ideal.mem_under, map_sub, map_pow, he]
  exact h _

private lemma moved {s : Gal(L/ℚ)} (hs : s ≠ 1) : ∃ x : 𝓞 L, s • x ≠ x := by
  by_contra! h
  apply hs
  ext z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) z
  have fix (a : 𝓞 L) : s (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a :=
    congrArg (algebraMap (𝓞 L) L) (h a)
  rw [map_div₀, fix, fix, AlgEquiv.one_apply]

theorem unramified :
    ∃ b : ℕ, ∀ l > b, ∀ (Q : Ideal (𝓞 L)) [Q.LiesOver (span {(l:ℤ)})],
      ∀ s ∈ Q.inertia Gal(L/ℚ), s = 1 := by
  classical
  let H := {s : Gal(L/ℚ) // s ≠ 1}
  letI : Fintype H := Fintype.ofFinite H
  choose x hx using fun s : H => moved L s.property
  let N (s : H) := Ideal.absNorm (span {s.val • x s - x s})
  have pos (s : H) : 0 < N s := by
    apply Nat.pos_of_ne_zero
    unfold N
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx s
  refine ⟨Finset.univ.sup N, ?_⟩
  intro l hl Q hQ s hs
  by_contra h
  let g : H := ⟨s,h⟩
  have hdiv : l ∣ Ideal.absNorm Q := by
    have h' := Int.absNorm_under_dvd_absNorm Q
    rw [← Q.over_def (span {(l:ℤ)})] at h'
    simpa using h'
  have hd : Ideal.absNorm Q ∣ N g := by
    apply Ideal.absNorm_dvd_absNorm_of_le
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hs (x g))
  exact (not_le.mpr hl) ((Nat.le_of_dvd (pos g) (hdiv.trans hd)).trans
    (Finset.le_sup (f := N) (Finset.mem_univ g)))

end CompatibleFrobenius

namespace ArithmeticExpansions
open CompatibleFrobenius Ideal NumberField
open scoped nonZeroDivisors Classical

private theorem centred (P : Ideal (𝓞 A)) [P.IsPrime] :
    ∃ (V : ValuationSubring A) (r : 𝓞 A →+* V),
      (∀ x : 𝓞 A, V.subtype (r x) = algebraMap (𝓞 A) A x) ∧
      ∀ x ∈ P, IsLocalRing.residue V (r x) = 0 := by
  let D := Localization.AtPrime P
  have units (x : P.primeCompl) : IsUnit (algebraMap (𝓞 A) A x.val) := by
    apply isUnit_iff_ne_zero.mpr
    exact RingOfIntegers.coe_ne_zero_iff.mpr (fun he => x.property (by rw [he]; exact P.zero_mem))
  let f : D →+* A := IsLocalization.lift units
  obtain ⟨V,hV,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  let j : D →+* V := f.codRestrict V.toSubring hV
  let r := j.comp (algebraMap (𝓞 A) D)
  refine ⟨V,r,?_,?_⟩
  · intro x
    exact IsLocalization.lift_eq units x
  intro x hx
  by_contra hn
  have hu : IsUnit (j (algebraMap (𝓞 A) D x)) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn
  have hn' : IsUnit (algebraMap (𝓞 A) D x) := hf.1 _ hu
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff D P x).mp hn') hx

private theorem denominators :
    ∀ t : A, ∃ (n : ℕ) (x : 𝓞 A), n ≠ 0 ∧ (n : A) * t = algebraMap (𝓞 A) A x := by
  haveI : Algebra.IsAlgebraic ℚ A := by
    convert AlgebraicClosure.isAlgebraic ℚ using 1 <;> first | rfl | exact Subsingleton.elim _ _
  letI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ ℤ⁰
  letI : Algebra.IsAlgebraic ℤ A := Algebra.IsAlgebraic.trans ℤ ℚ A
  intro t
  obtain ⟨n,x,hn,h⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) t).exists_nsmul_eq (𝓞 A)
  exact ⟨n,x,hn,by rwa [nsmul_eq_mul] at h⟩

private theorem generators {q : ℕ} {k : Type} [Field k] [CharP k q]
    (V : ValuationSubring A) (r : 𝓞 A →+* V)
    (hr : ∀ x, V.subtype (r x) = algebraMap (𝓞 A) A x)
    (π : V →+* k) (hπ : ∀ x : V, π x ≠ 0 → IsUnit x)
    (σ : k ≃+* k) (h : G)
    (hf : ∀ x : 𝓞 A, π (r (h • x)) = σ (π (r x)))
    (t : A) (n : ℕ) (x : 𝓞 A) (hn : n ≠ 0) (hqn : n < q)
    (he : (n : A) * t = algebraMap (𝓞 A) A x) :
    ∃ a b c : V,
      V.subtype a = t ∧ V.subtype b = h t ∧ V.subtype c = h.symm t ∧
      π b = σ (π a) ∧ π c = σ.symm (π a) := by
  have hn0 : (n : k) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hqn ((CharP.cast_eq_zero_iff k q n).mp e)
  obtain ⟨d,hd⟩ := (hπ (n : V) (by rwa [map_natCast])).exists_right_inv
  have hd0 : (n : A) * V.subtype d = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg V.subtype hd
  have hd1 : (n : k) * π d = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg π hd
  have hdσ (τ : k ≃+* k) : τ (π d) = π d := by
    apply mul_left_cancel₀ hn0
    exact (by simpa only [map_mul, map_natCast, map_one] using congrArg τ hd1 : 
      (n : k) * τ (π d) = 1).trans hd1.symm
  have hm (s : G) : V.subtype (r (s • x) * d) = s t := by
    have hs : algebraMap (𝓞 A) A (s • x) = s (algebraMap (𝓞 A) A x) := rfl
    rw [map_mul, hr, hs, ← he, map_mul, map_natCast, mul_right_comm, hd0, one_mul]
  have hi : π (r (h⁻¹ • x)) = σ.symm (π (r x)) := by
    apply σ.injective
    rw [σ.apply_symm_apply, ← hf, smul_inv_smul]
  refine ⟨r x * d, r (h • x) * d, r (h⁻¹ • x) * d,
    ?_,hm h,hm h⁻¹,?_,?_⟩
  · rw [map_mul, hr, ← he, mul_right_comm, hd0, one_mul]
  · rw [map_mul, hf, map_mul, map_mul, hdσ]
  · rw [map_mul, hi, map_mul, map_mul, hdσ]

private theorem extend {k : Type} [Field k] (V : ValuationSubring A)
    (π : V →+* k) (σ : k ≃+* k) (h : G) (s : Finset A)
    (hs : ∀ t ∈ s, ∃ a b c : V,
      V.subtype a = t ∧ V.subtype b = h t ∧ V.subtype c = h.symm t ∧
      π b = σ (π a) ∧ π c = σ.symm (π a)) :
    ∀ t ∈ Algebra.adjoin ℤ (s : Set A), ∃ a b c : V,
      V.subtype a = t ∧ V.subtype b = h t ∧ V.subtype c = h.symm t ∧
      π b = σ (π a) ∧ π c = σ.symm (π a) := by
  intro t ht
  induction ht using Algebra.adjoin_induction with
  | mem t ht => exact hs t ht
  | algebraMap n => exact ⟨n,n,n,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,c,ha,hb,hc,hp,hq⟩ := hx
    obtain ⟨a',b',c',ha',hb',hc',hp',hq'⟩ := hy
    refine ⟨a+a',b+b',c+c',?_⟩
    simp only [map_add,ha,hb,hc,hp,hq,ha',hb',hc',hp',hq',and_self]
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,c,ha,hb,hc,hp,hq⟩ := hx
    obtain ⟨a',b',c',ha',hb',hc',hp',hq'⟩ := hy
    refine ⟨a*a',b*b',c*c',?_⟩
    simp only [map_mul,ha,hb,hc,hp,hq,ha',hb',hc',hp',hq',and_self]

end ArithmeticExpansions

open ArithmeticExpansions CompatibleFrobenius Ideal NumberField

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  unfold OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4
  intro K L fL nL gL j s
  letI : Algebra L A := j.toAlgebra
  letI : IsScalarTower ℚ L A := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap ℚ A t = j (algebraMap ℚ L t)
    simp
  choose n x hn hx using denominators
  obtain ⟨B,hB⟩ := CompatibleFrobenius.unramified L
  refine ⟨max B (s.sup n), ?_⟩
  intro q hq hbig Q hQ hover hfin g
  letI : Fact q.Prime := ⟨hq⟩
  let p : Ideal ℤ := span {(q:ℤ)}
  haveI : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  haveI : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 A) Q
  haveI : P.IsPrime := hP.isPrime
  haveI : P.LiesOver p := Ideal.LiesOver.trans P Q p
  obtain ⟨h,hf⟩ := CompatibleFrobenius.lift hq P
  have hr : h.restrictNormal L = g := by
    apply mul_inv_eq_one.mp
    apply hB q (by omega) Q
    have hc := CompatibleFrobenius.restrict L hf
    rw [← P.over_def Q] at hc
    exact IsArithFrobAt.mul_inv_mem_inertia hc
      (IsArithFrobAt.arithFrobAt ℤ Gal(L/ℚ) Q)
  have hj (t : L) : h (j t) = j (g t) := by
    change h (algebraMap L A t) = algebraMap L A (g t)
    rw [← hr, AlgEquiv.restrictNormal_commutes]
  obtain ⟨V,r,hval,hres⟩ := centred P
  let k := AlgebraicClosure (IsLocalRing.ResidueField V)
  let π : V →+* k :=
    (algebraMap (IsLocalRing.ResidueField V) k).comp (IsLocalRing.residue V)
  have hz (y : 𝓞 A) (hy : y ∈ P) : π (r y) = 0 := by
    unfold π
    rw [RingHom.comp_apply, hres _ hy, map_zero]

  have hπ (y : V) (hy : π y ≠ 0) : IsUnit y := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro h0
    apply hy
    unfold π
    rw [RingHom.comp_apply, h0, map_zero]
  haveI : CharP k q := by
    apply (CharP.charP_iff_prime_eq_zero hq).mpr
    have hqp : (q : ℤ) ∈ P.under ℤ := by
      rw [← P.over_def p]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hqP : (q : 𝓞 A) ∈ P := by
      rw [Ideal.mem_under] at hqp
      simpa using hqp
    simpa using hz _ hqP
  let σ := frobeniusEquiv k q
  have hp (y : 𝓞 A) : π (r (h • y)) = σ (π (r y)) := by
    have hc : h • y - y ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := hf y
    rw [← P.over_def p] at hc
    unfold p at hc
    rw [Int.card_ideal_quot] at hc
    have hx' := hz _ hc
    rw [map_sub, map_pow, map_sub, map_pow, sub_eq_zero] at hx'
    exact hx'
  haveI : NeZero q := ⟨hq.ne_zero⟩
  haveI : NeZero (q : A) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  obtain ⟨z,hz'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A q
  have hζ : IsPrimitiveRoot (r hz'.toInteger) q := by
    apply IsPrimitiveRoot.of_map_of_injective (f := V.subtype) _ V.subtype_injective
    rw [hval]
    exact hz'
  refine ⟨k,inferInstance,inferInstance,σ,V,π,r hz'.toInteger,h.toRingEquiv,
    hζ,fun _ => rfl,hj,?_⟩
  apply ArithmeticExpansions.extend V π σ h s
  intro t ht
  have htn : n t < q := lt_of_le_of_lt (Finset.le_sup (f := n) ht)
    ((le_max_right _ _).trans_lt hbig)
  exact generators V r hval π hπ σ h hp t (n t) (x t) (hn t) htn (hx t)

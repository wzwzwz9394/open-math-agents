import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! The exponent-three Artin map is equivariant by uniqueness of arithmetic Frobenius. -/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1

open NumberField
open scoped nonZeroDivisors


set_option maxHeartbeats 1200000 in
private def mapNonzeroIdeal {R : Type} [CommRing R] [IsDomain R] (s : R ≃+* R) :
    (Ideal R)⁰ →* (Ideal R)⁰ where
  toFun I := ⟨I.val.map s.toRingHom, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp I.prop)
      ((Ideal.map_eq_bot_iff_of_injective s.injective).mp h))⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Ideal R).map s.toRingHom = 1
    rw [Ideal.one_eq_top]
    exact Ideal.map_top s.toRingHom
  map_mul' I J := by
    apply Subtype.ext
    change (I.val * J.val).map s.toRingHom = I.val.map s.toRingHom * J.val.map s.toRingHom
    exact Ideal.map_mul s.toRingHom I.val J.val

private def Unramified {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] : Prop :=
  ∀ (p : Ideal (RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
    ∀ (P : Ideal (RingOfIntegers L)) [P.IsPrime], P.LiesOver p →
      Algebra.IsUnramifiedAt (RingOfIntegers F) P

private def ArithmeticArtin {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] (artin : ClassGroup (RingOfIntegers F) →* (L ≃ₐ[F] L)) : Prop :=
  ∀ (p : (Ideal (RingOfIntegers F))⁰), p.val.IsPrime →
    ∀ (P : Ideal (RingOfIntegers L)), P.IsPrime → P.LiesOver p.val →
      (RingOfIntegers.mapAlgHom (artin (ClassGroup.mk0 p))).IsArithFrobAt P

/-- The exponent-three Hilbert class field is normal over the fixed field of the
base automorphisms and has the arithmetic Artin map with kernel the cubes. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : IsScalarTower ℚ F L) (_ : IsGalois F L)
      (artin : ClassGroup (RingOfIntegers F) →* (L ≃ₐ[F] L)),
      Function.Surjective artin ∧
      artin.ker = (powMonoidHom 3 : ClassGroup (RingOfIntegers F) →*
        ClassGroup (RingOfIntegers F)).range ∧
      (∀ (p : Ideal (RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
        ∀ (P : Ideal (RingOfIntegers L)) [P.IsPrime], P.LiesOver p →
          Algebra.IsUnramifiedAt (RingOfIntegers F) P) ∧
      (∀ (p : (Ideal (RingOfIntegers F))⁰), p.val.IsPrime →
        ∀ (P : Ideal (RingOfIntegers L)), P.IsPrime → P.LiesOver p.val →
          (RingOfIntegers.mapAlgHom (artin (ClassGroup.mk0 p))).IsArithFrobAt P) ∧
      Normal (IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[ℚ] F))) L

/-- Normality over the fixed field extends each automorphism of the base. -/
def H2 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    [IsScalarTower ℚ F L],
    Normal (IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[ℚ] F))) L →
    ∀ σ : F ≃ₐ[ℚ] F, ∃ ρ : L ≃ₐ[ℚ] L,
      ∀ x : F, ρ (algebraMap F L x) = algebraMap F L (σ x)

/-- Arithmetic Frobenius at an unramified prime determines a field automorphism. -/
def H3 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (P : Ideal (RingOfIntegers L)) [P.IsPrime],
    Algebra.IsUnramifiedAt (RingOfIntegers F) P →
    ∀ a b : L ≃ₐ[F] L,
      (RingOfIntegers.mapAlgHom a).IsArithFrobAt P →
      (RingOfIntegers.mapAlgHom b).IsArithFrobAt P → a = b

section

private def conjugateAut {F L : Type} [Field F] [Field L] [NumberField F]
    [NumberField L] [Algebra F L]
    (σ : F ≃ₐ[ℚ] F) (ρ : L ≃ₐ[ℚ] L)
    (hρ : ∀ x : F, ρ (algebraMap F L x) = algebraMap F L (σ x)) :
    (L ≃ₐ[F] L) →* (L ≃ₐ[F] L) where
  toFun a :=
    { ρ.symm.toRingEquiv.trans (a.toRingEquiv.trans ρ.toRingEquiv) with
      commutes' := fun x => by
        have hsym : ρ.symm (algebraMap F L x) = algebraMap F L (σ.symm x) :=
          ρ.symm_apply_eq.mpr (by rw [hρ, σ.apply_symm_apply])
        change ρ (a (ρ.symm (algebraMap F L x))) = algebraMap F L x
        rw [hsym, a.commutes, hρ, σ.apply_symm_apply] }
  map_one' := by ext x; exact ρ.apply_symm_apply x
  map_mul' a b := by
    ext x
    change ρ (a (b (ρ.symm x))) = ρ (a (ρ.symm (ρ (b (ρ.symm x)))))
    rw [ρ.symm_apply_apply]

set_option maxHeartbeats 1200000 in
private theorem artin_conjugate (huniq : H3) {F L : Type}
    [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (artin : ClassGroup (RingOfIntegers F) →* (L ≃ₐ[F] L))
    (hu : Unramified (F := F) (L := L)) (ha : ArithmeticArtin artin)
    (σ : F ≃ₐ[ℚ] F) (ρ : L ≃ₐ[ℚ] L)
    (hρ : ∀ x : F, ρ (algebraMap F L x) = algebraMap F L (σ x))
    (I : (Ideal (RingOfIntegers F))⁰) :
    conjugateAut σ ρ hρ (artin (ClassGroup.mk0 I)) =
      artin (ClassGroup.mk0 (mapNonzeroIdeal (RingOfIntegers.mapRingEquiv σ.toRingEquiv) I)) := by
  let s := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let r := RingOfIntegers.mapRingEquiv ρ.toRingEquiv
  let f := (conjugateAut σ ρ hρ).comp (artin.comp ClassGroup.mk0)
  let g := artin.comp (ClassGroup.mk0.comp (mapNonzeroIdeal s))
  change f I = g I
  have hprime : ∀ p : (Ideal (RingOfIntegers F))⁰, p.val.IsPrime → f p = g p := by
    intro p hp
    let q := mapNonzeroIdeal s p
    have hp0 : p.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp p.prop
    letI : p.val.IsPrime := hp
    haveI : p.val.IsMaximal := hp.isMaximal hp0
    obtain ⟨P, hP, hPp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := RingOfIntegers L) p.val
    letI : P.LiesOver p.val := hPp
    haveI : P.IsPrime := hP.isPrime
    let Q := P.map r.toRingHom
    haveI hQ : Q.IsPrime := Ideal.map_isPrime_of_equiv r
    have hq : q.val.IsPrime := Ideal.map_isPrime_of_equiv s
    have hrcomm (x : RingOfIntegers F) :
        r (algebraMap (RingOfIntegers F) (RingOfIntegers L) x) =
        algebraMap (RingOfIntegers F) (RingOfIntegers L) (s x) :=
      RingOfIntegers.ext (hρ (x : F))
    have hQunder : Q.under (RingOfIntegers F) = q.val := by
      ext x
      change algebraMap (RingOfIntegers F) (RingOfIntegers L) x ∈ P.map r.toRingHom ↔
        x ∈ p.val.map s.toRingHom
      have hrmap : P.map r.toRingHom = P.comap r.symm :=
        Ideal.map_comap_of_equiv (I := P) r
      have hsmap : p.val.map s.toRingHom = p.val.comap s.symm :=
        Ideal.map_comap_of_equiv (I := p.val) s
      rw [hrmap, hsmap]
      change r.symm (algebraMap (RingOfIntegers F) (RingOfIntegers L) x) ∈ P ↔
        s.symm x ∈ p.val
      rw [show r.symm (algebraMap (RingOfIntegers F) (RingOfIntegers L) x) =
          algebraMap (RingOfIntegers F) (RingOfIntegers L) (s.symm x) from
        r.symm_apply_eq.mpr (by rw [hrcomm, s.apply_symm_apply])]
      exact (Ideal.mem_of_liesOver P p.val (s.symm x)).symm
    have hQq : Q.LiesOver q.val := ⟨hQunder.symm⟩
    have hcard : Nat.card (RingOfIntegers F ⧸ p.val) =
        Nat.card (RingOfIntegers F ⧸ q.val) :=
      Nat.card_congr (Ideal.quotientEquiv p.val q.val s rfl).toEquiv
    apply huniq F L Q (hu q.val hq (mem_nonZeroDivisors_iff_ne_zero.mp q.prop) Q hQq)
      (f p) (g p) _ (ha q hq Q hQ hQq)
    intro x
    have hx := ha p hp P inferInstance hPp (r.symm x)
    rw [← Ideal.over_def P p.val, hcard] at hx
    have hm := Ideal.mem_map_of_mem r.toRingHom hx
    rw [map_sub, map_pow] at hm
    change r ((RingOfIntegers.mapAlgHom (artin (ClassGroup.mk0 p))) (r.symm x)) -
      r (r.symm x) ^ Nat.card (RingOfIntegers F ⧸ q.val) ∈ Q at hm
    rw [r.apply_symm_apply] at hm
    change (RingOfIntegers.mapAlgHom (f p)) x - x ^
      Nat.card (RingOfIntegers F ⧸ Q.under (RingOfIntegers F)) ∈ Q
    rw [hQunder]
    exact hm
  have hall : ∀ J : Ideal (RingOfIntegers F), ∀ hJ : J ≠ 0,
      f ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ =
        g ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => (h rfl).elim
    | h₂ J hJ =>
      have h : J = 1 := by
        rw [Ideal.one_eq_top]
        exact Ideal.isUnit_iff.mp hJ
      subst J
      intro h
      change f 1 = g 1
      simp
    | h₃ J p hJ hp ih =>
      intro h
      let a : (Ideal (RingOfIntegers F))⁰ := ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero⟩
      let b : (Ideal (RingOfIntegers F))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩
      change f (a * b) = g (a * b)
      rw [map_mul, map_mul, hprime a ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp), ih hJ]
  exact hall I.val (mem_nonZeroDivisors_iff_ne_zero.mp I.prop)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro h₁ h₂ h₃ F _ _
  obtain ⟨L, fL, nL, aL, tower, gal, artin, hsurj, hker, hu, ha, hnormal⟩ := h₁ F
  letI := fL
  letI := nL
  letI := aL
  letI := tower
  letI := gal
  refine ⟨L, fL, nL, aL, tower, gal, artin, hsurj, hker, ?_, ?_⟩
  · intro p hp hp0 P hP hPp
    letI := hP
    letI := hu p hp hp0 P hPp
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  · intro σ
    obtain ⟨ρ, hρ⟩ := h₂ F L hnormal σ
    refine ⟨ρ, hρ, ?_⟩
    intro I y
    have h := DFunLike.congr_fun (artin_conjugate h₃ artin hu ha σ ρ hρ I) (ρ y)
    change ρ (artin (ClassGroup.mk0 I) (ρ.symm (ρ y))) = _ at h
    rw [ρ.symm_apply_apply] at h
    exact h

end

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1

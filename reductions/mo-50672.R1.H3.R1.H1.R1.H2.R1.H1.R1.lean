import OMAReductions.R_mo_50672_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1

private def points (p : ℕ) [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] (left right : A →+* B) (I : Ideal B) (n : ℕ) :
    Set (B →+* AlgebraicClosure (ZMod p)) :=
  {u | I ≤ RingHom.ker u ∧ ∀ a, u (right a) = (u (left a)) ^ (p ^ n)}

private def RationalAt (a : ℕ → ℚ) (start : ℕ) : Prop :=
  ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
    den.toPowerSeries * PowerSeries.mk (fun n => a (start + n)) = num.toPowerSeries

-- Positive-dimensional integral affine correspondences with two dominant projections.
-- Compare Shuddhodan, arXiv 1901.02827v3, Theorem 1.0.3 and Lemma 5.1.2.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.FiniteType (ZMod p) A] [Algebra.FiniteType (ZMod p) B]
    (left right : A →ₐ[ZMod p] B), Function.Injective left → Function.Injective right →
    right.toRingHom.QuasiFinite → Infinite A →
    ∃ start : ℕ,
      (∀ n ≥ start, (points p left.toRingHom right.toRingHom ⊥ n).Finite) ∧
      RationalAt (fun n => ((points p left.toRingHom right.toRingHom ⊥ n).ncard : ℚ)) start

def H2 : Prop :=
  ∀ (a b c : ℕ → ℚ) (start : ℕ), RationalAt a start → RationalAt b start →
    RationalAt c start → RationalAt (fun n => a n + b n - c n) start

section

private def Good {α : Type} (F : ℕ → Set α) : Prop :=
  ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
    RationalAt (fun n => ((F n).ncard : ℚ)) start

private theorem rational_shift_one (a : ℕ → ℚ) (num den : Polynomial ℚ)
    (h : den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries) :
    ∃ r : Polynomial ℚ,
      den.toPowerSeries * PowerSeries.mk (fun n => a (n + 1)) = r.toPowerSeries := by
  let T := PowerSeries.mk (fun n => a (n + 1))
  have hsplit : PowerSeries.mk a = PowerSeries.X * T + PowerSeries.C (a 0) := by
    simpa only [PowerSeries.coeff_mk, PowerSeries.constantCoeff_mk, T] using
      PowerSeries.eq_X_mul_shift_add_const (PowerSeries.mk a)
  let P := num - den * Polynomial.C (a 0)
  have he : (P : PowerSeries ℚ) = PowerSeries.X * ((den : PowerSeries ℚ) * T) := by
    change (den : PowerSeries ℚ) * PowerSeries.mk a = (num : PowerSeries ℚ) at h
    rw [hsplit, mul_add] at h
    change ((num - den * Polynomial.C (a 0) : Polynomial ℚ) : PowerSeries ℚ) = _
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, ← h]
    ring
  have h0 : P.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe, he, PowerSeries.coeff_zero_X_mul]
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
  rw [hr, Polynomial.coe_mul, Polynomial.coe_X] at he
  exact ⟨r, (mul_left_cancel₀ PowerSeries.X_ne_zero he).symm⟩

private theorem rational_shift (a : ℕ → ℚ) (num den : Polynomial ℚ)
    (h : den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries) (k : ℕ) :
    ∃ r : Polynomial ℚ,
      den.toPowerSeries * PowerSeries.mk (fun n => a (k + n)) = r.toPowerSeries := by
  induction k with
  | zero => exact ⟨num, by simpa only [Nat.zero_add] using h⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := rational_shift_one (fun n => a (k + n)) r den hr
    have hn : (fun n => a (k + (n + 1))) = (fun n => a (k + 1 + n)) := by
      funext n
      congr 1
      omega
    exact ⟨r', by simpa only [Nat.succ_eq_add_one, hn] using hr'⟩

private theorem rationalAt_mono {a : ℕ → ℚ} {start stop : ℕ}
    (h : RationalAt a start) (hst : start ≤ stop) : RationalAt a stop := by
  obtain ⟨num, den, hd, he⟩ := h
  obtain ⟨r, hr⟩ := rational_shift (fun n => a (start + n)) num den he (stop - start)
  refine ⟨r, den, hd, ?_⟩
  simpa only [← Nat.add_assoc, Nat.add_sub_of_le hst] using hr

private theorem good_union {α : Type} (closure : H2) (A B : ℕ → Set α)
    (ha : Good A) (hb : Good B) (hc : Good (fun n => A n ∩ B n)) :
    Good (fun n => A n ∪ B n) := by
  obtain ⟨a, hfa, hra⟩ := ha
  obtain ⟨b, hfb, hrb⟩ := hb
  obtain ⟨c, _, hrc⟩ := hc
  let d := max a (max b c)
  have had : a ≤ d := le_max_left _ _
  have hbd : b ≤ d := (le_max_left b c).trans (le_max_right _ _)
  have hcd : c ≤ d := (le_max_right b c).trans (le_max_right _ _)
  refine ⟨d, fun n hn => (hfa n (had.trans hn)).union (hfb n (hbd.trans hn)), ?_⟩
  have hc' (n : ℕ) : ((A (d + n) ∪ B (d + n)).ncard : ℚ) =
        (A (d + n)).ncard + (B (d + n)).ncard - (A (d + n) ∩ B (d + n)).ncard := by
    have hdn : d ≤ d + n := Nat.le_add_right _ _
    apply eq_sub_of_add_eq
    exact_mod_cast Set.ncard_union_add_ncard_inter _ _
      (hfa _ (had.trans hdn)) (hfb _ (hbd.trans hdn))
  obtain ⟨num, den, hd, he⟩ := closure
    (fun n => ((A n).ncard : ℚ)) (fun n => ((B n).ncard : ℚ))
    (fun n => ((A n ∩ B n).ncard : ℚ)) d
    (rationalAt_mono hra had) (rationalAt_mono hrb hbd) (rationalAt_mono hrc hcd)
  exact ⟨num, den, hd, by simpa only [hc'] using he⟩

private theorem good_empty {α : Type} : Good (fun _ => (∅ : Set α)) := by
  refine ⟨0, fun _ _ => Set.finite_empty, 0, 1, by simp, ?_⟩
  rw [Polynomial.coe_one, one_mul, Polynomial.coe_zero]
  ext n
  simp

private noncomputable def quotientPoints (p : ℕ) [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] (left right : A →+* B) (I : Ideal B) (n : ℕ) :
    points p left right I n ≃
      points p ((Ideal.Quotient.mk I).comp left) ((Ideal.Quotient.mk I).comp right) ⊥ n := by
  let j := Ideal.Quotient.mk I
  refine {
    toFun := fun u => ⟨Ideal.Quotient.lift I u.1 (fun _ hb => u.2.1 hb), bot_le, u.2.2⟩
    invFun := fun v => ⟨v.1.comp j, ?_, v.2.2⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro b hb
    change v.1 (j b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  · intro u
    exact Subtype.ext (RingHom.ext fun _ => rfl)
  · intro v
    apply Subtype.ext
    apply RingHom.ext
    intro b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    rfl

private theorem injective_lift (p : ℕ) [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →ₐ[ZMod p] B) (J : Ideal A) (hJ : RingHom.ker f.toRingHom = J)
    (hz : ∀ a : A, a ∈ J → f a = 0) :
    Function.Injective (Ideal.Quotient.liftₐ J f hz) := by
  intro a b he
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change f x = f y at he
  apply Ideal.Quotient.eq.mpr
  rw [← hJ, RingHom.mem_ker]
  change f (x - y) = 0
  rw [map_sub, he, sub_self]

private theorem periodic_rational (a : ℕ → ℚ) (d : ℕ) (hd : 0 < d)
    (ha : ∀ n, a (n + d) = a n) :
    ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
      den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries := by
  let F := PowerSeries.mk a
  refine ⟨PowerSeries.trunc d F, 1 - Polynomial.X ^ d, ?_, ?_⟩
  · simp [Polynomial.coeff_X_pow, Nat.ne_of_lt hd]
  · change ((1 - Polynomial.X ^ d : Polynomial ℚ) : PowerSeries ℚ) * F =
      ((PowerSeries.trunc d F : Polynomial ℚ) : PowerSeries ℚ)
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
      sub_mul, one_mul]
    apply PowerSeries.ext
    intro n
    rw [map_sub, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases h : d ≤ n
    · have he : a n = a (n - d) := by
        simpa only [Nat.sub_add_cancel h] using ha (n - d)
      simp [h, Nat.not_lt.mpr h, F, he]
    · simp [h, Nat.lt_of_not_ge h]

private theorem good_finite_base (p : ℕ) [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Finite A] [IsDomain B] [Algebra (ZMod p) B]
    (left right : A →+* B) (hr : right.QuasiFinite) :
    Good (points p left right ⊥) := by
  classical
  let : Algebra A B := right.toAlgebra
  let : Algebra.QuasiFinite A B := hr.toAlgebra
  let : IsArtinianRing A := isArtinian_of_finite
  let : Module.Finite A B := Module.Finite.of_quasiFinite
  let : Finite B := Module.finite_of_finite A
  let : Fintype B := Fintype.ofFinite B
  let : Field B := Fintype.fieldOfDomain B
  let : Module.Finite (ZMod p) B := Module.Finite.of_finite
  let K := AlgebraicClosure (ZMod p)
  let d := Module.finrank (ZMod p) B
  have hd : 0 < d := Module.finrank_pos
  have hc : Fintype.card B = p ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hpow (u : B →+* K) (b : B) : u b ^ (p ^ d) = u b := by
    have hb := FiniteField.pow_card b
    rw [hc] at hb
    rw [← map_pow, hb]
  have hq : 1 < p ^ d := one_lt_pow₀ (Fact.out : p.Prime).one_lt hd.ne'
  let P : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
  have hP : P ≠ 0 := by
    intro he
    have h := congrArg (fun Q : Polynomial K => Q.coeff (p ^ d)) he
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, hq.ne] at h
  let E := {a : K | Polynomial.IsRoot P a}
  let : Finite E := Polynomial.finite_setOfPred_isRoot hP
  have hroot (u : B →+* K) (b : B) : u b ∈ E := by
    change P.eval (u b) = 0
    simp [P, hpow]
  let f (u : B →+* K) (b : B) : E := ⟨u b, hroot u b⟩
  let : Finite (B →+* K) := Finite.of_injective f (fun u v he =>
    RingHom.ext fun b => congrArg (fun g : B → E => (g b).1) he)
  have hperiod (n : ℕ) : points p left right ⊥ (n + d) = points p left right ⊥ n := by
    have h (u : B →+* K) (b : B) : u b ^ (p ^ (n + d)) = u b ^ (p ^ n) := by
      rw [Nat.add_comm n d, pow_add, pow_mul, hpow]
    ext u
    simp only [points, Set.mem_ofPred_eq, h]
  refine ⟨0, fun _ _ => Set.toFinite _, ?_⟩
  simpa only [RationalAt, Nat.zero_add] using
    periodic_rational (fun n => ((points p left right ⊥ n).ncard : ℚ)) d hd
      (fun n => by rw [hperiod])

private theorem good_quotient (domain : H1) (p : ℕ) [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.FiniteType (ZMod p) A] [Algebra.FiniteType (ZMod p) B]
    (left right : A →ₐ[ZMod p] B) (hr : right.toRingHom.QuasiFinite)
    (I : Ideal B) [I.IsPrime]
    (he : I.comap left.toRingHom = I.comap right.toRingHom) :
    Good (points p left.toRingHom right.toRingHom I) := by
  let j := Ideal.Quotient.mkₐ (ZMod p) I
  let l := j.comp left
  let r := j.comp right
  let J := I.comap left.toRingHom
  let : J.IsPrime := Ideal.IsPrime.comap left.toRingHom
  let e := Ideal.Quotient.mkₐ (ZMod p) J
  let : Algebra.FiniteType (ZMod p) (A ⧸ J) :=
    Algebra.FiniteType.of_surjective e Ideal.Quotient.mk_surjective
  let : Algebra.FiniteType (ZMod p) (B ⧸ I) :=
    Algebra.FiniteType.of_surjective j Ideal.Quotient.mk_surjective
  have hlker : RingHom.ker l.toRingHom = J := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  have hrker : RingHom.ker r.toRingHom = J := by
    rw [show J = I.comap right.toRingHom from he]
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  have hlzero (a : A) (ha : a ∈ J) : l a = 0 := by
    change a ∈ RingHom.ker l.toRingHom
    rwa [hlker]
  have hrzero (a : A) (ha : a ∈ J) : r a = 0 := by
    change a ∈ RingHom.ker r.toRingHom
    rwa [hrker]
  let l' := Ideal.Quotient.liftₐ J l hlzero
  let r' := Ideal.Quotient.liftₐ J r hrzero
  have hrcomp : (r'.comp e) = r := Ideal.Quotient.liftₐ_comp J r hrzero
  have hr' : r'.toRingHom.QuasiFinite := by
    apply RingHom.QuasiFinite.of_comp (g := e.toRingHom)
    change (r'.comp e).toRingHom.QuasiFinite
    rw [hrcomp]
    exact (RingHom.QuasiFinite.of_finite
      (RingHom.Finite.of_surjective j.toRingHom Ideal.Quotient.mk_surjective)).comp hr
  have hgood : Good (points p l'.toRingHom r'.toRingHom ⊥) := by
    rcases finite_or_infinite (A ⧸ J) with hf | hi
    · let : Finite (A ⧸ J) := hf
      exact good_finite_base p l'.toRingHom r'.toRingHom hr'
    · exact domain p (A ⧸ J) (B ⧸ I) l' r'
        (injective_lift p l J hlker hlzero) (injective_lift p r J hrker hrzero) hr' hi
  obtain ⟨start, hfin, hrat⟩ := hgood
  have hpoints (n : ℕ) :
      points p l.toRingHom r.toRingHom ⊥ n = points p l'.toRingHom r'.toRingHom ⊥ n := by
    ext u
    simp only [points, Set.mem_ofPred_eq, bot_le, true_and]
    constructor
    · intro hu a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hu b
    · intro hu a
      exact hu (e a)
  have equiv (n : ℕ) : points p left.toRingHom right.toRingHom I n ≃
      points p l'.toRingHom r'.toRingHom ⊥ n :=
    (quotientPoints p left.toRingHom right.toRingHom I n).trans (Equiv.setCongr (hpoints n))
  refine ⟨start, fun n hn => ?_, ?_⟩
  · let := (hfin n hn).to_subtype
    exact Finite.of_injective (equiv n) (equiv n).injective
  · have hn (n : ℕ) : (points p left.toRingHom right.toRingHom I n).ncard =
          (points p l'.toRingHom r'.toRingHom ⊥ n).ncard :=
      Set.ncard_congr' (equiv n)
    simpa only [← hn] using hrat

private theorem good_points (domain : H1) (closure : H2)
    (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.FiniteType (ZMod p) A] [Algebra.FiniteType (ZMod p) B]
    (left right : A →ₐ[ZMod p] B) (hr : right.toRingHom.QuasiFinite)
    (I : Ideal B) : Good (points p left.toRingHom right.toRingHom I) := by
  classical
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (ZMod p) B
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    let P := points p left.toRingHom right.toRingHom
    have singleton_le_ker (u : B →+* AlgebraicClosure (ZMod p)) (t : B) :
        I ⊔ Ideal.span {t} ≤ RingHom.ker u ↔ I ≤ RingHom.ker u ∧ u t = 0 := by
      rw [sup_le_iff, Ideal.span_le, Set.singleton_subset_iff]
      rfl
    have strict (t : B) (ht : t ∉ I) : I < I ⊔ Ideal.span {t} := by
      have hle : Ideal.span ({t} : Set B) ≤ I ⊔ Ideal.span {t} := le_sup_right
      have hmem : t ∈ I ⊔ Ideal.span {t} := hle (Ideal.mem_span_singleton_self t)
      exact lt_of_le_of_ne le_sup_left (fun h => ht (h.symm ▸ hmem))
    have restrict (t : B) (ht : t ∉ I) (hz : ∀ n u, u ∈ P I n → u t = 0) :
        Good (P I) := by
      have he : P I = P (I ⊔ Ideal.span {t}) := by
        funext n
        ext u
        change (I ≤ RingHom.ker u ∧ _) ↔ (I ⊔ Ideal.span {t} ≤ RingHom.ker u ∧ _)
        rw [singleton_le_ker]
        exact ⟨fun h => ⟨⟨h.1, hz n u h⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [he]
      exact ih _ (strict t ht)
    by_cases hp : I.IsPrime
    · let : I.IsPrime := hp
      by_cases hlr : I.comap left.toRingHom ≤ I.comap right.toRingHom
      · by_cases hrl : I.comap right.toRingHom ≤ I.comap left.toRingHom
        · exact good_quotient domain p left right hr I (le_antisymm hlr hrl)
        · obtain ⟨a, ha, hb⟩ := Set.not_subset.mp hrl
          apply restrict (left a) hb
          intro n u hu
          exact eq_zero_of_pow_eq_zero ((hu.2 a).symm.trans (hu.1 ha))
      · obtain ⟨a, ha, hb⟩ := Set.not_subset.mp hlr
        apply restrict (right a) hb
        intro n u hu
        have hpow : u (right a) = (u (left a)) ^ (p ^ n) := hu.2 a
        rw [hpow, show u (left a) = 0 from hu.1 ha,
          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · rcases Ideal.not_isPrime_iff.mp hp with ht | ⟨x, hx, y, hy, hxy⟩
      · have hzero : P I = fun _ => ∅ := by
          funext n
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro u hu
          have h : u 1 = 0 := hu.1 (ht.symm ▸ (show (1 : B) ∈ (⊤ : Ideal B) from trivial))
          exact one_ne_zero ((map_one u).symm.trans h)
        rw [show points p left.toRingHom right.toRingHom I = P I from rfl, hzero]
        exact good_empty
      · let J := I ⊔ Ideal.span {x}
        let L := I ⊔ Ideal.span {y}
        have hIJ : I < J := strict x hx
        have hIL : I < L := strict y hy
        have hIJL : I < J ⊔ L := hIJ.trans_le le_sup_left
        have heInter : (fun n => P J n ∩ P L n) = P (J ⊔ L) := by
          funext n
          ext u
          simp only [P, Set.mem_inter_iff, points, Set.mem_ofPred_eq, sup_le_iff]
          tauto
        have heUnion : (fun n => P J n ∪ P L n) = P I := by
          funext n
          ext u
          simp only [P, Set.mem_union, points, Set.mem_ofPred_eq, J, L, singleton_le_ker]
          constructor
          · tauto
          · rintro ⟨hI, he⟩
            have hm : u (x * y) = 0 := hI hxy
            rw [map_mul, mul_eq_zero] at hm
            tauto
        rw [show points p left.toRingHom right.toRingHom I = P I from rfl, ← heUnion]
        apply good_union closure _ _ (ih J hIJ) (ih L hIL)
        rw [heInter]
        exact ih (J ⊔ L) hIJL

end

theorem main : H1 → H2 → OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro domain closure p hp A B hA hB algA algB ftA ftB left right hright
  obtain ⟨start, _, hrat⟩ := good_points domain closure p left right hright ⊥
  have hP (n : ℕ) : points p left.toRingHom right.toRingHom ⊥ n =
      {u : B →+* AlgebraicClosure (ZMod p) | ∀ a : A,
        u (right a) = (u (left a)) ^ (p ^ n)} := by
    ext u
    exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩
  obtain ⟨num, den, hd, he⟩ := hrat
  exact ⟨start, num, den, hd, by simpa only [hP] using he⟩

end OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1

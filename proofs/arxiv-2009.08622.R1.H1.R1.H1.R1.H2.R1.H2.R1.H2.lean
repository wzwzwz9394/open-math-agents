import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Polynomial
open OMA.S_arxiv_2009_08622

namespace Arxiv200908622SUnits

/-! ### Part 1: Formal derivative `d/dT` on `RatFunc ℚ` and `AdjoinRoot h` -/

private noncomputable def derK (x : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (x.num.derivative * x.denom - x.num * x.denom.derivative) /
    (algebraMap ℚ[X] (RatFunc ℚ) x.denom) ^ 2

private lemma derK_div {a b : ℚ[X]} (hb : b ≠ 0) :
    derK (algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b) =
      algebraMap ℚ[X] (RatFunc ℚ) (a.derivative * b - a * b.derivative) /
        (algebraMap ℚ[X] (RatFunc ℚ) b) ^ 2 := by
  set x : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b
  have hden_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hι_inj : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hbK : algebraMap ℚ[X] (RatFunc ℚ) b ≠ 0 :=
    fun h0 => hb (hι_inj (h0.trans (map_zero _).symm))
  have hdK : algebraMap ℚ[X] (RatFunc ℚ) x.denom ≠ 0 :=
    fun h0 => hden_ne (hι_inj (h0.trans (map_zero _).symm))
  have hcross : a * x.denom = x.num * b := by
    apply hι_inj
    have hx := RatFunc.num_div_denom x
    have hx' : algebraMap ℚ[X] (RatFunc ℚ) x.num / algebraMap ℚ[X] (RatFunc ℚ) x.denom =
        algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b := hx
    rw [div_eq_div_iff hdK hbK] at hx'
    rw [map_mul, map_mul, hx']
  have hder := congrArg Polynomial.derivative hcross
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hder
  have hpoly : (x.num.derivative * x.denom - x.num * x.denom.derivative) * b ^ 2 =
      (a.derivative * b - a * b.derivative) * x.denom ^ 2 := by
    linear_combination -(b * x.denom) * hder +
      (b * x.denom.derivative + x.denom * b.derivative) * hcross
  have hpolyK := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly
  simp only [map_mul, map_pow] at hpolyK
  unfold derK
  rw [div_eq_div_iff (pow_ne_zero 2 hdK) (pow_ne_zero 2 hbK)]
  exact hpolyK

private lemma derK_add (x y : RatFunc ℚ) : derK (x + y) = derK x + derK y := by
  set nx := x.num
  set dx := x.denom
  set ny := y.num
  set dy := y.denom
  have hx : algebraMap ℚ[X] (RatFunc ℚ) nx / algebraMap ℚ[X] (RatFunc ℚ) dx = x := RatFunc.num_div_denom x
  have hy : algebraMap ℚ[X] (RatFunc ℚ) ny / algebraMap ℚ[X] (RatFunc ℚ) dy = y := RatFunc.num_div_denom y
  have hdx : dx ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : dy ≠ 0 := RatFunc.denom_ne_zero y
  have hι_inj : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hdxK : algebraMap ℚ[X] (RatFunc ℚ) dx ≠ 0 :=
    fun h0 => hdx (hι_inj (h0.trans (map_zero _).symm))
  have hdyK : algebraMap ℚ[X] (RatFunc ℚ) dy ≠ 0 :=
    fun h0 => hdy (hι_inj (h0.trans (map_zero _).symm))
  have hxy : x + y = algebraMap ℚ[X] (RatFunc ℚ) (nx * dy + ny * dx) /
      algebraMap ℚ[X] (RatFunc ℚ) (dx * dy) := by
    rw [← hx, ← hy, map_add, map_mul, map_mul, map_mul]
    field_simp [hdxK, hdyK]
  rw [hxy, derK_div (mul_ne_zero hdx hdy)]
  have h1 := derK_div (a := nx) hdx
  have h2 := derK_div (a := ny) hdy
  rw [hx] at h1; rw [hy] at h2
  rw [h1, h2]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hdxK, hdyK]
  ring

private lemma derK_mul (x y : RatFunc ℚ) : derK (x * y) = derK x * y + x * derK y := by
  set nx := x.num
  set dx := x.denom
  set ny := y.num
  set dy := y.denom
  have hx : algebraMap ℚ[X] (RatFunc ℚ) nx / algebraMap ℚ[X] (RatFunc ℚ) dx = x := RatFunc.num_div_denom x
  have hy : algebraMap ℚ[X] (RatFunc ℚ) ny / algebraMap ℚ[X] (RatFunc ℚ) dy = y := RatFunc.num_div_denom y
  have hdx : dx ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : dy ≠ 0 := RatFunc.denom_ne_zero y
  have hι_inj : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hdxK : algebraMap ℚ[X] (RatFunc ℚ) dx ≠ 0 :=
    fun h0 => hdx (hι_inj (h0.trans (map_zero _).symm))
  have hdyK : algebraMap ℚ[X] (RatFunc ℚ) dy ≠ 0 :=
    fun h0 => hdy (hι_inj (h0.trans (map_zero _).symm))
  have hxy : x * y = algebraMap ℚ[X] (RatFunc ℚ) (nx * ny) /
      algebraMap ℚ[X] (RatFunc ℚ) (dx * dy) := by
    rw [← hx, ← hy, map_mul, map_mul]
    field_simp [hdxK, hdyK]
  rw [hxy, derK_div (mul_ne_zero hdx hdy)]
  have h1 := derK_div (a := nx) hdx
  have h2 := derK_div (a := ny) hdy
  rw [hx] at h1; rw [hy] at h2
  rw [h1, h2, ← hx, ← hy]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hdxK, hdyK]
  ring

private lemma derK_zero : derK 0 = 0 := by
  have h := derK_add 0 0
  rw [add_zero] at h
  linear_combination -h

private lemma derK_rat (q : ℚ) : derK (q : RatFunc ℚ) = 0 := by
  have hq : (q : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (C q) /
      algebraMap ℚ[X] (RatFunc ℚ) (1 : ℚ[X]) := by
    rw [map_one, div_one]
    have hcomp : (algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C = algebraMap ℚ (RatFunc ℚ) :=
      RingHom.ext_rat _ _
    have := congrArg (fun f : ℚ →+* RatFunc ℚ => f q) hcomp
    rw [RingHom.comp_apply, eq_ratCast (algebraMap ℚ (RatFunc ℚ))] at this
    exact this.symm
  rw [hq, derK_div one_ne_zero]
  simp

private lemma derK_eq_zero_imp_rat {x : RatFunc ℚ} (h : derK x = 0) :
    ∃ q : ℚ, x = (q : RatFunc ℚ) := by
  have hden_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hι_inj : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hdK : algebraMap ℚ[X] (RatFunc ℚ) x.denom ≠ 0 :=
    fun h0 => hden_ne (hι_inj (h0.trans (map_zero _).symm))
  unfold derK at h
  rw [div_eq_zero_iff] at h
  have hnum0 : x.num.derivative * x.denom - x.num * x.denom.derivative = 0 := by
    apply hι_inj
    rw [map_zero]
    exact h.resolve_right (pow_ne_zero 2 hdK)
  have heq : x.num.derivative * x.denom = x.num * x.denom.derivative := sub_eq_zero.mp hnum0
  have hdvd : x.denom ∣ x.num * x.denom.derivative := ⟨x.num.derivative, by rw [← heq, mul_comm]⟩
  have hdvd_d : x.denom ∣ x.denom.derivative :=
    (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left hdvd
  have hder_den : x.denom.derivative = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_d hne
    have hlt : x.denom.derivative.natDegree < x.denom.natDegree :=
      Polynomial.natDegree_derivative_lt (fun hdeg0 => hne (Polynomial.derivative_eq_zero.mpr hdeg0))
    omega
  have hden_deg : x.denom.natDegree = 0 := Polynomial.derivative_eq_zero.mp hder_den
  rw [hder_den, mul_zero] at heq
  have hder_num : x.num.derivative = 0 := (mul_eq_zero.mp heq).resolve_right hden_ne
  have hnum_deg : x.num.natDegree = 0 := Polynomial.derivative_eq_zero.mp hder_num
  have hden_c : x.denom = C (x.denom.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hden_deg
  have hnum_c : x.num = C (x.num.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnum_deg
  have hc0_ne : x.denom.coeff 0 ≠ 0 := fun h0 => hden_ne (by rw [hden_c, h0, map_zero])
  refine ⟨x.num.coeff 0 / x.denom.coeff 0, ?_⟩
  have hcomp : (algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C = algebraMap ℚ (RatFunc ℚ) :=
    RingHom.ext_rat _ _
  have hC : ∀ r : ℚ, algebraMap ℚ[X] (RatFunc ℚ) (C r) = (r : RatFunc ℚ) := fun r => by
    have := congrArg (fun f : ℚ →+* RatFunc ℚ => f r) hcomp
    rw [RingHom.comp_apply, eq_ratCast (algebraMap ℚ (RatFunc ℚ))] at this
    exact this
  conv_lhs => rw [← RatFunc.num_div_denom x, hnum_c, hden_c]
  rw [hC, hC, Rat.cast_div]

private noncomputable def mapDerK (f : (RatFunc ℚ)[X]) : (RatFunc ℚ)[X] :=
  ∑ i ∈ f.support, monomial i (derK (f.coeff i))

private lemma coeff_mapDerK (f : (RatFunc ℚ)[X]) (k : ℕ) :
    (mapDerK f).coeff k = derK (f.coeff k) := by
  simp only [mapDerK, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro j _ hjk; rw [if_neg hjk]
    · intro h; exact (h hk).elim
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk, derK_zero]
    intro j hj; exact if_neg (fun hjk : j = k => hk (hjk ▸ hj))

private lemma mapDerK_add (f g : (RatFunc ℚ)[X]) : mapDerK (f + g) = mapDerK f + mapDerK g := by
  ext k; simp only [coeff_mapDerK, Polynomial.coeff_add, derK_add]

private lemma mapDerK_mul (f g : (RatFunc ℚ)[X]) :
    mapDerK (f * g) = mapDerK f * g + f * mapDerK g := by
  ext k
  rw [coeff_mapDerK, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → RatFunc ℚ),
      derK (∑ x ∈ s, F x) = ∑ x ∈ s, derK (F x) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [derK_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derK_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [derK_mul, coeff_mapDerK, coeff_mapDerK]

private lemma mapDerK_C (c : RatFunc ℚ) : mapDerK (C c) = C (derK c) := by
  ext k
  rw [coeff_mapDerK, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp [derK_zero]

/-! ### Part 2: `integralClosure ℚ (AdjoinRoot h)` is a `NumberField` for irreducible monic `h` -/

private lemma adjoinRoot_der_exists {h : (RatFunc ℚ)[X]} (hh_mon : h.Monic)
    (hh_irr : Irreducible h) :
    letI : Fact (Irreducible h) := ⟨hh_irr⟩
    ∃ D : AdjoinRoot h → AdjoinRoot h,
      (∀ x y, D (x + y) = D x + D y) ∧
      (∀ x y, D (x * y) = D x * y + x * D y) ∧
      (∀ c : RatFunc ℚ, D (AdjoinRoot.of h c) = AdjoinRoot.of h (derK c)) := by
  let _ : Fact (Irreducible h) := ⟨hh_irr⟩
  let K := RatFunc ℚ
  let L := AdjoinRoot h
  have hdeg_pos : 0 < h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    have h1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_mon hd0
    exact hh_irr.not_isUnit (h1 ▸ isUnit_one)
  have hder_ne : h.derivative ≠ 0 := by
    intro h0
    have := Polynomial.derivative_eq_zero.mp h0
    omega
  have hmk_der_ne : AdjoinRoot.mk h h.derivative ≠ 0 := by
    intro h0
    have hdvd : h ∣ h.derivative := AdjoinRoot.mk_eq_zero.mp h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hlt : h.derivative.natDegree < h.natDegree := Polynomial.natDegree_derivative_lt (by omega)
    omega
  let θ' : L := -(AdjoinRoot.mk h (mapDerK h)) / AdjoinRoot.mk h h.derivative
  let Dpoly : (RatFunc ℚ)[X] → L := fun f =>
    AdjoinRoot.mk h (mapDerK f) + AdjoinRoot.mk h f.derivative * θ'
  have hDpoly_add : ∀ f g : (RatFunc ℚ)[X], Dpoly (f + g) = Dpoly f + Dpoly g := by
    intro f g
    simp only [Dpoly, mapDerK_add, map_add]
    ring
  have hDpoly_mul : ∀ f g : (RatFunc ℚ)[X],
      Dpoly (f * g) = Dpoly f * AdjoinRoot.mk h g + AdjoinRoot.mk h f * Dpoly g := by
    intro f g
    simp only [Dpoly, mapDerK_mul, Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hDpoly_h : Dpoly h = 0 := by
    simp only [Dpoly, θ']
    field_simp [hmk_der_ne]
    ring
  have hDpoly_zero : Dpoly 0 = 0 := by
    have := hDpoly_add 0 0; rw [add_zero] at this; linear_combination -this
  have hDpoly_eq : ∀ f₁ f₂ : K[X], AdjoinRoot.mk h f₁ = AdjoinRoot.mk h f₂ →
      Dpoly f₁ = Dpoly f₂ := by
    intro f₁ f₂ heq
    have hsub : AdjoinRoot.mk h (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
    obtain ⟨u, hu⟩ := AdjoinRoot.mk_eq_zero.mp hsub
    have h1 : f₁ = f₂ + h * u := by linear_combination hu
    rw [h1, hDpoly_add, hDpoly_mul, hDpoly_h, zero_mul, AdjoinRoot.mk_self, zero_mul,
      add_zero, add_zero]
  let D : L → L := fun z => Dpoly (Classical.choose (AdjoinRoot.mk_surjective z))
  have hD_mk : ∀ f : K[X], D (AdjoinRoot.mk h f) = Dpoly f := fun f =>
    hDpoly_eq _ _ (Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk h f)))
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_add, hD_mk, hD_mk, hD_mk, hDpoly_add]
  · intro x y
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul, hD_mk, hD_mk, hD_mk, hDpoly_mul]
  · intro c
    change D (AdjoinRoot.mk h (C c)) = AdjoinRoot.mk h (C (derK c))
    rw [hD_mk]
    simp [Dpoly, mapDerK_C]

private lemma der_eq_zero_of_isIntegral_rat {L : Type*} [Field L] [CharZero L]
    (D : L → L) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (hrat : ∀ q : ℚ, D (q : L) = 0)
    {α : L} (hα : IsIntegral ℚ α) : D α = 0 := by
  have hD0 : D 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linear_combination -this
  have hDpow : ∀ n : ℕ, D (α ^ n) = (n : L) * α ^ (n - 1) * D α := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
      simpa using hrat 1
    | succ k ih =>
      rw [pow_succ, hmul, ih]
      cases k with
      | zero => simp [pow_zero]
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [show α ^ (m + 1) = α ^ m * α from pow_succ α m]
        ring
  have hDpoly : ∀ P : ℚ[X], D (Polynomial.aeval α P) = Polynomial.aeval α P.derivative * D α := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Polynomial.derivative_add, map_add, hadd, hp, hq, add_mul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        hmul, show algebraMap ℚ L a = (a : L) from eq_ratCast _ a, hrat a, zero_mul, zero_add,
        hDpow n]
      simp only [map_mul, map_natCast, eq_ratCast]
      ring
  set P := minpoly ℚ α
  have hP0 : Polynomial.aeval α P = 0 := minpoly.aeval ℚ α
  have hD_eval := hDpoly P
  rw [hP0, hD0] at hD_eval
  have hP_irr : Irreducible P := minpoly.irreducible hα
  have hP_deg : 0 < P.natDegree := minpoly.natDegree_pos hα
  have hPder_ne : P.derivative ≠ 0 := by
    intro h0
    have := Polynomial.derivative_eq_zero.mp h0
    omega
  have hPder_eval_ne : Polynomial.aeval α P.derivative ≠ 0 := by
    intro h0
    have hdvd : P ∣ P.derivative := minpoly.dvd ℚ α h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hPder_ne
    have hlt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt (by omega)
    omega
  exact (mul_eq_zero.mp hD_eval.symm).resolve_left hPder_eval_ne

private lemma isField_integralClosure_rat {L : Type*} [Field L] [CharZero L] :
    IsField (integralClosure ℚ L) := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro ⟨x, hx⟩ hne
  have hx0 : x ≠ 0 := fun h0 => hne (Subtype.ext h0)
  have hinv_int : IsIntegral ℚ x⁻¹ := by
    set P := minpoly ℚ x
    have hP_irr : Irreducible P := minpoly.irreducible hx
    have hP_deg : 0 < P.natDegree := minpoly.natDegree_pos hx
    have hP0 : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
    have hc0_ne : P.coeff 0 ≠ 0 := by
      intro hc0
      have hXdvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hc0
      obtain ⟨Q, hQ⟩ := hXdvd
      rcases hP_irr.isUnit_or_isUnit hQ with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        simp at this
      · have hQd0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        have hQ0 : Q ≠ 0 := fun h0 => hP_irr.ne_zero (by rw [hQ, h0, mul_zero])
        have hsum := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQ0, Polynomial.natDegree_X, hQd0] at hsum
        have hlin := Polynomial.eq_C_of_natDegree_eq_zero hQd0
        rw [hQ, hlin, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hP0
        have hQc0 : Q.coeff 0 ≠ 0 := fun h0 => hQ0 (by rw [hlin, h0, map_zero])
        have hQc0_L : algebraMap ℚ L (Q.coeff 0) ≠ 0 :=
          fun h0 => hQc0 ((algebraMap ℚ L).injective (h0.trans (map_zero _).symm))
        exact hx0 ((mul_eq_zero.mp hP0).resolve_right hQc0_L)
    have hP_split : P = Polynomial.X * P.divX + C (P.coeff 0) :=
      (Polynomial.X_mul_divX_add P).symm
    have hP_ev : x * Polynomial.aeval x P.divX + algebraMap ℚ L (P.coeff 0) = 0 := by
      have := hP0
      rw [hP_split, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
      exact this
    have hinv_eq : x⁻¹ = -(algebraMap ℚ L (P.coeff 0)⁻¹) * Polynomial.aeval x P.divX := by
      have hc0_L : algebraMap ℚ L (P.coeff 0) ≠ 0 :=
        fun h0 => hc0_ne ((algebraMap ℚ L).injective (h0.trans (map_zero _).symm))
      apply mul_left_cancel₀ hx0
      rw [mul_inv_cancel₀ hx0]
      have h1 : algebraMap ℚ L (P.coeff 0)⁻¹ * (x * Polynomial.aeval x P.divX +
          algebraMap ℚ L (P.coeff 0)) = 0 := by rw [hP_ev, mul_zero]
      rw [mul_add, ← map_mul, inv_mul_cancel₀ hc0_ne, map_one] at h1
      linear_combination h1
    rw [hinv_eq]
    have hdivX_mem : Polynomial.aeval x P.divX ∈ integralClosure ℚ L := by
      have hval : ((Polynomial.aeval (⟨x, hx⟩ : integralClosure ℚ L) P.divX : integralClosure ℚ L) : L) =
          Polynomial.aeval x P.divX := by
        change (Subalgebra.val (integralClosure ℚ L)) (Polynomial.aeval _ P.divX) = _
        rw [← Polynomial.aeval_algHom_apply]
        rfl
      rw [← hval]
      exact (Polynomial.aeval (⟨x, hx⟩ : integralClosure ℚ L) P.divX).2
    exact (integralClosure ℚ L).mul_mem
      ((integralClosure ℚ L).neg_mem ((integralClosure ℚ L).algebraMap_mem _)) hdivX_mem
  exact ⟨⟨x⁻¹, hinv_int⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-! ### Part 3: Dirichlet S-unit theorem modulo squares for a `NumberField` -/

private abbrev SUnitsProp (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℤ R] : Prop :=
  ∀ N : ℕ, 0 < N → ∃ D : Finset R,
    ∀ c₀ c₁ : R, IsIntegral ℚ c₀ → c₀ * c₁ = 1 → ∀ k : ℕ,
      IsIntegral ℤ ((N : R) ^ k * c₀) →
      IsIntegral ℤ ((N : R) ^ k * c₁) →
      ∃ d ∈ D, ∃ u : R, c₀ = d * u ^ 2

private lemma sUnits_numberField (E : Type*) [Field E] [NumberField E] :
    SUnitsProp E := by
  classical
  intro N hN
  let O := NumberField.RingOfIntegers E
  have hNE_ne : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNO_ne : (N : O) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hI_N_ne : Ideal.span {(N : O)} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hNO_ne
  let S : Finset (Ideal O) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})).toFinset
  let U_N : Subgroup Eˣ :=
    { carrier := { c : Eˣ | ∃ k : ℕ, IsIntegral ℤ ((N : E) ^ k * (c : E)) ∧
          IsIntegral ℤ ((N : E) ^ k * ((c⁻¹ : Eˣ) : E)) }
      one_mem' := ⟨0, by simp [isIntegral_one], by simp [isIntegral_one]⟩
      mul_mem' := by
        rintro a b ⟨ka, ha1, ha2⟩ ⟨kb, hb1, hb2⟩
        refine ⟨ka + kb, ?_, ?_⟩
        · have hmul := ha1.mul hb1
          have hEq : (N : E) ^ (ka + kb) * ((a * b : Eˣ) : E) =
              ((N : E) ^ ka * (a : E)) * ((N : E) ^ kb * (b : E)) := by
            rw [Units.val_mul, pow_add]; ring
          rwa [hEq]
        · have hmul := ha2.mul hb2
          have hEq : (N : E) ^ (ka + kb) * (((a * b)⁻¹ : Eˣ) : E) =
              ((N : E) ^ ka * ((a⁻¹ : Eˣ) : E)) * ((N : E) ^ kb * ((b⁻¹ : Eˣ) : E)) := by
            rw [mul_inv_rev, Units.val_mul, pow_add]; ring
          rwa [hEq]
      inv_mem' := by
        rintro a ⟨k, h1, h2⟩
        exact ⟨k, h2, by simpa using h1⟩ }
  -- Valuation at any ideal P of O for elements of U_N
  let valAt (c : U_N) (P : Ideal O) : ℤ :=
    let k := Classical.choose c.2
    let a : O := ⟨(N : E) ^ k * (c.1 : E), (Classical.choose_spec c.2).1⟩
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).count P : ℤ) -
      (k : ℤ) * ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})).count P : ℤ)
  have hvalAt_eq : ∀ (c : U_N) (k : ℕ) (a : O),
      (a : E) = (N : E) ^ k * (c.1 : E) → ∀ P : Ideal O,
        valAt c P =
          ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).count P : ℤ) -
            (k : ℤ) *
              ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})).count P : ℤ) := by
    intro c k a ha P
    let k₀ := Classical.choose c.2
    let a₀ : O := ⟨(N : E) ^ k₀ * (c.1 : E), (Classical.choose_spec c.2).1⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      have hE : (a : E) = 0 := congrArg (algebraMap O E) h0
      rw [ha] at hE
      exact mul_ne_zero (pow_ne_zero k hNE_ne) c.1.ne_zero hE
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0
      have hE : (a₀ : E) = 0 := congrArg (algebraMap O E) h0
      exact mul_ne_zero (pow_ne_zero k₀ hNE_ne) c.1.ne_zero hE
    have hIa_ne : Ideal.span {a} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha_ne
    have hIa₀_ne : Ideal.span {a₀} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha₀_ne
    have hcross : (N : O) ^ k * a₀ = (N : O) ^ k₀ * a := by
      apply Subtype.ext
      change (algebraMap O E) ((N : O) ^ k * a₀) = (algebraMap O E) ((N : O) ^ k₀ * a)
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast]
      change (N : E) ^ k * ((N : E) ^ k₀ * (c.1 : E)) = (N : E) ^ k₀ * (a : E)
      rw [ha]; ring
    have hspan : Ideal.span {(N : O)} ^ k * Ideal.span {a₀} =
        Ideal.span {(N : O)} ^ k₀ * Ideal.span {a} := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hcross]
    have hcnt := congrArg
      (fun I : Ideal O => (UniqueFactorizationMonoid.normalizedFactors I).count P) hspan
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hI_N_ne) hIa₀_ne,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k₀ hI_N_ne) hIa_ne,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul] at hcnt
    change ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a₀})).count P : ℤ) -
      (k₀ : ℤ) * ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})).count P : ℤ) = _
    omega
  have hvalAt_one : ∀ P : Ideal O, valAt 1 P = 0 := by
    intro P
    rw [hvalAt_eq 1 0 1 (by simp) P]
    have h1 : Ideal.span {(1 : O)} = 1 := by simp [Ideal.span_singleton_one]
    rw [h1, UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  have hvalAt_mul : ∀ (c d : U_N) (P : Ideal O), valAt (c * d) P = valAt c P + valAt d P := by
    intro c d P
    let kc := Classical.choose c.2
    let ac : O := ⟨(N : E) ^ kc * (c.1 : E), (Classical.choose_spec c.2).1⟩
    let kd := Classical.choose d.2
    let ad : O := ⟨(N : E) ^ kd * (d.1 : E), (Classical.choose_spec d.2).1⟩
    have hac_ne : ac ≠ 0 := by
      intro h0
      exact mul_ne_zero (pow_ne_zero kc hNE_ne) c.1.ne_zero (congrArg (algebraMap O E) h0)
    have had_ne : ad ≠ 0 := by
      intro h0
      exact mul_ne_zero (pow_ne_zero kd hNE_ne) d.1.ne_zero (congrArg (algebraMap O E) h0)
    have hIac_ne : Ideal.span {ac} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hac_ne
    have hIad_ne : Ideal.span {ad} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr had_ne
    have hprod_eq : ((ac * ad : O) : E) = (N : E) ^ (kc + kd) * (((c * d : U_N).1 : Eˣ) : E) := by
      change ((N : E) ^ kc * (c.1 : E)) * ((N : E) ^ kd * (d.1 : E)) =
        (N : E) ^ (kc + kd) * ((c.1 : E) * (d.1 : E))
      rw [pow_add]; ring
    rw [hvalAt_eq (c * d) (kc + kd) (ac * ad) hprod_eq P,
      hvalAt_eq c kc ac rfl P, hvalAt_eq d kd ad rfl P,
      ← Ideal.span_singleton_mul_span_singleton,
      UniqueFactorizationMonoid.normalizedFactors_mul hIac_ne hIad_ne,
      Multiset.count_add]
    push_cast; ring
  have hvalAt_inv : ∀ (c : U_N) (P : Ideal O), valAt c⁻¹ P = -valAt c P := by
    intro c P
    have h := hvalAt_mul c c⁻¹ P
    rw [mul_inv_cancel, hvalAt_one] at h
    omega
  -- Embedding of Oˣ into U_N
  let ι : Oˣ →* U_N :=
    { toFun := fun u =>
        ⟨Units.map (algebraMap O E).toMonoidHom u,
          ⟨0, by
            rw [pow_zero, one_mul]
            exact NumberField.RingOfIntegers.isIntegral_coe u.1, by
            have hinv : ((Units.map (algebraMap O E).toMonoidHom u)⁻¹ : Eˣ).1 = ((u⁻¹ : Oˣ).1 : E) := by
              rw [← map_inv]; rfl
            rw [pow_zero, one_mul, hinv]
            exact (u⁻¹ : Oˣ).1.2⟩⟩
      map_one' := by apply Subtype.ext; ext; simp
      map_mul' := fun u v => by apply Subtype.ext; ext; simp }
  -- Valuation linear map f : Additive U_N →ₗ[ℤ] (S → ℤ)
  let valAddHom : Additive U_N →+ (S → ℤ) :=
    { toFun := fun x P => valAt (Additive.toMul x) P.1
      map_zero' := by ext P; exact hvalAt_one P.1
      map_add' := fun x y => by ext P; exact hvalAt_mul (Additive.toMul x) (Additive.toMul y) P.1 }
  let f : Additive U_N →ₗ[ℤ] (S → ℤ) := valAddHom.toIntLinearMap
  -- Elements in ker f are integral over ℤ
  have hisInt_of_val_zero : ∀ c : U_N, (∀ P ∈ S, valAt c P = 0) → IsIntegral ℤ (c.1 : E) := by
    intro c hc
    let k := Classical.choose c.2
    let a : O := ⟨(N : E) ^ k * (c.1 : E), (Classical.choose_spec c.2).1⟩
    let b : O := ⟨(N : E) ^ k * ((c.1⁻¹ : Eˣ) : E), (Classical.choose_spec c.2).2⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      exact mul_ne_zero (pow_ne_zero k hNE_ne) c.1.ne_zero (congrArg (algebraMap O E) h0)
    have hb_ne : b ≠ 0 := by
      intro h0
      exact mul_ne_zero (pow_ne_zero k hNE_ne) (c.1⁻¹ : Eˣ).ne_zero (congrArg (algebraMap O E) h0)
    have hIa_ne : Ideal.span {a} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha_ne
    have hIb_ne : Ideal.span {b} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hb_ne
    have hab : a * b = (N : O) ^ (2 * k) := by
      apply Subtype.ext
      change ((N : E) ^ k * (c.1 : E)) * ((N : E) ^ k * ((c.1⁻¹ : Eˣ) : E)) = (N : E) ^ (2 * k)
      have hcc : (c.1 : E) * ((c.1⁻¹ : Eˣ) : E) = 1 := Units.mul_inv c.1
      calc ((N : E) ^ k * (c.1 : E)) * ((N : E) ^ k * ((c.1⁻¹ : Eˣ) : E))
          = ((N : E) ^ k * (N : E) ^ k) * ((c.1 : E) * ((c.1⁻¹ : Eˣ) : E)) := by ring
        _ = (N : E) ^ (2 * k) := by rw [hcc, mul_one, ← pow_add, two_mul]
    have hnf_ab : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) +
        UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) =
        (2 * k) • UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)}) := by
      rw [← UniqueFactorizationMonoid.normalizedFactors_mul hIa_ne hIb_ne,
        Ideal.span_singleton_mul_span_singleton, hab,
        ← Ideal.span_singleton_pow, UniqueFactorizationMonoid.normalizedFactors_pow]
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
        UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O) ^ k}) := by
      rw [← Ideal.span_singleton_pow, UniqueFactorizationMonoid.normalizedFactors_pow]
      ext P
      rw [Multiset.count_nsmul]
      by_cases hP : P ∈ S
      · have hv := hc P hP
        rw [hvalAt_eq c k a rfl P] at hv
        omega
      · have hP0 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})).count P = 0 := by
          apply Multiset.count_eq_zero.mpr
          intro hmem
          exact hP (Multiset.mem_toFinset.mpr hmem)
        have hsum := congrArg (fun m : Multiset (Ideal O) => m.count P) hnf_ab
        rw [Multiset.count_add, Multiset.count_nsmul, hP0, mul_zero] at hsum
        rw [hP0, mul_zero]
        omega
    have hInk_ne : Ideal.span {(N : O) ^ k} ≠ 0 := by
      rw [← Ideal.span_singleton_pow]; exact pow_ne_zero k hI_N_ne
    have hassoc : Associated (Ideal.span {a}) (Ideal.span {(N : O) ^ k}) := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hIa_ne
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hInk_ne
      rw [hnf_eq] at h1
      exact h1.symm.trans h2
    have hspan_eq : Ideal.span {a} = Ideal.span {(N : O) ^ k} := by
      obtain ⟨u, hu⟩ := hassoc
      have hu1 : (u : Ideal O) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
      rw [← hu, hu1, Ideal.mul_top]
    have ha_mem : a ∈ Ideal.span {(N : O) ^ k} := by
      rw [← hspan_eq]; exact Ideal.subset_span (Set.mem_singleton a)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha_mem
    have huE : (N : E) ^ k * (c.1 : E) = (N : E) ^ k * (u : E) := by
      have h1 := congrArg (algebraMap O E) hu
      rw [map_mul, map_pow, map_natCast] at h1
      exact h1
    have hc_eq : (c.1 : E) = (u : E) := mul_left_cancel₀ (pow_ne_zero k hNE_ne) huE
    rw [hc_eq]
    exact u.2
  have hfin_UN : Module.Finite ℤ (Additive U_N) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_
    · exact IsNoetherian.noetherian _
    · rw [inf_of_le_right le_top]
      let gAdd : Additive Oˣ →+ Additive U_N := MonoidHom.toAdditive ι
      let g : Additive Oˣ →ₗ[ℤ] Additive U_N := gAdd.toIntLinearMap
      have hker_eq : LinearMap.ker f = Submodule.map g ⊤ := by
        ext x
        simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mem_top, true_and]
        constructor
        · intro hx
          let c : U_N := Additive.toMul x
          have hc0 : ∀ P ∈ S, valAt c P = 0 := fun P hP => congrFun hx ⟨P, hP⟩
          have hc_int : IsIntegral ℤ (c.1 : E) := hisInt_of_val_zero c hc0
          have hcinv_int : IsIntegral ℤ ((c.1⁻¹ : Eˣ) : E) :=
            hisInt_of_val_zero c⁻¹ (fun P hP => by rw [hvalAt_inv, hc0 P hP, neg_zero])
          let u₁ : O := ⟨(c.1 : E), hc_int⟩
          let u₂ : O := ⟨((c.1⁻¹ : Eˣ) : E), hcinv_int⟩
          let u : Oˣ :=
            ⟨u₁, u₂, Subtype.ext (Units.mul_inv c.1), Subtype.ext (Units.inv_mul c.1)⟩
          refine ⟨Additive.ofMul u, ?_⟩
          apply Additive.toMul.injective
          apply Subtype.ext
          ext
          rfl
        · rintro ⟨y, rfl⟩
          ext ⟨P, _⟩
          change valAt (ι (Additive.toMul y)) P = 0
          rw [hvalAt_eq (ι (Additive.toMul y)) 0 (Additive.toMul y).1 (by simp [ι]; rfl) P]
          have hspan1 : Ideal.span {(Additive.toMul y).1} = 1 := by
            rw [Ideal.one_eq_top, Ideal.span_singleton_eq_top]
            exact (Additive.toMul y).isUnit
          rw [hspan1, UniqueFactorizationMonoid.normalizedFactors_one]
          simp
      rw [hker_eq]
      exact Submodule.FG.map g (Module.finite_def.mp (inferInstance : Module.Finite ℤ (Additive Oˣ)))
  -- Extract finite generating set T of Additive U_N and build D = image of T.powerset
  obtain ⟨T, hT⟩ := Module.finite_def.mp hfin_UN
  refine ⟨T.powerset.image (fun A => ((Additive.toMul (∑ t ∈ A, t) : U_N).1 : E)), ?_⟩
  intro c₀ c₁ _ hc01 k hk0 hk1
  let cU : Eˣ := ⟨c₀, c₁, hc01, by rw [mul_comm, hc01]⟩
  let c : U_N := ⟨cU, ⟨k, hk0, hk1⟩⟩
  let x : Additive U_N := Additive.ofMul c
  have hx_mem : x ∈ Submodule.span ℤ (T : Set (Additive U_N)) := by
    rw [hT]; exact Submodule.mem_top
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hx_mem
  let A : Finset (Additive U_N) := T.filter (fun t => μ t % 2 ≠ 0)
  let y : Additive U_N := ∑ t ∈ T, (μ t / 2) • t
  have hx_split : x = (∑ t ∈ A, t) + (2 : ℤ) • y := by
    rw [← hμ]
    have hA : ∑ t ∈ A, t = ∑ t ∈ T, (if μ t % 2 ≠ 0 then (1 : ℤ) else 0) • t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [hA, two_zsmul]
    dsimp only [y]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← add_assoc, ← add_zsmul, ← add_zsmul]
    congr 1
    omega
  refine ⟨((Additive.toMul (∑ t ∈ A, t) : U_N).1 : E),
    Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩,
    ((Additive.toMul y : U_N).1 : E), ?_⟩
  have hmul := congrArg Additive.toMul hx_split
  rw [toMul_ofMul, toMul_add, two_zsmul, toMul_add] at hmul
  have hval := congrArg (fun z : U_N => (z.1 : E)) hmul
  change c₀ = ((Additive.toMul (∑ t ∈ A, t) : U_N).1 : E) *
    (((Additive.toMul y : U_N).1 : E) * ((Additive.toMul y : U_N).1 : E)) at hval
  rw [hval, sq]

/-! ### Part 4: Transport along `RingEquiv`, finite products, and `RatFunc ℚ` / `AdjoinRoot h` -/

private lemma isIntegral_map_of_ringHom {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →+* S) (hcomp : f.comp (algebraMap A R) = algebraMap A S)
    {x : R} (hx : IsIntegral A x) : IsIntegral A (f x) := by
  obtain ⟨Q, hQ_mon, hQ_ev⟩ := hx
  refine ⟨Q, hQ_mon, ?_⟩
  have h1 := congrArg f hQ_ev
  rw [map_zero, Polynomial.hom_eval₂, hcomp] at h1
  exact h1

private lemma sUnits_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra ℚ R₁] [Algebra ℤ R₁] [Algebra ℚ R₂] [Algebra ℤ R₂]
    (e : R₁ ≃+* R₂) (h₂ : SUnitsProp R₂) : SUnitsProp R₁ := by
  classical
  intro N hN
  obtain ⟨D₂, hD₂⟩ := h₂ N hN
  refine ⟨D₂.image e.symm, ?_⟩
  intro c₀ c₁ hc₀ hc01 k hk0 hk1
  have hc₀' : IsIntegral ℚ (e c₀) :=
    isIntegral_map_of_ringHom e.toRingHom (RingHom.ext_rat _ _) hc₀
  have hc01' : e c₀ * e c₁ = 1 := by rw [← map_mul, hc01, map_one]
  have hk0' : IsIntegral ℤ ((N : R₂) ^ k * e c₀) := by
    have h := isIntegral_map_of_ringHom e.toRingHom (RingHom.ext_int _ _) hk0
    rw [map_mul, map_pow, map_natCast] at h
    exact h
  have hk1' : IsIntegral ℤ ((N : R₂) ^ k * e c₁) := by
    have h := isIntegral_map_of_ringHom e.toRingHom (RingHom.ext_int _ _) hk1
    rw [map_mul, map_pow, map_natCast] at h
    exact h
  obtain ⟨d₂, hd₂, u₂, hu₂⟩ := hD₂ (e c₀) (e c₁) hc₀' hc01' k hk0' hk1'
  refine ⟨e.symm d₂, Finset.mem_image.mpr ⟨d₂, hd₂, rfl⟩, e.symm u₂, ?_⟩
  have h1 := congrArg e.symm hu₂
  simpa only [RingEquiv.symm_apply_apply, map_mul, map_pow] using h1

private lemma sUnits_prod {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra ℚ R₁] [Algebra ℤ R₁] [Algebra ℚ R₂] [Algebra ℤ R₂]
    (h₁ : SUnitsProp R₁) (h₂ : SUnitsProp R₂) : SUnitsProp (R₁ × R₂) := by
  intro N hN
  obtain ⟨D₁, hD₁⟩ := h₁ N hN
  obtain ⟨D₂, hD₂⟩ := h₂ N hN
  refine ⟨D₁ ×ˢ D₂, ?_⟩
  intro c₀ c₁ hc₀ hc01 k hk0 hk1
  have hc₀1 : IsIntegral ℚ c₀.1 :=
    isIntegral_map_of_ringHom (RingHom.fst R₁ R₂) (RingHom.ext_rat _ _) hc₀
  have hc₀2 : IsIntegral ℚ c₀.2 :=
    isIntegral_map_of_ringHom (RingHom.snd R₁ R₂) (RingHom.ext_rat _ _) hc₀
  have h1_01 : c₀.1 * c₁.1 = 1 := congrArg Prod.fst hc01
  have h2_01 : c₀.2 * c₁.2 = 1 := congrArg Prod.snd hc01
  have hk0_1 : IsIntegral ℤ ((N : R₁) ^ k * c₀.1) := by
    have h := isIntegral_map_of_ringHom (RingHom.fst R₁ R₂) (RingHom.ext_int _ _) hk0
    simpa only [map_mul, map_pow, map_natCast, RingHom.coe_fst] using h
  have hk1_1 : IsIntegral ℤ ((N : R₁) ^ k * c₁.1) := by
    have h := isIntegral_map_of_ringHom (RingHom.fst R₁ R₂) (RingHom.ext_int _ _) hk1
    simpa only [map_mul, map_pow, map_natCast, RingHom.coe_fst] using h
  have hk0_2 : IsIntegral ℤ ((N : R₂) ^ k * c₀.2) := by
    have h := isIntegral_map_of_ringHom (RingHom.snd R₁ R₂) (RingHom.ext_int _ _) hk0
    simpa only [map_mul, map_pow, map_natCast, RingHom.coe_snd] using h
  have hk1_2 : IsIntegral ℤ ((N : R₂) ^ k * c₁.2) := by
    have h := isIntegral_map_of_ringHom (RingHom.snd R₁ R₂) (RingHom.ext_int _ _) hk1
    simpa only [map_mul, map_pow, map_natCast, RingHom.coe_snd] using h
  obtain ⟨d₁, hd₁, u₁, hu₁⟩ := hD₁ c₀.1 c₁.1 hc₀1 h1_01 k hk0_1 hk1_1
  obtain ⟨d₂, hd₂, u₂, hu₂⟩ := hD₂ c₀.2 c₁.2 hc₀2 h2_01 k hk0_2 hk1_2
  exact ⟨(d₁, d₂), Finset.mem_product.mpr ⟨hd₁, hd₂⟩, (u₁, u₂), Prod.ext hu₁ hu₂⟩

private structure ConstField (L : Type*) [Field L] [CharZero L] where
  toSub : integralClosure ℚ L

private noncomputable instance instFieldConstField {L : Type*} [Field L] [CharZero L] :
    Field (ConstField L) := by
  letI : Field (integralClosure ℚ L) :=
    @IsField.toField (integralClosure ℚ L) _ isField_integralClosure_rat
  exact Equiv.field
    { toFun := ConstField.toSub
      invFun := ConstField.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable def constFieldVal {L : Type*} [Field L] [CharZero L] : ConstField L →+* L where
  toFun x := x.toSub.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma constFieldVal_inj {L : Type*} [Field L] [CharZero L] :
    Function.Injective (constFieldVal (L := L)) :=
  fun _ _ h => by cases ‹ConstField L›; cases ‹ConstField L›; congr; exact Subtype.ext h

private instance instCharZeroConstField {L : Type*} [Field L] [CharZero L] :
    CharZero (ConstField L) :=
  ⟨fun n m h => Nat.cast_injective (R := L) (by
    have := congrArg (constFieldVal (L := L)) h
    simpa only [map_natCast] using this)⟩


private lemma sUnits_of_subalg_numberField {L : Type*} [Field L] [CharZero L]
    [Algebra ℤ L]
    (hfin : FiniteDimensional ℚ (integralClosure ℚ L)) :
    SUnitsProp L := by
  classical
  have hval_rat : ∀ q : ℚ, constFieldVal (algebraMap ℚ (ConstField L) q) = algebraMap ℚ L q := by
    intro q
    have hc : (constFieldVal (L := L)).comp (algebraMap ℚ (ConstField L)) = algebraMap ℚ L :=
      RingHom.ext_rat _ _
    exact congrArg (fun f : ℚ →+* L => f q) hc
  let eLin : integralClosure ℚ L ≃ₗ[ℚ] ConstField L :=
    { toFun := ConstField.mk
      invFun := ConstField.toSub
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun q x => by
        apply constFieldVal_inj
        change (q • x : integralClosure ℚ L).1 =
          constFieldVal (algebraMap ℚ (ConstField L) q * ConstField.mk x)
        rw [map_mul, hval_rat]
        exact Algebra.smul_def q (x : L) }
  have hfinE : FiniteDimensional ℚ (ConstField L) := Module.Finite.equiv eLin
  have hnfE : NumberField (ConstField L) := ⟨⟩
  have hiff_int : ∀ x : ConstField L,
      IsIntegral ℤ x ↔ IsIntegral ℤ (constFieldVal x) := by
    intro x
    constructor
    · exact isIntegral_map_of_ringHom (constFieldVal (L := L)) (RingHom.ext_int _ _)
    · rintro ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      apply constFieldVal_inj
      rw [map_zero, Polynomial.hom_eval₂]
      have hc : (constFieldVal (L := L)).comp (algebraMap ℤ (ConstField L)) = algebraMap ℤ L :=
        RingHom.ext_int _ _
      rwa [hc]
  intro N hN
  obtain ⟨DE, hDE⟩ := sUnits_numberField (ConstField L) N hN
  refine ⟨DE.image (constFieldVal (L := L)), ?_⟩
  intro c₀ c₁ hc₀ hc01 k hk0 hk1
  let c₀E : ConstField L := ConstField.mk ⟨c₀, hc₀⟩
  have hc₀E_ne : c₀E ≠ 0 := by
    intro h0
    have hL : c₀ = 0 := congrArg (constFieldVal (L := L)) h0
    rw [hL, zero_mul] at hc01
    exact zero_ne_one hc01
  let c₁E : ConstField L := c₀E⁻¹
  have hc01E : c₀E * c₁E = 1 := mul_inv_cancel₀ hc₀E_ne
  have hc₁_eq : constFieldVal c₁E = c₁ := by
    have hmul := congrArg (constFieldVal (L := L)) hc01E
    rw [map_mul, map_one] at hmul
    have hc₀_ne : c₀ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hc01; exact zero_ne_one hc01
    exact mul_left_cancel₀ hc₀_ne (hmul.trans hc01.symm)
  have hc₀E_val : constFieldVal c₀E = c₀ := rfl
  have hc₀E_rat : IsIntegral ℚ c₀E := (Algebra.IsIntegral.of_finite ℚ (ConstField L)).isIntegral c₀E
  have hk0E : IsIntegral ℤ ((N : ConstField L) ^ k * c₀E) := by
    rw [hiff_int]
    have hval : constFieldVal ((N : ConstField L) ^ k * c₀E) = (N : L) ^ k * c₀ := by
      rw [map_mul, map_pow, map_natCast, hc₀E_val]
    rw [hval]; exact hk0
  have hk1E : IsIntegral ℤ ((N : ConstField L) ^ k * c₁E) := by
    rw [hiff_int]
    have hval : constFieldVal ((N : ConstField L) ^ k * c₁E) = (N : L) ^ k * c₁ := by
      rw [map_mul, map_pow, map_natCast, hc₁_eq]
    rw [hval]; exact hk1
  obtain ⟨dE, hdE, uE, huE⟩ := hDE c₀E c₁E hc₀E_rat hc01E k hk0E hk1E
  refine ⟨constFieldVal dE, Finset.mem_image.mpr ⟨dE, hdE, rfl⟩, constFieldVal uE, ?_⟩
  have h1 := congrArg (constFieldVal (L := L)) huE
  rw [hc₀E_val, map_mul, map_pow] at h1
  exact h1

private lemma finiteDimensional_integralClosure_rat_of_adjoinRoot
    {h : (RatFunc ℚ)[X]} (hh_mon : h.Monic) (hh_irr : Irreducible h) :
    letI : Fact (Irreducible h) := ⟨hh_irr⟩
    FiniteDimensional ℚ (integralClosure ℚ (AdjoinRoot h)) := by
  let _ : Fact (Irreducible h) := ⟨hh_irr⟩
  let K := RatFunc ℚ
  let L := AdjoinRoot h
  have : CharZero L := charZero_of_injective_algebraMap (AdjoinRoot.of h).injective
  let E := integralClosure ℚ L
  obtain ⟨D, hD_add, hD_mul, hD_of⟩ := adjoinRoot_der_exists hh_mon hh_irr
  have hD_rat : ∀ q : ℚ, D (q : L) = 0 := by
    intro q
    have hq : (q : L) = AdjoinRoot.of h (q : K) := by
      have hc : (AdjoinRoot.of h).comp (algebraMap ℚ K) = algebraMap ℚ L := RingHom.ext_rat _ _
      have := congrArg (fun f : ℚ →+* L => f q) hc
      rw [RingHom.comp_apply, eq_ratCast, eq_ratCast] at this
      exact this.symm
    rw [hq, hD_of, derK_rat, map_zero]
  have hD_E : ∀ x : E, D (x : L) = 0 := fun x =>
    der_eq_zero_of_isIntegral_rat D hD_add hD_mul hD_rat x.2
  have hD_zero : D 0 = 0 := by have := hD_add 0 0; rw [add_zero] at this; linear_combination -this
  -- Linear disjointness: any ℚ-linearly independent family in E is K-linearly independent in L
  have hlin : ∀ (n : ℕ) (v : Fin n → E), LinearIndependent ℚ v →
      LinearIndependent K (fun i => (v i : L)) := by
    classical
    intro n v hv_ind
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnotall
    -- Minimal support K-linear relation
    have hex : ∃ s : Finset (Fin n), s.Nonempty ∧
        ∃ f : Fin n → K, (∀ i ∈ s, f i ≠ 0) ∧ ∑ i ∈ s, AdjoinRoot.of h (f i) * (v i : L) = 0 := by
      let s := Finset.univ.filter (fun i => c i ≠ 0)
      have hs : s.Nonempty := by
        obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
          by_contra hall; push Not at hall; exact hnotall hall
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      refine ⟨s, hs, c, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
      have hc' : ∑ i : Fin n, AdjoinRoot.of h (c i) * (v i : L) = 0 := by
        convert hc using 2 with i
        exact (Algebra.smul_def (c i) (v i : L)).symm
      rw [← hc']
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hni
      have hci : c i = 0 := by
        by_contra hne; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [hci]
    let m := Nat.find (show ∃ k : ℕ, ∃ s : Finset (Fin n), s.card = k ∧ s.Nonempty ∧
        ∃ f : Fin n → K, (∀ i ∈ s, f i ≠ 0) ∧
          ∑ i ∈ s, AdjoinRoot.of h (f i) * (v i : L) = 0 from
      let ⟨s, hs, f, hfnz, hsum⟩ := hex; ⟨s.card, s, rfl, hs, f, hfnz, hsum⟩)
    obtain ⟨s, hscard, hs_ne, f, hfnz, hsum⟩ := Nat.find_spec (show ∃ k : ℕ, ∃ s : Finset (Fin n),
        s.card = k ∧ s.Nonempty ∧ ∃ f : Fin n → K, (∀ i ∈ s, f i ≠ 0) ∧
          ∑ i ∈ s, AdjoinRoot.of h (f i) * (v i : L) = 0 from
      let ⟨s, hs, f, hfnz, hsum⟩ := hex; ⟨s.card, s, rfl, hs, f, hfnz, hsum⟩)
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hf₀ : f i₀ ≠ 0 := hfnz i₀ hi₀
    let g : Fin n → K := fun i => f i / f i₀
    have hg_sum : ∑ i ∈ s, AdjoinRoot.of h (g i) * (v i : L) = 0 := by
      have hmul' := congrArg (fun t : L => AdjoinRoot.of h (f i₀)⁻¹ * t) hsum
      rw [mul_zero, Finset.mul_sum] at hmul'
      convert hmul' using 2 with i _
      simp only [g, div_eq_inv_mul, map_mul]; ring
    have hg_i0 : g i₀ = 1 := div_self hf₀
    -- Apply D to hg_sum
    have hD_sum : ∀ (t : Finset (Fin n)) (F : Fin n → L),
        D (∑ i ∈ t, F i) = ∑ i ∈ t, D (F i) := by
      intro t F
      classical
      induction t using Finset.induction_on with
      | empty => simp [hD_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hD_add, ih]
    have hD_rel : ∑ i ∈ s, AdjoinRoot.of h (derK (g i)) * (v i : L) = 0 := by
      have h1 := congrArg D hg_sum
      rw [hD_zero, hD_sum] at h1
      convert h1 using 2 with i _
      rw [hD_mul, hD_of, hD_E (v i), mul_zero, add_zero]
    -- All derK (g i) must be 0, else smaller support!
    have hder_zero : ∀ i ∈ s, derK (g i) = 0 := by
      by_contra hnot
      push Not at hnot
      let s' := s.filter (fun i => derK (g i) ≠ 0)
      obtain ⟨j, hj_mem, hj_ne⟩ := hnot
      have hs'_ne : s'.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj_mem, hj_ne⟩⟩
      have hi₀_not : i₀ ∉ s' := by
        intro hmem
        have hne := (Finset.mem_filter.mp hmem).2
        rw [hg_i0] at hne
        exact hne (by simpa using derK_rat 1)
      have hs'_lt : s'.card < m := by
        change s'.card < Nat.find _
        rw [← hscard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => hi₀_not (heq ▸ hi₀)⟩)
      have hs'_sum : ∑ i ∈ s', AdjoinRoot.of h (derK (g i)) * (v i : L) = 0 := by
        rw [← hD_rel]
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi hni
        have : derK (g i) = 0 := by
          by_contra hne; exact hni (Finset.mem_filter.mpr ⟨hi, hne⟩)
        simp [this]
      exact Nat.find_min _ hs'_lt ⟨s', rfl, hs'_ne, fun i => derK (g i),
        fun i hi => (Finset.mem_filter.mp hi).2, hs'_sum⟩
    -- Hence every g i (for i ∈ s) is in ℚ!
    have hrat_g : ∀ i : Fin n, ∃ q : ℚ, (i ∈ s → g i = (q : K)) ∧ (i ∉ s → q = 0) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨q, hq⟩ := derK_eq_zero_imp_rat (hder_zero i hi)
        exact ⟨q, fun _ => hq, fun h => (h hi).elim⟩
      · exact ⟨0, fun h => (hi h).elim, fun _ => rfl⟩
    choose q hq_in hq_out using hrat_g
    have hq_sum : ∑ i : Fin n, q i • v i = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum]
      have h1 : ∑ i : Fin n, ((q i • v i : E) : L) = ∑ i ∈ s, ((q i • v i : E) : L) := by
        symm; refine Finset.sum_subset (Finset.subset_univ s) ?_
        intro i _ hi; rw [hq_out i hi, zero_smul, ZeroMemClass.coe_zero]
      rw [h1, ← hg_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      change q i • (v i : L) = AdjoinRoot.of h (g i) * (v i : L)
      rw [Algebra.smul_def, hq_in i hi]
      have hc : (AdjoinRoot.of h).comp (algebraMap ℚ K) = algebraMap ℚ L := RingHom.ext_rat _ _
      have hqL : algebraMap ℚ L (q i) = AdjoinRoot.of h (q i : K) := by
        have := congrArg (fun f : ℚ →+* L => f (q i)) hc
        rw [RingHom.comp_apply, eq_ratCast] at this
        exact this.symm
      rw [hqL]
    have hqi0_zero : q i₀ = 0 := Fintype.linearIndependent_iff.mp hv_ind q hq_sum i₀
    have h10 : (1 : K) = (0 : K) := by
      rw [← hg_i0, hq_in i₀ hi₀, hqi0_zero, Rat.cast_zero]
    exact one_ne_zero h10

  -- Now deduce FiniteDimensional ℚ E from Module.Finite K L
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hh_mon.ne_zero).finite
  let B := Module.Basis.ofVectorSpace ℚ E
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex ℚ E) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let d := Module.finrank K L + 1
    let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℚ E)
    let f : Fin d → Module.Basis.ofVectorSpaceIndex ℚ E := fun i => emb i.1
    have hf_inj : Function.Injective f := fun i j hij => Fin.ext (emb.injective hij)
    have hv_ind : LinearIndependent ℚ (fun i : Fin d => B (f i)) :=
      B.linearIndependent.comp f hf_inj
    have hv_K := hlin d (fun i => B (f i)) hv_ind
    have hle := hv_K.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  exact Module.Finite.of_basis B

private lemma finiteDimensional_integralClosure_rat_ratFunc :
  FiniteDimensional ℚ (integralClosure ℚ (RatFunc ℚ)) := by
  have hsurj : Function.Surjective (algebraMap ℚ (integralClosure ℚ (RatFunc ℚ))) := by
    intro ⟨x, hx⟩
    have hq : ∃ q : ℚ, x = (q : RatFunc ℚ) := by
      obtain ⟨P, hP_mon, hP_eval⟩ := hx
      have hcomp : (algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C = algebraMap ℚ (RatFunc ℚ) :=
        RingHom.ext_rat _ _
      have hx_poly : IsIntegral ℚ[X] x := by
        refine ⟨P.map Polynomial.C, hP_mon.map Polynomial.C, ?_⟩
        rw [Polynomial.eval₂_map, hcomp]; exact hP_eval
      obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_poly
      have hf_int : P.eval₂ Polynomial.C f = 0 := by
        apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
        rw [map_zero, Polynomial.hom_eval₂, hcomp, hf]; exact hP_eval
      have hdeg0 : f.natDegree = 0 := by
        by_contra hne0
        have hpos_f : 0 < f.natDegree := Nat.pos_of_ne_zero hne0
        have hf0 : f ≠ 0 := fun h0 => hne0 (by rw [h0]; simp)
        have hpos_P : 0 < P.natDegree := by
          by_contra h0
          have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon (by omega)
          rw [hP1, Polynomial.eval₂_one] at hf_int; exact one_ne_zero hf_int
        have hsum := Polynomial.eraseLead_add_C_mul_X_pow P
        rw [hP_mon.leadingCoeff, map_one, one_mul] at hsum
        have hev : P.eraseLead.eval₂ Polynomial.C f + f ^ P.natDegree = 0 := by
          have := congrArg (fun Q : ℚ[X] => Q.eval₂ Polynomial.C f) hsum
          rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, hf_int] at this; exact this
        have hpow_eq : f ^ P.natDegree = -(P.eraseLead.eval₂ Polynomial.C f) :=
          eq_neg_of_add_eq_zero_right hev
        have hd_lhs : (f ^ P.natDegree).natDegree = P.natDegree * f.natDegree :=
          Polynomial.natDegree_pow' (by simp [hf0])
        have hd_rhs : (P.eraseLead.eval₂ Polynomial.C f).natDegree ≤
            P.eraseLead.natDegree * f.natDegree := by
          rw [Polynomial.eval₂_eq_sum]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hle_i : i ≤ P.eraseLead.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
          calc (C (P.eraseLead.coeff i) * f ^ i).natDegree
              ≤ (C (P.eraseLead.coeff i)).natDegree + (f ^ i).natDegree :=
                Polynomial.natDegree_mul_le
            _ = (f ^ i).natDegree := by simp
            _ ≤ i * f.natDegree := Polynomial.natDegree_pow_le
            _ ≤ P.eraseLead.natDegree * f.natDegree := Nat.mul_le_mul_right _ hle_i
        by_cases he0 : P.eraseLead = 0
        · rw [he0, Polynomial.eval₂_zero, neg_zero] at hpow_eq
          exact pow_ne_zero P.natDegree hf0 hpow_eq
        · have hlt := (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P).resolve_right he0
          have hd_eq : (f ^ P.natDegree).natDegree = (P.eraseLead.eval₂ Polynomial.C f).natDegree := by
            rw [hpow_eq, Polynomial.natDegree_neg]
          rw [hd_lhs] at hd_eq
          have : P.natDegree * f.natDegree ≤ P.eraseLead.natDegree * f.natDegree := hd_eq ▸ hd_rhs
          have : P.eraseLead.natDegree * f.natDegree < P.natDegree * f.natDegree :=
            Nat.mul_lt_mul_of_pos_right hlt hpos_f
          omega
      refine ⟨f.coeff 0, ?_⟩
      rw [← hf]; conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      change ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C) (f.coeff 0) = _
      rw [hcomp]; exact eq_ratCast (algebraMap ℚ (RatFunc ℚ)) (f.coeff 0)
    obtain ⟨q, rfl⟩ := hq
    exact ⟨q, Subtype.ext (eq_ratCast (algebraMap ℚ (RatFunc ℚ)) q)⟩
  exact Module.Finite.of_surjective (Algebra.linearMap ℚ (integralClosure ℚ (RatFunc ℚ))) hsurj


private lemma sUnits_ratFunc : SUnitsProp (RatFunc ℚ) :=
  sUnits_of_subalg_numberField finiteDimensional_integralClosure_rat_ratFunc

private lemma sUnits_adjoinRoot_irred {h : (RatFunc ℚ)[X]}
    (hh_mon : h.Monic) (hh_irr : Irreducible h) :
    SUnitsProp (AdjoinRoot h) := by
  let _ : Fact (Irreducible h) := ⟨hh_irr⟩
  have : CharZero (AdjoinRoot h) :=
    charZero_of_injective_algebraMap (AdjoinRoot.of h).injective
  have hL : @SUnitsProp (AdjoinRoot h) _ _ _ :=
    sUnits_of_subalg_numberField
      (finiteDimensional_integralClosure_rat_of_adjoinRoot hh_mon hh_irr)
  exact sUnits_of_ringEquiv (RingEquiv.refl (AdjoinRoot h)) hL

private lemma cubic_no_double_root {A B : RatFunc ℚ}
    (hdisc : -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) :
    ∀ a b : RatFunc ℚ,
      (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]) ≠ (X - C a) ^ 2 * (X - C b) := by
  intro a b hdb
  have hexp : (X - C a) ^ 2 * (X - C b) =
      X ^ 3 - C (2 * a + b) * X ^ 2 + C (a ^ 2 + 2 * a * b) * X - C (a ^ 2 * b) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hexp] at hdb
  have hc2 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 2) hdb
  have hc1 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 1) hdb
  have hc0 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 0) hdb
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have hb_eq : b = -2 * a := by linear_combination hc2
  have hA_eq : A = -3 * a ^ 2 := by rw [hc1, hb_eq]; ring
  have hB_eq : B = 2 * a ^ 3 := by rw [hc0, hb_eq]; ring
  apply hdisc
  rw [hA_eq, hB_eq]; ring

end Arxiv200908622SUnits

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro P hΔ g
  let K := RatFunc ℚ
  have hdisc : -16 * (4 * (genericCurve P).a₄ ^ 3 + 27 * (genericCurve P).a₆ ^ 2) ≠ 0 := by
    have hΔ_eq : (genericCurve P).Δ =
        -16 * (4 * (genericCurve P).a₄ ^ 3 + 27 * (genericCurve P).a₆ ^ 2) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve]
      ring
    rwa [← hΔ_eq]
  have hg_mon : g.Monic := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : K[X]).Monic; monicity!
  have hg_deg : g.natDegree = 3 := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : K[X]).natDegree = 3
    compute_degree!
  by_cases h0 : g.roots.card = 0
  · -- Case 0: g is irreducible cubic
    have hg_irr : Irreducible g := by
      apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · rw [hg_deg]; decide
      · intro r hr
        have hmem : r ∈ g.roots := (Polynomial.mem_roots hg_mon.ne_zero).mpr hr
        have := Multiset.card_eq_zero.mp h0
        rw [this] at hmem; simp at hmem
    exact Arxiv200908622SUnits.sUnits_adjoinRoot_irred hg_mon hg_irr
  · by_cases h1 : g.roots.card = 1
    · -- Case 1: g = (X - C r) * q with q irreducible quadratic and q.eval r ≠ 0
      obtain ⟨r, hr_mem⟩ := Multiset.exists_mem_of_ne_zero (s := g.roots)
        (fun hc => h0 (by rw [hc]; simp))
      have hr : g.IsRoot r := (Polynomial.mem_roots hg_mon.ne_zero).mp hr_mem
      have hr_eq : r ^ 3 + (genericCurve P).a₄ * r + (genericCurve P).a₆ = 0 := by
        simpa [g, Polynomial.IsRoot] using hr
      have hB_eq : (genericCurve P).a₆ = -(r ^ 3 + (genericCurve P).a₄ * r) := by
        linear_combination hr_eq
      let q : K[X] := X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄)
      have hq_mon : q.Monic := by
        show (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄) : K[X]).Monic; monicity!
      have hq_deg : q.natDegree = 2 := by
        show (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄) : K[X]).natDegree = 2
        compute_degree!
      have hg_fac : g = (X - C r) * q := by
        show X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ =
          (X - C r) * (X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄))
        rw [hB_eq]; simp only [map_neg, map_add, map_mul, map_pow]; ring
      have hq_irr : Irreducible q := by
        apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        · rw [hq_deg]; decide
        · intro s hs
          have hroots : g.roots = (X - C r).roots + q.roots := by
            rw [hg_fac, Polynomial.roots_mul (by rw [← hg_fac]; exact hg_mon.ne_zero)]
          have hc := congrArg Multiset.card hroots
          rw [h1, Multiset.card_add, Polynomial.roots_X_sub_C, Multiset.card_singleton] at hc
          have hmem : s ∈ q.roots := (Polynomial.mem_roots hq_mon.ne_zero).mpr hs
          have hpos : 0 < q.roots.card := by
            by_contra hq0; simp at hq0; rw [hq0] at hmem; simp at hmem
          omega
      have hqr_ne : q.eval r ≠ 0 := by
        intro hqr
        obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
        have hu_mon : u.Monic := by
          have := hq_mon; rw [hu] at this
          exact (Polynomial.monic_X_sub_C r).of_mul_monic_left this
        have hu_deg : u.natDegree = 1 := by
          have hsum := congrArg Polynomial.natDegree hu
          have hu0 : u ≠ 0 := hu_mon.ne_zero
          rw [hq_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hu0,
            Polynomial.natDegree_X_sub_C] at hsum
          omega
        have hu_eq : u = X - C (-u.coeff 0) := by
          have := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hu_deg)
          have hlc : u.coeff 1 = 1 := by rw [← hu_deg]; exact hu_mon.leadingCoeff
          rw [hlc, map_one, one_mul] at this
          conv_lhs => rw [this]
          rw [map_neg, sub_neg_eq_add]
        exact Arxiv200908622SUnits.cubic_no_double_root hdisc r (-u.coeff 0) (by
          show g = (X - C r) ^ 2 * (X - C (-u.coeff 0))
          conv_lhs => rw [hg_fac, hu, hu_eq]
          ring)
      -- CRT isomorphism AdjoinRoot g ≃+* K × AdjoinRoot q
      let ev₁ : AdjoinRoot g →+* K :=
        AdjoinRoot.lift (RingHom.id K) r (by rw [Polynomial.eval₂_id]; exact hr)
      let ev₂ : AdjoinRoot g →+* AdjoinRoot q :=
        AdjoinRoot.lift (AdjoinRoot.of q) (AdjoinRoot.root q) (by
          change Polynomial.aeval (AdjoinRoot.root q) g = 0
          rw [hg_fac, map_mul, AdjoinRoot.aeval_eq (p := q), AdjoinRoot.mk_self, mul_zero])
      let toFun : AdjoinRoot g →+* K × AdjoinRoot q := RingHom.prod ev₁ ev₂
      have htoFun_mk : ∀ f : K[X], toFun (AdjoinRoot.mk g f) = (f.eval r, AdjoinRoot.mk q f) := by
        intro f
        show (ev₁ (AdjoinRoot.mk g f), ev₂ (AdjoinRoot.mk g f)) = _
        refine Prod.ext ((AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id) ?_
        exact (AdjoinRoot.lift_mk _ f).trans (by
          change Polynomial.aeval (AdjoinRoot.root q) f = AdjoinRoot.mk q f
          exact AdjoinRoot.aeval_eq f)
      have hbij : Function.Bijective toFun := by
        constructor
        · intro x y hxy
          have h0 : toFun (x - y) = 0 := by rw [map_sub, hxy, sub_self]
          obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (x - y)
          rw [← hf, htoFun_mk] at h0
          have hf1 : f.eval r = 0 := congrArg Prod.fst h0
          have hf2 : AdjoinRoot.mk q f = 0 := congrArg Prod.snd h0
          obtain ⟨f₁, hf₁⟩ := AdjoinRoot.mk_eq_zero.mp hf2
          have hf₁_r : f₁.eval r = 0 := by
            have := congrArg (Polynomial.eval r) hf₁
            rw [hf1, Polynomial.eval_mul] at this
            exact (mul_eq_zero.mp this.symm).resolve_left hqr_ne
          obtain ⟨f₂, hf₂⟩ := Polynomial.dvd_iff_isRoot.mpr hf₁_r
          have hdiv : g ∣ f := ⟨f₂, by rw [hf₁, hf₂, hg_fac]; ring⟩
          rw [AdjoinRoot.mk_eq_zero.mpr hdiv] at hf
          exact sub_eq_zero.mp hf.symm
        · rintro ⟨a, b⟩
          obtain ⟨fb, rfl⟩ := AdjoinRoot.mk_surjective b
          let c : K := (a - fb.eval r) / q.eval r
          refine ⟨AdjoinRoot.mk g (fb + C c * q), ?_⟩
          rw [htoFun_mk]
          refine Prod.ext ?_ ?_
          · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, c]
            field_simp [hqr_ne]; ring
          · rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero]
      let ψ : AdjoinRoot g ≃+* K × AdjoinRoot q := RingEquiv.ofBijective toFun hbij
      exact Arxiv200908622SUnits.sUnits_of_ringEquiv ψ
        (Arxiv200908622SUnits.sUnits_prod
          Arxiv200908622SUnits.sUnits_ratFunc
          (Arxiv200908622SUnits.sUnits_adjoinRoot_irred hq_mon hq_irr))
    · -- Case 2: 2 ≤ g.roots.card, so g splits into 3 distinct roots and AdjoinRoot g ≃+* K × K × K
      have hcard : 2 ≤ g.roots.card := by omega
      have hne1 : g.roots ≠ 0 := fun hc => by rw [hc] at hcard; simp at hcard
      obtain ⟨r₁, hr₁_mem⟩ := Multiset.exists_mem_of_ne_zero hne1
      have hr₁ : g.IsRoot r₁ := (Polynomial.mem_roots hg_mon.ne_zero).mp hr₁_mem
      have hr₁_eq : r₁ ^ 3 + (genericCurve P).a₄ * r₁ + (genericCurve P).a₆ = 0 := by
        simpa [g, Polynomial.IsRoot] using hr₁
      have hB_eq : (genericCurve P).a₆ = -(r₁ ^ 3 + (genericCurve P).a₄ * r₁) := by
        linear_combination hr₁_eq
      let q : K[X] := X ^ 2 + C r₁ * X + C (r₁ ^ 2 + (genericCurve P).a₄)
      have hg_fac1 : g = (X - C r₁) * q := by
        show X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ =
          (X - C r₁) * (X ^ 2 + C r₁ * X + C (r₁ ^ 2 + (genericCurve P).a₄))
        rw [hB_eq]; simp only [map_neg, map_add, map_mul, map_pow]; ring
      have hroots1 : g.roots = {r₁} + q.roots := by
        rw [hg_fac1, Polynomial.roots_mul (by rw [← hg_fac1]; exact hg_mon.ne_zero),
          Polynomial.roots_X_sub_C]
      have hq_card : 1 ≤ q.roots.card := by
        have := congrArg Multiset.card hroots1
        rw [Multiset.card_add, Multiset.card_singleton] at this; omega
      have hq_ne : q ≠ 0 := fun hc => hg_mon.ne_zero (by rw [hg_fac1, hc, mul_zero])
      obtain ⟨r₂, hr₂_mem⟩ := Multiset.exists_mem_of_ne_zero (s := q.roots)
        (fun hc => by rw [hc] at hq_card; simp at hq_card)
      have hr₂ : q.IsRoot r₂ := (Polynomial.mem_roots hq_ne).mp hr₂_mem
      have hr₂_eq : r₂ ^ 2 + r₁ * r₂ + (r₁ ^ 2 + (genericCurve P).a₄) = 0 := by
        simpa [q, Polynomial.IsRoot] using hr₂
      let r₃ : K := -(r₁ + r₂)
      have hq_fac : q = (X - C r₂) * (X - C r₃) := by
        have hA_eq : (genericCurve P).a₄ = -(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by linear_combination hr₂_eq
        show X ^ 2 + C r₁ * X + C (r₁ ^ 2 + (genericCurve P).a₄) = (X - C r₂) * (X - C (-(r₁ + r₂)))
        rw [hA_eq]; simp only [map_neg, map_add, map_mul, map_pow]; ring
      have hg_fac : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := by rw [hg_fac1, hq_fac, mul_assoc]
      have h12 : r₁ ≠ r₂ := fun h =>
        Arxiv200908622SUnits.cubic_no_double_root hdisc r₁ r₃ (by
          show g = (X - C r₁) ^ 2 * (X - C r₃); rw [hg_fac, ← h]; ring)
      have h13 : r₁ ≠ r₃ := fun h =>
        Arxiv200908622SUnits.cubic_no_double_root hdisc r₁ r₂ (by
          show g = (X - C r₁) ^ 2 * (X - C r₂); rw [hg_fac, ← h]; ring)
      have h23 : r₂ ≠ r₃ := fun h =>
        Arxiv200908622SUnits.cubic_no_double_root hdisc r₂ r₁ (by
          show g = (X - C r₂) ^ 2 * (X - C r₁); rw [hg_fac, ← h]; ring)
      have hr₁' : g.eval r₁ = 0 := by rw [hg_fac]; simp
      have hr₂' : g.eval r₂ = 0 := by rw [hg_fac]; simp
      have hr₃' : g.eval r₃ = 0 := by rw [hg_fac]; simp
      let ev₁ : AdjoinRoot g →+* K := AdjoinRoot.lift (RingHom.id K) r₁ (by rw [Polynomial.eval₂_id]; exact hr₁')
      let ev₂ : AdjoinRoot g →+* K := AdjoinRoot.lift (RingHom.id K) r₂ (by rw [Polynomial.eval₂_id]; exact hr₂')
      let ev₃ : AdjoinRoot g →+* K := AdjoinRoot.lift (RingHom.id K) r₃ (by rw [Polynomial.eval₂_id]; exact hr₃')
      let toFun : AdjoinRoot g →+* K × K × K := RingHom.prod ev₁ (RingHom.prod ev₂ ev₃)
      have htoFun_mk : ∀ f : K[X], toFun (AdjoinRoot.mk g f) = (f.eval r₁, f.eval r₂, f.eval r₃) := by
        intro f
        show (ev₁ (AdjoinRoot.mk g f), ev₂ (AdjoinRoot.mk g f), ev₃ (AdjoinRoot.mk g f)) = _
        refine Prod.ext ((AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id)
          (Prod.ext ((AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id)
            ((AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id))
      have hbij : Function.Bijective toFun := by
        constructor
        · intro x y hxy
          have h0 : toFun (x - y) = 0 := by rw [map_sub, hxy, sub_self]
          obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (x - y)
          rw [← hf, htoFun_mk] at h0
          have hf1 : f.eval r₁ = 0 := congrArg Prod.fst h0
          have hf2 : f.eval r₂ = 0 := congrArg (fun t => t.2.1) h0
          have hf3 : f.eval r₃ = 0 := congrArg (fun t => t.2.2) h0
          obtain ⟨f₁, hf₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hf1
          have hf₁_r2 : f₁.eval r₂ = 0 := by
            have := congrArg (Polynomial.eval r₂) hf₁_eq
            rw [hf2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
            exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h12.symm)
          obtain ⟨f₂, hf₂_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hf₁_r2
          have hf₂_r3 : f₂.eval r₃ = 0 := by
            have := congrArg (Polynomial.eval r₃) (hf₁_eq.trans (by rw [hf₂_eq]))
            rw [hf3, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at this
            have hne : (r₃ - r₁) * (r₃ - r₂) ≠ 0 :=
              mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
            exact (mul_eq_zero.mp (show ((r₃ - r₁) * (r₃ - r₂)) * f₂.eval r₃ = 0 by
              linear_combination -this)).resolve_left hne
          obtain ⟨f₃, hf₃_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hf₂_r3
          have hdiv : g ∣ f := ⟨f₃, by rw [hf₁_eq, hf₂_eq, hf₃_eq, hg_fac]; ring⟩
          rw [AdjoinRoot.mk_eq_zero.mpr hdiv] at hf
          exact sub_eq_zero.mp hf.symm
        · rintro ⟨x₁, x₂, x₃⟩
          let L₁ : K[X] := C (x₁ * ((r₁ - r₂) * (r₁ - r₃))⁻¹) * ((X - C r₂) * (X - C r₃))
          let L₂ : K[X] := C (x₂ * ((r₂ - r₁) * (r₂ - r₃))⁻¹) * ((X - C r₁) * (X - C r₃))
          let L₃ : K[X] := C (x₃ * ((r₃ - r₁) * (r₃ - r₂))⁻¹) * ((X - C r₁) * (X - C r₂))
          refine ⟨AdjoinRoot.mk g (L₁ + L₂ + L₃), ?_⟩
          rw [htoFun_mk]
          have hd1 : (r₁ - r₂) * (r₁ - r₃) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)
          have hd2 : (r₂ - r₁) * (r₂ - r₃) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23)
          have hd3 : (r₃ - r₁) * (r₃ - r₂) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [L₁, L₂, L₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul, add_zero]
            rw [mul_assoc, inv_mul_cancel₀ hd1, mul_one]
          · simp only [L₁, L₂, L₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul, add_zero, zero_add]
            rw [mul_assoc, inv_mul_cancel₀ hd2, mul_one]
          · simp only [L₁, L₂, L₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, add_zero, zero_add]
            rw [mul_assoc, inv_mul_cancel₀ hd3, mul_one]
      let ψ : AdjoinRoot g ≃+* K × K × K := RingEquiv.ofBijective toFun hbij
      exact Arxiv200908622SUnits.sUnits_of_ringEquiv ψ
        (Arxiv200908622SUnits.sUnits_prod
          Arxiv200908622SUnits.sUnits_ratFunc
          (Arxiv200908622SUnits.sUnits_prod
            Arxiv200908622SUnits.sUnits_ratFunc
            Arxiv200908622SUnits.sUnits_ratFunc))

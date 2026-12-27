import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open Polynomial
open OMA.S_arxiv_2009_08622

namespace Arxiv200908622LocalToGlobal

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

/-! ### Part 3: Local-to-global ideal-square lemma for a `NumberField` -/

private abbrev LocalToGlobalProp (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℤ R] : Prop :=
  ∀ N : ℕ, 0 < N → ∀ c : R, IsIntegral ℚ c → IsUnit c →
    (∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ z u : R, c = z * u ^ 2 ∧
        ∃ (hz : z ∈ integralClosure ℤ R)
          (t r : integralClosure ℤ R),
          (⟨z, hz⟩ : integralClosure ℤ R) * t +
            (p : integralClosure ℤ R) * r = 1) →
    ∃ z u : R, IsUnit z ∧ c = z * u ^ 2 ∧
      ∃ (hz : z ∈ integralClosure ℤ R)
        (a : Ideal (integralClosure ℤ R)) (m : ℕ),
        Ideal.span {(N : integralClosure ℤ R) ^ m} *
            Ideal.span {(⟨z, hz⟩ : integralClosure ℤ R)} ≤ a ^ 2 ∧
        Ideal.span {(N : integralClosure ℤ R) ^ m} * a ^ 2 ≤
            Ideal.span {(⟨z, hz⟩ : integralClosure ℤ R)}

private lemma exists_pos_nat_mem_ideal {E : Type*} [Field E] [NumberField E]
    (I : Ideal (NumberField.RingOfIntegers E)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ (n : NumberField.RingOfIntegers E) ∈ I := by
  let O := NumberField.RingOfIntegers E
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hx_int : IsIntegral ℤ x := NumberField.RingOfIntegers.isIntegral_coe x |> fun h => by
    obtain ⟨Q, hQ_mon, hQ_ev⟩ := h
    refine ⟨Q, hQ_mon, ?_⟩
    apply Subtype.ext
    change (algebraMap O E) (Q.eval₂ (algebraMap ℤ O) x) = 0
    rw [Polynomial.hom_eval₂]
    have hc : (algebraMap O E).comp (algebraMap ℤ O) = algebraMap ℤ E := RingHom.ext_int _ _
    rwa [hc]
  -- Pick minimal-degree monic polynomial P ∈ ℤ[X] annihilating x; its constant term is nonzero!
  classical
  have hex : ∃ d : ℕ, ∃ P : ℤ[X], P.natDegree = d ∧ P.Monic ∧ P.eval₂ (algebraMap ℤ O) x = 0 := by
    obtain ⟨Q, hQ_mon, hQ_ev⟩ := hx_int
    exact ⟨Q.natDegree, Q, rfl, hQ_mon, hQ_ev⟩
  set d := Nat.find hex
  obtain ⟨P, hP_deg, hP_mon, hP_ev⟩ := Nat.find_spec hex
  have hc0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    have hsplit : P = Polynomial.X * P.divX := by
      have h1 := Polynomial.X_mul_divX_add P
      rw [hc0, map_zero, add_zero] at h1
      exact h1.symm
    have hP0 : P ≠ 0 := hP_mon.ne_zero
    have hdivX_ne : P.divX ≠ 0 := fun h0 => hP0 (by rw [hsplit, h0, mul_zero])
    have hdeg_pos : 0 < P.natDegree := by
      by_contra h0
      have hd0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hd0
      rw [hP1, Polynomial.coeff_one_zero] at hc0
      exact one_ne_zero hc0
    have hdivX_deg : P.divX.natDegree < d := by
      have hsum := congrArg Polynomial.natDegree hsplit
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hdivX_ne, Polynomial.natDegree_X] at hsum
      omega
    have hdivX_mon : P.divX.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hsplit
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hP_mon.leadingCoeff] at hlc
      exact hlc.symm
    have hdivX_ev : P.divX.eval₂ (algebraMap ℤ O) x = 0 := by
      rw [hsplit, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hP_ev
      exact (mul_eq_zero.mp hP_ev).resolve_left hx0
    exact Nat.find_min hex hdivX_deg ⟨P.divX, rfl, hdivX_mon, hdivX_ev⟩
  have hc0_mem : ((P.coeff 0 : ℤ) : O) ∈ I := by
    have hsplit : P = Polynomial.X * P.divX + C (P.coeff 0) := (Polynomial.X_mul_divX_add P).symm
    rw [hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hP_ev
    have h1 : ((P.coeff 0 : ℤ) : O) = -(x * P.divX.eval₂ (algebraMap ℤ O) x) := by
      change algebraMap ℤ O (P.coeff 0) = _
      exact eq_neg_of_add_eq_zero_right hP_ev
    rw [h1]
    exact I.neg_mem (I.mul_mem_right _ hxI)
  refine ⟨(P.coeff 0).natAbs, Int.natAbs_pos.mpr hc0_ne, ?_⟩
  rcases Int.natAbs_eq (P.coeff 0) with h | h
  · have hcast : (((P.coeff 0).natAbs : ℕ) : O) = ((P.coeff 0 : ℤ) : O) := by
      have := congrArg (Int.castRingHom O) h
      simpa using this.symm
    rwa [hcast]
  · have hcast : (((P.coeff 0).natAbs : ℕ) : O) = -((P.coeff 0 : ℤ) : O) := by
      have := congrArg (Int.castRingHom O) h
      simp only [map_neg, map_natCast, Int.coe_castRingHom] at this
      rw [this, neg_neg]
    rw [hcast]
    exact I.neg_mem hc0_mem

private lemma localToGlobal_numberField (E : Type*) [Field E] [NumberField E] :
    LocalToGlobalProp E := by
  classical
  let O := NumberField.RingOfIntegers E
  intro N hN c _ hc_unit hloc
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  -- Write c = num / den with num, den ∈ O, den ≠ 0
  obtain ⟨⟨num, ⟨den, hden_nzd⟩⟩, hc_mk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors O) c
  dsimp only at hc_mk
  have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden_nzd
  have hdenE_ne : (den : E) ≠ 0 := fun h0 => hden_ne (Subtype.ext h0)
  have hc_den : c * (den : E) = (num : E) := by
    have hs := IsLocalization.mk'_spec' E num ⟨den, hden_nzd⟩
    rw [hc_mk, mul_comm] at hs
    exact hs
  let zO : O := num * den
  have hzE : (zO : E) = (den : E) ^ 2 * c := by
    change (num : E) * (den : E) = (den : E) ^ 2 * c
    rw [← hc_den]; ring
  have hz_unit : IsUnit (zO : E) := by
    rw [hzE]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hdenE_ne) hc0)
  have hzO_ne : zO ≠ 0 := fun h0 => hz_unit.ne_zero (congrArg Subtype.val h0)
  have hspan_z_ne : Ideal.span {zO} ≠ ⊥ := by
    intro h0; exact hzO_ne (Ideal.span_singleton_eq_bot.mp h0)
  have hN_ne : (N : O) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hspan_N_ne : Ideal.span {(N : O)} ≠ ⊥ := by
    intro h0; exact hN_ne (Ideal.span_singleton_eq_bot.mp h0)
  -- Helper: count of a prime ideal Q in normalizedFactors of (I * J) / I^k
  have hcount_mul : ∀ {I J : Ideal O}, I ≠ ⊥ → J ≠ ⊥ → ∀ Q : Ideal O,
      Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (I * J)) =
        Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors I) +
        Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) := by
    intro I J hI hJ Q
    have h := UniqueFactorizationMonoid.normalizedFactors_mul hI hJ
    rw [h, Multiset.count_add]
  have hcount_pow : ∀ {I : Ideal O}, I ≠ ⊥ → ∀ (k : ℕ) (Q : Ideal O),
      Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (I ^ k)) =
        k * Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors I) := by
    intro I hI k Q
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
  -- Key claim: for any prime factor 𝔓 of Ideal.span {zO} not containing N, its multiplicity is even!
  have heven : ∀ 𝔓 ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {zO}),
      (N : O) ∉ 𝔓 →
      Even (Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {zO}))) := by
    intro 𝔓 h𝔓_mem hN_nmem
    have h𝔓_prime : Prime 𝔓 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔓 h𝔓_mem
    have h𝔓_isPrime : 𝔓.IsPrime := Ideal.isPrime_of_prime h𝔓_prime
    have h𝔓_ne : 𝔓 ≠ ⊥ := h𝔓_prime.ne_zero
    -- Intersect 𝔓 with ℤ to get a prime p ∤ N
    let PZ : Ideal ℤ := 𝔓.comap (algebraMap ℤ O)
    have hPZ_prime : PZ.IsPrime := Ideal.comap_isPrime (algebraMap ℤ O) 𝔓
    have hPZ_ne : PZ ≠ ⊥ := by
      obtain ⟨n, hn_pos, hn_mem⟩ := exists_pos_nat_mem_ideal 𝔓 h𝔓_ne
      intro h0
      have hmem : (n : ℤ) ∈ PZ := by
        change algebraMap ℤ O (n : ℤ) ∈ 𝔓
        simpa using hn_mem
      rw [h0] at hmem
      exact Int.natCast_ne_zero.mpr hn_pos.ne' (Ideal.mem_bot.mp hmem)
    obtain ⟨pZ, hpZ_gen⟩ := IsPrincipalIdealRing.principal PZ
    have hpZ_ne : pZ ≠ 0 := by
      intro h0; rw [h0, Submodule.span_zero_singleton] at hpZ_gen; exact hPZ_ne hpZ_gen
    have hpZ_prime : Prime pZ := by
      have hpZ_gen' : PZ = Ideal.span {pZ} := hpZ_gen
      rw [← Ideal.span_singleton_prime hpZ_ne, ← hpZ_gen']
      exact hPZ_prime
    let p : ℕ := pZ.natAbs
    have hp_prime : p.Prime := by
      rw [Nat.prime_iff_prime_int]
      exact (Int.associated_natAbs pZ).prime hpZ_prime
    have hp_mem : (p : O) ∈ 𝔓 := by
      have hpZ_mem : pZ ∈ PZ := by rw [hpZ_gen]; exact Ideal.subset_span (Set.mem_singleton _)
      have hpZ_in : (pZ : O) ∈ 𝔓 := by
        have : algebraMap ℤ O pZ ∈ 𝔓 := hpZ_mem
        simpa using this
      rcases Int.natAbs_eq pZ with h | h
      · have : (p : O) = (pZ : O) := by
          have := congrArg (Int.castRingHom O) h; simpa [p] using this.symm
        rwa [this]
      · have : (p : O) = -(pZ : O) := by
          have := congrArg (Int.castRingHom O) h
          simp only [map_neg, map_natCast, Int.coe_castRingHom] at this
          rw [this, neg_neg]
        rw [this]; exact 𝔓.neg_mem hpZ_in
    have hp_ndvd_N : ¬ p ∣ N := by
      intro ⟨q, hq⟩
      apply hN_nmem
      have : (N : O) = (p : O) * (q : O) := by rw [hq, Nat.cast_mul]
      rw [this]
      exact 𝔓.mul_mem_right _ hp_mem
    obtain ⟨w, v, hcw, hw, t, r, htr⟩ := hloc p hp_prime hp_ndvd_N
    let wO : O := ⟨w, hw⟩
    let tO : O := t
    let rO : O := r
    have hw_nmem : wO ∉ 𝔓 := by
      intro hw_in
      have htrO : wO * tO + (p : O) * rO = 1 := htr
      have h1 : (1 : O) ∈ 𝔓 := by
        rw [← htrO]
        exact 𝔓.add_mem (𝔓.mul_mem_right tO hw_in) (𝔓.mul_mem_right rO hp_mem)
      exact h𝔓_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h1 isUnit_one)
    have hwO_ne : wO ≠ 0 := fun h0 => hw_nmem (h0 ▸ 𝔓.zero_mem)
    -- Write v * den = α / β in E with α, β ∈ O, β ≠ 0
    obtain ⟨⟨α, ⟨β, hβ_nzd⟩⟩, hv_mk⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors O) (v * (den : E))
    dsimp only at hv_mk
    have hβ_ne : β ≠ 0 := nonZeroDivisors.ne_zero hβ_nzd
    have hv_eq : v * (den : E) * (β : E) = (α : E) := by
      have hs := IsLocalization.mk'_spec' E α ⟨β, hβ_nzd⟩
      rw [hv_mk, mul_comm] at hs
      exact hs
    have hrel_O : zO * β ^ 2 = wO * α ^ 2 := by
      apply Subtype.ext
      change (zO : E) * (β : E) ^ 2 = w * (α : E) ^ 2
      rw [hzE, hcw, ← hv_eq]; ring
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), mul_zero] at hrel_O
      exact mul_ne_zero hzO_ne (pow_ne_zero 2 hβ_ne) hrel_O
    have hspan_eq : Ideal.span {zO} * Ideal.span {β} ^ 2 = Ideal.span {wO} * Ideal.span {α} ^ 2 := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hrel_O]
    have hβs_ne : Ideal.span {β} ≠ ⊥ := fun h0 => hβ_ne (Ideal.span_singleton_eq_bot.mp h0)
    have hαs_ne : Ideal.span {α} ≠ ⊥ := fun h0 => hα_ne (Ideal.span_singleton_eq_bot.mp h0)
    have hws_ne : Ideal.span {wO} ≠ ⊥ := fun h0 => hwO_ne (Ideal.span_singleton_eq_bot.mp h0)
    have hc_eq := congrArg (fun I : Ideal O =>
      Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors I)) hspan_eq
    rw [hcount_mul hspan_z_ne (pow_ne_zero 2 hβs_ne), hcount_pow hβs_ne 2,
      hcount_mul hws_ne (pow_ne_zero 2 hαs_ne), hcount_pow hαs_ne 2] at hc_eq
    have hw_count0 : Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {wO})) = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      have hdvd : 𝔓 ∣ Ideal.span {wO} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
      have hle : Ideal.span {wO} ≤ 𝔓 := Ideal.dvd_iff_le.mp hdvd
      exact hw_nmem (hle (Ideal.subset_span (Set.mem_singleton _)))
    rw [hw_count0, zero_add] at hc_eq
    exact ⟨Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})) -
      Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {β})), by omega⟩
  -- Build a = ∏_{𝔓 ∈ S} 𝔓^(e_𝔓 / 2) and m = (normalizedFactors (span {zO})).card
  let fz := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {zO})
  let S : Finset (Ideal O) := fz.toFinset.filter (fun 𝔓 => (N : O) ∉ 𝔓)
  let aO : Ideal O := ∏ 𝔓 ∈ S, 𝔓 ^ (Multiset.count 𝔓 fz / 2)
  let m : ℕ := fz.card
  have haO_ne : aO ≠ ⊥ := by
    have hprod_ne : ∀ s : Finset (Ideal O), (∀ Q ∈ s, Q ≠ ⊥) →
        (∏ Q ∈ s, Q ^ (Multiset.count Q fz / 2)) ≠ ⊥ := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [Ideal.one_eq_top]
      | insert Q s hQ ih =>
        rw [Finset.prod_insert hQ]
        exact mul_ne_zero (pow_ne_zero _ (hs Q (Finset.mem_insert_self _ _)))
          (ih fun R hR => hs R (Finset.mem_insert_of_mem hR))
    refine hprod_ne S fun Q hQ => ?_
    have hQm : Q ∈ fz := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQm).ne_zero
  -- Count of any prime Q in normalizedFactors aO
  have hcount_aO : ∀ Q : Ideal O,
      Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors aO) =
        if Q ∈ S then Multiset.count Q fz / 2 else 0 := by
    have hgen : ∀ s : Finset (Ideal O), (∀ P ∈ s, Prime P) → ∀ Q : Ideal O,
        Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors
          (∏ P ∈ s, P ^ (Multiset.count P fz / 2))) =
          if Q ∈ s then Multiset.count Q fz / 2 else 0 := by
      intro s hs Q
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, UniqueFactorizationMonoid.normalizedFactors_one]
        simp
      | insert P s hP ih =>
        have hP_prime : Prime P := hs P (Finset.mem_insert_self _ _)
        have hs_prime : ∀ R ∈ s, Prime R := fun R hR => hs R (Finset.mem_insert_of_mem hR)
        have hprod_ne_gen : ∀ s' : Finset (Ideal O), (∀ R ∈ s', Prime R) →
            (∏ R ∈ s', R ^ (Multiset.count R fz / 2)) ≠ ⊥ := by
          intro s'
          induction s' using Finset.induction_on with
          | empty => intro _; simp [Ideal.one_eq_top]
          | insert R s'' hR ih' =>
            intro hs''
            rw [Finset.prod_insert hR]
            exact mul_ne_zero (pow_ne_zero _ (hs'' R (Finset.mem_insert_self _ _)).ne_zero)
              (ih' fun T hT => hs'' T (Finset.mem_insert_of_mem hT))
        have hprod_ne : (∏ R ∈ s, R ^ (Multiset.count R fz / 2)) ≠ ⊥ := hprod_ne_gen s hs_prime
        rw [Finset.prod_insert hP, hcount_mul (pow_ne_zero _ hP_prime.ne_zero) hprod_ne,
          hcount_pow hP_prime.ne_zero, ih hs_prime,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible,
          normalize_eq P, Multiset.count_singleton]
        by_cases hQP : Q = P
        · subst hQP
          rw [if_pos rfl, if_neg hP, if_pos (Finset.mem_insert_self _ _), mul_one, add_zero]
        · rw [if_neg hQP, mul_zero, zero_add]
          by_cases hQs : Q ∈ s
          · rw [if_pos hQs, if_pos (Finset.mem_insert_of_mem hQs)]
          · rw [if_neg hQs, if_neg (by simp [hQP, hQs])]
    exact hgen S fun P hP =>
      UniqueFactorizationMonoid.prime_of_normalized_factor P
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
  have hspan_Nm_ne : Ideal.span {(N : O) ^ m} ≠ ⊥ := by
    rw [← Ideal.span_singleton_pow]; exact pow_ne_zero m hspan_N_ne
  have hle1_O : Ideal.span {(N : O) ^ m} * Ideal.span {zO} ≤ aO ^ 2 := by
    rw [← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero 2 haO_ne) (mul_ne_zero hspan_Nm_ne hspan_z_ne),
      Multiset.le_iff_count]
    intro Q
    rw [← Ideal.span_singleton_pow, hcount_mul (pow_ne_zero m hspan_N_ne) hspan_z_ne,
      hcount_pow hspan_N_ne m, hcount_pow haO_ne 2, hcount_aO]
    by_cases hQS : Q ∈ S
    · rw [if_pos hQS]
      have hQ_mem : Q ∈ fz := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQS).1
      have hQ_nN : (N : O) ∉ Q := (Finset.mem_filter.mp hQS).2
      obtain ⟨k, hk⟩ := heven Q hQ_mem hQ_nN
      change 2 * (Multiset.count Q fz / 2) ≤ _ + Multiset.count Q fz
      omega
    · rw [if_neg hQS, mul_zero]; exact Nat.zero_le _
  have hle2_O : Ideal.span {(N : O) ^ m} * aO ^ 2 ≤ Ideal.span {zO} := by
    rw [← Ideal.dvd_iff_le,
      UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hspan_z_ne (mul_ne_zero hspan_Nm_ne (pow_ne_zero 2 haO_ne)),
      Multiset.le_iff_count]
    intro Q
    rw [← Ideal.span_singleton_pow, hcount_mul (pow_ne_zero m hspan_N_ne) (pow_ne_zero 2 haO_ne),
      hcount_pow hspan_N_ne m, hcount_pow haO_ne 2, hcount_aO]
    by_cases hQ_mem : Q ∈ fz
    · by_cases hQ_N : (N : O) ∈ Q
      · have hQ_nS : Q ∉ S := fun h => (Finset.mem_filter.mp h).2 hQ_N
        rw [if_neg hQ_nS, mul_zero, add_zero]
        have hQ_prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
        have hQ_dvd_N : Q ∣ Ideal.span {(N : O)} := Ideal.dvd_iff_le.mpr
          (Ideal.span_singleton_le_iff_mem _ |>.mpr hQ_N)
        have hcount_N_pos : 1 ≤ Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})) := by
          have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            hQ_prime.ne_zero hspan_N_ne).mp hQ_dvd_N
          have hc := Multiset.le_iff_count.mp hle Q
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hQ_prime.irreducible,
            normalize_eq Q, Multiset.count_singleton, if_pos rfl] at hc
          exact hc
        have hle_m : Multiset.count Q fz ≤ m := Multiset.count_le_card Q fz
        have hmul_le : m ≤ m * Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : O)})) :=
          Nat.le_mul_of_pos_right m hcount_N_pos
        exact hle_m.trans hmul_le
      · have hQS : Q ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hQ_mem, hQ_N⟩
        rw [if_pos hQS]
        obtain ⟨k, hk⟩ := heven Q hQ_mem hQ_N
        have hk' : Multiset.count Q fz = k + k := hk
        change Multiset.count Q fz ≤ _ + 2 * (Multiset.count Q fz / 2)
        omega
    · have h0 : Multiset.count Q fz = 0 := Multiset.count_eq_zero.mpr hQ_mem
      change Multiset.count Q fz ≤ _
      rw [h0]; exact Nat.zero_le _
  refine ⟨(zO : E), (den : E)⁻¹, hz_unit, ?_, zO.2, aO, m, hle1_O, hle2_O⟩
  rw [hzE]; field_simp [hdenE_ne]

/-! ### Part 4: Transport along `RingEquiv`, finite products, and `RatFunc ℚ` / `AdjoinRoot h` -/

private lemma localToGlobal_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra ℚ R₁] [Algebra ℚ R₂] [Algebra ℤ R₁] [Algebra ℤ R₂]
    (e : R₁ ≃+* R₂) (h₂ : LocalToGlobalProp R₂) : LocalToGlobalProp R₁ := by
  have hmap_int : ∀ x : R₁, x ∈ integralClosure ℤ R₁ ↔ e x ∈ integralClosure ℤ R₂ := by
    intro x
    constructor
    · rintro ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      have h1 := congrArg e.toRingHom hQ_ev
      rw [map_zero, Polynomial.hom_eval₂] at h1
      have hcomp : e.toRingHom.comp (algebraMap ℤ R₁) = algebraMap ℤ R₂ := RingHom.ext_int _ _
      rwa [hcomp] at h1
    · rintro ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      have h1 := congrArg e.symm.toRingHom hQ_ev
      rw [map_zero, Polynomial.hom_eval₂] at h1
      have hxe : e.symm.toRingHom (e x) = x := e.symm_apply_apply x
      have hcomp : e.symm.toRingHom.comp (algebraMap ℤ R₂) = algebraMap ℤ R₁ := RingHom.ext_int _ _
      rwa [hxe, hcomp] at h1
  have hmap_rat : ∀ x : R₁, IsIntegral ℚ x → IsIntegral ℚ (e x) := by
    intro x ⟨Q, hQ_mon, hQ_ev⟩
    refine ⟨Q, hQ_mon, ?_⟩
    have h1 := congrArg e.toRingHom hQ_ev
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hcomp : e.toRingHom.comp (algebraMap ℚ R₁) = algebraMap ℚ R₂ := RingHom.ext_rat _ _
    rwa [hcomp] at h1
  let eO : integralClosure ℤ R₁ ≃+* integralClosure ℤ R₂ :=
    { toFun := fun x => ⟨e x.1, (hmap_int x.1).mp x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hmap_int (e.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  intro N hN c hc_rat hc_u hloc
  have hloc₂ : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ z u : R₂, e c = z * u ^ 2 ∧
        ∃ (hz : z ∈ integralClosure ℤ R₂) (t r : integralClosure ℤ R₂),
          (⟨z, hz⟩ : integralClosure ℤ R₂) * t + (p : integralClosure ℤ R₂) * r = 1 := by
    intro p hp hndvd
    obtain ⟨z, u, hczu, hz, t, r, htr⟩ := hloc p hp hndvd
    refine ⟨e z, e u, ?_, (hmap_int z).mp hz, eO t, eO r, ?_⟩
    · rw [hczu, map_mul, map_pow]
    · have h1 := congrArg eO htr
      rw [map_add, map_mul, map_mul, map_natCast, map_one] at h1
      exact h1
  obtain ⟨z, u, hz_u, hczu, hz, a, m, hle1, hle2⟩ :=
    h₂ N hN (e c) (hmap_rat c hc_rat) (hc_u.map e.toRingHom) hloc₂
  refine ⟨e.symm z, e.symm u, hz_u.map e.symm.toRingHom, ?_,
    (hmap_int (e.symm z)).mpr (by simp [hz]), a.map eO.symm.toRingHom, m, ?_, ?_⟩
  · apply e.injective
    rw [map_mul, map_pow, e.apply_symm_apply, e.apply_symm_apply, hczu]
  · have hm := Ideal.map_mono (f := eO.symm.toRingHom) hle1
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow, map_pow, map_natCast] at hm
    exact hm
  · have hm := Ideal.map_mono (f := eO.symm.toRingHom) hle2
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow, map_pow, map_natCast] at hm
    exact hm

private lemma localToGlobal_prod {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra ℚ R₁] [Algebra ℚ R₂] [Algebra ℤ R₁] [Algebra ℤ R₂]
    (h₁ : LocalToGlobalProp R₁) (h₂ : LocalToGlobalProp R₂) :
    LocalToGlobalProp (R₁ × R₂) := by
  have hmem_prod : ∀ x : R₁ × R₂,
      x ∈ integralClosure ℤ (R₁ × R₂) ↔
      x.1 ∈ integralClosure ℤ R₁ ∧ x.2 ∈ integralClosure ℤ R₂ := by
    intro ⟨x₁, x₂⟩
    constructor
    · rintro ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨⟨Q, hQ_mon, ?_⟩, ⟨Q, hQ_mon, ?_⟩⟩
      · have h := congrArg (RingHom.fst R₁ R₂) hQ_ev
        rw [map_zero, Polynomial.hom_eval₂] at h
        have hc : (RingHom.fst R₁ R₂).comp (algebraMap ℤ (R₁ × R₂)) = algebraMap ℤ R₁ :=
          RingHom.ext_int _ _
        rwa [hc] at h
      · have h := congrArg (RingHom.snd R₁ R₂) hQ_ev
        rw [map_zero, Polynomial.hom_eval₂] at h
        have hc : (RingHom.snd R₁ R₂).comp (algebraMap ℤ (R₁ × R₂)) = algebraMap ℤ R₂ :=
          RingHom.ext_int _ _
        rwa [hc] at h
    · rintro ⟨⟨Q₁, hQ₁_mon, hQ₁_ev⟩, ⟨Q₂, hQ₂_mon, hQ₂_ev⟩⟩
      refine ⟨Q₁ * Q₂, hQ₁_mon.mul hQ₂_mon, ?_⟩
      rw [Polynomial.eval₂_mul]
      ext
      · change (Q₁.eval₂ (algebraMap ℤ (R₁ × R₂)) (x₁, x₂)).1 *
          (Q₂.eval₂ (algebraMap ℤ (R₁ × R₂)) (x₁, x₂)).1 = 0
        have hf : (Q₁.eval₂ (algebraMap ℤ (R₁ × R₂)) (x₁, x₂)).1 =
            Q₁.eval₂ (algebraMap ℤ R₁) x₁ := by
          change RingHom.fst R₁ R₂ (Q₁.eval₂ _ _) = _
          rw [Polynomial.hom_eval₂]
          have hc : (RingHom.fst R₁ R₂).comp (algebraMap ℤ (R₁ × R₂)) = algebraMap ℤ R₁ :=
            RingHom.ext_int _ _
          rw [hc]; rfl
        rw [hf, hQ₁_ev, zero_mul]
      · change (Q₁.eval₂ (algebraMap ℤ (R₁ × R₂)) (x₁, x₂)).2 *
          (Q₂.eval₂ (algebraMap ℤ (R₁ × R₂)) (x₁, x₂)).2 = 0
        have hs : (Q₂.eval₂ (algebraMap ℤ (R₁ × R₂)) (x₁, x₂)).2 =
            Q₂.eval₂ (algebraMap ℤ R₂) x₂ := by
          change RingHom.snd R₁ R₂ (Q₂.eval₂ _ _) = _
          rw [Polynomial.hom_eval₂]
          have hc : (RingHom.snd R₁ R₂).comp (algebraMap ℤ (R₁ × R₂)) = algebraMap ℤ R₂ :=
            RingHom.ext_int _ _
          rw [hc]; rfl
        rw [hs, hQ₂_ev, mul_zero]
  let eProd : integralClosure ℤ (R₁ × R₂) ≃+* integralClosure ℤ R₁ × integralClosure ℤ R₂ :=
    { toFun := fun x => (⟨x.1.1, ((hmem_prod x.1).mp x.2).1⟩, ⟨x.1.2, ((hmem_prod x.1).mp x.2).2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), (hmem_prod _).mpr ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  intro N hN ⟨c₁, c₂⟩ hc_rat hc_u hloc
  have hc₁_rat : IsIntegral ℚ c₁ := by
    obtain ⟨Q, hQ_mon, hQ_ev⟩ := hc_rat
    refine ⟨Q, hQ_mon, ?_⟩
    have h := congrArg (RingHom.fst R₁ R₂) hQ_ev
    rw [map_zero, Polynomial.hom_eval₂] at h
    have hc : (RingHom.fst R₁ R₂).comp (algebraMap ℚ (R₁ × R₂)) = algebraMap ℚ R₁ :=
      RingHom.ext_rat _ _
    rwa [hc] at h
  have hc₂_rat : IsIntegral ℚ c₂ := by
    obtain ⟨Q, hQ_mon, hQ_ev⟩ := hc_rat
    refine ⟨Q, hQ_mon, ?_⟩
    have h := congrArg (RingHom.snd R₁ R₂) hQ_ev
    rw [map_zero, Polynomial.hom_eval₂] at h
    have hc : (RingHom.snd R₁ R₂).comp (algebraMap ℚ (R₁ × R₂)) = algebraMap ℚ R₂ :=
      RingHom.ext_rat _ _
    rwa [hc] at h
  have hloc₁ : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ z u : R₁, c₁ = z * u ^ 2 ∧
        ∃ (hz : z ∈ integralClosure ℤ R₁) (t r : integralClosure ℤ R₁),
          (⟨z, hz⟩ : integralClosure ℤ R₁) * t + (p : integralClosure ℤ R₁) * r = 1 := by
    intro p hp hndvd
    obtain ⟨⟨z₁, z₂⟩, ⟨u₁, u₂⟩, hczu, hz, t, r, htr⟩ := hloc p hp hndvd
    refine ⟨z₁, u₁, congrArg Prod.fst hczu, ((hmem_prod _).mp hz).1, (eProd t).1, (eProd r).1, ?_⟩
    have h1 := congrArg (fun x => (eProd x).1) htr
    simp only [map_add, map_mul, map_natCast, map_one, Prod.fst_add, Prod.fst_mul, Prod.fst_one] at h1
    exact h1
  have hloc₂ : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ z u : R₂, c₂ = z * u ^ 2 ∧
        ∃ (hz : z ∈ integralClosure ℤ R₂) (t r : integralClosure ℤ R₂),
          (⟨z, hz⟩ : integralClosure ℤ R₂) * t + (p : integralClosure ℤ R₂) * r = 1 := by
    intro p hp hndvd
    obtain ⟨⟨z₁, z₂⟩, ⟨u₁, u₂⟩, hczu, hz, t, r, htr⟩ := hloc p hp hndvd
    refine ⟨z₂, u₂, congrArg Prod.snd hczu, ((hmem_prod _).mp hz).2, (eProd t).2, (eProd r).2, ?_⟩
    have h1 := congrArg (fun x => (eProd x).2) htr
    simp only [map_add, map_mul, map_natCast, map_one, Prod.snd_add, Prod.snd_mul, Prod.snd_one] at h1
    exact h1
  obtain ⟨z₁, u₁, hz₁_u, hczu₁, hz₁, a₁, m₁, hle1₁, hle2₁⟩ :=
    h₁ N hN c₁ hc₁_rat (hc_u.map (RingHom.fst R₁ R₂)) hloc₁
  obtain ⟨z₂, u₂, hz₂_u, hczu₂, hz₂, a₂, m₂, hle1₂, hle2₂⟩ :=
    h₂ N hN c₂ hc₂_rat (hc_u.map (RingHom.snd R₁ R₂)) hloc₂
  let m := max m₁ m₂
  let aProd : Ideal (integralClosure ℤ R₁ × integralClosure ℤ R₂) := Ideal.prod a₁ a₂
  let a : Ideal (integralClosure ℤ (R₁ × R₂)) := aProd.map eProd.symm.toRingHom
  have hz_u : IsUnit ((z₁, z₂) : R₁ × R₂) := by
    obtain ⟨v₁, hv₁⟩ := hz₁_u.exists_right_inv
    obtain ⟨v₂, hv₂⟩ := hz₂_u.exists_right_inv
    exact IsUnit.of_mul_eq_one (v₁, v₂) (Prod.ext hv₁ hv₂)
  have hprod_sq : aProd ^ 2 = Ideal.prod (a₁ ^ 2) (a₂ ^ 2) := by
    rw [sq, sq, sq]
    ext ⟨x₁, x₂⟩
    constructor
    · intro hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · rintro ⟨r₁, r₂⟩ hr ⟨s₁, s₂⟩ hs
        exact ⟨Ideal.mul_mem_mul hr.1 hs.1, Ideal.mul_mem_mul hr.2 hs.2⟩
      · intro u v hu hv
        exact ⟨(a₁ * a₁).add_mem hu.1 hv.1, (a₂ * a₂).add_mem hu.2 hv.2⟩
    · rintro ⟨hx₁, hx₂⟩
      have h1 : ∀ y ∈ a₁ * a₁, (y, (0 : integralClosure ℤ R₂)) ∈ aProd * aProd := fun y hy => by
        refine Submodule.mul_induction_on hy ?_ ?_
        · intro r hr s hs
          have hr' : (r, (0 : integralClosure ℤ R₂)) ∈ aProd := ⟨hr, a₂.zero_mem⟩
          have hs' : (s, (0 : integralClosure ℤ R₂)) ∈ aProd := ⟨hs, a₂.zero_mem⟩
          simpa using Ideal.mul_mem_mul hr' hs'
        · intro u v hu hv; simpa using (aProd * aProd).add_mem hu hv
      have h2 : ∀ y ∈ a₂ * a₂, ((0 : integralClosure ℤ R₁), y) ∈ aProd * aProd := fun y hy => by
        refine Submodule.mul_induction_on hy ?_ ?_
        · intro r hr s hs
          have hr' : ((0 : integralClosure ℤ R₁), r) ∈ aProd := ⟨a₁.zero_mem, hr⟩
          have hs' : ((0 : integralClosure ℤ R₁), s) ∈ aProd := ⟨a₁.zero_mem, hs⟩
          simpa using Ideal.mul_mem_mul hr' hs'
        · intro u v hu hv; simpa using (aProd * aProd).add_mem hu hv
      simpa using (aProd * aProd).add_mem (h1 x₁ hx₁) (h2 x₂ hx₂)
  have hle1_prod : Ideal.span {((N : integralClosure ℤ R₁), (N : integralClosure ℤ R₂)) ^ m} *
      Ideal.span {(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩)} ≤ aProd ^ 2 := by
    rw [hprod_sq, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    constructor
    · have h1 : (N : integralClosure ℤ R₁) ^ m₁ * ⟨z₁, hz₁⟩ ∈ a₁ ^ 2 :=
        hle1₁ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_singleton _)))
      have hEq : (N : integralClosure ℤ R₁) ^ m * ⟨z₁, hz₁⟩ =
          (N : integralClosure ℤ R₁) ^ (m - m₁) * ((N : integralClosure ℤ R₁) ^ m₁ * ⟨z₁, hz₁⟩) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left m₁ m₂)]
      change (N : integralClosure ℤ R₁) ^ m * ⟨z₁, hz₁⟩ ∈ a₁ ^ 2
      rw [hEq]; exact (a₁ ^ 2).mul_mem_left _ h1
    · have h2 : (N : integralClosure ℤ R₂) ^ m₂ * ⟨z₂, hz₂⟩ ∈ a₂ ^ 2 :=
        hle1₂ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_singleton _)))
      have hEq : (N : integralClosure ℤ R₂) ^ m * ⟨z₂, hz₂⟩ =
          (N : integralClosure ℤ R₂) ^ (m - m₂) * ((N : integralClosure ℤ R₂) ^ m₂ * ⟨z₂, hz₂⟩) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right m₁ m₂)]
      change (N : integralClosure ℤ R₂) ^ m * ⟨z₂, hz₂⟩ ∈ a₂ ^ 2
      rw [hEq]; exact (a₂ ^ 2).mul_mem_left _ h2
  have hle2_prod : Ideal.span {((N : integralClosure ℤ R₁), (N : integralClosure ℤ R₂)) ^ m} *
      aProd ^ 2 ≤ Ideal.span {(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩)} := by
    rw [hprod_sq, Ideal.mul_le]
    rintro ⟨r₁, r₂⟩ hr ⟨s₁, s₂⟩ hs
    rw [Ideal.mem_span_singleton] at hr ⊢
    obtain ⟨⟨q₁, q₂⟩, hq⟩ := hr
    have hr1 : r₁ = (N : integralClosure ℤ R₁) ^ m * q₁ := congrArg Prod.fst hq
    have hr2 : r₂ = (N : integralClosure ℤ R₂) ^ m * q₂ := congrArg Prod.snd hq
    have hm1 : (N : integralClosure ℤ R₁) ^ m₁ * s₁ ∈ Ideal.span {⟨z₁, hz₁⟩} :=
      hle2₁ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hs.1)
    have hm2 : (N : integralClosure ℤ R₂) ^ m₂ * s₂ ∈ Ideal.span {⟨z₂, hz₂⟩} :=
      hle2₂ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hs.2)
    obtain ⟨t₁, ht₁⟩ := Ideal.mem_span_singleton.mp hm1
    obtain ⟨t₂, ht₂⟩ := Ideal.mem_span_singleton.mp hm2
    refine ⟨((N : integralClosure ℤ R₁) ^ (m - m₁) * q₁ * t₁,
             (N : integralClosure ℤ R₂) ^ (m - m₂) * q₂ * t₂), ?_⟩
    refine Prod.ext ?_ ?_
    · change r₁ * s₁ = ⟨z₁, hz₁⟩ * ((N : integralClosure ℤ R₁) ^ (m - m₁) * q₁ * t₁)
      have hp : (N : integralClosure ℤ R₁) ^ m =
          (N : integralClosure ℤ R₁) ^ (m - m₁) * (N : integralClosure ℤ R₁) ^ m₁ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left m₁ m₂)]
      rw [hr1, hp]
      calc (N : integralClosure ℤ R₁) ^ (m - m₁) * (N : integralClosure ℤ R₁) ^ m₁ * q₁ * s₁
          = (N : integralClosure ℤ R₁) ^ (m - m₁) * q₁ * ((N : integralClosure ℤ R₁) ^ m₁ * s₁) := by ring
        _ = (N : integralClosure ℤ R₁) ^ (m - m₁) * q₁ * (⟨z₁, hz₁⟩ * t₁) := by rw [ht₁]
        _ = ⟨z₁, hz₁⟩ * ((N : integralClosure ℤ R₁) ^ (m - m₁) * q₁ * t₁) := by ring
    · change r₂ * s₂ = ⟨z₂, hz₂⟩ * ((N : integralClosure ℤ R₂) ^ (m - m₂) * q₂ * t₂)
      have hp : (N : integralClosure ℤ R₂) ^ m =
          (N : integralClosure ℤ R₂) ^ (m - m₂) * (N : integralClosure ℤ R₂) ^ m₂ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right m₁ m₂)]
      rw [hr2, hp]
      calc (N : integralClosure ℤ R₂) ^ (m - m₂) * (N : integralClosure ℤ R₂) ^ m₂ * q₂ * s₂
          = (N : integralClosure ℤ R₂) ^ (m - m₂) * q₂ * ((N : integralClosure ℤ R₂) ^ m₂ * s₂) := by ring
        _ = (N : integralClosure ℤ R₂) ^ (m - m₂) * q₂ * (⟨z₂, hz₂⟩ * t₂) := by rw [ht₂]
        _ = ⟨z₂, hz₂⟩ * ((N : integralClosure ℤ R₂) ^ (m - m₂) * q₂ * t₂) := by ring
  refine ⟨(z₁, z₂), (u₁, u₂), hz_u, Prod.ext hczu₁ hczu₂, (hmem_prod _).mpr ⟨hz₁, hz₂⟩, a, m, ?_, ?_⟩
  · have hm := Ideal.map_mono (f := eProd.symm.toRingHom) hle1_prod
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow, map_pow] at hm
    exact hm
  · have hm := Ideal.map_mono (f := eProd.symm.toRingHom) hle2_prod
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow, map_pow] at hm
    exact hm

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

private lemma localToGlobal_of_subalg_numberField {L : Type*} [Field L] [CharZero L]
    [Algebra ℤ L]
    (hfin : FiniteDimensional ℚ (integralClosure ℚ L)) :
    LocalToGlobalProp L := by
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
        change (q • x : integralClosure ℚ L).1 = constFieldVal (algebraMap ℚ (ConstField L) q * ConstField.mk x)
        rw [map_mul, hval_rat]
        exact Algebra.smul_def q (x : L) }
  have hfinE : FiniteDimensional ℚ (ConstField L) := Module.Finite.equiv eLin
  have hnfE : NumberField (ConstField L) := ⟨⟩
  have hmem_E : ∀ x : L, x ∈ integralClosure ℤ L → IsIntegral ℚ x := fun x hx => by
    obtain ⟨Q, hQ_mon, hQ_ev⟩ := hx
    refine ⟨Q.map (Int.castRingHom ℚ), hQ_mon.map (Int.castRingHom ℚ), ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := RingHom.ext_int _ _
    rwa [hc]
  have hiff_int : ∀ x : ConstField L,
      x ∈ integralClosure ℤ (ConstField L) ↔ constFieldVal x ∈ integralClosure ℤ L := by
    intro x
    constructor
    · rintro ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      have h1 := congrArg (constFieldVal (L := L)) hQ_ev
      rw [map_zero, Polynomial.hom_eval₂] at h1
      have hc : (constFieldVal (L := L)).comp (algebraMap ℤ (ConstField L)) = algebraMap ℤ L :=
        RingHom.ext_int _ _
      rwa [hc] at h1
    · rintro ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      apply constFieldVal_inj
      rw [map_zero, Polynomial.hom_eval₂]
      have hc : (constFieldVal (L := L)).comp (algebraMap ℤ (ConstField L)) = algebraMap ℤ L :=
        RingHom.ext_int _ _
      rwa [hc]
  let eO : integralClosure ℤ L ≃+* integralClosure ℤ (ConstField L) :=
    { toFun := fun x => ⟨ConstField.mk ⟨x.1, hmem_E x.1 x.2⟩, (hiff_int _).mpr x.2⟩
      invFun := fun y => ⟨constFieldVal y.1, (hiff_int y.1).mp y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  intro N hN c hc_rat hc_u hloc
  let cE : ConstField L := ConstField.mk ⟨c, hc_rat⟩
  have hcE_u : IsUnit cE := by
    apply isUnit_iff_ne_zero.mpr
    intro h0; exact hc_u.ne_zero (congrArg constFieldVal h0)
  have hlocE : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ z u : ConstField L, cE = z * u ^ 2 ∧
        ∃ (hz : z ∈ integralClosure ℤ (ConstField L)) (t r : integralClosure ℤ (ConstField L)),
          (⟨z, hz⟩ : integralClosure ℤ (ConstField L)) * t +
            (p : integralClosure ℤ (ConstField L)) * r = 1 := by
    intro p hp hndvd
    obtain ⟨z, u, hczu, hz, t, r, htr⟩ := hloc p hp hndvd
    have hz_rat : IsIntegral ℚ z := hmem_E z hz
    have hu_rat : IsIntegral ℚ u := by
      have hz_ne : z ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hczu; exact hc_u.ne_zero hczu
      have hu2_rat : IsIntegral ℚ (u ^ 2) := by
        let zE : ConstField L := ConstField.mk ⟨z, hz_rat⟩
        have hzE_u : IsUnit zE :=
          isUnit_iff_ne_zero.mpr fun h0 => hz_ne (congrArg constFieldVal h0)
        have hEq : u ^ 2 = constFieldVal (cE * zE⁻¹) := by
          rw [map_mul]
          have hinv : constFieldVal zE⁻¹ = z⁻¹ := by
            apply mul_left_cancel₀ hz_ne
            rw [mul_inv_cancel₀ hz_ne]
            have h1 := congrArg (constFieldVal (L := L)) (mul_inv_cancel₀ hzE_u.ne_zero)
            rw [map_mul, map_one] at h1
            exact h1
          rw [hinv]; change u ^ 2 = c * z⁻¹
          rw [hczu]; field_simp [hz_ne]
        rw [hEq]; exact (cE * zE⁻¹).toSub.2
      -- u is root of X^2 - u^2 over E, hence integral over ℚ
      obtain ⟨Q, hQ_mon, hQ_ev⟩ := hu2_rat
      refine ⟨Q.comp (X ^ 2), ?_, ?_⟩
      · exact hQ_mon.comp (Polynomial.monic_X_pow 2) (by simp)
      · rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]; exact hQ_ev
    refine ⟨ConstField.mk ⟨z, hz_rat⟩, ConstField.mk ⟨u, hu_rat⟩, ?_,
      (hiff_int _).mpr hz, eO t, eO r, ?_⟩
    · apply constFieldVal_inj
      rw [map_mul, map_pow]; exact hczu
    · have h1 := congrArg eO htr
      rw [map_add, map_mul, map_mul, map_natCast, map_one] at h1
      exact h1
  have hcE_rat : IsIntegral ℚ cE := (Algebra.IsIntegral.of_finite ℚ (ConstField L)).isIntegral cE
  obtain ⟨z, u, hz_u, hczu, hz, a, m, hle1, hle2⟩ :=
    localToGlobal_numberField (ConstField L) N hN cE hcE_rat hcE_u hlocE
  refine ⟨constFieldVal z, constFieldVal u, hz_u.map constFieldVal,
    by have := congrArg constFieldVal hczu; simpa [cE, constFieldVal, map_mul, map_pow] using this,
    (hiff_int z).mp hz, a.map eO.symm.toRingHom, m, ?_, ?_⟩
  · have hm := Ideal.map_mono (f := eO.symm.toRingHom) hle1
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow, map_pow, map_natCast] at hm
    exact hm
  · have hm := Ideal.map_mono (f := eO.symm.toRingHom) hle2
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow, map_pow, map_natCast] at hm
    exact hm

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

private lemma localToGlobal_ratFunc : LocalToGlobalProp (RatFunc ℚ) := by
  have hfin : FiniteDimensional ℚ (integralClosure ℚ (RatFunc ℚ)) := by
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
  exact localToGlobal_of_subalg_numberField hfin

private lemma localToGlobal_adjoinRoot_irred {h : (RatFunc ℚ)[X]}
    (hh_mon : h.Monic) (hh_irr : Irreducible h) :
    LocalToGlobalProp (AdjoinRoot h) := by
  let _ : Fact (Irreducible h) := ⟨hh_irr⟩
  have : CharZero (AdjoinRoot h) :=
    charZero_of_injective_algebraMap (AdjoinRoot.of h).injective
  have hL : @LocalToGlobalProp (AdjoinRoot h) _ _ _ :=
    localToGlobal_of_subalg_numberField
      (finiteDimensional_integralClosure_rat_of_adjoinRoot hh_mon hh_irr)
  exact localToGlobal_of_ringEquiv (RingEquiv.refl (AdjoinRoot h)) hL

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

end Arxiv200908622LocalToGlobal

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
    exact Arxiv200908622LocalToGlobal.localToGlobal_adjoinRoot_irred hg_mon hg_irr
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
        exact Arxiv200908622LocalToGlobal.cubic_no_double_root hdisc r (-u.coeff 0) (by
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
      exact Arxiv200908622LocalToGlobal.localToGlobal_of_ringEquiv ψ
        (Arxiv200908622LocalToGlobal.localToGlobal_prod
          Arxiv200908622LocalToGlobal.localToGlobal_ratFunc
          (Arxiv200908622LocalToGlobal.localToGlobal_adjoinRoot_irred hq_mon hq_irr))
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
        Arxiv200908622LocalToGlobal.cubic_no_double_root hdisc r₁ r₃ (by
          show g = (X - C r₁) ^ 2 * (X - C r₃); rw [hg_fac, ← h]; ring)
      have h13 : r₁ ≠ r₃ := fun h =>
        Arxiv200908622LocalToGlobal.cubic_no_double_root hdisc r₁ r₂ (by
          show g = (X - C r₁) ^ 2 * (X - C r₂); rw [hg_fac, ← h]; ring)
      have h23 : r₂ ≠ r₃ := fun h =>
        Arxiv200908622LocalToGlobal.cubic_no_double_root hdisc r₂ r₁ (by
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
      exact Arxiv200908622LocalToGlobal.localToGlobal_of_ringEquiv ψ
        (Arxiv200908622LocalToGlobal.localToGlobal_prod
          Arxiv200908622LocalToGlobal.localToGlobal_ratFunc
          (Arxiv200908622LocalToGlobal.localToGlobal_prod
            Arxiv200908622LocalToGlobal.localToGlobal_ratFunc
            Arxiv200908622LocalToGlobal.localToGlobal_ratFunc))

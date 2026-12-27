import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open Polynomial
open OMA.S_arxiv_2009_08622

namespace Arxiv200908622QuadConst

private noncomputable def gpVal (p : ℕ) (f : ℤ[X]) : ℕ :=
  if h : f.support.Nonempty then
    f.support.inf' h (fun i => padicValInt p (f.coeff i))
  else 0

private lemma padicValInt_dvd_iff_le' {p k : ℕ} [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    (p : ℤ) ^ k ∣ n ↔ k ≤ padicValInt p n := by
  have h1 : (p : ℤ) ^ k ∣ n ↔ p ^ k ∣ n.natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  rw [h1, padicValInt, padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hn)]

private lemma padicValInt_pow' {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    padicValInt p (n ^ m) = m * padicValInt p n := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero k hn) hn, ih, add_mul, one_mul]

private lemma exists_prim_factor {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ g : ℤ[X], f = C ((p : ℤ) ^ gpVal p f) * g ∧
      g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  set k := gpVal p f
  have hk_def : k = f.support.inf' hsupp (fun i => padicValInt p (f.coeff i)) := by
    simp [k, gpVal, hsupp]
  have hdvd_coeff : ∀ i : ℕ, (p : ℤ) ^ k ∣ f.coeff i := by
    intro i
    by_cases hi : i ∈ f.support
    · have hle : k ≤ padicValInt p (f.coeff i) := by
        rw [hk_def]; exact Finset.inf'_le _ hi
      exact (padicValInt_dvd_iff_le' (Polynomial.mem_support_iff.mp hi)).mpr hle
    · rw [Polynomial.notMem_support_iff.mp hi]; exact dvd_zero _
  choose c hc using hdvd_coeff
  let g : ℤ[X] := ∑ i ∈ f.support, monomial i (c i)
  have hfg : f = C ((p : ℤ) ^ k) * g := by
    ext i
    rw [Polynomial.coeff_C_mul]
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, ← hc i]
      · intro j _ hji; rw [if_neg hji]
      · intro h; exact (h hi).elim
    · rw [Finset.sum_eq_zero, mul_zero]
      · exact Polynomial.notMem_support_iff.mp hi
      · intro j hj; exact if_neg (fun hji : j = i => hi (hji ▸ hj))
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp (fun i => padicValInt p (f.coeff i))
  have hi₀_ne : f.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
  have hgi₀ : g.coeff i₀ = c i₀ := by
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos rfl]
    · intro j _ hji; rw [if_neg hji]
    · intro h; exact (h hi₀_mem).elim
  have hndvd : ¬ (p : ℤ) ∣ g.coeff i₀ := by
    intro hpdvd
    obtain ⟨m, hm⟩ := hpdvd
    have hpk1 : (p : ℤ) ^ (k + 1) ∣ f.coeff i₀ := by
      refine ⟨m, ?_⟩; rw [hc i₀, ← hgi₀, hm, pow_succ, mul_assoc]
    have hle := (padicValInt_dvd_iff_le' hi₀_ne).mp hpk1
    rw [← hi₀_eq, ← hk_def] at hle; omega
  refine ⟨g, hfg, ?_⟩
  intro hmap0
  have hcoeff0 : (g.map (Int.castRingHom (ZMod p))).coeff i₀ = 0 := by rw [hmap0]; simp
  rw [Polynomial.coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hcoeff0
  exact hndvd hcoeff0

private lemma gpVal_eq_of_prim {p : ℕ} [Fact p.Prime] {f g : ℤ[X]} {m : ℕ}
    (hfg : f = C ((p : ℤ) ^ m) * g) (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) :
    gpVal p f = m := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hg0 : g ≠ 0 := fun h0 => hg (by rw [h0, Polynomial.map_zero])
  have hf0 : f ≠ 0 := by
    rw [hfg]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero m hp0)) hg0
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf0
  have h1 : m ≤ gpVal p f := by
    simp only [gpVal, dif_pos hsupp]
    refine Finset.le_inf' hsupp _ fun i hi => ?_
    apply (padicValInt_dvd_iff_le' (Polynomial.mem_support_iff.mp hi)).mp
    rw [hfg, Polynomial.coeff_C_mul]; exact dvd_mul_right _ _
  have h2 : gpVal p f ≤ m := by
    have hex : ∃ i : ℕ, ¬ (p : ℤ) ∣ g.coeff i := by
      by_contra hall; push Not at hall; apply hg; ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hall i
    obtain ⟨i, hi⟩ := hex
    have hgi_ne : g.coeff i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero _)
    have hfi_ne : f.coeff i ≠ 0 := by
      rw [hfg, Polynomial.coeff_C_mul]; exact mul_ne_zero (pow_ne_zero m hp0) hgi_ne
    have hle : gpVal p f ≤ padicValInt p (f.coeff i) := by
      simp only [gpVal, dif_pos hsupp]
      exact Finset.inf'_le _ (Polynomial.mem_support_iff.mpr hfi_ne)
    have hval_eq : padicValInt p (f.coeff i) = m := by
      rw [hfg, Polynomial.coeff_C_mul, padicValInt.mul (pow_ne_zero m hp0) hgi_ne,
        padicValInt_pow' hp0 m, padicValInt.self (Fact.out : p.Prime).one_lt]
      have hgi0 : padicValInt p (g.coeff i) = 0 := by
        by_contra hne0
        have hdvd := (padicValInt_dvd_iff_le' hgi_ne).mpr (Nat.one_le_iff_ne_zero.mpr hne0)
        rw [pow_one] at hdvd; exact hi hdvd
      rw [hgi0, mul_one, add_zero]
    omega
  omega

private lemma gpVal_eq_zero_of_map_ne_zero {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) : gpVal p f = 0 :=
  gpVal_eq_of_prim (by simp) hf

private lemma gpVal_C {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    gpVal p (C n) = padicValInt p n := by
  have hsupp : (C n).support = {0} := Polynomial.support_C hn
  have hne : (C n).support.Nonempty := by rw [hsupp]; exact Finset.singleton_nonempty 0
  rw [gpVal, dif_pos hne]
  simp only [hsupp, Finset.inf'_singleton, Polynomial.coeff_C_zero]

private lemma gpVal_mul {p : ℕ} [Fact p.Prime] {f₁ f₂ : ℤ[X]}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    gpVal p (f₁ * f₂) = gpVal p f₁ + gpVal p f₂ := by
  obtain ⟨g₁, hg₁_eq, hg₁_nz⟩ := exists_prim_factor (p := p) hf₁
  obtain ⟨g₂, hg₂_eq, hg₂_nz⟩ := exists_prim_factor (p := p) hf₂
  have hmul_eq : f₁ * f₂ = C ((p : ℤ) ^ (gpVal p f₁ + gpVal p f₂)) * (g₁ * g₂) := by
    conv_lhs => rw [hg₁_eq, hg₂_eq]
    rw [pow_add, map_mul]; ring
  have hmul_nz : (g₁ * g₂).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero hg₁_nz hg₂_nz
  exact gpVal_eq_of_prim hmul_eq hmul_nz

private lemma gpVal_pow {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0) (k : ℕ) :
    gpVal p (f ^ k) = k * gpVal p f := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact gpVal_eq_zero_of_map_ne_zero (by simp)
  | succ k ih => rw [pow_succ, gpVal_mul (pow_ne_zero k hf) hf, ih, add_mul, one_mul]

private lemma ratFunc_repr_int (z : RatFunc ℚ) :
    let ι : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ∃ (N D : ℤ[X]), D ≠ 0 ∧ z * ι D = ι N := by
  intro ι
  obtain ⟨⟨nQ, ⟨dQ, hdQ⟩⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℚ[X]) z
  have hdQ_ne : dQ ≠ 0 := nonZeroDivisors.ne_zero hdQ
  have hclear : ∀ u : ℚ[X], ∃ (m : ℕ), 0 < m ∧ ∃ uZ : ℤ[X],
      uZ.map (Int.castRingHom ℚ) = C (m : ℚ) * u := by
    intro u
    let m : ℕ := ∏ i ∈ u.support, (u.coeff i).den
    have hm_pos : 0 < m := Finset.prod_pos fun i _ => (u.coeff i).pos
    let uZ : ℤ[X] := ∑ i ∈ u.support,
      monomial i ((u.coeff i).num * ((m / (u.coeff i).den : ℕ) : ℤ))
    refine ⟨m, hm_pos, uZ, ?_⟩
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [uZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ u.support
    · rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
        change (((u.coeff i).num * ((m / (u.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) = (m : ℚ) * u.coeff i
        rw [Int.cast_mul, Int.cast_natCast]
        have hdvd : (u.coeff i).den ∣ m := Finset.dvd_prod_of_mem _ hi
        have hdiv : ((m / (u.coeff i).den : ℕ) : ℚ) * ((u.coeff i).den : ℚ) = (m : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hq := Rat.mul_den_eq_num (u.coeff i)
        have hden_ne : ((u.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u.coeff i).den_nz
        apply mul_right_cancel₀ hden_ne
        calc ((u.coeff i).num : ℚ) * ((m / (u.coeff i).den : ℕ) : ℚ) * ((u.coeff i).den : ℚ)
            = ((u.coeff i).num : ℚ) * (m : ℚ) := by rw [mul_assoc, hdiv]
          _ = (m : ℚ) * (u.coeff i * ((u.coeff i).den : ℚ)) := by rw [hq, mul_comm]
          _ = (m : ℚ) * u.coeff i * ((u.coeff i).den : ℚ) := by ring
      · intro j _ hji; rw [if_neg hji]
      · intro h; exact (h hi).elim
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
      intro j hj; exact if_neg (fun hji : j = i => hi (hji ▸ hj))
  obtain ⟨m₁, hm₁, nZ, hnZ⟩ := hclear nQ
  obtain ⟨m₂, hm₂, dZ, hdZ⟩ := hclear dQ
  have hdZ0 : dZ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hdZ
    exact hdQ_ne ((mul_eq_zero.mp hdZ.symm).resolve_left
      (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hm₂.ne')))
  have hD_ne : C (m₁ : ℤ) * dZ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr hm₁.ne')) hdZ0
  refine ⟨C (m₂ : ℤ) * nZ, C (m₁ : ℤ) * dZ, hD_ne, ?_⟩
  have hzk : z * algebraMap ℚ[X] (RatFunc ℚ) dQ = algebraMap ℚ[X] (RatFunc ℚ) nQ := by
    rw [← hz]; dsimp only; rw [mul_comm]
    exact IsLocalization.mk'_spec' (RatFunc ℚ) nQ ⟨dQ, hdQ⟩
  change z * algebraMap ℚ[X] (RatFunc ℚ) ((C (m₁ : ℤ) * dZ).map (Int.castRingHom ℚ)) =
    algebraMap ℚ[X] (RatFunc ℚ) ((C (m₂ : ℤ) * nZ).map (Int.castRingHom ℚ))
  have hm1 : (C (m₁ : ℤ)).map (Int.castRingHom ℚ) = C (m₁ : ℚ) := by
    rw [Polynomial.map_C]; simp
  have hm2 : (C (m₂ : ℤ)).map (Int.castRingHom ℚ) = C (m₂ : ℚ) := by
    rw [Polynomial.map_C]; simp
  rw [Polynomial.map_mul, Polynomial.map_mul, hm1, hm2,
    hnZ, hdZ, map_mul, map_mul, map_mul, map_mul]
  calc z * (algebraMap ℚ[X] (RatFunc ℚ) (C (m₁ : ℚ)) *
        (algebraMap ℚ[X] (RatFunc ℚ) (C (m₂ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) dQ))
      = algebraMap ℚ[X] (RatFunc ℚ) (C (m₂ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) (C (m₁ : ℚ)) *
          (z * algebraMap ℚ[X] (RatFunc ℚ) dQ) := by ring
    _ = algebraMap ℚ[X] (RatFunc ℚ) (C (m₂ : ℚ)) *
          (algebraMap ℚ[X] (RatFunc ℚ) (C (m₁ : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) nQ) := by
        rw [hzk]; ring

private lemma ratFunc_isIntegral_int {a : RatFunc ℚ} :
    let ι : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ι.IsIntegralElem a → ∃ f : ℤ[X], a = ι f := by
  intro ι ha
  let _ : Algebra ℤ[X] (RatFunc ℚ) := ι.toAlgebra
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hfrac : IsFractionRing ℤ[X] (RatFunc ℚ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨x, hx⟩
      have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
      exact isUnit_iff_ne_zero.mpr (fun h0 => hx0 (hι_inj (h0.trans (map_zero ι).symm)))
    · intro z
      obtain ⟨N, D, hD, hND⟩ := ratFunc_repr_int z
      exact ⟨⟨N, ⟨D, mem_nonZeroDivisors_of_ne_zero hD⟩⟩, hND⟩
    · intro x y hxy; exact ⟨1, by simp [hι_inj hxy]⟩
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral ℤ[X] a from ha)
  exact ⟨f, hf.symm⟩

private lemma ratFunc_isIntegral_rat {x : RatFunc ℚ} (hx : IsIntegral ℚ x) :
    ∃ q : ℚ, x = (q : RatFunc ℚ) := by
  obtain ⟨P, hP_mon, hP_eval⟩ := hx
  have hcomp : (algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C = algebraMap ℚ (RatFunc ℚ) :=
    RingHom.ext_rat _ _
  have hx_poly : IsIntegral ℚ[X] x := by
    refine ⟨P.map Polynomial.C, hP_mon.map Polynomial.C, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hP_eval
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_poly
  have hf_int : P.eval₂ Polynomial.C f = 0 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    rw [map_zero, Polynomial.hom_eval₂, hcomp, hf]
    exact hP_eval
  have hdeg0 : f.natDegree = 0 := by
    by_contra hne0
    have hpos_f : 0 < f.natDegree := Nat.pos_of_ne_zero hne0
    have hf0 : f ≠ 0 := fun h0 => hne0 (by rw [h0]; simp)
    have hpos_P : 0 < P.natDegree := by
      by_contra h0
      have hP0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hP0
      rw [hP1, Polynomial.eval₂_one] at hf_int
      exact one_ne_zero hf_int
    have hsum := Polynomial.eraseLead_add_C_mul_X_pow P
    rw [hP_mon.leadingCoeff, map_one, one_mul] at hsum
    have hev : P.eraseLead.eval₂ Polynomial.C f + f ^ P.natDegree = 0 := by
      have := congrArg (fun Q : ℚ[X] => Q.eval₂ Polynomial.C f) hsum
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, hf_int] at this
      exact this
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
    · have hlt : P.eraseLead.natDegree < P.natDegree := Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P |>.resolve_right he0
      have hd_eq : (f ^ P.natDegree).natDegree = (P.eraseLead.eval₂ Polynomial.C f).natDegree := by
        rw [hpow_eq, Polynomial.natDegree_neg]
      rw [hd_lhs] at hd_eq
      have : P.natDegree * f.natDegree ≤ P.eraseLead.natDegree * f.natDegree := hd_eq ▸ hd_rhs
      have : P.eraseLead.natDegree * f.natDegree < P.natDegree * f.natDegree :=
        Nat.mul_lt_mul_of_pos_right hlt hpos_f
      omega
  refine ⟨f.coeff 0, ?_⟩
  rw [← hf]
  conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
  change ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C) (f.coeff 0) = (f.coeff 0 : RatFunc ℚ)
  rw [hcomp]
  exact eq_ratCast (algebraMap ℚ (RatFunc ℚ)) (f.coeff 0)

private lemma coord_factor_even {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0)
    {e e' v : RatFunc ℚ} {b : ℤ[X]}
    (hee' : e * e' = 1) (hb : b.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hintE : ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsIntegralElem
      (((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) b * e))
    (hintE' : ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsIntegralElem
      (((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) b * e'))
    (hq_eq : (q : RatFunc ℚ) = e * v ^ 2) :
    ∃ (z : ℤ) (u : ℚ), ¬ (p : ℤ) ∣ z ∧ q = (z : ℚ) * u ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let ι : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hι_C : ∀ n : ℤ, ι (C n) = (n : RatFunc ℚ) := by
    intro n
    change algebraMap ℚ[X] (RatFunc ℚ) ((C n).map (Int.castRingHom ℚ)) = (n : RatFunc ℚ)
    have h1 : (C n).map (Int.castRingHom ℚ) = (n : ℚ[X]) := by
      rw [Polynomial.map_C]; exact map_intCast (Polynomial.C (R := ℚ)) n
    rw [h1, map_intCast]
  obtain ⟨F, hF⟩ := ratFunc_isIntegral_int hintE
  obtain ⟨G, hG⟩ := ratFunc_isIntegral_int hintE'
  have hbFG : b ^ 2 = F * G := by
    apply hι_inj
    rw [map_pow, map_mul, ← hF, ← hG]
    linear_combination ι b ^ 2 * hee'.symm
  have hF_nz : F.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    have h2 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hbFG
    rw [Polynomial.map_pow, Polynomial.map_mul, h0, zero_mul] at h2
    exact pow_ne_zero 2 hb h2
  have hb_ne : b ≠ 0 := fun h0 => hb (by rw [h0, Polynomial.map_zero])
  have hF_ne : F ≠ 0 := fun h0 => hF_nz (by rw [h0, Polynomial.map_zero])
  obtain ⟨X₀, D, hD_ne, hvD⟩ := ratFunc_repr_int v
  have hq_cast : (q : RatFunc ℚ) * ι (C (q.den : ℤ)) = ι (C q.num) := by
    rw [hι_C, hι_C]
    have hq' : q * ((q.den : ℤ) : ℚ) = (q.num : ℚ) := by simp [Rat.mul_den_eq_num]
    have hq'' := congrArg (Rat.cast (K := RatFunc ℚ)) hq'
    rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast] at hq''
    exact hq''
  have hpoly_eq : C q.num * b * D ^ 2 = C (q.den : ℤ) * F * X₀ ^ 2 := by
    apply hι_inj
    simp only [map_mul, map_pow]
    have hv2 : v ^ 2 * ι D ^ 2 = ι X₀ ^ 2 := by
      have := congrArg (fun t : RatFunc ℚ => t ^ 2) hvD
      rw [mul_pow] at this; exact this
    linear_combination -(ι b * ι D ^ 2) * hq_cast + (ι (C (q.den : ℤ)) * ι b * ι D ^ 2) * hq_eq +
      (ι (C (q.den : ℤ)) * ι D ^ 2 * v ^ 2) * hF + (ι (C (q.den : ℤ)) * ι F) * hv2
  have hqn_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hqd_ne : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), mul_zero] at hpoly_eq
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hqn_ne) hb_ne)
      (pow_ne_zero 2 hD_ne) hpoly_eq
  have hval := congrArg (gpVal p) hpoly_eq
  rw [gpVal_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hqn_ne) hb_ne) (pow_ne_zero 2 hD_ne),
    gpVal_mul (Polynomial.C_ne_zero.mpr hqn_ne) hb_ne,
    gpVal_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hqd_ne) hF_ne) (pow_ne_zero 2 hX₀_ne),
    gpVal_mul (Polynomial.C_ne_zero.mpr hqd_ne) hF_ne,
    gpVal_C hqn_ne, gpVal_C hqd_ne, gpVal_pow hD_ne 2, gpVal_pow hX₀_ne 2,
    gpVal_eq_zero_of_map_ne_zero hb, gpVal_eq_zero_of_map_ne_zero hF_nz] at hval
  set m₁ := padicValInt p q.num
  set m₂ := padicValInt p (q.den : ℤ)
  obtain ⟨a, ha⟩ := (padicValInt_dvd_iff_le' (p := p) (k := m₁) hqn_ne).mpr le_rfl
  obtain ⟨d, hd⟩ := (padicValInt_dvd_iff_le' (p := p) (k := m₂) hqd_ne).mpr le_rfl
  have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ha_ndvd : ¬ (p : ℤ) ∣ a := by
    intro ⟨t, ht⟩
    have h1 : (p : ℤ) ^ (m₁ + 1) ∣ q.num := ⟨t, by rw [ha, ht, pow_succ, mul_assoc]⟩
    have hle := (padicValInt_dvd_iff_le' hqn_ne).mp h1
    omega
  have hd_ndvd : ¬ (p : ℤ) ∣ d := by
    intro ⟨t, ht⟩
    have h1 : (p : ℤ) ^ (m₂ + 1) ∣ (q.den : ℤ) := ⟨t, by rw [hd, ht, pow_succ, mul_assoc]⟩
    have hle := (padicValInt_dvd_iff_le' hqd_ne).mp h1
    omega
  have hd_ne : d ≠ 0 := fun h0 => hqd_ne (by rw [hd, h0, mul_zero])
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hzad_ndvd : ¬ (p : ℤ) ∣ a * d := fun h =>
    (hp_prime_int.dvd_or_dvd h).elim ha_ndvd hd_ndvd
  let k : ℤ := (gpVal p X₀ : ℤ) - (gpVal p D : ℤ)
  have hk_eq : (m₁ : ℤ) - (m₂ : ℤ) = 2 * k := by simp only [k]; omega
  refine ⟨a * d, (p : ℚ) ^ k / (d : ℚ), hzad_ndvd, ?_⟩
  have hq_div : q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by
    rw [Int.cast_natCast]; exact (Rat.num_div_den q).symm
  have hpq_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdq_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
  have hp_pow : ((p : ℚ) ^ k) ^ (2 : ℕ) = (p : ℚ) ^ (m₁ : ℤ) / (p : ℚ) ^ (m₂ : ℤ) := by
    have hk2 : k * ((2 : ℕ) : ℤ) = (m₁ : ℤ) - (m₂ : ℤ) := by omega
    rw [← zpow_natCast ((p : ℚ) ^ k) 2, ← zpow_mul, hk2, zpow_sub₀ hpq_ne]
  rw [hq_div, ha, hd, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast,
    Int.cast_mul, div_pow, hp_pow, zpow_natCast, zpow_natCast]
  field_simp [hpq_ne, hdq_ne]

private lemma isIntegral_map_of_ringHom {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →+* S) (hcomp : f.comp (algebraMap A R) = algebraMap A S)
    {x : R} (hx : IsIntegral A x) : IsIntegral A (f x) := by
  obtain ⟨Q, hQ_mon, hQ_ev⟩ := hx
  refine ⟨Q, hQ_mon, ?_⟩
  have h1 := congrArg f hQ_ev
  rw [map_zero, Polynomial.hom_eval₂, hcomp] at h1
  exact h1

private lemma isIntegralElem_map {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    (φ : A →+* R) (f : R →+* S) {x : R} (hx : φ.IsIntegralElem x) :
    (f.comp φ).IsIntegralElem (f x) := by
  obtain ⟨Q, hQ_mon, hQ_ev⟩ := hx
  refine ⟨Q, hQ_mon, ?_⟩
  have h1 := congrArg f hQ_ev
  rw [map_zero, Polynomial.hom_eval₂] at h1
  exact h1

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

/-! ### Elementary p-adic & Hensel helpers -/

private lemma hensel_sqrt_exists {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {D s₀ : ℤ}
    (hD_ndvd : ¬ (p : ℤ) ∣ D) (hs₀ : (p : ℤ) ∣ s₀ ^ 2 - D) (n : ℕ) :
    ∃ s : ℤ, (p : ℤ) ^ (n + 1) ∣ s ^ 2 - D ∧ (p : ℤ) ∣ s - s₀ := by
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction n with
  | zero => exact ⟨s₀, by simpa using hs₀, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs_dvd, hs_sub⟩ := ih
    obtain ⟨t, ht⟩ := hs_dvd
    have h2s_ndvd : ¬ (p : ℤ) ∣ 2 * s := by
      intro h
      rcases hp_prime_int.dvd_or_dvd h with h2 | hs
      · have : p ∣ 2 := Int.ofNat_dvd.mp h2
        have hp_le := Nat.le_of_dvd (by decide) this
        have hp_ge := hp.two_le
        omega
      · have hs_dvd1 : (p : ℤ) ∣ s ^ 2 - D := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ⟨t, ht⟩
        have hD : (p : ℤ) ∣ D := by
          have h1 : D = s ^ 2 - (s ^ 2 - D) := by ring
          rw [h1]
          exact dvd_sub (dvd_pow hs (by decide)) hs_dvd1
        exact hD_ndvd hD
    have hcop : IsCoprime (2 * s) (p : ℤ) :=
      (Prime.coprime_iff_not_dvd hp_prime_int).mpr h2s_ndvd |>.symm
    obtain ⟨a, b, hab⟩ := hcop
    let r : ℤ := -a * t
    refine ⟨s + (p : ℤ) ^ (k + 1) * r, ?_, ?_⟩
    · refine ⟨t * b + (p : ℤ) ^ k * r ^ 2, ?_⟩
      have h1 : (s + (p : ℤ) ^ (k + 1) * r) ^ 2 - D =
          (s ^ 2 - D) + 2 * s * (p : ℤ) ^ (k + 1) * r + (p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k + 1) * r ^ 2 := by
        ring
      rw [h1, ht]
      have hpow : (p : ℤ) ^ (k + 1 + 1) = (p : ℤ) ^ (k + 1) * (p : ℤ) := pow_succ (p : ℤ) (k + 1)
      have hpow2 : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := pow_succ (p : ℤ) k
      simp only [r]
      linear_combination (p : ℤ) ^ (k + 1) * t * hab.symm +
        (t * b + (p : ℤ) ^ k * (-a * t) ^ 2) * hpow.symm +
        (p : ℤ) ^ (k + 1) * (-a * t) ^ 2 * hpow2
    · rw [add_sub_right_comm]
      exact dvd_add hs_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero k)) r)

private lemma gpVal_eq_of_sub_dvd {p N : ℕ} [Fact p.Prime] {f g : ℤ[X]}
    (hdvd : C ((p : ℤ) ^ N) ∣ f - g) (hfg_lt : gpVal p f < N) (hf : f ≠ 0) :
    g ≠ 0 ∧ gpVal p g = gpVal p f := by
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨f₀, hf₀_eq, hf₀_nz⟩ := exists_prim_factor (p := p) hf
  set k := gpVal p f
  have hNk : 1 ≤ N - k := by omega
  have hpow : (p : ℤ) ^ N = (p : ℤ) ^ k * (p : ℤ) ^ (N - k) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hfg_lt)]
  have hg_eq : g = C ((p : ℤ) ^ k) * (f₀ - C ((p : ℤ) ^ (N - k)) * q) := by
    have h1 : g = f - C ((p : ℤ) ^ N) * q := by linear_combination -hq
    rw [h1, hf₀_eq, hpow, map_mul]; ring
  have hg₀_nz : (f₀ - C ((p : ℤ) ^ (N - k)) * q).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
    have hp0 : Int.castRingHom (ZMod p) ((p : ℤ) ^ (N - k)) = 0 := by
      rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega)]
    rw [hp0, map_zero, zero_mul, sub_zero]
    exact hf₀_nz
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hg_ne : g ≠ 0 := by
    rw [hg_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero k hp_ne))
      (fun h0 => hg₀_nz (by rw [h0, Polynomial.map_zero]))
  exact ⟨hg_ne, gpVal_eq_of_prim hg_eq hg₀_nz⟩

private lemma quad_eval_mul (D s : ℤ) (f₁ g₁ f₂ g₂ : ℤ[X]) :
    ((f₁ * f₂ + C D * g₁ * g₂) + C s * (f₁ * g₂ + g₁ * f₂)) -
      (f₁ + C s * g₁) * (f₂ + C s * g₂) = C (D - s ^ 2) * (g₁ * g₂) := by
  simp only [map_sub, map_pow]; ring

private lemma zmod_poly_quad_domain {p : ℕ} [Fact p.Prime] {D : ℤ}
    (hD_ndvd : ¬ (p : ℤ) ∣ D) (hnsq : ∀ s : ZMod p, s ^ 2 ≠ (D : ZMod p))
    {f₁ g₁ f₂ g₂ : (ZMod p)[X]}
    (h1 : f₁ ≠ 0 ∨ g₁ ≠ 0) (h2 : f₂ ≠ 0 ∨ g₂ ≠ 0) :
    f₁ * f₂ + C (D : ZMod p) * g₁ * g₂ ≠ 0 ∨ f₁ * g₂ + g₁ * f₂ ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hre, him⟩ := hboth
  have hnorm_mul : ∀ x : (ZMod p)[X], (f₁ ^ 2 - C (D : ZMod p) * g₁ ^ 2) * x =
      (f₁ * x) * f₁ - C (D : ZMod p) * (g₁ * x) * g₁ := fun x => by ring
  have hmul_f2 : (f₁ ^ 2 - C (D : ZMod p) * g₁ ^ 2) * f₂ = 0 := by
    linear_combination f₁ * hre - C (D : ZMod p) * g₁ * him
  have hmul_g2 : (f₁ ^ 2 - C (D : ZMod p) * g₁ ^ 2) * g₂ = 0 := by
    linear_combination f₁ * him - g₁ * hre
  have hnorm0 : f₁ ^ 2 - C (D : ZMod p) * g₁ ^ 2 = 0 := by
    rcases h2 with hf2 | hg2
    · exact (mul_eq_zero.mp hmul_f2).resolve_right hf2
    · exact (mul_eq_zero.mp hmul_g2).resolve_right hg2
  have hsq : f₁ ^ 2 = C (D : ZMod p) * g₁ ^ 2 := sub_eq_zero.mp hnorm0
  have hD_nz : (D : ZMod p) ≠ 0 := by
    intro h0; exact hD_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)
  rcases eq_or_ne g₁ 0 with rfl | hg1_ne
  · simp at hsq; exact h1.elim (fun h => h hsq) (fun h => h rfl)
  · have hf1_ne : f₁ ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hsq
      have := (mul_eq_zero.mp hsq.symm).resolve_left (Polynomial.C_ne_zero.mpr hD_nz)
      exact pow_ne_zero 2 hg1_ne this
    have hlc := congrArg Polynomial.leadingCoeff hsq
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_pow] at hlc
    have hg1_lc : g₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg1_ne
    refine hnsq (f₁.leadingCoeff / g₁.leadingCoeff) ?_
    rw [div_pow, hlc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hg1_lc)]

private noncomputable def qVal (p : ℕ) (f g : ℤ[X]) : ℕ :=
  if f = 0 then gpVal p g
  else if g = 0 then gpVal p f
  else min (gpVal p f) (gpVal p g)

private lemma exists_prim_pair {p : ℕ} [Fact p.Prime] {f g : ℤ[X]} (hfg : f ≠ 0 ∨ g ≠ 0) :
    ∃ f₀ g₀ : ℤ[X],
      f = C ((p : ℤ) ^ qVal p f g) * f₀ ∧
      g = C ((p : ℤ) ^ qVal p f g) * g₀ ∧
      (f₀.map (Int.castRingHom (ZMod p)) ≠ 0 ∨ g₀.map (Int.castRingHom (ZMod p)) ≠ 0) := by
  by_cases hf : f = 0
  · subst hf
    have hg : g ≠ 0 := hfg.resolve_left (not_not.mpr rfl)
    obtain ⟨g₀, hg₀_eq, hg₀_nz⟩ := exists_prim_factor (p := p) hg
    refine ⟨0, g₀, by simp, ?_, Or.inr hg₀_nz⟩
    simpa [qVal] using hg₀_eq
  · by_cases hg : g = 0
    · subst hg
      obtain ⟨f₀, hf₀_eq, hf₀_nz⟩ := exists_prim_factor (p := p) hf
      refine ⟨f₀, 0, ?_, by simp, Or.inl hf₀_nz⟩
      simpa [qVal, hf] using hf₀_eq
    · obtain ⟨f₁, hf₁_eq, hf₁_nz⟩ := exists_prim_factor (p := p) hf
      obtain ⟨g₁, hg₁_eq, hg₁_nz⟩ := exists_prim_factor (p := p) hg
      have hqv : qVal p f g = min (gpVal p f) (gpVal p g) := by simp [qVal, hf, hg]
      rw [hqv]
      by_cases hle : gpVal p f ≤ gpVal p g
      · rw [min_eq_left hle]
        refine ⟨f₁, C ((p : ℤ) ^ (gpVal p g - gpVal p f)) * g₁, hf₁_eq, ?_, Or.inl hf₁_nz⟩
        rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hle, ← hg₁_eq]
      · have hle' : gpVal p g ≤ gpVal p f := le_of_not_ge hle
        rw [min_eq_right hle']
        refine ⟨C ((p : ℤ) ^ (gpVal p f - gpVal p g)) * f₁, g₁, ?_, hg₁_eq, Or.inr hg₁_nz⟩
        rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hle', ← hf₁_eq]

private lemma qVal_eq_of_prim_pair {p : ℕ} [Fact p.Prime] {f g f₀ g₀ : ℤ[X]} {m : ℕ}
    (hf : f = C ((p : ℤ) ^ m) * f₀) (hg : g = C ((p : ℤ) ^ m) * g₀)
    (hprim : f₀.map (Int.castRingHom (ZMod p)) ≠ 0 ∨ g₀.map (Int.castRingHom (ZMod p)) ≠ 0) :
    qVal p f g = m := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hge_f : f ≠ 0 → m ≤ gpVal p f := by
    intro hf_ne
    have hf₀_ne : f₀ ≠ 0 := fun h0 => hf_ne (by rw [hf, h0, mul_zero])
    rw [hf, gpVal_mul (Polynomial.C_ne_zero.mpr (pow_ne_zero m hp0)) hf₀_ne,
      gpVal_C (pow_ne_zero m hp0), padicValInt_pow' hp0 m,
      padicValInt.self (Fact.out : p.Prime).one_lt, mul_one]
    exact Nat.le_add_right m _
  have hge_g : g ≠ 0 → m ≤ gpVal p g := by
    intro hg_ne
    have hg₀_ne : g₀ ≠ 0 := fun h0 => hg_ne (by rw [hg, h0, mul_zero])
    rw [hg, gpVal_mul (Polynomial.C_ne_zero.mpr (pow_ne_zero m hp0)) hg₀_ne,
      gpVal_C (pow_ne_zero m hp0), padicValInt_pow' hp0 m,
      padicValInt.self (Fact.out : p.Prime).one_lt, mul_one]
    exact Nat.le_add_right m _
  rcases hprim with hf₀_nz | hg₀_nz
  · have hval_f : gpVal p f = m := gpVal_eq_of_prim hf hf₀_nz
    have hf_ne : f ≠ 0 := by
      rw [hf]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero m hp0))
        (fun h0 => hf₀_nz (by rw [h0, Polynomial.map_zero]))
    by_cases hg_eq0 : g = 0
    · simp [qVal, hf_ne, hg_eq0, hval_f]
    · simp only [qVal, if_neg hf_ne, if_neg hg_eq0, hval_f]
      exact min_eq_left (hge_g hg_eq0)
  · have hval_g : gpVal p g = m := gpVal_eq_of_prim hg hg₀_nz
    have hg_ne : g ≠ 0 := by
      rw [hg]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero m hp0))
        (fun h0 => hg₀_nz (by rw [h0, Polynomial.map_zero]))
    by_cases hf_eq0 : f = 0
    · simp [qVal, hf_eq0, hval_g]
    · simp only [qVal, if_neg hf_eq0, if_neg hg_ne, hval_g]
      exact min_eq_right (hge_f hf_eq0)

private lemma qVal_mul_nonsq {p : ℕ} [Fact p.Prime] {D : ℤ}
    (hD_ndvd : ¬ (p : ℤ) ∣ D) (hnsq : ∀ s : ZMod p, s ^ 2 ≠ (D : ZMod p))
    {f₁ g₁ f₂ g₂ : ℤ[X]} (h1 : f₁ ≠ 0 ∨ g₁ ≠ 0) (h2 : f₂ ≠ 0 ∨ g₂ ≠ 0) :
    qVal p (f₁ * f₂ + C D * g₁ * g₂) (f₁ * g₂ + g₁ * f₂) = qVal p f₁ g₁ + qVal p f₂ g₂ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hp₁⟩ := exists_prim_pair (p := p) h1
  obtain ⟨a₂, b₂, ha₂, hb₂, hp₂⟩ := exists_prim_pair (p := p) h2
  set k₁ := qVal p f₁ g₁
  set k₂ := qVal p f₂ g₂
  have hre : f₁ * f₂ + C D * g₁ * g₂ =
      C ((p : ℤ) ^ (k₁ + k₂)) * (a₁ * a₂ + C D * b₁ * b₂) := by
    rw [ha₁, hb₁, ha₂, hb₂, pow_add, map_mul]; ring
  have him : f₁ * g₂ + g₁ * f₂ =
      C ((p : ℤ) ^ (k₁ + k₂)) * (a₁ * b₂ + b₁ * a₂) := by
    rw [ha₁, hb₁, ha₂, hb₂, pow_add, map_mul]; ring
  have hprim := zmod_poly_quad_domain hD_ndvd hnsq hp₁ hp₂
  have hprim' : (a₁ * a₂ + C D * b₁ * b₂).map (Int.castRingHom (ZMod p)) ≠ 0 ∨
      (a₁ * b₂ + b₁ * a₂).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] using hprim
  exact qVal_eq_of_prim_pair hre him hprim'

private lemma qVal_pair_ne_zero {p : ℕ} [Fact p.Prime] {D : ℤ}
    (hD_ndvd : ¬ (p : ℤ) ∣ D) (hnsq : ∀ s : ZMod p, s ^ 2 ≠ (D : ZMod p))
    {f₁ g₁ f₂ g₂ : ℤ[X]} (h1 : f₁ ≠ 0 ∨ g₁ ≠ 0) (h2 : f₂ ≠ 0 ∨ g₂ ≠ 0) :
    f₁ * f₂ + C D * g₁ * g₂ ≠ 0 ∨ f₁ * g₂ + g₁ * f₂ ≠ 0 := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hp₁⟩ := exists_prim_pair (p := p) h1
  obtain ⟨a₂, b₂, ha₂, hb₂, hp₂⟩ := exists_prim_pair (p := p) h2
  set k₁ := qVal p f₁ g₁
  set k₂ := qVal p f₂ g₂
  have hprim := zmod_poly_quad_domain hD_ndvd hnsq hp₁ hp₂
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcp : C ((p : ℤ) ^ (k₁ + k₂)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ hp0)
  rcases hprim with hre | him
  · left
    have hre' : (a₁ * a₂ + C D * b₁ * b₂) ≠ 0 := fun h0 => hre (by
      have := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h0
      simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_zero,
        Int.coe_castRingHom] using this)
    have hEq : f₁ * f₂ + C D * g₁ * g₂ =
        C ((p : ℤ) ^ (k₁ + k₂)) * (a₁ * a₂ + C D * b₁ * b₂) := by
      rw [ha₁, hb₁, ha₂, hb₂, pow_add, map_mul]; ring
    rw [hEq]; exact mul_ne_zero hcp hre'
  · right
    have him' : (a₁ * b₂ + b₁ * a₂) ≠ 0 := fun h0 => him (by
      have := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h0
      simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_zero] using this)
    have hEq : f₁ * g₂ + g₁ * f₂ =
        C ((p : ℤ) ^ (k₁ + k₂)) * (a₁ * b₂ + b₁ * a₂) := by
      rw [ha₁, hb₁, ha₂, hb₂, pow_add, map_mul]; ring
    rw [hEq]; exact mul_ne_zero hcp him'

/-! ### Core quadratic factor lemma for `M = AdjoinRoot q` with constant `ω^2 = D` -/

private lemma quad_factor_ideal {M : Type*} [Field M] [CharZero M] [Algebra (RatFunc ℚ) M]
    [Algebra ℤ M]
    (D : ℤ) (hD_ne : D ≠ 0) (hD_nsq_rat : ∀ s : ℚ, s ^ 2 ≠ (D : ℚ))
    (ω : M) (hω2 : ω ^ 2 = (D : M))
    (hbasis : ∀ x : M, ∃ a b : RatFunc ℚ, x = algebraMap (RatFunc ℚ) M a + algebraMap (RatFunc ℚ) M b * ω)
    (hconj : ∃ conj : M →+* M, (∀ a : RatFunc ℚ, conj (algebraMap (RatFunc ℚ) M a) = algebraMap (RatFunc ℚ) M a) ∧
      conj ω = -ω)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hD_ndvd : ¬ (p : ℤ) ∣ D)
    {c e e' v : M} {b : ℤ[X]}
    (hc_rat : IsIntegral ℚ c) (hc_ne : c ≠ 0)
    (hee' : e * e' = 1) (hb : b.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hι_e : (((algebraMap (RatFunc ℚ) M).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))))).IsIntegralElem
      (((algebraMap (RatFunc ℚ) M).comp
        ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))) b * e))
    (hι_e' : (((algebraMap (RatFunc ℚ) M).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))))).IsIntegralElem
      (((algebraMap (RatFunc ℚ) M).comp
        ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))) b * e'))
    (hcev : c = e * v ^ 2) :
    ∃ z u : M, c = z * u ^ 2 ∧
      ∃ (hz : z ∈ integralClosure ℤ M) (a : Ideal (integralClosure ℤ M)) (d : ℕ), ¬ p ∣ d ∧
        Ideal.span {(d : integralClosure ℤ M)} * Ideal.span {(⟨z, hz⟩ : integralClosure ℤ M)} ≤ a ^ 2 ∧
        Ideal.span {(d : integralClosure ℤ M)} * a ^ 2 ≤ Ideal.span {(⟨z, hz⟩ : integralClosure ℤ M)} := by
  have : Fact p.Prime := ⟨hp⟩
  let K := RatFunc ℚ
  let ιK : ℤ[X] →+* K :=
    (algebraMap ℚ[X] K).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let ιM : ℤ[X] →+* M := (algebraMap K M).comp ιK
  have hιK_inj : Function.Injective ιK :=
    (IsFractionRing.injective ℚ[X] K).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hK_inj : Function.Injective (algebraMap K M) := RingHom.injective (algebraMap K M)
  have hιK_C : ∀ n : ℤ, ιK (C n) = (n : K) := by
    intro n
    change algebraMap ℚ[X] K ((C n).map (Int.castRingHom ℚ)) = (n : K)
    have h1 : (C n).map (Int.castRingHom ℚ) = (n : ℚ[X]) := by
      rw [Polynomial.map_C]; exact map_intCast (Polynomial.C (R := ℚ)) n
    rw [h1, map_intCast]
  have hιM_C : ∀ n : ℤ, ιM (C n) = (n : M) := by
    intro n; change algebraMap K M (ιK (C n)) = (n : M); rw [hιK_C, map_intCast]
  have hω_not_K : ∀ a : K, algebraMap K M a ≠ ω := by
    intro a ha
    have ha2 : a ^ 2 = (D : K) := by
      apply hK_inj; rw [map_pow, ha, hω2, map_intCast]
    have ha_rat : IsIntegral ℚ a := by
      refine ⟨X ^ 2 - C (D : ℚ), by monicity!, ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have : algebraMap ℚ K (D : ℚ) = (D : K) := by simp
      rw [this, ha2, sub_self]
    obtain ⟨s, rfl⟩ := ratFunc_isIntegral_rat ha_rat
    have hs2 : s ^ 2 = (D : ℚ) := by
      apply (algebraMap ℚ K).injective
      rw [map_pow, eq_ratCast, eq_ratCast]
      simpa using ha2
    exact hD_nsq_rat s hs2
  have huniq : ∀ a b : K, algebraMap K M a + algebraMap K M b * ω = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb0 : b = 0
    · subst hb0; simp only [map_zero, zero_mul, add_zero] at hab
      exact ⟨hK_inj (hab.trans (map_zero _).symm), rfl⟩
    · exfalso; apply hω_not_K (-a / b)
      rw [map_div₀, map_neg]
      have hbM : algebraMap K M b ≠ 0 := fun h0 => hb0 (hK_inj (h0.trans (map_zero _).symm))
      rw [div_eq_iff hbM]
      linear_combination -hab
  have huniq_eq : ∀ a₁ b₁ a₂ b₂ : K,
      algebraMap K M a₁ + algebraMap K M b₁ * ω = algebraMap K M a₂ + algebraMap K M b₂ * ω →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    have h0 : algebraMap K M (a₁ - a₂) + algebraMap K M (b₁ - b₂) * ω = 0 := by
      rw [map_sub, map_sub]; linear_combination h
    obtain ⟨h1, h2⟩ := huniq _ _ h0
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  obtain ⟨conj, hconj_K, hconj_ω⟩ := hconj
  -- Every ℤ[X]-integral element u of M satisfies (2*D) * u = ιM f + ιM g * ω for some f, g ∈ ℤ[X]!
  have hint_coords : ∀ u : M, ιM.IsIntegralElem u →
      ∃ f g : ℤ[X], (2 * D : M) * u = ιM f + ιM g * ω := by
    intro u hu
    obtain ⟨x, y, hxy⟩ := hbasis u
    have hconj_comp : conj.comp ιM = ιM :=
      RingHom.ext fun t => hconj_K (ιK t)
    have hcu : ιM.IsIntegralElem (conj u) := by
      have := isIntegralElem_map ιM conj hu
      rwa [hconj_comp] at this
    have hconj_u : conj u = algebraMap K M x - algebraMap K M y * ω := by
      rw [hxy, map_add, map_mul, hconj_K, hconj_K, hconj_ω]; ring
    let _ : Algebra ℤ[X] M := ιM.toAlgebra
    let _ : Algebra ℤ[X] K := ιK.toAlgebra
    have h2x_M : ιM.IsIntegralElem (algebraMap K M (2 * x)) := by
      have hsum : algebraMap K M (2 * x) = u + conj u := by
        rw [hconj_u, hxy, map_mul, map_ofNat]; ring
      rw [hsum]; exact IsIntegral.add hu hcu
    have hnm_M : ιM.IsIntegralElem (algebraMap K M (x ^ 2 - (D : K) * y ^ 2)) := by
      have hprod : algebraMap K M (x ^ 2 - (D : K) * y ^ 2) = u * conj u := by
        rw [hconj_u, hxy, map_sub, map_pow, map_mul, map_intCast, map_pow]
        linear_combination (algebraMap K M y ^ 2) * hω2
      rw [hprod]; exact IsIntegral.mul hu hcu
    have hpull : ∀ t : K, ιM.IsIntegralElem (algebraMap K M t) → ιK.IsIntegralElem t := by
      intro t ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      apply hK_inj
      rw [map_zero, Polynomial.hom_eval₂]
      exact hQ_ev
    obtain ⟨f₂, hf₂⟩ := ratFunc_isIntegral_int (hpull (2 * x) h2x_M)
    obtain ⟨hnm, hhnm⟩ := ratFunc_isIntegral_int (hpull (x ^ 2 - (D : K) * y ^ 2) hnm_M)
    have hf₂' : ιK f₂ = 2 * x := hf₂.symm
    have hhnm' : ιK hnm = x ^ 2 - (D : K) * y ^ 2 := hhnm.symm
    have h2Dy_int : ιK.IsIntegralElem ((2 * D : K) * y) := by
      refine ⟨X ^ 2 - C (C D * (f₂ ^ 2 - C 4 * hnm)), by monicity!, ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have hEq : ιK (C D * (f₂ ^ 2 - C 4 * hnm)) = ((2 * D : K) * y) ^ 2 := by
        simp only [map_mul, map_sub, map_pow, hιK_C, hf₂', hhnm']
        norm_num; ring
      rw [hEq, sub_self]
    obtain ⟨g, hg⟩ := ratFunc_isIntegral_int h2Dy_int
    refine ⟨C D * f₂, g, ?_⟩
    rw [hxy, map_mul, hιM_C]
    have h1 : ιM f₂ = algebraMap K M (2 * x) := by
      change algebraMap K M (ιK f₂) = _; rw [← hf₂]
    have h2 : ιM g = algebraMap K M ((2 * D : K) * y) := by
      change algebraMap K M (ιK g) = _; rw [← hg]
    rw [h1, h2, map_mul, map_mul, map_mul, map_ofNat, map_intCast]
    ring
  -- Express c ∈ integralClosure ℚ M as (A' + B' * ω) / n^2 with A', B', n ∈ ℤ, n ≠ 0!
  have hc_coords : ∃ (A' B' n : ℤ), n ≠ 0 ∧ (n : M) ^ 2 * c = (A' : M) + (B' : M) * ω := by
    obtain ⟨x, y, hxy⟩ := hbasis c
    have hcc : IsIntegral ℚ (conj c) := isIntegral_map_of_ringHom conj (RingHom.ext_rat _ _) hc_rat
    have hconj_c : conj c = algebraMap K M x - algebraMap K M y * ω := by
      rw [hxy, map_add, map_mul, hconj_K, hconj_K, hconj_ω]; ring
    have hpull_rat : ∀ t : K, IsIntegral ℚ (algebraMap K M t) → IsIntegral ℚ t := by
      intro t ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      apply hK_inj
      rw [map_zero, Polynomial.hom_eval₂]
      have hc' : (algebraMap K M).comp (algebraMap ℚ K) = algebraMap ℚ M := RingHom.ext_rat _ _
      rwa [hc']
    have h2x_rat : IsIntegral ℚ (2 * x) := hpull_rat (2 * x) (by
      have hsum : algebraMap K M (2 * x) = c + conj c := by
        rw [hconj_c, hxy, map_mul, map_ofNat]; ring
      rw [hsum]; exact hc_rat.add hcc)
    have hnm_rat : IsIntegral ℚ (x ^ 2 - (D : K) * y ^ 2) := hpull_rat _ (by
      have hprod : algebraMap K M (x ^ 2 - (D : K) * y ^ 2) = c * conj c := by
        rw [hconj_c, hxy, map_sub, map_pow, map_mul, map_intCast, map_pow]
        linear_combination (algebraMap K M y ^ 2) * hω2
      rw [hprod]; exact hc_rat.mul hcc)
    obtain ⟨rx, hrx⟩ := ratFunc_isIntegral_rat h2x_rat
    obtain ⟨rn, hrn⟩ := ratFunc_isIntegral_rat hnm_rat
    have hy_rat : IsIntegral ℚ y := by
      refine ⟨X ^ 2 - C (((rx / 2) ^ 2 - rn) / (D : ℚ)), by monicity!, ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have hD_q : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
      have hD_K : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
      have hx_eq : x = ((rx / 2 : ℚ) : K) := by
        have h2ne : (2 : K) ≠ 0 := by norm_num
        apply mul_left_cancel₀ h2ne
        rw [hrx, Rat.cast_div, Rat.cast_ofNat]; field_simp [h2ne]
      have hy2 : y ^ 2 = ((((rx / 2) ^ 2 - rn) / (D : ℚ) : ℚ) : K) := by
        apply mul_left_cancel₀ hD_K
        rw [Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_intCast, mul_div_cancel₀ _ hD_K,
          ← hx_eq, ← hrn]; ring
      have hc' : algebraMap ℚ K (((rx / 2) ^ 2 - rn) / (D : ℚ)) =
          ((((rx / 2) ^ 2 - rn) / (D : ℚ) : ℚ) : K) := eq_ratCast _ _
      rw [hc', hy2, sub_self]
    obtain ⟨ry, hry⟩ := ratFunc_isIntegral_rat hy_rat
    let qx : ℚ := rx / 2
    have hxq : x = (qx : K) := by
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne
      rw [hrx]; simp only [qx, Rat.cast_div, Rat.cast_ofNat]; field_simp [h2ne]
    let n : ℤ := (qx.den : ℤ) * (ry.den : ℤ)
    have hn_ne : n ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr qx.den_nz) (Int.natCast_ne_zero.mpr ry.den_nz)
    refine ⟨n * (qx.num * (ry.den : ℤ)), n * (ry.num * (qx.den : ℤ)), n, hn_ne, ?_⟩
    have hqxM : algebraMap K M x = (qx : M) := by rw [hxq, map_ratCast]
    have hryM : algebraMap K M y = (ry : M) := by rw [hry, map_ratCast]
    rw [hxy, hqxM, hryM]
    have h1 : ((qx.den : ℤ) : M) * (qx : M) = (qx.num : M) := by
      have := congrArg (Rat.cast (K := M)) (Rat.mul_den_eq_num qx)
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
      rw [Int.cast_natCast, mul_comm]; exact this
    have h2 : ((ry.den : ℤ) : M) * (ry : M) = (ry.num : M) := by
      have := congrArg (Rat.cast (K := M)) (Rat.mul_den_eq_num ry)
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
      rw [Int.cast_natCast, mul_comm]; exact this
    simp only [n, Int.cast_mul]
    linear_combination ((qx.den : ℤ) : M) * ((ry.den : ℤ) : M) ^ 2 * h1 +
      ((qx.den : ℤ) : M) ^ 2 * ((ry.den : ℤ) : M) * ω * h2
  obtain ⟨A', B', n, hn_ne, hc_eq_M⟩ := hc_coords
  -- Get polynomial coordinates for (2*D*b)*e, (2*D*b)*e', and v!
  obtain ⟨f₁, g₁, hf₁g₁⟩ := hint_coords (ιM b * e) hι_e
  obtain ⟨f₂, g₂, hf₂g₂⟩ := hint_coords (ιM b * e') hι_e'
  obtain ⟨vx, vy, hv_eq⟩ := hbasis v
  obtain ⟨vxN, vxD, hvxD_ne, hvx_eq⟩ := ratFunc_repr_int vx
  obtain ⟨vyN, vyD, hvyD_ne, hvy_eq⟩ := ratFunc_repr_int vy
  let h : ℤ[X] := vxD * vyD
  let u₁ : ℤ[X] := vxN * vyD
  let u₂ : ℤ[X] := vyN * vxD
  have hh_ne : h ≠ 0 := mul_ne_zero hvxD_ne hvyD_ne
  have hv_poly : ιM h * v = ιM u₁ + ιM u₂ * ω := by
    have hvx_eq' : vx * ιK vxD = ιK vxN := hvx_eq
    have hvy_eq' : vy * ιK vyD = ιK vyN := hvy_eq
    rw [hv_eq, mul_add]
    have h1 : ιM h * algebraMap K M vx = ιM u₁ := by
      change algebraMap K M (ιK (vxD * vyD)) * algebraMap K M vx = algebraMap K M (ιK (vxN * vyD))
      rw [← map_mul]
      refine congrArg (algebraMap K M) ?_
      rw [map_mul, map_mul]
      linear_combination ιK vyD * hvx_eq'
    have h2 : ιM h * (algebraMap K M vy * ω) = ιM u₂ * ω := by
      rw [← mul_assoc]
      refine congrArg (· * ω) ?_
      change algebraMap K M (ιK (vxD * vyD)) * algebraMap K M vy = algebraMap K M (ιK (vyN * vxD))
      rw [← map_mul]
      refine congrArg (algebraMap K M) ?_
      rw [map_mul, map_mul]
      linear_combination ιK vxD * hvy_eq'
    rw [h1, h2]
  -- Two polynomial equations in ℤ[X] ⊕ ℤ[X]·ω:
  -- (1) (f₁ + g₁ ω)(f₂ + g₂ ω) = (2 D b)^2
  have hunit_poly : f₁ * f₂ + C D * g₁ * g₂ = (C (2 * D) * b) ^ 2 ∧ f₁ * g₂ + g₁ * f₂ = 0 := by
    have hM : ιM (f₁ * f₂ + C D * g₁ * g₂) + ιM (f₁ * g₂ + g₁ * f₂) * ω =
        ιM ((C (2 * D) * b) ^ 2) + ιM 0 * ω := by
      have hprod : (ιM f₁ + ιM g₁ * ω) * (ιM f₂ + ιM g₂ * ω) = ιM ((C (2 * D) * b) ^ 2) := by
        rw [← hf₁g₁, ← hf₂g₂, map_pow, map_mul, hιM_C]
        push_cast
        linear_combination (2 * D : M) ^ 2 * ιM b ^ 2 * hee'
      rw [← hprod, map_zero, zero_mul, add_zero]
      simp only [map_add, map_mul, hιM_C]
      linear_combination (ιM g₁ * ιM g₂) * hω2.symm
    have h' := huniq_eq (ιK (f₁ * f₂ + C D * g₁ * g₂)) (ιK (f₁ * g₂ + g₁ * f₂))
      (ιK ((C (2 * D) * b) ^ 2)) (ιK 0) hM
    exact ⟨hιK_inj h'.1, hιK_inj h'.2⟩
  -- (2) (2 D b * h^2) * (A' + B' ω) = n^2 * (f₁ + g₁ ω) * (u₁ + u₂ ω)^2
  let sq₁ : ℤ[X] := u₁ ^ 2 + C D * u₂ ^ 2
  let sq₂ : ℤ[X] := 2 * u₁ * u₂
  let prod₁ : ℤ[X] := f₁ * sq₁ + C D * g₁ * sq₂
  let prod₂ : ℤ[X] := f₁ * sq₂ + g₁ * sq₁
  have hmain_poly :
      C (2 * D) * b * h ^ 2 * C A' = C (n ^ 2) * prod₁ ∧
      C (2 * D) * b * h ^ 2 * C B' = C (n ^ 2) * prod₂ := by
    have hM : ιM (C (2 * D) * b * h ^ 2 * C A') + ιM (C (2 * D) * b * h ^ 2 * C B') * ω =
        ιM (C (n ^ 2) * prod₁) + ιM (C (n ^ 2) * prod₂) * ω := by
      have hLHS : ιM (C (2 * D) * b * h ^ 2 * C A') + ιM (C (2 * D) * b * h ^ 2 * C B') * ω =
          (2 * D : M) * ιM b * ιM h ^ 2 * ((n : M) ^ 2 * c) := by
        rw [hc_eq_M]; simp only [map_mul, map_pow, hιM_C]; ring
      have hRHS : ιM (C (n ^ 2) * prod₁) + ιM (C (n ^ 2) * prod₂) * ω =
          (n : M) ^ 2 * ((ιM f₁ + ιM g₁ * ω) * (ιM u₁ + ιM u₂ * ω) ^ 2) := by
        simp only [prod₁, prod₂, sq₁, sq₂, map_mul, map_add, map_pow, map_ofNat, hιM_C]
        linear_combination (n : M) ^ 2 * (ιM f₁ * ιM u₂ ^ 2 + 2 * ιM g₁ * ιM u₁ * ιM u₂) * hω2.symm +
          (n : M) ^ 2 * ιM g₁ * ιM u₂ ^ 2 * ω * hω2.symm
      rw [hLHS, hRHS, ← hf₁g₁, ← hv_poly]
      linear_combination (2 * D : M) * ιM b * ιM h ^ 2 * (n : M) ^ 2 * hcev
    have h' := huniq_eq _ _ _ _ hM
    exact ⟨hιK_inj h'.1, hιK_inj h'.2⟩
  have h2D_ndvd : ¬ (p : ℤ) ∣ 2 * D := by
    intro hdiv
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with h2 | hD
    · have : p ∣ 2 := Int.ofNat_dvd.mp h2
      have := Nat.le_of_dvd (by decide) this
      have := hp.two_le; omega
    · exact hD_ndvd hD
  have h2Db_nz : (C (2 * D) * b).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_mul, Polynomial.map_C]
    refine mul_ne_zero ?_ hb
    apply Polynomial.C_ne_zero.mpr
    intro h0; exact h2D_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * D) p).mp h0)
  have h2Db_ne : C (2 * D) * b ≠ 0 := fun h0 => h2Db_nz (by rw [h0, Polynomial.map_zero])
  have hAB_ne : A' ≠ 0 ∨ B' ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2, Int.cast_zero, zero_mul, add_zero] at hc_eq_M
    exact mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hn_ne)) hc_ne hc_eq_M
  have hnorm_AB_ne : A' ^ 2 - D * B' ^ 2 ≠ 0 := by
    intro h0
    rcases eq_or_ne B' 0 with hB0 | hB_ne
    · rw [hB0, zero_pow (by decide), mul_zero, sub_zero] at h0
      have hA0 : A' = 0 := sq_eq_zero_iff.mp h0
      exact hAB_ne.elim (fun h => h hA0) (fun h => h hB0)
    · refine hD_nsq_rat ((A' : ℚ) / (B' : ℚ)) ?_
      have hB_q : (B' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB_ne
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hB_q)]
      have h0q := congrArg (Int.cast (R := ℚ)) h0
      push_cast at h0q; linear_combination h0q
  have hfg1_ne : f₁ ≠ 0 ∨ g₁ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2, zero_mul, mul_zero, zero_mul, add_zero] at hunit_poly
    exact pow_ne_zero 2 h2Db_ne hunit_poly.1.symm
  have hfg2_ne : f₂ ≠ 0 ∨ g₂ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2, mul_zero, mul_zero, add_zero] at hunit_poly
    exact pow_ne_zero 2 h2Db_ne hunit_poly.1.symm
  have hu_ne : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra h0; push Not at h0
    have hsq1 : sq₁ = 0 := by simp [sq₁, h0.1, h0.2]
    have hsq2 : sq₂ = 0 := by simp [sq₂, h0.1, h0.2]
    have hp1 : prod₁ = 0 := by simp [prod₁, hsq1, hsq2]
    have hp2' : prod₂ = 0 := by simp [prod₂, hsq1, hsq2]
    rw [hp1, mul_zero] at hmain_poly
    rw [hp2', mul_zero] at hmain_poly
    rcases hAB_ne with hA | hB
    · exact mul_ne_zero (mul_ne_zero h2Db_ne (pow_ne_zero 2 hh_ne)) (Polynomial.C_ne_zero.mpr hA) hmain_poly.1
    · exact mul_ne_zero (mul_ne_zero h2Db_ne (pow_ne_zero 2 hh_ne)) (Polynomial.C_ne_zero.mpr hB) hmain_poly.2
  have hInt_mem : ∀ n : ℤ, (n : M) ∈ integralClosure ℤ M := fun n => by
    refine ⟨X - C n, Polynomial.monic_X_sub_C n, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have h1 : algebraMap ℤ M n = (n : M) :=
      congrArg (fun f : ℤ →+* M => f n) (RingHom.ext_int (algebraMap ℤ M) (Int.castRingHom M))
    rw [h1, sub_self]
  have hω_int : ω ∈ integralClosure ℤ M := by
    refine ⟨X ^ 2 - C D, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have h1 : algebraMap ℤ M D = (D : M) :=
      congrArg (fun f : ℤ →+* M => f D) (RingHom.ext_int (algebraMap ℤ M) (Int.castRingHom M))
    rw [h1, hω2, sub_self]
  -- Split on whether D is a square mod p!
  by_cases hsq_mod : ∃ s₀ : ZMod p, s₀ ^ 2 = (D : ZMod p)
  · -- Case B: D is a square mod p! Use Hensel lift + explicit ideal a = (p^k, z)
    obtain ⟨s₀_zmod, hs₀_eq⟩ := hsq_mod
    let s₀ : ℤ := s₀_zmod.val
    have hs₀_dvd : (p : ℤ) ∣ s₀ ^ 2 - D := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [s₀, Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hs₀_eq, sub_self]
    -- Choose N strictly larger than all valuations of interest
    let N : ℕ := padicValInt p (A' ^ 2 - D * B' ^ 2) + 2 * gpVal p h + 5
    obtain ⟨s, hs_dvd, _⟩ := hensel_sqrt_exists hp hp2 hD_ndvd hs₀_dvd N
    have hD_s_dvd : C ((p : ℤ) ^ (N + 1)) ∣ C (D - s ^ 2) := by
      obtain ⟨t, ht⟩ := hs_dvd
      refine ⟨C (-t), ?_⟩
      rw [← map_mul]; congr 1; linear_combination -ht
    -- For ANY sign σ ∈ {1, -1} (represented by s' with (p^(N+1)) ∣ s'^2 - D),
    -- prove Even (padicValInt p (A' + s' * B')) and A' + s' * B' ≠ 0!
    have hsign_even : ∀ s' : ℤ, (p : ℤ) ^ (N + 1) ∣ s' ^ 2 - D →
        A' + s' * B' ≠ 0 ∧ Even (padicValInt p (A' + s' * B')) ∧
        padicValInt p (A' + s' * B') ≤ padicValInt p (A' ^ 2 - D * B' ^ 2) := by
      intro s' hs'_dvd
      have hDs'_dvd : C ((p : ℤ) ^ (N + 1)) ∣ C (D - s' ^ 2) := by
        obtain ⟨t, ht⟩ := hs'_dvd
        refine ⟨C (-t), ?_⟩
        rw [← map_mul]; congr 1; linear_combination -ht
      -- 1) gpVal p (f₁ + C s' * g₁) = 0
      have hf1s_val : (f₁ + C s' * g₁) ≠ 0 ∧ gpVal p (f₁ + C s' * g₁) = 0 := by
        have hsub : (C (2 * D) * b) ^ 2 - (f₁ + C s' * g₁) * (f₂ + C s' * g₂) =
            C (D - s' ^ 2) * (g₁ * g₂) := by
          have := quad_eval_mul D s' f₁ g₁ f₂ g₂
          rw [hunit_poly.1, hunit_poly.2, mul_zero, add_zero] at this
          exact this
        have hdvd1 : C ((p : ℤ) ^ (N + 1)) ∣
            (C (2 * D) * b) ^ 2 - (f₁ + C s' * g₁) * (f₂ + C s' * g₂) := by
          rw [hsub]; exact dvd_mul_of_dvd_left hDs'_dvd _
        have hval_2Db2 : gpVal p ((C (2 * D) * b) ^ 2) = 0 := by
          rw [gpVal_pow h2Db_ne 2, gpVal_eq_zero_of_map_ne_zero h2Db_nz, mul_zero]
        have hlt1 : gpVal p ((C (2 * D) * b) ^ 2) < N + 1 := by omega
        obtain ⟨hprod_ne, hprod_val⟩ := gpVal_eq_of_sub_dvd hdvd1 hlt1 (pow_ne_zero 2 h2Db_ne)
        have hf1s_ne : f₁ + C s' * g₁ ≠ 0 := left_ne_zero_of_mul hprod_ne
        have hf2s_ne : f₂ + C s' * g₂ ≠ 0 := right_ne_zero_of_mul hprod_ne
        rw [gpVal_mul hf1s_ne hf2s_ne, hval_2Db2] at hprod_val
        exact ⟨hf1s_ne, by omega⟩
      -- 2) A' + s' * B' ≠ 0 and padicValInt p (A' + s' * B') ≤ padicValInt p (A'^2 - D * B'^2)
      have hABs_ne_le : A' + s' * B' ≠ 0 ∧
          padicValInt p (A' + s' * B') ≤ padicValInt p (A' ^ 2 - D * B' ^ 2) := by
        have hsub : C (A' ^ 2 - D * B' ^ 2) - C (A' + s' * B') * C (A' - s' * B') =
            C (D - s' ^ 2) * C (-B' ^ 2) := by
          simp only [← map_mul, ← map_sub]; congr 1; ring
        have hdvd2 : C ((p : ℤ) ^ (N + 1)) ∣
            C (A' ^ 2 - D * B' ^ 2) - C (A' + s' * B') * C (A' - s' * B') := by
          rw [hsub]; exact dvd_mul_of_dvd_left hDs'_dvd _
        have hlt2 : gpVal p (C (A' ^ 2 - D * B' ^ 2)) < N + 1 := by
          rw [gpVal_C hnorm_AB_ne]; simp only [N]; omega
        obtain ⟨hprod_ne, hprod_val⟩ :=
          gpVal_eq_of_sub_dvd hdvd2 hlt2 (Polynomial.C_ne_zero.mpr hnorm_AB_ne)
        have h1_ne : C (A' + s' * B') ≠ 0 := left_ne_zero_of_mul hprod_ne
        have h2_ne : C (A' - s' * B') ≠ 0 := right_ne_zero_of_mul hprod_ne
        have h1_int : A' + s' * B' ≠ 0 := fun h0 => h1_ne (by rw [h0, map_zero])
        have h2_int : A' - s' * B' ≠ 0 := fun h0 => h2_ne (by rw [h0, map_zero])
        rw [gpVal_mul h1_ne h2_ne, gpVal_C h1_int, gpVal_C h2_int, gpVal_C hnorm_AB_ne] at hprod_val
        exact ⟨h1_int, by omega⟩
      -- 3) Evaluate the main polynomial equation at ω ↦ s'
      have hmain_sub : C (2 * D) * b * h ^ 2 * C (A' + s' * B') -
          C (n ^ 2) * (f₁ + C s' * g₁) * (u₁ + C s' * u₂) ^ 2 =
          C (D - s' ^ 2) * (C (n ^ 2) * (g₁ * sq₂ + (f₁ + C s' * g₁) * u₂ ^ 2)) := by
        have h1 : C (2 * D) * b * h ^ 2 * C (A' + s' * B') = C (n ^ 2) * (prod₁ + C s' * prod₂) := by
          have hC : C (A' + s' * B') = C A' + C s' * C B' := by rw [map_add, map_mul]
          rw [hC, mul_add]
          linear_combination hmain_poly.1 + C s' * hmain_poly.2
        have h2 := quad_eval_mul D s' f₁ g₁ sq₁ sq₂
        have h3 := quad_eval_mul D s' u₁ u₂ u₁ u₂
        have hsq_rel : sq₁ + C s' * sq₂ - (u₁ + C s' * u₂) ^ 2 = C (D - s' ^ 2) * u₂ ^ 2 := by
          have he1 : u₁ * u₁ + C D * u₂ * u₂ = sq₁ := by simp only [sq₁]; ring
          have he2 : u₁ * u₂ + u₂ * u₁ = sq₂ := by simp only [sq₂]; ring
          rw [he1, he2] at h3
          linear_combination h3
        have hprod_rel : prod₁ + C s' * prod₂ - (f₁ + C s' * g₁) * (sq₁ + C s' * sq₂) =
            C (D - s' ^ 2) * (g₁ * sq₂) := h2
        linear_combination h1 + C (n ^ 2) * hprod_rel + C (n ^ 2) * (f₁ + C s' * g₁) * hsq_rel
      have hdvd3 : C ((p : ℤ) ^ (N + 1)) ∣
          C (2 * D) * b * h ^ 2 * C (A' + s' * B') -
          C (n ^ 2) * (f₁ + C s' * g₁) * (u₁ + C s' * u₂) ^ 2 := by
        rw [hmain_sub]; exact dvd_mul_of_dvd_left hDs'_dvd _
      have hLHS_ne : C (2 * D) * b * h ^ 2 * C (A' + s' * B') ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2Db_ne (pow_ne_zero 2 hh_ne)) (Polynomial.C_ne_zero.mpr hABs_ne_le.1)
      have hLHS_val : gpVal p (C (2 * D) * b * h ^ 2 * C (A' + s' * B')) =
          2 * gpVal p h + padicValInt p (A' + s' * B') := by
        rw [gpVal_mul (mul_ne_zero h2Db_ne (pow_ne_zero 2 hh_ne)) (Polynomial.C_ne_zero.mpr hABs_ne_le.1),
          gpVal_mul h2Db_ne (pow_ne_zero 2 hh_ne), gpVal_eq_zero_of_map_ne_zero h2Db_nz,
          gpVal_pow hh_ne 2, gpVal_C hABs_ne_le.1, zero_add]
      have hlt3 : gpVal p (C (2 * D) * b * h ^ 2 * C (A' + s' * B')) < N + 1 := by
        rw [hLHS_val]; simp only [N]; omega
      obtain ⟨hRHS_ne, hRHS_val⟩ := gpVal_eq_of_sub_dvd hdvd3 hlt3 hLHS_ne
      have hu_s_ne : u₁ + C s' * u₂ ≠ 0 := fun h0 => hRHS_ne (by rw [h0, zero_pow (by decide), mul_zero])
      rw [gpVal_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hn_ne)) hf1s_val.1)
            (pow_ne_zero 2 hu_s_ne),
          gpVal_mul (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hn_ne)) hf1s_val.1,
          gpVal_C (pow_ne_zero 2 hn_ne), padicValInt_pow' hn_ne 2, hf1s_val.2,
          gpVal_pow hu_s_ne 2, add_zero, hLHS_val] at hRHS_val
      refine ⟨hABs_ne_le.1, ?_, hABs_ne_le.2⟩
      refine ⟨padicValInt p n + gpVal p (u₁ + C s' * u₂) - gpVal p h, ?_⟩
      omega
    obtain ⟨hplus_ne, ⟨k₁, hk₁⟩, _⟩ := hsign_even s hs_dvd
    obtain ⟨hminus_ne, ⟨k₂, hk₂⟩, _⟩ := hsign_even (-s) (by simpa using hs_dvd)
    have hminus_eq : A' + (-s) * B' = A' - s * B' := by ring
    rw [hminus_eq] at hminus_ne hk₂
    -- Factor out p^(2*k₀) where k₀ = min k₁ k₂
    let k₀ : ℕ := min k₁ k₂
    have hp2k0_plus : (p : ℤ) ^ (2 * k₀) ∣ A' + s * B' := by
      rw [padicValInt_dvd_iff_le' hplus_ne]; omega
    have hp2k0_minus : (p : ℤ) ^ (2 * k₀) ∣ A' - s * B' := by
      rw [padicValInt_dvd_iff_le' hminus_ne]; omega
    have hcop_2 : IsCoprime ((p : ℤ) ^ (2 * k₀)) 2 := by
      apply IsCoprime.pow_left
      refine (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ?_
      intro h2
      have h2' : p ∣ 2 := Int.ofNat_dvd.mp h2
      have := Nat.le_of_dvd (by decide) h2'
      have := hp.two_le; omega
    have hs_ndvd : ¬ (p : ℤ) ∣ s := by
      intro hs_p
      have h1 : (p : ℤ) ∣ s ^ 2 - D := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero N)) hs_dvd
      exact hD_ndvd (by
        have hEq : D = s ^ 2 - (s ^ 2 - D) := by ring
        rw [hEq]; exact dvd_sub (dvd_pow hs_p (by decide)) h1)
    have hcop_2s : IsCoprime ((p : ℤ) ^ (2 * k₀)) (2 * s) := by
      apply IsCoprime.pow_left
      refine (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ?_
      intro h2s
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2s with h2 | hs'
      · have h2' : p ∣ 2 := Int.ofNat_dvd.mp h2
        have := Nat.le_of_dvd (by decide) h2'
        have := hp.two_le; omega
      · exact hs_ndvd hs'
    have hp2k0_A : (p : ℤ) ^ (2 * k₀) ∣ A' := by
      have h2A : (p : ℤ) ^ (2 * k₀) ∣ 2 * A' := by
        have hEq : 2 * A' = (A' + s * B') + (A' - s * B') := by ring
        rw [hEq]; exact dvd_add hp2k0_plus hp2k0_minus
      exact hcop_2.dvd_of_dvd_mul_left h2A
    have hp2k0_B : (p : ℤ) ^ (2 * k₀) ∣ B' := by
      have h2sB : (p : ℤ) ^ (2 * k₀) ∣ (2 * s) * B' := by
        have hEq : (2 * s) * B' = (A' + s * B') - (A' - s * B') := by ring
        rw [hEq]; exact dvd_sub hp2k0_plus hp2k0_minus
      exact hcop_2s.dvd_of_dvd_mul_left h2sB
    obtain ⟨A₀, hA₀⟩ := hp2k0_A
    obtain ⟨B₀, hB₀⟩ := hp2k0_B
    have hA₀_plus_eq : A' + s * B' = (p : ℤ) ^ (2 * k₀) * (A₀ + s * B₀) := by rw [hA₀, hB₀]; ring
    have hA₀_minus_eq : A' - s * B' = (p : ℤ) ^ (2 * k₀) * (A₀ - s * B₀) := by rw [hA₀, hB₀]; ring
    have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hA₀p_ne : A₀ + s * B₀ ≠ 0 := fun h0 => hplus_ne (by rw [hA₀_plus_eq, h0, mul_zero])
    have hA₀m_ne : A₀ - s * B₀ ≠ 0 := fun h0 => hminus_ne (by rw [hA₀_minus_eq, h0, mul_zero])
    have hv_p0 : padicValInt p (A₀ + s * B₀) = 2 * (k₁ - k₀) := by
      have h1 := congrArg (padicValInt p) hA₀_plus_eq
      rw [padicValInt.mul (pow_ne_zero _ hp_int_ne) hA₀p_ne, padicValInt_pow' hp_int_ne _,
        padicValInt.self hp.one_lt, mul_one] at h1
      omega
    have hv_m0 : padicValInt p (A₀ - s * B₀) = 2 * (k₂ - k₀) := by
      have h1 := congrArg (padicValInt p) hA₀_minus_eq
      rw [padicValInt.mul (pow_ne_zero _ hp_int_ne) hA₀m_ne, padicValInt_pow' hp_int_ne _,
        padicValInt.self hp.one_lt, mul_one] at h1
      omega
    let k : ℕ := max (k₁ - k₀) (k₂ - k₀)
    have hnorm0_eq : A' ^ 2 - D * B' ^ 2 = (p : ℤ) ^ (4 * k₀) * (A₀ ^ 2 - D * B₀ ^ 2) := by
      rw [hA₀, hB₀]; ring
    have hnorm0_ne : A₀ ^ 2 - D * B₀ ^ 2 ≠ 0 :=
      fun h0 => hnorm_AB_ne (by rw [hnorm0_eq, h0, mul_zero])
    have hv_norm0 : padicValInt p (A₀ ^ 2 - D * B₀ ^ 2) = 2 * k := by
      have hsub : C (A' ^ 2 - D * B' ^ 2) - C (A' + s * B') * C (A' - s * B') =
          C (D - s ^ 2) * C (-B' ^ 2) := by
        simp only [← map_mul, ← map_sub]; congr 1; ring
      have hdvdN : C ((p : ℤ) ^ (N + 1)) ∣
          C (A' ^ 2 - D * B' ^ 2) - C (A' + s * B') * C (A' - s * B') := by
        rw [hsub]; exact dvd_mul_of_dvd_left hD_s_dvd _
      have hltN : gpVal p (C (A' ^ 2 - D * B' ^ 2)) < N + 1 := by
        rw [gpVal_C hnorm_AB_ne]; simp only [N]; omega
      obtain ⟨_, hvalN⟩ := gpVal_eq_of_sub_dvd hdvdN hltN (Polynomial.C_ne_zero.mpr hnorm_AB_ne)
      rw [gpVal_mul (Polynomial.C_ne_zero.mpr hplus_ne) (Polynomial.C_ne_zero.mpr hminus_ne),
        gpVal_C hplus_ne, gpVal_C hminus_ne, gpVal_C hnorm_AB_ne] at hvalN
      have h2 := congrArg (padicValInt p) hnorm0_eq
      rw [padicValInt.mul (pow_ne_zero _ hp_int_ne) hnorm0_ne, padicValInt_pow' hp_int_ne _,
        padicValInt.self hp.one_lt, mul_one] at h2
      simp only [k, k₀]; omega
    obtain ⟨m₀, hm₀⟩ := (padicValInt_dvd_iff_le' (p := p) (k := 2 * k) hnorm0_ne).mpr (le_of_eq hv_norm0.symm)
    have hm₀_ndvd : ¬ (p : ℤ) ∣ m₀ := by
      intro ⟨t, ht⟩
      have h1 : (p : ℤ) ^ (2 * k + 1) ∣ A₀ ^ 2 - D * B₀ ^ 2 := ⟨t, by rw [hm₀, ht, pow_succ, mul_assoc]⟩
      have hle := (padicValInt_dvd_iff_le' hnorm0_ne).mp h1
      omega
    -- Define z = A₀ + B₀ * ω, u = p^k₀ / n
    let z : M := (A₀ : M) + (B₀ : M) * ω
    let u : M := (p : M) ^ k₀ / (n : M)
    have hczu : c = z * u ^ 2 := by
      have hnM_ne : (n : M) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
      apply mul_left_cancel₀ (pow_ne_zero 2 hnM_ne)
      rw [hc_eq_M, hA₀, hB₀]
      simp only [z, u, div_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp [hnM_ne]
      rw [← pow_mul]; ring
    have hz_mem : z ∈ integralClosure ℤ M :=
      (integralClosure ℤ M).add_mem (hInt_mem A₀)
        ((integralClosure ℤ M).mul_mem (hInt_mem B₀) hω_int)
    let O := integralClosure ℤ M
    let zO : O := ⟨z, hz_mem⟩
    have hzbar_mem : (A₀ : M) - (B₀ : M) * ω ∈ O :=
      O.sub_mem (hInt_mem A₀) (O.mul_mem (hInt_mem B₀) hω_int)
    let zbarO : O := ⟨(A₀ : M) - (B₀ : M) * ω, hzbar_mem⟩
    have hzzbar : zO * zbarO = (p : O) ^ (2 * k) * (m₀ : O) := by
      apply Subtype.ext
      change ((A₀ : M) + (B₀ : M) * ω) * ((A₀ : M) - (B₀ : M) * ω) = (p : M) ^ (2 * k) * (m₀ : M)
      have hm₀M := congrArg (Int.cast (R := M)) hm₀
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast] at hm₀M
      linear_combination -(B₀ : M) ^ 2 * hω2 + hm₀M
    have hz_sum : zO + zbarO = ((2 * A₀ : ℤ) : O) := by
      apply Subtype.ext
      change ((A₀ : M) + (B₀ : M) * ω) + ((A₀ : M) - (B₀ : M) * ω) = ((2 * A₀ : ℤ) : M)
      push_cast; ring
    by_cases hk0 : k = 0
    · -- k = 0: take a = ⊤, d = m₀.natAbs
      refine ⟨z, u, hczu, hz_mem, ⊤, m₀.natAbs, fun h => hm₀_ndvd (Int.natCast_dvd.mpr h),
        by rw [sq, Ideal.top_mul]; exact le_top, ?_⟩
      rw [sq, Ideal.top_mul, Ideal.mul_top, Ideal.span_singleton_le_span_singleton]
      rw [hk0, mul_zero, pow_zero, one_mul] at hzzbar
      rcases Int.natAbs_eq m₀ with h | h
      · refine ⟨zbarO, ?_⟩
        have hm : (m₀ : O) = (m₀.natAbs : O) := by
          have := congrArg (Int.castRingHom O) h; simpa using this
        rw [← hm, ← hzzbar]
      · refine ⟨-zbarO, ?_⟩
        have hm : (m₀ : O) = -(m₀.natAbs : O) := by
          have := congrArg (Int.castRingHom O) h; simpa using this
        rw [mul_neg, hzzbar, hm, neg_neg]
    · -- k ≥ 1: ¬ p ∣ 2 * A₀, take a = Ideal.span {p^k, zO}, d = (2 * A₀ * m₀).natAbs
      have h2A0_ndvd : ¬ (p : ℤ) ∣ 2 * A₀ := by
        intro h2A
        have hplus_or : (p : ℤ) ∣ A₀ + s * B₀ ∨ (p : ℤ) ∣ A₀ - s * B₀ := by
          by_cases h1 : 0 < k₁ - k₀
          · left
            have hle : 1 ≤ padicValInt p (A₀ + s * B₀) := by omega
            have hd := (padicValInt_dvd_iff_le' (k := 1) hA₀p_ne).mpr hle
            simpa using hd
          · right
            have h2 : 0 < k₂ - k₀ := by simp only [k] at hk0; omega
            have hle : 1 ≤ padicValInt p (A₀ - s * B₀) := by omega
            have hd := (padicValInt_dvd_iff_le' (k := 1) hA₀m_ne).mpr hle
            simpa using hd
        have hboth : (p : ℤ) ∣ A₀ + s * B₀ ∧ (p : ℤ) ∣ A₀ - s * B₀ := by
          rcases hplus_or with hp1 | hm1
          · refine ⟨hp1, ?_⟩
            have hEq : A₀ - s * B₀ = 2 * A₀ - (A₀ + s * B₀) := by ring
            rw [hEq]; exact dvd_sub h2A hp1
          · refine ⟨?_, hm1⟩
            have hEq : A₀ + s * B₀ = 2 * A₀ - (A₀ - s * B₀) := by ring
            rw [hEq]; exact dvd_sub h2A hm1
        have hge1 : 1 ≤ padicValInt p (A₀ + s * B₀) :=
          (padicValInt_dvd_iff_le' (k := 1) hA₀p_ne).mp (by simpa using hboth.1)
        have hge2 : 1 ≤ padicValInt p (A₀ - s * B₀) :=
          (padicValInt_dvd_iff_le' (k := 1) hA₀m_ne).mp (by simpa using hboth.2)
        simp only [k₀] at hv_p0 hv_m0; omega
      have hd_ndvd_int : ¬ (p : ℤ) ∣ 2 * A₀ * m₀ := fun h =>
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim h2A0_ndvd hm₀_ndvd
      let d : ℕ := (2 * A₀ * m₀).natAbs
      have hd_ndvd : ¬ p ∣ d := fun h => hd_ndvd_int (Int.natCast_dvd.mpr h)
      let a : Ideal O := Ideal.span {(p : O) ^ k, zO}
      have hd_sign : (d : O) = ((2 * A₀ * m₀ : ℤ) : O) ∨ (d : O) = -((2 * A₀ * m₀ : ℤ) : O) := by
        rcases Int.natAbs_eq (2 * A₀ * m₀) with h | h
        · left; have := congrArg (Int.castRingHom O) h; simpa [d] using this.symm
        · right; have := congrArg (Int.castRingHom O) h
          simp only [map_neg, map_natCast, Int.coe_castRingHom] at this
          rw [this, neg_neg]
      refine ⟨z, u, hczu, hz_mem, a, d, hd_ndvd, ?_, ?_⟩
      · -- (d) * (zO) ≤ a^2
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
        have h2A_z : ((2 * A₀ : ℤ) : O) * zO ∈ a ^ 2 := by
          have hEq : ((2 * A₀ : ℤ) : O) * zO = zO * zO + (m₀ : O) * ((p : O) ^ k * (p : O) ^ k) := by
            rw [← hz_sum]; linear_combination hzzbar + (m₀ : O) * (by rw [← pow_add, two_mul] : (p : O) ^ (2 * k) = (p : O) ^ k * (p : O) ^ k)
          rw [hEq, sq]
          have hpk : (p : O) ^ k ∈ a := Ideal.subset_span (Set.mem_insert _ _)
          have hz_in : zO ∈ a := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          exact (a * a).add_mem (Ideal.mul_mem_mul hz_in hz_in)
            ((a * a).mul_mem_left (m₀ : O) (Ideal.mul_mem_mul hpk hpk))
        have hfull : ((2 * A₀ * m₀ : ℤ) : O) * zO ∈ a ^ 2 := by
          have hEq : ((2 * A₀ * m₀ : ℤ) : O) * zO = (m₀ : O) * (((2 * A₀ : ℤ) : O) * zO) := by
            push_cast; ring
          rw [hEq]; exact (a ^ 2).mul_mem_left (m₀ : O) h2A_z
        rcases hd_sign with hd_eq | hd_eq
        · rwa [hd_eq]
        · rw [hd_eq, neg_mul]; exact (a ^ 2).neg_mem hfull
      · -- (d) * a^2 ≤ (zO)
        rw [sq]
        have ha2 : ∀ w ∈ a * a, (m₀ : O) * w ∈ Ideal.span {zO} := by
          intro w hw
          refine Submodule.mul_induction_on hw ?_ ?_
          · intro x hx y hy
            obtain ⟨r₁, r₂, rfl⟩ := Ideal.mem_span_pair.mp hx
            obtain ⟨s₁, s₂, rfl⟩ := Ideal.mem_span_pair.mp hy
            rw [Ideal.mem_span_singleton]
            refine ⟨r₁ * s₁ * zbarO + (m₀ : O) * (r₁ * s₂ * (p : O) ^ k + r₂ * s₁ * (p : O) ^ k + r₂ * s₂ * zO), ?_⟩
            have hpk2 : (p : O) ^ k * (p : O) ^ k = (p : O) ^ (2 * k) := by rw [← pow_add, two_mul]
            linear_combination -(r₁ * s₁) * hzzbar + r₁ * s₁ * (m₀ : O) * hpk2
          · intro u₁ u₂ hu₁ hu₂
            rw [mul_add]; exact (Ideal.span {zO}).add_mem hu₁ hu₂
        refine Ideal.mul_le.mpr fun x hx y hy => ?_
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
        have hmy := ha2 y hy
        have h2Am : ((2 * A₀ * m₀ : ℤ) : O) * y ∈ Ideal.span {zO} := by
          have hEq : ((2 * A₀ * m₀ : ℤ) : O) * y = ((2 * A₀ : ℤ) : O) * ((m₀ : O) * y) := by
            push_cast; ring
          rw [hEq]; exact (Ideal.span {zO}).mul_mem_left _ hmy
        have hdy : (d : O) * y ∈ Ideal.span {zO} := by
          rcases hd_sign with hd_eq | hd_eq
          · rwa [hd_eq]
          · rw [hd_eq, neg_mul]; exact (Ideal.span {zO}).neg_mem h2Am
        have hEq : (d : O) * q * y = q * ((d : O) * y) := by ring
        rw [hEq]; exact (Ideal.span {zO}).mul_mem_left q hdy
  · -- Case A: D is a non-square mod p! Use qVal and take a = ⊤!
    push Not at hsq_mod
    have hq_unit := qVal_mul_nonsq hD_ndvd hsq_mod hfg1_ne hfg2_ne
    rw [hunit_poly.1, hunit_poly.2] at hq_unit
    have hq_2Db2 : qVal p ((C (2 * D) * b) ^ 2) 0 = 0 := by
      rw [qVal, if_neg (pow_ne_zero 2 h2Db_ne), if_pos rfl,
        gpVal_pow h2Db_ne 2, gpVal_eq_zero_of_map_ne_zero h2Db_nz, mul_zero]
    rw [hq_2Db2] at hq_unit
    have hq_f1 : qVal p f₁ g₁ = 0 := by omega
    have hsq_ne : sq₁ ≠ 0 ∨ sq₂ ≠ 0 := by
      have h1 := qVal_pair_ne_zero hD_ndvd hsq_mod hu_ne hu_ne
      have he1 : u₁ * u₁ + C D * u₂ * u₂ = sq₁ := by simp only [sq₁]; ring
      have he2 : u₁ * u₂ + u₂ * u₁ = sq₂ := by simp only [sq₂]; ring
      rwa [he1, he2] at h1
    have hq_sq : qVal p sq₁ sq₂ = 2 * qVal p u₁ u₂ := by
      have h1 := qVal_mul_nonsq hD_ndvd hsq_mod hu_ne hu_ne
      have he1 : u₁ * u₁ + C D * u₂ * u₂ = sq₁ := by simp only [sq₁]; ring
      have he2 : u₁ * u₂ + u₂ * u₁ = sq₂ := by simp only [sq₂]; ring
      rw [he1, he2] at h1; omega
    have hq_prod : qVal p prod₁ prod₂ = 2 * qVal p u₁ u₂ := by
      have h1 := qVal_mul_nonsq hD_ndvd hsq_mod hfg1_ne hsq_ne
      change qVal p prod₁ prod₂ = qVal p f₁ g₁ + qVal p sq₁ sq₂ at h1
      rw [h1, hq_f1, hq_sq, zero_add]
    have hLHS_qv : qVal p (C (2 * D) * b * h ^ 2 * C A') (C (2 * D) * b * h ^ 2 * C B') =
        2 * gpVal p h + qVal p (C A') (C B') := by
      have hAB_c : C A' ≠ 0 ∨ C B' ≠ 0 := hAB_ne.elim
        (fun h => Or.inl (Polynomial.C_ne_zero.mpr h))
        (fun h => Or.inr (Polynomial.C_ne_zero.mpr h))
      have h1 := qVal_mul_nonsq (g₁ := 0) hD_ndvd hsq_mod
        (Or.inl (mul_ne_zero h2Db_ne (pow_ne_zero 2 hh_ne))) hAB_c
      simp only [zero_mul, mul_zero, add_zero] at h1
      rw [h1]
      have h2 : qVal p (C (2 * D) * b * h ^ 2) 0 = 2 * gpVal p h := by
        rw [qVal, if_neg (mul_ne_zero h2Db_ne (pow_ne_zero 2 hh_ne)), if_pos rfl,
          gpVal_mul h2Db_ne (pow_ne_zero 2 hh_ne), gpVal_eq_zero_of_map_ne_zero h2Db_nz,
          gpVal_pow hh_ne 2, zero_add]
      rw [h2]
    have hRHS_qv : qVal p (C (n ^ 2) * prod₁) (C (n ^ 2) * prod₂) =
        2 * padicValInt p n + 2 * qVal p u₁ u₂ := by
      have hp_ne : prod₁ ≠ 0 ∨ prod₂ ≠ 0 := qVal_pair_ne_zero hD_ndvd hsq_mod hfg1_ne hsq_ne
      have h1 := qVal_mul_nonsq (g₁ := 0) hD_ndvd hsq_mod
        (Or.inl (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hn_ne))) hp_ne
      simp only [zero_mul, mul_zero, add_zero] at h1
      rw [h1, hq_prod]
      have h2 : qVal p (C (n ^ 2)) 0 = 2 * padicValInt p n := by
        rw [qVal, if_neg (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hn_ne)), if_pos rfl,
          gpVal_C (pow_ne_zero 2 hn_ne), padicValInt_pow' hn_ne 2]
      rw [h2]
    have hqv_eq : 2 * gpVal p h + qVal p (C A') (C B') = 2 * padicValInt p n + 2 * qVal p u₁ u₂ := by
      rw [← hLHS_qv, hmain_poly.1, hmain_poly.2, hRHS_qv]
    set k : ℕ := padicValInt p n + qVal p u₁ u₂ - gpVal p h
    have hqv_2k : qVal p (C A') (C B') = 2 * k := by omega
    have hAB_c : C A' ≠ 0 ∨ C B' ≠ 0 := hAB_ne.elim
      (fun h => Or.inl (Polynomial.C_ne_zero.mpr h))
      (fun h => Or.inr (Polynomial.C_ne_zero.mpr h))
    obtain ⟨f₀, g₀, hf₀, hg₀, hprim⟩ := exists_prim_pair (p := p) hAB_c
    rw [hqv_2k] at hf₀ hg₀
    let A₀ : ℤ := f₀.coeff 0
    let B₀ : ℤ := g₀.coeff 0
    have hA₀ : A' = (p : ℤ) ^ (2 * k) * A₀ := by
      have := congrArg (fun P : ℤ[X] => P.coeff 0) hf₀
      simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] using this
    have hB₀ : B' = (p : ℤ) ^ (2 * k) * B₀ := by
      have := congrArg (fun P : ℤ[X] => P.coeff 0) hg₀
      simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] using this
    have hnot_both_dvd : ¬ ((p : ℤ) ∣ A₀ ∧ (p : ℤ) ∣ B₀) := by
      intro ⟨hA_p, hB_p⟩
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hf₀_C : f₀ = C A₀ := by
        ext i
        have hc := congrArg (fun P : ℤ[X] => P.coeff i) hf₀
        rw [Polynomial.coeff_C_mul] at hc
        by_cases hi : i = 0
        · subst hi; simp [A₀]
        · rw [Polynomial.coeff_C, if_neg hi] at hc
          rw [Polynomial.coeff_C, if_neg hi]
          exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ hp0)
      have hg₀_C : g₀ = C B₀ := by
        ext i
        have hc := congrArg (fun P : ℤ[X] => P.coeff i) hg₀
        rw [Polynomial.coeff_C_mul] at hc
        by_cases hi : i = 0
        · subst hi; simp [B₀]
        · rw [Polynomial.coeff_C, if_neg hi] at hc
          rw [Polynomial.coeff_C, if_neg hi]
          exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ hp0)
      rcases hprim with hf0_nz | hg0_nz
      · apply hf0_nz; rw [hf₀_C, Polynomial.map_C]
        have : (A₀ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A₀ p).mpr hA_p
        change C (A₀ : ZMod p) = 0; rw [this, map_zero]
      · apply hg0_nz; rw [hg₀_C, Polynomial.map_C]
        have : (B₀ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B₀ p).mpr hB_p
        change C (B₀ : ZMod p) = 0; rw [this, map_zero]
    let m₀ : ℤ := A₀ ^ 2 - D * B₀ ^ 2
    have hm₀_ndvd : ¬ (p : ℤ) ∣ m₀ := by
      intro hm_p
      have hmod : (A₀ : ZMod p) ^ 2 - (D : ZMod p) * (B₀ : ZMod p) ^ 2 = 0 := by
        have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd m₀ p).mpr hm_p
        simpa only [m₀, Int.cast_sub, Int.cast_pow, Int.cast_mul] using h1
      by_cases hB0 : (B₀ : ZMod p) = 0
      · rw [hB0, zero_pow (by decide), mul_zero, sub_zero] at hmod
        have hA0 : (A₀ : ZMod p) = 0 := sq_eq_zero_iff.mp hmod
        exact hnot_both_dvd
          ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd A₀ p).mp hA0,
           (ZMod.intCast_zmod_eq_zero_iff_dvd B₀ p).mp hB0⟩
      · refine hsq_mod ((A₀ : ZMod p) / (B₀ : ZMod p)) ?_
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hB0)]
        linear_combination hmod
    let z : M := (A₀ : M) + (B₀ : M) * ω
    let u : M := (p : M) ^ k / (n : M)
    have hczu : c = z * u ^ 2 := by
      have hnM_ne : (n : M) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
      apply mul_left_cancel₀ (pow_ne_zero 2 hnM_ne)
      rw [hc_eq_M, hA₀, hB₀]
      simp only [z, u, div_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp [hnM_ne]
      rw [← pow_mul]; ring
    have hz_mem : z ∈ integralClosure ℤ M :=
      (integralClosure ℤ M).add_mem (hInt_mem A₀)
        ((integralClosure ℤ M).mul_mem (hInt_mem B₀) hω_int)
    let O := integralClosure ℤ M
    let zO : O := ⟨z, hz_mem⟩
    let zbarO : O := ⟨(A₀ : M) - (B₀ : M) * ω,
      O.sub_mem (hInt_mem A₀) (O.mul_mem (hInt_mem B₀) hω_int)⟩
    have hzzbar : zO * zbarO = (m₀ : O) := by
      apply Subtype.ext
      change ((A₀ : M) + (B₀ : M) * ω) * ((A₀ : M) - (B₀ : M) * ω) = (m₀ : M)
      simp only [m₀, Int.cast_sub, Int.cast_pow, Int.cast_mul]
      linear_combination -(B₀ : M) ^ 2 * hω2
    refine ⟨z, u, hczu, hz_mem, ⊤, m₀.natAbs,
      fun h => hm₀_ndvd (Int.natCast_dvd.mpr h), by rw [sq, Ideal.top_mul]; exact le_top, ?_⟩
    rw [sq, Ideal.top_mul, Ideal.mul_top, Ideal.span_singleton_le_span_singleton]
    rcases Int.natAbs_eq m₀ with h | h
    · refine ⟨zbarO, ?_⟩
      have hm : (m₀ : O) = (m₀.natAbs : O) := by
        have := congrArg (Int.castRingHom O) h; simpa using this
      rw [← hm, ← hzzbar]
    · refine ⟨-zbarO, ?_⟩
      have hm : (m₀ : O) = -(m₀.natAbs : O) := by
        have := congrArg (Int.castRingHom O) h; simpa using this
      rw [mul_neg, hzzbar, hm, neg_neg]

end Arxiv200908622QuadConst

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro P hΔ g hcard hnot_rat φ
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
  -- Factor g = (X - C r) * q with q irreducible quadratic and q.eval r ≠ 0
  obtain ⟨r, hr_mem⟩ := Multiset.exists_mem_of_ne_zero (s := g.roots)
    (fun hc => by rw [hc] at hcard; simp at hcard)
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
      rw [hcard, Multiset.card_add, Polynomial.roots_X_sub_C, Multiset.card_singleton] at hc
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
    exact Arxiv200908622QuadConst.cubic_no_double_root hdisc r (-u.coeff 0) (by
      show g = (X - C r) ^ 2 * (X - C (-u.coeff 0))
      conv_lhs => rw [hg_fac, hu, hu_eq]
      ring)
  -- CRT RingEquiv ψ : AdjoinRoot g ≃+* K × AdjoinRoot q
  let _ : Fact (Irreducible q) := ⟨hq_irr⟩
  let M := AdjoinRoot q
  have : CharZero M := charZero_of_injective_algebraMap (AdjoinRoot.of q).injective
  let ev₁ : AdjoinRoot g →+* K :=
    AdjoinRoot.lift (RingHom.id K) r (by rw [Polynomial.eval₂_id]; exact hr)
  let ev₂ : AdjoinRoot g →+* M :=
    AdjoinRoot.lift (AdjoinRoot.of q) (AdjoinRoot.root q) (by
      change Polynomial.aeval (AdjoinRoot.root q) g = 0
      rw [hg_fac, map_mul, AdjoinRoot.aeval_eq (p := q), AdjoinRoot.mk_self, mul_zero])
  let toFun : AdjoinRoot g →+* K × M := RingHom.prod ev₁ ev₂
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
  let ψ : AdjoinRoot g ≃+* K × M := RingEquiv.ofBijective toFun hbij
  have hψ_of : ∀ x : K, ψ (AdjoinRoot.of g x) = (x, AdjoinRoot.of q x) := by
    intro x
    show toFun (AdjoinRoot.mk g (C x)) = (x, AdjoinRoot.mk q (C x))
    rw [htoFun_mk, Polynomial.eval_C]
  -- Extract a non-rational constant α ∈ M from hnot_rat!
  let ε : AdjoinRoot g := ψ.symm (1, 0)
  have hε_idem : ε * ε = ε := by
    apply ψ.injective; simp [ε, map_mul]
  have hε_ne0 : ε ≠ 0 := by
    intro h0; have := congrArg ψ h0; simp [ε] at this
  have hε_ne1 : ε ≠ 1 := by
    intro h1; have := congrArg ψ h1; simp [ε] at this
  have hex_nonrat : ∃ α : M, IsIntegral ℚ α ∧ ∀ s : ℚ, α ≠ (s : M) := by
    by_contra hall
    push Not at hall
    apply hnot_rat
    refine ⟨ε, hε_idem, hε_ne0, hε_ne1, ?_⟩
    intro c hc
    have hcK : IsIntegral ℚ (ψ c).1 :=
      Arxiv200908622QuadConst.isIntegral_map_of_ringHom ((RingHom.fst K M).comp ψ.toRingHom)
        (RingHom.ext_rat _ _) hc
    have hcM : IsIntegral ℚ (ψ c).2 :=
      Arxiv200908622QuadConst.isIntegral_map_of_ringHom ((RingHom.snd K M).comp ψ.toRingHom)
        (RingHom.ext_rat _ _) hc
    obtain ⟨q₁, hq₁⟩ := Arxiv200908622QuadConst.ratFunc_isIntegral_rat hcK
    obtain ⟨q₂, hq₂⟩ := hall (ψ c).2 hcM
    refine ⟨q₁, q₂, ?_⟩
    apply ψ.injective
    have hq1_ψ : ψ (algebraMap ℚ (AdjoinRoot g) q₁) = ((q₁ : K), (q₁ : M)) := by
      have hc1 : ((RingHom.fst K M).comp ψ.toRingHom).comp (algebraMap ℚ (AdjoinRoot g)) =
          algebraMap ℚ K := RingHom.ext_rat _ _
      have hc2 : ((RingHom.snd K M).comp ψ.toRingHom).comp (algebraMap ℚ (AdjoinRoot g)) =
          algebraMap ℚ M := RingHom.ext_rat _ _
      exact Prod.ext
        ((congrArg (fun f : ℚ →+* K => f q₁) hc1).trans (eq_ratCast _ _))
        ((congrArg (fun f : ℚ →+* M => f q₁) hc2).trans (eq_ratCast _ _))
    have hq2_ψ : ψ (algebraMap ℚ (AdjoinRoot g) q₂) = ((q₂ : K), (q₂ : M)) := by
      have hc1 : ((RingHom.fst K M).comp ψ.toRingHom).comp (algebraMap ℚ (AdjoinRoot g)) =
          algebraMap ℚ K := RingHom.ext_rat _ _
      have hc2 : ((RingHom.snd K M).comp ψ.toRingHom).comp (algebraMap ℚ (AdjoinRoot g)) =
          algebraMap ℚ M := RingHom.ext_rat _ _
      exact Prod.ext
        ((congrArg (fun f : ℚ →+* K => f q₂) hc1).trans (eq_ratCast _ _))
        ((congrArg (fun f : ℚ →+* M => f q₂) hc2).trans (eq_ratCast _ _))
    simp only [map_add, map_mul, map_sub, map_one, hq1_ψ, hq2_ψ, ε, RingEquiv.apply_symm_apply]
    ext
    · simp [hq₁]
    · simp [hq₂]
  obtain ⟨α, hα_rat, hα_nrat⟩ := hex_nonrat
  -- Explicit Galois conjugation on M = AdjoinRoot q sending θ ↦ -r - θ
  let θ : M := AdjoinRoot.root q
  have hθ2 : θ ^ 2 + AdjoinRoot.of q r * θ + AdjoinRoot.of q (r ^ 2 + (genericCurve P).a₄) = 0 := by
    have h1 := AdjoinRoot.eval₂_root q
    simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at h1
    exact h1
  let conj : M →+* M :=
    AdjoinRoot.lift (AdjoinRoot.of q) (-AdjoinRoot.of q r - θ) (by
      simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      linear_combination hθ2)
  have hconj_of : ∀ a : K, conj (AdjoinRoot.of q a) = AdjoinRoot.of q a :=
    fun a => AdjoinRoot.lift_of _
  have hconj_θ : conj θ = -AdjoinRoot.of q r - θ := AdjoinRoot.lift_root _
  have hM_basis_θ : ∀ x : M, ∃ a b : K, x = AdjoinRoot.of q a + AdjoinRoot.of q b * θ := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    let rem := f %ₘ q
    have hrem_mk : AdjoinRoot.mk q f = AdjoinRoot.mk q rem := by
      have hdiv := Polynomial.modByMonic_add_div f q
      have h1 := congrArg (AdjoinRoot.mk q) hdiv
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
      exact h1.symm
    have hrem_deg : rem.natDegree ≤ 1 := by
      by_cases hr0 : rem = 0
      · rw [hr0]; simp
      · have hlt := Polynomial.degree_modByMonic_lt f hq_mon
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hq_mon.ne_zero, hq_deg] at hlt
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
    have hrem_eq : rem = C (rem.coeff 1) * X + C (rem.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hrem_deg
    refine ⟨rem.coeff 0, rem.coeff 1, ?_⟩
    rw [hrem_mk]
    conv_lhs => rw [hrem_eq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    change AdjoinRoot.of q (rem.coeff 1) * θ + AdjoinRoot.of q (rem.coeff 0) = _
    ring
  -- Build ω = m * (2*α - t₀) with ω^2 = D ∈ ℤ \ {0}, D non-square in ℚ!
  obtain ⟨αa, αb, hα_eq⟩ := hM_basis_θ α
  have hconj_α : conj α = AdjoinRoot.of q αa + AdjoinRoot.of q αb * (-AdjoinRoot.of q r - θ) := by
    rw [hα_eq, map_add, map_mul, hconj_of, hconj_of, hconj_θ]
  have hα_tr_eq : α + conj α = AdjoinRoot.of q (2 * αa - r * αb) := by
    rw [hconj_α, hα_eq, map_sub, map_mul, map_mul, map_ofNat]; ring
  have hα_nm_eq : α * conj α = AdjoinRoot.of q (αa ^ 2 - r * αa * αb + (r ^ 2 + (genericCurve P).a₄) * αb ^ 2) := by
    rw [hconj_α, hα_eq, map_add, map_sub, map_pow, map_mul, map_mul, map_mul, map_pow]
    linear_combination -(AdjoinRoot.of q αb ^ 2) * hθ2
  have hconj_α_rat : IsIntegral ℚ (conj α) :=
    Arxiv200908622QuadConst.isIntegral_map_of_ringHom conj (RingHom.ext_rat _ _) hα_rat
  have hpull_K : ∀ t : K, IsIntegral ℚ (AdjoinRoot.of q t) → IsIntegral ℚ t := by
    intro t ⟨Q, hQ_mon, hQ_ev⟩
    refine ⟨Q, hQ_mon, ?_⟩
    apply (AdjoinRoot.of q).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hc' : (AdjoinRoot.of q).comp (algebraMap ℚ K) = algebraMap ℚ M := RingHom.ext_rat _ _
    rwa [hc']
  obtain ⟨t₀, ht₀⟩ := Arxiv200908622QuadConst.ratFunc_isIntegral_rat
    (hpull_K _ (by rw [← hα_tr_eq]; exact hα_rat.add hconj_α_rat))
  obtain ⟨n₀, hn₀⟩ := Arxiv200908622QuadConst.ratFunc_isIntegral_rat
    (hpull_K _ (by rw [← hα_nm_eq]; exact hα_rat.mul hconj_α_rat))
  let δ : ℚ := t₀ ^ 2 - 4 * n₀
  let m : ℕ := δ.den
  let D : ℤ := δ.num * (m : ℤ)
  let ω : M := (m : M) * (2 * α - (t₀ : M))
  have hα_quad : α ^ 2 - (t₀ : M) * α + (n₀ : M) = 0 := by
    have htM : α + conj α = (t₀ : M) := by
      rw [hα_tr_eq, ht₀, map_ratCast]
    have hnM : α * conj α = (n₀ : M) := by
      rw [hα_nm_eq, hn₀, map_ratCast]
    linear_combination α * htM - hnM
  have hω2 : ω ^ 2 = (D : M) := by
    have hδ_mul : (m : ℚ) ^ 2 * δ = (D : ℚ) := by
      simp only [D, m, Int.cast_mul, Int.cast_natCast]
      have h1 := Rat.mul_den_eq_num δ
      linear_combination (δ.den : ℚ) * h1
    have hδM := congrArg (Rat.cast (K := M)) hδ_mul
    simp only [δ, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub,
      Rat.cast_ofNat, Rat.cast_intCast] at hδM
    simp only [ω]
    linear_combination 4 * (m : M) ^ 2 * hα_quad + hδM
  have hD_nsq_rat : ∀ s : ℚ, s ^ 2 ≠ (D : ℚ) := by
    intro s hs
    have hωs : (ω - (s : M)) * (ω + (s : M)) = 0 := by
      have hsM := congrArg (Rat.cast (K := M)) hs
      simp only [Rat.cast_pow, Rat.cast_intCast] at hsM
      linear_combination hω2 - hsM
    have hm_ne : (m : M) ≠ 0 := Nat.cast_ne_zero.mpr δ.den_nz
    have h2_ne : (2 : M) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hωs with h1 | h2
    · apply hα_nrat ((t₀ + s / (m : ℚ)) / 2)
      have h2m : (2 : M) * (m : M) ≠ 0 := mul_ne_zero h2_ne hm_ne
      apply mul_left_cancel₀ h2m
      simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
      have hmul : (2 : M) * (m : M) * (((t₀ : M) + (s : M) / (m : M)) / 2) = (m : M) * (t₀ : M) + (s : M) := by
        rw [mul_comm (2 : M) (m : M), mul_assoc, mul_div_cancel₀ _ h2_ne, mul_add, mul_div_cancel₀ _ hm_ne]
      rw [hmul]
      simp only [ω] at h1
      linear_combination h1
    · apply hα_nrat ((t₀ - s / (m : ℚ)) / 2)
      have h2m : (2 : M) * (m : M) ≠ 0 := mul_ne_zero h2_ne hm_ne
      apply mul_left_cancel₀ h2m
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
      have hmul : (2 : M) * (m : M) * (((t₀ : M) - (s : M) / (m : M)) / 2) = (m : M) * (t₀ : M) - (s : M) := by
        rw [mul_comm (2 : M) (m : M), mul_assoc, mul_div_cancel₀ _ h2_ne, mul_sub, mul_div_cancel₀ _ hm_ne]
      rw [hmul]
      simp only [ω] at h2
      linear_combination h2
  have hD_ne : D ≠ 0 := fun h0 => hD_nsq_rat 0 (by simp [h0])
  have hconj_ω : conj ω = -ω := by
    have htM : α + conj α = (t₀ : M) := by
      rw [hα_tr_eq, ht₀, map_ratCast]
    dsimp only [ω]
    rw [map_mul, map_sub, map_mul, map_natCast, map_ofNat, map_ratCast]
    linear_combination 2 * (m : M) * htM
  have hM_basis_ω : ∀ x : M, ∃ a b : K, x = algebraMap K M a + algebraMap K M b * ω := by
    obtain ⟨ωa, ωb, hω_ab⟩ := hM_basis_θ ω
    have hωb_ne : ωb ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, add_zero] at hω_ab
      have hωa2 : ωa ^ 2 = (D : K) := by
        apply (AdjoinRoot.of q).injective
        rw [map_pow, ← hω_ab, hω2, map_intCast]
      have hωa_rat : IsIntegral ℚ ωa := by
        refine ⟨X ^ 2 - C (D : ℚ), by monicity!, ?_⟩
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        have : algebraMap ℚ K (D : ℚ) = (D : K) := by simp
        rw [this, hωa2, sub_self]
      obtain ⟨s, rfl⟩ := Arxiv200908622QuadConst.ratFunc_isIntegral_rat hωa_rat
      exact hD_nsq_rat s ((algebraMap ℚ K).injective (by rw [map_pow, eq_ratCast, eq_ratCast]; simpa using hωa2))
    intro x
    obtain ⟨xa, xb, hx_ab⟩ := hM_basis_θ x
    refine ⟨xa - xb * ωa / ωb, xb / ωb, ?_⟩
    change x = AdjoinRoot.of q (xa - xb * ωa / ωb) + AdjoinRoot.of q (xb / ωb) * ω
    rw [hx_ab, hω_ab, map_sub, map_div₀, map_mul, map_div₀]
    have hωbM : AdjoinRoot.of q ωb ≠ 0 := fun h0 =>
      hωb_ne ((AdjoinRoot.of q).injective (h0.trans (map_zero _).symm))
    field_simp [hωbM]; ring
  -- Take N₂ = 2 * D.natAbs!
  refine ⟨2 * D.natAbs, Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hD_ne), ?_⟩
  intro c hc_rat hc_unit p hp hp_ndvd e e' v b hee' hb hint_e hint_e' hcev
  have hp2 : p ≠ 2 := fun h2 => hp_ndvd (by rw [h2]; exact dvd_mul_right 2 _)
  have hD_ndvd : ¬ (p : ℤ) ∣ D := fun hD =>
    hp_ndvd (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hD) 2)
  -- Project to K and M via ψ
  let ιK : ℤ[X] →+* K :=
    (algebraMap ℚ[X] K).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let ιM : ℤ[X] →+* M := (AdjoinRoot.of q).comp ιK
  have hψ_φ_1 : ((RingHom.fst K M).comp ψ.toRingHom).comp φ = ιK :=
    RingHom.ext fun f => by change (ψ (AdjoinRoot.of g (ιK f))).1 = ιK f; rw [hψ_of]
  have hψ_φ_2 : ((RingHom.snd K M).comp ψ.toRingHom).comp φ = ιM :=
    RingHom.ext fun f => by change (ψ (AdjoinRoot.of g (ιK f))).2 = AdjoinRoot.of q (ιK f); rw [hψ_of]
  -- Component 1 (K = RatFunc ℚ):
  have hc1_rat : IsIntegral ℚ (ψ c).1 :=
    Arxiv200908622QuadConst.isIntegral_map_of_ringHom ((RingHom.fst K M).comp ψ.toRingHom)
      (RingHom.ext_rat _ _) hc_rat
  obtain ⟨q₁, hq₁⟩ := Arxiv200908622QuadConst.ratFunc_isIntegral_rat hc1_rat
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    have hu1 : IsUnit (ψ c).1 := hc_unit.map ((RingHom.fst K M).comp ψ.toRingHom)
    rw [hq₁, h0, Rat.cast_zero] at hu1
    exact hu1.ne_zero rfl
  have he1_int : ιK.IsIntegralElem (ιK b * (ψ e).1) := by
    have h1 := Arxiv200908622QuadConst.isIntegralElem_map φ ((RingHom.fst K M).comp ψ.toRingHom) hint_e
    have hEq : ((RingHom.fst K M).comp ψ.toRingHom) (φ b * e) = ιK b * (ψ e).1 := by
      rw [map_mul]; congr 1; exact congrArg (fun f : ℤ[X] →+* K => f b) hψ_φ_1
    rwa [hψ_φ_1, hEq] at h1
  have he1'_int : ιK.IsIntegralElem (ιK b * (ψ e').1) := by
    have h1 := Arxiv200908622QuadConst.isIntegralElem_map φ ((RingHom.fst K M).comp ψ.toRingHom) hint_e'
    have hEq : ((RingHom.fst K M).comp ψ.toRingHom) (φ b * e') = ιK b * (ψ e').1 := by
      rw [map_mul]; congr 1; exact congrArg (fun f : ℤ[X] →+* K => f b) hψ_φ_1
    rwa [hψ_φ_1, hEq] at h1
  have hcev1 : (q₁ : K) = (ψ e).1 * (ψ v).1 ^ 2 := by
    rw [← hq₁]; have := congrArg (fun x => (ψ x).1) hcev; simpa [map_mul, map_pow] using this
  have hee1 : (ψ e).1 * (ψ e').1 = 1 := by
    have := congrArg (fun x => (ψ x).1) hee'; simpa [map_mul, map_one] using this
  obtain ⟨zK, uK, hzK_ndvd, hq1_eq⟩ :=
    Arxiv200908622QuadConst.coord_factor_even hp hq₁_ne hee1 hb he1_int he1'_int hcev1
  -- Component 2 (M = AdjoinRoot q):
  have hc2_rat : IsIntegral ℚ (ψ c).2 :=
    Arxiv200908622QuadConst.isIntegral_map_of_ringHom ((RingHom.snd K M).comp ψ.toRingHom)
      (RingHom.ext_rat _ _) hc_rat
  have hc2_ne : (ψ c).2 ≠ 0 :=
    (hc_unit.map ((RingHom.snd K M).comp ψ.toRingHom)).ne_zero
  have he2_int : ιM.IsIntegralElem (ιM b * (ψ e).2) := by
    have h1 := Arxiv200908622QuadConst.isIntegralElem_map φ ((RingHom.snd K M).comp ψ.toRingHom) hint_e
    have hEq : ((RingHom.snd K M).comp ψ.toRingHom) (φ b * e) = ιM b * (ψ e).2 := by
      rw [map_mul]; congr 1; exact congrArg (fun f : ℤ[X] →+* M => f b) hψ_φ_2
    rwa [hψ_φ_2, hEq] at h1
  have he2'_int : ιM.IsIntegralElem (ιM b * (ψ e').2) := by
    have h1 := Arxiv200908622QuadConst.isIntegralElem_map φ ((RingHom.snd K M).comp ψ.toRingHom) hint_e'
    have hEq : ((RingHom.snd K M).comp ψ.toRingHom) (φ b * e') = ιM b * (ψ e').2 := by
      rw [map_mul]; congr 1; exact congrArg (fun f : ℤ[X] →+* M => f b) hψ_φ_2
    rwa [hψ_φ_2, hEq] at h1
  have hcev2 : (ψ c).2 = (ψ e).2 * (ψ v).2 ^ 2 := by
    have := congrArg (fun x => (ψ x).2) hcev; simpa [map_mul, map_pow] using this
  have hee2 : (ψ e).2 * (ψ e').2 = 1 := by
    have := congrArg (fun x => (ψ x).2) hee'; simpa [map_mul, map_one] using this
  obtain ⟨zM, uM, hc2_eq, hzM_mem, aM, dM, hdM_ndvd, hle1M, hle2M⟩ :=
    Arxiv200908622QuadConst.quad_factor_ideal D hD_ne hD_nsq_rat ω hω2 hM_basis_ω
      ⟨conj, hconj_of, hconj_ω⟩ hp hp2 hD_ndvd hc2_rat hc2_ne hee2 hb he2_int he2'_int hcev2
  -- Combine K and M back across ψ.symm : K × M ≃+* AdjoinRoot g!
  have hmap_int : ∀ x : AdjoinRoot g,
      x ∈ integralClosure ℤ (AdjoinRoot g) ↔
      (ψ x).1 ∈ integralClosure ℤ K ∧ (ψ x).2 ∈ integralClosure ℤ M := by
    intro x
    constructor
    · intro hx
      exact ⟨Arxiv200908622QuadConst.isIntegral_map_of_ringHom ((RingHom.fst K M).comp ψ.toRingHom)
        (RingHom.ext_int _ _) hx,
        Arxiv200908622QuadConst.isIntegral_map_of_ringHom ((RingHom.snd K M).comp ψ.toRingHom)
        (RingHom.ext_int _ _) hx⟩
    · rintro ⟨⟨Q₁, hQ₁_mon, hQ₁_ev⟩, ⟨Q₂, hQ₂_mon, hQ₂_ev⟩⟩
      refine ⟨Q₁ * Q₂, hQ₁_mon.mul hQ₂_mon, ?_⟩
      apply ψ.injective
      change ψ.toRingHom ((Q₁ * Q₂).eval₂ (algebraMap ℤ (AdjoinRoot g)) x) = ψ.toRingHom 0
      rw [map_zero, Polynomial.eval₂_mul, map_mul]
      have hfst : ((RingHom.fst K M).comp ψ.toRingHom).comp (algebraMap ℤ (AdjoinRoot g)) =
          algebraMap ℤ K := RingHom.ext_int _ _
      have hsnd : ((RingHom.snd K M).comp ψ.toRingHom).comp (algebraMap ℤ (AdjoinRoot g)) =
          algebraMap ℤ M := RingHom.ext_int _ _
      ext
      · change (ψ.toRingHom (Q₁.eval₂ (algebraMap ℤ (AdjoinRoot g)) x)).1 * _ = 0
        have h1 : (ψ.toRingHom (Q₁.eval₂ (algebraMap ℤ (AdjoinRoot g)) x)).1 =
            Q₁.eval₂ (algebraMap ℤ K) (ψ x).1 := by
          change ((RingHom.fst K M).comp ψ.toRingHom) (Q₁.eval₂ _ _) = _
          rw [Polynomial.hom_eval₂, hfst]; rfl
        rw [h1, hQ₁_ev, zero_mul]
      · change _ * (ψ.toRingHom (Q₂.eval₂ (algebraMap ℤ (AdjoinRoot g)) x)).2 = 0
        have h2 : (ψ.toRingHom (Q₂.eval₂ (algebraMap ℤ (AdjoinRoot g)) x)).2 =
            Q₂.eval₂ (algebraMap ℤ M) (ψ x).2 := by
          change ((RingHom.snd K M).comp ψ.toRingHom) (Q₂.eval₂ _ _) = _
          rw [Polynomial.hom_eval₂, hsnd]; rfl
        rw [h2, hQ₂_ev, mul_zero]
  let eO : integralClosure ℤ (AdjoinRoot g) ≃+* integralClosure ℤ K × integralClosure ℤ M :=
    { toFun := fun x => (⟨(ψ x.1).1, ((hmap_int x.1).mp x.2).1⟩, ⟨(ψ x.1).2, ((hmap_int x.1).mp x.2).2⟩)
      invFun := fun y => ⟨ψ.symm (y.1.1, y.2.1), (hmap_int _).mpr (by simp [y.1.2, y.2.2])⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      map_mul' := fun x y => Prod.ext (Subtype.ext (by simp [map_mul])) (Subtype.ext (by simp [map_mul]))
      map_add' := fun x y => Prod.ext (Subtype.ext (by simp [map_add])) (Subtype.ext (by simp [map_add])) }
  let z : AdjoinRoot g := ψ.symm ((zK : K), zM)
  let u : AdjoinRoot g := ψ.symm ((uK : K), uM)
  have hczu : c = z * u ^ 2 := by
    apply ψ.injective
    simp only [z, u, map_mul, map_pow, RingEquiv.apply_symm_apply]
    refine Prod.ext ?_ hc2_eq
    rw [hq₁, hq1_eq, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]; rfl
  have hzK_mem : (zK : K) ∈ integralClosure ℤ K := isIntegral_intCast zK
  have hz_mem : z ∈ integralClosure ℤ (AdjoinRoot g) :=
    (hmap_int z).mpr (by simp [z, hzK_mem, hzM_mem])
  let dK : ℕ := zK.natAbs
  have hdK_ndvd : ¬ p ∣ dK := fun h => hzK_ndvd (Int.natCast_dvd.mpr h)
  let d : ℕ := dK * dM
  have hd_ndvd : ¬ p ∣ d := fun h => (hp.dvd_mul.mp h).elim hdK_ndvd hdM_ndvd
  let aProd : Ideal (integralClosure ℤ K × integralClosure ℤ M) := Ideal.prod ⊤ aM
  let a : Ideal (integralClosure ℤ (AdjoinRoot g)) := aProd.map eO.symm.toRingHom
  have hprod_sq : aProd ^ 2 = Ideal.prod (⊤ : Ideal (integralClosure ℤ K)) (aM ^ 2) := by
    rw [sq, sq]
    ext ⟨x₁, x₂⟩
    constructor
    · intro hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · rintro ⟨r₁, r₂⟩ hr ⟨s₁, s₂⟩ hs
        exact ⟨trivial, Ideal.mul_mem_mul hr.2 hs.2⟩
      · intro u₁ u₂ hu₁ hu₂
        exact ⟨trivial, (aM * aM).add_mem hu₁.2 hu₂.2⟩
    · rintro ⟨_, hx₂⟩
      have h1 : (x₁, (0 : integralClosure ℤ M)) ∈ aProd * aProd := by
        have h1a : (x₁, (0 : integralClosure ℤ M)) ∈ aProd := ⟨trivial, aM.zero_mem⟩
        have h1b : ((1 : integralClosure ℤ K), (0 : integralClosure ℤ M)) ∈ aProd := ⟨trivial, aM.zero_mem⟩
        simpa using Ideal.mul_mem_mul h1a h1b
      have h2 : ∀ y ∈ aM * aM, ((0 : integralClosure ℤ K), y) ∈ aProd * aProd := fun y hy => by
        refine Submodule.mul_induction_on hy ?_ ?_
        · intro r hr s hs
          have hr' : ((0 : integralClosure ℤ K), r) ∈ aProd := ⟨trivial, hr⟩
          have hs' : ((0 : integralClosure ℤ K), s) ∈ aProd := ⟨trivial, hs⟩
          simpa using Ideal.mul_mem_mul hr' hs'
        · intro u₁ u₂ hu₁ hu₂; simpa using (aProd * aProd).add_mem hu₁ hu₂
      simpa using (aProd * aProd).add_mem h1 (h2 x₂ hx₂)
  have hle1_prod : Ideal.span {((d : integralClosure ℤ K), (d : integralClosure ℤ M))} *
      Ideal.span {(⟨(zK : K), hzK_mem⟩, ⟨zM, hzM_mem⟩)} ≤ aProd ^ 2 := by
    rw [hprod_sq, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    refine ⟨trivial, ?_⟩
    have hm : (dM : integralClosure ℤ M) * ⟨zM, hzM_mem⟩ ∈ aM ^ 2 :=
      hle1M (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.subset_span (Set.mem_singleton _)))
    change (d : integralClosure ℤ M) * ⟨zM, hzM_mem⟩ ∈ aM ^ 2
    have hEq : (d : integralClosure ℤ M) * ⟨zM, hzM_mem⟩ =
        (dK : integralClosure ℤ M) * ((dM : integralClosure ℤ M) * ⟨zM, hzM_mem⟩) := by
      simp only [d, Nat.cast_mul]; ring
    rw [hEq]; exact (aM ^ 2).mul_mem_left _ hm
  have hle2_prod : Ideal.span {((d : integralClosure ℤ K), (d : integralClosure ℤ M))} * aProd ^ 2 ≤
      Ideal.span {(⟨(zK : K), hzK_mem⟩, ⟨zM, hzM_mem⟩)} := by
    rw [hprod_sq]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · rintro ⟨r₁, r₂⟩ hr ⟨s₁, s₂⟩ hs
      obtain ⟨⟨q₁, q₂⟩, hq⟩ := Ideal.mem_span_singleton.mp hr
      have hr1 : r₁ = (d : integralClosure ℤ K) * q₁ := congrArg Prod.fst hq
      have hr2 : r₂ = (d : integralClosure ℤ M) * q₂ := congrArg Prod.snd hq
      rw [Ideal.mem_span_singleton]
      -- First coordinate: dK = ± zK
      have h1 : ∃ t₁ : integralClosure ℤ K, r₁ * s₁ = ⟨(zK : K), hzK_mem⟩ * t₁ := by
        rcases Int.natAbs_eq zK with h | h
        · refine ⟨(dM : integralClosure ℤ K) * q₁ * s₁, ?_⟩
          have hzK_eq : (⟨(zK : K), hzK_mem⟩ : integralClosure ℤ K) = (dK : integralClosure ℤ K) := by
            apply Subtype.ext; change (zK : K) = (dK : K)
            have := congrArg (Int.castRingHom K) h; simpa [dK] using this
          rw [hr1, hzK_eq]; simp only [d, Nat.cast_mul]; ring
        · refine ⟨-((dM : integralClosure ℤ K) * q₁ * s₁), ?_⟩
          have hzK_eq : (⟨(zK : K), hzK_mem⟩ : integralClosure ℤ K) = -(dK : integralClosure ℤ K) := by
            apply Subtype.ext; change (zK : K) = -(dK : K)
            have := congrArg (Int.castRingHom K) h; simpa [dK] using this
          rw [hr1, hzK_eq]; simp only [d, Nat.cast_mul]; ring
      -- Second coordinate: dM * s₂ ∈ span {zM}
      have h2 : ∃ t₂ : integralClosure ℤ M, r₂ * s₂ = ⟨zM, hzM_mem⟩ * t₂ := by
        have hm : (dM : integralClosure ℤ M) * s₂ ∈ Ideal.span {(⟨zM, hzM_mem⟩ : integralClosure ℤ M)} :=
          hle2M (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hs.2)
        obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp hm
        refine ⟨(dK : integralClosure ℤ M) * q₂ * w₂, ?_⟩
        rw [hr2]; simp only [d, Nat.cast_mul]
        linear_combination (dK : integralClosure ℤ M) * q₂ * hw₂
      obtain ⟨t₁, ht₁⟩ := h1
      obtain ⟨t₂, ht₂⟩ := h2
      exact ⟨(t₁, t₂), Prod.ext ht₁ ht₂⟩
    · intro u₁ u₂ hu₁ hu₂; exact (Ideal.span _).add_mem hu₁ hu₂
  refine ⟨z, u, hczu, hz_mem, a, d, hd_ndvd, ?_, ?_⟩
  · have hm := Ideal.map_mono (f := eO.symm.toRingHom) hle1_prod
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow] at hm
    have h1 : eO.symm.toRingHom ((d : integralClosure ℤ K), (d : integralClosure ℤ M)) =
        (d : integralClosure ℤ (AdjoinRoot g)) := by
      change eO.symm (d : integralClosure ℤ K × integralClosure ℤ M) = _
      exact map_natCast eO.symm d
    have h2 : eO.symm.toRingHom (⟨(zK : K), hzK_mem⟩, ⟨zM, hzM_mem⟩) = ⟨z, hz_mem⟩ := by
      apply Subtype.ext; rfl
    rwa [h1, h2] at hm
  · have hm := Ideal.map_mono (f := eO.symm.toRingHom) hle2_prod
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.map_pow] at hm
    have h1 : eO.symm.toRingHom ((d : integralClosure ℤ K), (d : integralClosure ℤ M)) =
        (d : integralClosure ℤ (AdjoinRoot g)) := by
      change eO.symm (d : integralClosure ℤ K × integralClosure ℤ M) = _
      exact map_natCast eO.symm d
    have h2 : eO.symm.toRingHom (⟨(zK : K), hzK_mem⟩, ⟨zM, hzM_mem⟩) = ⟨z, hz_mem⟩ := by
      apply Subtype.ext; rfl
    rwa [h1, h2] at hm

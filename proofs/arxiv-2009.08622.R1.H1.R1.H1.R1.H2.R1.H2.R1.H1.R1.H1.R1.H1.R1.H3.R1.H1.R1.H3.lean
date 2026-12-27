import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

open Polynomial
open OMA.S_arxiv_2009_08622

namespace Arxiv200908622SplitCubic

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

private lemma cubic_three_distinct_roots {A B : RatFunc ℚ}
    (hdisc : -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0)
    (hcard : 2 ≤ (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots.card) :
    ∃ r₁ r₂ r₃ : RatFunc ℚ,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  let g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B
  have hg_mon : g.Monic := by
    show (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).Monic; monicity!
  have hg_ne : g ≠ 0 := hg_mon.ne_zero
  have hne1 : g.roots ≠ 0 := fun h0 => by rw [h0] at hcard; simp at hcard
  obtain ⟨r₁, hr₁_mem⟩ := Multiset.exists_mem_of_ne_zero hne1
  have hr₁ : g.IsRoot r₁ := (Polynomial.mem_roots hg_ne).mp hr₁_mem
  have hr₁_eq : r₁ ^ 3 + A * r₁ + B = 0 := by simpa [g, Polynomial.IsRoot] using hr₁
  have hB_eq : B = -(r₁ ^ 3 + A * r₁) := by linear_combination hr₁_eq
  let q : (RatFunc ℚ)[X] := X ^ 2 + C r₁ * X + C (r₁ ^ 2 + A)
  have hg_fac1 : g = (X - C r₁) * q := by
    show X ^ 3 + C A * X + C B = (X - C r₁) * (X ^ 2 + C r₁ * X + C (r₁ ^ 2 + A))
    rw [hB_eq]; simp only [map_neg, map_add, map_mul, map_pow]; ring
  have hroots1 : g.roots = {r₁} + q.roots := by
    rw [hg_fac1, Polynomial.roots_mul (by rw [← hg_fac1]; exact hg_ne), Polynomial.roots_X_sub_C]
  have hq_card : 1 ≤ q.roots.card := by
    have := congrArg Multiset.card hroots1; rw [Multiset.card_add, Multiset.card_singleton] at this
    change 2 ≤ g.roots.card at hcard
    omega
  have hq_ne : q ≠ 0 := fun h0 => hg_ne (by rw [hg_fac1, h0, mul_zero])
  have hne2 : q.roots ≠ 0 := fun h0 => by rw [h0] at hq_card; simp at hq_card
  obtain ⟨r₂, hr₂_mem⟩ := Multiset.exists_mem_of_ne_zero hne2
  have hr₂ : q.IsRoot r₂ := (Polynomial.mem_roots hq_ne).mp hr₂_mem
  have hr₂_eq : r₂ ^ 2 + r₁ * r₂ + (r₁ ^ 2 + A) = 0 := by simpa [q, Polynomial.IsRoot] using hr₂
  let r₃ : RatFunc ℚ := -(r₁ + r₂)
  have hq_fac : q = (X - C r₂) * (X - C r₃) := by
    have hA_eq : A = -(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by linear_combination hr₂_eq
    show X ^ 2 + C r₁ * X + C (r₁ ^ 2 + A) = (X - C r₂) * (X - C (-(r₁ + r₂)))
    rw [hA_eq]; simp only [map_neg, map_add, map_mul, map_pow]; ring
  have hg_fac : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [hg_fac1, hq_fac, mul_assoc]
  have hno_double : ∀ a b : RatFunc ℚ, g = (X - C a) ^ 2 * (X - C b) → False := by
    intro a b hdb
    have hexp : (X - C a) ^ 2 * (X - C b) =
        X ^ 3 - C (2 * a + b) * X ^ 2 + C (a ^ 2 + 2 * a * b) * X - C (a ^ 2 * b) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hexp] at hdb
    have hc2 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 2) hdb
    have hc1 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 1) hdb
    have hc0 := congrArg (fun p : (RatFunc ℚ)[X] => p.coeff 0) hdb
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    have hb_eq : b = -2 * a := by linear_combination hc2
    have hA_eq : A = -3 * a ^ 2 := by rw [hc1, hb_eq]; ring
    have hB_eq' : B = 2 * a ^ 3 := by rw [hc0, hb_eq]; ring
    apply hdisc
    rw [hA_eq, hB_eq']; ring
  refine ⟨r₁, r₂, r₃, ?_, ?_, ?_, hg_fac⟩
  · intro h; apply hno_double r₁ r₃; rw [hg_fac, ← h]; ring
  · intro h; apply hno_double r₁ r₂; rw [hg_fac, ← h]; ring
  · intro h; apply hno_double r₂ r₁; rw [hg_fac, ← h]; ring

end Arxiv200908622SplitCubic

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro P hΔ g hcard φ
  let K := RatFunc ℚ
  let L := AdjoinRoot g
  let ι : ℤ[X] →+* K :=
    (algebraMap ℚ[X] K).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hdisc : -16 * (4 * (genericCurve P).a₄ ^ 3 + 27 * (genericCurve P).a₆ ^ 2) ≠ 0 := by
    have hΔ_eq : (genericCurve P).Δ =
        -16 * (4 * (genericCurve P).a₄ ^ 3 + 27 * (genericCurve P).a₆ ^ 2) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve]
      ring
    rwa [← hΔ_eq]
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hg_fac0⟩ :=
    Arxiv200908622SplitCubic.cubic_three_distinct_roots hdisc hcard
  have hg_fac : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := hg_fac0
  have hr₁ : g.eval r₁ = 0 := by rw [hg_fac]; simp
  have hr₂ : g.eval r₂ = 0 := by rw [hg_fac]; simp
  have hr₃ : g.eval r₃ = 0 := by rw [hg_fac]; simp
  let ev₁ : L →+* K := AdjoinRoot.lift (RingHom.id K) r₁ (by rw [Polynomial.eval₂_id]; exact hr₁)
  let ev₂ : L →+* K := AdjoinRoot.lift (RingHom.id K) r₂ (by rw [Polynomial.eval₂_id]; exact hr₂)
  let ev₃ : L →+* K := AdjoinRoot.lift (RingHom.id K) r₃ (by rw [Polynomial.eval₂_id]; exact hr₃)
  let toFun : L →+* K × K × K := RingHom.prod ev₁ (RingHom.prod ev₂ ev₃)
  have htoFun_mk : ∀ f : K[X], toFun (AdjoinRoot.mk g f) = (f.eval r₁, f.eval r₂, f.eval r₃) := by
    intro f
    show (ev₁ (AdjoinRoot.mk g f), ev₂ (AdjoinRoot.mk g f), ev₃ (AdjoinRoot.mk g f)) = _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id
    · exact (AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id
    · exact (AdjoinRoot.lift_mk _ f).trans Polynomial.eval₂_id
  have htoFun_of : ∀ x : K, toFun (AdjoinRoot.of g x) = (x, x, x) := by
    intro x
    change toFun (AdjoinRoot.mk g (C x)) = (x, x, x)
    rw [htoFun_mk]; simp
  have htoFun_bij : Function.Bijective toFun := by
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
        have h1 : (r₃ - r₁) * (r₃ - r₂) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
        have : ((r₃ - r₁) * (r₃ - r₂)) * f₂.eval r₃ = 0 := by linear_combination -this
        exact (mul_eq_zero.mp this).resolve_left h1
      obtain ⟨f₃, hf₃_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hf₂_r3
      have hdiv : g ∣ f := ⟨f₃, by
        have hg' : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := hg_fac
        rw [hf₁_eq, hf₂_eq, hf₃_eq, hg']; ring⟩
      have hmk0 : AdjoinRoot.mk g f = 0 := (AdjoinRoot.mk_eq_zero).mpr hdiv
      rw [hmk0] at hf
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
      · simp [L₁, L₂, L₃]; field_simp [hd1]
      · simp [L₁, L₂, L₃]; field_simp [hd2]
      · simp [L₁, L₂, L₃]; field_simp [hd3]
  let ψ : L ≃+* K × K × K := RingEquiv.ofBijective toFun htoFun_bij
  -- Now take N₂ = 1!
  refine ⟨1, Nat.one_pos, ?_⟩
  intro c hc_int hc_unit p hp _ e e' v b hee' hb hintE hintE' hc_eq
  -- Extract coordinates of c, e, e', v via ψ
  have hev_int_rat : ∀ f : L →+* K, IsIntegral ℚ (f c) := by
    intro f
    obtain ⟨Q, hQ_mon, hQ_ev⟩ := hc_int
    refine ⟨Q, hQ_mon, ?_⟩
    have h1 := congrArg f hQ_ev
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hcomp : f.comp (algebraMap ℚ L) = algebraMap ℚ K :=
      RingHom.ext_rat (f.comp (algebraMap ℚ L)) (algebraMap ℚ K)
    rw [hcomp] at h1
    exact h1
  obtain ⟨q₁, hq₁_eq⟩ := Arxiv200908622SplitCubic.ratFunc_isIntegral_rat (hev_int_rat ev₁)
  obtain ⟨q₂, hq₂_eq⟩ := Arxiv200908622SplitCubic.ratFunc_isIntegral_rat (hev_int_rat ev₂)
  obtain ⟨q₃, hq₃_eq⟩ := Arxiv200908622SplitCubic.ratFunc_isIntegral_rat (hev_int_rat ev₃)
  have hq_ne : ∀ f : L →+* K, ∀ q : ℚ, f c = (q : K) → q ≠ 0 := by
    intro f q hfq h0
    obtain ⟨c', hc'⟩ := hc_unit.exists_right_inv
    have h1 := congrArg f hc'
    rw [map_mul, map_one, hfq, h0, Rat.cast_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hq₁_ne : q₁ ≠ 0 := hq_ne ev₁ q₁ hq₁_eq
  have hq₂_ne : q₂ ≠ 0 := hq_ne ev₂ q₂ hq₂_eq
  have hq₃_ne : q₃ ≠ 0 := hq_ne ev₃ q₃ hq₃_eq
  have hproj : ∀ (f : L →+* K), (∀ x : K, f (AdjoinRoot.of g x) = x) →
      ∀ (q : ℚ), f c = (q : K) → q ≠ 0 →
      ∃ (z : ℤ) (u : ℚ), ¬ (p : ℤ) ∣ z ∧ q = (z : ℚ) * u ^ 2 := by
    intro f hf_of q hfq hqne
    have hf_phi : f.comp φ = ι := RingHom.ext fun x => hf_of (ι x)
    have h_int : ∀ x : L, φ.IsIntegralElem (φ b * x) → ι.IsIntegralElem (ι b * f x) := by
      intro x ⟨Q, hQ_mon, hQ_ev⟩
      refine ⟨Q, hQ_mon, ?_⟩
      have h1 := congrArg f hQ_ev
      rw [map_zero, Polynomial.hom_eval₂, hf_phi, map_mul] at h1
      have hfb : f (φ b) = ι b := congrArg (fun h : ℤ[X] →+* K => h b) hf_phi
      rwa [hfb] at h1
    have hf_ee' : f e * f e' = 1 := by rw [← map_mul, hee', map_one]
    have hf_eq : (q : K) = f e * (f v) ^ 2 := by
      rw [← hfq, hc_eq, map_mul, map_pow]
    exact Arxiv200908622SplitCubic.coord_factor_even hp hqne hf_ee' hb
      (h_int e hintE) (h_int e' hintE') hf_eq
  have hev₁_of : ∀ x : K, ev₁ (AdjoinRoot.of g x) = x := fun x => congrArg Prod.fst (htoFun_of x)
  have hev₂_of : ∀ x : K, ev₂ (AdjoinRoot.of g x) = x := fun x => congrArg (fun t => t.2.1) (htoFun_of x)
  have hev₃_of : ∀ x : K, ev₃ (AdjoinRoot.of g x) = x := fun x => congrArg (fun t => t.2.2) (htoFun_of x)
  obtain ⟨z₁, u₁, hz₁_ndvd, hq₁_fac⟩ := hproj ev₁ hev₁_of q₁ hq₁_eq hq₁_ne
  obtain ⟨z₂, u₂, hz₂_ndvd, hq₂_fac⟩ := hproj ev₂ hev₂_of q₂ hq₂_eq hq₂_ne
  obtain ⟨z₃, u₃, hz₃_ndvd, hq₃_fac⟩ := hproj ev₃ hev₃_of q₃ hq₃_eq hq₃_ne
  -- Helper: any element whose ψ-image is in ℤ³ belongs to integralClosure ℤ L
  have hmem_O : ∀ (a₁ a₂ a₃ : ℤ),
      ψ.symm ((a₁ : K), (a₂ : K), (a₃ : K)) ∈ integralClosure ℤ L := by
    intro a₁ a₂ a₃
    set w := ψ.symm ((a₁ : K), (a₂ : K), (a₃ : K))
    let Q : ℤ[X] := (X - C a₁) * (X - C a₂) * (X - C a₃)
    have hQ_mon : Q.Monic := by
      show ((X - C a₁) * (X - C a₂) * (X - C a₃) : ℤ[X]).Monic
      exact ((Polynomial.monic_X_sub_C a₁).mul (Polynomial.monic_X_sub_C a₂)).mul
        (Polynomial.monic_X_sub_C a₃)
    refine ⟨Q, hQ_mon, ?_⟩
    apply ψ.injective
    rw [map_zero]
    change ψ.toRingHom (eval₂ (algebraMap ℤ L) w Q) = 0
    rw [Polynomial.hom_eval₂]
    have hw : ψ.toRingHom w = ((a₁ : K), (a₂ : K), (a₃ : K)) := ψ.apply_symm_apply _
    rw [hw]
    have hcomp : ψ.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ (K × K × K) :=
      RingHom.ext_int _ _
    rw [hcomp]
    simp only [Q, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    ext <;> simp
  let z : L := ψ.symm ((z₁ : K), (z₂ : K), (z₃ : K))
  let u : L := ψ.symm ((u₁ : K), (u₂ : K), (u₃ : K))
  have hc_zu : c = z * u ^ 2 := by
    apply ψ.injective
    rw [map_mul, map_pow, ψ.apply_symm_apply, ψ.apply_symm_apply]
    have hψc : ψ c = ((q₁ : K), (q₂ : K), (q₃ : K)) := by
      show (ev₁ c, ev₂ c, ev₃ c) = _
      rw [hq₁_eq, hq₂_eq, hq₃_eq]
    rw [hψc]
    have hcast : ∀ (n : ℤ) (r : ℚ) (q : ℚ), q = (n : ℚ) * r ^ 2 →
        (q : K) = (n : K) * (r : K) ^ 2 := by
      intro n r q hq
      have := congrArg (Rat.cast (K := K)) hq
      simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] using this
    exact Prod.ext (hcast z₁ u₁ q₁ hq₁_fac)
      (Prod.ext (hcast z₂ u₂ q₂ hq₂_fac) (hcast z₃ u₃ q₃ hq₃_fac))
  have hz_O : z ∈ integralClosure ℤ L := hmem_O z₁ z₂ z₃
  let s : ℤ := if 0 ≤ z₁ * z₂ * z₃ then 1 else -1
  let d : ℕ := (z₁ * z₂ * z₃).natAbs
  have hd_eq : (d : ℤ) = s * (z₁ * z₂ * z₃) := by
    simp only [d, s]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · rw [neg_one_mul]; exact Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)
  have hd_ndvd : ¬ p ∣ d := by
    intro hdvd
    have hdvd_int : (p : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr hdvd
    rw [hd_eq] at hdvd_int
    have hprod : (p : ℤ) ∣ z₁ * z₂ * z₃ := by
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_prime_int.dvd_or_dvd hdvd_int with hs | hrest
      · exfalso
        have hs1 : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
        rcases hs1 with hs1 | hs1
        · rw [hs1] at hs; exact hp_prime_int.not_isUnit (isUnit_of_dvd_one hs)
        · rw [hs1] at hs; exact hp_prime_int.not_isUnit (isUnit_of_dvd_one (dvd_neg.mp hs))
      · exact hrest
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_prime_int.dvd_or_dvd hprod with h12 | h3
    · rcases hp_prime_int.dvd_or_dvd h12 with h1 | h2
      · exact hz₁_ndvd h1
      · exact hz₂_ndvd h2
    · exact hz₃_ndvd h3
  let w : L := ψ.symm (((s * z₂ * z₃ : ℤ) : K), ((s * z₁ * z₃ : ℤ) : K), ((s * z₁ * z₂ : ℤ) : K))
  have hw_O : w ∈ integralClosure ℤ L := hmem_O (s * z₂ * z₃) (s * z₁ * z₃) (s * z₁ * z₂)
  have hzw : (⟨z, hz_O⟩ : integralClosure ℤ L) * ⟨w, hw_O⟩ = (d : integralClosure ℤ L) := by
    apply Subtype.ext
    change z * w = (d : L)
    apply ψ.injective
    rw [map_mul, ψ.apply_symm_apply, ψ.apply_symm_apply, map_natCast]
    have hdK : ((d : ℕ) : RatFunc ℚ) =
        (s : RatFunc ℚ) * (z₁ : RatFunc ℚ) * (z₂ : RatFunc ℚ) * (z₃ : RatFunc ℚ) := by
      have := congrArg (Int.cast (R := RatFunc ℚ)) hd_eq
      rw [Int.cast_natCast, Int.cast_mul, Int.cast_mul, Int.cast_mul] at this
      linear_combination this
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast, hdK]
      change (_ : RatFunc ℚ) * ((_ * _ * _ : ℤ) : RatFunc ℚ) = _
      rw [Int.cast_mul, Int.cast_mul]
      ring)
  refine ⟨z, u, hc_zu, hz_O, (⊤ : Ideal (integralClosure ℤ L)), d, hd_ndvd, ?_, ?_⟩
  · rw [Ideal.top_pow]; exact le_top
  · rw [Ideal.top_pow, Ideal.mul_top, Ideal.span_singleton_le_span_singleton]
    exact ⟨⟨w, hw_O⟩, hzw.symm⟩

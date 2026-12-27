import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Polynomial

namespace Arxiv200908622GaussParity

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
        rw [hk_def]
        exact Finset.inf'_le _ hi
      have hne : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      exact (padicValInt_dvd_iff_le' hne).mpr hle
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact dvd_zero _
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
      · intro j hj
        exact if_neg (fun hji : j = i => hi (hji ▸ hj))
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
      refine ⟨m, ?_⟩
      rw [hc i₀, ← hgi₀, hm, pow_succ, mul_assoc]
    have hle := (padicValInt_dvd_iff_le' hi₀_ne).mp hpk1
    rw [← hi₀_eq, ← hk_def] at hle
    omega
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
    rw [hfg]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero m hp0)) hg0
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf0
  have h1 : m ≤ gpVal p f := by
    simp only [gpVal, dif_pos hsupp]
    refine Finset.le_inf' hsupp _ fun i hi => ?_
    have hne : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    apply (padicValInt_dvd_iff_le' hne).mp
    rw [hfg, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  have h2 : gpVal p f ≤ m := by
    have hex : ∃ i : ℕ, ¬ (p : ℤ) ∣ g.coeff i := by
      by_contra hall
      push Not at hall
      apply hg
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hall i
    obtain ⟨i, hi⟩ := hex
    have hgi_ne : g.coeff i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero _)
    have hfi_ne : f.coeff i ≠ 0 := by
      rw [hfg, Polynomial.coeff_C_mul]
      exact mul_ne_zero (pow_ne_zero m hp0) hgi_ne
    have hfi_mem : i ∈ f.support := Polynomial.mem_support_iff.mpr hfi_ne
    have hle : gpVal p f ≤ padicValInt p (f.coeff i) := by
      simp only [gpVal, dif_pos hsupp]
      exact Finset.inf'_le _ hfi_mem
    have hval_eq : padicValInt p (f.coeff i) = m := by
      rw [hfg, Polynomial.coeff_C_mul, padicValInt.mul (pow_ne_zero m hp0) hgi_ne,
        padicValInt_pow' hp0 m, padicValInt.self (Fact.out : p.Prime).one_lt]
      have hgi0 : padicValInt p (g.coeff i) = 0 := by
        by_contra hne0
        have hpos : 1 ≤ padicValInt p (g.coeff i) := Nat.one_le_iff_ne_zero.mpr hne0
        have hdvd := (padicValInt_dvd_iff_le' hgi_ne).mpr hpos
        rw [pow_one] at hdvd
        exact hi hdvd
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
    rw [pow_add, map_mul]
    ring
  have hmul_nz : (g₁ * g₂).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_mul]
    exact mul_ne_zero hg₁_nz hg₂_nz
  exact gpVal_eq_of_prim hmul_eq hmul_nz

private lemma gpVal_pow {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0) (k : ℕ) :
    gpVal p (f ^ k) = k * gpVal p f := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact gpVal_eq_zero_of_map_ne_zero (by simp)
  | succ k ih =>
    rw [pow_succ, gpVal_mul (pow_ne_zero k hf) hf, ih, add_mul, one_mul]

private lemma gpVal_sub_of_lt {p : ℕ} [Fact p.Prime] {f₁ f₂ : ℤ[X]}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hlt : gpVal p f₁ < gpVal p f₂) :
    f₁ - f₂ ≠ 0 ∧ gpVal p (f₁ - f₂) = gpVal p f₁ := by
  obtain ⟨g₁, hg₁_eq, hg₁_nz⟩ := exists_prim_factor (p := p) hf₁
  obtain ⟨g₂, hg₂_eq, _⟩ := exists_prim_factor (p := p) hf₂
  set k := gpVal p f₁
  set d := gpVal p f₂ - gpVal p f₁
  have hd_pos : 1 ≤ d := by omega
  have hpow : (p : ℤ) ^ gpVal p f₂ = (p : ℤ) ^ k * (p : ℤ) ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
  let g := g₁ - C ((p : ℤ) ^ d) * g₂
  have hsub_eq : f₁ - f₂ = C ((p : ℤ) ^ k) * g := by
    rw [hg₁_eq, hg₂_eq, hpow, map_mul]
    simp only [g]
    ring
  have hg_nz : g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    have hpd0 : (C ((p : ℤ) ^ d)).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_C]
      have hd0 : d ≠ 0 := by omega
      have : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ d) = 0 := by
        simp [hd0]
      rw [this, map_zero]
    simp only [g, Polynomial.map_sub, Polynomial.map_mul, hpd0, zero_mul, sub_zero]
    exact hg₁_nz
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hg0 : g ≠ 0 := fun h0 => hg_nz (by rw [h0, Polynomial.map_zero])
  exact ⟨by rw [hsub_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero k hp0)) hg0,
    gpVal_eq_of_prim hsub_eq hg_nz⟩

private lemma gpVal_neg {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0) :
    gpVal p (-f) = gpVal p f := by
  obtain ⟨g, hg_eq, hg_nz⟩ := exists_prim_factor (p := p) hf
  have hneg : -f = C ((p : ℤ) ^ gpVal p f) * (-g) := by rw [mul_neg, ← hg_eq]
  have hgnz : (-g).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_neg]; exact neg_ne_zero.mpr hg_nz
  exact gpVal_eq_of_prim hneg hgnz

private lemma ratFunc_common_denom (x y : RatFunc ℚ) :
    let ι : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ∃ (X₀ Y₀ D : ℤ[X]), D ≠ 0 ∧ x * ι D = ι X₀ ∧ y * ι D = ι Y₀ := by
  intro ι
  have hrepr : ∀ z : RatFunc ℚ, ∃ (N D : ℤ[X]), D ≠ 0 ∧ z * ι D = ι N := by
    intro z
    obtain ⟨⟨nQ, ⟨dQ, hdQ⟩⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℚ[X]) z
    have hdQ_ne : dQ ≠ 0 := nonZeroDivisors.ne_zero hdQ
    have hclear : ∀ u : ℚ[X], ∃ (m : ℕ), 0 < m ∧ ∃ uZ : ℤ[X],
        uZ.map (Int.castRingHom ℚ) = C (m : ℚ) * u := by
      intro u
      let m : ℕ := ∏ i ∈ u.support, (u.coeff i).den
      have hm_pos : 0 < m := Finset.prod_pos fun i _ => (u.coeff i).pos
      let uZ : ℤ[X] := ∑ i ∈ u.support, monomial i ((u.coeff i).num * ((m / (u.coeff i).den : ℕ) : ℤ))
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
        intro j hj
        exact if_neg (fun hji : j = i => hi (hji ▸ hj))
    obtain ⟨m₁, hm₁, nZ, hnZ⟩ := hclear nQ
    obtain ⟨m₂, hm₂, dZ, hdZ⟩ := hclear dQ
    refine ⟨C (m₂ : ℤ) * nZ, C (m₁ : ℤ) * dZ, ?_, ?_⟩
    · have hdZ0 : dZ ≠ 0 := fun h0 => by
        rw [h0, Polynomial.map_zero] at hdZ
        have hm₂q : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
        exact hdQ_ne ((mul_eq_zero.mp hdZ.symm).resolve_left (Polynomial.C_ne_zero.mpr hm₂q))
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr hm₁.ne')) hdZ0
    · have hzk : z * algebraMap ℚ[X] (RatFunc ℚ) dQ = algebraMap ℚ[X] (RatFunc ℚ) nQ := by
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
  obtain ⟨Nx, Dx, hDx, hx⟩ := hrepr x
  obtain ⟨Ny, Dy, hDy, hy⟩ := hrepr y
  refine ⟨Nx * Dy, Ny * Dx, Dx * Dy, mul_ne_zero hDx hDy, ?_, ?_⟩
  · rw [map_mul, ← mul_assoc, hx, map_mul]
  · rw [map_mul, mul_comm (ι Dx), ← mul_assoc, hy, map_mul]

end Arxiv200908622GaussParity

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro p hp hp2 r₀ A₀ hD₀ q₁ hq₁ x y b F₁ F₂ F₃ hb r A hr hA hQ0 h1 h2 h3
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
  have hq₁_cast : (q₁ : RatFunc ℚ) * ι (C (q₁.den : ℤ)) = ι (C q₁.num) := by
    rw [hι_C, hι_C]
    have hq : q₁ * ((q₁.den : ℤ) : ℚ) = (q₁.num : ℚ) := by
      simp [Rat.mul_den_eq_num]
    have hq' := congrArg (Rat.cast (K := RatFunc ℚ)) hq
    rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast] at hq'
    exact hq'
  have hqn_ne : q₁.num ≠ 0 := Rat.num_ne_zero.mpr hq₁
  have hqd_ne : (q₁.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q₁.den_nz
  have hb_ne : b ≠ 0 := fun h0 => hb (by rw [h0, Polynomial.map_zero])
  have hD₀_ne : -3 * r₀ ^ 2 - 4 * A₀ ≠ 0 := fun h0 => hD₀ (by rw [h0, Polynomial.map_zero])
  obtain ⟨X₀, Y₀, D, hD_ne, hxD, hyD⟩ := Arxiv200908622GaussParity.ratFunc_common_denom x y
  set Q₀ : ℤ[X] := X₀ ^ 2 - r₀ * X₀ * Y₀ + (r₀ ^ 2 + A₀) * Y₀ ^ 2
  set U₀ : ℤ[X] := 2 * X₀ - r₀ * Y₀
  have hιD_ne : ι D ≠ 0 := fun h0 => hD_ne (hι_inj (h0.trans (map_zero ι).symm))
  have hQ_eq : (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) * ι D ^ 2 = ι Q₀ := by
    rw [← hr, ← hA]
    change (x ^ 2 - ι r₀ * x * y + (ι r₀ ^ 2 + ι A₀) * y ^ 2) * ι D ^ 2 =
      ι (X₀ ^ 2 - r₀ * X₀ * Y₀ + (r₀ ^ 2 + A₀) * Y₀ ^ 2)
    simp only [map_add, map_sub, map_mul, map_pow]
    linear_combination (x * ι D + ι X₀) * hxD - ι r₀ * (y * ι D) * hxD - ι r₀ * ι X₀ * hyD +
      (ι r₀ ^ 2 + ι A₀) * (y * ι D + ι Y₀) * hyD
  have hU_eq : (2 * x - r * y) * ι D = ι U₀ := by
    rw [← hr]
    change (2 * x - ι r₀ * y) * ι D = ι (2 * X₀ - r₀ * Y₀)
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination 2 * hxD - ι r₀ * hyD
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ_eq
    exact mul_ne_zero hQ0 (pow_ne_zero 2 hιD_ne) hQ_eq
  have hF₁F₂ : b ^ 4 = F₁ * F₂ := by
    apply hι_inj
    have hq₁_K : (q₁ : RatFunc ℚ) ≠ 0 := Rat.cast_ne_zero.mpr hq₁
    have hmul : (ι b ^ 2 * (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2) *
        (ι b ^ 2 * (q₁ : RatFunc ℚ) ^ 2) =
        ((q₁ : RatFunc ℚ) ^ 2 * ι F₁) *
        ((x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 * ι F₂) := by
      change ι b ^ 2 * (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 =
        (q₁ : RatFunc ℚ) ^ 2 * ι F₁ at h1
      change ι b ^ 2 * (q₁ : RatFunc ℚ) ^ 2 =
        (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 * ι F₂ at h2
      rw [h1, h2]
    have hcancel : (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 * (q₁ : RatFunc ℚ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hQ0) (pow_ne_zero 2 hq₁_K)
    apply mul_left_cancel₀ hcancel
    simp only [map_mul, map_pow]
    linear_combination hmul
  have hF₁_nz : F₁.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    have h4 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hF₁F₂
    rw [Polynomial.map_pow, Polynomial.map_mul, h0, zero_mul] at h4
    exact pow_ne_zero 4 hb h4
  have hF₁_ne : F₁ ≠ 0 := fun h0 => hF₁_nz (by rw [h0, Polynomial.map_zero])
  have heq1_Z : C ((q₁.den : ℤ) ^ 2) * b ^ 2 * Q₀ ^ 2 = C (q₁.num ^ 2) * D ^ 4 * F₁ := by
    apply hι_inj
    simp only [map_mul, map_pow, hι_C]
    have h1' : ι b ^ 2 * ι Q₀ ^ 2 = (q₁ : RatFunc ℚ) ^ 2 * ι D ^ 4 * ι F₁ := by
      rw [← hQ_eq]
      change ι b ^ 2 * (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 =
        (q₁ : RatFunc ℚ) ^ 2 * ι F₁ at h1
      linear_combination ι D ^ 4 * h1
    have hq2 : (q₁ : RatFunc ℚ) ^ 2 * ((q₁.den : ℤ) : RatFunc ℚ) ^ 2 = (q₁.num : RatFunc ℚ) ^ 2 := by
      have := congrArg (fun t : RatFunc ℚ => t ^ 2) hq₁_cast
      rw [mul_pow, hι_C, hι_C] at this
      exact this
    linear_combination ((q₁.den : ℤ) : RatFunc ℚ) ^ 2 * h1' + ι D ^ 4 * ι F₁ * hq2
  have heq3_Z : C (q₁.den : ℤ) * b * (U₀ ^ 2 - 2 * Q₀) = C q₁.num * D ^ 2 * F₃ := by
    apply hι_inj
    simp only [map_mul, map_sub, map_pow, map_ofNat, hι_C]
    have h3' : ι b * (ι U₀ ^ 2 - 2 * ι Q₀) = (q₁ : RatFunc ℚ) * ι D ^ 2 * ι F₃ := by
      rw [← hU_eq, ← hQ_eq]
      change ι b * ((2 * x - r * y) ^ 2 - 2 * (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2)) =
        (q₁ : RatFunc ℚ) * ι F₃ at h3
      linear_combination ι D ^ 2 * h3
    have hq1' : (q₁ : RatFunc ℚ) * ((q₁.den : ℤ) : RatFunc ℚ) = (q₁.num : RatFunc ℚ) := by
      simpa [hι_C] using hq₁_cast
    linear_combination ((q₁.den : ℤ) : RatFunc ℚ) * h3' + ι D ^ 2 * ι F₃ * hq1'
  -- Compute gpVal of heq1_Z
  have hvb : Arxiv200908622GaussParity.gpVal p b = 0 :=
    Arxiv200908622GaussParity.gpVal_eq_zero_of_map_ne_zero hb
  have hvF₁ : Arxiv200908622GaussParity.gpVal p F₁ = 0 :=
    Arxiv200908622GaussParity.gpVal_eq_zero_of_map_ne_zero hF₁_nz
  have hvD₀ : Arxiv200908622GaussParity.gpVal p (-3 * r₀ ^ 2 - 4 * A₀) = 0 :=
    Arxiv200908622GaussParity.gpVal_eq_zero_of_map_ne_zero hD₀
  have hv2 : Arxiv200908622GaussParity.gpVal p (2 : ℤ[X]) = 0 := by
    apply Arxiv200908622GaussParity.gpVal_eq_zero_of_map_ne_zero
    intro h0
    have hc : ((2 : ℤ[X]).map (Int.castRingHom (ZMod p))).coeff 0 = 0 := by rw [h0]; simp
    have : ((2 : ℤ) : ZMod p) = 0 := by
      simpa [Polynomial.coeff_map, Int.coe_castRingHom] using hc
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    have hdvd : p ∣ 2 := Int.ofNat_dvd.mp this
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  have hv4 : Arxiv200908622GaussParity.gpVal p (4 : ℤ[X]) = 0 := by
    have h4 : (4 : ℤ[X]) = (2 : ℤ[X]) * (2 : ℤ[X]) := by norm_num
    rw [h4, Arxiv200908622GaussParity.gpVal_mul (by norm_num) (by norm_num), hv2]
  have hval1 : 2 * padicValInt p (q₁.den : ℤ) + 2 * Arxiv200908622GaussParity.gpVal p Q₀ =
      2 * padicValInt p q₁.num + 4 * Arxiv200908622GaussParity.gpVal p D := by
    have hl := congrArg (Arxiv200908622GaussParity.gpVal p) heq1_Z
    have hc1 : C ((q₁.den : ℤ) ^ 2) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hqd_ne)
    have hc2 : C (q₁.num ^ 2) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hqn_ne)
    rw [Arxiv200908622GaussParity.gpVal_mul (mul_ne_zero hc1 (pow_ne_zero 2 hb_ne)) (pow_ne_zero 2 hQ₀_ne),
      Arxiv200908622GaussParity.gpVal_mul hc1 (pow_ne_zero 2 hb_ne),
      Arxiv200908622GaussParity.gpVal_mul (mul_ne_zero hc2 (pow_ne_zero 4 hD_ne)) hF₁_ne,
      Arxiv200908622GaussParity.gpVal_mul hc2 (pow_ne_zero 4 hD_ne),
      Arxiv200908622GaussParity.gpVal_C (pow_ne_zero 2 hqd_ne),
      Arxiv200908622GaussParity.gpVal_C (pow_ne_zero 2 hqn_ne),
      Arxiv200908622GaussParity.gpVal_pow hb_ne 2,
      Arxiv200908622GaussParity.gpVal_pow hQ₀_ne 2,
      Arxiv200908622GaussParity.gpVal_pow hD_ne 4,
      hvb, hvF₁, sq, padicValInt.mul hqd_ne hqd_ne, sq, padicValInt.mul hqn_ne hqn_ne] at hl
    omega
  -- padicValRat p q₁ = padicValInt p q₁.num - padicValInt p q₁.den
  have hpadic_rat : padicValRat p q₁ =
      (padicValInt p q₁.num : ℤ) - (padicValInt p (q₁.den : ℤ) : ℤ) := by
    rw [padicValRat_def]
    simp [padicValInt]
  -- So padicValRat p q₁ = gpVal p Q₀ - 2 * gpVal p D (in ℤ), hence same parity as gpVal p Q₀!
  have hQ₀_even : Even (Arxiv200908622GaussParity.gpVal p Q₀) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2Q_ne : (2 : ℤ[X]) * Q₀ ≠ 0 := mul_ne_zero (by norm_num) hQ₀_ne
    have hv2Q : Arxiv200908622GaussParity.gpVal p ((2 : ℤ[X]) * Q₀) =
        Arxiv200908622GaussParity.gpVal p Q₀ := by
      rw [Arxiv200908622GaussParity.gpVal_mul (by norm_num) hQ₀_ne, hv2, zero_add]
    have h4Q_ne : (4 : ℤ[X]) * Q₀ ≠ 0 := mul_ne_zero (by norm_num) hQ₀_ne
    have hv4Q : Arxiv200908622GaussParity.gpVal p ((4 : ℤ[X]) * Q₀) =
        Arxiv200908622GaussParity.gpVal p Q₀ := by
      rw [Arxiv200908622GaussParity.gpVal_mul (by norm_num) hQ₀_ne, hv4, zero_add]
    have hU_gt : U₀ = 0 ∨ Arxiv200908622GaussParity.gpVal p Q₀ <
        Arxiv200908622GaussParity.gpVal p (U₀ ^ 2) := by
      by_cases hU0 : U₀ = 0
      · exact Or.inl hU0
      · right
        have hU2_even : Even (Arxiv200908622GaussParity.gpVal p (U₀ ^ 2)) := by
          rw [Arxiv200908622GaussParity.gpVal_pow hU0 2]
          exact even_two_mul _
        have hne_val : Arxiv200908622GaussParity.gpVal p (U₀ ^ 2) ≠
            Arxiv200908622GaussParity.gpVal p Q₀ := by
          intro heq; rw [heq] at hU2_even; exact Nat.not_even_iff_odd.mpr hodd hU2_even
        by_contra hnotlt
        have hlt : Arxiv200908622GaussParity.gpVal p (U₀ ^ 2) <
            Arxiv200908622GaussParity.gpVal p ((2 : ℤ[X]) * Q₀) := by rw [hv2Q]; omega
        obtain ⟨hsub_ne, hsub_val⟩ :=
          Arxiv200908622GaussParity.gpVal_sub_of_lt (pow_ne_zero 2 hU0) h2Q_ne hlt
        have hF₃_ne : F₃ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at heq3_Z
          have hnz : C (q₁.den : ℤ) * b * (U₀ ^ 2 - 2 * Q₀) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hqd_ne) hb_ne) hsub_ne
          exact hnz heq3_Z
        have hval3 := congrArg (Arxiv200908622GaussParity.gpVal p) heq3_Z
        rw [Arxiv200908622GaussParity.gpVal_mul
              (mul_ne_zero (Polynomial.C_ne_zero.mpr hqd_ne) hb_ne) hsub_ne,
            Arxiv200908622GaussParity.gpVal_mul (Polynomial.C_ne_zero.mpr hqd_ne) hb_ne,
            Arxiv200908622GaussParity.gpVal_mul
              (mul_ne_zero (Polynomial.C_ne_zero.mpr hqn_ne) (pow_ne_zero 2 hD_ne)) hF₃_ne,
            Arxiv200908622GaussParity.gpVal_mul (Polynomial.C_ne_zero.mpr hqn_ne) (pow_ne_zero 2 hD_ne),
            Arxiv200908622GaussParity.gpVal_C hqd_ne,
            Arxiv200908622GaussParity.gpVal_C hqn_ne,
            Arxiv200908622GaussParity.gpVal_pow hD_ne 2,
            hvb, hsub_val] at hval3
        omega
    -- Now use (-3 * r₀^2 - 4 * A₀) * Y₀^2 = U₀^2 - 4 * Q₀
    have hcomp : (-3 * r₀ ^ 2 - 4 * A₀) * Y₀ ^ 2 = U₀ ^ 2 - 4 * Q₀ := by
      simp only [U₀, Q₀]; ring
    have hY₀_ne : Y₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), mul_zero] at hcomp
      have hU2_eq : U₀ ^ 2 = (4 : ℤ[X]) * Q₀ := sub_eq_zero.mp hcomp.symm
      rcases hU_gt with hU0 | hgt
      · rw [hU0, zero_pow (by decide)] at hU2_eq; exact h4Q_ne hU2_eq.symm
      · rw [hU2_eq, hv4Q] at hgt; exact lt_irrefl _ hgt
    have hval_rhs : Arxiv200908622GaussParity.gpVal p (U₀ ^ 2 - 4 * Q₀) =
        Arxiv200908622GaussParity.gpVal p Q₀ := by
      rcases hU_gt with hU0 | hgt
      · rw [hU0, zero_pow (by decide), zero_sub,
          Arxiv200908622GaussParity.gpVal_neg h4Q_ne, hv4Q]
      · have hU0 : U₀ ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at hgt
          have : Arxiv200908622GaussParity.gpVal p (0 : ℤ[X]) = 0 := by simp [Arxiv200908622GaussParity.gpVal]
          omega
        have hlt' : Arxiv200908622GaussParity.gpVal p ((4 : ℤ[X]) * Q₀) <
            Arxiv200908622GaussParity.gpVal p (U₀ ^ 2) := by rw [hv4Q]; exact hgt
        obtain ⟨hne', hval'⟩ := Arxiv200908622GaussParity.gpVal_sub_of_lt h4Q_ne (pow_ne_zero 2 hU0) hlt'
        have hneg : U₀ ^ 2 - 4 * Q₀ = -((4 : ℤ[X]) * Q₀ - U₀ ^ 2) := by ring
        rw [hneg, Arxiv200908622GaussParity.gpVal_neg hne', hval', hv4Q]
    have hval_lhs : Arxiv200908622GaussParity.gpVal p ((-3 * r₀ ^ 2 - 4 * A₀) * Y₀ ^ 2) =
        2 * Arxiv200908622GaussParity.gpVal p Y₀ := by
      rw [Arxiv200908622GaussParity.gpVal_mul hD₀_ne (pow_ne_zero 2 hY₀_ne),
        Arxiv200908622GaussParity.gpVal_pow hY₀_ne 2, hvD₀, zero_add]
    have heq_val : 2 * Arxiv200908622GaussParity.gpVal p Y₀ =
        Arxiv200908622GaussParity.gpVal p Q₀ := by
      rw [← hval_lhs, hcomp, hval_rhs]
    have hev : Even (Arxiv200908622GaussParity.gpVal p Q₀) := by
      rw [← heq_val]; exact even_two_mul _
    exact Nat.not_even_iff_odd.mpr hodd hev
  obtain ⟨k, hk⟩ := hQ₀_even
  refine ⟨(k : ℤ) - (Arxiv200908622GaussParity.gpVal p D : ℤ), ?_⟩
  rw [hpadic_rat]
  omega

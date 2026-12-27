import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

-- Credit: @Pampasgras

/-! Conductor-primitive reduction and Cesaro explicit-formula split for the
non-exceptional Dirichlet character sum modulo 30r (prime r > 300, r = 1 mod 10,
X = (r / 2)^6).

Unconditionally proved in this reduction:
1. Parity elimination: every Dirichlet character mod 30r factors through 15r,
   so every non-principal character has conductor in {3, 5, 15, r, 3r, 5r, 15r}.
2. Conductor-primitive bijection: summing over non-principal characters mod 30r
   equals summing over primitive characters of conductors d in {3, 5, 15} union
   {r, 3r, 5r, 15r}.
3. Uniqueness of primitive quadratic characters: for every squarefree modulus d,
   there is at most one primitive quadratic character mod d (proved via cyclicity
   of (ZMod p)^x for prime factors p | d). This allows the single exceptional
   conductor d0 from H3 to be bounded directly by the parent's real-character
   hypothesis <= (1/4) X.
4. Imprimitive-to-primitive Cesaro difference bound: lifting a primitive character
   from d | 30r to 30r changes the Cesaro-weighted von Mangoldt sum by at most
   4 * log X.
5. Analytic margin: phi(30r) * (4 * log X + 10 * sqrt X) <= (1/100) X for all
   prime r > 300.

Remaining independent unconditional hypotheses:
- H1: fixed small-conductor bound (the 7 primitive characters of conductors 3, 5, 15)
      for all X >= 155^6, independent of r.
- H2: Cesaro explicit formula for a single primitive Dirichlet character mod d
      (d >= 3, X >= max(155^6, d^3)) expressing S_d(psi) in terms of the nontrivial
      zeros of L(s, psi) in 1/4 < Re(s) < 1 up to error 10 * sqrt X.
- H3: non-exceptional zero-sum bound over d in {r, 3r, 5r, 15r} omitting at most
      one exceptional real conductor d0. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

private theorem factorsThrough_odd_half {n m : ℕ} (hn : n = 2 * m) (hm : m % 2 = 1)
    (χ : DirichletCharacter ℂ n) : χ.FactorsThrough m := by
  subst hn
  have : NeZero (2 * m) := ⟨by omega⟩
  have hmd : m ∣ 2 * m := dvd_mul_left m 2
  refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hmd).mpr ?_
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  suffices h1 : u = 1 by rw [h1, map_one]
  apply Units.ext
  let a : ℕ := (u : ZMod (2 * m)).val
  have ha_cast : (a : ZMod (2 * m)) = (u : ZMod (2 * m)) := ZMod.natCast_zmod_val _
  have ha_lt : a < 2 * m := ZMod.val_lt _
  have ha_unit : IsUnit (a : ZMod (2 * m)) := ha_cast.symm ▸ u.isUnit
  have ha_cop : Nat.Coprime a (2 * m) := (ZMod.isUnit_iff_coprime a (2 * m)).mp ha_unit
  have ha_odd : a % 2 = 1 := by
    have h2 : Nat.Coprime a 2 := ha_cop.coprime_dvd_right (dvd_mul_right 2 m)
    by_contra hne
    have hmod : a % 2 = 0 := by omega
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero hmod
    have := Nat.dvd_gcd h2a (dvd_refl 2)
    rw [h2] at this
    omega
  have hu_val : ((ZMod.unitsMap hmd u : (ZMod m)ˣ) : ZMod m) = 1 := by
    rw [hu, Units.val_one]
  rw [ZMod.unitsMap_val, ← ha_cast, ZMod.cast_natCast hmd] at hu_val
  have ha_mod_m : a ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff a 1 m).mp (by simpa using hu_val)
  have h1_le : 1 ≤ a := by omega
  have hm_dvd : m ∣ a - 1 := (Nat.modEq_iff_dvd' h1_le).mp ha_mod_m.symm
  have h2_dvd : 2 ∣ a - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop2m : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd; omega
  have h2m_dvd : 2 * m ∣ a - 1 := hcop2m.mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
  have ha_eq : a = 1 := by
    rcases eq_or_ne (a - 1) 0 with h0 | hne
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h2m_dvd
      omega
  rw [← ha_cast, ha_eq, Nat.cast_one, Units.val_one]

private theorem conductor_mem_odd_divisors {r : ℕ} (hr : 300 < r) (hpr : r.Prime)
    (χ : DirichletCharacter ℂ (30 * r)) (hχ : χ ≠ 1) :
    χ.conductor ∈ ({3, 5, 15, r, 3 * r, 5 * r, 15 * r} : Finset ℕ) := by
  have : NeZero (30 * r) := ⟨by omega⟩
  have hr_odd : r % 2 = 1 := by
    rcases hpr.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h15r_odd : (15 * r) % 2 = 1 := by omega
  have hfac : χ.FactorsThrough (15 * r) :=
    factorsThrough_odd_half (by ring : 30 * r = 2 * (15 * r)) h15r_odd χ
  have hdvd : χ.conductor ∣ 15 * r :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfac
  have hne1 : χ.conductor ≠ 1 :=
    fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
  set d := χ.conductor
  have hd_pos : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  simp only [mem_insert, mem_singleton]
  by_cases hrd : r ∣ d
  · obtain ⟨k, hk⟩ := hrd
    have hk_dvd : k ∣ 15 := by
      have : r * k ∣ r * 15 := by simpa [hk, mul_comm] using hdvd
      exact (Nat.mul_dvd_mul_iff_left hpr.pos).mp this
    have hk_le : k ≤ 15 := Nat.le_of_dvd (by decide) hk_dvd
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; omega
      · exact h
    interval_cases k
    all_goals first
      | (right; right; right; left; omega)
      | (right; right; right; right; left; omega)
      | (right; right; right; right; right; left; omega)
      | (right; right; right; right; right; right; omega)
  · have hcop : Nat.Coprime d r := (hpr.coprime_iff_not_dvd.mpr hrd).symm
    have hd15 : d ∣ 15 := hcop.dvd_of_dvd_mul_right hdvd
    have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) hd15
    interval_cases d
    all_goals first
      | (left; rfl)
      | (right; left; rfl)
      | (right; right; left; rfl)
      | (exfalso; omega)

private lemma exists_primitive_of_conductor_eq {M d : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (hd : d ∣ M) (hcd : χ.conductor = d) :
    ∃ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive ∧ DirichletCharacter.changeLevel hd ψ = χ := by
  subst hcd
  exact ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

private theorem sum_ne_one_eq_sum_odd_conductors {r : ℕ} (hr : 300 < r) (hpr : r.Prime)
    (f : DirichletCharacter ℂ (30 * r) → ℝ) :
    ∑ χ : DirichletCharacter ℂ (30 * r), (if χ = 1 then (0 : ℝ) else f χ) =
    ∑ d ∈ ({3, 5, 15, r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
      if hd : d ∣ 30 * r then
        ∑ ψ : DirichletCharacter ℂ d,
          if ψ.IsPrimitive then f (DirichletCharacter.changeLevel hd ψ) else 0
      else 0 := by
  have : NeZero (30 * r) := ⟨by omega⟩
  trans (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (30 * r))).filter (fun χ => χ ≠ 1), f χ)
  · rw [sum_filter]
    refine sum_congr rfl fun χ _ => by split_ifs <;> simp_all
  have hmaps : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ (30 * r))).filter (fun χ => χ ≠ 1),
      χ.conductor ∈ ({3, 5, 15, r, 3 * r, 5 * r, 15 * r} : Finset ℕ) := by
    intro χ hχ
    exact conductor_mem_odd_divisors hr hpr χ (mem_filter.mp hχ).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun d hd_mem => ?_
  have hd_dvd : d ∣ 30 * r := by
    simp only [mem_insert, mem_singleton] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨10 * r, by ring⟩
    · exact ⟨6 * r, by ring⟩
    · exact ⟨2 * r, by ring⟩
    · exact ⟨30, by ring⟩
    · exact ⟨10, by ring⟩
    · exact ⟨6, by ring⟩
    · exact ⟨2, by ring⟩
  have hd_ne1 : d ≠ 1 := by
    simp only [mem_insert, mem_singleton] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [dif_pos hd_dvd]
  have hfilt :
      ∑ ψ : DirichletCharacter ℂ d,
        (if ψ.IsPrimitive then f (DirichletCharacter.changeLevel hd_dvd ψ) else 0) =
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive),
        f (DirichletCharacter.changeLevel hd_dvd ψ) := by
    rw [sum_filter]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (DirichletCharacter.changeLevel hd_dvd) ?_ ?_ ?_ ?_
  · intro ψ hψ
    have hprim : ψ.IsPrimitive := (mem_filter.mp hψ).2
    have hcond : (DirichletCharacter.changeLevel hd_dvd ψ).conductor = d := by
      rw [DirichletCharacter.conductor_changeLevel, hprim]
    have hne1 : DirichletCharacter.changeLevel hd_dvd ψ ≠ 1 := by
      intro h1
      rw [h1, DirichletCharacter.conductor_one] at hcond
      exact hd_ne1 hcond.symm
    simp [hne1, hcond]
  · intro ψ₁ _ ψ₂ _ heq
    exact DirichletCharacter.changeLevel_injective hd_dvd heq
  · intro χ hχ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hχ
    obtain ⟨ψ, hprim, hlift⟩ := exists_primitive_of_conductor_eq χ hd_dvd hχ.2
    exact ⟨ψ, by simp only [mem_coe, mem_filter, mem_univ, true_and]; exact hprim, hlift⟩
  · intro _ _; rfl

private theorem cyclic_quadratic_hom_unique {G : Type*} [Group G] [IsCyclic G]
    (f g : G →* ℂˣ) (hf2 : ∀ x, f x ^ 2 = 1) (hg2 : ∀ x, g x ^ 2 = 1)
    (hf : f ≠ 1) (hg : g ≠ 1) : f = g := by
  obtain ⟨u, hu⟩ := ‹IsCyclic G›
  have hval : ∀ h : G →* ℂˣ, (∀ x, h x ^ 2 = 1) → h ≠ 1 → h u = -1 := by
    intro h hh2 hhne
    have hsq : ((h u : ℂˣ) : ℂ) ^ 2 = 1 := by
      have := congrArg Units.val (hh2 u)
      simpa using this
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso
      apply hhne
      ext x
      obtain ⟨k, rfl⟩ := hu x
      have hu1 : h u = 1 := Units.ext (by simpa using h1)
      rw [map_zpow, hu1, one_zpow, MonoidHom.one_apply]
    · exact Units.ext hm1
  have hfu : f u = -1 := hval f hf2 hf
  have hgu : g u = -1 := hval g hg2 hg
  ext x
  obtain ⟨k, rfl⟩ := hu x
  rw [map_zpow, map_zpow, hfu, hgu]

private theorem primitive_quadratic_unique {d : ℕ} (hd_sf : Squarefree d)
    {ψ₁ ψ₂ : DirichletCharacter ℂ d}
    (hp₁ : ψ₁.IsPrimitive) (hq₁ : ψ₁ ^ 2 = 1)
    (hp₂ : ψ₂.IsPrimitive) (hq₂ : ψ₂ ^ 2 = 1) : ψ₁ = ψ₂ := by
  have hd_ne : d ≠ 0 := hd_sf.ne_zero
  have : NeZero d := ⟨hd_ne⟩
  set η : DirichletCharacter ℂ d := ψ₁ * ψ₂⁻¹
  suffices hη : η = 1 by
    calc ψ₁ = η * ψ₂ := by simp [η]
      _ = ψ₂ := by rw [hη, one_mul]
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one]
  by_contra hne1
  have hcd_pos : 0 < η.conductor := Nat.pos_of_ne_zero η.conductor_ne_zero
  set p := η.conductor.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hne1
  have hp_dvd_c : p ∣ η.conductor := Nat.minFac_dvd η.conductor
  have hp_dvd_d : p ∣ d := hp_dvd_c.trans η.conductor_dvd_level
  obtain ⟨m, hm_eq⟩ := hp_dvd_d
  have hcop_pm : Nat.Coprime p m := by
    refine hp_prime.coprime_iff_not_dvd.mpr fun hpm => ?_
    have hpp : p * p ∣ d := by
      obtain ⟨k, rfl⟩ := hpm
      exact ⟨k, by rw [hm_eq]; ring⟩
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hd_sf p hpp))
  have hpd : p ∣ d := ⟨m, hm_eq⟩
  have hmd : m ∣ d := ⟨p, by rw [hm_eq]; ring⟩
  let K : Subgroup (ZMod d)ˣ := (ZMod.unitsMap hmd).ker
  let φ : K →* (ZMod p)ˣ := (ZMod.unitsMap hpd).comp K.subtype
  have hφ_inj : Function.Injective φ := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    have hdiv : φ ⟨u₁ * u₂⁻¹, K.mul_mem hu₁ (K.inv_mem hu₂)⟩ = 1 := by
      have : (⟨u₁ * u₂⁻¹, K.mul_mem hu₁ (K.inv_mem hu₂)⟩ : K) = ⟨u₁, hu₁⟩ * ⟨u₂, hu₂⟩⁻¹ := rfl
      rw [this, map_mul, map_inv, heq, mul_inv_cancel]
    suffices h1 : u₁ * u₂⁻¹ = 1 from Subtype.ext (eq_of_mul_inv_eq_one h1)
    set u := u₁ * u₂⁻¹
    have huK : u ∈ K := K.mul_mem hu₁ (K.inv_mem hu₂)
    have hup : ZMod.unitsMap hpd u = 1 := hdiv
    have hum : ZMod.unitsMap hmd u = 1 := huK
    apply Units.ext
    let a : ℕ := (u : ZMod d).val
    have ha_cast : (a : ZMod d) = (u : ZMod d) := ZMod.natCast_zmod_val _
    have ha_lt : a < d := ZMod.val_lt _
    have hd_ge2 : 2 ≤ d := le_trans hp_prime.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hpd)
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hu0 : (u : ZMod d) = 0 := by rw [← ha_cast, ha0, Nat.cast_zero]
      have hnt : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
      exact u.ne_zero hu0
    have hmodeq_of : ∀ {k : ℕ} (hk : k ∣ d), ZMod.unitsMap hk u = 1 → k ∣ a - 1 := by
      intro k hk huk
      have hkv : ((ZMod.unitsMap hk u : (ZMod k)ˣ) : ZMod k) = 1 := by
        rw [huk, Units.val_one]
      rw [ZMod.unitsMap_val, ← ha_cast, ZMod.cast_natCast hk] at hkv
      have hmod : a ≡ 1 [MOD k] := (ZMod.natCast_eq_natCast_iff a 1 k).mp (by simpa using hkv)
      exact (Nat.modEq_iff_dvd' ha_pos).mp hmod.symm
    have hpa : p ∣ a - 1 := hmodeq_of hpd hup
    have hma : m ∣ a - 1 := hmodeq_of hmd hum
    have hda : d ∣ a - 1 := by rw [hm_eq]; exact hcop_pm.mul_dvd_of_dvd_of_dvd hpa hma
    have ha1 : a = 1 := by
      rcases eq_or_ne (a - 1) 0 with h0 | hne
      · omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hda
        omega
    rw [← ha_cast, ha1, Nat.cast_one, Units.val_one]
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcyc_rng : IsCyclic φ.range := Subgroup.isCyclic φ.range
  have : IsCyclic K := by
    obtain ⟨⟨y, x, rfl⟩, hgen⟩ := hcyc_rng
    refine ⟨x, fun z => ?_⟩
    obtain ⟨k, hk⟩ := hgen ⟨φ z, z, rfl⟩
    refine ⟨k, hφ_inj ?_⟩
    have hval := congrArg Subtype.val hk
    simpa [map_zpow] using hval
  let f₁ : K →* ℂˣ := ψ₁.toUnitHom.comp K.subtype
  let f₂ : K →* ℂˣ := ψ₂.toUnitHom.comp K.subtype
  have hsq : ∀ (ψ : DirichletCharacter ℂ d), ψ ^ 2 = 1 →
      ∀ x : K, (ψ.toUnitHom.comp K.subtype) x ^ 2 = 1 := by
    intro ψ hq x
    apply Units.ext
    simp only [MonoidHom.comp_apply, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
    have hval := congrArg (fun (χ : DirichletCharacter ℂ d) => χ (K.subtype x : ZMod d)) hq
    rw [ψ.pow_apply' two_ne_zero, MulChar.one_apply (K.subtype x).isUnit] at hval
    exact hval
  have hne : ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ.toUnitHom.comp K.subtype ≠ 1 := by
    intro ψ hprim h1
    have hker : K ≤ ψ.toUnitHom.ker := by
      intro u hu
      have := congrArg (fun f => f ⟨u, hu⟩) h1
      simpa [MonoidHom.mem_ker] using this
    have hfac : ψ.FactorsThrough m := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hmd).mpr hker
    have hdvd_m : ψ.conductor ∣ m := DirichletCharacter.conductor_dvd_of_mem_conductorSet ψ hfac
    rw [hprim] at hdvd_m
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at hm_eq; exact absurd hm_eq hd_ne
      · exact h
    have hle : d ≤ m := Nat.le_of_dvd hm_pos hdvd_m
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  have hf_eq : f₁ = f₂ :=
    cyclic_quadratic_hom_unique f₁ f₂ (hsq ψ₁ hq₁) (hsq ψ₂ hq₂) (hne ψ₁ hp₁) (hne ψ₂ hp₂)
  have hη_ker : K ≤ η.toUnitHom.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    have h1 : ψ₁.toUnitHom u = ψ₂.toUnitHom u := congrArg (fun f => f ⟨u, hu⟩) hf_eq
    have : η.toUnitHom u = ψ₁.toUnitHom u * (ψ₂.toUnitHom u)⁻¹ := by
      apply Units.ext
      simp only [Units.val_mul, MulChar.coe_toUnitHom, η, MulChar.mul_apply]
      have hinv : (((ψ₂.toUnitHom u)⁻¹ : ℂˣ) : ℂ) = ψ₂⁻¹ (u : ZMod d) := by
        apply mul_left_cancel₀ (Units.ne_zero (ψ₂.toUnitHom u))
        have hmul1 : ((ψ₂.toUnitHom u : ℂˣ) : ℂ) * (((ψ₂.toUnitHom u)⁻¹ : ℂˣ) : ℂ) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have hmul2 : ψ₂ (u : ZMod d) * ψ₂⁻¹ (u : ZMod d) = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
        simpa [MulChar.coe_toUnitHom] using hmul1.trans hmul2.symm
      rw [hinv]
    rw [this, h1, mul_inv_cancel]
  have hη_fac : η.FactorsThrough m :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hmd).mpr hη_ker
  have hη_dvd_m : η.conductor ∣ m :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet η hη_fac
  have hp_dvd_m : p ∣ m := hp_dvd_c.trans hη_dvd_m
  exact (hp_prime.coprime_iff_not_dvd.mp hcop_pm) hp_dvd_m

private theorem not_coprime_vonMangoldt_sum_le {r X : ℕ} (hpr : r.Prime) (hX : 2 ≤ X) :
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n ≤ 4 * Real.log (X : ℝ) := by
  have hprimes :
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n ≤
      ∑ p ∈ ({2, 3, 5, r} : Finset ℕ), ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
    have hmap : ∀ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
        Λ n ≤ ∑ p ∈ ({2, 3, 5, r} : Finset ℕ),
          if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnX⟩, hncop⟩
      by_cases hpp : IsPrimePow n
      · rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
        have hmin : n.minFac = p := by
          rw [← hpk, Nat.pow_minFac (by omega : k ≠ 0), hp.minFac_eq]
        have hp_dvd : p ∣ 30 * r := by
          by_contra hnd
          exact hncop (hpk ▸ (hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
        have hp_mem : p ∈ ({2, 3, 5, r} : Finset ℕ) := by
          have h30 : 30 * r = 2 * 3 * 5 * r := by ring
          rw [h30] at hp_dvd
          simp only [hp.dvd_mul] at hp_dvd
          simp only [mem_insert, mem_singleton]
          rcases hp_dvd with (((h2 | h3) | h5) | hr')
          · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
          · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp hpr).mp hr'
        have hklog : k ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (hpk.le.trans hnX)
        have hΛ : Λ n = Real.log (p : ℝ) := by
          rw [← hpk, vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]
        rw [hΛ]
        refine le_trans ?_ (single_le_sum (fun q hq => by
          split_ifs
          · simp only [mem_insert, mem_singleton] at hq
            have hq1 : 1 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.one_le]
            exact Real.log_nonneg (by exact_mod_cast hq1)
          · exact le_rfl) hp_mem)
        rw [if_pos ⟨hmin, k, mem_Icc.mpr ⟨hkpos, hklog⟩, hpk⟩]
      · rw [vonMangoldt_eq_zero_iff.mpr hpp]
        exact sum_nonneg fun q hq => by
          split_ifs
          · simp only [mem_insert, mem_singleton] at hq
            have hq1 : 1 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.one_le]
            exact Real.log_nonneg (by exact_mod_cast hq1)
          · exact le_rfl
    calc
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n
        ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
            ∑ p ∈ ({2, 3, 5, r} : Finset ℕ),
              if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 :=
          sum_le_sum hmap
      _ = ∑ p ∈ ({2, 3, 5, r} : Finset ℕ),
            ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
              if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 :=
          sum_comm
      _ ≤ ∑ p ∈ ({2, 3, 5, r} : Finset ℕ), ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_insert, mem_singleton] at hp
          have hp1 : 1 ≤ p := by rcases hp with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.one_le]
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
          have hsum_eq :
              (∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
                if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0) =
              ∑ _n ∈ ((Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r))).filter
                (fun n => n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n), Real.log (p : ℝ) := by
            symm
            rw [Finset.sum_filter]
          rw [hsum_eq]
          have hcard :
              (((Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r))).filter
                (fun n => n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n)).card ≤
              (Icc 1 (Nat.log p X)).card := by
            have hsub_img :
                (((Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r))).filter
                  (fun n => n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n)) ⊆
                (Icc 1 (Nat.log p X)).image (fun k => p ^ k) := by
              intro n hn
              simp only [mem_filter, mem_image] at hn ⊢
              obtain ⟨_, _, k, hk, hpk⟩ := hn
              exact ⟨k, hk, hpk⟩
            exact (card_le_card hsub_img).trans card_image_le
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
  have hinner : ∀ p ∈ ({2, 3, 5, r} : Finset ℕ),
      ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    have hp2 : 2 ≤ p := by rcases hp with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.two_le]
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    simp only [sum_const, nsmul_eq_mul]
    have hcard : (Icc 1 (Nat.log p X)).card ≤ Nat.log p X := by simp only [Nat.card_Icc]; omega
    calc
      ((Icc 1 (Nat.log p X)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p X : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
      _ = Real.log ((p : ℝ) ^ (Nat.log p X)) := by rw [Real.log_pow]
      _ ≤ Real.log (X : ℝ) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast Nat.pow_log_le_self p (by omega : X ≠ 0)
  have hcard4 : (({2, 3, 5, r} : Finset ℕ).card : ℝ) ≤ 4 := by
    have : ({2, 3, 5, r} : Finset ℕ).card ≤ 4 := by
      exact (card_insert_le _ _).trans (by
        have := card_insert_le 3 ({5, r} : Finset ℕ)
        have := card_insert_le 5 ({r} : Finset ℕ)
        simp at *
        omega)
    exact_mod_cast this
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  calc
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n
      ≤ ∑ p ∈ ({2, 3, 5, r} : Finset ℕ), Real.log (X : ℝ) := hprimes.trans (sum_le_sum hinner)
    _ = (({2, 3, 5, r} : Finset ℕ).card : ℝ) * Real.log (X : ℝ) := by simp
    _ ≤ 4 * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcard4 hlogX

private theorem changeLevel_sum_diff_le {r X d : ℕ} (hpr : r.Prime) (hX : 2 ≤ X)
    (hd : d ∣ 30 * r) (ψ : DirichletCharacter ℂ d) :
    ‖(∑ n ∈ Icc 1 X, (DirichletCharacter.changeLevel hd ψ) (n : ZMod (30 * r)) *
        ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 X, ψ (n : ZMod d) *
        ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ))‖ ≤
    4 * Real.log (X : ℝ) := by
  rw [← sum_sub_distrib]
  have hnorm :
      ‖∑ n ∈ Icc 1 X,
          ((DirichletCharacter.changeLevel hd ψ) (n : ZMod (30 * r)) *
              ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ) -
            ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ))‖ ≤
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun n hn => ?_
    rw [← sub_mul, norm_mul, Complex.norm_real]
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hwt_nonneg : 0 ≤ 1 - (n : ℝ) / (X : ℝ) := by
      have : (n : ℝ) / (X : ℝ) ≤ 1 := (div_le_one hXpos).mpr (by exact_mod_cast hnX)
      linarith
    have hwt_le1 : 1 - (n : ℝ) / (X : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) / (X : ℝ) := by positivity
      linarith
    have hΛ_nonneg : 0 ≤ Λ n := vonMangoldt_nonneg
    have hprod_nonneg : 0 ≤ Λ n * (1 - (n : ℝ) / (X : ℝ)) := mul_nonneg hΛ_nonneg hwt_nonneg
    rw [Real.norm_of_nonneg hprod_nonneg]
    by_cases hcop : Nat.Coprime n (30 * r)
    · rw [if_neg (not_not.mpr hcop)]
      have hic : IsCoprime (n : ℤ) (30 * r : ℕ) := Nat.isCoprime_iff_coprime.mpr hcop
      have heq := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hic
      simp only [Int.cast_natCast] at heq
      rw [heq, sub_self, norm_zero, zero_mul]
    · rw [if_pos hcop]
      have hnu : ¬ IsUnit (n : ZMod (30 * r)) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnu, zero_sub, norm_neg]
      have hψ1 : ‖ψ (n : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ (n : ZMod d)
      nlinarith
  exact hnorm.trans (not_coprime_vonMangoldt_sum_le hpr hX)

private theorem margin_bound {r : ℕ} (hr : 300 < r) (hpr : r.Prime) :
    ((30 * r).totient : ℝ) *
      (4 * Real.log (((r / 2) ^ 6 : ℕ) : ℝ) + 10 * Real.sqrt (((r / 2) ^ 6 : ℕ) : ℝ)) ≤
    (1 : ℝ) / 100 * (((r / 2) ^ 6 : ℕ) : ℝ) := by
  have hy_nat : 150 ≤ r / 2 := by omega
  have hcop30r : Nat.Coprime 30 r := by
    rw [Nat.coprime_comm]
    exact hpr.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd
      omega
  have htot : (30 * r).totient = 8 * (r - 1) := by
    rw [Nat.totient_mul hcop30r, Nat.totient_prime hpr]
    have h30 : (30 : ℕ).totient = 8 := by decide
    rw [h30]
  let y : ℝ := ((r / 2 : ℕ) : ℝ)
  have hy : (150 : ℝ) ≤ y := by dsimp [y]; exact_mod_cast hy_nat
  have hypos : 0 < y := by linarith
  have htot_le : ((30 * r).totient : ℝ) ≤ 17 * y := by
    rw [htot]
    have h1 : ((8 * (r - 1) : ℕ) : ℝ) ≤ 16 * y + 8 := by
      have : 8 * (r - 1) ≤ 16 * (r / 2) + 8 := by omega
      dsimp [y]; exact_mod_cast this
    linarith
  have hXeq : (((r / 2) ^ 6 : ℕ) : ℝ) = y ^ 6 := by simp [y]
  rw [hXeq]
  have hsqrt : Real.sqrt (y ^ 6) = y ^ 3 := by
    have : y ^ 6 = (y ^ 3) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hlog : 4 * Real.log (y ^ 6) ≤ y ^ 3 := by
    have h1 : Real.log (y ^ 6) = 6 * Real.log y := by rw [Real.log_pow]; norm_num
    have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hypos
    have hy2 : (150 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
    have h3 : 24 * (y - 1) ≤ y ^ 3 := by nlinarith
    linarith
  have hsum_le : 4 * Real.log (y ^ 6) + 10 * y ^ 3 ≤ 11 * y ^ 3 := by linarith
  have hsum_nonneg : 0 ≤ 4 * Real.log (y ^ 6) + 10 * y ^ 3 := by
    have : 0 ≤ Real.log (y ^ 6) := Real.log_nonneg (one_le_pow₀ (by linarith : (1 : ℝ) ≤ y))
    positivity
  have htot_nonneg : 0 ≤ ((30 * r).totient : ℝ) := by positivity
  calc
    ((30 * r).totient : ℝ) * (4 * Real.log (y ^ 6) + 10 * y ^ 3)
      ≤ (17 * y) * (11 * y ^ 3) := mul_le_mul htot_le hsum_le hsum_nonneg (by positivity)
    _ = 187 * y ^ 4 := by ring
    _ ≤ (1 : ℝ) / 100 * y ^ 6 := by
      have hy2 : (150 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
      have hy4 : 0 ≤ y ^ 4 := by positivity
      nlinarith

/-- Fixed small-conductor bound (conductors 3, 5, 15; 7 primitive characters, independent of r). -/
def H1 : Prop := ∀ X : ℕ, 155 ^ 6 ≤ X →
  (∑ d ∈ ({3, 5, 15} : Finset ℕ),
    ∑ ψ : DirichletCharacter ℂ d,
      if ψ.IsPrimitive then
        ‖∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖
      else (0 : ℝ)) ≤ (1 : ℝ) / 100 * (X : ℝ)

/-- Cesaro explicit formula for a primitive Dirichlet character mod d (d >= 3, X >= max(155^6, d^3)). -/
def H2 : Prop := ∀ (d X : ℕ) [NeZero d], 3 ≤ d → 155 ^ 6 ≤ X → d ^ 3 ≤ X →
  ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
    ‖(∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) +
      tsum (fun ρ : ℂ =>
        if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
            ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
        else 0)‖ ≤ 10 * Real.sqrt (X : ℝ)

/-- Non-exceptional zero-sum bound over conductors d in {r, 3r, 5r, 15r}, omitting at most one real conductor d0. -/
def H3 : Prop := ∀ r : ℕ, 300 < r → r.Prime → r % 10 = 1 →
  let X : ℕ := (r / 2) ^ 6
  ∃ d₀ ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
    (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
      if hd : d ≠ 0 then
        have : NeZero d := ⟨hd⟩
        ∑ ψ : DirichletCharacter ℂ d,
          if ψ.IsPrimitive ∧ ¬ (d = d₀ ∧ ψ ^ 2 = 1) then
            ‖tsum (fun ρ : ℂ =>
              if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
                (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
                  ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
              else 0)‖
          else (0 : ℝ)
      else (0 : ℝ)) ≤ (13 : ℝ) / 100 * (X : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 r hr300 hpr hmod
  dsimp only
  intro hreal
  let M : ℕ := 30 * r
  let X : ℕ := (r / 2) ^ 6
  have : NeZero M := ⟨by dsimp [M]; omega⟩
  have hr311 : 311 ≤ r := by
    have h301 : r ≠ 301 := by
      intro heq; subst heq
      have : 7 ∣ 301 := by decide
      rcases (Nat.dvd_prime hpr).mp this with h | h <;> omega
    omega
  have hX155 : 155 ^ 6 ≤ X := Nat.pow_le_pow_left (by omega : 155 ≤ r / 2) 6
  have hX2 : 2 ≤ X := le_trans (by decide : 2 ≤ 155 ^ 6) hX155
  let S : DirichletCharacter ℂ M → ℂ := fun χ =>
    ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
  suffices hgoal :
      ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (0 : ℝ) else ‖S χ‖) ≤ (2 : ℝ) / 5 * (X : ℝ) by
    exact le_of_eq_of_le (Finset.sum_congr rfl fun χ _ => by split_ifs <;> rfl) hgoal
  have hsum_eq :
      ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (0 : ℝ) else ‖S χ‖) =
      ∑ d ∈ ({3, 5, 15, r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
        if hd : d ∣ 30 * r then
          ∑ ψ : DirichletCharacter ℂ d,
            if ψ.IsPrimitive then ‖S (DirichletCharacter.changeLevel hd ψ)‖ else 0
        else 0 :=
    (Finset.sum_congr rfl fun χ _ => by split_ifs <;> rfl).trans
      (sum_ne_one_eq_sum_odd_conductors hr300 hpr (fun χ => ‖S χ‖))
  rw [hsum_eq]
  have hunion : ({3, 5, 15, r, 3 * r, 5 * r, 15 * r} : Finset ℕ) =
      ({3, 5, 15} : Finset ℕ) ∪ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ) := by
    ext x; simp; tauto
  have hdisj : Disjoint ({3, 5, 15} : Finset ℕ) ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [hunion, Finset.sum_union hdisj]
  -- Count of all non-principal characters via conductor bijection = phi(M) - 1 <= phi(M)
  have hcount :
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) +
      (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) ≤
      (M.totient : ℝ) := by
    have hcard_eq :
        ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (0 : ℝ) else (1 : ℝ)) =
        ∑ d ∈ ({3, 5, 15, r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0
          else 0 :=
      (Finset.sum_congr rfl fun χ _ => by split_ifs <;> rfl).trans
        (sum_ne_one_eq_sum_odd_conductors hr300 hpr (fun _ => (1 : ℝ)))
    have htot_eq : (Fintype.card (DirichletCharacter ℂ M) : ℝ) = (M.totient : ℝ) := by
      have hnc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
      rw [Nat.card_eq_fintype_card] at hnc
      exact_mod_cast hnc
    have hle_tot : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (0 : ℝ) else (1 : ℝ)) ≤ (M.totient : ℝ) := by
      rw [← htot_eq]
      calc
        ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (0 : ℝ) else (1 : ℝ))
          ≤ ∑ _χ : DirichletCharacter ℂ M, (1 : ℝ) := by
            refine sum_le_sum fun χ _ => by split_ifs <;> norm_num
        _ = (Fintype.card (DirichletCharacter ℂ M) : ℝ) := by simp
    rw [hcard_eq, hunion, Finset.sum_union hdisj] at hle_tot
    have hsimp_left :
        ∑ d ∈ ({3, 5, 15} : Finset ℕ),
          (if hd : d ∣ 30 * r then ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0 else 0) =
        ∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ 30 * r := by
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨10 * r, by ring⟩
        · exact ⟨6 * r, by ring⟩
        · exact ⟨2 * r, by ring⟩
      rw [dif_pos hdvd]
    have hsimp_right :
        ∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          (if hd : d ∣ 30 * r then ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0 else 0) =
        ∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ 30 * r := by
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨30, by ring⟩
        · exact ⟨10, by ring⟩
        · exact ⟨6, by ring⟩
        · exact ⟨2, by ring⟩
      rw [dif_pos hdvd]
    rw [hsimp_left, hsimp_right] at hle_tot
    exact hle_tot
  -- Part 1: small conductors d in {3, 5, 15}
  have hsmall :
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        if hd : d ∣ 30 * r then
          ∑ ψ : DirichletCharacter ℂ d,
            if ψ.IsPrimitive then ‖S (DirichletCharacter.changeLevel hd ψ)‖ else 0
        else 0) ≤
      (1 : ℝ) / 100 * (X : ℝ) +
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
        (4 * Real.log (X : ℝ)) := by
    have hstep :
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive then ‖S (DirichletCharacter.changeLevel hd ψ)‖ else 0
          else 0) ≤
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d,
            if ψ.IsPrimitive then
              ‖∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖
            else 0) +
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d,
            if ψ.IsPrimitive then 4 * Real.log (X : ℝ) else 0) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      have hdvd : d ∣ 30 * r := by
        simp only [mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨10 * r, by ring⟩
        · exact ⟨6 * r, by ring⟩
        · exact ⟨2 * r, by ring⟩
      rw [dif_pos hdvd, ← sum_add_distrib]
      refine sum_le_sum fun ψ _ => ?_
      split_ifs with hprim
      · have hdiff := changeLevel_sum_diff_le hpr hX2 hdvd ψ
        have htri := norm_le_norm_sub_add (S (DirichletCharacter.changeLevel hdvd ψ))
          (∑ n ∈ Icc 1 X, ψ (n : ZMod d) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ))
        linarith
      · simp
    have hfactor :
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then 4 * Real.log (X : ℝ) else 0) =
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
          (4 * Real.log (X : ℝ)) := by
      rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun ψ _ => by split_ifs <;> ring
    linarith [h1 X hX155]
  -- Part 2: large conductors d in {r, 3r, 5r, 15r}
  obtain ⟨d₀, hd₀_mem, h3_bound⟩ := h3 r hr300 hpr hmod
  have hlarge :
      (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
        if hd : d ∣ 30 * r then
          ∑ ψ : DirichletCharacter ℂ d,
            if ψ.IsPrimitive then ‖S (DirichletCharacter.changeLevel hd ψ)‖ else 0
        else 0) ≤
      (1 : ℝ) / 4 * (X : ℝ) + (13 : ℝ) / 100 * (X : ℝ) +
      (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
        (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) := by
    have hsplit :
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive then ‖S (DirichletCharacter.changeLevel hd ψ)‖ else 0
          else 0) =
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive ∧ (d = d₀ ∧ ψ ^ 2 = 1) then
                ‖S (DirichletCharacter.changeLevel hd ψ)‖
              else 0
          else 0) +
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive ∧ ¬ (d = d₀ ∧ ψ ^ 2 = 1) then
                ‖S (DirichletCharacter.changeLevel hd ψ)‖
              else 0
          else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [← sum_add_distrib]
        refine sum_congr rfl fun ψ _ => ?_
        by_cases h1 : ψ.IsPrimitive <;> by_cases h2 : d = d₀ ∧ ψ ^ 2 = 1 <;> simp [h1, h2]
      · simp
    -- Bound the single exceptional real primitive character at d0 using hreal + uniqueness
    have hexcept :
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive ∧ (d = d₀ ∧ ψ ^ 2 = 1) then
                ‖S (DirichletCharacter.changeLevel hd ψ)‖
              else 0
          else 0) ≤ (1 : ℝ) / 4 * (X : ℝ) := by
      have hd₀_dvd : d₀ ∣ 30 * r := by
        simp only [mem_insert, mem_singleton] at hd₀_mem
        rcases hd₀_mem with rfl | rfl | rfl | rfl
        · exact ⟨30, by ring⟩
        · exact ⟨10, by ring⟩
        · exact ⟨6, by ring⟩
        · exact ⟨2, by ring⟩
      have hd₀_sf : Squarefree d₀ := by
        have hcop3r : Nat.Coprime 3 r := (hpr.coprime_iff_not_dvd.mpr (fun hd => by
          have := Nat.le_of_dvd (by decide) hd; omega)).symm
        have hcop5r : Nat.Coprime 5 r := (hpr.coprime_iff_not_dvd.mpr (fun hd => by
          have := Nat.le_of_dvd (by decide) hd; omega)).symm
        have hcop15r : Nat.Coprime 15 r := (hpr.coprime_iff_not_dvd.mpr (fun hd => by
          have := Nat.le_of_dvd (by decide) hd; omega)).symm
        have hsf3 : Squarefree 3 := Nat.prime_three.squarefree
        have hsf5 : Squarefree 5 := (by decide : Nat.Prime 5).squarefree
        have hsf15 : Squarefree 15 := by
          rw [show (15 : ℕ) = 3 * 5 by norm_num]
          exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨hsf3, hsf5⟩
        simp only [mem_insert, mem_singleton] at hd₀_mem
        rcases hd₀_mem with rfl | rfl | rfl | rfl
        · exact hpr.squarefree
        · exact (Nat.squarefree_mul hcop3r).mpr ⟨hsf3, hpr.squarefree⟩
        · exact (Nat.squarefree_mul hcop5r).mpr ⟨hsf5, hpr.squarefree⟩
        · exact (Nat.squarefree_mul hcop15r).mpr ⟨hsf15, hpr.squarefree⟩
      have hsingle_d :
          (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
            if hd : d ∣ 30 * r then
              ∑ ψ : DirichletCharacter ℂ d,
                if ψ.IsPrimitive ∧ (d = d₀ ∧ ψ ^ 2 = 1) then
                  ‖S (DirichletCharacter.changeLevel hd ψ)‖
                else 0
            else 0) =
          ∑ ψ : DirichletCharacter ℂ d₀,
            if ψ.IsPrimitive ∧ ψ ^ 2 = 1 then
              ‖S (DirichletCharacter.changeLevel hd₀_dvd ψ)‖
            else 0 := by
        rw [Finset.sum_eq_single d₀]
        · rw [dif_pos hd₀_dvd]
          refine sum_congr rfl fun ψ _ => by simp
        · intro d _ hne
          split_ifs with hd
          · refine sum_eq_zero fun ψ _ => ?_
            simp [hne]
          · rfl
        · intro hnot; exact absurd hd₀_mem hnot
      rw [hsingle_d]
      by_cases hex : ∃ ψ₀ : DirichletCharacter ℂ d₀, ψ₀.IsPrimitive ∧ ψ₀ ^ 2 = 1
      · obtain ⟨ψ₀, hprim₀, hsq₀⟩ := hex
        rw [Finset.sum_eq_single ψ₀]
        · rw [if_pos ⟨hprim₀, hsq₀⟩]
          have hne1 : DirichletCharacter.changeLevel hd₀_dvd ψ₀ ≠ 1 := by
            intro h1
            have hcond : (DirichletCharacter.changeLevel hd₀_dvd ψ₀).conductor = d₀ := by
              rw [DirichletCharacter.conductor_changeLevel, hprim₀]
            rw [h1, DirichletCharacter.conductor_one] at hcond
            simp only [mem_insert, mem_singleton] at hd₀_mem
            rcases hd₀_mem with rfl | rfl | rfl | rfl <;> omega
          have hsqM : (DirichletCharacter.changeLevel hd₀_dvd ψ₀) ^ 2 = 1 := by
            rw [← map_pow, hsq₀, map_one]
          exact hreal (DirichletCharacter.changeLevel hd₀_dvd ψ₀) hne1 hsqM
        · intro ψ _ hne
          rw [if_neg]
          intro ⟨hp, hq⟩
          exact hne (primitive_quadratic_unique hd₀_sf hp hq hprim₀ hsq₀)
        · intro hnot; exact absurd (mem_univ ψ₀) hnot
      · have hzero :
            ∑ ψ : DirichletCharacter ℂ d₀,
              (if ψ.IsPrimitive ∧ ψ ^ 2 = 1 then
                ‖S (DirichletCharacter.changeLevel hd₀_dvd ψ)‖
              else 0) = 0 := by
          refine sum_eq_zero fun ψ _ => ?_
          rw [if_neg]
          intro h; exact hex ⟨ψ, h⟩
        rw [hzero]
        positivity
    -- Bound the non-exceptional primitive characters using H2 + H3 + changeLevel_sum_diff_le
    have hnonexc :
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          if hd : d ∣ 30 * r then
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive ∧ ¬ (d = d₀ ∧ ψ ^ 2 = 1) then
                ‖S (DirichletCharacter.changeLevel hd ψ)‖
              else 0
          else 0) ≤
        (13 : ℝ) / 100 * (X : ℝ) +
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
          (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) := by
      have hterm :
          (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
            if hd : d ∣ 30 * r then
              ∑ ψ : DirichletCharacter ℂ d,
                if ψ.IsPrimitive ∧ ¬ (d = d₀ ∧ ψ ^ 2 = 1) then
                  ‖S (DirichletCharacter.changeLevel hd ψ)‖
                else 0
            else 0) ≤
          (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
            if hd : d ≠ 0 then
              have : NeZero d := ⟨hd⟩
              ∑ ψ : DirichletCharacter ℂ d,
                if ψ.IsPrimitive ∧ ¬ (d = d₀ ∧ ψ ^ 2 = 1) then
                  ‖tsum (fun ρ : ℂ =>
                    if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
                      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
                        ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
                    else 0)‖
                else 0
            else 0) +
          (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive then 4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ) else 0) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun d hd_mem => ?_
        have hdvd : d ∣ 30 * r := by
          simp only [mem_insert, mem_singleton] at hd_mem
          rcases hd_mem with rfl | rfl | rfl | rfl
          · exact ⟨30, by ring⟩
          · exact ⟨10, by ring⟩
          · exact ⟨6, by ring⟩
          · exact ⟨2, by ring⟩
        have hd_ge3 : 3 ≤ d := by
          simp only [mem_insert, mem_singleton] at hd_mem
          rcases hd_mem with rfl | rfl | rfl | rfl <;> omega
        have hd_ne0 : d ≠ 0 := by omega
        have hd3_le : d ^ 3 ≤ X := by
          have hd_le_15r : d ≤ 15 * r := by
            simp only [mem_insert, mem_singleton] at hd_mem
            rcases hd_mem with rfl | rfl | rfl | rfl <;> omega
          have h15r_le : 15 * r ≤ (r / 2) ^ 2 := by
            have h1 : 150 ≤ r / 2 := by omega
            have h2 : r ≤ 2 * (r / 2) + 1 := by omega
            nlinarith
          have hcube : d ^ 3 ≤ ((r / 2) ^ 2) ^ 3 :=
            Nat.pow_le_pow_left (hd_le_15r.trans h15r_le) 3
          simpa [X, ← pow_mul] using hcube
        rw [dif_pos hdvd, dif_pos hd_ne0, ← sum_add_distrib]
        have : NeZero d := ⟨hd_ne0⟩
        refine sum_le_sum fun ψ _ => ?_
        have herr_nonneg : 0 ≤ 4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ) := by
          have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
          positivity
        by_cases hprim : ψ.IsPrimitive
        · by_cases hne : ¬ (d = d₀ ∧ ψ ^ 2 = 1)
          · rw [if_pos ⟨hprim, hne⟩, if_pos ⟨hprim, hne⟩, if_pos hprim]
            have hdiff := changeLevel_sum_diff_le hpr hX2 hdvd ψ
            have hexp := h2 d X hd_ge3 hX155 hd3_le ψ hprim
            set Sd : ℂ := ∑ n ∈ Icc 1 X, ψ (n : ZMod d) *
              ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
            set Zd : ℂ := tsum (fun ρ : ℂ =>
              if (1 : ℝ) / 4 < ρ.re ∧ ρ.re < 1 then
                (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
                  ((X : ℂ) ^ ρ / (ρ * (ρ + 1)))
              else 0)
            have htri1 : ‖S (DirichletCharacter.changeLevel hdvd ψ)‖ ≤
                ‖S (DirichletCharacter.changeLevel hdvd ψ) - Sd‖ + ‖Sd‖ :=
              norm_le_norm_sub_add _ _
            have htri2 : ‖Sd‖ ≤ ‖Sd + Zd‖ + ‖Zd‖ := by
              have : Sd = (Sd + Zd) - Zd := by ring
              calc ‖Sd‖ = ‖(Sd + Zd) - Zd‖ := congrArg norm this
                _ ≤ ‖Sd + Zd‖ + ‖Zd‖ := norm_sub_le _ _
            linarith
          · rw [if_neg (by tauto), if_neg (by tauto), if_pos hprim]
            linarith
        · simp [hprim]
      have hfactor :
          (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
            ∑ ψ : DirichletCharacter ℂ d,
              if ψ.IsPrimitive then 4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ) else 0) =
          (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
            ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
            (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) := by
        rw [sum_mul]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun ψ _ => by split_ifs <;> ring
      linarith
    linarith
  have hsqrt_nonneg : 0 ≤ 10 * Real.sqrt (X : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ 4 * Real.log (X : ℝ) := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  have hcnt1_nonneg :
      0 ≤ ∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have herr_total :
      (∑ d ∈ ({3, 5, 15} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
        (4 * Real.log (X : ℝ)) +
      (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
        ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
        (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) ≤
      (1 : ℝ) / 100 * (X : ℝ) := by
    have h1 :
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
          (4 * Real.log (X : ℝ)) ≤
        (∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) *
          (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hcnt1_nonneg
    have h2 :
        ((∑ d ∈ ({3, 5, 15} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0) +
        (∑ d ∈ ({r, 3 * r, 5 * r, 15 * r} : Finset ℕ),
          ∑ ψ : DirichletCharacter ℂ d, if ψ.IsPrimitive then (1 : ℝ) else 0)) *
          (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) ≤
        (M.totient : ℝ) * (4 * Real.log (X : ℝ) + 10 * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_right hcount (by linarith)
    have hmarg := margin_bound hr300 hpr
    linarith
  linarith

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R2
import Mathlib

-- Reduction WieferichPrime.infinite_isWieferichPrimeBase.R2.H1.R1 of step WieferichPrime.infinite_isWieferichPrimeBase.R2.H1
-- Credit: @dchaplinsky

/-!
# Wieferich primes with a varying prime base

For a finite set S of primes and a prescribed hit or miss at each p in S,
sum log q / q^s over prime bases q realizing the pattern. Multiply by s-1
and let s decrease to one. The limit is the product over S of 1/p for
a hit and 1-1/p for a miss. This includes p = 2. The proof uses the Chinese
remainder theorem and the residue of the prime series in each unit class.

For any fixed k and N the prime bases having fewer than k Wieferich primes
above N have zero mass in this limit. A fixed base itself has zero limiting
mass, so the pointwise question remains.

H1 is proved below. H2 asks for one-sided control of the unnormalized
remainder for extensions of every finite test set, keeping the same s.
The converse is proved by dominated convergence. Thus H2 is exactly the
remaining issue for the prime-base conjecture.
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1

open Filter Topology

/-- For any starting point N the normalized survivor mass can be made
arbitrarily small by imposing sufficiently many tests above N. -/
def H1 : Prop :=
  ∀ (N : ℕ) (η : ℝ), 0 < η →
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) ∧
      ∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ N < p) →
        ∃ c : ℝ, c < η ∧
          Tendsto (fun s : ℝ => (s-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0)
            (𝓝[>] 1) (𝓝 c)

/-- A diagonal upper bound for the unnormalized remainder. The parameter s
must work for some extension T of every admissible finite S. -/
def H2 : Prop :=
  ∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ N < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

namespace LogMass
open Filter Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt

-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L346-L374
-- Credit: Michael Stoll. We adapt the real L-series identity from the
-- lower-bound proof and retain its full continuous remainder at one.

private theorem summable_all {M : ℕ} (r : ZMod M) {s : ℝ} (hs : 1 < s) :
    Summable (fun q : ℕ => residueClass r q / (q : ℝ)^s) :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one r).trans_lt <| mod_cast hs

theorem prime_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun q : ℕ => if q.Prime then Real.log q / (q : ℝ)^s else 0) := by
  refine ((summable_all (0 : ZMod 1) hs).indicator {q | q.Prime}).congr ?_
  intro q
  by_cases h : q.Prime
  · have eq : (q : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [Set.indicator, residueClass, h, eq, vonMangoldt_apply_prime h]
  · simp [Set.indicator, h]

open Complex LSeries in
private theorem pole {M : ℕ} [NeZero M] {r : ZMod M} (hr : IsUnit r)
    {s : ℝ} (hs : 1 < s) :
    ∑' q, residueClass r q / (q : ℝ)^s =
      (LFunctionResidueClassAux r s).re + (M.totient : ℝ)⁻¹ / (s-1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real hr hs,
    eqOn_LFunctionResidueClassAux hr <| Set.mem_ofPred.mpr (ofReal_re s ▸ hs), sub_add_cancel,
    LSeries, term]
  refine tsum_congr fun q => ?_
  split_ifs with hq
  · simp only [hq, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

/-- The nonprime terms have a finite limit from the right, by domination
by the convergent sum over higher prime powers at s = 1. -/
private theorem remainder {M : ℕ} (r : ZMod M) :
    Tendsto (fun s : ℝ => ∑' q : ℕ, (if q.Prime then 0 else residueClass r q) / (q : ℝ)^s)
      (𝓝[>] 1) (𝓝 (∑' q : ℕ, (if q.Prime then 0 else residueClass r q) / (q : ℝ))) := by
  refine tendsto_tsum_of_dominated_convergence (summable_residueClass_non_primes_div r) ?_ ?_
  · intro q
    rcases q.eq_zero_or_pos with rfl | hq
    · simp
    have hc : ContinuousAt (fun s : ℝ =>
        (if q.Prime then 0 else residueClass r q) / (q : ℝ)^s) 1 :=
      continuousAt_const.div (Real.continuousAt_const_rpow (by positivity)) (by positivity)
    simpa only [Real.rpow_one] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with s hs q
    have hs' : 1 < s := hs
    have nonneg : 0 ≤ (if q.Prime then 0 else residueClass r q) := by
      split <;> first | exact le_rfl | exact residueClass_nonneg r q
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg nonneg (by positivity))]
    rcases q.eq_zero_or_pos with rfl | hq
    · simp
    refine div_le_div_of_nonneg_left nonneg (by positivity) ?_
    conv_lhs => rw [← Real.rpow_one q]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) hs'.le

/-- The logarithmically weighted prime sum in any unit residue class
has residue 1/φ(M) at s = 1. -/
theorem prime_residue {M : ℕ} [NeZero M] {r : ZMod M} (hr : IsUnit r) :
    Tendsto (fun s : ℝ => (s-1) * ∑' q : ℕ,
      if q.Prime ∧ (q : ZMod M) = r then Real.log q / (q : ℝ)^s else 0)
      (𝓝[>] 1) (𝓝 ((M.totient : ℝ)⁻¹)) := by
  have hc : ContinuousOn (fun s : ℝ => (LFunctionResidueClassAux r s).re) (Set.Ici 1) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux r)
      (fun ⦃_⦄ _ => trivial) |>.comp Complex.continuous_ofReal.continuousOn fun _ hs => by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re, Set.mem_Ici] using hs
  have ha := (hc 1 Set.self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 1 Set.Ioi_subset_Ici_self)
  have hz : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (1:ℝ)) (tendsto_id (x := 𝓝 (1:ℝ)))).sub_const 1
  have lim := (hz.mul (ha.sub (remainder r))).add_const (M.totient : ℝ)⁻¹
  rw [zero_mul,zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := hs
  have all := summable_all r hs'
  have rest : Summable (fun q : ℕ => (if q.Prime then 0 else residueClass r q) / (q : ℝ)^s) := by
    refine (all.indicator {q | ¬q.Prime}).congr ?_
    intro q
    by_cases h : q.Prime <;> simp [h,Set.indicator]
  have split : (∑' q : ℕ, if q.Prime ∧ (q : ZMod M) = r
      then Real.log q / (q : ℝ)^s else 0) =
      (∑' q : ℕ, residueClass r q / (q : ℝ)^s) -
      ∑' q : ℕ, (if q.Prime then 0 else residueClass r q) / (q : ℝ)^s := by
    rw [← all.tsum_sub rest]
    refine tsum_congr fun q => ?_
    by_cases h : q.Prime
    · by_cases eq : (q : ZMod M) = r <;>
        simp [h,eq,residueClass,Set.indicator,vonMangoldt_apply_prime h]
    · simp [h]
  rw [split, pole hr hs']
  have nz : s-1 ≠ 0 := sub_ne_zero.mpr hs'.ne'
  field_simp
  ring

end LogMass

namespace PrimePatterns

open Filter Topology

theorem weight_nonneg {q : ℕ} (h : q.Prime) (s : ℝ) :
    0 ≤ Real.log q / (q : ℝ)^s := by
  have one : 1 < (q : ℝ) := by exact_mod_cast h.one_lt
  exact div_nonneg (Real.log_pos one).le (by positivity)

theorem weight_sum {s : ℝ} (hs : 1 < s) (g : ℕ → Prop) [DecidablePred g] :
    Summable (fun q : ℕ => if q.Prime ∧ g q then Real.log q / (q : ℝ)^s else 0) := by
  apply (LogMass.prime_summable hs).of_nonneg_of_le
  · intro q
    split_ifs with h
    · exact weight_nonneg h.1 s
    · exact le_rfl
  · intro q
    by_cases h : q.Prime
    · by_cases hg : g q
      · simp [h,hg]
      · simpa only [if_neg (show ¬(q.Prime ∧ g q) from fun t => hg t.2), if_pos h]
          using weight_nonneg h s
    · simp [h]

/-- Add the prime-series residues over the selected unit classes.
The existential formulation keeps the condition on q decidable on its own. -/
theorem density {M : ℕ} [NeZero M] (P : (ZMod M)ˣ → Prop)
    (g : ℕ → Prop) [DecidablePred g]
    (hg : ∀ q : ℕ, q.Prime → (g q ↔ ∃ u : (ZMod M)ˣ, P u ∧ (q : ZMod M) = u.val)) :
    Tendsto (fun s : ℝ => (s-1) *
      ∑' q : ℕ, if q.Prime ∧ g q then Real.log q / (q : ℝ)^s else 0)
      (𝓝[>] 1) (𝓝 ((Nat.card {u // P u} : ℝ) * (M.totient : ℝ)⁻¹)) := by
  classical
  let U := {u // P u}
  let f := fun (s : ℝ) (u : U) (q : ℕ) =>
    if q.Prime ∧ (q : ZMod M) = u.val.val then Real.log q / (q : ℝ)^s else 0
  have eq (s : ℝ) (q : ℕ) :
      (if q.Prime ∧ g q then Real.log q / (q : ℝ)^s else 0) =
      ∑ u : U, f s u q := by
    by_cases hq : q.Prime
    · by_cases ok : g q
      · obtain ⟨u,hu,eq⟩ := (hg q hq).mp ok
        rw [Finset.sum_eq_single_of_mem (⟨u,hu⟩ : U) (Finset.mem_univ _)]
        · simp [f,hq,eq,ok]
        · intro v _ hv
          have ne : (q : ZMod M) ≠ v.val.val := by
            intro ev
            exact hv (Subtype.ext (Units.ext (ev.symm.trans eq)))
          simp [f,ne]
      · rw [if_neg (by tauto)]
        symm
        exact Finset.sum_eq_zero fun u _ =>
          if_neg fun h => ok ((hg q hq).mpr ⟨u.val,u.property,h.2⟩)
    · simp [hq,f]
  have h := tendsto_finsetSum (f := fun u : U => fun s : ℝ => (s-1) * ∑' q, f s u q)
    (a := fun _ => (M.totient : ℝ)⁻¹) Finset.univ
    (fun u _ => LogMass.prime_residue u.val.isUnit)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sf (u : U) (_ : u ∈ Finset.univ) : Summable (f s u) :=
    weight_sum hs (fun q : ℕ => (q : ZMod M) = u.val.val)
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum sf]
  exact congrArg ((s-1) * ·) (tsum_congr fun q => (eq s q).symm)

end PrimePatterns

namespace LocalCount
open scoped BigOperators

/-- The kernel of the power map has size p−1, including for units modulo 4. -/
theorem card_yes {p : ℕ} (hp : p.Prime) [NeZero p] :
    Fintype.card {u : (ZMod (p^2))ˣ // u^(p-1) = 1} = p-1 := by
  have cyc : IsCyclic (ZMod (p^2))ˣ := by
    by_cases h : p = 2
    · subst p
      exact ZMod.isCyclic_units_four
    · exact ZMod.isCyclic_units_of_prime_pow p hp h 2
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (powMonoidHom (p-1) : (ZMod (p^2))ˣ →* (ZMod (p^2))ˣ).ker = p-1
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp 1, pow_one]
  exact Nat.gcd_eq_right (dvd_mul_left _ _)

theorem card {p : ℕ} (hp : p.Prime) [NeZero p] :
    Fintype.card {u : (ZMod (p^2))ˣ // u^(p-1) ≠ 1} = (p-1)*(p-1) := by
  rw [Fintype.card_subtype_compl (fun u : (ZMod (p^2))ˣ => u^(p-1) = 1),
    card_yes hp, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp 1, pow_one,
    Nat.sub_mul, one_mul]

end LocalCount

namespace CRTCount

theorem card {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) [NeZero (∏ p ∈ S, p^2)]
    (B : ∀ p : S, Set (ZMod (p.val^2))ˣ) :
    Nat.card {u : (ZMod (∏ p ∈ S, p^2))ˣ // ∀ p : S,
      Units.map (ZMod.castHom (show p.val^2 ∣ ∏ t ∈ S, t^2 from
        Finset.dvd_prod_of_mem _ p.property) (ZMod (p.val^2))).toMonoidHom u ∈ B p} =
    ∏ p : S, Nat.card (B p) := by
  have hc : Pairwise fun p q : S => Nat.Coprime (p.val^2) (q.val^2) := by
    intro p q hpq
    exact Nat.coprime_pow_primes 2 2 (hS _ p.property) (hS _ q.property)
      (fun he => hpq (Subtype.ext he))
  have hprod : (∏ p ∈ S, p^2) = ∏ p : S, p.val^2 :=
    (Finset.prod_attach S (fun p : ℕ => p^2)).symm
  let e := (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi (fun p : S => p.val^2) hc)
  let eu := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  -- Every projection is the canonical reduction since ring maps from ZMod are unique.
  have he (u : (ZMod (∏ p ∈ S, p^2))ˣ) (p : S) :
      eu u p = Units.map (ZMod.castHom (show p.val^2 ∣ ∏ t ∈ S, t^2 from
        Finset.dvd_prod_of_mem _ p.property) (ZMod (p.val^2))).toMonoidHom u := by
    apply Units.ext
    exact RingHom.congr_fun (Subsingleton.elim
      ((Pi.evalRingHom (fun t : S => ZMod (t.val^2)) p).comp e.toRingHom)
      (ZMod.castHom (show p.val^2 ∣ ∏ t ∈ S, t^2 from
        Finset.dvd_prod_of_mem _ p.property) (ZMod (p.val^2)))) u.val
  rw [← Nat.card_pi (β := fun p : S => ↥(B p))]
  refine Nat.card_congr (Equiv.trans ?_ (Equiv.subtypePiEquivPi
    (p := fun p : S => fun x : (ZMod (p.val^2))ˣ => x ∈ B p)))
  apply Equiv.subtypeEquiv eu.toEquiv
  intro u
  apply forall_congr'
  intro p
  rw [← he]
  exact Iff.rfl

end CRTCount

namespace Ratio

private theorem single {p : ℕ} (hp : p.Prime) (A : Prop) [Decidable A] :
    (Nat.card {u : (ZMod (p^2))ˣ // u^(p-1) = 1 ↔ A} : ℝ) *
      (Nat.card (ZMod (p^2))ˣ : ℝ)⁻¹ =
    if A then (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have ht : Nat.card (ZMod (p^2))ˣ = p * (p-1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ hp 1, pow_one]
  rw [ht, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hk : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  by_cases h : A
  · simp only [h, iff_true, if_true]
    rw [Nat.card_eq_fintype_card, LocalCount.card_yes hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp
  · simp only [h, iff_false, if_false]
    rw [Nat.card_eq_fintype_card, LocalCount.card hp, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one]
    field_simp

theorem card {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) [NeZero (∏ p ∈ S, p^2)]
    (B : ℕ → Prop) [DecidablePred B] :
    (Nat.card {u : (ZMod (∏ p ∈ S, p^2))ˣ // ∀ p : S,
      ((Units.map (ZMod.castHom (show p.val^2 ∣ ∏ t ∈ S, t^2 from
        Finset.dvd_prod_of_mem _ p.property) (ZMod (p.val^2))).toMonoidHom u)^(p.val-1) = 1
        ↔ B p.val)} : ℝ) * ((∏ p ∈ S, p^2).totient : ℝ)⁻¹ =
    ∏ p ∈ S, (if B p then (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹) := by
  have hden : (∏ p ∈ S, p^2).totient = ∏ p : S, Nat.card (ZMod (p.val^2))ˣ := by
    rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    simpa only [Set.mem_univ, implies_true, Nat.card_subtype_true, Nat.card_univ] using
      CRTCount.card hS (fun _ => Set.univ)
  have hnum := CRTCount.card hS (fun p => {u | u^(p.val-1) = 1 ↔ B p.val})
  simp only [Set.mem_ofPred_eq] at hnum
  rw [hnum, hden, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
  apply Finset.prod_congr rfl
  intro p _
  exact single (hS p.val p.property) (B p.val)

end Ratio

/-- For a varying prime base q, any prescribed finite pattern has the
product of the local densities. We exclude the finitely many q in S. -/
theorem pattern {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (B : ℕ → Prop) [DecidablePred B] :
    Tendsto (fun s : ℝ => (s-1) *
      ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p))
        then Real.log q / (q : ℝ)^s else 0)
      (𝓝[>] 1) (𝓝 (∏ p ∈ S, (if B p then (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹))) := by
  let M := ∏ p ∈ S, p^2
  have : NeZero (∏ p ∈ S, p^2) := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)⟩
  let red (p : S) := ZMod.castHom (show p.val^2 ∣ M from
    Finset.dvd_prod_of_mem _ p.property) (ZMod (p.val^2))
  rw [← Ratio.card hS B]
  apply PrimePatterns.density
  intro q hq
  have iff (u : (ZMod M)ˣ) (hu : (q : ZMod M) = u.val) (p : S) :
      (Units.map (red p).toMonoidHom u)^(p.val-1) = 1 ↔ IsWieferichPrimeBase q p.val := by
    have e : (Units.map (red p).toMonoidHom u).val = (q : ZMod (p.val^2)) := by
      change red p u.val = _
      rw [← hu, map_natCast]
    rw [← Units.val_inj, Units.val_pow_eq_pow_val, e, Units.val_one, ← Nat.cast_pow,
      ← Nat.cast_one (R := ZMod (p.val^2)), ZMod.natCast_eq_natCast_iff]
    exact ⟨IsWieferichPrimeBase.of_pow_modEq (hS _ p.property),
      fun z => z.pow_modEq hq.ne_zero⟩
  have unit : IsUnit (q : ZMod M) ↔ ∀ p ∈ S, q ≠ p := by
    rw [ZMod.isUnit_iff_coprime, show M = ∏ p ∈ S, p^2 from rfl, Nat.coprime_prod_right_iff]
    exact forall_congr' fun p => forall_congr' fun hp =>
      (Nat.coprime_pow_right_iff (by decide : 0 < 2) q p).trans (Nat.coprime_primes hq (hS p hp))
  constructor
  · intro test
    obtain ⟨u,hu⟩ := unit.mpr fun p hp => (test p hp).1
    exact ⟨u,fun p => (iff u hu.symm p).trans (test p.val p.property).2,hu.symm⟩
  · rintro ⟨u,h,hu⟩ p hp
    have ne := unit.mp (hu.symm ▸ u.isUnit) p hp
    exact ⟨ne,(iff u hu ⟨p,hp⟩).symm.trans (h ⟨p,hp⟩)⟩

theorem survivors {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (fun s : ℝ => (s-1) *
      ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ S, q ≠ p ∧ ¬ IsWieferichPrimeBase q p)
        then Real.log q / (q : ℝ)^s else 0)
      (𝓝[>] 1) (𝓝 (∏ p ∈ S, (1 - (p : ℝ)⁻¹))) := by
  simpa only [iff_false, if_false] using pattern hS (fun _ => False)

/-- Every specified finite pattern occurs for infinitely many prime bases,
even if the primes in the test set are excluded as bases. -/
theorem pattern_infinite {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (B : ℕ → Prop) [DecidablePred B] :
    {q : ℕ | q.Prime ∧ (∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p))}.Infinite := by
  let ok (q : ℕ) := q.Prime ∧ (∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p))
  let w (s : ℝ) (q : ℕ) := if ok q then Real.log q / (q : ℝ)^s else 0
  have pos : 0 < ∏ p ∈ S, (if B p then (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp => ?_
    have lt : 1 < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
    split
    · positivity
    · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ lt)
  intro hfin
  let A := Set.Finite.toFinset hfin
  have eq (s : ℝ) : ∑' q, w s q = ∑ q ∈ A, w s q := by
    refine tsum_eq_sum fun q hq => ?_
    exact if_neg fun h => hq (hfin.mem_toFinset.mpr h)
  have f (q : ℕ) (_ : q ∈ A) : Tendsto (fun s : ℝ => w s q) (𝓝[>] 1) (𝓝 (w 1 q)) := by
    by_cases h : ok q
    · have hp : (0 : ℝ) < q := by exact_mod_cast h.1.pos
      simp only [w,if_pos h]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    · simp [w,h]
  have z : Tendsto (fun s : ℝ => (s-1) * ∑' q, w s q) (𝓝[>] 1) (𝓝 0) := by
    simp only [eq]
    have a : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun s : ℝ => s-1) (𝓝 1) (𝓝 (1-1)) from
          tendsto_id.sub tendsto_const_nhds) (s := Set.Ioi 1))
    simpa only [zero_mul] using a.mul (tendsto_finsetSum A f)
  exact pos.ne (tendsto_nhds_unique z (pattern hS B))

/-- Allow the varying prime base itself to be among the test primes.
The finite correction vanishes after multiplication by s−1. -/
theorem full_pattern {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (B : ℕ → Prop) [DecidablePred B] :
    Tendsto (fun s : ℝ => (s-1) *
      ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ S, IsWieferichPrimeBase q p ↔ B p)
        then Real.log q / (q : ℝ)^s else 0)
      (𝓝[>] 1) (𝓝 (∏ p ∈ S, (if B p then (p : ℝ)⁻¹ else 1 - (p : ℝ)⁻¹))) := by
  let f (s : ℝ) (q : ℕ) :=
    if q.Prime ∧ (∀ p ∈ S, IsWieferichPrimeBase q p ↔ B p)
      then Real.log q / (q : ℝ)^s else 0
  let g (s : ℝ) (q : ℕ) :=
    if q.Prime ∧ (∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p))
      then Real.log q / (q : ℝ)^s else 0
  have correction (s : ℝ) (hs : 1 < s) :
      (∑' q, f s q) - ∑' q, g s q = ∑ q ∈ S, f s q := by
    have hf : Summable (f s) :=
      PrimePatterns.weight_sum hs (fun q => ∀ p ∈ S, IsWieferichPrimeBase q p ↔ B p)
    have hg : Summable (g s) :=
      PrimePatterns.weight_sum hs (fun q => ∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p))
    rw [← hf.tsum_sub hg]
    refine (tsum_eq_sum (s := S) ?_).trans (Finset.sum_congr rfl ?_)
    · intro q hq
      have ne : ∀ p ∈ S, q ≠ p := fun p hp e => hq (e.symm ▸ hp)
      have eq : (∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p)) ↔
          (∀ p ∈ S, IsWieferichPrimeBase q p ↔ B p) :=
        ⟨fun h p hp => (h p hp).2, fun h p hp => ⟨ne p hp, h p hp⟩⟩
      simp only [f, g, eq, sub_self]
    · intro q hq
      have fail : ¬(q.Prime ∧ ∀ p ∈ S, q ≠ p ∧ (IsWieferichPrimeBase q p ↔ B p)) :=
        fun h => (h.2 q hq).1 rfl
      simp only [g, if_neg fail, sub_zero]
  have finite : Tendsto (fun s : ℝ => ∑ q ∈ S, f s q) (𝓝[>] 1) (𝓝 (∑ q ∈ S, f 1 q)) := by
    refine tendsto_finsetSum S ?_
    intro q hq
    have hpos : 0 < (q : ℝ) := by exact_mod_cast (hS q hq).pos
    have hc : ContinuousAt (fun s : ℝ => f s q) 1 := by
      unfold f
      split_ifs
      · exact continuousAt_const.div (Real.continuousAt_const_rpow hpos.ne') (by positivity)
      · exact continuousAt_const
    exact hc.continuousWithinAt.tendsto
  have hz : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (1:ℝ)) (tendsto_id (x := 𝓝 (1:ℝ)))).sub_const 1
  have lim := (pattern hS B).add (hz.mul finite)
  rw [zero_mul, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change (s-1) * (∑' q, g s q) + (s-1) * (∑ q ∈ S, f s q) = (s-1) * ∑' q, f s q
  rw [← correction s hs, ← mul_add, add_sub_cancel]

theorem full_survivors {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (fun s : ℝ => (s-1) *
      ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ S, ¬ IsWieferichPrimeBase q p)
        then Real.log q / (q : ℝ)^s else 0)
      (𝓝[>] 1) (𝓝 (∏ p ∈ S, (1 - (p : ℝ)⁻¹))) := by
  simpa only [iff_false, if_false] using full_pattern hS (fun _ => False)

namespace Shrink

/-- Prime reciprocal sums are unbounded even after discarding all primes
through N. The exponential bound then works for every finite enlargement. -/
theorem tail (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) ∧
      ∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime) →
        (∏ p ∈ T, (1 - (p : ℝ)⁻¹)) < ε := by
  let B := ∑ p ∈ Finset.range (N+1), (p : ℝ)⁻¹
  obtain ⟨U,hu⟩ : ∃ U : Finset ℕ,
      B - Real.log ε < ∑ p ∈ U.filter Nat.Prime, (p : ℝ)⁻¹ := by
    by_contra! h
    apply not_summable_one_div_on_primes
    refine summable_of_sum_le (c := B - Real.log ε) ?_ ?_
    · intro p
      exact Set.indicator_nonneg (fun _ _ => by positivity) p
    · intro U
      simpa [Finset.sum_filter, Set.indicator, one_div] using h U
  let V := U.filter Nat.Prime
  let S := V.filter (fun p => N < p)
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨hv,lt⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hv).2, lt⟩
  intro T hs ht
  have large : -Real.log ε < ∑ p ∈ T, (p : ℝ)⁻¹ := by
    have front : V.filter (fun p => ¬N < p) ⊆ Finset.range (N+1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_filter.mp hp).2))
    have low : (∑ p ∈ V.filter (fun p => ¬N < p), (p : ℝ)⁻¹) ≤ B :=
      Finset.sum_le_sum_of_subset_of_nonneg front (fun _ _ _ => by positivity)
    have high : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ∑ p ∈ T, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    have split := Finset.sum_filter_add_sum_filter_not V (fun p => N < p)
      (fun p => (p : ℝ)⁻¹)
    change B - Real.log ε < ∑ p ∈ V, (p : ℝ)⁻¹ at hu
    dsimp only [S] at high
    linarith only [hu, low, high, split]
  calc
    _ ≤ ∏ p ∈ T, Real.exp (-(p : ℝ)⁻¹) := by
      refine Finset.prod_le_prod ?_ (fun _ _ => Real.one_sub_le_exp_neg _)
      intro p hp
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (ht p hp).one_lt.le))
    _ = Real.exp (-(∑ p ∈ T, (p : ℝ)⁻¹)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith only [large])
    _ = ε := Real.exp_log he

end Shrink

namespace Blocks

/-- Each new block is chosen entirely above the previous ones. -/
theorem blocks (k N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Fin k → Finset ℕ,
      (∀ i, (∀ p ∈ S i, Nat.Prime p ∧ N < p) ∧ (∏ p ∈ S i, (1 - (p:ℝ)⁻¹)) < ε) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) := by
  induction k generalizing N with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨T,ht,prod⟩ := Shrink.tail N he
    obtain ⟨S,hs,D⟩ := ih (max N (T.sup id))
    have dis (i : Fin k) : Disjoint T (S i) := by
      apply Finset.disjoint_left.mpr
      intro p hp hpi
      have high := ((hs i).1 p hpi).2
      have low : p ≤ T.sup id := Finset.le_sup (f := id) hp
      exact high.not_ge (low.trans (le_max_right _ _))
    refine ⟨Fin.cons T S, ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero]
        exact ⟨ht,prod T (Finset.Subset.refl _) (fun p hp => (ht p hp).1)⟩
      · rename_i i
        rw [Fin.cons_succ]
        refine ⟨?_,(hs i).2⟩
        intro p hp
        obtain ⟨prime,high⟩ := (hs i).1 p hp
        exact ⟨prime,(le_max_left _ _).trans_lt high⟩
    · intro i j
      dsimp only
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · rename_i j
        rw [Fin.cons_zero, Fin.cons_succ]
        exact fun _ => dis j
      · rename_i i
        rw [Fin.cons_zero, Fin.cons_succ]
        exact fun _ => (dis i).symm
      · rename_i i j
        rw [Fin.cons_succ, Fin.cons_succ]
        exact fun h => D (fun e => h (congrArg Fin.succ e))

/-- If every block contained an exceptional element or q itself, distinct
representatives would leave at least k exceptional elements after erasing q. -/
theorem missed {k : ℕ} (S : Fin (k+1) → Finset ℕ)
    (D : Pairwise (fun i j => Disjoint (S i) (S j))) (q : ℕ) (P : ℕ → Prop)
    (h : ¬ ∃ A : Finset ℕ, k ≤ A.card ∧ ∀ p ∈ A, P p) :
    ∃ i, ∀ p ∈ S i, q ≠ p ∧ ¬ P p := by
  by_contra miss
  have hit (i) : ∃ p ∈ S i, q = p ∨ P p := by
    by_contra! hnone
    exact miss ⟨i,hnone⟩
  choose f hf hg using hit
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (D ne) (hf i) (eq.symm ▸ hf j)
  let A := Finset.univ.image f
  have card : A.card = k+1 := by
    rw [show A = Finset.univ.image f from rfl,Finset.card_image_of_injective _ inj]
    simp
  apply h
  refine ⟨A.erase q, ?_, ?_⟩
  · have le : A.card - 1 ≤ (A.erase q).card := Finset.pred_card_le_card_erase
    omega
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact (hg i).resolve_left ne.symm

end Blocks

/-- For fixed N and k, the logarithmically weighted prime bases with fewer than
k Wieferich primes above N contribute zero mass in the limit. -/
theorem few (N k : ℕ) [DecidablePred (fun q : ℕ => ¬ ∃ A : Finset ℕ,
    k ≤ A.card ∧ ∀ p ∈ A, N < p ∧ IsWieferichPrimeBase q p)] :
    Tendsto (fun s : ℝ => (s-1) * ∑' q : ℕ,
      if q.Prime ∧ (¬ ∃ A : Finset ℕ, k ≤ A.card ∧ ∀ p ∈ A, N < p ∧ IsWieferichPrimeBase q p)
      then Real.log q / (q : ℝ)^s else 0) (𝓝[>] 1) (𝓝 0) := by
  let rare := fun q : ℕ => ¬ ∃ A : Finset ℕ,
    k ≤ A.card ∧ ∀ p ∈ A, N < p ∧ IsWieferichPrimeBase q p
  let w := fun (s : ℝ) (q : ℕ) =>
    if q.Prime ∧ rare q then Real.log q / (q : ℝ)^s else 0
  change Tendsto (fun s : ℝ => (s-1) * ∑' q : ℕ, w s q) _ _
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hl.trans_le (mul_nonneg (sub_nonneg.mpr (le_of_lt hs))
      (tsum_nonneg fun q => by
        dsimp only [w]
        split_ifs with h
        · exact PrimePatterns.weight_nonneg h.1 s
        · exact le_rfl))
  intro ε he
  obtain ⟨S,good,D⟩ := Blocks.blocks (k+1) N
    (show 0 < ε / ((k:ℝ)+1) by positivity)
  let R (i : Fin (k+1)) := ∏ p ∈ S i, (1 - (p:ℝ)⁻¹)
  have small : (∑ i, R i) < ε := calc
    _ < ∑ _i : Fin (k+1), ε / ((k:ℝ)+1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => (good i).2)
    _ = ε := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
      push_cast
      field_simp
  let avoid := fun (i : Fin (k+1)) (q : ℕ) =>
    ∀ p ∈ S i, q ≠ p ∧ ¬ IsWieferichPrimeBase q p
  let f := fun (s : ℝ) (i : Fin (k+1)) (q : ℕ) =>
    if q.Prime ∧ avoid i q then Real.log q / (q : ℝ)^s else 0
  have limit := tendsto_finsetSum
    (f := fun i : Fin (k+1) => fun s : ℝ => (s-1) * ∑' q : ℕ, f s i q)
    (a := R) Finset.univ
    (fun i _ => survivors (S := S i) (fun p hp => ((good i).1 p hp).1))
  filter_upwards [self_mem_nhdsWithin, limit.eventually_lt_const small] with s hs upper
  have hs' : 1 < s := hs
  have sf (i : Fin (k+1)) (_ : i ∈ Finset.univ) : Summable (f s i) :=
    PrimePatterns.weight_sum hs' (avoid i)
  apply lt_of_le_of_lt _ upper
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum sf]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs'.le)
  refine Summable.tsum_le_tsum ?_ (PrimePatterns.weight_sum hs' rare) (summable_sum sf)
  intro q
  have nn (i : Fin (k+1)) (_ : i ∈ Finset.univ) : 0 ≤ f s i q := by
    dsimp only [f]
    split_ifs with h
    · exact PrimePatterns.weight_nonneg h.1 s
    · exact le_rfl
  dsimp only [w]
  by_cases hit : q.Prime ∧ rare q
  · obtain ⟨i,hi⟩ := Blocks.missed S D q
      (fun p => N < p ∧ IsWieferichPrimeBase q p) hit.2
    have survivor : avoid i q := by
      intro p hp
      exact ⟨(hi p hp).1,fun h => (hi p hp).2 ⟨((good i).1 p hp).2,h⟩⟩
    refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ i))
    simp only [f,if_pos hit,if_pos (And.intro hit.1 survivor),le_refl]
  · rw [if_neg hit]
    exact Finset.sum_nonneg nn

namespace Converse
open Filter Topology

/-- Each prime base is excluded by a witness above N once the cutoff
passes that witness. The summable prime weights control the entire sum. -/
theorem small (W : ℕ → ℕ → Prop) [DecidableRel W]
    (inf : ∀ q : ℕ, q.Prime → {p | p.Prime ∧ W q p}.Infinite)
    (N : ℕ) {s : ℝ} (hs : 1 < s) {ε : ℝ} (he : 0 < ε) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ N < p) :
    ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ N < p) ∧
      (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ W q p)
        then Real.log q / (q : ℝ)^s else 0) < ε := by
  let A (n : ℕ) := S ∪ (Finset.range (n+1)).filter (fun p => p.Prime ∧ N < p)
  let F (n q : ℕ) := if q.Prime ∧ (∀ p ∈ A n, ¬ W q p)
    then Real.log q / (q : ℝ)^s else 0
  have point (q : ℕ) : Tendsto (fun n => F n q) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hq : q.Prime
    · obtain ⟨p,⟨hp,hw⟩,gt⟩ := (inf q hq).exists_gt N
      filter_upwards [eventually_ge_atTop p] with n hn
      have mem : p ∈ A n := Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hp, gt⟩))
      have bad : ¬ (q.Prime ∧ ∀ r ∈ A n, ¬ W q r) := fun h => h.2 p mem hw
      simp only [F, if_neg bad]
    · exact Eventually.of_forall (fun n => by simp [F, hq])
  have lim : Tendsto (fun n => ∑' q, F n q) atTop (𝓝 (∑' _q : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => 0)
      (LogMass.prime_summable hs).norm point ?_
    refine Eventually.of_forall (fun n q => ?_)
    dsimp only [F]
    by_cases h : q.Prime ∧ ∀ p ∈ A n, ¬ W q p
    · rw [if_pos h, if_pos h.1]
    · rw [if_neg h, norm_zero]
      exact norm_nonneg _
  rw [tsum_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (Iio_mem_nhds he)).exists
  refine ⟨A n, Finset.subset_union_left, ?_, hn⟩
  intro p hp
  rcases Finset.mem_union.mp hp with hs | hr
  · exact hS p hs
  · exact (Finset.mem_filter.mp hr).2

end Converse

/-- The first part follows unconditionally from the exact density. -/
theorem density_small : H1 := by
  intro N η hη
  obtain ⟨S,hS,small⟩ := Shrink.tail N hη
  refine ⟨S,hS,?_⟩
  intro T sub hT
  have hp := fun p hp => (hT p hp).1
  exact ⟨_,small T sub hp,full_survivors hp⟩

/-- Each fixed prime base that fails all tests contributes a term bounded
away from zero uniformly for 1 < s ≤ 2. -/
theorem obstruction {a : ℕ} (ha : a.Prime) {s : ℝ} (hs : 1 < s) (h2 : s ≤ 2)
    {T : Finset ℕ} (miss : ∀ p ∈ T, ¬ IsWieferichPrimeBase a p) :
    Real.log a / (a : ℝ)^2 ≤
      ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
        then Real.log q / (q : ℝ)^s else 0 := by
  have gt : 1 < (a : ℝ) := by exact_mod_cast ha.one_lt
  let g := fun q : ℕ => ∀ p ∈ T, ¬ IsWieferichPrimeBase q p
  have h := PrimePatterns.weight_sum hs g
  have lower := h.le_tsum a (by
    intro q _
    split_ifs with hq
    · exact PrimePatterns.weight_nonneg hq.1 s
    · exact le_rfl)
  rw [if_pos (show a.Prime ∧ g a from ⟨ha,miss⟩)] at lower
  refine le_trans ?_ lower
  apply div_le_div_of_nonneg_left (Real.log_pos gt).le (by positivity)
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le gt.le h2

theorem sufficient (small : H1) (bias : H2) :
    ∀ a : ℕ, a.Prime → {p : ℕ | IsWieferichPrimeBase a p}.Infinite := by
  intro a ha fin
  obtain ⟨N,hN⟩ := Set.Finite.bddAbove fin
  let d := Real.log a / (a : ℝ)^2
  have gt : 1 < (a : ℝ) := by exact_mod_cast ha.one_lt
  have dp : 0 < d := div_pos (Real.log_pos gt) (by positivity)
  obtain ⟨s,hs,hs2,step⟩ := bias N (d/3) 1 (by positivity) (by norm_num)
  have sp := sub_pos.mpr hs
  obtain ⟨S,hS,density⟩ := small N ((d/3)*(s-1)) (by positivity)
  obtain ⟨T,sub,hT,upper⟩ := step S hS
  obtain ⟨c,hc,lim⟩ := density T sub hT
  have low := obstruction ha hs (by linarith) (T := T) (by
    intro p hp
    have big := (hT p hp).2
    exact fun w => by
      have := hN (show p ∈ {r | IsWieferichPrimeBase a r} from w)
      omega)
  have bd : d ≤ d/3 + c/(s-1) := low.trans (upper c lim)
  have lt := (div_lt_iff₀ sp).mpr hc
  linarith

theorem necessary
    (inf : ∀ a : ℕ, a.Prime → {p : ℕ | IsWieferichPrimeBase a p}.Infinite) : H2 := by
  intro N ε δ he hd
  have hs : (1:ℝ) < 1+δ := by linarith
  refine ⟨1+δ,hs,le_rfl,?_⟩
  intro S hS
  have inf' : ∀ a : ℕ, a.Prime → {p : ℕ | p.Prime ∧ IsWieferichPrimeBase a p}.Infinite := by
    intro a ha
    exact (inf a ha).mono fun _ h => ⟨IsWieferichPrimeBase.prime h,h⟩
  obtain ⟨T,sub,hT,small⟩ := Converse.small IsWieferichPrimeBase inf' N hs he S hS
  refine ⟨T,sub,hT,?_⟩
  intro c lim
  have eq := tendsto_nhds_unique lim (full_survivors (fun p hp => (hT p hp).1))
  have cp : 0 ≤ c := by
    rw [eq]
    refine Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_)
    exact_mod_cast (hT p hp).1.one_lt.le
  exact small.le.trans (le_add_of_nonneg_right (div_nonneg cp (sub_pos.mpr hs).le))

theorem diagonal_iff :
    H2 ↔ ∀ a : ℕ, a.Prime → {p : ℕ | IsWieferichPrimeBase a p}.Infinite :=
  ⟨sufficient density_small,necessary⟩

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2.H1 := by
  exact sufficient

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1

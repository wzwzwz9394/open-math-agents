import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Lifting a character to a simultaneous eigenline

Choose a minimal prime below the kernel of the residual character. It
annihilates some nonzero element of the finite algebra. Faithfulness
then puts a nonzero invariant subspace on this component inside the
given representation. A minimal such subspace has scalar action. The
kernel of the resulting character is the chosen prime by incomparability,
so the original residue map descends to its image.
-/

namespace CuspidalLift

private lemma eigenline {B V : Type} [CommRing B] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : B →+* Module.End ℂ V) (y : B) (hy : ρ y ≠ 0) :
    ∃ (v : V) (χ : B →+* ℂ), v ≠ 0 ∧ v ∈ LinearMap.range (ρ y) ∧
      ∀ b : B, ρ b v = χ b • v := by
  classical
  have comm (a b : B) (w : V) : ρ a (ρ b w) = ρ b (ρ a w) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm a b, map_mul, Module.End.mul_apply]
  let good (P : Submodule ℂ V) := P ≤ LinearMap.range (ρ y) ∧ P ≠ ⊥ ∧
    ∀ b : B, ∀ w ∈ P, ρ b w ∈ P
  have existsDim : ∃ n : ℕ, ∃ P : Submodule ℂ V, good P ∧ Module.finrank ℂ P = n := by
    refine ⟨_, LinearMap.range (ρ y), ⟨le_rfl, mt LinearMap.range_eq_bot.mp hy, ?_⟩, rfl⟩
    rintro b _ ⟨w, rfl⟩
    exact ⟨ρ b w, comm y b w⟩
  obtain ⟨P, ⟨hp, hn, stable⟩, hdim⟩ := Nat.find_spec existsDim
  haveI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hn
  have scalar (b : B) : ∃ c : ℂ, ∀ w ∈ P, ρ b w = c • w := by
    let f : Module.End ℂ P := (ρ b).restrict (stable b)
    obtain ⟨c, hc⟩ := f.exists_eigenvalue
    obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
    let Q := P ⊓ (ρ b).eigenspace c
    have hQ : good Q := by
      refine ⟨le_trans inf_le_left hp, ?_, ?_⟩
      · have hz' : (z : V) ∈ Q := by
          refine ⟨z.property, Module.End.mem_eigenspace_iff.mpr ?_⟩
          exact congrArg (fun w : P => (w : V)) hz.apply_eq_smul
        intro h
        rw [h] at hz'
        exact hz.2 (Subtype.ext ((Submodule.mem_bot ℂ).mp hz'))
      · rintro a w ⟨hw, he⟩
        refine ⟨stable a w hw, Module.End.mem_eigenspace_iff.mpr ?_⟩
        rw [comm b a, Module.End.mem_eigenspace_iff.mp he, map_smul]
    have heq : Q = P := by
      by_contra ne
      have hlt : Q < P := lt_of_le_of_ne inf_le_left ne
      exact Nat.find_min existsDim
        ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hdim) ⟨Q, hQ, rfl⟩
    refine ⟨c, fun w hw => Module.End.mem_eigenspace_iff.mp ?_⟩
    have hw' : w ∈ Q := heq.symm ▸ hw
    exact hw'.2
  obtain ⟨v, hvP, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  choose c h using scalar
  have e (b : B) : ρ b v = c b • v := h b v hvP
  let χ : B →+* ℂ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hv
        change c 1 • v = (1 : ℂ) • v
        rw [← e, map_one, Module.End.one_apply, one_smul]
      map_mul' := by
        intro a b
        apply smul_left_injective ℂ hv
        change c (a*b) • v = (c a * c b) • v
        rw [← e, map_mul, Module.End.mul_apply, e b, map_smul, e a,
          mul_comm (c a) (c b), mul_smul]
      map_zero' := by
        apply smul_left_injective ℂ hv
        change c 0 • v = (0 : ℂ) • v
        rw [← e, map_zero, LinearMap.zero_apply, zero_smul]
      map_add' := by
        intro a b
        apply smul_left_injective ℂ hv
        change c (a+b) • v = (c a + c b) • v
        rw [← e, map_add, LinearMap.add_apply, e a, e b, add_smul] }
  exact ⟨v, χ, hv, hp hvP, e⟩

private lemma component {B : Type} [CommRing B] [Module.Finite ℤ B] (p : Ideal B)
    (hp : p ∈ (⊥ : Ideal B).minimalPrimes) :
    ∃ y : B, y ≠ 0 ∧ ∀ b ∈ p, b * y = 0 := by
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite ℤ B
  have ha : IsAssociatedPrime p B := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes B B
    rw [Module.annihilator_eq_bot.mpr inferInstance]
    exact hp
  obtain ⟨hprime, y, hy⟩ := isAssociatedPrime_iff.mp ha
  refine ⟨y, ?_, ?_⟩
  · intro h
    apply hprime.one_notMem
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul, h]
  · intro b hb
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at hb
    exact hb

private lemma full_kernel {B : Type} [CommRing B] [Module.Finite ℤ B] (p : Ideal B)
    [p.IsPrime] (χ : B →+* ℂ) (h : p ≤ RingHom.ker χ) : p = RingHom.ker χ := by
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := ℤ) p _ h
  refine le_antisymm (Ideal.comap_mono h) ?_
  intro z hz
  rw [Ideal.mem_under, RingHom.mem_ker, algebraMap_int_eq, Int.coe_castRingHom,
    map_intCast, Int.cast_eq_zero] at hz
  rw [hz]
  exact Ideal.zero_mem _

end CuspidalLift

open CuspidalLift

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro B V k _ _ _ _ _ _ ρ hρ φ
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker φ) bot_le
  haveI : p.IsPrime := hp.1.1
  obtain ⟨y, hy, ann⟩ := component p hp
  obtain ⟨v, χ, hv, hmem, he⟩ := eigenline ρ y (fun e => hy (hρ (e.trans (map_zero ρ).symm)))
  have hker : p = RingHom.ker χ := by
    apply full_kernel
    intro b hb
    apply RingHom.mem_ker.mpr
    apply smul_left_injective ℂ hv
    change χ b • v = (0 : ℂ) • v
    rw [← he, zero_smul]
    obtain ⟨w, rfl⟩ := hmem
    rw [← Module.End.mul_apply, ← map_mul, ann b hb, map_zero, LinearMap.zero_apply]
  let R := χ.toIntAlgHom.range
  let u : B →+* R := χ.toIntAlgHom.rangeRestrict.toRingHom
  have hs : Function.Surjective u := χ.toIntAlgHom.rangeRestrict_surjective
  have hk : RingHom.ker u ≤ RingHom.ker φ := by
    intro b hb
    apply hpk
    rw [hker, RingHom.mem_ker]
    exact congrArg (fun z : R => (z : ℂ)) (RingHom.mem_ker.mp hb)
  let ψ : R →+* k := u.liftOfSurjective hs ⟨φ, hk⟩
  refine ⟨v, R, u, ψ, hv, fun b => ⟨?_, he b⟩⟩
  exact u.liftOfSurjective_comp_apply hs ⟨φ, hk⟩ b

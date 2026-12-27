import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Quadratic twisting in the additive case

At a prime of at least five with sufficiently divisible invariants,
lower the absolute discriminant by its sixth power. Keep the original
set of excluded primes throughout induction. The two powers of the
prime introduced by the analytic twist fit inside the removed factor.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve

def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ)^2 ∣ W.c₄ → ¬ (p : ℤ)^3 ∣ W.c₆) →
    ∀ D : ℕ, 0 < D → W.Δ.natAbs ∣ D → ∀ b : ℕ, ∃ ℓ > b, ℓ.Prime ∧ ∃ m : ℕ, 0 < m ∧ m ∣ W.Δ.natAbs ∧
    let V := CuspForm ((Gamma0 m).map (mapGL ℝ)) 2
    ∀ (B : Type) [CommRing B] [Module.Finite ℤ B]
      (ρ : B →+* Module.End ℂ V) (t : ℕ → B), Function.Injective ρ →
    (∀ p < ℓ, p.Prime → ¬ p ∣ D → ∀ f : V, ∀ τ : ℍ,
      ρ (t p) f τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) →
    ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : B →+* k),
      ∀ p < ℓ, p.Prime → ¬ p ∣ D →
        φ (t p) = (((p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : k)

def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → ∀ (p : ℕ) [Fact p.Prime],
    5 ≤ p → (p : ℤ) ^ 2 ∣ W.c₄ → (p : ℤ) ^ 3 ∣ W.c₆ →
    ∃ V : WeierstrassCurve ℤ, V.Δ ≠ 0 ∧ W.Δ = (p : ℤ) ^ 6 * V.Δ ∧
      ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ W.Δ →
        (q : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) =
          legendreSym p q *
            ((q : ℤ) + 1 - (Nat.card (V.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ))

def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let V := fun M : ℕ => CuspForm ((Gamma0 M).map (mapGL ℝ)) 2
    let E := fun (M q : ℕ) (A : Module.End ℂ (V M)) => ∀ f : V M, ∀ z : ℍ,
      A f z = (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) +
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q,
          f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ)))
    ∃ U : ℕ → Module.End ℂ (V m), (∀ q : ℕ, q.Prime → ¬ q ∣ m → E m q (U q)) ∧
    ∀ f : V m, f ≠ 0 → ∃ L : V m →ₗ[ℂ] V (p^2*m), L f ≠ 0 ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ p*m →
        ∀ A : Module.End ℂ (V (p^2*m)), E (p^2*m) q A →
          ∀ g, A (L g) = (legendreSym p q : ℂ) • L (U q g)

def H4 : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∀ (P : ℕ → Prop) (a : ℕ → ℤ)
    (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : ℕ → Module.End ℂ V),
    (∀ (A : Type) [CommRing A] [Module.Finite ℤ A] (σ : A →+* Module.End ℂ V)
      (x : ℕ → A), Function.Injective σ → (∀ q, P q → σ (x q) = T q) →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : A →+* k),
        ∀ q, P q → φ (x q) = (a q : k)) →
    ∀ (B : Type) [CommRing B] [Module.Finite ℤ B] (ρ : B →+* Module.End ℂ W)
      (t : ℕ → B), (∀ f : V, f ≠ 0 → ∃ L : V →ₗ[ℂ] W,
        L f ≠ 0 ∧ ∀ q, P q → ∀ g, ρ (t q) (L g) = L (T q g)) →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : B →+* k),
        ∀ q, P q → φ (t q) = (a q : k)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro base lower operators transfer W₀ h₀ _ _ b
  let D := W₀.Δ.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr h₀
  let R := fun W : WeierstrassCurve ℤ => ∃ ℓ > b, ℓ.Prime ∧ ∃ m : ℕ, 0 < m ∧ m ∣ W.Δ.natAbs ∧
    let V := CuspForm ((Gamma0 m).map (mapGL ℝ)) 2
    ∀ (B : Type) [CommRing B] [Module.Finite ℤ B]
      (ρ : B →+* Module.End ℂ V) (t : ℕ → B), Function.Injective ρ →
    (∀ p < ℓ, p.Prime → ¬ p ∣ D → ∀ f : V, ∀ τ : ℍ,
      ρ (t p) f τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) →
    ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : B →+* k),
      ∀ p < ℓ, p.Prime → ¬ p ∣ D →
        φ (t p) = (((p : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : k)
  suffices aux : ∀ M : ℕ, ∀ W : WeierstrassCurve ℤ,
      W.Δ.natAbs = M → W.Δ ≠ 0 → W.Δ.natAbs ∣ D → R W by
    obtain ⟨ℓ,hl,hprime,m,hm,hd,hres⟩ := aux D W₀ rfl h₀ dvd_rfl
    refine ⟨ℓ,hl,hprime,m,hm,hd,?_⟩
    intro _ B _ _ ρ t hi ht
    obtain ⟨k,hk,hchar,φ,hφ⟩ := hres B ρ t hi (by
      intro q hq hp hg
      exact ht q hq hp (fun h => hg (h.trans hd)))
    refine ⟨k,hk,hchar,φ,?_⟩
    intro q hq hp hg
    exact hφ q hq hp (fun h => hg (Int.natCast_dvd.mpr h))
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro W hM hW hd
    by_cases bad : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (p : ℤ)^2 ∣ W.c₄ ∧ (p : ℤ)^3 ∣ W.c₆
    · obtain ⟨p,hp,hp5,h4,h6⟩ := bad
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨W',hW',hδ,htwist⟩ := lower W hW p hp5 h4 h6
      have he : W.Δ.natAbs = p^6 * W'.Δ.natAbs := by
        rw [hδ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hp6 : 1 < p^6 := one_lt_pow₀ hp.one_lt (by decide)
      have hlt : W'.Δ.natAbs < M := by
        rw [← hM, he]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp6 (Int.natAbs_pos.mpr hW')
      have hd' : W'.Δ.natAbs ∣ D :=
        (show W'.Δ.natAbs ∣ W.Δ.natAbs by rw [he]; exact dvd_mul_left _ _).trans hd
      obtain ⟨ℓ,hℓ,hprime,m,hm,hm',hs⟩ := ih _ hlt W' rfl hW' hd'
      have liftlevel (i : ℕ) (hi : i ≤ 6) : p^i*m ∣ W.Δ.natAbs := by
        rw [he]
        exact Nat.mul_dvd_mul (pow_dvd_pow p hi) hm'
      have hpm : p*m ∣ D := by simpa using (liftlevel 1 (by decide)).trans hd
      have hp0 := hp.pos
      refine ⟨ℓ,hℓ,hprime,p^2*m,by positivity,liftlevel 2 (by decide),?_⟩
      intro _ B _ _ ρ t _ ht
      let P := fun q : ℕ => q < ℓ ∧ q.Prime ∧ ¬ q ∣ D
      let V := fun N : ℕ => CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
      let a := fun q : ℕ => (q : ℤ) + 1 -
        (Nat.card (W'.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ)
      let χ := fun q : ℕ => legendreSym p q
      have hχ (q : ℕ) (hq : P q) : χ q * χ q = 1 := by
        rw [← sq]
        apply legendreSym.sq_one
        rw [Int.cast_natCast]
        intro hz
        have heq := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp
          ((ZMod.natCast_eq_zero_iff q p).mp hz)
        exact hq.2.2 ((show q ∣ p*m by rw [heq]; exact dvd_mul_right _ _).trans hpm)
      obtain ⟨U,hU,hsep⟩ := operators m hm p hp5
      have small : ∀ (A : Type) [CommRing A] [Module.Finite ℤ A]
          (σ : A →+* Module.End ℂ (V m)) (x : ℕ → A),
          Function.Injective σ → (∀ q, P q → σ (x q) = U q) →
          ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : A →+* k),
            ∀ q, P q → φ (x q) = (a q : k) := by
        intro A _ _ σ x hσ hx
        obtain ⟨k,hk,hc,φ,hφ⟩ := hs A σ x hσ (by
          intro q hql hq hg
          rw [hx q ⟨hql,hq,hg⟩]
          exact hU q hq (fun h => hg (h.trans (hm'.trans hd'))))
        refine ⟨k,hk,hc,φ,?_⟩
        intro q hq
        simpa only [a, Int.cast_sub, Int.cast_add, Int.cast_one] using hφ q hq.1 hq.2.1 hq.2.2
      obtain ⟨k,hk,hc,φ,hφ⟩ := transfer ℓ hprime P a (V m) (V (p^2*m)) U small
        B ρ (fun q => (χ q : B) * t q) (by
          intro f hf
          obtain ⟨L,hfL,hL⟩ := hsep f hf
          refine ⟨L,hfL,?_⟩
          intro q hq g
          have hg : ¬ q ∣ p*m := fun h => hq.2.2 (h.trans hpm)
          have e := hL q hq.2.1 hg (ρ (t q)) (ht q hq.1 hq.2.1 hq.2.2) g
          have hsq : (χ q : ℂ) * (χ q : ℂ) = 1 := by exact_mod_cast hχ q hq
          change ρ ((χ q : B) * t q) (L g) = L (U q g)
          rw [map_mul, map_intCast, Module.End.mul_apply, Module.End.intCast_apply,
            ← Int.cast_smul_eq_zsmul ℂ, e, smul_smul, hsq, one_smul])
      refine ⟨k,hk,hc,φ,?_⟩
      intro q hql hq hg
      have hsq : (χ q : k) * (χ q : k) = 1 := by
        rw [← Int.cast_mul, hχ q ⟨hql,hq,hg⟩, Int.cast_one]
      have hv := hφ q ⟨hql,hq,hg⟩
      change φ ((χ q : B) * t q) = (a q : k) at hv
      rw [map_mul, map_intCast] at hv
      suffices h : φ (t q) = (((q : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) : ℤ) : k) by
        simpa only [Int.cast_sub, Int.cast_add, Int.cast_one] using h
      rw [htwist q hq (fun h => hg ((Int.natCast_dvd.mp h).trans hd)), Int.cast_mul]
      change φ (t q) = (χ q : k) * (a q : k)
      rw [← hv, ← mul_assoc, hsq, one_mul]
    · exact base W hW (fun p hp h5 h4 h6 => bad ⟨p,hp,h5,h4,h6⟩) D hD hd b

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

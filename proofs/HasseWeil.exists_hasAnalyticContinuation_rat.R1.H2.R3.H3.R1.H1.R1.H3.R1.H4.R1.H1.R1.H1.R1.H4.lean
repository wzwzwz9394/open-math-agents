import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.P_HasseWeil_HeckeLift

private theorem hecke_lift_mod_ell
    (ℓ : ℕ) (_hℓ : ℓ.Prime) (P : ℕ → Prop) (a : ℕ → ℤ)
    (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : ℕ → Module.End ℂ V)
    (hV : ∀ (A : Type) [CommRing A] [Module.Finite ℤ A] (σ : A →+* Module.End ℂ V)
      (x : ℕ → A), Function.Injective σ → (∀ q, P q → σ (x q) = T q) →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : A →+* k),
        ∀ q, P q → φ (x q) = (a q : k))
    (B : Type) [CommRing B] [Module.Finite ℤ B] (ρ : B →+* Module.End ℂ W)
    (t : ℕ → B)
    (hL : ∀ f : V, f ≠ 0 → ∃ L : V →ₗ[ℂ] W,
      L f ≠ 0 ∧ ∀ q, P q → ∀ g, ρ (t q) (L g) = L (T q g)) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ) (φ : B →+* k),
      ∀ q, P q → φ (t q) = (a q : k) := by
  classical
  let evB : FreeAlgebra ℤ {q : ℕ // P q} →ₐ[ℤ] B :=
    FreeAlgebra.lift ℤ (fun q : {q : ℕ // P q} => t q.1)
  let evV : FreeAlgebra ℤ {q : ℕ // P q} →ₐ[ℤ] Module.End ℂ V :=
    FreeAlgebra.lift ℤ (fun q : {q : ℕ // P q} => T q.1)
  have hintertwine : ∀ (L : V →ₗ[ℂ] W),
      (∀ q, P q → ∀ g, ρ (t q) (L g) = L (T q g)) →
      ∀ (F : FreeAlgebra ℤ {q : ℕ // P q}) (g : V),
        ρ (evB F) (L g) = L (evV F g) := by
    intro L hLint F
    refine FreeAlgebra.induction ℤ {q : ℕ // P q}
      (motive := fun F => ∀ g : V, ρ (evB F) (L g) = L (evV F g)) ?_ ?_ ?_ ?_ F
    · intro r g
      have h1 : evB (algebraMap ℤ _ r) = (r : B) := by simp [evB]
      have h2 : evV (algebraMap ℤ _ r) = (r : Module.End ℂ V) := by simp [evV]
      rw [h1, h2, map_intCast]
      change (r : ℤ) • L g = L ((r : ℤ) • g)
      rw [map_zsmul]
    · intro q g
      simp only [evB, evV, FreeAlgebra.lift_ι_apply]
      exact hLint q.1 q.2 g
    · intro F₁ F₂ h₁ h₂ g
      simp only [map_mul, Module.End.mul_apply, h₂, h₁]
    · intro F₁ F₂ h₁ h₂ g
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
  have hker_le : ∀ F : FreeAlgebra ℤ {q : ℕ // P q}, evB F = 0 → evV F = 0 := by
    intro F hF
    ext g
    by_contra hne
    obtain ⟨L, hLf, hLint⟩ := hL (evV F g) hne
    have h0 := hintertwine L hLint F g
    rw [hF, map_zero, LinearMap.zero_apply] at h0
    exact hLf h0.symm
  let B₀ : Subring B := evB.toRingHom.range
  have hB₀_fin : Module.Finite ℤ B₀ := by
    have : IsNoetherian ℤ B := inferInstance
    have hfg : (B₀.toAddSubgroup.toIntSubmodule).FG := IsNoetherian.noetherian _
    exact Module.Finite.iff_fg.mpr hfg
  let lift0 : B₀ → FreeAlgebra ℤ {q : ℕ // P q} := fun y =>
    Classical.choose (RingHom.mem_range.mp y.2)
  have hlift0 : ∀ y : B₀, evB (lift0 y) = y.1 := fun y =>
    Classical.choose_spec (RingHom.mem_range.mp y.2)
  let ψ : B₀ →+* Module.End ℂ V :=
    { toFun := fun y => evV (lift0 y)
      map_one' := by
        have h1 : evB (lift0 1 - 1) = 0 := by
          rw [map_sub, hlift0 1, map_one]; exact sub_self _
        have h2 := hker_le _ h1
        rw [map_sub, map_one, sub_eq_zero] at h2
        exact h2
      map_mul' := fun y₁ y₂ => by
        have h1 : evB (lift0 (y₁ * y₂) - lift0 y₁ * lift0 y₂) = 0 := by
          rw [map_sub, map_mul, hlift0 (y₁ * y₂), hlift0 y₁, hlift0 y₂]
          exact sub_self _
        have h2 := hker_le _ h1
        rw [map_sub, map_mul, sub_eq_zero] at h2
        exact h2
      map_zero' := by
        have h1 : evB (lift0 0) = 0 := hlift0 0
        exact hker_le _ h1
      map_add' := fun y₁ y₂ => by
        have h1 : evB (lift0 (y₁ + y₂) - (lift0 y₁ + lift0 y₂)) = 0 := by
          rw [map_sub, map_add, hlift0 (y₁ + y₂), hlift0 y₁, hlift0 y₂]
          exact sub_self _
        have h2 := hker_le _ h1
        rw [map_sub, map_add, sub_eq_zero] at h2
        exact h2 }
  have hψ_ev : ∀ F : FreeAlgebra ℤ {q : ℕ // P q},
      ψ ⟨evB F, RingHom.mem_range.mpr ⟨F, rfl⟩⟩ = evV F := by
    intro F
    change evV (lift0 ⟨evB F, RingHom.mem_range.mpr ⟨F, rfl⟩⟩) = evV F
    have h1 : evB (lift0 ⟨evB F, RingHom.mem_range.mpr ⟨F, rfl⟩⟩ - F) = 0 := by
      rw [map_sub, hlift0, sub_self]
    have h2 := hker_le _ h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  let I : Ideal B₀ := RingHom.ker ψ
  let A := B₀ ⧸ I
  have : Module.Finite ℤ A := Module.Finite.of_surjective
    (Ideal.Quotient.mk I).toIntLinearMap Ideal.Quotient.mk_surjective
  let σ : A →+* Module.End ℂ V := RingHom.kerLift ψ
  have hσ_inj : Function.Injective σ := RingHom.kerLift_injective ψ
  let x : ℕ → A := fun q =>
    if hq : P q then
      Ideal.Quotient.mk I ⟨t q, RingHom.mem_range.mpr ⟨FreeAlgebra.ι ℤ ⟨q, hq⟩, by simp [evB]⟩⟩
    else 0
  have hx : ∀ q, P q → σ (x q) = T q := by
    intro q hq
    simp only [x, dif_pos hq, σ]
    have ht : (⟨t q, RingHom.mem_range.mpr ⟨FreeAlgebra.ι ℤ ⟨q, hq⟩, by simp [evB]⟩⟩ : B₀) =
        ⟨evB (FreeAlgebra.ι ℤ ⟨q, hq⟩), RingHom.mem_range.mpr ⟨FreeAlgebra.ι ℤ ⟨q, hq⟩, rfl⟩⟩ := by
      ext; simp [evB]
    rw [ht]
    change ψ ⟨evB (FreeAlgebra.ι ℤ ⟨q, hq⟩), RingHom.mem_range.mpr ⟨FreeAlgebra.ι ℤ ⟨q, hq⟩, rfl⟩⟩ = T q
    rw [hψ_ev]
    simp [evV]
  obtain ⟨k, hkField, hkChar, φA, hφA⟩ := hV A σ x hσ_inj hx
  let φ₀ : B₀ →+* k := φA.comp (Ideal.Quotient.mk I)
  let p₀ : Ideal B₀ := RingHom.ker φ₀
  have : p₀.IsPrime := RingHom.ker_isPrime φ₀
  have hInt : Algebra.IsIntegral B₀ B := by
    have : Module.Finite B₀ B := Module.Finite.of_restrictScalars_finite ℤ B₀ B
    exact Algebra.IsIntegral.of_finite B₀ B
  have hinj : Function.Injective (algebraMap B₀ B) := Subtype.val_injective
  obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral p₀ (⊥ : Ideal B)
      (by simp [Ideal.comap_bot_of_injective _ hinj])
  have : Q.IsPrime := hQ_prime
  let k' := FractionRing (B ⧸ Q)
  let φ : B →+* k' := (algebraMap (B ⧸ Q) k').comp (Ideal.Quotient.mk Q)
  have hchar' : CharP k' ℓ := by
    rw [charP_iff]
    intro n
    have h1 : (n : k') = 0 ↔ (n : B ⧸ Q) = 0 := by
      rw [← map_natCast (algebraMap (B ⧸ Q) k')]
      exact (IsFractionRing.injective (B ⧸ Q) k').eq_iff' (map_zero _)
    have h2 : (n : B ⧸ Q) = 0 ↔ (n : B) ∈ Q := by
      rw [← map_natCast (Ideal.Quotient.mk Q)]
      exact Ideal.Quotient.eq_zero_iff_mem
    have h3 : (n : B) ∈ Q ↔ (n : B₀) ∈ p₀ := by
      have hcast : (n : B) = algebraMap B₀ B (n : B₀) := by simp
      rw [hcast, ← Ideal.mem_comap, hQ_over]
    have h4 : (n : B₀) ∈ p₀ ↔ (n : k) = 0 := by
      simp [p₀, RingHom.mem_ker]
    rw [h1, h2, h3, h4, CharP.cast_eq_zero_iff k ℓ]
  refine ⟨k', inferInstance, hchar', φ, ?_⟩
  intro q hq
  let tq₀ : B₀ := ⟨t q, ⟨FreeAlgebra.ι ℤ ⟨q, hq⟩, by simp [evB]⟩⟩
  have hmem0 : tq₀ - (a q : B₀) ∈ p₀ := by
    rw [RingHom.mem_ker, map_sub, map_intCast]
    change φA (Ideal.Quotient.mk I tq₀) - (a q : k) = 0
    have hxq : Ideal.Quotient.mk I tq₀ = x q := by simp [x, dif_pos hq, tq₀]
    rw [hxq, hφA q hq, sub_self]
  have hmemQ : t q - (a q : B) ∈ Q := by
    have hcast : t q - (a q : B) = algebraMap B₀ B (tq₀ - (a q : B₀)) := by
      rw [map_sub, map_intCast]
      rfl
    rw [hcast, ← Ideal.mem_comap, hQ_over]
    exact hmem0
  have hq0 : Ideal.Quotient.mk Q (t q - (a q : B)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmemQ
  rw [map_sub, map_intCast, sub_eq_zero] at hq0
  have := congrArg (algebraMap (B ⧸ Q) k') hq0
  simpa [φ, RingHom.comp_apply] using this

end OMA.P_HasseWeil_HeckeLift

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.P_HasseWeil_HeckeLift.hecke_lift_mod_ell

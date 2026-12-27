import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups PowerSeries Classical

private theorem survives {q : ℕ} (hq : q.Prime) {k : Type} [Field k]
    (σ : k ≃+* k) (hσ : ∀ t, σ t = t ^ q) {A : Type} [CommRing A]
    (π : A →+* k) (ζ : A) (hζ : IsPrimitiveRoot ζ q)
    (F V : A⟦X⟧) (hF : PowerSeries.map π F ≠ 0)
    (hn : let E := PowerSeries.expand q hq.ne_zero (R := A)
          E V = E (E F) * ∏ j ∈ Finset.range q, PowerSeries.rescale (ζ ^ j) F) :
    PowerSeries.map π V ≠ 0 := by
  have hz : π ζ = 1 := by
    apply σ.injective
    rw [hσ (π ζ), ← map_pow, hζ.pow_eq_one, map_one π, map_one σ]
  let E := PowerSeries.expand q hq.ne_zero (R := k)
  have hi : Function.Injective E := by
    intro U W h
    apply PowerSeries.ext
    intro n
    simpa only [E, PowerSeries.coeff_expand_mul] using
      congrArg (PowerSeries.coeff (R := k) (q * n)) h
  have nz (U : k⟦X⟧) (hu : U ≠ 0) : E U ≠ 0 :=
    fun h => hu (hi (h.trans (map_zero E).symm))
  have e : E (PowerSeries.map π V) =
      E (E (PowerSeries.map π F)) * PowerSeries.map π F ^ q := by
    have h := congrArg (PowerSeries.map π) hn
    simpa only [E, PowerSeries.map_expand, map_mul, map_prod, ← PowerSeries.rescale_map,
      map_pow, hz, one_pow, PowerSeries.rescale_one, RingHom.id_apply, Finset.prod_const,
      Finset.card_range] using h
  intro h
  rw [h, map_zero] at e
  exact mul_ne_zero (nz _ (nz _ hF)) (pow_ne_zero q hF) e.symm

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ v : HeightOneSpectrum (𝓞 ℚ),
  ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ m →
  ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  ∀ (D : Type) [Field D] [NumberField D],
  let K := AlgebraicClosure ℚ
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
    (X : AddSubgroup (Gamma0 m → ZMod l)) (_ : Finite X)
    (r : (L ≃ₐ[ℚ] L) →* AddMonoid.End X) (j : L →+* K) (ι : K →+* ℂ),
  let R := fun (x : X) (F : K⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n (PowerSeries.map ι F) *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x.val a).val * u z
  (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
  (∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧ ∀ g, x g = (a g : ZMod l)) ∧
  (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
    ∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), r i = 1) ∧
  (∀ x, ∃ F, R x F) ∧
  (∀ q : ℕ, q.Prime → ∃ t : K, IsPrimitiveRoot t q) ∧
  (∀ i : L ≃ₐ[ℚ] L, ∃ g : K ≃+* K, ∀ a : L, g (j a) = j (i a)) ∧
  (∀ (i : L ≃ₐ[ℚ] L) (g : K ≃+* K), (∀ a : L, g (j a) = j (i a)) →
      ∀ x F, R x F → R (r i x) (PowerSeries.map g.toRingHom F))

def H2 : Prop :=
  ∀ (m l : ℕ) [NeZero l] (K : Type) [Field K] (ι : K →+* ℂ)
    (X : AddSubgroup (Gamma0 m → ZMod l)),
  let R := fun (x : X) (F : K⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n (PowerSeries.map ι F) *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x.val a).val * u z
  (∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧
    ∀ g, x g = (a g : ZMod l)) →
  (∀ x, ∃ F, R x F) → ∀ (q : ℕ) (hq : q.Prime), ¬q ∣ m → (∃ t : K, IsPrimitiveRoot t q) →
  ∃ N : X → X,
    (∀ (r : X → X) (g : K ≃+* K), (∀ x F, R x F → R (r x) (PowerSeries.map g.toRingHom F)) →
      ∀ x, r (N x) = N (r x)) ∧
    (∀ (x : X) (a : Gamma0 m) (s : Equiv.Perm (Fin (q+1))) (d : Fin (q+1) → Gamma0 m),
      let α := fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
        ofComplex ((q:ℂ)*(z:ℂ)) else ofComplex (((z:ℂ)+(j.val:ℂ))/(q:ℂ))
      (∀ j z, α j ((a : SL(2, ℤ)) • z) = (d j : SL(2, ℤ)) • α (s j) z) →
      (N x).val a = ∑ j, x.val (d j)) ∧
    ∀ (A : Type) [CommRing A] [IsDomain A] (j : A →+* K), Function.Injective j →
    ∀ t : A, IsPrimitiveRoot t q → ∀ x F, R x (PowerSeries.map j F) →
    ∃ V, R (N x) (PowerSeries.map j V) ∧
      let E := PowerSeries.expand q hq.ne_zero (R := A)
      E V = E (E F) * ∏ i ∈ Finset.range q, PowerSeries.rescale (t ^ i) F

def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime], 3 < l → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (X : AddSubgroup (Gamma0 m → ZMod l)) [Finite X] (r : (L ≃ₐ[ℚ] L) →* AddMonoid.End X),
  let K := AlgebraicClosure ℚ
  ∀ (j : L →+* K) (ι : K →+* ℂ),
  let R := fun (x : X) (F : K⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    HasSum (fun n => PowerSeries.coeff n (PowerSeries.map ι F) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
    Complex.exp (2 * Real.pi * Complex.I / l) ^ (x.val a).val * u z
  (∀ x, ∃ F, R x F) →
  (∀ (i : L ≃ₐ[ℚ] L) (g : K ≃+* K), (∀ a : L, g (j a) = j (i a)) →
    ∀ x F, R x F → R (r i x) (PowerSeries.map g.toRingHom F)) →
  ∃ B : ℕ, ∀ (q : ℕ), q.Prime → B < q →
    ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
    (_ : Finite (𝓞 L ⧸ Q)),
    let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    ∃ (k : Type) (_ : Field k) (_ : CharP k q) (σ : k ≃+* k)
    (A : Type) (_ : CommRing A) (_ : IsDomain A) (i : A →+* K) (π : A →+* k) (ζ : A)
    (S : Submonoid (k⟦X⟧)) (U : X → k⟦X⟧),
    let P := fun f h : k⟦X⟧ => ∃ a b : S, f * a.val ^ l = h * b.val ^ l
    IsPrimitiveRoot ζ q ∧ (∀ t, σ t = t ^ q) ∧ 0 ∉ S ∧ (∀ x, U x ∈ S) ∧ Function.Injective i ∧
    (∀ x y, P (U x) (U y) → x = y) ∧
    (∀ x y, P (U (x+y)) (U x * U y)) ∧
    ∀ x, P (U (r g x)) (PowerSeries.map σ.toRingHom (U x)) ∧
    P (U (r g⁻¹ x)) (PowerSeries.map σ.symm.toRingHom (U x)) ∧
    (∃ F, R x (PowerSeries.map i F) ∧ PowerSeries.map π F = U x) ∧
    ∀ V, R x (PowerSeries.map i V) → PowerSeries.map π V ≠ 0 →
      P (U x) (PowerSeries.map π V)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro descent hecke specialise m hm v hv
  obtain ⟨c, hc⟩ := descent m hm v hv
  refine ⟨max 3 c, ?_⟩
  intro l _ hl D _ _
  letI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  let K := AlgebraicClosure ℚ
  obtain ⟨L, fL, nL, gL, alg, X, fX, r, j, ι, hroot, hX, hi, reps, roots, lifts, equiv⟩ :=
    hc l (by omega) D
  have build (q : ℕ) (hq : q.Prime) (hmq : ¬ q ∣ m) :=
    hecke m l K ι X hX reps q hq hmq (roots q hq)
  let N := fun q : ℕ => if h : q.Prime ∧ ¬ q ∣ m then (build q h.1 h.2).choose
    else (id : X → X)
  obtain ⟨B, hB⟩ := specialise m hm l (by omega) L X r j ι reps equiv
  refine ⟨L, fL, nL, gL, alg, X, r, N, hroot, hX, hi, ?_, max m B, ?_⟩
  · intro q hq hmq x
    have hgood : q.Prime ∧ ¬ q ∣ m := ⟨hq, hmq⟩
    simp only [N, dif_pos hgood]
    obtain ⟨commute, value, _⟩ := (build q hq hmq).choose_spec
    refine ⟨fun i => ?_, value x⟩
    obtain ⟨g, he⟩ := lifts i
    exact commute (r i) g (equiv i g he) x
  · intro q hq hb Q hQ hov fin g
    have hmq := Nat.not_dvd_of_pos_of_lt hm (show m < q by omega)
    obtain ⟨k, fk, ck, σ, A, aA, dA, i, π, ζ, S, U, hζ, hσ, hs0, hs, hinj, hu, ha, hdata⟩ :=
      hB q hq (by omega) Q hQ hov fin
    refine ⟨k, fk, ck, σ, A, aA, π, ζ, S, U, hζ, hσ, hs0, hs, hu, ha, ?_⟩
    intro x
    obtain ⟨u, t, ⟨F, hF, hπF⟩, _⟩ := hdata x
    obtain ⟨V, hV, hn⟩ := (build q hq hmq).choose_spec.2.2 A i hinj ζ hζ x F hF
    refine ⟨u, t, F, V, hπF, ?_, hn⟩
    apply (hdata (N q x)).2.2.2 V
    · simp only [N, dif_pos (show q.Prime ∧ ¬ q ∣ m from ⟨hq, hmq⟩)]
      exact hV
    · refine survives hq σ hσ π ζ hζ F V ?_ hn
      rw [hπF]
      intro h
      exact hs0 (h ▸ hs x)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

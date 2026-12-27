import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups PowerSeries Classical Polynomial Polynomial.Bivariate

def H1 : Prop :=
  ∀ (R Ω : Type) [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R] [Field Ω] [IsAlgClosed Ω]
    (ι : R →+* Ω), Function.Injective ι → ∀ F : R[X][Y],
    F.Monic → Irreducible (F.map (Polynomial.mapRingHom ι)) →
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : R →+* k)
      (T : Type) [Field T] [Algebra k[X] T] [IsFractionRing k[X] T]
      (E : Type) [Field E] [Algebra T E] [FiniteDimensional T E],
      Module.finrank T E < F.natDegree →
      ∀ z : E, Polynomial.aeval z
        ((F.map (Polynomial.mapRingHom ρ)).map (algebraMap k[X] T)) ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime], 3 < l →
  let K := AlgebraicClosure ℚ
  ∀ (X : AddSubgroup (Gamma0 m → ZMod l)) [Finite X] (ι : K →+* ℂ),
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
  ∃ (F : X → K⟦X⟧) (u v : ℤ⟦X⟧) (s : Finset K),
  let U := PowerSeries.map (Int.castRingHom K) u
  let V := PowerSeries.map (Int.castRingHom K) v
  let D := Algebra.adjoin K ({U,V} : Set K⟦X⟧)
  let J := fun f g : K⟦X⟧ => ∃ a b : D, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l
  PowerSeries.coeff 0 u = 0 ∧ PowerSeries.coeff 1 u = 1 ∧
  (∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval U V = 0) ∧
  (∀ x, F x ≠ 0 ∧ ∃ a b : D, b.val ≠ 0 ∧ F x * b.val = a.val) ∧
  (∀ x y, J (F x) (F y) → x = y) ∧
  (∀ x, R x (F x)) ∧ (∀ x i, PowerSeries.coeff i (F x) ∈ Algebra.adjoin ℤ (s : Set K)) ∧
  (∀ x y, J (F (x+y)) (F x * F y)) ∧ ∀ x f, R x f → J (F x) f

def H3 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) [Finite I],
  let K := AlgebraicClosure ℚ
  let O : Type := integralClosure ℤ K
  ∀ (F : I → K⟦X⟧) (u v : ℤ⟦X⟧),
  let U := PowerSeries.map (Int.castRingHom K) u
  let V := PowerSeries.map (Int.castRingHom K) v
  let D := Algebra.adjoin K ({U,V} : Set K⟦X⟧)
  let J := fun f g : K⟦X⟧ => ∃ a b : D, a.val ≠ 0 ∧ f * a.val ^ l = g * b.val ^ l
  PowerSeries.coeff 0 u = 0 → PowerSeries.coeff 1 u = 1 →
  (∃ p : K[X][Y], p ≠ 0 ∧ p.aevalAeval U V = 0) →
  (∀ x, F x ≠ 0 ∧ ∃ a b : D, b.val ≠ 0 ∧ F x * b.val = a.val) →
  (∀ x y, J (F x) (F y) → x = y) →
  ∃ (C : I → I → O[X][Y]) (B : ℕ),
    (∀ x y, x ≠ y → (C x y).Monic ∧
      Irreducible ((C x y).map (Polynomial.mapRingHom (algebraMap O K)))) ∧
    ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (A : ValuationSubring K) (π : A →+* k) (T : I → A⟦X⟧),
      (∀ x, PowerSeries.map A.subtype (T x) = F x) →
      ∃ S : Submonoid k⟦X⟧,
      let P := fun f h : k⟦X⟧ => ∃ a b : S, f * a.val ^ l = h * b.val ^ l
      let W := fun x => PowerSeries.map π (T x)
      0 ∉ S ∧ (∀ x, W x ∈ S) ∧
      (∀ x y, x ≠ y → P (W x) (W y) →
        ∃ (ρ : O →+* k) (E : Type) (_ : Field E) (_ : Algebra (RatFunc k) E)
          (_ : FiniteDimensional (RatFunc k) E) (z : E),
          Module.finrank (RatFunc k) E < (C x y).natDegree ∧ Polynomial.aeval z
            (((C x y).map (Polynomial.mapRingHom ρ)).map (algebraMap k[X] (RatFunc k))) = 0) ∧
      ∀ x f, J (F x) (PowerSeries.map A.subtype f) → PowerSeries.map π f ≠ 0 →
        P (W x) (PowerSeries.map π f)

def H4 : Prop :=
  let K := AlgebraicClosure ℚ
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (j : L →+* K) (s : Finset K),
  ∃ B : ℕ, ∀ (q : ℕ), q.Prime → B < q →
    ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
      (_ : Finite (𝓞 L ⧸ Q)),
    let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    ∃ (k : Type) (_ : Field k) (_ : CharP k q) (σ : k ≃+* k)
      (A : ValuationSubring K) (π : A →+* k) (ζ : A) (h : K ≃+* K),
      IsPrimitiveRoot ζ q ∧ (∀ t, σ t = t ^ q) ∧ (∀ t : L, h (j t) = j (g t)) ∧
      ∀ t ∈ Algebra.adjoin ℤ (s : Set K), ∃ a b c : A,
        A.subtype a = t ∧ A.subtype b = h t ∧ A.subtype c = h.symm t ∧
        π b = σ (π a) ∧ π c = σ.symm (π a)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro spread comparison specialise coefficients m hm l hl h3 L _ _ _ X _ r K j ι R reps equiv
  let O : Type := integralClosure ℤ K
  have hint : Algebra.IsAlgebraic ℤ O :=
    ⟨fun x => (integralClosure.isIntegral (R := ℤ) (A := K) x).isAlgebraic⟩
  have hi : Function.Injective (algebraMap O K) := fun _ _ e => Subtype.ext e
  obtain ⟨F,u,v,s,h0,h1,hv,hF,hJ,hR,hs,ha,he⟩ := comparison m hm l h3 X ι reps
  obtain ⟨C,B,hC,hB⟩ := specialise l X F u v h0 h1 hv hF hJ
  obtain ⟨D,hD⟩ := coefficients L j s
  have pairs (p : X × X) :
      ∃ N : ℕ, ∀ q : ℕ, N < q → p.1 ≠ p.2 →
        ∀ (k : Type) [Field k] [CharP k q] (ρ : O →+* k)
          (E : Type) [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E],
        Module.finrank (RatFunc k) E < (C p.1 p.2).natDegree →
        ∀ z : E, Polynomial.aeval z (((C p.1 p.2).map (Polynomial.mapRingHom ρ)).map
          (algebraMap k[X] (RatFunc k))) ≠ 0 := by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun _ _ hn => (hn h).elim⟩
    obtain ⟨hmn,hir⟩ := hC _ _ h
    obtain ⟨N,hN⟩ := @spread O K _ _ hint _ _ (algebraMap O K) hi _ hmn hir
    refine ⟨N, ?_⟩
    intro q hq _ k _ _ ρ E _ _ _
    exact hN q hq k ρ (RatFunc k) E
  choose N hN using pairs
  letI := Fintype.ofFinite X
  refine ⟨max (max B D) (Finset.univ.sup N), ?_⟩
  intro q hq hb Q hQ hvQ fQ g
  obtain ⟨k,fk,ck,σ,A,π,ζ,h,hζ,hσ,hh,ht⟩ := hD q hq (by omega) Q hQ hvQ fQ
  choose a b c hA hP hM hp hm' using
    fun x i => ht (PowerSeries.coeff i (F x)) (hs x i)
  let T := fun x => PowerSeries.mk (a x)
  let W := fun x => PowerSeries.map π (T x)
  have hT (x) : PowerSeries.map A.subtype (T x) = F x := by
    apply PowerSeries.ext
    intro n
    simpa only [T, PowerSeries.coeff_map, PowerSeries.coeff_mk] using hA x n
  obtain ⟨S,hs0,hS,root,agree⟩ := hB q (by omega) k A π T hT
  have hw (x) : W x ≠ 0 := by
    intro e
    have hx : W x ∈ S := hS x
    rw [e] at hx
    exact hs0 hx
  refine ⟨k,fk,ck,σ,A,inferInstance,inferInstance,A.subtype,π,ζ,S,W,hζ,hσ,hs0,hS,
    A.subtype_injective,?_,?_,?_⟩
  · intro x y hpw
    by_contra hxy
    have hn := lt_of_le_of_lt
      (Finset.le_sup (f := N) (Finset.mem_univ (x,y))) ((le_max_right _ _).trans_lt hb)
    obtain ⟨ρ,E,fE,aE,dE,z,hz,heq⟩ := root x y hxy hpw
    exact hN (x,y) q hn hxy k ρ E hz z heq
  · intro x y
    have hxy : W x * W y = PowerSeries.map π (T x * T y) := (map_mul _ _ _).symm
    rw [hxy]
    refine agree (x+y) _ ?_ ?_
    · rw [map_mul, hT, hT]
      exact ha x y
    · rw [← hxy]
      exact mul_ne_zero (hw x) (hw y)
  intro x
  refine ⟨?_,?_,⟨T x, ?_, rfl⟩,?_⟩
  · have e : PowerSeries.map σ.toRingHom (W x) = PowerSeries.map π (PowerSeries.mk (b x)) := by
      apply PowerSeries.ext
      intro n
      simp only [W, T, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact (hp x n).symm
    rw [e]
    apply agree
    · apply he
      have eb : PowerSeries.map A.subtype (PowerSeries.mk (b x)) =
          PowerSeries.map h.toRingHom (F x) := by
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        exact hP x n
      rw [eb]
      exact equiv g h hh x _ (hR x)
    · rw [← e]
      exact (map_ne_zero_iff _ (PowerSeries.map_injective σ.toRingHom σ.injective)).mpr (hw x)
  · have e : PowerSeries.map σ.symm.toRingHom (W x) =
        PowerSeries.map π (PowerSeries.mk (c x)) := by
      apply PowerSeries.ext
      intro n
      simp only [W, T, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact (hm' x n).symm
    rw [e]
    apply agree
    · apply he
      have ec : PowerSeries.map A.subtype (PowerSeries.mk (c x)) =
          PowerSeries.map h.symm.toRingHom (F x) := by
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        exact hM x n
      have hh' (t : L) : h.symm (j t) = j (g⁻¹ t) := by
        apply h.injective
        rw [h.apply_symm_apply, hh]
        change j t = j (g (g.symm t))
        rw [g.apply_symm_apply]
      rw [ec]
      exact equiv g⁻¹ h.symm hh' x _ (hR x)
    · rw [← e]
      exact (map_ne_zero_iff _ (PowerSeries.map_injective σ.symm.toRingHom σ.symm.injective)).mpr (hw x)
  · rw [hT]
    exact hR x
  · intro V hV hn
    exact agree x V (he x _ hV) hn

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

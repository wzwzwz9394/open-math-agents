import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing in dimension five, finite complete intersection cover: rank argument

The step `H1` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`
gives `B = A ⧸ (zs)`, a finite injective `S ⧸ P`-algebra that is a complete intersection over
a flat local `S`-algebra `A`. Pick a free `S ⧸ P`-submodule of `B` of rank `r ≥ 1` with a
cokernel `C` killed by some `s ∉ P`. Additivity gives
`χ (B) = r χ (S ⧸ P) + χ (C)` against `S ⧸ Q`, in both orders.

1. `H1`: `χ (B, S ⧸ Q) = 0`, by flat change of rings and the Koszul complex.
2. `H2`: `χ (C, S ⧸ Q) = 0` for `C` killed by `P` and by `s ∉ P` (the curve case). This is
   word for word `H2` of the closed reduction `...R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1`.
3. `H3`: additivity for modules killed by `P`. Word for word `H3` of that reduction.
4. `H4`: the free submodule. `H4` of that reduction without the regularity hypothesis, which
   its accepted proof does not use.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open IsLocalRing Function
open scoped TensorProduct

/-- Vanishing for a finite complete intersection cover `A ⧸ (zs)` of `S ⧸ P`, in both argument
orders. Route: support inside `V (P)`, kit `SerreDVR.fin_step`, kit `SerreCI.ci_case`, kit
`SerreDVR.chi_change`, symmetry `SerrePositivity.z72`. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra S A]
    [Module.Flat S A] [IsLocalHom (algebraMap S A)] (zs : List A)
    [Algebra (S ⧸ P) (A ⧸ Ideal.ofList zs)] [IsScalarTower S (S ⧸ P) (A ⧸ Ideal.ofList zs)]
    [Module.Finite (S ⧸ P) (A ⧸ Ideal.ofList zs)],
    (∀ z ∈ zs, z ∈ maximalIdeal A) → RingTheory.Sequence.IsWeaklyRegular A zs →
    Module.supportDim A (A ⊗[S] (S ⧸ Q)) < (zs.length : WithBot ℕ∞) →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    Module.intersectionMultiplicity S (A ⧸ Ideal.ofList zs) (S ⧸ Q) = 0 ∧
    Module.intersectionMultiplicity S (S ⧸ Q) (A ⧸ Ideal.ofList zs) = 0

/-- Vanishing for a module killed by a prime `P` and by an element outside `P`, in both
argument orders. Such a module has dimension at most `dim (S ⧸ P) - 1 ≤ 1`. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      ringKrullDim (S ⧸ P) ≤ 2 →
      ∀ (C : Type) [AddCommGroup C] [Module S C] [Module.Finite S C] (s : S), s ∉ P →
        (∀ p ∈ P, ∀ c : C, p • c = 0) → (∀ c : C, s • c = 0) →
        Module.intersectionMultiplicity S C (S ⧸ Q) = 0 ∧
        Module.intersectionMultiplicity S (S ⧸ Q) C = 0

/-- Additivity of the intersection multiplicity against `S ⧸ Q` on short exact sequences of
finite modules killed by `P`, when `S ⧸ P ⊗ S ⧸ Q` has finite length, in both orders. -/
def H3 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ∀ (M₁ M₂ M₃ : Type) [AddCommGroup M₁] [Module S M₁] [Module.Finite S M₁]
      [AddCommGroup M₂] [Module S M₂] [Module.Finite S M₂]
      [AddCommGroup M₃] [Module S M₃] [Module.Finite S M₃]
      (f : M₁ →ₗ[S] M₂) (g : M₂ →ₗ[S] M₃),
      (∀ p ∈ P, ∀ x : M₂, p • x = 0) →
      Function.Injective f → Function.Exact f g → Function.Surjective g →
      Module.intersectionMultiplicity S M₂ (S ⧸ Q) =
        Module.intersectionMultiplicity S M₁ (S ⧸ Q) +
          Module.intersectionMultiplicity S M₃ (S ⧸ Q) ∧
      Module.intersectionMultiplicity S (S ⧸ Q) M₂ =
        Module.intersectionMultiplicity S (S ⧸ Q) M₁ +
          Module.intersectionMultiplicity S (S ⧸ Q) M₃

/-- A finite injective algebra `B` over a Noetherian domain `D` contains a free `D`-module of
positive rank with torsion cokernel. -/
def H4 : Prop :=
  ∀ (D : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    (B : Type) [CommRing B] [Algebra D B],
    Module.Finite D B → Function.Injective (algebraMap D B) →
    ∃ (r : ℕ) (f : (Fin r → D) →ₗ[D] B) (d : D),
      0 < r ∧ Function.Injective f ∧ d ≠ 0 ∧ ∀ b : B, d • b ∈ LinearMap.range f

/-- `χ (D ^ n, N) = n χ (D, N)` from additivity. -/
lemma pow_chi {S : Type} [CommRing S] [IsRegularLocalRing S] (P Q : Ideal S) [P.IsPrime]
    [Q.IsPrime] (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) (h3 : H3) :
    ∀ n : ℕ, Module.intersectionMultiplicity S (Fin n → S ⧸ P) (S ⧸ Q) =
        n * Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) ∧
      Module.intersectionMultiplicity S (S ⧸ Q) (Fin n → S ⧸ P) =
        n * Module.intersectionMultiplicity S (S ⧸ Q) (S ⧸ P) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    let z : (Fin 0 → S ⧸ P) →ₗ[S] (Fin 0 → S ⧸ P) := 0
    have hz : Exact z z := fun x => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨_, h2⟩ := h3 S P Q hfin _ _ _ z z (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ _ _ => Subsingleton.elim _ _) hz (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    exact ⟨Module.intersectionMultiplicity_eq_zero_of_subsingleton, by linarith⟩
  | succ n ih =>
    let f : (S ⧸ P) →ₗ[S] (Fin (n + 1) → S ⧸ P) := LinearMap.single S (fun _ => S ⧸ P) 0
    let g : (Fin (n + 1) → S ⧸ P) →ₗ[S] (Fin n → S ⧸ P) :=
      { toFun := fun v i => v i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Injective f := fun a b h => by simpa [f] using congrFun h 0
    have hg : Surjective g := fun w => ⟨Fin.cons 0 w, by ext i; simp [g]⟩
    have hfg : Exact f g := by
      intro v
      constructor
      · intro hv
        refine ⟨v 0, ?_⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [f]
        · have := congrFun hv j
          simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          simp [f, this, Fin.succ_ne_zero]
      · rintro ⟨a, rfl⟩
        funext i
        simp [f, g, Fin.succ_ne_zero]
    have htors : ∀ p ∈ P, ∀ x : Fin (n + 1) → S ⧸ P, p • x = 0 := by
      intro p hp x
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x i)
      rw [← hy, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ hp
    obtain ⟨h1, h2⟩ := h3 S P Q hfin _ _ _ f g htors hf hfg hg
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

lemma core (h2 : H2) (h3 : H3) (h4 : H4)
    (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hchar : (ringChar (ResidueField S) : S) ≠ 0 ∧
      (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2)
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)))
    (hdim : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S)
    (hP2 : ringKrullDim (S ⧸ P) ≤ 2)
    (B : Type) [CommRing B] [Algebra S B] [Algebra (S ⧸ P) B] [IsScalarTower S (S ⧸ P) B]
    (hBfin : Module.Finite (S ⧸ P) B) (hinj : Injective (algebraMap (S ⧸ P) B))
    (hV : Module.intersectionMultiplicity S B (S ⧸ Q) = 0 ∧
      Module.intersectionMultiplicity S (S ⧸ Q) B = 0) :
    Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 ∧
    Module.intersectionMultiplicity S (S ⧸ Q) (S ⧸ P) = 0 := by
  have _ : Module.Finite S B := Module.Finite.trans (S ⧸ P) B
  obtain ⟨r, f, d, hr, hf, hd, hdB⟩ := h4 (S ⧸ P) B hBfin hinj
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
  have hs : s ∉ P := fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let fS : (Fin r → S ⧸ P) →ₗ[S] B := f.restrictScalars S
  let C := B ⧸ LinearMap.range fS
  let g : B →ₗ[S] C := (LinearMap.range fS).mkQ
  have hB0 : ∀ p ∈ P, ∀ b : B, p • b = 0 := by
    intro p hp b
    rw [← algebraMap_smul (S ⧸ P) p b, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_smul]
  have hC0 : ∀ p ∈ P, ∀ c : C, p • c = 0 := by
    intro p hp c
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [← Submodule.Quotient.mk_smul, hB0 p hp b, Submodule.Quotient.mk_zero]
  have hCs : ∀ c : C, s • c = 0 := by
    intro c
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨v, hv⟩ := hdB b
    refine ⟨v, ?_⟩
    change f v = s • b
    rw [hv, ← algebraMap_smul (S ⧸ P) s b, Ideal.Quotient.algebraMap_eq]
  obtain ⟨hV1, hV2⟩ := hV
  obtain ⟨hC1, hC2⟩ := h2 S hchar P Q hfin hdim hP2 C s hs hC0 hCs
  obtain ⟨hA1, hA2⟩ := h3 S P Q hfin _ _ _ fS g hB0 hf (LinearMap.exact_map_mkQ_range fS)
    (Submodule.mkQ_surjective _)
  obtain ⟨hp1, hp2⟩ := pow_chi P Q hfin h3 r
  rw [hV1, hC1, add_zero, hp1] at hA1
  rw [hV2, hC2, add_zero, hp2] at hA2
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  exact ⟨(mul_eq_zero.mp hA1.symm).resolve_left hr', (mul_eq_zero.mp hA2.symm).resolve_left hr'⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 S _ _ _ hchar P Q _ _ hfin hd ha hb hC
  have hdim : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S := by
    rw [ha, hb, hd]; exact_mod_cast (by norm_num : (2 + 2 : ℕ) < 5)
  rcases hC with ⟨A, _, _, _, _, _, _, zs, _, hz, hw, hdA, hst, hBf, hBi⟩ |
      ⟨A, _, _, _, _, _, _, zs, _, hz, hw, hdA, hst, hBf, hBi⟩
  · have := hst
    have := hBf
    exact (core h2 h3 h4 S hchar P Q hfin hdim ha.le (A ⧸ Ideal.ofList zs) hBf hBi
      (h1 S P Q A zs hz hw hdA hfin)).1
  · have := hst
    have := hBf
    have hfin' : IsFiniteLength S ((S ⧸ Q) ⊗[S] (S ⧸ P)) :=
      (TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).isFiniteLength hfin
    exact (core h2 h3 h4 S hchar Q P hfin' (by rwa [add_comm]) hb.le (A ⧸ Ideal.ofList zs) hBf
      hBi (h1 S Q P A zs hz hw hdA hfin')).2

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

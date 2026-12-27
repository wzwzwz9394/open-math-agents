import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing, gap one, open core: split off a finite complete intersection cover of
a prime quotient of dimension at most two

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1`
splits into two cases.

* `S ⧸ P` (or `S ⧸ Q`) has dimension at most two and a finite complete intersection cover
  `B = A ⧸ (zs)`, with `A` flat local over `S` and `dim (A ⊗ S ⧸ Q) < zs.length`. Pick a free
  `S ⧸ P`-submodule of `B` of rank `r ≥ 1` with a cokernel `C` killed by some `s ∉ P`
  (`lattice`). Additivity gives `χ (B) = r χ (S ⧸ P) + χ (C)`. Here `χ (B) = 0` (`H1`) and
  `χ (C) = 0` (`H2`, `C` has dimension at most one), so `χ (S ⧸ P, S ⧸ Q) = 0`. The gap-one
  hypothesis gives `dim S ⧸ P + dim S ⧸ Q < dim S`.
* Otherwise: the open core (`H4`).

`H1`, `H2` and `H3` are word for word `H1`, `H2` and `H3` of the accepted reduction
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1`,
whose leaf proofs are accepted, so they port by a namespace rename.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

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

/-- The open core, with the extra hypothesis that no prime quotient of dimension at most two
has a finite complete intersection cover. (The parent hypothesis on one regular parameter is
the case `xs = [x]` of the hypothesis on `xs ++ ys`, so it is left out.) -/
def H4 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
  (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
  ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
   IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
   ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) + 1 = ringKrullDim S →
   P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
   1 < ringKrullDim (S ⧸ P) → 1 < ringKrullDim (S ⧸ Q) →
   ¬ IsRegularLocalRing (S ⧸ P) → ¬ IsRegularLocalRing (S ⧸ Q) →
   ¬ (∃ zs : List S, Ideal.ofList zs = P ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
     ringKrullDim (S ⧸ P) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
   ¬ (∃ zs : List S, Ideal.ofList zs = Q ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
     ringKrullDim (S ⧸ Q) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
   ¬ (P ≤ Q ∨ Q ≤ P) →
   5 < ringKrullDim S →
   ¬ (∃ x : S, x ∉ maximalIdeal S ^ 2 ∧ x ∈ P ∧ x ∈ Q) →
   ¬ (∃ xs ys : List S,
     Ideal.ofList (xs ++ ys) = maximalIdeal S ∧
     (((xs ++ ys).length : ℕ) : WithBot ℕ∞) = ringKrullDim S ∧
     (((∀ x ∈ xs, x ∈ P) ∧ ringKrullDim (S ⧸ Q) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)) ∨
     ((∀ x ∈ xs, x ∈ Q) ∧ ringKrullDim (S ⧸ P) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)))) →
   (∀ X Y : Ideal S, (X = P ∧ Y = Q) ∨ (X = Q ∧ Y = P) → ¬ (ringKrullDim (S ⧸ X) ≤ 2 ∧
     (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (_ : Algebra S A) (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
      (_ : Algebra (S ⧸ X) (A ⧸ Ideal.ofList zs)),
      (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ RingTheory.Sequence.IsWeaklyRegular A zs ∧
      Module.supportDim A (A ⊗[S] (S ⧸ Y)) < (zs.length : WithBot ℕ∞) ∧
      IsScalarTower S (S ⧸ X) (A ⧸ Ideal.ofList zs) ∧
      Module.Finite (S ⧸ X) (A ⧸ Ideal.ofList zs) ∧
      Injective (algebraMap (S ⧸ X) (A ⧸ Ideal.ofList zs))))) →
   Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- A finite injective algebra over a Noetherian domain contains a free module of positive
rank with torsion cokernel (the accepted proof `SerreLattice.solve`). -/
theorem lattice (D : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    (B : Type) [CommRing B] [Algebra D B]
    (hfin : Module.Finite D B) (hinj : Function.Injective (algebraMap D B)) :
    ∃ (r : ℕ) (f : (Fin r → D) →ₗ[D] B) (d : D),
      0 < r ∧ Function.Injective f ∧ d ≠ 0 ∧ ∀ b : B, d • b ∈ LinearMap.range f := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := D) (M := B)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn' D g
  have key : ∀ i, ∃ c : D, c ≠ 0 ∧ c • g i ∈ Submodule.span D (g '' s) := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, hi, rfl⟩⟩
    · by_contra hcon
      push Not at hcon
      have hli := hs.insert' (i := i) (fun c hc => by
        by_contra h0
        exact hcon c h0 hc)
      have h2 := hmax _ (Set.subset_insert i s) hli
      exact hi (h2 ▸ Set.mem_insert i s)
  choose c hc0 hcs using key
  let d := ∏ i, c i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i
  have hdB : ∀ b : B, d • b ∈ Submodule.span D (g '' s) := by
    intro b
    have hb : b ∈ Submodule.span D (Set.range g) := by rw [hg]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have h1 : d = (∏ j ∈ Finset.univ.erase i, c j) * c i :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      rw [h1, mul_smul]
      exact Submodule.smul_mem _ _ (hcs i)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
  have hsne : s.Nonempty := by
    by_contra hse
    rw [Set.not_nonempty_iff_eq_empty] at hse
    have h1 := hdB 1
    rw [hse, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, Algebra.smul_def,
      mul_one] at h1
    exact hd (hinj (by rw [h1, map_zero]))
  let r := Nat.card s
  let e : Fin r ≃ s := (Finite.equivFin s).symm
  let v : Fin r → B := fun j => g (e j)
  have hv : LinearIndependent D v := hs.linearIndependent.comp e e.injective
  have hrange : Set.range v = g '' s := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (e j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm ⟨i, hi⟩, by simp [v]⟩
  refine ⟨r, Fintype.linearCombination D v, d, ?_, hv.fintypeLinearCombination_injective, hd, ?_⟩
  · have : Nonempty s := hsne.to_subtype
    exact Nat.card_pos
  · intro b
    rw [Fintype.range_linearCombination, hrange]
    exact hdB b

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

lemma core (h2 : H2) (h3 : H3)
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
  obtain ⟨r, f, d, hr, hf, hd, hdB⟩ := lattice (S ⧸ P) B hBfin hinj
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 S _ _ _ hchar P Q _ _ hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx hy hz
  have hn : ringKrullDim S = (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S :=
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.lt_of_gap _ _ _ _ hn hsum
  by_cases hA : ringKrullDim (S ⧸ P) ≤ 2 ∧
          (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
            (_ : Algebra S A) (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ P) (A ⧸ Ideal.ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ RingTheory.Sequence.IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ Q)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ P) (A ⧸ Ideal.ofList zs) ∧
            Module.Finite (S ⧸ P) (A ⧸ Ideal.ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ P) (A ⧸ Ideal.ofList zs)))
  · obtain ⟨hP2, A, _, _, _, _, _, _, zs, _, hzm, hw, hdA, hst, hBf, hBi⟩ := hA
    have := hst
    have := hBf
    exact (core h2 h3 S hchar P Q hfin hlt hP2 (A ⧸ Ideal.ofList zs) hBf hBi
      (h1 S P Q A zs hzm hw hdA hfin)).1
  · by_cases hB : ringKrullDim (S ⧸ Q) ≤ 2 ∧
          (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
            (_ : Algebra S A) (_ : Module.Flat S A) (_ : IsLocalHom (algebraMap S A)) (zs : List A)
            (_ : Algebra (S ⧸ Q) (A ⧸ Ideal.ofList zs)),
            (∀ z ∈ zs, z ∈ maximalIdeal A) ∧ RingTheory.Sequence.IsWeaklyRegular A zs ∧
            Module.supportDim A (A ⊗[S] (S ⧸ P)) < (zs.length : WithBot ℕ∞) ∧
            IsScalarTower S (S ⧸ Q) (A ⧸ Ideal.ofList zs) ∧
            Module.Finite (S ⧸ Q) (A ⧸ Ideal.ofList zs) ∧
            Function.Injective (algebraMap (S ⧸ Q) (A ⧸ Ideal.ofList zs)))
    · obtain ⟨hQ2, A, _, _, _, _, _, _, zs, _, hzm, hw, hdA, hst, hBf, hBi⟩ := hB
      have := hst
      have := hBf
      have hfin' : IsFiniteLength S ((S ⧸ Q) ⊗[S] (S ⧸ P)) :=
        (TensorProduct.comm S (S ⧸ P) (S ⧸ Q)).isFiniteLength hfin
      exact (core h2 h3 S hchar Q P hfin' (by rwa [add_comm]) hQ2 (A ⧸ Ideal.ofList zs) hBf
        hBi (h1 S Q P A zs hzm hw hdA hfin')).2
    · refine h4 S hchar P Q hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx hz ?_
      rintro X Y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hA
      · exact hB

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

import OMAStatements.S_mo_280351

namespace OMA.R_mo_280351_R1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_280351

/-
The three steps. `H2` and `H3` are proved. `H1` is a finite certificate over `𝔽₂`: a finite ring
`R` whose coinduced module `Hom(R, 𝔽₂)` has projective dimension at most `d`, and a finite module
of projective dimension exactly `d + 1`.

CAUTION: on paper `H1` follows from a counterexample to the Gorenstein symmetry conjecture over
`𝔽₂`: Q. Tang, "On the Gorenstein symmetry conjecture: an attempt to simplify the counterexample",
preprint, 13 December 2026, https://hexagonmath.org/pdf/2612.01633v2, Theorem 1.1 (applied to the
opposite algebra) and Lemma 10.1; the first counterexample is due to H. Enomoto,
https://hexagonmath.org/pdf/2612.03817v1. Both are recent preprints that we have not verified
independently, and nothing of them is formalized here.
-/

def H1 : Prop :=
  ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R) (d : ℕ)
    (S T : ℕ → ShortComplex (ModuleCat.{0} R)),
    (S 0).X₃ = (ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) ∧
    (∀ j < d, (S j).ShortExact ∧ Projective (S j).X₂ ∧ Finite (S j).X₂ ∧
      (S j).X₁ = (S (j+1)).X₃) ∧
    Projective (S d).X₃ ∧
    (∀ j < d+1, (T j).ShortExact ∧ Projective (T j).X₂ ∧ Finite (T j).X₂ ∧
      (T j).X₁ = (T (j+1)).X₃) ∧
    Projective (T (d+1)).X₃ ∧
    ∀ f : (T d).X₃ ⟶ (T d).X₂, f ≫ (T d).g ≠ 𝟙 _

def H2 : Prop :=
  ∀ (R : Type) [Ring R] [Algebra (ZMod 2) R] [Finite R] (d : ℕ)
    (X N : ModuleCat.{0} R) [Finite X] [Finite N],
    HasProjectiveDimensionLE ((ModuleCat.coextendScalars (algebraMap (ZMod 2) R)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) d →
    HasProjectiveDimensionLE X (d+1) →
    Nontrivial (Ext X N (d+1)) →
    ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A) (_ : Finite A)
      (U V : ModuleCat.{0} A), IsSymmetricAlgebra (ZMod 2) A ∧ Finite U ∧ Finite V ∧
      Nontrivial (Ext U V 1) ∧ ∀ n : ℕ, Subsingleton (Ext U V (n+2))

def H3 : Prop :=
  ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A] [Finite A] (U V : ModuleCat.{0} A),
    IsSymmetricAlgebra (ZMod 2) A → Finite U → Finite V →
    Nontrivial (Ext U V 1) → (∀ n : ℕ, Subsingleton (Ext U V (n+2))) →
    ∃ (B : Type) (_ : Ring B) (_ : Algebra (ZMod 2) B) (_ : Finite B),
      IsSymmetricAlgebra (ZMod 2) B ∧ IsConnected B ∧ ∃ X M : ModuleCat.{0} B, IsCutePair B X M

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/AuslanderReiten.auslander_reiten.variants.commutative.R1.H3.lean#L50-L58 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/AuslanderReiten.auslander_reiten.variants.commutative.R1.H3.lean (via LTS Wiki)

universe u

open CategoryTheory CategoryTheory.Abelian

namespace CommutativeARC

variable {R : Type u} [Ring R]

lemma shift_down (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext S.X₃ N (n+2))) : Subsingleton (Ext S.X₁ N (n+1)) := by
  have := Ext.subsingleton_of_projective S.X₂ N n
  have hz (x : Ext S.X₁ N (n+1)) : x = 0 := by
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hs N x (show 1+(n+1)=n+2 by omega)
      (Subsingleton.eq_zero _)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end CommutativeARC

variable {R : Type} [Ring R]

lemma pd_bound (S : ℕ → ShortComplex (ModuleCat.{0} R)) (d : ℕ)
    (hS : ∀ j < d, (S j).ShortExact ∧ Projective (S j).X₂ ∧ Finite (S j).X₂ ∧
      (S j).X₁ = (S (j+1)).X₃) (hp : Projective (S d).X₃) :
    HasProjectiveDimensionLE (S 0).X₃ d := by
  induction d generalizing S with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero _).mp hp
  | succ d ih =>
    obtain ⟨hs, hp', _, he⟩ := hS 0 (by omega)
    apply (hs.hasProjectiveDimensionLT_X₃_iff d hp').mpr
    rw [he]
    exact ih (fun i ↦ S (i+1)) (fun j hj ↦ hS _ (by omega)) hp

lemma last_ext (T : ℕ → ShortComplex (ModuleCat.{0} R)) (d : ℕ)
    (hT : ∀ j < d+1, (T j).ShortExact ∧ Projective (T j).X₂ ∧ Finite (T j).X₂ ∧
      (T j).X₁ = (T (j+1)).X₃)
    (hne : ∀ f : (T d).X₃ ⟶ (T d).X₂, f ≫ (T d).g ≠ 𝟙 _) :
    Nontrivial (Ext (T 0).X₃ (T d).X₁ (d+1)) := by
  induction d generalizing T with
  | zero =>
    have hs := (hT 0 (by omega)).1
    apply nontrivial_of_ne ((Ext.mk₀ (𝟙 _)).comp hs.extClass (show 0+1=1 by rfl)) 0
    intro he
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ hs (Ext.mk₀ (𝟙 _)) rfl he
    apply hne (Ext.addEquiv₀ z)
    apply Ext.addEquiv₀.symm.injective
    rw [Ext.addEquiv₀_symm_apply, Ext.addEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
    exact hz
  | succ d ih =>
    obtain ⟨hs, hp, _, he⟩ := hT 0 (by omega)
    by_contra! h
    have hv := CommutativeARC.shift_down _ hs _ d h
    rw [he] at hv
    have := ih (fun i ↦ T (i+1)) (fun j hj ↦ hT _ (by omega)) hne
    exact not_subsingleton _ hv

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_280351.main := by
  rintro ⟨R, rr, ar, fr, d, S, T, he, hs, ps, ht, pt, hn⟩ h₂ h₃
  have pd := pd_bound S d hs ps
  rw [he] at pd
  have : Finite (T 0).X₃ := by
    obtain ⟨h, _, f, _⟩ := ht 0 (by omega)
    exact Finite.of_surjective (T 0).g ((ModuleCat.epi_iff_surjective _).mp h.epi_g)
  have : Finite (T d).X₁ := by
    obtain ⟨h, _, f, _⟩ := ht d (by omega)
    exact Finite.of_injective (T d).f ((ModuleCat.mono_iff_injective _).mp h.mono_f)
  obtain ⟨A, ra, aa, fa, U, V, hA, fu, fv, hx, hv⟩ :=
    h₂ R d _ _ pd (pd_bound T (d+1) ht pt) (last_ext T d ht hn)
  obtain ⟨B, rb, ab, fb, hB, hc, hp⟩ := h₃ A U V hA fu fv hx hv
  refine ⟨ZMod 2, B, inferInstance, rb, ab, ?_, Module.Finite.of_finite, hB, hc, hp⟩
  intro x hx
  refine ⟨1, le_rfl, ?_⟩
  revert hx x
  decide

end OMA.R_mo_280351_R1

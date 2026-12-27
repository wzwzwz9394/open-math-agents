import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3`
(Noncommutative Mayer-Vietoris flat gluing cover descent):
If `f i : T →+* S i` (`i : Fin 3`) have exact left adjoints `E i ⊣ restrictScalars (f i)` and
`leftGlobalDim (S i) ≤ d`, then each `restrictScalars (f i)` preserves injectives and short exact
sequences, hence preserves `HasInjectiveDimensionLE _ d`. From the Mayer-Vietoris short exact
sequence `0 → Y → (E 0 Y)|_T ⊞ (E 1 Y)|_T → (E 2 Y)|_T → 0`, every left `T`-module `Y` satisfies
`HasInjectiveDimensionLE Y (d + 1)`, so `leftGlobalDim T ≤ d + 1 < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_289562

lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
      le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
    have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
        ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
      le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
    have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
        ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
      le_iSup (fun N : ModuleCat.{0} R =>
        ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((h k hlt a).trans (h k hlt b).symm)

lemma leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE {R : Type} [Ring R] (d : ℕ) :
    leftGlobalDim R ≤ (d : ℕ∞) ↔ ∀ Y : ModuleCat.{0} R, HasInjectiveDimensionLE Y d := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  unfold leftGlobalDim
  constructor
  · intro h Y
    rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff]
    intro i hi X e
    have hX : HasProjectiveDimensionLE X d :=
      (projDim_le_iff X d).mp (le_trans (le_iSup (projDim R) X) h)
    exact e.eq_zero_of_hasProjectiveDimensionLT (d + 1) hi
  · intro h
    refine iSup_le fun X => ?_
    rw [projDim_le_iff, HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
    intro i hi Y e
    have hY : HasInjectiveDimensionLE Y d := h Y
    exact e.eq_zero_of_hasInjectiveDimensionLT (d + 1) hi

lemma preservesMonomorphisms_of_shortExact {T S : Type} [Ring T] [Ring S]
    (E : ModuleCat.{0} T ⥤ ModuleCat.{0} S) [E.PreservesZeroMorphisms]
    (hexact : ∀ C : ShortComplex (ModuleCat.{0} T), C.ShortExact → (C.map E).ShortExact) :
    E.PreservesMonomorphisms where
  preserves {X Y} f hf := by
    let C := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hC : C.ShortExact :=
      { exact := ShortComplex.exact_cokernel f
        mono_f := hf
        epi_g := inferInstance }
    exact (hexact C hC).mono_f

lemma restrictScalars_shortExact {T S : Type} [Ring T] [Ring S] (f : T →+* S)
    (C : ShortComplex (ModuleCat.{0} S)) (hC : C.ShortExact) :
    (C.map (ModuleCat.restrictScalars.{0} f)).ShortExact := by
  have hex : Function.Exact C.f.hom C.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp hC.exact
  have hinj : Function.Injective C.f.hom := hC.moduleCat_injective_f
  have hsurj : Function.Surjective C.g.hom := hC.moduleCat_surjective_g
  exact ModuleCat.shortComplex_shortExact _ hex hinj hsurj

lemma hasInjectiveDimensionLE_restrictScalars {T S : Type} [Ring T] [Ring S] (f : T →+* S)
    (E : ModuleCat.{0} T ⥤ ModuleCat.{0} S) [E.PreservesZeroMorphisms]
    (adj : E ⊣ ModuleCat.restrictScalars.{0} f)
    (hexact : ∀ C : ShortComplex (ModuleCat.{0} T), C.ShortExact → (C.map E).ShortExact)
    (d : ℕ) (Z : ModuleCat.{0} S) [HasInjectiveDimensionLE Z d] :
    HasInjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj Z) d := by
  haveI : E.PreservesMonomorphisms := preservesMonomorphisms_of_shortExact E hexact
  induction d generalizing Z with
  | zero =>
    have hI : Injective Z := injective_iff_hasInjectiveDimensionLT_one.mpr inferInstance
    have hRI : Injective ((ModuleCat.restrictScalars.{0} f).obj Z) := adj.map_injective Z hI
    exact injective_iff_hasInjectiveDimensionLT_one.mp hRI
  | succ d ih =>
    let ⟨I, hI, ι, hι⟩ := EnoughInjectives.presentation Z
    let C := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hC : C.ShortExact :=
      { exact := ShortComplex.exact_cokernel ι
        mono_f := hι
        epi_g := inferInstance }
    have hX₃ : HasInjectiveDimensionLE C.X₃ d :=
      (hC.hasInjectiveDimensionLT_X₃_iff d hI).mpr inferInstance
    have hRX₃ : HasInjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj C.X₃) d := ih C.X₃
    have hRI : Injective ((ModuleCat.restrictScalars.{0} f).obj I) := adj.map_injective I hI
    have hRC : (C.map (ModuleCat.restrictScalars.{0} f)).ShortExact :=
      restrictScalars_shortExact f C hC
    exact (hRC.hasInjectiveDimensionLT_X₃_iff d hRI).mp hRX₃

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro R _ _ _ hmv J
  rcases hmv with ⟨S, hRing, f, E, hZero, _, _, hadj, hex, hseq, hgd⟩
  letI : ∀ i, Ring (S i) := hRing
  letI : ∀ i, (E i).PreservesZeroMorphisms := hZero
  rcases WithTop.ne_top_iff_exists.mp (hgd 0).ne with ⟨d₀, hd₀⟩
  rcases WithTop.ne_top_iff_exists.mp (hgd 1).ne with ⟨d₁, hd₁⟩
  rcases WithTop.ne_top_iff_exists.mp (hgd 2).ne with ⟨d₂, hd₂⟩
  let d : ℕ := max d₀ (max d₁ d₂)
  have hle : ∀ i : Fin 3, OMA.S_mo_289562.leftGlobalDim (S i) ≤ (d : ℕ∞) := by
    intro i
    fin_cases i
    · change OMA.S_mo_289562.leftGlobalDim (S 0) ≤ (d : ℕ∞)
      rw [← hd₀]; exact Nat.cast_le.mpr (le_max_left _ _)
    · change OMA.S_mo_289562.leftGlobalDim (S 1) ≤ (d : ℕ∞)
      rw [← hd₁]; exact Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    · change OMA.S_mo_289562.leftGlobalDim (S 2) ≤ (d : ℕ∞)
      rw [← hd₂]; exact Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  have hgdT : OMA.S_mo_289562.leftGlobalDim Rᵐᵒᵖ ≤ ((d + 1 : ℕ) : ℕ∞) := by
    rw [OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE]
    intro Y
    have hstep : ∀ i : Fin 3, CategoryTheory.HasInjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} (f i)).obj ((E i).obj Y)) d := by
      intro i
      have : CategoryTheory.HasInjectiveDimensionLE ((E i).obj Y) d :=
        (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE d).mp (hle i) ((E i).obj Y)
      rcases hadj i with ⟨adj⟩
      exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.hasInjectiveDimensionLE_restrictScalars
        (f i) (E i) adj (hex i) d ((E i).obj Y)
    have h0 : CategoryTheory.HasInjectiveDimensionLT
        ((ModuleCat.restrictScalars.{0} (f 0)).obj ((E 0).obj Y)) (d + 1) := hstep 0
    have h1 : CategoryTheory.HasInjectiveDimensionLT
        ((ModuleCat.restrictScalars.{0} (f 1)).obj ((E 1).obj Y)) (d + 1) := hstep 1
    have hX₃ : CategoryTheory.HasInjectiveDimensionLT
        ((ModuleCat.restrictScalars.{0} (f 2)).obj ((E 2).obj Y)) (d + 1) := hstep 2
    have hX₂_1 : CategoryTheory.HasInjectiveDimensionLT
        ((ModuleCat.restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
         (ModuleCat.restrictScalars.{0} (f 1)).obj ((E 1).obj Y)) (d + 1) :=
      (CategoryTheory.ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact.hasInjectiveDimensionLT_X₂
        (d + 1) h0 h1
    have hX₂ : CategoryTheory.HasInjectiveDimensionLT
        ((ModuleCat.restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
         (ModuleCat.restrictScalars.{0} (f 1)).obj ((E 1).obj Y)) (d + 2) :=
      @CategoryTheory.hasInjectiveDimensionLT_of_ge _ _ _ _ (d + 1) (d + 2) (Nat.le_succ _) hX₂_1
    rcases hseq Y with ⟨α, β, hαβ, hC⟩
    exact hC.hasInjectiveDimensionLT_X₁ (d + 1) hX₃ hX₂
  have hJ : OMA.S_mo_289562.projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ ((d + 1 : ℕ) : ℕ∞) :=
    (le_iSup (OMA.S_mo_289562.projDim Rᵐᵒᵖ) (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J))).trans hgdT
  exact lt_of_le_of_lt hJ (WithTop.coe_lt_top (d + 1))

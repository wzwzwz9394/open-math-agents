import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2`
(Berstein 1958 / Lazard direct-limit subring descent):
Suppose `T := Rᵐᵒᵖ` is left Noetherian and covered by a nonempty directed family `𝒮` of subrings
`A ∈ 𝒮` with `leftGlobalDim A ≤ d`.
1. Using the equational criterion for flatness (`EquationalFlat`), prove every projective module is
   `EquationalFlat`, and every finitely generated `EquationalFlat` module over left Noetherian `T`
   is projective (Lam, Lectures on Modules and Rings, Prop. 4.26 / 4.30).
2. Build the canonical free resolution `K₀ = T ⧸ J`, `F_k = K_k →₀ T`, `K_{k+1} = ker(F_k → K_k)`
   over `T`, together with `A`-submodules `S_K A k ⊆ K_k` for each `A ∈ 𝒮` such that
   `0 → S_K A (k+1) → S_F A k → S_K A k → 0` is exact with `S_F A k` free over `A`.
3. Since `leftGlobalDim A ≤ d`, `S_K A d` is projective (hence `EquationalFlat`) over `A`. Because
   `K d` is the directed union of `S_K A d` over `A ∈ 𝒮`, `K d` is `EquationalFlat` over `T`.
4. By iterated Schanuel's Lemma, the finitely generated `d`-th syzygy `L d` of `T ⧸ J` satisfies
   `L d × Q₁ ≃ₗ[T] K d × Q₂` for projective modules `Q₁, Q₂`. Hence `L d` is `EquationalFlat` and
   finitely generated, so `L d` is projective and `projDim T (T ⧸ J) ≤ d < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

section ProjDimBridge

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

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le {R : Type} [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d :=
  (projDim_le_iff M d).mp ((le_iSup (projDim R) M).trans hgd)

end ProjDimBridge

section EquationalFlatness

/-- Equational criterion for flatness of a left `A`-module `M`. -/
def EquationalFlat (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (m : ℕ) (a : Fin m → A) (x : Fin m → M),
    ∑ j, a j • x j = 0 →
    ∃ (t : ℕ) (b : Fin m → Fin t → A) (y : Fin t → M),
      (∀ j, x j = ∑ u, b j u • y u) ∧ (∀ u, ∑ j, a j * b j u = 0)

lemma equationalFlat_of_projective {A P : Type} [Ring A] [AddCommGroup P] [Module A P]
    [Module.Projective A P] : EquationalFlat A P := by
  classical
  let ε : (P →₀ A) →ₗ[A] P := Finsupp.linearCombination A id
  have hε : Function.Surjective ε := fun p => ⟨Finsupp.single p 1, by simp [ε]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ε LinearMap.id hε
  intro m a x hsum
  let S : Finset P := Finset.univ.biUnion fun j => (s (x j)).support
  let t : ℕ := S.card
  let y : Fin t → P := fun u => (S.equivFin.symm u).1
  let b : Fin m → Fin t → A := fun j u => s (x j) (y u)
  refine ⟨t, b, y, ?_, ?_⟩
  · intro j
    have hsub : (s (x j)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun k => (s (x k)).support) (Finset.mem_univ j)
    have hx : x j = ε (s (x j)) := by
      simpa using (LinearMap.congr_fun hs (x j)).symm
    rw [hx]
    change (Finsupp.linearCombination A id (s (x j))) = ∑ u : Fin t, s (x j) (y u) • y u
    rw [Finsupp.linearCombination_apply]
    change (s (x j)).sum (fun p c => c • p) = ∑ u : Fin t, s (x j) (y u) • y u
    have h1 : (s (x j)).sum (fun p c => c • p) = ∑ p ∈ S, s (x j) p • p :=
      Finset.sum_subset hsub fun p _ hp => by
        simp [Finsupp.notMem_support_iff.mp hp]
    rw [h1]
    refine (Finset.sum_bij (fun u _ => y u) (fun u _ => (S.equivFin.symm u).2)
      (fun u₁ _ u₂ _ h => S.equivFin.symm.injective (Subtype.ext h))
      (fun p hp => ⟨S.equivFin ⟨p, hp⟩, Finset.mem_univ _, by simp [y]⟩)
      (fun _ _ => rfl)).symm
  · intro u
    have hs0 : s (∑ j, a j • x j) = 0 := by rw [hsum, map_zero]
    have hval : (s (∑ j, a j • x j)) (y u) = 0 := by rw [hs0]; rfl
    rw [map_sum] at hval
    have hsmul : (∑ j : Fin m, s (a j • x j)) (y u) = ∑ j : Fin m, a j * s (x j) (y u) := by
      simp [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    rwa [hsmul] at hval

lemma equationalFlat_of_retract {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (i : M →ₗ[A] N) (r : N →ₗ[A] M) (hri : r.comp i = LinearMap.id)
    (hN : EquationalFlat A N) : EquationalFlat A M := by
  intro m a x hsum
  have hsumN : ∑ j, a j • i (x j) = 0 := by
    have : i (∑ j, a j • x j) = 0 := by rw [hsum, map_zero]
    simpa [map_sum, LinearMap.map_smul] using this
  obtain ⟨t, b, y, hxy, hab⟩ := hN m a (fun j => i (x j)) hsumN
  refine ⟨t, b, fun u => r (y u), ?_, hab⟩
  intro j
  have h1 := congrArg r (hxy j)
  have hri_j : r (i (x j)) = x j := LinearMap.congr_fun hri (x j)
  rw [hri_j, map_sum] at h1
  simpa [LinearMap.map_smul] using h1

lemma equationalFlat_prod {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (hM : EquationalFlat A M) (hN : EquationalFlat A N) :
    EquationalFlat A (M × N) := by
  intro m a xz hsum
  have hsumM : ∑ j, a j • (xz j).1 = 0 := by
    have h := congrArg Prod.fst hsum
    simpa [Prod.fst_sum] using h
  have hsumN : ∑ j, a j • (xz j).2 = 0 := by
    have h := congrArg Prod.snd hsum
    simpa [Prod.snd_sum] using h
  obtain ⟨t₁, b₁, y₁, hx₁, ha₁⟩ := hM m a (fun j => (xz j).1) hsumM
  obtain ⟨t₂, b₂, y₂, hx₂, ha₂⟩ := hN m a (fun j => (xz j).2) hsumN
  let b : Fin m → Fin (t₁ + t₂) → A := fun j => Fin.addCases (b₁ j) (b₂ j)
  let y : Fin (t₁ + t₂) → M × N := Fin.addCases (fun u => (y₁ u, 0)) (fun v => (0, y₂ v))
  refine ⟨t₁ + t₂, b, y, ?_, ?_⟩
  · intro j
    apply Prod.ext
    · rw [hx₁ j, Prod.fst_sum, Fin.sum_univ_add]
      simp [b, y]
    · rw [hx₂ j, Prod.snd_sum, Fin.sum_univ_add]
      simp [b, y]
  · intro w
    refine Fin.addCases (fun u => ?_) (fun v => ?_) w
    · simpa [b] using ha₁ u
    · simpa [b] using ha₂ v

lemma exists_endo_kill_one {T L : Type} [Ring T] [AddCommGroup L] [Module T L]
    (hL : EquationalFlat T L) {m : ℕ} (p : (Fin m → T) →ₗ[T] L) (hp : Function.Surjective p)
    (k : Fin m → T) (hk : p k = 0) :
    ∃ θ : (Fin m → T) →ₗ[T] (Fin m → T), p.comp θ = p ∧ θ k = 0 := by
  have hk_eq : k = ∑ j : Fin m, k j • Pi.single j (1 : T) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ j : Fin m, k j • p (Pi.single j 1) = 0 := by
    have h1 := congrArg p hk_eq
    rw [hk, map_sum] at h1
    simpa [LinearMap.map_smul] using h1.symm
  obtain ⟨t, b, y, hxy, hkb⟩ := hL m k (fun j => p (Pi.single j 1)) hsum
  let z : Fin t → (Fin m → T) := fun u => Classical.choose (hp (y u))
  have hz : ∀ u, p (z u) = y u := fun u => Classical.choose_spec (hp (y u))
  let θ : (Fin m → T) →ₗ[T] (Fin m → T) :=
    { toFun := fun v => ∑ j : Fin m, v j • ∑ u : Fin t, b j u • z u
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨θ, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    have hv_eq : v = ∑ j : Fin m, v j • Pi.single j (1 : T) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change p (∑ j : Fin m, v j • ∑ u : Fin t, b j u • z u) = p v
    conv_rhs => rw [hv_eq]
    simp only [map_sum, LinearMap.map_smul, hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hxy j]
  · change ∑ j : Fin m, k j • ∑ u : Fin t, b j u • z u = 0
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [← Finset.sum_smul, hkb u, zero_smul]

lemma exists_endo_kill_list {T L : Type} [Ring T] [AddCommGroup L] [Module T L]
    (hL : EquationalFlat T L) {m : ℕ} (p : (Fin m → T) →ₗ[T] L) (hp : Function.Surjective p) :
    ∀ gs : List (Fin m → T), (∀ g ∈ gs, p g = 0) →
      ∃ θ : (Fin m → T) →ₗ[T] (Fin m → T), p.comp θ = p ∧ ∀ g ∈ gs, θ g = 0 := by
  intro gs
  induction gs with
  | nil =>
    intro _
    exact ⟨LinearMap.id, LinearMap.comp_id p, fun _ h => by cases h⟩
  | cons g gs ih =>
    intro hgs
    obtain ⟨θ₁, hθ₁p, hθ₁k⟩ := ih fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
    have hpg : p (θ₁ g) = 0 := by
      have h1 := LinearMap.congr_fun hθ₁p g
      rw [LinearMap.comp_apply] at h1
      rw [h1]
      exact hgs g (List.mem_cons_self ..)
    obtain ⟨θ₂, hθ₂p, hθ₂k⟩ := exists_endo_kill_one hL p hp (θ₁ g) hpg
    refine ⟨θ₂.comp θ₁, ?_, ?_⟩
    · rw [← LinearMap.comp_assoc, hθ₂p, hθ₁p]
    · intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg''
      · exact hθ₂k
      · simp [LinearMap.comp_apply, hθ₁k g' hg'']

lemma projective_of_equationalFlat_of_isNoetherian {T L : Type} [Ring T] [IsNoetherianRing T]
    [AddCommGroup L] [Module T L] [Module.Finite T L] (hL : EquationalFlat T L) :
    Module.Projective T L := by
  obtain ⟨sL, hsL⟩ := Module.Finite.fg_top (R := T) (M := L)
  let m : ℕ := sL.card
  let v : Fin m → L := fun i => (sL.equivFin.symm i).1
  let p : (Fin m → T) →ₗ[T] L := Fintype.linearCombination T v
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    have hr : Set.range v = (sL : Set L) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact (sL.equivFin.symm i).2
      · intro hx; exact ⟨sL.equivFin ⟨x, hx⟩, by simp [v]⟩
    rw [hr, hsL]
  obtain ⟨sK, hsK⟩ := IsNoetherian.noetherian (LinearMap.ker p)
  let gs : List (Fin m → T) := sK.toList
  have hgs : ∀ g ∈ gs, p g = 0 := by
    intro g hg
    have hmem : g ∈ LinearMap.ker p := by
      rw [← hsK]
      exact Submodule.subset_span (Finset.mem_toList.mp hg)
    exact hmem
  obtain ⟨θ, hθp, hθk⟩ := exists_endo_kill_list hL p hp gs hgs
  have hker : LinearMap.ker p ≤ LinearMap.ker θ := by
    rw [← hsK, Submodule.span_le]
    intro g hg
    exact hθk g (Finset.mem_toList.mpr hg)
  let σFun : L → (Fin m → T) := fun x => θ (Classical.choose (hp x))
  have hσ_eq : ∀ w : Fin m → T, σFun (p w) = θ w := by
    intro w
    dsimp only [σFun]
    set u := Classical.choose (hp (p w))
    have hu : p u = p w := Classical.choose_spec (hp (p w))
    have hsub : u - w ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hu, sub_self]
    have h0 : θ (u - w) = 0 := hker hsub
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let σ : L →ₗ[T] (Fin m → T) :=
    { toFun := σFun
      map_add' := fun x₁ x₂ => by
        obtain ⟨w₁, rfl⟩ := hp x₁
        obtain ⟨w₂, rfl⟩ := hp x₂
        rw [← map_add, hσ_eq, hσ_eq, hσ_eq, map_add]
      map_smul' := fun r x => by
        obtain ⟨w, rfl⟩ := hp x
        rw [← LinearMap.map_smul, hσ_eq, hσ_eq, LinearMap.map_smul]
        rfl }
  have hpσ : p.comp σ = LinearMap.id := by
    ext x
    obtain ⟨w, rfl⟩ := hp x
    change p (σFun (p w)) = p w
    rw [hσ_eq]
    exact LinearMap.congr_fun hθp w
  exact Module.Projective.of_split σ p hpσ

end EquationalFlatness

section CanonicalResolution

/-- Bundled left `T`-module. -/
structure TMod (T : Type) [Ring T] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module T carrier

instance {T : Type} [Ring T] (M : TMod T) : AddCommGroup M.carrier := M.addCommGroup
instance {T : Type} [Ring T] (M : TMod T) : Module T M.carrier := M.module

noncomputable def canEps {T : Type} [Ring T] (M : TMod T) :
    (M.carrier →₀ T) →ₗ[T] M.carrier :=
  Finsupp.linearCombination T id

lemma canEps_surjective {T : Type} [Ring T] (M : TMod T) : Function.Surjective (canEps M) :=
  fun x => ⟨Finsupp.single x 1, by simp [canEps]⟩

noncomputable def canSyz {T : Type} [Ring T] (M : TMod T) : TMod T where
  carrier := LinearMap.ker (canEps M)
  addCommGroup := inferInstance
  module := inferInstance

noncomputable def canIter {T : Type} [Ring T] (M : TMod T) : ℕ → TMod T
  | 0 => M
  | k + 1 => canSyz (canIter M k)

instance subringModule {T : Type} [Ring T] (A : Subring T) (M : Type)
    [AddCommGroup M] [Module T M] : Module A M :=
  Module.compHom M A.subtype

/-- For a subring `A : Subring T` and an `A`-submodule `S` of `M`, the `A`-submodule of `M →₀ T`
consisting of finitely supported functions supported in `S` with coefficients in `A`. -/
def subFree {T : Type} [Ring T] (A : Subring T) {M : TMod T}
    (S : Submodule A M.carrier) : Submodule A (M.carrier →₀ T) where
  carrier := {f : M.carrier →₀ T | (∀ x ∈ f.support, x ∈ S) ∧ (∀ x, f x ∈ A)}
  zero_mem' := ⟨fun _ h => by simp at h, fun _ => A.zero_mem⟩
  add_mem' {f g} hf hg :=
    ⟨fun x hx => by
      classical
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with hfx | hgx
      · exact hf.1 x hfx
      · exact hg.1 x hgx,
     fun x => A.add_mem (hf.2 x) (hg.2 x)⟩
  smul_mem' a {f} hf :=
    ⟨fun x hx => hf.1 x (Finsupp.support_smul hx),
     fun x => A.mul_mem a.2 (hf.2 x)⟩

lemma mem_subFree {T : Type} [Ring T] {A : Subring T} {M : TMod T}
    {S : Submodule A M.carrier} {f : M.carrier →₀ T} :
    f ∈ subFree A S ↔ (∀ x ∈ f.support, x ∈ S) ∧ (∀ x, f x ∈ A) := Iff.rfl

/-- `subFree A S` is isomorphic as an `A`-module to the free `A`-module `S →₀ A`. -/
noncomputable def subFreeEquiv {T : Type} [Ring T] (A : Subring T) {M : TMod T}
    (S : Submodule A M.carrier) : subFree A S ≃ₗ[A] (S →₀ A) := by
  classical
  let toFun : subFree A S → (S →₀ A) := fun f =>
    Finsupp.onFinset (f.1.support.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h))
      (fun s => ⟨f.1 s.1, (mem_subFree.mp f.2).2 s.1⟩)
      (fun s hs => by
        refine Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr ?_)
        intro h0
        apply hs
        exact Subtype.ext h0)
  let invFun : (S →₀ A) → subFree A S := fun g =>
    ⟨g.mapDomain Subtype.val |>.mapRange (fun a : A => (a : T)) rfl,
     mem_subFree.mpr ⟨fun x hx => by
        have h1 : x ∈ (g.mapDomain Subtype.val).support := Finsupp.support_mapRange hx
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
        exact s.2,
      fun x => by
        rw [Finsupp.mapRange_apply]
        by_cases hx : x ∈ S
        · have hval : g.mapDomain Subtype.val x = g ⟨x, hx⟩ :=
            Finsupp.mapDomain_apply Subtype.val_injective g ⟨x, hx⟩
          rw [hval]
          exact (g ⟨x, hx⟩).2
        · have h0 : g.mapDomain Subtype.val x = 0 := by
            by_contra hne
            have hmem : x ∈ (g.mapDomain Subtype.val).support :=
              Finsupp.mem_support_iff.mpr hne
            obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
            exact hx (hs ▸ s.2)
          rw [h0]
          exact A.zero_mem⟩⟩
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun f₁ f₂ => by
        ext s; change ((f₁.1 s.1 + f₂.1 s.1 : T)) = (f₁.1 s.1 : T) + (f₂.1 s.1 : T); rfl
      map_smul' := fun a f => by
        ext s; change (a : T) * f.1 s.1 = (a : T) * f.1 s.1; rfl
      left_inv := fun f => by
        apply Subtype.ext
        ext x
        change ((toFun f).mapDomain Subtype.val x : T) = f.1 x
        by_cases hx : x ∈ S
        · have hval : (toFun f).mapDomain Subtype.val x = toFun f ⟨x, hx⟩ :=
            Finsupp.mapDomain_apply Subtype.val_injective (toFun f) ⟨x, hx⟩
          rw [hval]
          rfl
        · have hfx : f.1 x = 0 := by
            by_contra hne
            exact hx ((mem_subFree.mp f.2).1 x (Finsupp.mem_support_iff.mpr hne))
          have h0 : (toFun f).mapDomain Subtype.val x = 0 := by
            by_contra hne
            have hmem : x ∈ ((toFun f).mapDomain Subtype.val).support :=
              Finsupp.mem_support_iff.mpr hne
            obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
            exact hx (hs ▸ s.2)
          rw [h0, hfx]; rfl
      right_inv := fun g => by
        ext s
        change ((g.mapDomain Subtype.val s.1 : A) : T) = (g s : T)
        rw [Finsupp.mapDomain_apply Subtype.val_injective g s] }

/-- Inductive `A`-submodules inside the canonical resolution of `T ⧸ J`. -/
noncomputable def subK {T : Type} [Ring T] (J : Ideal T) (A : Subring T) :
    ∀ k : ℕ, Submodule A (canIter ({ carrier := T ⧸ J, addCommGroup := inferInstance, module := inferInstance } : TMod T) k).carrier
  | 0 =>
    { carrier := {x : T ⧸ J | ∃ a : A, Submodule.Quotient.mk (a : T) = x}
      zero_mem' := ⟨0, rfl⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [← ha, ← hb]; rfl⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [← ha]; rfl⟩ }
  | k + 1 =>
    { carrier := {u : (canIter ({ carrier := T ⧸ J, addCommGroup := inferInstance, module := inferInstance } : TMod T) (k + 1)).carrier |
        u.1 ∈ subFree A (subK J A k)}
      zero_mem' := (subFree A (subK J A k)).zero_mem
      add_mem' := fun hu hv => (subFree A (subK J A k)).add_mem hu hv
      smul_mem' := fun a _ hu => (subFree A (subK J A k)).smul_mem a hu }

lemma subK_mono {T : Type} [Ring T] (J : Ideal T) {A B : Subring T} (hAB : A ≤ B) :
    ∀ (k : ℕ) (x : (canIter ({ carrier := T ⧸ J, addCommGroup := inferInstance, module := inferInstance } : TMod T) k).carrier),
      x ∈ subK J A k → x ∈ subK J B k := by
  intro k
  induction k with
  | zero =>
    rintro x ⟨a, rfl⟩
    exact ⟨⟨a.1, hAB a.2⟩, rfl⟩
  | succ k ih =>
    rintro u ⟨hsupp, hval⟩
    exact ⟨fun x hx => ih x (hsupp x hx), fun x => hAB (hval x)⟩

lemma directed_finset_upper {T : Type} [Ring T] {𝒮 : Set (Subring T)}
    (hNe : 𝒮.Nonempty) (hDir : DirectedOn (· ≤ ·) 𝒮)
    {ι : Type} (s : Finset ι) (f : ι → Subring T) (hf : ∀ i ∈ s, f i ∈ 𝒮) :
    ∃ A ∈ 𝒮, ∀ i ∈ s, f i ≤ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := hNe
    exact ⟨A, hA, fun _ h => by cases h⟩
  | @insert i s hi ih =>
    obtain ⟨B, hB, hBle⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨C, hC, hfiC, hBC⟩ := hDir (f i) (hf i (Finset.mem_insert_self i s)) B hB
    refine ⟨C, hC, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hfiC
    · exact le_trans (hBle j hjs) hBC

lemma subK_cover {T : Type} [Ring T] (J : Ideal T) {𝒮 : Set (Subring T)}
    (hNe : 𝒮.Nonempty) (hDir : DirectedOn (· ≤ ·) 𝒮) (hCov : ∀ t : T, ∃ A ∈ 𝒮, t ∈ A) :
    ∀ (k : ℕ) (x : (canIter ({ carrier := T ⧸ J, addCommGroup := inferInstance, module := inferInstance } : TMod T) k).carrier),
      ∃ A ∈ 𝒮, x ∈ subK J A k := by
  classical
  intro k
  induction k with
  | zero =>
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H t =>
      obtain ⟨A, hA, htA⟩ := hCov t
      exact ⟨A, hA, ⟨⟨t, htA⟩, rfl⟩⟩
  | succ k ih =>
    intro u
    let M0 : TMod T := ⟨T ⧸ J, inferInstance, inferInstance⟩
    let s := u.1.support
    let chooseA : (canIter M0 k).carrier → Subring T :=
      fun x => Classical.choose (ih x)
    let chooseB : (canIter M0 k).carrier → Subring T :=
      fun x => Classical.choose (hCov (u.1 x))
    obtain ⟨A₁, hA₁, hle₁⟩ := directed_finset_upper hNe hDir s chooseA
      fun x _ => (Classical.choose_spec (ih x)).1
    obtain ⟨A₂, hA₂, hle₂⟩ := directed_finset_upper hNe hDir s chooseB
      fun x _ => (Classical.choose_spec (hCov (u.1 x))).1
    obtain ⟨A, hA, h1A, h2A⟩ := hDir A₁ hA₁ A₂ hA₂
    refine ⟨A, hA, ?_, ?_⟩
    · intro x hx
      exact subK_mono J (le_trans (hle₁ x hx) h1A) k x (Classical.choose_spec (ih x)).2
    · intro x
      by_cases hx : x ∈ s
      · exact le_trans (hle₂ x hx) h2A (Classical.choose_spec (hCov (u.1 x))).2
      · rw [Finsupp.notMem_support_iff.mp hx]
        exact A.zero_mem

lemma subK_shortExact {T : Type} [Ring T] (J : Ideal T) (A : Subring T) (k : ℕ) :
    let M0 : TMod T := ⟨T ⧸ J, inferInstance, inferInstance⟩
    let inc : subK J A (k + 1) →ₗ[A] subFree A (subK J A k) :=
      { toFun := fun u => ⟨u.1.1, u.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let proj : subFree A (subK J A k) →ₗ[A] subK J A k :=
      { toFun := fun f => ⟨canEps (canIter M0 k) f.1, by
          change Finsupp.linearCombination T id f.1 ∈ subK J A k
          rw [Finsupp.linearCombination_apply]
          refine Submodule.sum_mem _ fun x hx => ?_
          have h1 : (⟨f.1 x, (mem_subFree.mp f.2).2 x⟩ : A) • x ∈ subK J A k :=
            (subK J A k).smul_mem ⟨f.1 x, (mem_subFree.mp f.2).2 x⟩ ((mem_subFree.mp f.2).1 x hx)
          exact h1⟩
        map_add' := fun f g => Subtype.ext (map_add (canEps (canIter M0 k)) f.1 g.1)
        map_smul' := fun a f => Subtype.ext (LinearMap.map_smul (canEps (canIter M0 k)) (a : T) f.1) }
    (ShortComplex.moduleCatMk inc proj (LinearMap.ext fun u => Subtype.ext u.1.2)).ShortExact := by
  intro M0 inc proj
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro f
    constructor
    · intro hf0
      have hker : f.1 ∈ LinearMap.ker (canEps (canIter M0 k)) :=
        congrArg Subtype.val hf0
      exact ⟨⟨⟨f.1, hker⟩, f.2⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact Subtype.ext u.1.2
  · intro u₁ u₂ h
    change inc u₁ = inc u₂ at h
    have h1 : (inc u₁).1 = (inc u₂).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h1)
  · rintro ⟨x, hx⟩
    refine ⟨⟨Finsupp.single x (1 : T), mem_subFree.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · intro y hy
      have hyx : y = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
      rwa [hyx]
    · intro y
      by_cases hy : y = x
      · subst hy; simp [A.one_mem]
      · rw [Finsupp.single_eq_of_ne hy]
        exact A.zero_mem
    · apply Subtype.ext
      change Finsupp.linearCombination T id (Finsupp.single x (1 : T)) = x
      simp

lemma subK_projective {T : Type} [Ring T] (J : Ideal T) (A : Subring T) (d : ℕ)
    (hgd : leftGlobalDim A ≤ (d : ℕ∞)) :
    Module.Projective A (subK J A d) := by
  have hstep : ∀ (j k : ℕ),
      HasProjectiveDimensionLE (ModuleCat.of A (subK J A k)) j →
      Projective (ModuleCat.of A (subK J A (k + j))) := by
    intro j
    induction j with
    | zero =>
      intro k hle
      simpa using (projective_iff_hasProjectiveDimensionLE_zero _).mpr hle
    | succ j ih =>
      intro k hle
      have hS := subK_shortExact J A k
      haveI : Module.Projective A (subFree A (subK J A k)) :=
        Module.Projective.of_equiv (subFreeEquiv A (subK J A k)).symm
      haveI hF : Projective (ModuleCat.of A (subFree A (subK J A k))) :=
        (ModuleCat.of A (subFree A (subK J A k))).projective_of_categoryTheory_projective
      have hnext : HasProjectiveDimensionLE (ModuleCat.of A (subK J A (k + 1))) j :=
        (hS.hasProjectiveDimensionLT_X₃_iff j hF).mp hle
      have hres := ih (k + 1) hnext
      have heq : k + 1 + j = k + (j + 1) := by omega
      rwa [heq] at hres
  have h0 : HasProjectiveDimensionLE (ModuleCat.of A (subK J A 0)) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le d hgd _
  have hP : Projective (ModuleCat.of A (subK J A d)) := by
    have h1 := hstep d 0 h0
    rwa [Nat.zero_add] at h1
  exact (ModuleCat.of A (subK J A d)).projective_of_module_projective

lemma equationalFlat_canIter {T : Type} [Ring T] (J : Ideal T) (d : ℕ)
    {𝒮 : Set (Subring T)} (hNe : 𝒮.Nonempty) (hDir : DirectedOn (· ≤ ·) 𝒮)
    (hCov : ∀ t : T, ∃ A ∈ 𝒮, t ∈ A) (hGld : ∀ A ∈ 𝒮, leftGlobalDim A ≤ (d : ℕ∞)) :
    EquationalFlat T (canIter ({ carrier := T ⧸ J, addCommGroup := inferInstance, module := inferInstance } : TMod T) d).carrier := by
  classical
  intro m a x hsum
  let chooseA : Fin m → Subring T := fun j => Classical.choose (hCov (a j))
  let chooseB : Fin m → Subring T := fun j => Classical.choose (subK_cover J hNe hDir hCov d (x j))
  obtain ⟨A₁, hA₁, hle₁⟩ := directed_finset_upper hNe hDir Finset.univ chooseA
    fun j _ => (Classical.choose_spec (hCov (a j))).1
  obtain ⟨A₂, hA₂, hle₂⟩ := directed_finset_upper hNe hDir Finset.univ chooseB
    fun j _ => (Classical.choose_spec (subK_cover J hNe hDir hCov d (x j))).1
  obtain ⟨A, hA, h1A, h2A⟩ := hDir A₁ hA₁ A₂ hA₂
  let aA : Fin m → A := fun j =>
    ⟨a j, le_trans (hle₁ j (Finset.mem_univ j)) h1A (Classical.choose_spec (hCov (a j))).2⟩
  let xA : Fin m → subK J A d := fun j =>
    ⟨x j, subK_mono J (le_trans (hle₂ j (Finset.mem_univ j)) h2A) d (x j)
      (Classical.choose_spec (subK_cover J hNe hDir hCov d (x j))).2⟩
  have hsumA : ∑ j, aA j • xA j = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hsum
  have : Module.Projective A (subK J A d) := subK_projective J A d (hGld A hA)
  obtain ⟨t, bA, yA, hxyA, habA⟩ := equationalFlat_of_projective m aA xA hsumA
  refine ⟨t, fun j u => (bA j u : T), fun u => (yA u).1, ?_, ?_⟩
  · intro j
    have h := congrArg Subtype.val (hxyA j)
    rw [Submodule.coe_sum] at h
    exact h
  · intro u
    have h := congrArg Subtype.val (habA u)
    simpa [aA] using h

end CanonicalResolution

section SchanuelAndFG

lemma schanuel {T : Type} [Ring T]
    {K₁ P₁ M₁ K₂ P₂ M₂ : Type}
    [AddCommGroup K₁] [Module T K₁] [AddCommGroup P₁] [Module T P₁] [Module.Projective T P₁]
    [AddCommGroup M₁] [Module T M₁]
    [AddCommGroup K₂] [Module T K₂] [AddCommGroup P₂] [Module T P₂] [Module.Projective T P₂]
    [AddCommGroup M₂] [Module T M₂]
    (i₁ : K₁ →ₗ[T] P₁) (p₁ : P₁ →ₗ[T] M₁)
    (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁) (hex₁ : Function.Exact i₁ p₁)
    (i₂ : K₂ →ₗ[T] P₂) (p₂ : P₂ →ₗ[T] M₂)
    (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂) (hex₂ : Function.Exact i₂ p₂)
    (e : M₁ ≃ₗ[T] M₂) :
    Nonempty ((K₁ × P₂) ≃ₗ[T] (K₂ × P₁)) := by
  let W : Submodule T (P₁ × P₂) :=
    { carrier := {z | e (p₁ z.1) = p₂ z.2}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change e (p₁ (a.1 + b.1)) = p₂ (a.2 + b.2)
        rw [map_add, map_add, map_add, ha, hb]
      smul_mem' := fun r {a} ha => by
        change e (p₁ (r • a.1)) = p₂ (r • a.2)
        rw [LinearMap.map_smul, LinearMap.map_smul, map_smul, ha] }
  let π₁ : W →ₗ[T] P₁ := (LinearMap.fst T P₁ P₂).comp W.subtype
  have hπ₁ : Function.Surjective π₁ := fun x => by
    obtain ⟨y, hy⟩ := hp₂ (e (p₁ x))
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property π₁ LinearMap.id hπ₁
  let j₂ : K₂ →ₗ[T] W :=
    { toFun := fun k => ⟨(0, i₂ k), by
        change e (p₁ 0) = p₂ (i₂ k)
        rw [map_zero, map_zero, (hex₂ (i₂ k)).mpr ⟨k, rfl⟩]⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (by simp) (map_add i₂ _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (by simp) (LinearMap.map_smul i₂ _ _)) }
  have hexistK₂ : ∀ w : W, ∃ k : K₂, i₂ k = w.1.2 - (s₁ (π₁ w)).1.2 := fun w =>
    (hex₂ (w.1.2 - (s₁ (π₁ w)).1.2)).mp (by
      have h1 : π₁ (w - s₁ (π₁ w)) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hs₁, LinearMap.id_apply, sub_self]
      have h2 : e (p₁ (w.1.1 - (s₁ (π₁ w)).1.1)) = p₂ (w.1.2 - (s₁ (π₁ w)).1.2) :=
        (w - s₁ (π₁ w)).2
      have h0 : w.1.1 - (s₁ (π₁ w)).1.1 = 0 := h1
      rw [h0, map_zero, map_zero] at h2
      exact h2.symm)
  let toK₂ : W →ₗ[T] K₂ :=
    { toFun := fun w => Classical.choose (hexistK₂ w)
      map_add' := fun w₁ w₂ => by
        apply hi₂
        have h12 := Classical.choose_spec (hexistK₂ (w₁ + w₂))
        have h1 := Classical.choose_spec (hexistK₂ w₁)
        have h2 := Classical.choose_spec (hexistK₂ w₂)
        rw [h12, map_add i₂, h1, h2]
        simp only [Submodule.coe_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun r w => by
        apply hi₂
        have h1 := Classical.choose_spec (hexistK₂ (r • w))
        have h2 := Classical.choose_spec (hexistK₂ w)
        rw [RingHom.id_apply, h1, map_smul i₂, h2]
        simp only [SetLike.val_smul, Prod.smul_snd, LinearMap.map_smul, smul_sub] }
  let e₁ : W ≃ₗ[T] (K₂ × P₁) :=
    { toFun := fun w => (toK₂ w, π₁ w)
      invFun := fun kp => j₂ kp.1 + s₁ kp.2
      map_add' := fun _ _ => Prod.ext (map_add toK₂ _ _) (map_add π₁ _ _)
      map_smul' := fun _ _ => Prod.ext (LinearMap.map_smul toK₂ _ _) (LinearMap.map_smul π₁ _ _)
      left_inv := fun w => by
        apply Subtype.ext
        apply Prod.ext
        · change 0 + (s₁ (π₁ w)).1.1 = w.1.1
          rw [zero_add]
          exact LinearMap.congr_fun hs₁ (π₁ w)
        · change i₂ (Classical.choose (hexistK₂ w)) + (s₁ (π₁ w)).1.2 = w.1.2
          rw [Classical.choose_spec (hexistK₂ w), sub_add_cancel]
      right_inv := fun ⟨k, x⟩ => by
        have hπj : π₁ (j₂ k) = 0 := rfl
        have hπ : π₁ (j₂ k + s₁ x) = x := by
          rw [map_add, hπj, zero_add]
          exact LinearMap.congr_fun hs₁ x
        apply Prod.ext
        · apply hi₂
          change i₂ (Classical.choose (hexistK₂ (j₂ k + s₁ x))) = i₂ k
          rw [Classical.choose_spec (hexistK₂ (j₂ k + s₁ x)), hπ]
          change i₂ k + (s₁ x).1.2 - (s₁ x).1.2 = i₂ k
          abel
        · exact hπ }
  let π₂ : W →ₗ[T] P₂ := (LinearMap.snd T P₁ P₂).comp W.subtype
  have hπ₂ : Function.Surjective π₂ := fun y => by
    obtain ⟨x, hx⟩ := hp₁ (e.symm (p₂ y))
    refine ⟨⟨(x, y), ?_⟩, rfl⟩
    change e (p₁ x) = p₂ y
    rw [hx, e.apply_symm_apply]
  obtain ⟨s₂, hs₂⟩ := Module.projective_lifting_property π₂ LinearMap.id hπ₂
  let j₁ : K₁ →ₗ[T] W :=
    { toFun := fun k => ⟨(i₁ k, 0), by
        change e (p₁ (i₁ k)) = p₂ 0
        rw [(hex₁ (i₁ k)).mpr ⟨k, rfl⟩, map_zero, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add i₁ _ _) (by simp))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext (LinearMap.map_smul i₁ _ _) (by simp)) }
  have hexistK₁ : ∀ w : W, ∃ k : K₁, i₁ k = w.1.1 - (s₂ (π₂ w)).1.1 := fun w =>
    (hex₁ (w.1.1 - (s₂ (π₂ w)).1.1)).mp (by
      have h1 : π₂ (w - s₂ (π₂ w)) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hs₂, LinearMap.id_apply, sub_self]
      have h2 : e (p₁ (w.1.1 - (s₂ (π₂ w)).1.1)) = p₂ (w.1.2 - (s₂ (π₂ w)).1.2) :=
        (w - s₂ (π₂ w)).2
      have h0 : w.1.2 - (s₂ (π₂ w)).1.2 = 0 := h1
      rw [h0, map_zero] at h2
      exact e.injective (h2.trans (map_zero e).symm))
  let toK₁ : W →ₗ[T] K₁ :=
    { toFun := fun w => Classical.choose (hexistK₁ w)
      map_add' := fun w₁ w₂ => by
        apply hi₁
        have h12 := Classical.choose_spec (hexistK₁ (w₁ + w₂))
        have h1 := Classical.choose_spec (hexistK₁ w₁)
        have h2 := Classical.choose_spec (hexistK₁ w₂)
        rw [h12, map_add i₁, h1, h2]
        simp only [Submodule.coe_add, Prod.fst_add, map_add]
        abel
      map_smul' := fun r w => by
        apply hi₁
        have h1 := Classical.choose_spec (hexistK₁ (r • w))
        have h2 := Classical.choose_spec (hexistK₁ w)
        rw [RingHom.id_apply, h1, map_smul i₁, h2]
        simp only [SetLike.val_smul, Prod.smul_fst, LinearMap.map_smul, smul_sub] }
  let e₂ : W ≃ₗ[T] (K₁ × P₂) :=
    { toFun := fun w => (toK₁ w, π₂ w)
      invFun := fun kp => j₁ kp.1 + s₂ kp.2
      map_add' := fun _ _ => Prod.ext (map_add toK₁ _ _) (map_add π₂ _ _)
      map_smul' := fun _ _ => Prod.ext (LinearMap.map_smul toK₁ _ _) (LinearMap.map_smul π₂ _ _)
      left_inv := fun w => by
        apply Subtype.ext
        apply Prod.ext
        · change i₁ (Classical.choose (hexistK₁ w)) + (s₂ (π₂ w)).1.1 = w.1.1
          rw [Classical.choose_spec (hexistK₁ w), sub_add_cancel]
        · change 0 + (s₂ (π₂ w)).1.2 = w.1.2
          rw [zero_add]
          exact LinearMap.congr_fun hs₂ (π₂ w)
      right_inv := fun ⟨k, y⟩ => by
        have hπj : π₂ (j₁ k) = 0 := rfl
        have hπ : π₂ (j₁ k + s₂ y) = y := by
          rw [map_add, hπj, zero_add]
          exact LinearMap.congr_fun hs₂ y
        apply Prod.ext
        · apply hi₁
          change i₁ (Classical.choose (hexistK₁ (j₁ k + s₂ y))) = i₁ k
          rw [Classical.choose_spec (hexistK₁ (j₁ k + s₂ y)), hπ]
          change i₁ k + (s₂ y).1.1 - (s₂ y).1.1 = i₁ k
          abel
        · exact hπ }
  exact ⟨e₂.symm.trans e₁⟩

/-- Bundled finitely generated left `T`-module. -/
structure FGMod (T : Type) [Ring T] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module T carrier
  finite : Module.Finite T carrier

instance {T : Type} [Ring T] (M : FGMod T) : AddCommGroup M.carrier := M.addCommGroup
instance {T : Type} [Ring T] (M : FGMod T) : Module T M.carrier := M.module
instance {T : Type} [Ring T] (M : FGMod T) : Module.Finite T M.carrier := M.finite

noncomputable def genFinset {T : Type} [Ring T] (M : FGMod T) : Finset M.carrier :=
  Classical.choose (Module.Finite.fg_top (R := T) (M := M.carrier))

lemma span_genFinset {T : Type} [Ring T] (M : FGMod T) :
    Submodule.span T (genFinset M : Set M.carrier) = ⊤ :=
  Classical.choose_spec (Module.Finite.fg_top (R := T) (M := M.carrier))

noncomputable def genCount {T : Type} [Ring T] (M : FGMod T) : ℕ :=
  (genFinset M).card

noncomputable def genVec {T : Type} [Ring T] (M : FGMod T) : Fin (genCount M) → M.carrier :=
  fun i => ((genFinset M).equivFin.symm i).1

noncomputable def genMap {T : Type} [Ring T] (M : FGMod T) :
    (Fin (genCount M) → T) →ₗ[T] M.carrier :=
  Fintype.linearCombination T (genVec M)

lemma genMap_surjective {T : Type} [Ring T] (M : FGMod T) :
    Function.Surjective (genMap M) := by
  unfold genMap
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  have hrange : Set.range (genVec M) = (genFinset M : Set M.carrier) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ((genFinset M).equivFin.symm i).2
    · intro hx; exact ⟨(genFinset M).equivFin ⟨x, hx⟩, by simp [genVec]⟩
  rw [hrange, span_genFinset]

noncomputable def fgSyz {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) : FGMod T where
  carrier := LinearMap.ker (genMap M)
  addCommGroup := inferInstance
  module := inferInstance
  finite := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)

noncomputable def fgIter {T : Type} [Ring T] [IsNoetherianRing T] (M : FGMod T) : ℕ → FGMod T
  | 0 => M
  | k + 1 => fgSyz (fgIter M k)

lemma projective_punit (T : Type) [Ring T] : Module.Projective T PUnit :=
  Module.Projective.of_lifting_property fun _ g _ =>
    ⟨0, LinearMap.ext fun x => by
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx, map_zero, map_zero]⟩

lemma schanuel_iter {T : Type} [Ring T] [IsNoetherianRing T] (J : Ideal T) :
    let Mfg : FGMod T := ⟨T ⧸ J, inferInstance, inferInstance, inferInstance⟩
    let M0 : TMod T := ⟨T ⧸ J, inferInstance, inferInstance⟩
    ∀ k : ℕ, ∃ (Q₁ Q₂ : Type) (_ : AddCommGroup Q₁) (_ : Module T Q₁) (_ : Module.Projective T Q₁)
        (_ : AddCommGroup Q₂) (_ : Module T Q₂) (_ : Module.Projective T Q₂),
      Nonempty (((fgIter Mfg k).carrier × Q₁) ≃ₗ[T] ((canIter M0 k).carrier × Q₂)) := by
  intro Mfg M0 k
  induction k with
  | zero =>
    exact ⟨PUnit, PUnit, inferInstance, inferInstance, projective_punit T,
      inferInstance, inferInstance, projective_punit T, ⟨LinearEquiv.refl T _⟩⟩
  | succ k ih =>
    rcases ih with ⟨Q₁, Q₂, _, _, hP₁, _, _, hP₂, ⟨e⟩⟩
    let i₁ : (fgIter Mfg (k + 1)).carrier →ₗ[T] ((Fin (genCount (fgIter Mfg k)) → T) × Q₁) :=
      (LinearMap.inl T _ Q₁).comp (LinearMap.ker (genMap (fgIter Mfg k))).subtype
    let p₁ : ((Fin (genCount (fgIter Mfg k)) → T) × Q₁) →ₗ[T] ((fgIter Mfg k).carrier × Q₁) :=
      LinearMap.prodMap (genMap (fgIter Mfg k)) LinearMap.id
    have hi₁ : Function.Injective i₁ := fun a b h =>
      Submodule.injective_subtype _ (congrArg Prod.fst h)
    have hp₁ : Function.Surjective p₁ := fun ⟨x, q⟩ => by
      obtain ⟨v, hv⟩ := genMap_surjective (fgIter Mfg k) x
      exact ⟨(v, q), Prod.ext hv rfl⟩
    have hex₁ : Function.Exact i₁ p₁ := by
      rintro ⟨v, q⟩
      constructor
      · intro h0
        have hv : genMap (fgIter Mfg k) v = 0 := congrArg Prod.fst h0
        have hq : q = 0 := congrArg Prod.snd h0
        exact ⟨⟨v, hv⟩, Prod.ext rfl hq.symm⟩
      · rintro ⟨u, hu⟩
        rw [← hu]
        exact Prod.ext u.2 rfl
    let i₂ : (canIter M0 (k + 1)).carrier →ₗ[T] (((canIter M0 k).carrier →₀ T) × Q₂) :=
      (LinearMap.inl T _ Q₂).comp (LinearMap.ker (canEps (canIter M0 k))).subtype
    let p₂ : (((canIter M0 k).carrier →₀ T) × Q₂) →ₗ[T] ((canIter M0 k).carrier × Q₂) :=
      LinearMap.prodMap (canEps (canIter M0 k)) LinearMap.id
    have hi₂ : Function.Injective i₂ := fun a b h =>
      Submodule.injective_subtype _ (congrArg Prod.fst h)
    have hp₂ : Function.Surjective p₂ := fun ⟨x, q⟩ => by
      obtain ⟨v, hv⟩ := canEps_surjective (canIter M0 k) x
      exact ⟨(v, q), Prod.ext hv rfl⟩
    have hex₂ : Function.Exact i₂ p₂ := by
      rintro ⟨v, q⟩
      constructor
      · intro h0
        have hv : canEps (canIter M0 k) v = 0 := congrArg Prod.fst h0
        have hq : q = 0 := congrArg Prod.snd h0
        exact ⟨⟨v, hv⟩, Prod.ext rfl hq.symm⟩
      · rintro ⟨u, hu⟩
        rw [← hu]
        exact Prod.ext u.2 rfl
    have : Module.Projective T ((Fin (genCount (fgIter Mfg k)) → T) × Q₁) := inferInstance
    have : Module.Projective T (((canIter M0 k).carrier →₀ T) × Q₂) := inferInstance
    obtain ⟨e'⟩ := schanuel i₁ p₁ hi₁ hp₁ hex₁ i₂ p₂ hi₂ hp₂ hex₂ e
    exact ⟨((canIter M0 k).carrier →₀ T) × Q₂, (Fin (genCount (fgIter Mfg k)) → T) × Q₁,
      inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ⟨e'⟩⟩

lemma hasProjectiveDimensionLE_of_fgIter_projective {T : Type} [Ring T] [IsNoetherianRing T]
    (M : FGMod T) (m : ℕ) :
    ∀ k : ℕ, Projective (ModuleCat.of T (fgIter M (k + m)).carrier) →
      HasProjectiveDimensionLE (ModuleCat.of T (fgIter M k).carrier) m := by
  induction m with
  | zero =>
    intro k hP
    simpa using (projective_iff_hasProjectiveDimensionLE_zero _).mp hP
  | succ m ih =>
    intro k hP
    have hS : (ShortComplex.moduleCatMk (LinearMap.ker (genMap (fgIter M k))).subtype
        (genMap (fgIter M k)) (LinearMap.ext fun x => x.2)).ShortExact :=
      ModuleCat.shortComplex_shortExact _
        (by
          change Function.Exact (LinearMap.ker (genMap (fgIter M k))).subtype (genMap (fgIter M k))
          rw [LinearMap.exact_iff, Submodule.range_subtype])
        (Submodule.injective_subtype _) (genMap_surjective (fgIter M k))
    have hF : Projective (ModuleCat.of T (Fin (genCount (fgIter M k)) → T)) :=
      (ModuleCat.of T (Fin (genCount (fgIter M k)) → T)).projective_of_categoryTheory_projective
    have heq : k + 1 + m = k + (m + 1) := by omega
    have hP' : Projective (ModuleCat.of T (fgIter M (k + 1 + m)).carrier) := by
      rwa [heq]
    exact (hS.hasProjectiveDimensionLT_X₃_iff m hF).mpr (ih (k + 1) hP')

end SchanuelAndFG

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro R _ _ _ hdir J
  rcases hdir with ⟨d, 𝒮, hNe, hDir, _, hCov, hGld⟩
  let P := OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.equationalFlat_canIter
    J d hNe hDir hCov hGld
  rcases OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.schanuel_iter J d with
    ⟨Q₁, Q₂, _, _, _, _, _, _, ⟨e⟩⟩
  have hQ₂ : OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.EquationalFlat
      Rᵐᵒᵖ Q₂ :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.equationalFlat_of_projective
  have hRHS := OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.equationalFlat_prod P hQ₂
  have hLHS := OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.equationalFlat_of_retract
    e.toLinearMap e.symm.toLinearMap (LinearMap.ext fun x => e.symm_apply_apply x) hRHS
  let Mfg : OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.FGMod Rᵐᵒᵖ :=
    ⟨Rᵐᵒᵖ ⧸ J, inferInstance, inferInstance, inferInstance⟩
  have hLd_flat := OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.equationalFlat_of_retract
    (LinearMap.inl Rᵐᵒᵖ (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.fgIter Mfg d).carrier Q₁)
    (LinearMap.fst Rᵐᵒᵖ _ Q₁) (LinearMap.ext fun _ => rfl) hLHS
  have hLd_proj : Module.Projective Rᵐᵒᵖ
      (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.fgIter Mfg d).carrier :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.projective_of_equationalFlat_of_isNoetherian hLd_flat
  have hLd_cat : CategoryTheory.Projective
      (ModuleCat.of Rᵐᵒᵖ (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.fgIter Mfg (0 + d)).carrier) := by
    rw [Nat.zero_add]
    exact (ModuleCat.of Rᵐᵒᵖ _).projective_of_categoryTheory_projective
  have hM_le : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) d :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.hasProjectiveDimensionLE_of_fgIter_projective
      Mfg d 0 hLd_cat
  have hle : OMA.S_mo_289562.projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (d : ℕ∞) :=
    (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.projDim_le_iff _ d).mpr hM_le
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top d)

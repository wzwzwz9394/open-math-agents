import OMAReductions.R_mo_280351_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-289656.lean#L1060-L1097 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-289656.lean

section

namespace OMA.S_mo_289656

open CategoryTheory CategoryTheory.Limits

universe u v

variable {A : Type u} [Ring A]

end OMA.S_mo_289656

end

namespace MO289656.FinDimAlg

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656

open scoped Classical

universe u v

section SmallBaseField

end SmallBaseField

section BasicCat

variable {A : Type u} [Ring A]

lemma hom_eq_apply {M N : ModuleCat.{u} A} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

lemma shortExact_iff {S : ShortComplex (ModuleCat.{u} A)} :
    S.ShortExact ↔
      Function.Injective S.f.hom ∧ Function.Surjective S.g.hom ∧
        ∀ x : S.X₂, S.g.hom x = 0 → ∃ y : S.X₁, S.f.hom y = x := by
  constructor
  · intro hS
    exact ⟨(ModuleCat.mono_iff_injective S.f).1 hS.mono_f,
      (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g,
      (ShortComplex.moduleCat_exact_iff S).1 hS.exact⟩
  · rintro ⟨hf, hg, hex⟩
    exact
      { exact := (ShortComplex.moduleCat_exact_iff S).2 hex
        mono_f := (ModuleCat.mono_iff_injective S.f).2 hf
        epi_g := (ModuleCat.epi_iff_surjective S.g).2 hg }

def kMod (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : Module K M :=
  Module.compHom M (algebraMap K A)

lemma kMod_scalarTower (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    @IsScalarTower K A M _ _ (kMod K M).toSMul := by
  letI : Module K M := kMod K M
  exact ⟨fun c a x => by
    change (c • a) • x = algebraMap K A c • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩

def homToKLinear (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    @LinearMap K K _ _ (RingHom.id K) M N _ _ (kMod K M) (kMod K N) := by
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  exact
    { toFun := f.hom
      map_add' := map_add f.hom
      map_smul' := fun c x => by
        change f.hom (algebraMap K A c • x) = algebraMap K A c • f.hom x
        exact map_smul f.hom (algebraMap K A c) x }

noncomputable def finrankK (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : ℕ :=
  @Module.finrank K M _ _ (kMod K M)

lemma finiteDimensionalK_of_moduleFinite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    @FiniteDimensional K M _ _ (kMod K M) := by
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  exact Module.Finite.trans A M

lemma moduleFinite_of_finiteDimensionalK (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A)
    (hM : @FiniteDimensional K M _ _ (kMod K M)) : Module.Finite A M := by
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  exact Module.Finite.of_restrictScalars_finite K A M

lemma moduleFinite_of_epi (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (p : M ⟶ N) [Epi p] [Module.Finite A M] : Module.Finite A N := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hsurj : Function.Surjective (homToKLinear K p) := (ModuleCat.epi_iff_surjective p).1 inferInstance
  exact moduleFinite_of_finiteDimensionalK K N (Module.Finite.of_surjective (homToKLinear K p) hsurj)

lemma moduleFinite_of_mono (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (i : M ⟶ N) [Mono i] [Module.Finite A N] : Module.Finite A M := by
  have : @FiniteDimensional K N _ _ (kMod K N) := finiteDimensionalK_of_moduleFinite K N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hinj : Function.Injective (homToKLinear K i) := (ModuleCat.mono_iff_injective i).1 inferInstance
  let e : M ≃ₗ[K] LinearMap.range (homToKLinear K i) := LinearEquiv.ofInjective (homToKLinear K i) hinj
  exact moduleFinite_of_finiteDimensionalK K M (Module.Finite.equiv e.symm)

lemma finrankK_eq_zero_iff (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    finrankK K M = 0 ↔ Subsingleton M := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  exact Module.finrank_zero_iff

lemma finrankK_shortExact (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) [Module.Finite A S.X₂] :
    finrankK K S.X₂ = finrankK K S.X₁ + finrankK K S.X₃ := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Module.Finite A S.X₁ := moduleFinite_of_mono K S.f
  have : Module.Finite A S.X₃ := moduleFinite_of_epi K S.g
  have : @FiniteDimensional K S.X₁ _ _ (kMod K S.X₁) := finiteDimensionalK_of_moduleFinite K S.X₁
  have : @FiniteDimensional K S.X₂ _ _ (kMod K S.X₂) := finiteDimensionalK_of_moduleFinite K S.X₂
  have : @FiniteDimensional K S.X₃ _ _ (kMod K S.X₃) := finiteDimensionalK_of_moduleFinite K S.X₃
  letI : Module K S.X₁ := kMod K S.X₁
  letI : Module K S.X₂ := kMod K S.X₂
  letI : Module K S.X₃ := kMod K S.X₃
  have hker : LinearMap.ker (homToKLinear K S.g) = LinearMap.range (homToKLinear K S.f) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, homToKLinear, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · exact (shortExact_iff.1 hS).2.2 x
    · rintro ⟨y, rfl⟩; exact hom_eq_apply S.zero y
  have hrk := LinearMap.finrank_range_add_finrank_ker (homToKLinear K S.g)
  have hrange_g : LinearMap.range (homToKLinear K S.g) = ⊤ :=
    LinearMap.range_eq_top.2 (shortExact_iff.1 hS).2.1
  have hdim_range_g : Module.finrank K (LinearMap.range (homToKLinear K S.g)) = Module.finrank K S.X₃ := by
    rw [hrange_g, finrank_top]
  have hdim_ker_g : Module.finrank K (LinearMap.ker (homToKLinear K S.g)) = Module.finrank K S.X₁ := by
    rw [hker]
    exact (LinearEquiv.ofInjective (homToKLinear K S.f) (shortExact_iff.1 hS).1).finrank_eq.symm
  change Module.finrank K S.X₂ = Module.finrank K S.X₁ + Module.finrank K S.X₃
  omega

lemma projective_of_retract {P Q : ModuleCat.{u} A} [Projective P]
    (i : Q ⟶ P) (r : P ⟶ Q) (hir : i ≫ r = 𝟙 Q) : Projective Q := by
  refine ⟨fun {E X} f p hp => ?_⟩
  refine ⟨i ≫ Projective.factorThru (r ≫ f) p, ?_⟩
  rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hir, Category.id_comp]

lemma projective_fin_free (r : ℕ) : Projective (ModuleCat.of A (Fin r → A)) :=
  ModuleCat.projective_of_free (Pi.basisFun A (Fin r))

lemma exists_finite_free_surj (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (r : ℕ) (p : ModuleCat.of A (Fin r → A) ⟶ M), Epi p := by
  rcases Module.Finite.fg_top (R := A) (M := M) with ⟨s, hs⟩
  let r := Fintype.card s
  let e : Fin r ≃ s := (Fintype.equivFin s).symm
  let p_lin : (Fin r → A) →ₗ[A] M :=
    { toFun := fun c => ∑ i : Fin r, c i • (e i).1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨r, ModuleCat.ofHom p_lin, (ModuleCat.epi_iff_surjective _).2 ?_⟩
  intro m
  have hm : m ∈ Submodule.span A (s : Set M) := by rw [hs]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro x hx
    refine ⟨Pi.single (e.symm ⟨x, hx⟩) 1, ?_⟩
    simp only [ModuleCat.hom_ofHom, p_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (e.symm ⟨x, hx⟩)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact ⟨0, map_zero p_lin⟩
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
  · rintro a x _ ⟨cx, hcx⟩
    exact ⟨a • cx, by rw [map_smul, hcx]⟩

lemma shortExact_of_epi {M N : ModuleCat.{u} A} (g : M ⟶ N) [Epi g] :
    (ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.ker g.hom).subtype : ModuleCat.of A (LinearMap.ker g.hom) ⟶ M)
      g
      (by ext ⟨x, hx⟩; exact hx)).ShortExact := by
  rw [shortExact_iff]
  refine ⟨Subtype.val_injective, (ModuleCat.epi_iff_surjective g).1 inferInstance, ?_⟩
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

lemma shortExact_split_iff {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) :
    IsSplitMono S.f ↔ IsSplitEpi S.g := by
  constructor
  · rintro ⟨⟨r, hr⟩⟩
    have hker : ∀ y : S.X₃, ∃ x : S.X₂, S.g.hom x = y ∧ r.hom x = 0 := by
      intro y
      rcases (shortExact_iff.1 hS).2.1 y with ⟨x, hx⟩
      refine ⟨x - S.f.hom (r.hom x), ?_, ?_⟩
      · rw [map_sub, hx, show S.g.hom (S.f.hom (r.hom x)) = 0 from hom_eq_apply S.zero (r.hom x), sub_zero]
      · rw [map_sub, show r.hom (S.f.hom (r.hom x)) = r.hom x from hom_eq_apply hr (r.hom x), sub_self]
    choose s_fun hs_g hs_r using hker
    have hs_uniq : ∀ (x₁ x₂ : S.X₂), S.g.hom x₁ = S.g.hom x₂ → r.hom x₁ = r.hom x₂ → x₁ = x₂ := by
      intro x₁ x₂ hg hr'
      have hsub_g : S.g.hom (x₁ - x₂) = 0 := by rw [map_sub, hg, sub_self]
      rcases (shortExact_iff.1 hS).2.2 (x₁ - x₂) hsub_g with ⟨z, hz⟩
      have hz0 : z = 0 := by
        have h1 : r.hom (S.f.hom z) = z := hom_eq_apply hr z
        rw [hz, map_sub, hr', sub_self] at h1
        exact h1.symm
      rw [hz0, map_zero] at hz
      exact sub_eq_zero.1 hz.symm
    let s : S.X₃ ⟶ S.X₂ := ModuleCat.ofHom
      { toFun := s_fun
        map_add' := fun y₁ y₂ => hs_uniq _ _
          (by rw [map_add, hs_g, hs_g, hs_g])
          (by rw [map_add, hs_r, hs_r, hs_r, add_zero])
        map_smul' := fun a y => hs_uniq _ _
          (by rw [map_smul, hs_g, hs_g]; rfl)
          (by rw [map_smul, hs_r, hs_r, smul_zero]) }
    exact ⟨⟨s, by ext y; exact hs_g y⟩⟩
  · rintro ⟨⟨s, hs⟩⟩
    have hker : ∀ x : S.X₂, ∃ z : S.X₁, S.f.hom z = x - s.hom (S.g.hom x) := by
      intro x
      refine (shortExact_iff.1 hS).2.2 _ ?_
      rw [map_sub, show S.g.hom (s.hom (S.g.hom x)) = S.g.hom x from hom_eq_apply hs (S.g.hom x), sub_self]
    choose r_fun hr_eq using hker
    have hfinj := (shortExact_iff.1 hS).1
    let r : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom
      { toFun := r_fun
        map_add' := fun x₁ x₂ => hfinj (by
          rw [map_add, hr_eq, hr_eq, hr_eq, map_add, map_add]; abel)
        map_smul' := fun a x => hfinj (by
          rw [map_smul, hr_eq, hr_eq, map_smul, map_smul, smul_sub]; rfl) }
    refine ⟨⟨r, ?_⟩⟩
    ext z
    apply hfinj
    change S.f.hom (r_fun (S.f.hom z)) = S.f.hom z
    rw [hr_eq, show S.g.hom (S.f.hom z) = 0 from hom_eq_apply S.zero z, map_zero, sub_zero]

end BasicCat

section FittingAndRadical

variable {A : Type u} [Ring A]

lemma exists_min_proj_cover (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (P : ModuleCat.{u} A) (p : P ⟶ M),
      Module.Finite A P ∧ Projective P ∧ Epi p ∧
        ∀ (Q : ModuleCat.{u} A) (i : Q ⟶ P) (r : P ⟶ Q),
          i ≫ r = 𝟙 Q → i ≫ p = 0 → Subsingleton Q := by
  let S : Set ℕ := {d | ∃ (P : ModuleCat.{u} A) (p : P ⟶ M),
    Module.Finite A P ∧ Projective P ∧ Epi p ∧ finrankK K P = d}
  have hSne : S.Nonempty := by
    rcases exists_finite_free_surj M with ⟨r, p, hp⟩
    exact ⟨finrankK K (ModuleCat.of A (Fin r → A)), ModuleCat.of A (Fin r → A), p,
      inferInstance, projective_fin_free r, hp, rfl⟩
  let dmin := Nat.find hSne
  rcases Nat.find_spec hSne with ⟨P, p, hPfin, hPproj, hPepi, hPdim⟩
  refine ⟨P, p, hPfin, hPproj, hPepi, fun Q i r hir hip => ?_⟩
  have : IsSplitMono i := ⟨⟨r, hir⟩⟩
  have : IsSplitEpi r := ⟨⟨i, hir⟩⟩
  have hse_r := shortExact_of_epi r
  rcases (shortExact_split_iff hse_r).2 inferInstance with ⟨⟨t, ht⟩⟩
  let K' : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker r.hom)
  let j : K' ⟶ P := ModuleCat.ofHom (LinearMap.ker r.hom).subtype
  have : Module.Finite A K' := moduleFinite_of_mono K j
  have : Projective K' := projective_of_retract j t ht
  have hjp_epi : Epi (j ≫ p) := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    rcases (ModuleCat.epi_iff_surjective p).1 hPepi m with ⟨x, rfl⟩
    have hx : x - i.hom (r.hom x) ∈ LinearMap.ker r.hom := by
      change r.hom (x - i.hom (r.hom x)) = 0
      rw [map_sub, show r.hom (i.hom (r.hom x)) = r.hom x from hom_eq_apply hir (r.hom x), sub_self]
    refine ⟨⟨x - i.hom (r.hom x), hx⟩, ?_⟩
    change p.hom (x - i.hom (r.hom x)) = p.hom x
    rw [map_sub, show p.hom (i.hom (r.hom x)) = 0 from hom_eq_apply hip (r.hom x), sub_zero]
  have hmin_le : dmin ≤ finrankK K K' := Nat.find_min' hSne ⟨K', j ≫ p, inferInstance, inferInstance, hjp_epi, rfl⟩
  have hsum : finrankK K P = finrankK K K' + finrankK K Q := finrankK_shortExact K hse_r
  have hQ0 : finrankK K Q = 0 := by omega
  have : Module.Finite A Q := moduleFinite_of_epi K r
  exact (finrankK_eq_zero_iff K Q).1 hQ0

end FittingAndRadical

end MO289656.FinDimAlg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-289877.lean#L15-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-289877.lean

section

namespace OMA.S_mo_289877

open CategoryTheory

end OMA.S_mo_289877

end

section Proof

open CategoryTheory OMA.S_mo_289877

private lemma injective_of_retract {R : Type} [Ring R] {M E : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    [Module.Injective R E] (i : M →ₗ[R] E) (r : E →ₗ[R] M) (hr : ∀ x, r (i x) = x) :
    Module.Injective R M := by
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := Module.Injective.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  simp only [LinearMap.comp_apply, hh x, hr]

end Proof

namespace MO280351

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_280351 MO289656.FinDimAlg

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

lemma selfInjective (hs : IsSymmetricAlgebra K A) : Module.Injective A A := by
  obtain ⟨l, hsym, hnd⟩ := hs
  let b : A →ₗ[K] Module.Dual K A :=
    { toFun := fun u ↦
        { toFun := fun a ↦ l (a * u)
          map_add' := by intros; simp [add_mul]
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp }
  have bi : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).2
    intro u hu
    by_contra hn
    obtain ⟨v, hv⟩ := hnd u hn
    apply hv
    rw [hsym]
    exact DFunLike.congr_fun hu v
  have bs : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp bi
  apply Module.Baer.injective
  intro I f
  let g : I.restrictScalars K →ₗ[K] K := l.comp (f.restrictScalars K)
  obtain ⟨g', hg⟩ := LinearMap.exists_extend g
  obtain ⟨u, rfl⟩ := bs g'
  have hv (a : I) : l ((a : A) * u) = l (f a) :=
    DFunLike.congr_fun hg a
  refine ⟨LinearMap.mulRight A u, fun x hx ↦ ?_⟩
  change x * u = f ⟨x,hx⟩
  apply bi
  ext y
  change l (y * (x * u)) = l (y * f ⟨x,hx⟩)
  rw [← mul_assoc]
  have h := hv (y • (⟨x,hx⟩ : I))
  rw [map_smul] at h
  exact h

lemma inj_of_finite_proj [Module.Injective A A] (P : ModuleCat.{0} A)
    [Module.Finite A P] [Projective P] : Injective P := by
  obtain ⟨r, p, hp⟩ := exists_finite_free_surj P
  apply (Module.injective_iff_injective_object A P).mp
  exact injective_of_retract (Projective.factorThru (𝟙 P) p).hom p.hom
    (hom_eq_apply (Projective.factorThru_comp (𝟙 P) p))


end MO280351

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-488064.lean#L117-L120 (via LTS Wiki)

namespace OMA.P_mo_488064

open SkewMonoidAlgebra

noncomputable section

section Coordinates

variable {A G : Type*} [Ring A] [Group G] [MulSemiringAction G A]

end Coordinates

section Corners

variable {A : Type*} [Ring A]

private def cornerMap {e : A} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    A →+* he.Corner where
  toFun x := ⟨e * x, (Subsemigroup.mem_corner_iff_mul_left he hc).mpr (by
    rw [← mul_assoc, he.eq])⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_one' := Subtype.ext (mul_one _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_mul' x y := Subtype.ext (show e * (x * y) = (e * x) * (e * y) from by
    rw [← mul_assoc e x y, ← mul_assoc (e * x) e y, mul_assoc e x e,
      ← (hc.comm x).eq, ← mul_assoc e e x, he.eq])

private theorem cornerMap_surjective {e : A} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    Function.Surjective (cornerMap he hc) := by
  intro x
  exact ⟨x.1, Subtype.ext ((Subsemigroup.mem_corner_iff_mul_left he hc).mp x.2)⟩

end Corners

end

end OMA.P_mo_488064

namespace MO280351

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_280351 MO289656.FinDimAlg

variable {K A B : Type} [Field K] [Ring A] [Ring B]

lemma restrictProj (p : A →+* B) (s : B →+ A) (sp : ∀ b, p (s b) = b)
    (hs : ∀ a b, s (p a * b) = a * s b) :
    (ModuleCat.restrictScalars.{0} p).PreservesProjectiveObjects := by
  constructor
  intro X hX
  let Y := (ModuleCat.restrictScalars.{0} p).obj X
  apply (IsProjective.iff_projective Y).mp
  obtain ⟨u, hu⟩ := (X.projective_of_module_projective).out
  let v : Y →ₗ[A] Y →₀ A :=
    { toFun := fun y ↦ (u y).mapRange s s.map_zero
      map_add' := by
        intro x y
        change (u ((show X from x) + (show X from y))).mapRange s s.map_zero =
          (u x).mapRange s s.map_zero + (u y).mapRange s s.map_zero
        rw [map_add]
        ext i
        simp
      map_smul' := by
        intro a y
        change (u (p a • (show X from y))).mapRange s s.map_zero =
          a • (u y).mapRange s s.map_zero
        rw [map_smul]
        ext i
        simp [hs] }
  refine ⟨v, fun y ↦ ?_⟩
  have he (r : B) (x : Y) : s r • x = r • (show X from x) := by
    change p (s r) • (show X from x) = _
    rw [sp]
  change (Finsupp.linearCombination A (id : Y → Y)) ((u y).mapRange s s.map_zero) = y
  rw [Finsupp.linearCombination_apply]
  change ((u y).mapRange s s.map_zero).sum (fun i a ↦ a • (show Y from i)) = y
  rw [Finsupp.sum_mapRange_index (by intro; exact zero_smul _ _)]
  have he' : (fun (i : X) (b : B) ↦ s b • (show Y from i)) =
      (fun (i : X) (b : B) ↦ b • i) := by
    funext i b
    exact he b i
  rw [he']
  simpa [Finsupp.linearCombination_apply] using! hu y

lemma restrictFull (p : A →+* B) (hp : Function.Surjective p) :
    (ModuleCat.restrictScalars.{0} p).Full := by
  constructor
  intro X Y f
  let g : X →ₗ[B] Y :=
    { toFun := fun x ↦ f x
      map_add' := fun a b ↦ map_add f.hom a b
      map_smul' := by
        intro b x
        obtain ⟨a, rfl⟩ := hp b
        exact f.hom.map_smul a x }
  exact ⟨ModuleCat.ofHom g, rfl⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-460941.lean#L155-L170 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/statements/mo-460941.lean
lemma ext_left {X Y Z : ModuleCat.{0} A} (i : Z ⟶ X) (p : X ⟶ Z) (h : i ≫ p = 𝟙 Z)
    {n : ℕ} (hA : Subsingleton (Ext X Y n)) : Subsingleton (Ext Z Y n) := by
  have key (x : Ext Z Y n) : x = 0 := by
    have h1 : (Ext.mk₀ p).comp x (zero_add n) = 0 := Subsingleton.elim _ _
    have h2 := Ext.mk₀_comp_mk₀_assoc i p x
    rw [h1, Ext.comp_zero, h, Ext.mk₀_id_comp] at h2
    exact h2.symm
  exact ⟨fun x y ↦ by rw [key x, key y]⟩

lemma ext_right {X Y Z : ModuleCat.{0} A} (i : Z ⟶ Y) (p : Y ⟶ Z) (h : i ≫ p = 𝟙 Z)
    {n : ℕ} (hA : Subsingleton (Ext X Y n)) : Subsingleton (Ext X Z n) := by
  have key (x : Ext X Z n) : x = 0 := by
    have h1 : x.comp (Ext.mk₀ i) (add_zero n) = 0 := Subsingleton.elim _ _
    have h2 := Ext.comp_assoc x (Ext.mk₀ i) (Ext.mk₀ p) (add_zero n) rfl (by simp : n+0+0=n)
    rw [h1, Ext.zero_comp, Ext.mk₀_comp_mk₀, h, Ext.comp_mk₀_id] at h2
    exact h2.symm
  exact ⟨fun x y ↦ by rw [key x, key y]⟩

lemma small_image {X : ModuleCat.{0} A} [Finite X] (f : X ⟶ X) (hf : f ≫ f = f)
    (hne : f ≠ 𝟙 _) :
    ∃ (Z : ModuleCat.{0} A) (_ : Finite Z) (i : Z ⟶ X) (p : X ⟶ Z),
      i ≫ p = 𝟙 Z ∧ p ≫ i = f ∧ Nat.card Z < Nat.card X := by
  classical
  let Z := ModuleCat.of A (LinearMap.range f.hom)
  let i : Z ⟶ X := ModuleCat.ofHom (LinearMap.range f.hom).subtype
  let p : X ⟶ Z := ModuleCat.ofHom f.hom.rangeRestrict
  have hi : i ≫ p = 𝟙 Z := by
    ext ⟨_,y,rfl⟩
    exact hom_eq_apply hf y
  have hsur : ¬ Function.Surjective i := by
    intro hs
    apply hne
    ext x
    obtain ⟨y,rfl⟩ := hs x
    exact hom_eq_apply (congrArg (fun t ↦ t ≫ i) hi) y
  have hinj : Function.Injective i := Subtype.val_injective
  have : Finite Z := Finite.of_injective i hinj
  refine ⟨Z, inferInstance, i, p, hi, rfl, ?_⟩
  let _ := Fintype.ofFinite Z
  let _ := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective i hinj hsur

lemma trivial_idempotents {X : ModuleCat.{0} A} [Finite X]
    (P : (X ⟶ X) → Prop) (hid : ¬ P (𝟙 X))
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (Z : ModuleCat.{0} A) [Finite Z] (i : Z ⟶ X) (p : X ⟶ Z),
      i ≫ p = 𝟙 _ → Nat.card Z < Nat.card X → P (p ≫ i))
    (f : X ⟶ X) (hf : f ≫ f = f) : f = 0 ∨ f = 𝟙 X := by
  have aux (g : X ⟶ X) (h : g ≫ g = g) (hne : g ≠ 𝟙 X) : P g := by
    obtain ⟨Z, fz, i, p, e, rfl, lt⟩ := small_image g h hne
    exact hs Z i p e lt
  by_contra! hn
  have hh := hadd f (𝟙 X - f) (aux f hf hn.2) (aux _ (by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
      hf, sub_self, sub_zero]) (by simpa using hn.1))
  rw [add_sub_cancel] at hh
  exact hid hh

lemma no_summand {X : ModuleCat.{0} A} (hn : ¬Projective X)
    (h : ∀ f : X ⟶ X, f ≫ f = f → f = 0 ∨ f = 𝟙 X) : NoProjSummand A X := by
  intro U V hc hp
  let i := ModuleCat.ofHom U.subtype
  let p := ModuleCat.ofHom (U.projectionOnto V hc)
  have hi : i ≫ p = 𝟙 _ := by
    apply ModuleCat.hom_ext
    exact Submodule.projectionOnto_comp_subtype hc
  rcases h (p ≫ i) (by simp only [Category.assoc, ← Category.assoc i p, hi, Category.id_comp])
    with hz|ho
  · exact U.eq_bot_iff.mpr fun x hx ↦ by
      have hh := hom_eq_apply (congrArg (fun t ↦ i ≫ t) hz) ⟨x,hx⟩
      rw [← Category.assoc, hi, Category.id_comp, Limits.comp_zero] at hh
      exact hh
  · have : Projective (ModuleCat.of A U) := (IsProjective.iff_projective U).mp hp
    exact (hn (projective_of_retract p i ho)).elim


lemma central_action {X : ModuleCat.{0} A} (e : A) (he : IsIdempotentElem e)
    (hc : ∀ a, e * a = a * e)
    (h : ∀ f : X ⟶ X, f ≫ f = f → f = 0 ∨ f = 𝟙 X) :
    (∀ x : X, e • x = 0) ∨ (∀ x : X, e • x = x) := by
  let f : X ⟶ X := ModuleCat.ofHom
    { toFun := fun x ↦ e • x
      map_add' := smul_add e
      map_smul' := fun a x ↦ by
        change e • a • x = a • e • x
        rw [← mul_smul, hc a, mul_smul] }
  have hf : f ≫ f = f := by
    ext x
    change e • e • x = e • x
    rw [← mul_smul, he.eq]
  exact (h f hf).imp (fun z ↦ hom_eq_apply z) (fun o ↦ hom_eq_apply o)

lemma same_side {X Y : ModuleCat.{0} A} [Module.Finite A X]
    (x : Ext X Y 1) (hx : x ≠ 0) (e : A) (hc : ∀ a, e * a = a * e)
    (hX : ∀ u : X, e • u = u) (hY : ∀ v : Y, e • v = 0) : False := by
  obtain ⟨r, p, hep⟩ := exists_finite_free_surj X
  have h := shortExact_of_epi p
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ h Y x
    (Ext.eq_zero_of_projective (n := 0) _) (show 1+0=1 by rfl)
  let P := ModuleCat.of A (Fin r → A)
  let N := ModuleCat.of A (LinearMap.ker p.hom)
  let i : N ⟶ P := ModuleCat.ofHom (LinearMap.ker p.hom).subtype
  let g : P ⟶ N := ModuleCat.ofHom
    { toFun := fun u ↦ ⟨u - e • u, by
        change p.hom (u - e • u) = 0
        rw [map_sub, map_smul, hX, sub_self]⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [smul_add, add_sub_add_comm])
      map_smul' := fun a u ↦ Subtype.ext (by
        change a • u - e • a • u = a • (u - e • u)
        rw [← mul_smul e, hc a, mul_smul, smul_sub]) }
  let f := Ext.addEquiv₀ z
  have hf : i ≫ g ≫ f = f := by
    ext u
    change f.hom (u - e • u) = f.hom u
    rw [map_sub, map_smul, hY, sub_zero]
  apply hx
  rw [← hz, ← Ext.mk₀_addEquiv₀_apply z]
  change h.extClass.comp (Ext.mk₀ f) rfl = 0
  rw [← hf, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) rfl (by decide : 1+0+0=1)]
  exact (congrArg (fun a : Ext X P 1 ↦ a.comp (Ext.mk₀ (g ≫ f)) (add_zero 1))
    h.extClass_comp).trans (by rw [Ext.zero_comp])

lemma descend_pair (p : A →+* B) (s : B →+ A) (sp : ∀ b, p (s b) = b)
    (hs : ∀ a b, s (p a * b) = a * s b)
    (X Y : ModuleCat.{0} A) (U V : ModuleCat.{0} B)
    (hx : (ModuleCat.restrictScalars p).obj U = X)
    (hy : (ModuleCat.restrictScalars p).obj V = Y)
    (hp : Nontrivial (Ext X Y 1)) (hv : ∀ n : ℕ, Subsingleton (Ext X Y (n+2))) :
    Nontrivial (Ext U V 1) ∧ ∀ n : ℕ, Subsingleton (Ext U V (n+2)) := by
  subst X Y
  let F := ModuleCat.restrictScalars.{0} p
  have : F.PreservesProjectiveObjects := restrictProj p s sp hs
  have : F.Full := restrictFull p fun b ↦ ⟨s b, sp b⟩
  have : F.PreservesHomology := F.preservesHomology_of_map_exact
    (by
      intro S hS
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
      exact hS)
  have : Limits.PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  have : Limits.PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  refine ⟨(F.mapExt_bijective_of_preservesProjectiveObjects U V 1).2.nontrivial, fun n ↦ ?_⟩
  have : Subsingleton (Ext (F.obj U) (F.obj V) (n+2)) := hv n
  exact ⟨fun x y ↦ (F.mapExt_bijective_of_preservesProjectiveObjects U V (n+2)).1
    (Subsingleton.elim _ _)⟩

lemma cut [Finite A] [Algebra K A] (hA : IsSymmetricAlgebra K A)
    (U V : ModuleCat.{0} A) [Finite U] [Finite V]
    (hp : Nontrivial (Ext U V 1)) (hv : ∀ n : ℕ, Subsingleton (Ext U V (n+2)))
    (e : A) (he : IsIdempotentElem e) (hc : IsMulCentral e)
    (he1 : e ≠ 1) (hu : ∀ x : U, e • x = x) (hw : ∀ y : V, e • y = y) :
    ∃ (D : Type) (_ : Ring D) (_ : Algebra K D) (_ : Finite D)
      (Z W : ModuleCat.{0} D), Finite Z ∧ Finite W ∧
      Nat.card D + Nat.card Z + Nat.card W < Nat.card A + Nat.card U + Nat.card V ∧
      IsSymmetricAlgebra K D ∧ Nontrivial (Ext Z W 1) ∧
      ∀ n : ℕ, Subsingleton (Ext Z W (n+2)) := by
  let D := he.Corner
  let p : A →+* D := OMA.P_mo_488064.cornerMap he hc
  have ps : Function.Surjective p := OMA.P_mo_488064.cornerMap_surjective he hc
  let s : D →+ A := { toFun := fun b ↦ b.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have sp (b : D) : p (s b) = b :=
    Subtype.ext ((Subsemigroup.mem_corner_iff_mul_left he hc).mp b.2)
  have hs (a : A) (b : D) : s (p a * b) = a * s b := by
    change e * a * b.1 = a * b.1
    rw [(hc.comm a).eq, mul_assoc, (Subsemigroup.mem_corner_iff_mul_left he hc).mp b.2]
  let i := p.comp (algebraMap K A)
  let alg : Algebra K D := i.toAlgebra' (by
    intro a b
    obtain ⟨c, rfl⟩ := ps b
    change p (algebraMap K A a) * p c = p c * p (algebraMap K A a)
    rw [← map_mul, ← map_mul, Algebra.commutes])
  have lift (X : ModuleCat.{0} A) [Finite X] (heX : ∀ x : X, e • x = x) :
      ∃ Y : ModuleCat.{0} D, (ModuleCat.restrictScalars p).obj Y = X ∧
        Finite Y ∧ Nat.card Y = Nat.card X := by
    let m : Module D X :=
      { smul := fun b x ↦ s b • x
        one_smul := heX
        mul_smul := fun a b x ↦ mul_smul (s a) (s b) x
        smul_add := fun a x y ↦ smul_add (s a) x y
        smul_zero := fun a ↦ smul_zero (s a)
        add_smul := fun a b x ↦ add_smul (s a) (s b) x
        zero_smul := fun x ↦ zero_smul A x }
    let Y := ModuleCat.of D X
    have hY : (ModuleCat.restrictScalars p).obj Y = X := by
      have H : Module.compHom X p = X.isModule := by
        apply Module.ext'
        intro a x
        change (e * a) • x = a • x
        rw [mul_smul, heX]
      change @ModuleCat.of A _ X _ (Module.compHom X p) = X
      rw [H]
    exact ⟨Y, hY, inferInstanceAs (Finite X), rfl⟩
  obtain ⟨Z, hz, finz, hz'⟩ := lift U hu
  obtain ⟨W, hw, finw, hw'⟩ := lift V hw
  have si : Function.Injective s := fun _ _ h ↦ Subtype.ext h
  have : Finite D := Finite.of_injective s si
  refine ⟨D, inferInstance, alg, inferInstance, Z, W, finz, finw, ?_, ?_,
    descend_pair p s sp hs U V Z W hz hw hp hv⟩
  · rw [hz', hw', add_lt_add_iff_right, add_lt_add_iff_right]
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite D
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_of_notMem s si (b := 1)
    rintro ⟨a, ha⟩
    have hm : e * s a = s a := (Subsemigroup.mem_corner_iff_mul_left he hc).mp a.2
    rw [ha, mul_one] at hm
    exact he1 hm
  · obtain ⟨l, hl, hn⟩ := hA
    let j : D →ₗ[K] A :=
      { toFun := s
        map_add' := s.map_add
        map_smul' := by
          intro c b
          change s (p (algebraMap K A c) * b) = c • s b
          rw [hs, Algebra.smul_def] }
    refine ⟨l.comp j, fun a b ↦ hl (s a) (s b), ?_⟩
    intro a ha
    obtain ⟨x, hx⟩ := hn (s a) (fun h ↦ ha <| si <| h.trans s.map_zero.symm)
    refine ⟨p x, ?_⟩
    change l (s a * (e * x)) ≠ 0
    rw [← mul_assoc, ← (hc.comm (s a)).eq]
    have hm : e * s a = s a := (Subsemigroup.mem_corner_iff_mul_left he hc).mp a.2
    rwa [hm]

lemma finish [Algebra (ZMod 2) A] [Finite A] (U V : ModuleCat.{0} A)
    (hA : IsSymmetricAlgebra (ZMod 2) A) (fu : Finite U) (fv : Finite V)
    (hp : Nontrivial (Ext U V 1)) (hv : ∀ n : ℕ, Subsingleton (Ext U V (n+2))) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra (ZMod 2) B) (_ : Finite B),
      IsSymmetricAlgebra (ZMod 2) B ∧ IsConnected B ∧ ∃ X M : ModuleCat.{0} B, IsCutePair B X M := by
  classical
  let P (d : ℕ) := ∃ (B : Type) (_ : Ring B) (_ : Algebra (ZMod 2) B) (_ : Finite B)
    (X Y : ModuleCat.{0} B), d = Nat.card B + Nat.card X + Nat.card Y ∧ Finite X ∧ Finite Y ∧
    IsSymmetricAlgebra (ZMod 2) B ∧ Nontrivial (Ext X Y 1) ∧
      ∀ n : ℕ, Subsingleton (Ext X Y (n+2))
  have ht : ∃ d, P d := ⟨_, A, inferInstance, inferInstance, inferInstance, U, V, rfl,
    fu, fv, hA, hp, hv⟩
  obtain ⟨B, rb, ab, fb, X, Y, hd, fx, fy, hB, ht₁, ht₂⟩ := Nat.find_spec ht
  obtain ⟨x, hx⟩ := exists_ne (0 : Ext X Y 1)
  have : Module.Finite B X := Module.Finite.of_finite
  have : Module.Finite B Y := Module.Finite.of_finite
  have : FiniteDimensional (ZMod 2) B := Module.Finite.of_finite
  have : Module.Injective B B := selfInjective hB
  have hn : ¬Projective X := fun _ ↦ hx (Ext.eq_zero_of_projective (n := 0) x)
  have hm : ¬Projective Y := by
    intro hyp
    have : Injective Y := inj_of_finite_proj Y
    exact hx (Ext.eq_zero_of_injective (n := 0) x)
  have hix : ∀ f : X ⟶ X, f ≫ f = f → f = 0 ∨ f = 𝟙 X := by
    apply trivial_idempotents (fun f ↦ (Ext.mk₀ f).comp x (zero_add 1) = 0)
    · simpa using hx
    · intro f g hf hg
      rw [Ext.mk₀_add, Ext.add_comp, hf, hg, zero_add]
    · intro Z fz i p e lt
      have hs : Subsingleton (Ext Z Y 1) := by
        by_contra! h
        exact Nat.find_min ht (m := Nat.card B + Nat.card Z + Nat.card Y) (by omega)
          ⟨B, rb, ab, fb, Z, Y, rfl, fz, fy, hB, h, fun n ↦ ext_left i p e (ht₂ n)⟩
      have h0 : (Ext.mk₀ i).comp x (zero_add 1) = 0 := Subsingleton.elim _ _
      rw [← Ext.mk₀_comp_mk₀_assoc, h0, Ext.comp_zero]
  have hiy : ∀ f : Y ⟶ Y, f ≫ f = f → f = 0 ∨ f = 𝟙 Y := by
    apply trivial_idempotents (fun f ↦ x.comp (Ext.mk₀ f) (add_zero 1) = 0)
    · simpa using hx
    · intro f g hf hg
      rw [Ext.mk₀_add, Ext.comp_add, hf, hg, add_zero]
    · intro Z fz i p e lt
      have hs : Subsingleton (Ext X Z 1) := by
        by_contra! h
        exact Nat.find_min ht (m := Nat.card B + Nat.card X + Nat.card Z) (by omega)
          ⟨B, rb, ab, fb, X, Z, rfl, fx, fz, hB, h, fun n ↦ ext_right i p e (ht₂ n)⟩
      have h0 : x.comp (Ext.mk₀ p) (add_zero 1) = 0 := Subsingleton.elim _ _
      rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) rfl (by decide : 1+0+0=1),
        h0, Ext.zero_comp]
  have hnt : Nontrivial B := by
    refine ⟨0, 1, fun h ↦ hn ?_⟩
    have : Subsingleton X := ⟨fun x y ↦ by
      calc
        x = (0 : B) • x := by rw [h, one_smul]
        _ = (0 : B) • y := by simp
        _ = y := by rw [h, one_smul]⟩
    exact (IsProjective.iff_projective X).mp ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  have absurdCut (e : B) (he : IsIdempotentElem e) (hc : ∀ a : B, e * a = a * e)
      (ne : e ≠ 1) (hu : ∀ t : X, e • t = t) (hw : ∀ t : Y, e • t = t) : False := by
    have hc' : IsMulCentral e :=
      ⟨hc, fun a b ↦ (mul_assoc e a b).symm, fun a b ↦ mul_assoc a b e⟩
    obtain ⟨D, rd, ad, fd, Z, W, fz, fw, lt, hs, hext, hv⟩ :=
      cut hB X Y ht₁ ht₂ e he hc' ne hu hw
    rw [← hd] at lt
    exact Nat.find_min ht lt ⟨D, rd, ad, fd, Z, W, rfl, fz, fw, hs, hext, hv⟩
  refine ⟨B, rb, ab, fb, hB, ⟨hnt, ?_⟩, X, Y, inferInstance, inferInstance,
    no_summand hn hix, no_summand hm hiy, 1, le_rfl, ht₁, ?_⟩
  · intro e he hc
    by_contra! ne
    have hc' (a : B) : (1-e)*a = a*(1-e) := by rw [sub_mul, mul_sub, one_mul, mul_one, hc]
    rcases central_action e he hc hix with h₁|h₁ <;>
      rcases central_action e he hc hiy with h₂|h₂
    · exact absurdCut _ he.one_sub hc' (by simpa using ne.1)
        (fun t ↦ by rw [sub_smul, one_smul, h₁, sub_zero])
        (fun t ↦ by rw [sub_smul, one_smul, h₂, sub_zero])
    · exact same_side x hx _ hc' (fun u ↦ by rw [sub_smul, one_smul, h₁, sub_zero])
        (fun v ↦ by rw [sub_smul, one_smul, h₂, sub_self])
    · exact same_side x hx _ hc h₁ h₂
    · exact absurdCut _ he hc ne.2 h₁ h₂
  · intro n h
    rw [show 1+n = n-1+2 by omega]
    exact ht₂ _

end MO280351

theorem OMA.solution : OMA.R_mo_280351_R1.H3 := by
  intro A ra aa fa U V
  exact MO280351.finish U V

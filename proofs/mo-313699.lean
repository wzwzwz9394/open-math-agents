import OMAStatements.S_mo_313699

namespace OMA.P_mo_313699
open OMA.S_mo_313699
open CategoryTheory CategoryTheory.Limits

variable {k : Type} [Field k] {X Y : Type}

/-- The structure sheaf of the point z. -/
noncomputable def dl (z : Y) : QC k Y := fun y => ModuleCat.of k (PLift (y = z) →₀ k)

/-- Its generator. -/
noncomputable def ez (z : Y) : (dl (k := k) z z : ModuleCat.{0} k) :=
  (Finsupp.single ⟨rfl⟩ 1 : PLift (z = z) →₀ k)

theorem ez_ne (z : Y) : ez (k := k) z ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

/-- Transport between fibres. -/
def trL (M : QC k Y) {y z : Y} (h : y = z) : M z →ₗ[k] M y := by
  subst h
  exact LinearMap.id

/-- The map from the point sheaf given by an element of the fibre. -/
noncomputable def hat (M : QC k Y) (z : Y) (m : M z) : dl z ⟶ M := fun y =>
  ModuleCat.ofHom (Finsupp.linearCombination k (fun h : PLift (y = z) => trL M h.down m))

theorem hat_ez (M : QC k Y) (z : Y) (m : M z) : (hat M z m z).hom (ez z) = m :=
  (Finsupp.linearCombination_single k 1 _).trans (one_smul k m)

theorem dl_ext {z : Y} {N : QC k Y} (g h : dl z ⟶ N)
    (e : (g z).hom (ez z) = (h z).hom (ez z)) : g = h := by
  refine funext fun y => ModuleCat.hom_ext (Finsupp.lhom_ext' fun ⟨hy⟩ => ?_)
  subst hy
  exact LinearMap.ext_ring e

theorem dl_zero {y z : Y} (h : y ≠ z) (w : (dl (k := k) z y : ModuleCat.{0} k)) : w = 0 :=
  Finsupp.ext fun a => absurd a.down h

theorem hat_nat {M N : QC k Y} (g : M ⟶ N) (z : Y) (m : M z) :
    hat M z m ≫ g = hat N z ((g z).hom m) :=
  dl_ext _ _ ((congrArg (g z).hom (hat_ez M z m)).trans (hat_ez N z _).symm)

/-- The structure sheaf. -/
noncomputable abbrev US (k : Type) [Field k] (Y : Type) : QC k Y := fun _ => ModuleCat.of k k

open Classical in
/-- The map from M to a point sheaf given by a functional on the fibre. -/
noncomputable def dualMap (M : QC k Y) (z : Y) (l : M z →ₗ[k] k) : M ⟶ dl z := fun y =>
  ModuleCat.ofHom (if h : y = z then
    (Finsupp.lsingle ⟨h⟩ : k →ₗ[k] (PLift (y = z) →₀ k)) ∘ₗ l ∘ₗ trL M h.symm else 0)

open Classical in
theorem dualMap_apply (M : QC k Y) (z : Y) (l : M z →ₗ[k] k) (m : M z) :
    (dualMap M z l z).hom m = l m • ez z := by
  change (dite _ _ _ : M z →ₗ[k] (PLift (z = z) →₀ k)) m = _
  rw [dif_pos rfl]
  exact (Finsupp.smul_single_one _ (l m)).symm

/-- The projection of the structure sheaf to the point z. -/
noncomputable def rt (z : Y) : US k Y ⟶ dl z := dualMap _ z LinearMap.id

theorem rt_one (z : Y) : (rt (k := k) z z).hom (1 : k) = ez z :=
  (dualMap_apply _ z _ _).trans (one_smul k _)

/-! ### Every sheaf is a coproduct of point sheaves -/

noncomputable def isCol (M : QC k Y) {ι : Y → Type} (b : ∀ y, Module.Basis (ι y) k (M y)) :
    IsColimit (Cofan.mk M fun j : Σ y, ι y => hat M j.1 (b j.1 j.2)) :=
  Cofan.IsColimit.mk _
    (fun t y => ModuleCat.ofHom ((b y).constr k fun i => (t.inj ⟨y, i⟩ y).hom (ez y)))
    (fun t ⟨y, i⟩ => dl_ext _ _ <| by
      change (b y).constr k _ ((hat M y (b y i) y).hom (ez y)) = _
      rw [hat_ez, Module.Basis.constr_basis])
    fun t m hm => funext fun y => ModuleCat.hom_ext <| (b y).ext fun i =>
      ((congrArg (m y).hom (hat_ez M y (b y i))).symm.trans
        (congrArg (fun g => (g y).hom (ez y)) (hm ⟨y, i⟩))).trans ((b y).constr_basis k _ i).symm

section functor
variable (F : QC k Y ⥤ QC k X)

theorem mem_span [PreservesColimitsOfSize.{0, 0} F] (M : QC k Y) {ι : Y → Type}
    (b : ∀ y, Module.Basis (ι y) k (M y)) (x : X) (w : (F.obj M x : ModuleCat.{0} k)) :
    w ∈ ⨆ j : Σ y, ι y, LinearMap.range (F.map (hat M j.1 (b j.1 j.2)) x).hom := by
  let S : ∀ x, Submodule k (F.obj M x) := fun x =>
    ⨆ j : Σ y, ι y, LinearMap.range (F.map (hat M j.1 (b j.1 j.2)) x).hom
  let g : F.obj M ⟶ fun x => ModuleCat.of k (F.obj M x ⧸ S x) := fun x => ModuleCat.ofHom (S x).mkQ
  have e : g = fun x => 0 := (isColimitOfPreserves F (isCol M b)).hom_ext fun ⟨j⟩ =>
    funext fun x => ModuleCat.hom_ext <| LinearMap.ext fun v =>
      (Submodule.Quotient.mk_eq_zero (S x)).2 (Submodule.mem_iSup_of_mem j ⟨v, rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero (S x)).1 (congrArg (fun t => (t x).hom w) e)

theorem map_comp_hom {M N K : QC k Y} (g : M ⟶ N) (g' : N ⟶ K) (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) :
    (F.map (g ≫ g') x).hom w = (F.map g' x).hom ((F.map g x).hom w) := by
  rw [F.map_comp]; rfl

theorem map_id_hom {M : QC k Y} (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) : (F.map (𝟙 M) x).hom w = w := by
  rw [F.map_id]; rfl

variable {F} (hF : IsLin F)
include hF

theorem map_smul_hom {M N : QC k Y} (c : k) (g h : M ⟶ N) (e : h = fun y => c • g y) (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) : (F.map h x).hom w = c • (F.map g x).hom w := by
  subst e
  rw [hF.2 M N c g x]
  rfl

theorem map_add_hom {M N : QC k Y} (g g' h : M ⟶ N) (e : h = fun y => g y + g' y) (x : X)
    (w : (F.obj M x : ModuleCat.{0} k)) :
    (F.map h x).hom w = (F.map g x).hom w + (F.map g' x).hom w := by
  subst e
  rw [hF.1 M N g g' x]
  rfl

/-! ### The point attached to x -/

theorem pointx [PreservesColimitsOfSize.{0, 0} F] (e : F.obj (US k Y) ≅ US k X) (x : X) :
    ∃ (z : Y) (v : (F.obj (dl z) x : ModuleCat.{0} k)), v ≠ 0 ∧ (∀ w, ∃ c : k, c • v = w) ∧
      ∀ z', z' ≠ z → ∀ w : (F.obj (dl z') x : ModuleCat.{0} k), w = 0 := by
  let E := (Pi.isoApp e x).toLinearEquiv
  let u : ∀ z : Y, dl z ⟶ US k Y := fun z => hat (US k Y) z (1 : k)
  have uinj : ∀ z (w : (F.obj (dl z) x : ModuleCat.{0} k)),
      (F.map (rt z) x).hom ((F.map (u z) x).hom w) = w := fun z w => by
    rw [← map_comp_hom, dl_ext (u z ≫ rt z) (𝟙 _)
      ((congrArg (rt z z).hom (hat_ez (US k Y) z (1 : k))).trans (rt_one z)), map_id_hom]
  have uzero : ∀ z z', z ≠ z' → ∀ (w : (F.obj (dl z) x : ModuleCat.{0} k)),
      (F.map (rt z') x).hom ((F.map (u z) x).hom w) = 0 := fun z z' h w => by
    rw [← map_comp_hom, map_smul_hom hF 0 (u z ≫ rt z') _
      (dl_ext _ _ ((dl_zero h _).trans (dl_zero h _).symm)), zero_smul]
  obtain ⟨z, v, hv⟩ : ∃ z, ∃ v : (F.obj (dl z) x : ModuleCat.{0} k), v ≠ 0 := by
    by_contra! hc
    refine E.symm.map_ne_zero_iff.2 one_ne_zero ((Submodule.mem_bot k).1 ((Submodule.mem_iSup _).1
      (mem_span F (US k Y) (fun _ => Module.Basis.singleton Unit k) x _) ⊥ ?_))
    rintro j _ ⟨w, rfl⟩
    simp [hc j.1 w]
  have hav : (F.map (u z) x).hom v ≠ 0 := fun h => hv (by rw [← uinj z v, h, map_zero])
  have hsp := (finrank_eq_one_iff_of_nonzero' _ hav).1 (E.finrank_eq.trans (Module.finrank_self k))
  refine ⟨z, v, hv, fun w => ?_, fun z' hz w => ?_⟩
  · obtain ⟨c, hc⟩ := hsp ((F.map (u z) x).hom w)
    exact ⟨c, by rw [← uinj z w, ← hc, map_smul, uinj]⟩
  · obtain ⟨c, hc⟩ := hsp ((F.map (u z') x).hom w)
    rw [← uinj z' w, ← hc, map_smul, uzero z z' hz.symm, smul_zero]

/-! ### The comparison isomorphism -/

variable {f : X → Y} (v : ∀ x, (F.obj (dl (f x)) x : ModuleCat.{0} k))

noncomputable def rhoL (M : QC k Y) (x : X) : M (f x) →ₗ[k] (F.obj M x : ModuleCat.{0} k) where
  toFun m := (F.map (hat M (f x) m) x).hom (v x)
  map_add' m n := map_add_hom hF _ _ _ (dl_ext _ _ (by simp [hat_ez])) x _
  map_smul' c m := map_smul_hom hF _ _ _ (dl_ext _ _ (by simp [hat_ez])) x _

theorem rhoL_apply (M : QC k Y) (x : X) (m : M (f x)) :
    rhoL hF v M x m = (F.map (hat M (f x) m) x).hom (v x) := rfl

theorem rho_inj (hv : ∀ x, v x ≠ 0) (M : QC k Y) (x : X) :
    Function.Injective (rhoL hF v M x) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm =>
    (Module.forall_dual_apply_eq_zero_iff k m).1 fun l => ?_
  have h2 := map_smul_hom hF (l m) (𝟙 _) (hat M (f x) m ≫ dualMap M (f x) l)
    (dl_ext _ _ (by simp [hat_ez, dualMap_apply])) x (v x)
  rw [map_comp_hom, map_id_hom, ← rhoL_apply hF v, hm, map_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right (hv x)

theorem rho_surj [PreservesColimitsOfSize.{0, 0} F]
    (h1 : ∀ x (w : (F.obj (dl (f x)) x : ModuleCat.{0} k)), ∃ c : k, c • v x = w)
    (h0 : ∀ x z', z' ≠ f x → ∀ w : (F.obj (dl z') x : ModuleCat.{0} k), w = 0)
    (M : QC k Y) (x : X) : Function.Surjective (rhoL hF v M x) := fun w =>
  (Submodule.mem_iSup _).1 (mem_span F M (fun y => Module.Basis.ofVectorSpace k (M y)) x w)
    (LinearMap.range (rhoL hF v M x)) <| by
    rintro ⟨y, i⟩ _ ⟨w, rfl⟩
    by_cases hy : y = f x
    · subst hy
      obtain ⟨c, rfl⟩ := h1 x w
      rw [map_smul]
      exact Submodule.smul_mem _ _ ⟨_, rfl⟩
    · rw [h0 x y hy w, map_zero]
      exact Submodule.zero_mem _

theorem exists_iso [PreservesColimitsOfSize.{0, 0} F] (e : F.obj (US k Y) ≅ US k X) :
    ∃ f : X → Y, Nonempty (F ≅ pull k f) := by
  choose f v hv h1 h0 using pointx hF e
  refine ⟨f, ⟨(NatIso.ofComponents (F := pull k f) (G := F) (fun M => Pi.isoMk fun x =>
    (LinearEquiv.ofBijective (rhoL hF v M x)
      ⟨rho_inj hF v hv M x, rho_surj hF v h1 h0 M x⟩).toModuleIso) fun g => ?_).symm⟩⟩
  ext x m
  exact (congrArg (fun t => (F.map t x).hom (v x)) (hat_nat g (f x) m)).symm.trans
    (map_comp_hom _ _ _ x (v x))

end functor

theorem pull_inj {f g : X → Y} (t : pull k f ≅ pull k g) : f = g := by
  funext x
  by_contra h
  exact ez_ne (k := k) (f x) ((Pi.isoApp (t.app (dl (f x))) x).toLinearEquiv.map_eq_zero_iff.1
    (dl_zero (Ne.symm h) _))

theorem aut_trivial (f : X → Y) (a : pull k f ≅ pull k f) (h : a.hom.app (US k Y) = 𝟙 _) :
    a = Iso.refl _ := by
  ext M x m
  let t := rt (f x) ≫ hat M (f x) m
  have ht : (t (f x)).hom (1 : k) = m :=
    (congrArg (hat M (f x) m (f x)).hom (rt_one _)).trans (hat_ez _ _ _)
  have h2 : (a.hom.app M x).hom ((t (f x)).hom (1 : k)) =
      (t (f x)).hom ((a.hom.app (US k Y) x).hom (1 : k)) :=
    congrArg (fun s => (s x).hom (1 : k)) (a.hom.naturality t)
  rw [h, ht] at h2
  exact h2.trans ht

theorem pull_colim (f : X → Y) : PreservesColimitsOfSize.{0, 0} (pull k f) :=
  ⟨fun {_} _ => ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone
    (pi.coconeOfCoconeEvalIsColimit fun _ => colimit.isColimit _)
    (pi.coconeOfCoconeEvalIsColimit (F := K ⋙ pull k f) fun x =>
      colimit.isColimit (K ⋙ Pi.eval _ (f x)))⟩⟩

end OMA.P_mo_313699

theorem OMA.solution : type_of% @OMA.S_mo_313699.main := by
  intro k _ X Y
  refine ⟨fun F hF _ ⟨e⟩ => ?_, OMA.P_mo_313699.aut_trivial, fun f =>
    ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, OMA.P_mo_313699.pull_colim f,
      ⟨CategoryTheory.Iso.refl _⟩⟩⟩
  obtain ⟨f, ⟨i⟩⟩ := OMA.P_mo_313699.exists_iso hF e
  exact ⟨f, ⟨i⟩, fun g ⟨j⟩ => OMA.P_mo_313699.pull_inj (j.symm.trans i)⟩

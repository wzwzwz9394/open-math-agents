import Mathlib

/-!
# Symmetric group-cocycle descends to symmetric product

Source: https://mathoverflow.net/questions/450455
Author: KuSi (2023-07-09)

Let `C` be a complex curve with universal covering `p : Ctilde → C`. Any group 1-cocycle
`e` of the deck group `(DeckTransform p)^n ≅ π₁(C^n)` with values in the global
nonvanishing holomorphic functions `H⁰(Ctilde^n, O^×)` defines a holomorphic line bundle
`L_e` on `C^n`. We formalize the question of whether symmetry of each function `e_γ` in its
`n` variables in `Ctilde` implies that `L_e` descends to a holomorphic line bundle on the
symmetric product `C^{(n)} = C^n / S_n`.
-/

namespace OMA.S_mo_450455

open scoped Manifold ContDiff

universe u

/-- Biholomorphic deck transformations of a holomorphic covering `p : Ctilde → C`. -/
structure DeckTransform {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) where
  toHomeomorph : Ctilde ≃ₜ Ctilde
  holo_toFun : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) toHomeomorph
  holo_invFun : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) toHomeomorph.symm
  proj_comp : ∀ z : Ctilde, p (toHomeomorph z) = p z

noncomputable instance instGroupDeckTransform {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) : Group (DeckTransform p) where
  mul g h :=
    { toHomeomorph := h.toHomeomorph.trans g.toHomeomorph
      holo_toFun := g.holo_toFun.comp h.holo_toFun
      holo_invFun := h.holo_invFun.comp g.holo_invFun
      proj_comp := fun z => (g.proj_comp (h.toHomeomorph z)).trans (h.proj_comp z) }
  one :=
    { toHomeomorph := Homeomorph.refl Ctilde
      holo_toFun := mdifferentiable_id
      holo_invFun := mdifferentiable_id
      proj_comp := fun _ => rfl }
  inv g :=
    { toHomeomorph := g.toHomeomorph.symm
      holo_toFun := g.holo_invFun
      holo_invFun := g.holo_toFun
      proj_comp := fun z =>
        (g.proj_comp (g.toHomeomorph.symm z)).symm.trans
          (congrArg p (g.toHomeomorph.apply_symm_apply z)) }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g :=
    @Eq.ndrec (Ctilde ≃ₜ Ctilde) (Homeomorph.refl Ctilde)
      (fun t => ∀ (a : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) t)
        (b : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) t.symm)
        (c : ∀ z, p (t z) = p z),
        DeckTransform.mk t a b c =
          DeckTransform.mk (Homeomorph.refl Ctilde) mdifferentiable_id mdifferentiable_id
            (fun _ => rfl))
      (fun _ _ _ => rfl) (g.toHomeomorph.trans g.toHomeomorph.symm)
      (Homeomorph.ext g.toHomeomorph.symm_apply_apply).symm
      (g.holo_invFun.comp g.holo_toFun)
      ((funext (fun x =>
        (congrArg g.toHomeomorph.symm
          (congrArg (fun k : Ctilde ≃ₜ Ctilde => k x)
            (Homeomorph.symm_symm g.toHomeomorph))).symm) :
          ⇑g.toHomeomorph.symm ∘ ⇑g.toHomeomorph =
            ⇑(g.toHomeomorph.trans g.toHomeomorph.symm).symm) ▸
        (g.holo_invFun.comp g.holo_toFun))
      (fun z =>
        ((g.proj_comp (g.toHomeomorph.symm (g.toHomeomorph z))).symm.trans
          (congrArg p (g.toHomeomorph.apply_symm_apply (g.toHomeomorph z)))).trans
          (g.proj_comp z))

/-- Coordinatewise action of `(DeckTransform p)^n` on `Ctilde^n`. -/
def deckProdAct {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    {p : Ctilde → C} {n : ℕ}
    (γ : Fin n → DeckTransform p) (z : Fin n → Ctilde) : Fin n → Ctilde :=
  fun i => (γ i).toHomeomorph (z i)

/-- `p : Ctilde → C` is a holomorphic universal covering map of complex curves. -/
def IsUniversalHolomorphicCover {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) : Prop :=
  ConnectedSpace Ctilde ∧ SimplyConnectedSpace Ctilde ∧
    IsCoveringMap p ∧ Function.Surjective p ∧
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) p ∧
    ∀ z : Ctilde, ∃ U : Set Ctilde, IsOpen U ∧ z ∈ U ∧ IsOpen (p '' U) ∧
      ∃ s : C → Ctilde, (∀ w ∈ U, s (p w) = w) ∧
        (∀ x ∈ p '' U, p (s x) = x ∧ s x ∈ U) ∧
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) s (p '' U)

/-- Holomorphicity of `f : C^n → ℂ` at `x : C^n` in product complex charts. -/
def IsHolomorphicAtN {C : Type u} [TopologicalSpace C] [ChartedSpace ℂ C]
    {n : ℕ} (f : (Fin n → C) → ℂ) (x : Fin n → C) : Prop :=
  DifferentiableAt ℂ (fun w : Fin n → ℂ => f (fun i => (chartAt ℂ (x i)).symm (w i)))
    (fun i => chartAt ℂ (x i) (x i))

/-- Holomorphicity of `f : C^n → ℂ` on a subset `U ⊆ C^n`. -/
def IsHolomorphicOnN {C : Type u} [TopologicalSpace C] [ChartedSpace ℂ C]
    {n : ℕ} (f : (Fin n → C) → ℂ) (U : Set (Fin n → C)) : Prop :=
  ∀ x ∈ U, IsHolomorphicAtN f x

/-- A group 1-cocycle `e` of `(DeckTransform p)^n` with values in `H⁰(Ctilde^n, O^×)`. -/
def IsHolomorphicGroupCocycle {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ) : Prop :=
  (∀ γ : Fin n → DeckTransform p,
    IsHolomorphicOnN (fun z => ((e γ z : ℂˣ) : ℂ)) Set.univ) ∧
  (∀ (γ δ : Fin n → DeckTransform p) (z : Fin n → Ctilde),
    e (γ * δ) z = e γ (deckProdAct δ z) * e δ z)

/-- Each `e_γ` is symmetric under all permutations of its `n` variables in `Ctilde`. -/
def IsSymmetricCocycle {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ) : Prop :=
  ∀ (γ : Fin n → DeckTransform p) (σ : Equiv.Perm (Fin n)) (z : Fin n → Ctilde),
    e γ (z ∘ σ) = e γ z

/-- Orbit equivalence relation on `Ctilde^n × ℂ` defining the line bundle `L_e`. -/
def cocycleRel {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (zw₁ zw₂ : (Fin n → Ctilde) × ℂ) : Prop :=
  ∃ γ : Fin n → DeckTransform p,
    deckProdAct γ zw₁.1 = zw₂.1 ∧ ((e γ zw₁.1 : ℂˣ) : ℂ) * zw₁.2 = zw₂.2

/-- Setoid on `Ctilde^n × ℂ` associated with the group 1-cocycle `e`. -/
noncomputable def cocycleSetoid {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (he : IsHolomorphicGroupCocycle p n e) : Setoid ((Fin n → Ctilde) × ℂ) where
  r := cocycleRel p n e
  iseqv :=
    { refl := fun zw =>
        have h1 : e 1 zw.1 = 1 :=
          mul_left_cancel ((he.2 1 1 zw.1).symm.trans ((congrArg (fun g => e g zw.1)
            (one_mul (1 : Fin n → DeckTransform p))).trans (mul_one (e 1 zw.1)).symm))
        ⟨1, rfl,
          (congrArg (fun u : ℂˣ => ((u : ℂˣ) : ℂ) * zw.2) h1).trans (one_mul zw.2)⟩
      symm := fun {zw₁ zw₂} ⟨γ, hγz, hγw⟩ =>
        have h1 : e 1 zw₁.1 = 1 :=
          mul_left_cancel ((he.2 1 1 zw₁.1).symm.trans ((congrArg (fun g => e g zw₁.1)
            (one_mul (1 : Fin n → DeckTransform p))).trans (mul_one (e 1 zw₁.1)).symm))
        have hinv : e γ⁻¹ zw₂.1 * e γ zw₁.1 = 1 :=
          hγz ▸ ((he.2 γ⁻¹ γ zw₁.1).symm.trans
            ((congrArg (fun g => e g zw₁.1) (inv_mul_cancel γ)).trans h1))
        ⟨γ⁻¹,
          funext (fun i =>
            ((congrArg (γ i).toHomeomorph.symm (congrFun hγz i)).symm.trans
              ((γ i).toHomeomorph.symm_apply_apply (zw₁.1 i)) :
              ((γ i).toHomeomorph.symm (zw₂.1 i)) = zw₁.1 i)),
          hγw ▸ ((mul_assoc ((e γ⁻¹ zw₂.1 : ℂˣ) : ℂ) ((e γ zw₁.1 : ℂˣ) : ℂ) zw₁.2).symm.trans
            ((congrArg (fun u : ℂ => u * zw₁.2)
              ((Units.val_mul (e γ⁻¹ zw₂.1) (e γ zw₁.1)).symm.trans
                (congrArg Units.val hinv))).trans (one_mul zw₁.2)))⟩
      trans := fun {zw₁ _ _} ⟨γ, hγz, hγw⟩ ⟨δ, hδz, hδw⟩ =>
        ⟨δ * γ,
          funext (fun i =>
            ((congrArg (δ i).toHomeomorph (congrFun hγz i)).trans (congrFun hδz i) :
              (δ i).toHomeomorph ((γ i).toHomeomorph (zw₁.1 i)) = _)),
          ((congrArg (fun u : ℂˣ => ((u : ℂˣ) : ℂ) * zw₁.2) (he.2 δ γ zw₁.1)).trans
            ((congrArg (fun u : ℂ => u * zw₁.2) (Units.val_mul (e δ (deckProdAct γ zw₁.1))
              (e γ zw₁.1))).trans
              ((mul_assoc ((e δ (deckProdAct γ zw₁.1) : ℂˣ) : ℂ)
                ((e γ zw₁.1 : ℂˣ) : ℂ) zw₁.2).trans
                (hγz ▸ hγw ▸ hδw))))⟩ }

/-- Total space of the holomorphic line bundle `L_e = (Ctilde^n × ℂ) / π₁(C^n)` on `C^n`. -/
def CocycleLineBundle {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (he : IsHolomorphicGroupCocycle p n e) : Type u :=
  Quotient (cocycleSetoid p n e he)

noncomputable instance instTopCocycleLineBundle {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (he : IsHolomorphicGroupCocycle p n e) :
    TopologicalSpace (CocycleLineBundle p n e he) :=
  instTopologicalSpaceQuotient

/-- Quotient constructor `(z, w) ↦ [z, w]` into `L_e`. -/
noncomputable def cocycleBundleMk {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (he : IsHolomorphicGroupCocycle p n e)
    (z : Fin n → Ctilde) (w : ℂ) : CocycleLineBundle p n e he :=
  Quotient.mk (cocycleSetoid p n e he) (z, w)

/-- Bundle projection `L_e → C^n`. -/
noncomputable def cocycleBundleProj {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (he : IsHolomorphicGroupCocycle p n e) :
    CocycleLineBundle p n e he → (Fin n → C) :=
  Quotient.lift (fun zw : (Fin n → Ctilde) × ℂ => fun i => p (zw.1 i))
    (fun zw₁ _ ⟨γ, hγz, _⟩ =>
      funext (fun i =>
        ((γ i).proj_comp (zw₁.1 i)).symm.trans (congrArg p (congrFun hγz i))))

/-- Symmetric-group orbit relation on `C^n` defining `C^{(n)} = C^n / S_n`. -/
def permSetoid (C : Type u) (n : ℕ) : Setoid (Fin n → C) where
  r x y := ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl (Fin n), rfl⟩
      symm := fun {x _} ⟨σ, hσ⟩ =>
        ⟨σ.symm, funext (fun i =>
          (congrFun hσ (σ.symm i)).symm.trans (congrArg x (σ.apply_symm_apply i)))⟩
      trans := fun {_ _ _} ⟨σ, hσ⟩ ⟨τ, hτ⟩ =>
        ⟨τ.trans σ, (congrArg (fun f => f ∘ τ) hσ).trans hτ⟩ }

/-- The `n`-th symmetric product `C^{(n)} = C^n / S_n` with the quotient topology. -/
def SymmetricProduct (C : Type u) (n : ℕ) : Type u :=
  Quotient (permSetoid C n)

instance instTopSymmetricProduct (C : Type u) [TopologicalSpace C] (n : ℕ) :
    TopologicalSpace (SymmetricProduct C n) :=
  instTopologicalSpaceQuotient

/-- Quotient projection `q : C^n → C^{(n)}`. -/
def symQuotMap {C : Type u} {n : ℕ} (x : Fin n → C) : SymmetricProduct C n :=
  Quotient.mk (permSetoid C n) x

/-- A local trivialization of a complex line bundle over an open set in `C^{(n)}`. -/
structure SymLineBundleTriv {C : Type u} [TopologicalSpace C] {n : ℕ}
    {E : Type u} [TopologicalSpace E] (proj : E → SymmetricProduct C n) where
  baseSet : Set (SymmetricProduct C n)
  isOpen_baseSet : IsOpen baseSet
  toFun : proj ⁻¹' baseSet ≃ₜ baseSet × ℂ
  proj_toFun : ∀ v : proj ⁻¹' baseSet, ((toFun v).1 : SymmetricProduct C n) = proj v.1

/-- A holomorphic line bundle on `C^{(n)}` (whose transition maps lie in the holomorphic
quotient sheaf `O_{C^{(n)}}^×(V) = O_{C^n}^×(q⁻¹(V))^{S_n}`). -/
structure HolomorphicLineBundleOnSym (C : Type u) [TopologicalSpace C] [ChartedSpace ℂ C]
    (n : ℕ) where
  TotalSpace : Type u
  topSpace : TopologicalSpace TotalSpace
  proj : TotalSpace → SymmetricProduct C n
  trivAtlas : Set (@SymLineBundleTriv C _ n TotalSpace topSpace proj)
  covers : ∀ y : SymmetricProduct C n, ∃ t ∈ trivAtlas, y ∈ t.baseSet
  transition : ∀ t₁ ∈ trivAtlas, ∀ t₂ ∈ trivAtlas, SymmetricProduct C n → ℂˣ
  transition_spec : ∀ (t₁) (ht₁ : t₁ ∈ trivAtlas) (t₂) (ht₂ : t₂ ∈ trivAtlas)
      (v : TotalSpace) (hv₁ : proj v ∈ t₁.baseSet) (hv₂ : proj v ∈ t₂.baseSet),
      (t₂.toFun ⟨v, hv₂⟩).2 =
        ((transition t₁ ht₁ t₂ ht₂ (proj v) : ℂˣ) : ℂ) * (t₁.toFun ⟨v, hv₁⟩).2
  transition_holo : ∀ (t₁) (ht₁ : t₁ ∈ trivAtlas) (t₂) (ht₂ : t₂ ∈ trivAtlas),
      IsHolomorphicOnN (fun x => ((transition t₁ ht₁ t₂ ht₂ (symQuotMap x) : ℂˣ) : ℂ))
        (symQuotMap ⁻¹' (t₁.baseSet ∩ t₂.baseSet))

instance instTopHolomorphicLineBundleOnSym {C : Type u} [TopologicalSpace C]
    [ChartedSpace ℂ C] {n : ℕ} (M : HolomorphicLineBundleOnSym C n) :
    TopologicalSpace M.TotalSpace :=
  M.topSpace

/-- Pullback total space `q^* M` on `C^n` of a bundle `M` on `C^{(n)}`. -/
abbrev PullbackTotal {C : Type u} {n : ℕ} {E : Type u} (proj : E → SymmetricProduct C n) :
    Type u :=
  { xv : (Fin n → C) × E // proj xv.2 = symQuotMap xv.1 }

/-- A holomorphic local section `s : W → Ctilde^n` of the product covering `p^n`. -/
def IsHolomorphicLocalSection {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    (p : Ctilde → C) (n : ℕ) (W : Set (Fin n → C))
    (s : (Fin n → C) → (Fin n → Ctilde)) : Prop :=
  ContinuousOn s W ∧
    (∀ x ∈ W, (fun i => p (s x i)) = x) ∧
    (∀ x ∈ W, ∀ i : Fin n, IsHolomorphicAtN (fun y => chartAt ℂ (s x i) (s y i)) x)

/-- The holomorphic line bundle `L_e` on `C^n` descends to `C^{(n)} = C^n / S_n`: there exists
a holomorphic line bundle `M` on `C^{(n)}` whose pullback `q^* M` is holomorphically isomorphic
to `L_e` as a complex line bundle over `C^n`. -/
def DescendsToSymmetricProduct {C Ctilde : Type u}
    [TopologicalSpace C] [ChartedSpace ℂ C]
    [TopologicalSpace Ctilde] [ChartedSpace ℂ Ctilde]
    {p : Ctilde → C} (n : ℕ)
    (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
    (he : IsHolomorphicGroupCocycle p n e) : Prop :=
  ∃ (M : HolomorphicLineBundleOnSym C n)
    (iso : PullbackTotal M.proj ≃ₜ CocycleLineBundle p n e he),
    (∀ u : PullbackTotal M.proj, cocycleBundleProj p n e he (iso u) = u.1.1) ∧
    ∀ (t : SymLineBundleTriv M.proj), t ∈ M.trivAtlas →
      ∀ (W : Set (Fin n → C)) (s : (Fin n → C) → (Fin n → Ctilde)),
        IsOpen W → W ⊆ symQuotMap ⁻¹' t.baseSet →
        IsHolomorphicLocalSection p n W s →
        ∃ φ : (Fin n → C) → ℂˣ,
          IsHolomorphicOnN (fun x => ((φ x : ℂˣ) : ℂ)) W ∧
          ∀ (x : Fin n → C), x ∈ W →
            ∀ (v : M.TotalSpace) (hvx : M.proj v = symQuotMap x) (hv : M.proj v ∈ t.baseSet),
              iso ⟨(x, v), hvx⟩ =
                cocycleBundleMk p n e he (s x) (((φ x : ℂˣ) : ℂ) * (t.toFun ⟨v, hv⟩).2)

theorem main :
    ∀ (C Ctilde : Type u)
      [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ⊤ C]
      [ConnectedSpace C]
      [TopologicalSpace Ctilde] [T2Space Ctilde] [ChartedSpace ℂ Ctilde]
      [IsManifold 𝓘(ℂ, ℂ) ⊤ Ctilde]
      (p : Ctilde → C),
      IsUniversalHolomorphicCover p →
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : (Fin n → DeckTransform p) → (Fin n → Ctilde) → ℂˣ)
          (he : IsHolomorphicGroupCocycle p n e),
          IsSymmetricCocycle p n e →
          DescendsToSymmetricProduct n e he := by
  sorry

end OMA.S_mo_450455

import Mathlib

/-!
# Vector bundles on space of germs

Source: https://mathoverflow.net/questions/295146

Let `X` be the diffeological space of germs at `0` of smooth paths `c : ℝ → ℝ^n`, where two
smooth paths `c₁, c₂` are equivalent if `c₁(t) = c₂(t)` for all `t` in some interval `(-ε, ε)`,
equipped with the quotient diffeology induced from the functional diffeology on `C^∞(ℝ, ℝ^n)`.
Are all (finite-rank) diffeological vector bundles on `X` trivial?
-/

namespace OMA.S_mo_295146

/-- Extending a partially defined map `f : U → Y` by a default value outside `U`, so that
smoothness on an open domain `U ⊆ ℝ^k` can be stated via `ContDiffOn` without auxiliary proofs. -/
noncomputable def extendZero {α β : Type} [Zero β] (U : Set α) (f : U → β) (x : α) : β :=
  open scoped Classical in
  if h : x ∈ U then f ⟨x, h⟩ else 0

/-- Smoothness (`C^∞`) of a map `f : V → U` between open subsets `V ⊆ ℝ^l` and `U ⊆ ℝ^k`. -/
def IsSmoothDomainMap {l k : ℕ} {V : Set (Fin l → ℝ)} {U : Set (Fin k → ℝ)} (f : V → U) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (extendZero V (fun v => (f v).1)) V

/-- A diffeology on a type `X` (Iglesias-Zemmour, Diffeology, 1.5; Christensen-Wu, Smooth
classifying spaces, Section 2): a family of plots `p : U → X` indexed by open subsets `U ⊆ ℝ^k`
satisfying the covering (constant), locality, and smooth-reparametrization axioms. -/
class DiffeologicalSpace (X : Type) where
  IsPlot : ∀ {k : ℕ} (U : Set (Fin k → ℝ)), IsOpen U → (U → X) → Prop
  isPlot_const : ∀ {k : ℕ} (U : Set (Fin k → ℝ)) (hU : IsOpen U) (x : X),
    IsPlot U hU (fun _ => x)
  isPlot_local : ∀ {k : ℕ} (U : Set (Fin k → ℝ)) (hU : IsOpen U) (p : U → X),
    (∀ u : U, ∃ (V : Set (Fin k → ℝ)) (hV : IsOpen V) (hVU : V ⊆ U),
      u.1 ∈ V ∧ IsPlot V hV (fun v => p ⟨v.1, hVU v.2⟩)) →
    IsPlot U hU p
  isPlot_reparam : ∀ {k l : ℕ} {U : Set (Fin k → ℝ)} {V : Set (Fin l → ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (p : U → X) (f : V → U),
    IsPlot U hU p → IsSmoothDomainMap f → IsPlot V hV (p ∘ f)

/-- A map `f : X → Y` between diffeological spaces is diffeologically smooth if it sends every
plot of `X` to a plot of `Y`. -/
def DSmooth {X Y : Type} [DiffeologicalSpace X] [DiffeologicalSpace Y] (f : X → Y) : Prop :=
  ∀ {k : ℕ} (U : Set (Fin k → ℝ)) (hU : IsOpen U) (p : U → X),
    DiffeologicalSpace.IsPlot U hU p → DiffeologicalSpace.IsPlot U hU (f ∘ p)

/-- A diffeomorphism between diffeological spaces: a bijection smooth in both directions. -/
structure DDiffeomorph (X Y : Type) [DiffeologicalSpace X] [DiffeologicalSpace Y]
    extends X ≃ Y where
  smooth_toFun : DSmooth toFun
  smooth_invFun : DSmooth invFun

/-- Standard diffeology on `ℝ^r = Fin r → ℝ`. -/
instance euclideanDiffeology (r : ℕ) : DiffeologicalSpace (Fin r → ℝ) where
  IsPlot U _ p := ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U p) U
  isPlot_const _ _ _ :=
    contDiff_const.contDiffOn.congr (fun _ hu => dif_pos hu)
  isPlot_local U _ p hloc :=
    contDiffOn_of_locally_contDiffOn (fun x hx =>
      let ⟨V, hV, hVU, hxV, hpV⟩ := hloc ⟨x, hx⟩
      ⟨V, hV, hxV,
        (hpV.mono Set.inter_subset_right).congr (fun y hy =>
          have h1 : extendZero U p y = p ⟨y, hVU hy.2⟩ := dif_pos (hVU hy.2)
          have h2 : extendZero V (fun v => p ⟨v.1, hVU v.2⟩) y = p ⟨y, hVU hy.2⟩ := dif_pos hy.2
          h1.trans h2.symm)⟩)
  isPlot_reparam {_ _ U V} _ _ p f hp hf :=
    (hp.comp hf (fun v hv =>
      have he : extendZero V (fun y => (f y).1) v = (f ⟨v, hv⟩).1 := dif_pos hv
      he.symm ▸ (f ⟨v, hv⟩).2)).congr
      (fun v hv =>
        have he : extendZero V (fun y => (f y).1) v = (f ⟨v, hv⟩).1 := dif_pos hv
        have h1 : extendZero V (p ∘ f) v = p (f ⟨v, hv⟩) := dif_pos hv
        have h2 : extendZero U p (extendZero V (fun y => (f y).1) v) = p (f ⟨v, hv⟩) :=
          (dif_pos (he.symm ▸ (f ⟨v, hv⟩).2)).trans (congrArg p (Subtype.ext he))
        h1.trans h2.symm)

/-- Standard diffeology on `ℝ`. -/
instance realDiffeology : DiffeologicalSpace ℝ where
  IsPlot U _ p := ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U p) U
  isPlot_const _ _ _ :=
    contDiff_const.contDiffOn.congr (fun _ hu => dif_pos hu)
  isPlot_local U _ p hloc :=
    contDiffOn_of_locally_contDiffOn (fun x hx =>
      let ⟨V, hV, hVU, hxV, hpV⟩ := hloc ⟨x, hx⟩
      ⟨V, hV, hxV,
        (hpV.mono Set.inter_subset_right).congr (fun y hy =>
          have h1 : extendZero U p y = p ⟨y, hVU hy.2⟩ := dif_pos (hVU hy.2)
          have h2 : extendZero V (fun v => p ⟨v.1, hVU v.2⟩) y = p ⟨y, hVU hy.2⟩ := dif_pos hy.2
          h1.trans h2.symm)⟩)
  isPlot_reparam {_ _ U V} _ _ p f hp hf :=
    (hp.comp hf (fun v hv =>
      have he : extendZero V (fun y => (f y).1) v = (f ⟨v, hv⟩).1 := dif_pos hv
      he.symm ▸ (f ⟨v, hv⟩).2)).congr
      (fun v hv =>
        have he : extendZero V (fun y => (f y).1) v = (f ⟨v, hv⟩).1 := dif_pos hv
        have h1 : extendZero V (p ∘ f) v = p (f ⟨v, hv⟩) := dif_pos hv
        have h2 : extendZero U p (extendZero V (fun y => (f y).1) v) = p (f ⟨v, hv⟩) :=
          (dif_pos (he.symm ▸ (f ⟨v, hv⟩).2)).trans (congrArg p (Subtype.ext he))
        h1.trans h2.symm)

/-- Product diffeology on `X × Y`. -/
instance prodDiffeology (X Y : Type) [DiffeologicalSpace X] [DiffeologicalSpace Y] :
    DiffeologicalSpace (X × Y) where
  IsPlot U hU p :=
    DiffeologicalSpace.IsPlot U hU (Prod.fst ∘ p) ∧
      DiffeologicalSpace.IsPlot U hU (Prod.snd ∘ p)
  isPlot_const U hU x :=
    ⟨DiffeologicalSpace.isPlot_const U hU x.1, DiffeologicalSpace.isPlot_const U hU x.2⟩
  isPlot_local U hU p hloc :=
    ⟨DiffeologicalSpace.isPlot_local U hU (Prod.fst ∘ p)
        (fun u => let ⟨V, hV, hVU, huV, h1, _⟩ := hloc u; ⟨V, hV, hVU, huV, h1⟩),
      DiffeologicalSpace.isPlot_local U hU (Prod.snd ∘ p)
        (fun u => let ⟨V, hV, hVU, huV, _, h2⟩ := hloc u; ⟨V, hV, hVU, huV, h2⟩)⟩
  isPlot_reparam hU hV p f hp hf :=
    ⟨DiffeologicalSpace.isPlot_reparam hU hV (Prod.fst ∘ p) f hp.1 hf,
      DiffeologicalSpace.isPlot_reparam hU hV (Prod.snd ∘ p) f hp.2 hf⟩

/-- Subspace (sub-)diffeology on `{ x : X // P x }`. -/
instance subtypeDiffeology {X : Type} [DiffeologicalSpace X] {P : X → Prop} :
    DiffeologicalSpace { x : X // P x } where
  IsPlot U hU p := DiffeologicalSpace.IsPlot U hU (Subtype.val ∘ p)
  isPlot_const U hU x := DiffeologicalSpace.isPlot_const U hU x.1
  isPlot_local U hU p hloc := DiffeologicalSpace.isPlot_local U hU (Subtype.val ∘ p) hloc
  isPlot_reparam hU hV p f hp hf :=
    DiffeologicalSpace.isPlot_reparam hU hV (Subtype.val ∘ p) f hp hf

/-- Quotient diffeology on `Quotient s` induced from a diffeological space `X`. -/
instance quotientDiffeology {X : Type} [DiffeologicalSpace X] (s : Setoid X) :
    DiffeologicalSpace (Quotient s) where
  IsPlot U _ p :=
    ∀ u : U, ∃ (V : Set _) (hV : IsOpen V) (hVU : V ⊆ U),
      u.1 ∈ V ∧ ∃ q : V → X, DiffeologicalSpace.IsPlot V hV q ∧
        ∀ v : V, Quotient.mk s (q v) = p ⟨v.1, hVU v.2⟩
  isPlot_const U hU x :=
    Quotient.inductionOn x (fun a u =>
      ⟨U, hU, Set.Subset.rfl, u.2, fun _ => a,
        DiffeologicalSpace.isPlot_const U hU a, fun _ => rfl⟩)
  isPlot_local _ _ _ hloc u :=
    let ⟨_, _, hVU, huV, hpV⟩ := hloc u
    let ⟨W, hW, hWV, huW, q, hq, hqeq⟩ := hpV ⟨u.1, huV⟩
    ⟨W, hW, Set.Subset.trans hWV hVU, huW, q, hq, hqeq⟩
  isPlot_reparam {_ _ _ V} _ hV _ f hp hf v :=
    let ⟨W, hW, _, hfvW, q, hq, hqeq⟩ := hp (f v)
    let V' : Set _ := V ∩ extendZero V (fun y => (f y).1) ⁻¹' W
    have hV'open : IsOpen V' := hf.continuousOn.isOpen_inter_preimage hV hW
    have hV'mem : ∀ y : V', (f ⟨y.1, y.2.1⟩).1 ∈ W := fun y =>
      have he : extendZero V (fun z => (f z).1) y.1 = (f ⟨y.1, y.2.1⟩).1 := dif_pos y.2.1
      he ▸ y.2.2
    have hvV' : v.1 ∈ V' :=
      have he : extendZero V (fun z => (f z).1) v.1 = (f v).1 := dif_pos v.2
      ⟨v.2, show extendZero V (fun z => (f z).1) v.1 ∈ W from he.symm ▸ hfvW⟩
    ⟨V', hV'open, fun _ hy => hy.1, hvV',
      fun y => q ⟨(f ⟨y.1, y.2.1⟩).1, hV'mem y⟩,
      DiffeologicalSpace.isPlot_reparam hW hV'open q
        (fun y => ⟨(f ⟨y.1, y.2.1⟩).1, hV'mem y⟩) hq
        ((hf.mono (fun _ hy => hy.1)).congr (fun y hy =>
          have h1 : extendZero V' (fun z => (f ⟨z.1, z.2.1⟩).1) y = (f ⟨y, hy.1⟩).1 := dif_pos hy
          have h2 : extendZero V (fun z => (f z).1) y = (f ⟨y, hy.1⟩).1 := dif_pos hy.1
          h1.trans h2.symm)),
      fun y => hqeq ⟨(f ⟨y.1, y.2.1⟩).1, hV'mem y⟩⟩

/-- The space `C^∞(ℝ, ℝ^n)` of smooth paths `c : ℝ → ℝ^n`. -/
def SmoothPath (n : ℕ) : Type :=
  { c : ℝ → Fin n → ℝ // ContDiff ℝ (⊤ : ℕ∞) c }

/-- Uncurried evaluation of a plot candidate `p : U → C^∞(ℝ, ℝ^n)`, extended by `0` outside `U`. -/
noncomputable def uncurryPath {k n : ℕ} (U : Set (Fin k → ℝ)) (p : U → SmoothPath n)
    (z : (Fin k → ℝ) × ℝ) : Fin n → ℝ :=
  open scoped Classical in
  if h : z.1 ∈ U then (p ⟨z.1, h⟩).1 z.2 else 0

/-- Standard functional diffeology on `C^∞(ℝ, ℝ^n)`: `p : U → C^∞(ℝ, ℝ^n)` is a plot iff
`(u, t) ↦ p(u)(t)` is `C^∞` on `U × ℝ`. -/
instance smoothPathDiffeology (n : ℕ) : DiffeologicalSpace (SmoothPath n) where
  IsPlot U _ p := ContDiffOn ℝ (⊤ : ℕ∞) (uncurryPath U p) (U ×ˢ Set.univ)
  isPlot_const _ _ c :=
    (c.2.comp contDiff_snd).contDiffOn.congr (fun _ hz => dif_pos hz.1)
  isPlot_local U _ p hloc :=
    contDiffOn_of_locally_contDiffOn (fun z hz =>
      let ⟨V, hV, hVU, hzV, hpV⟩ := hloc ⟨z.1, hz.1⟩
      ⟨V ×ˢ Set.univ, hV.prod isOpen_univ, ⟨hzV, trivial⟩,
        (hpV.mono Set.inter_subset_right).congr (fun w hw =>
          have h1 : uncurryPath U p w = (p ⟨w.1, hVU hw.2.1⟩).1 w.2 := dif_pos (hVU hw.2.1)
          have h2 : uncurryPath V (fun v => p ⟨v.1, hVU v.2⟩) w = (p ⟨w.1, hVU hw.2.1⟩).1 w.2 :=
            dif_pos hw.2.1
          h1.trans h2.symm)⟩)
  isPlot_reparam {_ _ U V} _ _ p f hp hf :=
    let g : _ × ℝ → _ × ℝ := fun z => (extendZero V (fun v => (f v).1) z.1, z.2)
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (V ×ˢ Set.univ) :=
      (hf.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).prodMk contDiff_snd.contDiffOn
    (hp.comp hg (fun z hz =>
      have he : extendZero V (fun v => (f v).1) z.1 = (f ⟨z.1, hz.1⟩).1 := dif_pos hz.1
      ⟨show extendZero V (fun v => (f v).1) z.1 ∈ U from he.symm ▸ (f ⟨z.1, hz.1⟩).2,
        trivial⟩)).congr
      (fun z hz =>
        have he : extendZero V (fun v => (f v).1) z.1 = (f ⟨z.1, hz.1⟩).1 := dif_pos hz.1
        have h1 : uncurryPath V (p ∘ f) z = (p (f ⟨z.1, hz.1⟩)).1 z.2 := dif_pos hz.1
        have hmem : extendZero V (fun v => (f v).1) z.1 ∈ U := he.symm ▸ (f ⟨z.1, hz.1⟩).2
        have h2 : uncurryPath U p (g z) = (p (f ⟨z.1, hz.1⟩)).1 z.2 :=
          (dif_pos hmem).trans (congrArg (fun u => (p u).1 z.2) (Subtype.ext he))
        h1.trans h2.symm)

/-- Germ equivalence at `0` on `C^∞(ℝ, ℝ^n)`: two paths `c₁, c₂` are equivalent iff
`c₁(t) = c₂(t)` for all `t ∈ (-ε, ε)` for some `ε > 0`. -/
def pathGermSetoid (n : ℕ) : Setoid (SmoothPath n) where
  r c₁ c₂ := ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, c₁.1 t = c₂.1 t
  iseqv :=
    { refl := fun _ => ⟨1, zero_lt_one, fun _ _ => rfl⟩
      symm := fun ⟨ε, hε, h⟩ => ⟨ε, hε, fun t ht => (h t ht).symm⟩
      trans := fun ⟨ε₁, hε₁, h₁⟩ ⟨ε₂, hε₂, h₂⟩ =>
        ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht =>
          (h₁ t ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
              lt_of_lt_of_le ht.2 (min_le_left _ _)⟩).trans
            (h₂ t ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
              lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)⟩ }

/-- The diffeological space `X` of germs at `0` of smooth paths `c : ℝ → ℝ^n`, carrying the
quotient diffeology induced from `C^∞(ℝ, ℝ^n)`. -/
def PathGermSpace (n : ℕ) : Type :=
  Quotient (pathGermSetoid n)

instance pathGermSpaceDiffeology (n : ℕ) : DiffeologicalSpace (PathGermSpace n) :=
  quotientDiffeology (pathGermSetoid n)

/-- A diffeological vector space `π : E → B` over a diffeological space `B`
(Christensen-Wu, Smooth classifying spaces, Section 7): a smooth map `proj : E → B` with an
`ℝ`-vector space structure on each fiber such that fiberwise addition `E ×_B E → E`, scalar
multiplication `ℝ × E → E`, and the zero section `B → E` are all diffeologically smooth. -/
structure DiffeologicalVectorSpaceOver (B E : Type)
    [DiffeologicalSpace B] [DiffeologicalSpace E] where
  proj : E → B
  add : { q : E × E // proj q.1 = proj q.2 } → E
  smul : ℝ → E → E
  zero : B → E
  smooth_proj : DSmooth proj
  smooth_add : DSmooth add
  smooth_smul : DSmooth (fun q : ℝ × E => smul q.1 q.2)
  smooth_zero : DSmooth zero
  proj_add : ∀ q : { q : E × E // proj q.1 = proj q.2 }, proj (add q) = proj q.1.1
  proj_smul : ∀ (a : ℝ) (e : E), proj (smul a e) = proj e
  proj_zero : ∀ b : B, proj (zero b) = b
  add_assoc : ∀ (e₁ e₂ e₃ : E) (h₁₂ : proj e₁ = proj e₂) (h₂₃ : proj e₂ = proj e₃),
    add ⟨(add ⟨(e₁, e₂), h₁₂⟩, e₃), (proj_add ⟨(e₁, e₂), h₁₂⟩).trans (h₁₂.trans h₂₃)⟩ =
      add ⟨(e₁, add ⟨(e₂, e₃), h₂₃⟩), h₁₂.trans (proj_add ⟨(e₂, e₃), h₂₃⟩).symm⟩
  add_comm : ∀ (e₁ e₂ : E) (h₁₂ : proj e₁ = proj e₂),
    add ⟨(e₁, e₂), h₁₂⟩ = add ⟨(e₂, e₁), h₁₂.symm⟩
  zero_add : ∀ e : E, add ⟨(zero (proj e), e), proj_zero (proj e)⟩ = e
  exists_neg : ∀ e : E, ∃ e' : E, ∃ h : proj e = proj e', add ⟨(e, e'), h⟩ = zero (proj e)
  one_smul : ∀ e : E, smul 1 e = e
  mul_smul : ∀ (a b : ℝ) (e : E), smul (a * b) e = smul a (smul b e)
  smul_add : ∀ (a : ℝ) (q : { q : E × E // proj q.1 = proj q.2 }),
    smul a (add q) =
      add ⟨(smul a q.1.1, smul a q.1.2),
        (proj_smul a q.1.1).trans (q.2.trans (proj_smul a q.1.2).symm)⟩
  add_smul : ∀ (a b : ℝ) (e : E),
    smul (a + b) e =
      add ⟨(smul a e, smul b e), (proj_smul a e).trans (proj_smul b e).symm⟩

/-- Triviality of a diffeological vector space `π : E → B` over `B` of rank `r` (fiber `ℝ^r`):
there exists a fiber-preserving, fiberwise `ℝ`-linear diffeomorphism `E ≃ B × ℝ^r`. -/
def DiffeologicalVectorSpaceOver.IsTrivial {B E : Type}
    [DiffeologicalSpace B] [DiffeologicalSpace E]
    (ξ : DiffeologicalVectorSpaceOver B E) (r : ℕ) : Prop :=
  ∃ h : DDiffeomorph E (B × (Fin r → ℝ)),
    (∀ e : E, (h.toFun e).1 = ξ.proj e) ∧
    (∀ q : { q : E × E // ξ.proj q.1 = ξ.proj q.2 },
      (h.toFun (ξ.add q)).2 = (h.toFun q.1.1).2 + (h.toFun q.1.2).2) ∧
    (∀ (a : ℝ) (e : E), (h.toFun (ξ.smul a e)).2 = a • (h.toFun e).2)

/-- Triviality of the pullback `f*(ξ) → B'` of `ξ` along a map `f : B' → B`, with fiber `ℝ^r`. -/
def DiffeologicalVectorSpaceOver.IsPullbackTrivial {B E B' : Type}
    [DiffeologicalSpace B] [DiffeologicalSpace E] [DiffeologicalSpace B']
    (ξ : DiffeologicalVectorSpaceOver B E) (f : B' → B) (r : ℕ) : Prop :=
  ∃ h : DDiffeomorph { q : B' × E // f q.1 = ξ.proj q.2 } (B' × (Fin r → ℝ)),
    (∀ q : { q : B' × E // f q.1 = ξ.proj q.2 }, (h.toFun q).1 = q.1.1) ∧
    (∀ (b' : B') (e₁ e₂ : E) (h₁ : f b' = ξ.proj e₁) (h₂ : f b' = ξ.proj e₂),
      (h.toFun ⟨(b', ξ.add ⟨(e₁, e₂), h₁.symm.trans h₂⟩),
        h₁.trans (ξ.proj_add ⟨(e₁, e₂), h₁.symm.trans h₂⟩).symm⟩).2 =
        (h.toFun ⟨(b', e₁), h₁⟩).2 + (h.toFun ⟨(b', e₂), h₂⟩).2) ∧
    (∀ (a : ℝ) (b' : B') (e : E) (he : f b' = ξ.proj e),
      (h.toFun ⟨(b', ξ.smul a e), he.trans (ξ.proj_smul a e).symm⟩).2 =
        a • (h.toFun ⟨(b', e), he⟩).2)

/-- A diffeological vector space `ξ : E → B` over `B` is a (rank-`r`) vector bundle if its
pullback along every plot `p : U → B` is locally trivial of fiber `ℝ^r` (Christensen-Wu,
Smooth classifying spaces, Section 7; Iglesias-Zemmour, Diffeology, 8.9). -/
def DiffeologicalVectorSpaceOver.IsVectorBundle {B E : Type}
    [DiffeologicalSpace B] [DiffeologicalSpace E]
    (ξ : DiffeologicalVectorSpaceOver B E) (r : ℕ) : Prop :=
  ∀ {k : ℕ} (U : Set (Fin k → ℝ)) (hU : IsOpen U) (p : U → B),
    DiffeologicalSpace.IsPlot U hU p →
    ∀ u : U, ∃ (W : Set (Fin k → ℝ)) (_ : IsOpen W) (hWU : W ⊆ U),
      u.1 ∈ W ∧ ξ.IsPullbackTrivial (fun w : W => p ⟨w.1, hWU w.2⟩) r

/-- MathOverflow 295146: For every `n ≥ 1`, is every (finite-rank) diffeological vector bundle
on the path-germ space `X = PathGermSpace n` trivial? -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∀ (r : ℕ) (E : Type) [DiffeologicalSpace E]
        (ξ : DiffeologicalVectorSpaceOver (PathGermSpace n) E),
        ξ.IsVectorBundle r → ξ.IsTrivial r := by
  sorry

end OMA.S_mo_295146

import OMAStatements.S_mo_114427
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Constructions
import Mathlib.Order.Heyting.Regular

open OMA.S_mo_114427 TopologicalSpace Set
namespace Work
variable {A B C : ForcingAlgebra}

lemma supMap (f : A.carrier → B.carrier) (hs : ∀ S, f (sSup S) = sSup (f '' S)) (x y : A.carrier) : f (x ⊔ y) = f x ⊔ f y := by
  simpa only [Set.image_insert_eq,Set.image_singleton,sSup_pair] using hs {x,y}

def hom (f : A.carrier → B.carrier) (ht : f ⊤ = ⊤)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hs : ∀ S, f (sSup S) = sSup (f '' S)) : CompleteBoolHom A B := by
  have hb : f ⊥ = ⊥ := by simpa using hs ∅
  refine ⟨f,hb,ht,fun x => ?_,hs⟩
  have hc : IsCompl (f x) (f xᶜ) := by
    rw [isCompl_iff,disjoint_iff_inf_le,codisjoint_iff_le_sup,← hi,← supMap f hs,inf_compl_eq_bot,sup_compl_eq_top,hb,ht]
    exact ⟨le_rfl,le_rfl⟩
  exact hc.compl_eq.symm

lemma ms (f : CompleteBoolHom A B) (x y : A.carrier) : f.toFun (x ⊔ y) = f.toFun x ⊔ f.toFun y := supMap _ f.map_sSup' x y
lemma mi (f : CompleteBoolHom A B) (x y : A.carrier) : f.toFun (x ⊓ y) = f.toFun x ⊓ f.toFun y := by
  have hh : (xᶜ ⊔ yᶜ)ᶜ = x ⊓ y := by simp [compl_sup]
  rw [← hh, f.map_compl', ms, f.map_compl', f.map_compl', compl_sup, compl_compl, compl_compl]

lemma mono (f : CompleteBoolHom A B) : Monotone f.toFun := by
  intro x y h
  exact sup_eq_right.1 (by rw [← ms, sup_eq_right.2 h])

def comp (g : CompleteBoolHom B C) (f : CompleteBoolHom A B) : CompleteBoolHom A C :=
  ⟨g.toFun ∘ f.toFun, by simp [f.map_bot', g.map_bot'], by simp [f.map_top', g.map_top'],
   fun x => by simp [f.map_compl', g.map_compl'], fun S => by simp [f.map_sSup', g.map_sSup', Set.image_image]⟩

def isoHom (e : A.carrier ≃o B.carrier) : CompleteBoolHom A B :=
  hom e e.map_top e.map_inf (fun S => by rw [e.map_sSup, sSup_image])

def iso (e : A.carrier ≃o B.carrier) : CompleteBoolIso A B :=
  ⟨isoHom e, isoHom e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

def asOrd (e : CompleteBoolIso A B) : A.carrier ≃o B.carrier where
  toFun := e.toHom.toFun
  invFun := e.invHom.toFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel_iff' := by
    intro x y
    change e.toHom.toFun x ≤ e.toHom.toFun y ↔ x ≤ y
    refine ⟨fun h => ?_, fun h => mono e.toHom h⟩
    simpa only [e.left_inv] using mono e.invHom h

def cut (a : A.carrier) (ha : a ≠ ⊥) : CompleteBoolHom A (Cone A a ha) := by
  refine hom (fun x => ⟨a ⊓ x, inf_le_left⟩) (Subtype.ext (inf_top_eq _)) (fun x y => Subtype.ext ?_) (fun S => Subtype.ext ?_)
  · change a ⊓ (x ⊓ y) = (a ⊓ x) ⊓ (a ⊓ y)
    ac_nf
  · change a ⊓ sSup S = sSup (Subtype.val '' ((fun x => (⟨a ⊓ x, inf_le_left⟩ : (Cone A a ha).carrier)) '' S))
    rw [Set.image_image, inf_sSup_eq, sSup_image]

def restr (f : CompleteBoolHom A B) (a : A.carrier) (ha : a ≠ ⊥) (h : f.toFun a = ⊤) : CompleteBoolHom (Cone A a ha) B := by
  refine hom (f.toFun ∘ Subtype.val) h (fun x y => mi f x.val y.val) (fun S => ?_)
  change f.toFun (sSup ((fun x : (Cone A a ha).carrier => x.val) '' S)) = _
  rw [f.map_sSup', Set.image_image]
  rfl

def conet (a : A.carrier) (ha : a ≠ ⊥) (b : (Cone A a ha).carrier) (hb : b ≠ ⊥) :
    (Cone (Cone A a ha) b hb).carrier ≃o (Cone A b.val (fun h => hb (Subtype.ext h))).carrier where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.trans b.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def coneTop : (Cone A ⊤ top_ne_bot).carrier ≃o A.carrier where
  toFun := Subtype.val
  invFun x := ⟨x,le_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma support (f : CompleteBoolHom A B) :
    ∃ a, ∃ ha : a ≠ ⊥, (∀ x, f.toFun x = ⊤ → a ≤ x) ∧ ∃ g : CompleteBoolHom (Cone A a ha) B,
      Function.Injective g.toFun ∧ (Function.Surjective f.toFun → Function.Surjective g.toFun) := by
  let K : Set A.carrier := {x | f.toFun x = ⊥}
  let k := sSup K
  have hk : f.toFun k = ⊥ := by
    rw [f.map_sSup']; exact le_antisymm (sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact le_of_eq hx)) bot_le
  have ht : f.toFun kᶜ = ⊤ := by rw [f.map_compl', hk, compl_bot]
  have hn : kᶜ ≠ ⊥ := by intro he; rw [he, f.map_bot'] at ht; exact bot_ne_top ht
  refine ⟨kᶜ, hn, ?_, restr f _ hn ht, ?_, ?_⟩
  · intro x hx
    have h : xᶜ ≤ k := le_sSup (by change f.toFun xᶜ = ⊥; rw [f.map_compl', hx, compl_top])
    simpa using compl_le_compl h
  · intro x y he
    change f.toFun x.val = f.toFun y.val at he
    apply Subtype.ext
    suffices H : ∀ (u v : (Cone A kᶜ hn).carrier), f.toFun u.val = f.toFun v.val → u.val ≤ v.val from
      le_antisymm (H x y he) (H y x he.symm)
    intro u v huv
    have h : u.val ⊓ v.valᶜ ≤ k := le_sSup (by
      change f.toFun (u.val ⊓ v.valᶜ) = ⊥
      rw [mi, f.map_compl', huv, inf_compl_eq_bot])
    exact disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr (le_trans (le_inf h (inf_le_left.trans u.property)) (le_of_eq (inf_compl_eq_bot))))
  · rintro h y
    obtain ⟨x,rfl⟩ := h y
    refine ⟨⟨kᶜ ⊓ x, inf_le_left⟩, ?_⟩
    change f.toFun (kᶜ ⊓ x) = f.toFun x
    rw [mi, ht, top_inf_eq]

lemma liftIso (f : CompleteBoolHom A B) (hi : Function.Injective f.toFun) (hs : Function.Surjective f.toFun) : Nonempty (CompleteBoolIso A B) := by
  classical
  let e := Equiv.ofBijective f.toFun ⟨hi,hs⟩
  refine ⟨iso { e with map_rel_iff' := ?_ }⟩
  intro x y
  change f.toFun x ≤ f.toFun y ↔ x ≤ y
  exact ⟨fun h => sup_eq_right.mp (hi ((ms f x y).trans (sup_eq_right.mpr h))), fun h => mono f h⟩

lemma r4r3 (h : Rel4 A B) : Rel3 A B := by
  obtain ⟨f,hf⟩ := h
  intro a ha
  have hn : f.toFun a ≠ ⊥ := fun e => ha (hf (e.trans f.map_bot'.symm))
  exact ⟨a,ha,le_rfl,f.toFun a,hn,restr (comp (cut _ hn) f) _ ha (Subtype.ext (inf_idem _)),fun x y e => Subtype.ext (hf (by
    have he : f.toFun a ⊓ f.toFun x.val = f.toFun a ⊓ f.toFun y.val := congrArg Subtype.val e
    rwa [inf_eq_right.mpr (mono f x.property),inf_eq_right.mpr (mono f y.property)] at he))⟩

lemma transLocal (k : Bool)
    (h : ∀ a : A.carrier, a ≠ ⊥ → ∃ a', ∃ ha' : a' ≠ ⊥, a' ≤ a ∧ ∃ b, ∃ hb : b ≠ ⊥,
        ∃ f : CompleteBoolHom (Cone A a' ha') (Cone B b hb), Function.Injective f.toFun ∧ (k = true → Function.Surjective f.toFun))
    (h' : ∀ b : B.carrier, b ≠ ⊥ → ∃ b', ∃ hb' : b' ≠ ⊥, b' ≤ b ∧ ∃ c, ∃ hc : c ≠ ⊥,
        ∃ f : CompleteBoolHom (Cone B b' hb') (Cone C c hc), Function.Injective f.toFun ∧ (k = true → Function.Surjective f.toFun)) :
    ∀ a : A.carrier, a ≠ ⊥ → ∃ a', ∃ ha' : a' ≠ ⊥, a' ≤ a ∧ ∃ c, ∃ hc : c ≠ ⊥,
        ∃ f : CompleteBoolHom (Cone A a' ha') (Cone C c hc), Function.Injective f.toFun ∧ (k = true → Function.Surjective f.toFun) := by
  intro a ha
  obtain ⟨a',ha',la,b,hb,f,_,hf⟩ := h a ha
  obtain ⟨b',hb',lb,c,hc,g,ig,hg⟩ := h' b hb
  let bb : (Cone B b hb).carrier := ⟨b',lb⟩
  have hbb : bb ≠ ⊥ := fun e => hb' (congrArg Subtype.val e)
  let p := cut bb hbb
  have sp : Function.Surjective p.toFun := fun x => ⟨x.val, Subtype.ext (inf_eq_right.mpr x.property)⟩
  obtain ⟨aa,haa,_,q,iq,sq⟩ := support (comp p f)
  let ea := conet a' ha' aa haa
  let eb := conet b hb bb hbb
  exact ⟨aa.val,fun e => haa (Subtype.ext e),aa.property.trans la,c,hc,
    comp g (comp (isoHom eb) (comp q (isoHom ea.symm))),
    ig.comp (eb.injective.comp (iq.comp ea.symm.injective)),
    fun hk => (hg hk).comp (eb.surjective.comp ((sq (sp.comp (hf hk))).comp ea.symm.surjective))⟩

lemma from5 (k : Bool) (h : Rel5 A B) (a : A.carrier) (ha : a ≠ ⊥) :
    ∃ a', ∃ ha' : a' ≠ ⊥, a' ≤ a ∧ ∃ b, ∃ hb : b ≠ ⊥,
      ∃ f : CompleteBoolHom (Cone A a' ha') (Cone B b hb), Function.Injective f.toFun ∧ (k = true → Function.Surjective f.toFun) := by
  obtain ⟨a',ha',hsub,b,hb,⟨e⟩⟩ := h a ha
  exact ⟨a',ha',hsub,b,hb,e.toHom,(asOrd e).injective,fun _ => (asOrd e).surjective⟩

lemma r5r3 (h : Rel5 A B) : Rel3 A B := by
  intro a ha
  obtain ⟨a',ha',hsub,b,hb,f,hf,_⟩ := from5 true h a ha
  exact ⟨a',ha',hsub,b,hb,f,hf⟩

lemma tr3 (h : Rel3 A B) (h' : Rel3 B C) : Rel3 A C := by
  have H (U V : ForcingAlgebra) (hu : Rel3 U V) (a : U.carrier) (ha : a ≠ ⊥) :
      ∃ a', ∃ ha' : a' ≠ ⊥, a' ≤ a ∧ ∃ b, ∃ hb : b ≠ ⊥,
        ∃ f : CompleteBoolHom (Cone U a' ha') (Cone V b hb), Function.Injective f.toFun ∧ (false = true → Function.Surjective f.toFun) := by
    obtain ⟨a',ha',hs,b,hb,f,hf⟩ := hu a ha
    exact ⟨a',ha',hs,b,hb,f,hf,fun e => Bool.noConfusion e⟩
  intro a ha
  obtain ⟨a',ha',hs,b,hb,f,hf,_⟩ := transLocal false (H A B h) (H B C h') a ha
  exact ⟨a',ha',hs,b,hb,f,hf⟩

lemma tr5 (h : Rel5 A B) (h' : Rel5 B C) : Rel5 A C := by
  intro a ha
  obtain ⟨a',ha',hs,b,hb,f,hf,sf⟩ := transLocal true (from5 true h) (from5 true h') a ha
  exact ⟨a',ha',hs,b,hb,liftIso f hf (sf rfl)⟩

lemma r2r3 (h : Rel2 A B) : Rel3 A B := by
  intro a ha
  obtain ⟨f,hf⟩ := h a ha
  obtain ⟨a',ha',hs,g,hg,_⟩ := support f
  exact ⟨a',ha',hs a hf,⊤,top_ne_bot,comp (isoHom (coneTop (A := B)).symm) g,coneTop.symm.injective.comp hg⟩

instance regCB {α : Type} [Order.Frame α] : CompleteBooleanAlgebra (Heyting.Regular α) where
  __ := Heyting.Regular.instBooleanAlgebra
  __ := (Heyting.Regular.gi (α := α)).liftCompleteLattice

abbrev RO (X : Type) [TopologicalSpace X] := Heyting.Regular (Opens X)
instance roNontriv (X : Type) [TopologicalSpace X] [Nonempty X] : Nontrivial (RO X) :=
  ⟨⟨⊤, ⊥, fun h => top_ne_bot (congrArg Heyting.Regular.val h : (⊤ : Opens X) = ⊥)⟩⟩
abbrev roAlg (X : Type) [TopologicalSpace X] [Nonempty X] : ForcingAlgebra := ⟨RO X, inferInstance, inferInstance⟩
abbrev vals {X : Type} [TopologicalSpace X] (u : RO X) : Set X := (u.val : Set X)

lemma exists_pt {X : Type} [TopologicalSpace X] (u : RO X) (hu : u ≠ ⊥) : (vals u).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro e
  exact hu (Heyting.Regular.coe_injective (Opens.ext e))

def ofClop {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsClopen s) : RO X := by
  refine ⟨⟨s,hs.2⟩,?_⟩
  apply Opens.ext
  simp only [Opens.coe_compl_eq_interior_compl, Opens.coe_mk]
  rw [hs.1.isOpen_compl.interior_eq, compl_compl, hs.2.interior_eq]

lemma preint {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) (s : Set Y) :
    f ⁻¹' interior s = interior (f ⁻¹' s) := by
  refine subset_antisymm ((isOpen_interior.preimage hc).subset_interior_iff.mpr (preimage_mono interior_subset))
    (fun x hx => (ho _ isOpen_interior).subset_interior_iff.mpr ?_ ⟨x,hx,rfl⟩)
  rintro _ ⟨z,hz,rfl⟩
  exact @interior_subset X _ (f ⁻¹' s) z hz

def pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) (u : RO Y) : RO X := by
  refine ⟨Opens.comap ⟨f,hc⟩ u.val, ?_⟩
  apply Opens.ext
  simp only [Opens.coe_compl_eq_interior_compl, Opens.coe_comap]
  change interior ((interior ((f ⁻¹' vals u)ᶜ))ᶜ) = f ⁻¹' vals u
  rw [← preimage_compl, ← preint hc ho, ← preimage_compl, ← preint hc ho]
  congr 1
  simpa only [Opens.coe_compl_eq_interior_compl] using congrArg (fun V : Opens Y => (V : Set Y)) u.prop.eq

lemma roSup {X : Type} [TopologicalSpace X] (S : Set (RO X)) :
    sSup S = Heyting.Regular.toRegular (sSup (Heyting.Regular.val '' S)) := rfl

lemma pulls {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) (S : Set (RO Y)) :
  pull hc ho (sSup S) = sSup (pull hc ho '' S) := by
  rw [roSup, roSup (pull hc ho '' S)]
  apply Heyting.Regular.coe_injective
  apply Opens.ext
  change (f ⁻¹' ((↑((sSup (Heyting.Regular.val '' S) : Opens Y)ᶜᶜ)) : Set Y)) =
    (↑((sSup (Heyting.Regular.val '' (pull hc ho '' S)) : Opens X)ᶜᶜ) : Set X)
  simp only [Opens.coe_compl_eq_interior_compl, preint hc ho, preimage_compl]
  congr 2
  simp only [Opens.coe_sSup, Set.image_image]
  ext x
  simp [pull]
  rfl

lemma fresh {D : Type} [TopologicalSpace D] (s : Set (ℕ → D)) (hs : IsOpen s) (x : ℕ → D) (hx : x ∈ s) :
    ∃ n, ∀ d, Function.update x n d ∈ s := by
  obtain ⟨I,u,hu,hle⟩ := isOpen_pi_iff.mp hs x hx
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n ∉ I := Infinite.exists_notMem_finset I
  refine ⟨n, fun d => hle ?_⟩
  intro i hi
  change i ∈ I at hi
  have hne : i ≠ n := fun e => hn (e ▸ hi)
  rw [Function.update_of_ne hne]
  exact (hu i hi).2

def Disc (D : Type) := D
instance (D : Type) : TopologicalSpace (Disc D) := ⊥
instance (D : Type) : DiscreteTopology (Disc D) := ⟨rfl⟩
instance (D : Type) [Nonempty D] : Nonempty (Disc D) := ‹Nonempty D›
abbrev X := ℕ → Disc Bool
abbrev D := Disc (Set (Set X))
instance : Nonempty D := ⟨(∅ : Set (Set X))⟩
abbrev Y := X × (ℕ → D)
abbrev Sm := roAlg X
abbrev Big := roAlg Y

lemma atomlessSm (a : Sm.carrier) (ha : a ≠ ⊥) : ∃ b : Sm.carrier, b ≠ ⊥ ∧ b < a := by
  obtain ⟨x,hx⟩ := exists_pt a ha
  obtain ⟨n,hn⟩ := fresh (vals a) a.val.isOpen x hx
  let c : RO X := ofClop (s := (fun y : X => y n) ⁻¹' {(true : Disc Bool)})
      ⟨(isClosed_discrete _).preimage (continuous_apply n),(isOpen_discrete _).preimage (continuous_apply n)⟩
  refine ⟨a ⊓ c, ?_, lt_of_le_not_ge inf_le_left ?_⟩
  · intro h
    have hm : Function.update x n (true : Disc Bool) ∈ vals (a ⊓ c) := ⟨hn _, by
      change Function.update x n (true : Disc Bool) n = (true : Disc Bool)
      exact Function.update_self n (true : Disc Bool) x⟩
    rw [h] at hm
    exact hm
  · intro h
    have hm := h (hn (false : Disc Bool))
    have hb : Function.update x n (false : Disc Bool) n = (true : Disc Bool) := hm.2
    have hbad : (false : Bool) = true := (Function.update_self n (false : Disc Bool) x).symm.trans hb
    cases hbad

lemma bigEmb (b : Big.carrier) (hb : b ≠ ⊥) : ∃ e : D → (Cone Big b hb).carrier, Function.Injective e := by
  obtain ⟨z,hz⟩ := exists_pt b hb
  let U := (fun y : ℕ → D => (z.1,y)) ⁻¹' vals b
  have hU : IsOpen U := b.val.isOpen.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨n,hn⟩ := fresh U hU z.2 hz
  let hcont : Continuous (fun y : Y => y.2 n) := (continuous_apply n).comp continuous_snd
  let c (d : D) : Big.carrier := ofClop (s := (fun y : Y => y.2 n) ⁻¹' {d})
    ⟨(isClosed_discrete _).preimage hcont,(isOpen_discrete _).preimage hcont⟩
  refine ⟨fun d => ⟨b ⊓ c d,inf_le_left⟩, ?_⟩
  intro d e h
  have he : b ⊓ c d = b ⊓ c e := congrArg Subtype.val h
  have hm : (z.1,Function.update z.2 n d) ∈ vals (b ⊓ c d) := ⟨hn d, by change Function.update z.2 n d n = d; simp⟩
  rw [he] at hm
  have heq : Function.update z.2 n d n = e := hm.2
  simpa using heq

def smBig : CompleteBoolHom Sm Big := by
  refine hom (pull continuous_fst isOpenMap_fst) ?_ (fun x y => ?_) (pulls continuous_fst isOpenMap_fst)
  · apply Heyting.Regular.coe_injective; apply Opens.ext; rfl
  · apply Heyting.Regular.coe_injective; apply Opens.ext; rfl

lemma smBigInj : Function.Injective smBig.toFun := by
  intro u v h
  apply Heyting.Regular.coe_injective; apply Opens.ext
  funext x
  exact congrFun (congrArg vals h) (x,fun _ => (∅ : Set (Set X)))

abbrev Pr (A B : ForcingAlgebra) : ForcingAlgebra := ⟨A.carrier × B.carrier, inferInstance, inferInstance⟩
abbrev Seq (A : ForcingAlgebra) : ForcingAlgebra := ⟨ℕ → A.carrier, inferInstance, inferInstance⟩
abbrev Two : ForcingAlgebra := ⟨Set PUnit,inferInstance,inferInstance⟩

lemma twoCases (x : Two.carrier) : x = ⊥ ∨ x = ⊤ := by
  change x = ∅ ∨ x = Set.univ
  by_cases h : PUnit.unit ∈ x
  · right; ext ⟨⟩; simp [h]
  · left; ext ⟨⟩; simp [h]

def boolH : CompleteBoolHom Two A := by
  let f : Two.carrier → A.carrier := fun x => sSup ((fun _ : PUnit => (⊤ : A.carrier)) '' x)
  have hb : f ⊥ = ⊥ := by simp [f]
  have ht : f ⊤ = ⊤ := top_le_iff.mp (le_sSup ⟨PUnit.unit, trivial, rfl⟩)
  refine ⟨f,hb,ht,fun x => ?_,fun S => ?_⟩
  · rcases twoCases x with rfl | rfl
    · rw [compl_bot,hb,ht,compl_bot]
    · rw [compl_top,hb,ht,compl_top]
  · by_cases h : ⊤ ∈ S
    · rw [top_le_iff.mp (le_sSup h),ht]
      have hm : (⊤ : A.carrier) ∈ f '' S := ⟨⊤,h,ht⟩
      exact (top_le_iff.mp (le_sSup hm)).symm
    · have H : ∀ x ∈ S, x = ⊥ := fun x hx => (twoCases x).resolve_right (fun e => h (e ▸ hx))
      rw [le_bot_iff.mp (sSup_le (fun x hx => le_of_eq (H x hx))),hb]
      exact le_antisymm bot_le (sSup_le (by rintro _ ⟨x,hx,rfl⟩; rw [H x hx,hb]))

def fstH : CompleteBoolHom (Pr A B) A := ⟨Prod.fst,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
def sndH : CompleteBoolHom (Pr A B) B := ⟨Prod.snd,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
def pairH (f : CompleteBoolHom C A) (g : CompleteBoolHom C B) : CompleteBoolHom C (Pr A B) := by
  refine ⟨fun x => (f.toFun x,g.toFun x), Prod.ext f.map_bot' g.map_bot', Prod.ext f.map_top' g.map_top',
    fun x => Prod.ext (f.map_compl' x) (g.map_compl' x), fun S => Prod.ext ?_ ?_⟩
  · change f.toFun (sSup S) = sSup (Prod.fst '' ((fun x => (f.toFun x,g.toFun x)) '' S))
    rw [f.map_sSup', Set.image_image]
  · change g.toFun (sSup S) = sSup (Prod.snd '' ((fun x => (f.toFun x,g.toFun x)) '' S))
    rw [g.map_sSup', Set.image_image]

lemma piSup (n : ℕ) (S : Set (Seq A).carrier) : sSup S n = sSup ((fun x => x n) '' S) := by
  refine le_antisymm ?_ (sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact (le_sSup hx) n))
  let v := sSup ((fun x : (Seq A).carrier => x n) '' S)
  let g : (Seq A).carrier := fun i => if i = n then v else sSup S i
  have hg : sSup S ≤ g := by
    apply sSup_le
    intro x hx i
    change x i ≤ if i = n then v else sSup S i
    split
    next h => subst i; exact le_sSup (mem_image_of_mem _ hx)
    next => exact (le_sSup hx) i
  simpa only [g,if_pos rfl] using hg n

def evalH (n : ℕ) : CompleteBoolHom (Seq A) A := ⟨fun x => x n,rfl,rfl,fun _ => rfl, piSup n⟩
def seqH (f : ℕ → CompleteBoolHom C A) : CompleteBoolHom C (Seq A) := by
  refine ⟨fun x n => (f n).toFun x, funext (fun n => (f n).map_bot'), funext (fun n => (f n).map_top'),
    fun x => funext (fun n => (f n).map_compl' x), fun S => funext ?_⟩
  intro n
  change (f n).toFun (sSup S) = sSup ((fun x n => (f n).toFun x) '' S) n
  rw [piSup, (f n).map_sSup', Set.image_image]

def leftC (a : A.carrier) (ha : a ≠ ⊥) :
    (Cone (Pr A B) (a,⊥) (fun h => ha (congrArg Prod.fst h))).carrier ≃o (Cone A a ha).carrier where
  toFun x := ⟨x.val.1,x.property.1⟩
  invFun x := ⟨(x.val,⊥),x.property,le_rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (le_bot_iff.mp x.property.2).symm)
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change x.val.1 ≤ y.val.1 ↔ x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2
    exact ⟨fun h => ⟨h,x.property.2.trans bot_le⟩, And.left⟩

def rightC (b : B.carrier) (hb : b ≠ ⊥) :
    (Cone (Pr A B) (⊥,b) (fun h => hb (congrArg Prod.snd h))).carrier ≃o (Cone B b hb).carrier where
  toFun x := ⟨x.val.2,x.property.2⟩
  invFun x := ⟨(⊥,x.val),le_rfl,x.property⟩
  left_inv x := Subtype.ext (Prod.ext (le_bot_iff.mp x.property.1).symm rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change x.val.2 ≤ y.val.2 ↔ x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2
    exact ⟨fun h => ⟨x.property.1.trans bot_le,h⟩, And.right⟩

lemma pairToTwo : Rel2 (Pr Two Two) Two := by
  rintro ⟨a,b⟩ h
  rcases twoCases a with rfl | rfl
  · rcases twoCases b with rfl | rfl
    · exact (h rfl).elim
    · exact ⟨sndH,rfl⟩
  · exact ⟨fstH,rfl⟩

lemma pairNotFour : ¬ Rel4 (Pr Two Two) Two := by
  rintro ⟨f,hf⟩
  rcases twoCases (f.toFun (⊤,⊥)) with e | e
  · exact top_ne_bot (congrArg Prod.fst (hf (e.trans f.map_bot'.symm)))
  · exact bot_ne_top (congrArg Prod.snd (hf (e.trans f.map_top'.symm)))

lemma noEmb (a : Sm.carrier) (ha : a ≠ ⊥) (f : CompleteBoolHom (Cone Sm a ha) Two) : ¬ Function.Injective f.toFun := by
  intro hf
  obtain ⟨b,hb,hl⟩ := atomlessSm a ha
  let x : (Cone Sm a ha).carrier := ⟨b,hl.le⟩
  rcases twoCases (f.toFun x) with h | h
  · exact hb (congrArg Subtype.val (hf (h.trans f.map_bot'.symm)))
  · exact hl.ne (congrArg Subtype.val (hf (h.trans f.map_top'.symm)))

lemma noHomCone (a : Sm.carrier) (ha : a ≠ ⊥) (f : CompleteBoolHom (Cone Sm a ha) Two) : False := by
  obtain ⟨b,hb,_,g,hg,_⟩ := support f
  let e := conet a ha b hb
  exact noEmb b.val (fun h => hb (Subtype.ext h)) (comp g (isoHom e.symm)) (hg.comp e.symm.injective)

abbrev Mix := Pr Two Sm
abbrev Pex := Pr Two (Seq Big)
abbrev Qex := Pr Mix (Seq Big)

lemma mutualFour : Rel4 Pex Qex ∧ Rel4 Qex Pex := by
  constructor
  · let f : CompleteBoolHom Pex Qex := pairH (pairH fstH (comp boolH fstH)) sndH
    exact ⟨f, fun x y h => Prod.ext (congrArg (fun z : Qex.carrier => z.1.1) h) (congrArg (fun z : Qex.carrier => z.2) h)⟩
  · let g : ℕ → CompleteBoolHom Qex Big := fun n => match n with
      | 0 => comp smBig (comp sndH fstH)
      | n+1 => comp (evalH n) sndH
    let f : CompleteBoolHom Qex Pex := pairH (comp fstH fstH) (seqH g)
    refine ⟨f, fun x y h => Prod.ext (Prod.ext ?_ ?_) (funext fun n => ?_)⟩
    · exact congrArg (fun z : Pex.carrier => z.1) h
    · exact smBigInj (congrArg (fun z : Pex.carrier => z.2 0) h)
    · exact congrArg (fun z : Pex.carrier => z.2 (n+1)) h

lemma noSmallIso (a : Sm.carrier) (ha : a ≠ ⊥) (p : Pex.carrier) (hp : p ≠ ⊥)
    (e : CompleteBoolIso (Cone Sm a ha) (Cone Pex p hp)) : False := by
  rcases p with ⟨t,u⟩
  classical
  by_cases h : ∃ i, u i ≠ ⊥
  · obtain ⟨i,hi⟩ := h
    obtain ⟨g,hg⟩ := bigEmb (u i) hi
    let j : (Cone Big (u i) hi).carrier → (Cone Pex (t,u) hp).carrier := fun z =>
      ⟨(⊥,fun n => if i = n then z.val else ⊥),bot_le,fun n => by
        change (if i = n then z.val else ⊥) ≤ u n
        split
        next he => subst n; exact z.property
        next => exact bot_le⟩
    have hj : Function.Injective j := by
      intro x y he
      apply Subtype.ext
      simpa [j] using congrArg (fun z : (Cone Pex (t,u) hp).carrier => z.val.2 i) he
    have hv : Function.Injective (fun x : (Cone Sm a ha).carrier => vals x.val) := fun x y he =>
      Subtype.ext (Heyting.Regular.coe_injective (Opens.ext he))
    exact Function.cantor_injective (fun d => vals (e.invHom.toFun (j (g d))).val)
      (hv.comp ((asOrd e).symm.injective.comp (hj.comp hg)))
  · have hu : u = ⊥ := funext (fun i => not_not.mp (fun hi => h ⟨i,hi⟩))
    subst u
    have ht : t = ⊤ := (twoCases t).resolve_left (fun hh => hp (Prod.ext hh rfl))
    subst t
    exact noHomCone a ha (comp (isoHom ((leftC (A := Two) (B := Seq Big) ⊤ top_ne_bot).trans coneTop)) e.toHom)

lemma qNot5 : ¬ Rel5 Qex Pex := by
  intro h
  obtain ⟨q,hq,hle,p,hp,⟨e⟩⟩ := h ((⊥,⊤),⊥) (fun he => top_ne_bot (congrArg (fun z : Qex.carrier => z.1.2) he))
  rcases q with ⟨⟨t,a⟩,u⟩
  have ht : t = ⊥ := le_bot_iff.mp hle.1.1
  have hu : u = ⊥ := le_bot_iff.mp hle.2
  subst t; subst u
  have ha : a ≠ ⊥ := fun he => hq (by rw [he]; rfl)
  let E := (leftC (A := Mix) (B := Seq Big) (⊥,a) (fun he => ha (congrArg Prod.snd he))).trans (rightC (A := Two) a ha)
  exact noSmallIso a ha p hp (iso (E.symm.trans (asOrd e)))

lemma boolHinj : Function.Injective (boolH (A := A)).toFun := by
  intro x y h
  let f := boolH (A := A)
  change f.toFun x = f.toFun y at h
  rcases twoCases x with rfl | rfl <;> rcases twoCases y with rfl | rfl
  · rfl
  · exact (bot_ne_top (f.map_bot'.symm.trans (h.trans f.map_top'))).elim
  · exact (top_ne_bot (f.map_top'.symm.trans (h.trans f.map_bot'))).elim
  · rfl

lemma twoSm4 : Rel4 Two Sm := ⟨boolH,boolHinj⟩
lemma twoSm2 : Rel2 Two Sm := fun q h => ⟨boolH, ((twoCases q).resolve_left h) ▸ boolH.map_top'⟩

lemma twoSmNot5 : ¬ Rel5 Two Sm := by
  intro h
  obtain ⟨q,hq,_,p,hp,⟨e⟩⟩ := h ⊤ top_ne_bot
  have hh : q = ⊤ := (twoCases q).resolve_left hq
  subst q
  exact noHomCone p hp (comp (isoHom coneTop) e.invHom)

lemma smTwoNot5 : ¬ Rel5 Sm Two := by
  intro h
  obtain ⟨q,hq,_,p,hp,⟨e⟩⟩ := h ⊤ top_ne_bot
  have hh : p = ⊤ := (twoCases p).resolve_left hp
  subst p
  exact noHomCone q hq (comp (isoHom coneTop) e.toHom)

lemma mixNot2 : ¬ Rel2 Mix Mix := by
  intro h
  have ha : ((⊥,⊤) : Mix.carrier) ≠ ⊥ := fun e => top_ne_bot (congrArg Prod.snd e)
  obtain ⟨f,hf⟩ := h (⊥,⊤) ha
  have hf' : (comp (fstH (A := Two) (B := Sm)) f).toFun (⊥,⊤) = ⊤ := congrArg Prod.fst hf
  let g := restr (comp (fstH (A := Two) (B := Sm)) f) (⊥,⊤) ha hf'
  exact noHomCone ⊤ top_ne_bot (comp g (isoHom (rightC (A := Two) (B := Sm) ⊤ top_ne_bot).symm))

lemma mixTwoNot3 : ¬ Rel3 Mix Two := by
  intro h
  obtain ⟨⟨t,a⟩,hq,hle,p,hp,f,hf⟩ := h (⊥,⊤) (fun he => top_ne_bot (congrArg Prod.snd he))
  have ht : t = ⊥ := le_bot_iff.mp hle.1
  have hh : p = ⊤ := (twoCases p).resolve_left hp
  subst t; subst p
  have ha : a ≠ ⊥ := fun he => hq (by rw [he]; rfl)
  exact noHomCone a ha (comp (isoHom coneTop) (comp f (isoHom (rightC (A := Two) a ha).symm)))

lemma smMix5 : Rel5 Sm Mix := by
  intro a ha
  exact ⟨a,ha,le_rfl,(⊥,a),fun h => ha (congrArg Prod.snd h),⟨iso (rightC (A := Two) a ha).symm⟩⟩

lemma smMixNot1 : ¬ Rel1 Sm Mix := by
  rintro ⟨f⟩
  exact noHomCone ⊤ top_ne_bot (comp (comp fstH f) (isoHom coneTop))

lemma r4r1 (h : Rel4 A B) : Rel1 A B := by obtain ⟨f,_⟩ := h; exact ⟨f⟩
lemma r2r1 (h : Rel2 A B) : Rel1 A B := by obtain ⟨f,_⟩ := h ⊤ top_ne_bot; exact ⟨f⟩
lemma rr4 (A : ForcingAlgebra) : Rel4 A A := ⟨isoHom (OrderIso.refl _),fun _ _ h => h⟩

end Work
open Work

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_114427.main := by
  refine ⟨⟨fun A => r4r1 (rr4 A), ?_⟩, ⟨fun A => r4r3 (rr4 A), fun _ _ _ => tr3⟩,
    ⟨rr4, ?_⟩, ⟨?_, fun _ _ _ => tr5⟩,
    ⟨?_, fun h => mixNot2 (h Mix), ?_⟩,
    ⟨fun _ _ h g => ⟨h,g⟩, ?_, ?_, ?_, ⟨Two,Sm,twoSm4,twoSmNot5,smTwoNot5⟩⟩,
    ⟨fun _ _ => r5r3,fun _ _ => r4r1,fun _ _ => r4r3,fun _ _ => r2r1,fun _ _ => r2r3⟩, ?_⟩
  · rintro A B C ⟨f⟩ ⟨g⟩; exact ⟨comp g f⟩
  · rintro A B C ⟨f,hf⟩ ⟨g,hg⟩; exact ⟨comp g f,hg.comp hf⟩
  · intro A a ha
    exact ⟨a,ha,le_rfl,a,ha,⟨iso (OrderIso.refl _)⟩⟩
  · intro A B C h h' a ha
    obtain ⟨f,hf⟩ := h a ha
    obtain ⟨g⟩ := r2r1 h'
    exact ⟨comp g f, by change g.toFun (f.toFun a) = ⊤; rw [hf,g.map_top']⟩
  · intro A h a ha
    obtain ⟨e⟩ := h a ha
    have ht : (cut a ha).toFun a = (⊤ : (Cone A a ha).carrier) := Subtype.ext (inf_idem a)
    exact ⟨comp e.toHom (cut a ha),by change e.toHom.toFun ((cut a ha).toFun a) = ⊤; rw [ht,e.toHom.map_top']⟩
  · exact fun h => qNot5 (h Qex Pex (r4r1 mutualFour.2) (r4r1 mutualFour.1)).1
  · exact fun h => qNot5 (h Qex Pex (r4r3 mutualFour.2) (r4r3 mutualFour.1)).1
  · exact fun h => qNot5 (h Qex Pex mutualFour.2 mutualFour.1).1
  · have hm : Rel1 Mix Two := ⟨fstH⟩
    have hs := r5r3 smMix5
    refine ⟨fun h => mixNot2 (h Mix Mix (r4r1 (rr4 Mix))),fun h => mixTwoNot3 (h Mix Two hm),
      fun h => mixTwoNot3 (r4r3 (h Mix Two hm)),fun h => mixTwoNot3 (r5r3 (h Mix Two hm)),
      fun h => pairNotFour (h (Pr Two Two) Two pairToTwo),fun h => twoSmNot5 (h Two Sm twoSm2),
      fun h => smMixNot1 (h Sm Mix hs),fun h => smMixNot1 (r2r1 (h Sm Mix hs)),
      fun h => smMixNot1 (r4r1 (h Sm Mix hs)),fun h => twoSmNot5 (h Two Sm (r4r3 twoSm4)),
      fun h => mixNot2 (h Mix Mix (rr4 Mix)),fun h => twoSmNot5 (h Two Sm twoSm4),
      fun h => smMixNot1 (h Sm Mix smMix5),fun h => smMixNot1 (r2r1 (h Sm Mix smMix5)),
      fun h => smMixNot1 (r4r1 (h Sm Mix smMix5))⟩
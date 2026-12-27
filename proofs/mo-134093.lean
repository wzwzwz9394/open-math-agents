import OMAStatements.S_mo_134093
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Basic

open OMA.S_mo_134093

namespace AtomicExample

abbrev Label := Set (ℕ → ℕ)

-- Each stage carries finite partitions of increasing allowed arity.
-- The partitions eventually separate all vertices.
structure Stage where
  size : ℕ
  tag : Fin size → Label
  color : (n : ℕ) → Fin size → Fin (n+1)
  stable : ∃ N, ∀ n ≥ N, ∀ a, (color n a).val = a.val

structure Emb (A B : Stage) where
  fn : Fin A.size ↪ Fin B.size
  tags : ∀ a, B.tag (fn a) = A.tag a
  colors : ∀ n a b, B.color n (fn a) = B.color n (fn b) ↔ A.color n a = A.color n b

lemma Emb.extFn {A B : Stage} {f g : Emb A B} (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f; cases g
  congr
  exact Function.Embedding.ext h

abbrev site : SmallCat where
  Ob := Stage
  Hom A B := Emb B A
  id _A := ⟨Function.Embedding.refl _, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
  comp g f := ⟨g.fn.trans f.fn, fun a => (f.tags _).trans (g.tags a),
    fun n a b => (f.colors n _ _).trans (g.colors n a b)⟩
  id_comp _ := Emb.extFn fun _ => rfl
  comp_id _ := Emb.extFn fun _ => rfl
  comp_assoc _ _ _ := Emb.extFn fun _ => rfl

lemma align {U V : Type} [Finite U] [Nonempty V] (a b : U → V)
    (h : ∀ u v, a u = a v ↔ b u = b v) :
    ∃ σ : Equiv.Perm V, ∀ u, σ (b u) = a u := by
  classical
  let k : V → V := Function.extend b a (fun _ => Classical.choice ‹Nonempty V›)
  have hk : ∀ u, k (b u) = a u :=
    (show Function.FactorsThrough a b from fun {u v} hv => (h u v).mpr hv).extend_apply _
  have hi : Function.Injective (fun u : Set.range b => k u.val) := by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ hv
    apply Subtype.ext
    exact (h u v).mp ((hk u).symm.trans (hv.trans (hk v)))
  letI : Finite (Set.range b) := Finite.of_surjective (fun u => (⟨b u, u, rfl⟩ : Set.range b)) (by
    rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩)
  obtain ⟨σ, H⟩ := Equiv.Perm.exists_extending_pair (fun u : Set.range b => u.val)
    (fun u : Set.range b => k u.val) Subtype.val_injective hi
  exact ⟨σ, fun u => (H ⟨b u, u, rfl⟩).trans (hk u)⟩

lemma merge {X Y Z : Type} [Fintype Y] [Fintype Z] (f : X ↪ Y) (g : X ↪ Z) :
    ∃ (m : ℕ) (i : Y ↪ Fin m) (j : Z ↪ Fin m), (∀ x, i (f x) = j (g x)) ∧
      ∀ (T : Type) (a : Y → T) (b : Z → T), (∀ x, a (f x) = b (g x)) →
        ∃ c : Fin m → T, (∀ y, c (i y) = a y) ∧ (∀ z, c (j z) = b z) := by
  classical
  let D := {z : Z // z ∉ Set.range g}
  let e := Fintype.equivFin (Y ⊕ D)
  let r : Z → Y ⊕ D := fun z => if h : z ∈ Set.range g then
    Sum.inl (f (Classical.choose h)) else Sum.inr ⟨z, h⟩
  have hr (x : X) : r (g x) = Sum.inl (f x) := by
    have h : g x ∈ Set.range g := ⟨x, rfl⟩
    rw [show r (g x) = Sum.inl (f (Classical.choose h)) from dif_pos h]
    congr 2
    exact g.injective (Classical.choose_spec h)
  have hr' (z : Z) (h : z ∉ Set.range g) : r z = Sum.inr (⟨z, h⟩ : D) := dif_neg h
  have ri : Function.Injective r := by
    intro u v hh
    by_cases hu : u ∈ Set.range g <;> by_cases hv : v ∈ Set.range g
    · obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      rw [hr, hr] at hh
      exact congrArg g (f.injective (Sum.inl.inj hh))
    · obtain ⟨x, rfl⟩ := hu
      rw [hr, hr' _ hv] at hh
      cases hh
    · obtain ⟨y, rfl⟩ := hv
      rw [hr' _ hu, hr] at hh
      cases hh
    · rw [hr' _ hu, hr' _ hv] at hh
      exact congrArg Subtype.val (Sum.inr.inj hh)
  refine ⟨_, ⟨fun y => e (Sum.inl y), e.injective.comp Sum.inl_injective⟩,
    ⟨fun z => e (r z), e.injective.comp ri⟩, fun x => congrArg e (hr x).symm, ?_⟩
  intro T a b hab
  refine ⟨fun w => Sum.elim a (fun z : D => b z.val) (e.symm w), ?_, ?_⟩
  · intro y
    change Sum.elim a _ (e.symm (e (Sum.inl y))) = a y
    rw [e.symm_apply_apply]
    rfl
  · intro z
    change Sum.elim a _ (e.symm (e (r z))) = b z
    rw [e.symm_apply_apply]
    by_cases hz : z ∈ Set.range g
    · obtain ⟨x, rfl⟩ := hz
      rw [hr]
      exact hab x
    · rw [hr' _ hz]
      rfl

lemma amalgam {X Y Z : Stage} (f : Emb X Y) (g : Emb X Z) :
    ∃ (W : Stage) (i : Emb Y W) (j : Emb Z W), ∀ x, i.fn (f.fn x) = j.fn (g.fn x) := by
  classical
  obtain ⟨m, i, j, hij, glue⟩ := merge f.fn g.fn
  obtain ⟨tag, ti, tj⟩ := glue Label Y.tag Z.tag (fun x => (f.tags x).trans (g.tags x).symm)
  have H (n : ℕ) : ∃ c : Fin m → Fin (n+1),
      (∀ a b, c (i a) = c (i b) ↔ Y.color n a = Y.color n b) ∧
      (∀ a b, c (j a) = c (j b) ↔ Z.color n a = Z.color n b) := by
    obtain ⟨σ, hσ⟩ := align (fun x => Y.color n (f.fn x)) (fun x => Z.color n (g.fn x))
      (fun x y => (f.colors n x y).trans (g.colors n x y).symm)
    obtain ⟨c, ci, cj⟩ := glue _ (Y.color n) (fun a => σ (Z.color n a)) (fun x => (hσ x).symm)
    exact ⟨c, fun a b => by rw [ci, ci], fun a b => by rw [cj, cj]; exact σ.injective.eq_iff⟩
  choose c ci cj using H
  obtain ⟨ky, hy⟩ := Y.stable
  obtain ⟨kz, hz⟩ := Z.stable
  let N := m + ky + kz
  let col (n : ℕ) (a : Fin m) : Fin (n+1) :=
    if h : N ≤ n then ⟨a.val, by have := a.isLt; dsimp [N] at h; omega⟩ else c n a
  have hc (n : ℕ) (hn : N ≤ n) (a b : Fin m) : col n a = col n b ↔ a = b := by
    simp only [col, dif_pos hn, Fin.ext_iff]
  have ht (A : Stage) (k : ℕ) (hA : ∀ n ≥ k, ∀ a, (A.color n a).val = a.val)
      (hk : k ≤ N) (l : Fin A.size ↪ Fin m)
      (hl : ∀ n a b, c n (l a) = c n (l b) ↔ A.color n a = A.color n b)
      (n : ℕ) (a b : Fin A.size) : col n (l a) = col n (l b) ↔ A.color n a = A.color n b := by
    by_cases h : N ≤ n
    · rw [hc n h, l.injective.eq_iff, Fin.ext_iff (a := A.color n a), hA n (hk.trans h), hA n (hk.trans h)]
      exact Fin.ext_iff
    · simpa only [col, dif_neg h] using hl n a b
  refine ⟨⟨m, tag, col, ⟨N, fun n hn a => ?_⟩⟩,
    ⟨i, ti, ht Y ky hy (by dsimp [N]; omega) i ci⟩,
    ⟨j, tj, ht Z kz hz (by dsimp [N]; omega) j cj⟩, hij⟩
  simp [col, hn]

abbrev standard (m : ℕ) (tag : Fin m → Label) : Stage :=
  ⟨m, tag, fun n a => ⟨a.val % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    ⟨m, fun n hn a => Nat.mod_eq_of_lt (by have := a.isLt; omega)⟩⟩

abbrev blank : Stage := standard 0 Fin.elim0
abbrev single (l : Label) : Stage := standard 1 (fun _ => l)
abbrev basis (n : ℕ) : Stage := standard (n+1) (fun _ => ∅)

def toBlank (A : site.Ob) : site.Hom A blank :=
  ⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a, fun _ a _ => Fin.elim0 a⟩

lemma connected : IsConnectedCat site := by
  refine ⟨⟨blank⟩, fun X Y => ?_⟩
  obtain ⟨W, i, j, _⟩ := amalgam (toBlank X) (toBlank Y)
  exact ⟨W, ⟨i⟩, ⟨j⟩⟩

lemma ore : IsRightOre site := by
  intro X Y Z f g
  obtain ⟨W, i, j, h⟩ := amalgam f g
  exact ⟨W, i, j, Emb.extFn h⟩

lemma distinct : ∃ x y : site.Ob, x ≠ y :=
  ⟨blank, single ∅, fun h => Nat.zero_ne_one (congrArg Stage.size h)⟩

lemma siteInhabited (P : AtomicPoint site) (A : site.Ob) : Nonempty (P.obj A) := by
  obtain ⟨B, ⟨b⟩⟩ := P.nonempty
  obtain ⟨a, _⟩ := P.continuous (toBlank A) (P.map (toBlank B) b)
  exact ⟨a⟩

lemma commonPair (P : AtomicPoint site) {A B W V : site.Ob}
    (x : P.obj A) (y : P.obj B) (w : P.obj W) (v : P.obj V)
    (f : site.Hom W A) (g : site.Hom W B) (f' : site.Hom V A) (g' : site.Hom V B)
    (hf : P.map f w = x) (hg : P.map g w = y)
    (hf' : P.map f' v = x) (hg' : P.map g' v = y) :
    ∃ (U : site.Ob) (i : site.Hom U W) (j : site.Hom U V),
      site.comp f i = site.comp f' j ∧ site.comp g i = site.comp g' j := by
  obtain ⟨R, i, j, r, hi, hj⟩ := P.cofiltered w v
  have h₁ : P.map (site.comp f i) r = P.map (site.comp f' j) r := by
    simp only [P.map_comp, hi, hj, hf, hf']
  obtain ⟨S, k, s, hk, hs⟩ := P.equalizer _ _ r h₁
  have h₂ : P.map (site.comp (site.comp g i) k) s = P.map (site.comp (site.comp g' j) k) s := by
    calc
      _ = P.map (site.comp g i) r :=
        (P.map_comp (site.comp g i) k s).trans (congrArg (P.map (site.comp g i)) hs)
      _ = y := (P.map_comp g i r).trans ((congrArg (P.map g) hi).trans hg)
      _ = P.map (site.comp g' j) r := ((P.map_comp g' j r).trans ((congrArg (P.map g') hj).trans hg')).symm
      _ = _ := ((P.map_comp (site.comp g' j) k s).trans (congrArg (P.map (site.comp g' j)) hs)).symm
  obtain ⟨U, l, u, hl, _⟩ := P.equalizer _ _ s h₂
  refine ⟨U, site.comp i (site.comp k l), site.comp j (site.comp k l), ?_, ?_⟩
  · have hkl := congrArg (fun t : site.Hom S A => site.comp t l) hk
    apply Emb.extFn
    intro a
    have ha := congrArg (fun t : site.Hom U A => Emb.fn t a) hkl
    exact ha
  · apply Emb.extFn
    intro b
    have hb := congrArg (fun t : site.Hom U B => Emb.fn t b) hl
    exact hb

def Same (P : AtomicPoint site) (n : ℕ) {A B : site.Ob}
    (x : P.obj A) (y : P.obj B) (a : Fin A.size) (b : Fin B.size) : Prop :=
  ∃ (W : site.Ob) (f : site.Hom W A) (g : site.Hom W B) (w : P.obj W),
    P.map f w = x ∧ P.map g w = y ∧ W.color n (Emb.fn f a) = W.color n (Emb.fn g b)

lemma sameColor (P : AtomicPoint site) (n : ℕ) {A B W : site.Ob}
    {x : P.obj A} {y : P.obj B} (a : Fin A.size) (b : Fin B.size)
    (w : P.obj W) (f : site.Hom W A) (g : site.Hom W B)
    (hf : P.map f w = x) (hg : P.map g w = y) :
    Same P n x y a b ↔ W.color n (Emb.fn f a) = W.color n (Emb.fn g b) := by
  constructor
  · rintro ⟨V, f', g', v, hf', hg', h⟩
    obtain ⟨U, i, j, hi, hj⟩ := commonPair P x y w v f g f' g' hf hg hf' hg'
    have ha : Emb.fn i (Emb.fn f a) = Emb.fn j (Emb.fn f' a) :=
      congrArg (fun t : site.Hom U A => Emb.fn t a) hi
    have hb : Emb.fn i (Emb.fn g b) = Emb.fn j (Emb.fn g' b) :=
      congrArg (fun t : site.Hom U B => Emb.fn t b) hj
    apply (Emb.colors i n _ _).mp
    rw [ha, hb]
    exact (Emb.colors j n _ _).mpr h
  · exact fun h => ⟨W, f, g, w, hf, hg, h⟩

-- A point would assign each label a sequence of class indices, injectively.
lemma noPoint : IsEmpty (AtomicPoint site) := by
  classical
  refine ⟨fun P => ?_⟩
  let x (a : Label) := Classical.choice (siteInhabited P (single a))
  let q (n : ℕ) := Classical.choice (siteInhabited P (basis n))
  have H (a : Label) (n : ℕ) : ∃ b : Fin (n+1), Same P n (x a) (q n) 0 b := by
    obtain ⟨W, f, g, w, hf, hg⟩ := P.cofiltered (x a) (q n)
    have hi : Function.Injective (fun b : Fin (n+1) => W.color n (Emb.fn g b)) := by
      intro b c h
      have h' := (Emb.colors g n b c).mp h
      apply Fin.ext
      simpa only [basis, standard, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt c.isLt]
        using congrArg Fin.val h'
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp hi) (W.color n (Emb.fn f 0))
    exact ⟨b, W, f, g, w, hf, hg, hb.symm⟩
  choose idx hidx using H
  let encode (a : Label) (n : ℕ) : ℕ := (idx a n).val
  have encInj : Function.Injective encode := by
    intro a b hab
    obtain ⟨W, f, g, w, hf, hg⟩ := P.cofiltered (x a) (x b)
    obtain ⟨n, hn⟩ := W.stable
    obtain ⟨V, i, j, v, hi, hj⟩ := P.cofiltered w (q n)
    have ei : idx a n = idx b n := Fin.ext (congrFun hab n)
    have h1 := (sameColor P n 0 (idx a n) v (site.comp f i) j
      (by rw [P.map_comp, hi, hf]) hj).mp (hidx a n)
    have h2 := (sameColor P n 0 (idx b n) v (site.comp g i) j
      (by rw [P.map_comp, hi, hg]) hj).mp (hidx b n)
    rw [ei] at h1
    have he : W.color n (Emb.fn f 0) = W.color n (Emb.fn g 0) :=
      (Emb.colors i n _ _).mp (h1.trans h2.symm)
    have hfg : Emb.fn f 0 = Emb.fn g 0 := Fin.ext (by
      simpa only [hn n le_rfl] using congrArg Fin.val he)
    exact (Emb.tags f 0).symm.trans ((congrArg W.tag hfg).trans (Emb.tags g 0))
  let D : Label := {u | ∃ a : Label, encode a = u ∧ u ∉ a}
  have d : encode D ∈ D ↔ encode D ∉ D := by
    constructor
    · rintro ⟨a, ha, hd⟩
      rwa [encInj ha] at hd
    · exact fun h => ⟨D, rfl, h⟩
  have neg : encode D ∉ D := fun h => d.mp h h
  exact neg (d.mpr neg)

abbrev finSite : SmallCat where
  Ob := ℕ
  Hom X Y := Fin Y ↪ Fin X
  id X := Function.Embedding.refl (Fin X)
  comp g f := g.trans f
  id_comp _ := Function.Embedding.ext fun _ => rfl
  comp_id _ := Function.Embedding.ext fun _ => rfl
  comp_assoc _ _ _ := Function.Embedding.ext fun _ => rfl

lemma finConnected : IsConnectedCat finSite := by
  refine ⟨⟨0⟩, fun X Y => ?_⟩
  exact ⟨max X Y,
    ⟨⟨fun a => ⟨a.val, a.isLt.trans_le (le_max_left _ _)⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin (max X Y) => t.val) h)⟩⟩,
    ⟨⟨fun a => ⟨a.val, a.isLt.trans_le (le_max_right _ _)⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin (max X Y) => t.val) h)⟩⟩⟩

lemma finOre : IsRightOre finSite := by
  intro X Y Z f g
  obtain ⟨m, i, j, h, _⟩ := merge f g
  exact ⟨m, i, j, Function.Embedding.ext h⟩

lemma finiteRangeCone {X Y : ℕ} (x : Fin X ↪ ℕ) (y : Fin Y ↪ ℕ) :
    ∃ (Z : ℕ) (f : Fin X ↪ Fin Z) (g : Fin Y ↪ Fin Z) (z : Fin Z ↪ ℕ), f.trans z = x ∧ g.trans z = y := by
  let S : Finset ℕ := Finset.univ.map x ∪ Finset.univ.map y
  let e := Fintype.equivFin ↥S
  let f : Fin X ↪ ↥S := ⟨fun a => ⟨x a, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)⟩,
    fun _ _ h => x.injective (congrArg Subtype.val h)⟩
  let g : Fin Y ↪ ↥S := ⟨fun b => ⟨y b, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)⟩,
    fun _ _ h => y.injective (congrArg Subtype.val h)⟩
  refine ⟨_, f.trans e.toEmbedding, g.trans e.toEmbedding,
    e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · apply Function.Embedding.ext
    intro a
    change (e.symm (e (f a))).val = x a
    rw [e.symm_apply_apply]
    rfl
  · apply Function.Embedding.ext
    intro b
    change (e.symm (e (g b))).val = y b
    rw [e.symm_apply_apply]
    rfl

def natEmb (X : ℕ) : Fin X ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

def finPoint : AtomicPoint finSite where
  obj X := Fin X ↪ ℕ
  map f x := f.trans x
  map_id _ := Function.Embedding.ext fun _ => rfl
  map_comp _ _ _ := Function.Embedding.ext fun _ => rfl
  nonempty := ⟨1, ⟨natEmb 1⟩⟩
  cofiltered := finiteRangeCone
  equalizer := by
    intro X Y f g x hx
    have h : f = g := Function.Embedding.ext fun a =>
      x.injective (congrArg (fun t : Fin Y ↪ ℕ => t a) hx)
    refine ⟨X, finSite.id X, x, by rw [h], Function.Embedding.ext fun _ => rfl⟩
  continuous := by
    intro X Y f y
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun a => natEmb X (f a)) (fun a => y a)
      ((natEmb X).injective.comp f.injective) y.injective
    exact ⟨(natEmb X).trans σ.toEmbedding, Function.Embedding.ext hσ⟩

lemma finDistinct : ∃ x y : finSite.Ob, x ≠ y := ⟨1, 2, by decide⟩

lemma finEndo : ∃ (x : finSite.Ob) (f : finSite.Hom x x), f ≠ finSite.id x := by
  refine ⟨2, (Equiv.swap (0 : Fin 2) 1).toEmbedding, ?_⟩
  intro h
  have hh := congrArg (fun t : Fin 2 ↪ Fin 2 => t 0) h
  change Equiv.swap (0 : Fin 2) 1 0 = 0 at hh
  rw [Equiv.swap_apply_left] at hh
  exact (by decide : (1 : Fin 2) ≠ 0) hh

end AtomicExample

open AtomicExample

theorem OMA.solution : type_of% @OMA.S_mo_134093.main := by
  exact ⟨⟨site, connected, ore, distinct, noPoint⟩,
    ⟨finSite, finConnected, finOre, finDistinct, ⟨finPoint⟩⟩,
    ⟨finSite, finConnected, finOre, finEndo, ⟨finPoint⟩⟩⟩
import FormalConjectures.ErdosProblems.«579»

/-
Erdős Problem 579 (refutation).
FormalConjectures target: FormalConjectures/ErdosProblems/579.lean, declaration Erdos579.erdos_579.

ATTRIBUTION & LICENSE.
Adapted from marcosmartinsalvador/conjecture-proofs (conjectures/erdos_579_density,
commit 8c33729f52aad6e2ea3df99b75be951ffbae89ef, Apache License 2.0), cross-checked against
Javilop/erdos-579-verification. Original disproof is credited to Jordan; see also Tanmay Patil.
Changes for Lean 4.33.1 / Left to Solve single-file submission: merged the 9 modules in
dependency order, replaced `ite_eq_left`/`ite_eq_right` with `if_pos`/`if_neg`, qualified
`Finset.sum_apply`, wrapped each module in an unnamed section, and connected `Oct.Claim` directly
to `¬ (type_of% @Erdos579.erdos_579)`.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/

-- === Statement.lean ===
section
/-!
# Dense graphs with no octahedron and only small independent sets: density 1/36

Erdős problem 579 (Erdős, Hajnal, Sós and Szemerédi, 1983) asks whether a graph on `n`
vertices with no octahedron `K_{2,2,2}` and at least `δ n²` edges must have an independent
set of size linear in `n`. The answer is no. The first proof of that, a Lean proof with
`δ = 3/2048`, is due to a solver named "Jordan" (conjectures.io, result
e4934265-aa96-4bf5-a3c0-d01153dfcfaa, accepted on 3 October 2026).

This file does not claim that answer. It states a stronger number for the same kind of
family: `δ = 1/36`. The published upper limit is `1/8`.
-/

open SimpleGraph
open Classical

namespace Oct

/-- The octahedron `K_{2,2,2}`: six vertices in three classes of two, with an edge exactly
between vertices of different classes. The same definition as in
`FormalConjectures/ErdosProblems/579.lean`. -/
abbrev octahedron := completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

end Oct

/-- For every `ε > 0` and every `N` there is a graph on some `n ≥ N` vertices that contains
no octahedron (as a subgraph, not necessarily induced), has at least `n² / 36` edges, and
has no independent set of more than `ε n` vertices. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    Oct.octahedron.Free G ∧
    (n : ℝ) ^ 2 / 36 ≤ (G.edgeFinset.card : ℝ) ∧
    (G.indepNum : ℝ) ≤ ε * n
end

-- === Defs.lean ===
section
/-!
Definitions used by the proof. They are the definitions of the Lean answer to Erdős
problem 579 that this folder builds on, moved here unchanged so that `Statement.lean`
holds only what the claim needs.
-/

open SimpleGraph Filter Finset
open Classical

namespace Oct

/-- Erdős problem 579, as in `FormalConjectures/ErdosProblems/579.lean`. -/
def Question : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), octahedron.Free G →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card → c * n ≤ (G.indepNum : ℝ)

noncomputable def countP {V : Type} [Fintype V] (f : V → Prop) : ℕ :=
  (univ.filter f).card

def Small {V : Type} [Fintype V] (G : SimpleGraph V) (h r : ℕ) : Prop :=
  ∀ f : V → Prop, (∀ x y, f x → f y → ¬ G.Adj x y) →
    h * countP f ≤ r * Fintype.card V

def ShortFree {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False) ∧
  (∀ x y u v, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)

noncomputable def overlap {I X : Type} (s : X → Finset I) (t : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (s x ∩ s y).card < t
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Input from Lemma 1, using the layer of sets of size one third. -/
def Layers : Prop :=
  ∀ h : ℕ, 0 < h → ∃ t : ℕ, 0 < t ∧
    ∀ (I : Type) [Fintype I], 3 ∣ Fintype.card I → 3 * t ≤ Fintype.card I →
    ∃ (X : Type) (_ : Fintype X) (s : X → Finset I),
      Nonempty X ∧ (∀ x, 3 * (s x).card = Fintype.card I) ∧ Small (overlap s t) h 1

/-- Input from Lemma 2, using equal class sizes divisible by three. -/
def Sparsify : Prop :=
  ∀ (X : Type) [Fintype X] (T : SimpleGraph X) (h r N : ℕ), 1 < h → Nonempty X →
    Small T h r →
    ∃ L : ℕ, N ≤ L ∧ 3 ∣ L ∧
      ∃ G : SimpleGraph (X × Fin L), ShortFree G ∧ Small G h (r + 1) ∧
        ∀ x y, G.Adj x y → T.Adj x.1 y.1

end Oct
end

-- === Template.lean ===
section
open SimpleGraph Finset Classical
noncomputable section
namespace Oct

variable {I B X : Type}

lemma count_sum [Fintype I] (f : I → Prop) :
    countP f = ∑ i, if f i then 1 else 0 := card_filter _ _

lemma count_prod [Fintype I] [Fintype X] (f : X × I → Prop) :
    countP f = ∑ x, countP (fun i => f (x,i)) := by
  simp only [count_sum, Fintype.sum_prod_type]

lemma count_le [Fintype I] (f : I → Prop) : countP f ≤ Fintype.card I :=
  card_le_univ _

lemma pick [Fintype I] (f : I → Prop) (s : Finset I) (h : s.card < countP f) :
    ∃ i, f i ∧ i ∉ s := by
  by_contra! h'
  exact h.not_ge (card_le_card (fun i hi => h' i (mem_filter.mp hi).2))

/-- The possible coordinates of a path on a fixed pair of ends. -/
def bad (R : SimpleGraph B) (S : B → Finset I) (p : B × B) : Finset I :=
  (S p.1).filter (fun i => p.1 ≠ p.2 ∧ ∃ w, R.Adj p.1 w ∧ R.Adj p.2 w ∧ i ∈ S w ∧ i ∈ S p.2)

def banned (R : SimpleGraph B) (S : B → Finset I) (U : Finset B) : Finset I :=
  (U ×ˢ U).biUnion (bad R S)

lemma banned_size {R : SimpleGraph B} {S : B → Finset I} {t : ℕ}
    (hr : ShortFree R) (hs : ∀ z w, R.Adj z w → (S z ∩ S w).card < t)
    {U : Finset B} (hu : U.card < t) : (banned R S U).card ≤ t * t * t := by
  have aux (p : B × B) : (bad R S p).card ≤ t := by
    by_cases hn : (bad R S p).Nonempty
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨_, hne, w, hw, hw', _⟩ := mem_filter.mp hi
      apply le_trans _ (hs _ _ hw).le
      apply card_le_card
      intro j hj
      obtain ⟨h1, _, v, hv, hv', h2⟩ := mem_filter.mp hj
      have := hr.2 _ _ _ _ hne hv hv' hw hw'
      exact mem_inter.mpr ⟨h1, this ▸ h2.1⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]
  calc
    _ ≤ ∑ p ∈ U ×ˢ U, (bad R S p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ U ×ˢ U, t := sum_le_sum (fun p _ => aux p)
    _ = U.card * U.card * t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hu.le hu.le)

def template (R : SimpleGraph B) (S : B → Finset I) (Y : X → Finset B) (t : ℕ) :
    SimpleGraph (X × I) where
  Adj a b := (overlap Y t).Adj a.1 b.1 ∧ a.2 ≠ b.2 ∧
    a.2 ∉ banned R S (Y a.1 ∩ Y b.1) ∧ b.2 ∉ banned R S (Y a.1 ∩ Y b.1)
  symm := by
    constructor
    intro a b hab
    rw [inter_comm]
    exact ⟨hab.1.symm, hab.2.1.symm, hab.2.2.2, hab.2.2.1⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

lemma template_small [Fintype I] [Fintype X] {R : SimpleGraph B}
    {S : B → Finset I} {Y : X → Finset B} {h t : ℕ}
    (hd : h * (t * t * t + 1) ≤ Fintype.card I)
    (hr : ShortFree R) (hs : ∀ z w, R.Adj z w → (S z ∩ S w).card < t)
    (hy : Small (overlap Y t) h 1) :
    Small (template R S Y t) h 2 := by
  intro f hf
  let fib (x : X) (i : I) := f (x, i)
  let pop (x : X) := Fintype.card I < h * countP (fib x)
  have many (x : X) (hx : pop x) : t * t * t + 1 < countP (fib x) :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hd hx)
  have hind : ∀ x y, pop x → pop y → ¬ (overlap Y t).Adj x y := by
    intro x y hx hy' hxy
    let D := banned R S (Y x ∩ Y y)
    have hD : D.card ≤ t * t * t := banned_size hr hs hxy.2
    obtain ⟨i, hi, hid⟩ := pick _ D (lt_trans (Nat.lt_succ_of_le hD) (many x hx))
    have hiD : (insert i D).card ≤ t * t * t + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right hD _)
    obtain ⟨j, hj, hjd⟩ := pick _ _ (lt_of_le_of_lt hiD (many y hy'))
    exact hf _ _ hi hj ⟨hxy, fun e => hjd (mem_insert.mpr (.inl e.symm)), hid,
      fun h' => hjd (mem_insert_of_mem h')⟩
  have hpop := hy pop hind
  rw [one_mul, count_sum] at hpop
  have bnd (x : X) : h * countP (fib x) ≤
      Fintype.card I + (if pop x then 1 else 0) * (h * Fintype.card I) := by
    split
    · rw [one_mul]
      exact (Nat.mul_le_mul_left h (count_le _)).trans (Nat.le_add_left _ _)
    · rw [zero_mul, add_zero]
      exact le_of_not_gt (by assumption)
  rw [count_prod, mul_sum, Fintype.card_prod]
  apply le_trans (sum_le_sum (fun x _ => bnd x))
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul]
  have := Nat.mul_le_mul_right (Fintype.card I) hpop
  nlinarith
end Oct
end
end

-- === Frame.lean ===
section
open SimpleGraph Finset Classical
noncomputable section
namespace Oct

variable {U : Type}

def join (L R : SimpleGraph U) (C : U → U → Prop) : SimpleGraph (Bool × U) where
  Adj x y := match x.1, y.1 with
    | true, true => L.Adj x.2 y.2
    | false, false => R.Adj x.2 y.2
    | true, false => C x.2 y.2
    | false, true => C y.2 x.2
  symm := by
    constructor
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    cases b <;> cases c
    · exact R.symm.symm _ _ h
    · exact h
    · exact h
    · exact L.symm.symm _ _ h
  loopless := by
    constructor
    rintro ⟨b,x⟩ h
    cases b
    · exact R.loopless.irrefl x h
    · exact L.loopless.irrefl x h

/-- A left edge cannot see both ends of a right path if its first
vertex also sees the middle. -/
def Avoid (L R : SimpleGraph U) (C : U → U → Prop) : Prop :=
  ∀ a u z z' w, L.Adj a u → R.Adj z w → R.Adj z' w → z ≠ z' →
    C a z → C a z' → C a w → C u z → C u z' → False

lemma free_join {L R : SimpleGraph U} {C : U → U → Prop}
    (l : ShortFree L) (r : ShortFree R) (avoid : Avoid L R C) :
    octahedron.Free (join L R C) := by
  rintro ⟨f⟩
  let c (i : Fin 3) (a : Fin 2) := (f ⟨i,a⟩).1
  let v (i : Fin 3) (a : Fin 2) := (f ⟨i,a⟩).2
  have edges {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j) :
      (join L R C).Adj (c i a, v i a) (c j b, v j b) :=
    f.toHom.map_rel' (show octahedron.Adj ⟨i,a⟩ ⟨j,b⟩ from ne)
  have diff (i : Fin 3) (e : c i 0 = c i 1) : v i 0 ≠ v i 1 := by
    intro he
    have eq : f ⟨i,0⟩ = f ⟨i,1⟩ := Prod.ext e he
    have hh : (⟨i,0⟩ : Σ _ : Fin 3, Fin 2) = ⟨i,1⟩ := f.injective eq
    simpa using congrArg (fun x : Σ _ : Fin 3, Fin 2 => x.2) hh
  have left {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j)
      (x : c i a = true) (y : c j b = true) : L.Adj (v i a) (v j b) := by
    have hh := edges (a := a) (b := b) ne
    rw [x,y] at hh
    exact hh
  have right {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j)
      (x : c i a = false) (y : c j b = false) : R.Adj (v i a) (v j b) := by
    have hh := edges (a := a) (b := b) ne
    rw [x,y] at hh
    exact hh
  have cross {i j : Fin 3} {a b : Fin 2} (ne : i ≠ j)
      (x : c i a = true) (y : c j b = false) : C (v i a) (v j b) := by
    have hh := edges (a := a) (b := b) ne
    rw [x,y] at hh
    exact hh
  have allL : ∃ i, ∀ a, c i a = true := by
    by_contra! h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    obtain ⟨d,hd⟩ := h 2
    simp only [Bool.not_eq_true] at ha hb hd
    exact r.1 _ _ _ (right (by decide) ha hb) (right (by decide) ha hd) (right (by decide) hb hd)
  have allR : ∃ i, ∀ a, c i a = false := by
    by_contra! h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    obtain ⟨d,hd⟩ := h 2
    simp only [Bool.not_eq_false] at ha hb hd
    exact l.1 _ _ _ (left (by decide) ha hb) (left (by decide) ha hd) (left (by decide) hb hd)
  obtain ⟨i,hi⟩ := allL
  obtain ⟨j,hj⟩ := allR
  have ij : i ≠ j := by
    rintro rfl
    simp [hi] at hj
  obtain ⟨k, ik, jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k) i j
  have kl : ∃ a, c k a = true := by
    by_contra! h
    simp only [Bool.not_eq_true] at h
    exact diff k ((h 0).trans (h 1).symm)
      (r.2 _ _ _ _ (diff j ((hj 0).trans (hj 1).symm))
        (right jk (hj 0) (h 0)) (right jk (hj 1) (h 0))
        (right jk (hj 0) (h 1)) (right jk (hj 1) (h 1)))
  have kr : ∃ a, c k a = false := by
    by_contra! h
    simp only [Bool.not_eq_false] at h
    exact diff k ((h 0).trans (h 1).symm)
      (l.2 _ _ _ _ (diff i ((hi 0).trans (hi 1).symm))
        (left ik (hi 0) (h 0)) (left ik (hi 1) (h 0))
        (left ik (hi 0) (h 1)) (left ik (hi 1) (h 1)))
  obtain ⟨a,ha⟩ := kl
  obtain ⟨b,hb⟩ := kr
  exact avoid _ _ _ _ _ (left ik (hi 0) ha) (right jk (hj 0) hb) (right jk (hj 1) hb)
    (diff j ((hj 0).trans (hj 1).symm)) (cross ij (hi 0) (hj 0)) (cross ij (hi 0) (hj 1))
    (cross ik (hi 0) hb) (cross jk.symm ha (hj 0)) (cross jk.symm ha (hj 1))

variable {V : Type}

def copies (G : SimpleGraph V) (U : Type) : SimpleGraph (U × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.2 h.2⟩

lemma copies_free {G : SimpleGraph V} (hg : ShortFree G) :
    ShortFree (copies G U) := by
  constructor
  · intro x y z xy xz yz
    exact hg.1 _ _ _ xy.2 xz.2 yz.2
  intro x y u v ne a b c d
  have n : x.2 ≠ y.2 := fun e => ne (Prod.ext (a.1.trans b.1.symm) e)
  exact Prod.ext (a.1.symm.trans c.1) (hg.2 _ _ _ _ n a.2 b.2 c.2 d.2)

variable [Fintype U] [Fintype V]

lemma copies_small {G : SimpleGraph V} {h r : ℕ} (hg : Small G h r) :
    Small (copies G U) h r := by
  intro f hf
  rw [count_prod, mul_sum, Fintype.card_prod]
  calc
    _ ≤ ∑ _u : U, r * Fintype.card V := by
      apply sum_le_sum
      intro u _
      exact hg _ (fun x y hx hy e => hf (u,x) (u,y) hx hy ⟨rfl,e⟩)
    _ = _ := by simp [Nat.mul_left_comm]

lemma join_small {L R : SimpleGraph U} {C : U → U → Prop} {h : ℕ}
    (l : Small L h 3) (r : Small R h 2) :
    Small (join L R C) h 3 := by
  intro f hf
  have b1 := l (fun x => f (true,x)) (fun x y hx hy => hf (true,x) (true,y) hx hy)
  have b2 := r (fun x => f (false,x)) (fun x y hx hy => hf (false,x) (false,y) hx hy)
  rw [count_prod, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, Nat.mul_add]
  omega

lemma join_edges (L R : SimpleGraph U) (C : U → U → Prop) :
    countP (fun p : U × U => C p.1 p.2) ≤ (join L R C).edgeFinset.card := by
  apply card_le_card_of_injOn (fun p => s((true,p.1), (false,p.2)))
  · intro p hp
    exact mem_edgeFinset.mpr (mem_filter.mp hp).2
  intro p hp q hq e
  simp only [Sym2.eq_iff, Prod.mk.injEq, Bool.true_eq_false, false_and,
    or_false, true_and] at e
  exact Prod.ext e.1 e.2
end Oct
end
end

-- === Build.lean ===
section
open Finset SimpleGraph Classical
noncomputable section
namespace Oct

variable {U V I X B : Type}

lemma short_relabel (e : U ≃ V) {G : SimpleGraph V} (hg : ShortFree G) :
    ShortFree (G.comap e) := by
  constructor
  · intro x y z xy xz yz
    exact hg.1 (e x) (e y) (e z) xy xz yz
  intro x y u v ne a b c d
  exact e.injective (hg.2 (e x) (e y) _ _ (fun h => ne (e.injective h)) a b c d)

lemma small_relabel [Fintype U] [Fintype V] (e : U ≃ V)
    {G : SimpleGraph V} {h r : ℕ} (hg : Small G h r) :
    Small (G.comap e) h r := by
  intro f hf
  have b := hg (fun v => f (e.symm v)) (by
    intro x y hx hy he
    apply hf _ _ hx hy
    change G.Adj (e (e.symm x)) (e (e.symm y))
    simpa using he)
  rw [count_sum, ← Equiv.sum_comp e] at b
  rw [count_sum, Fintype.card_congr e]
  simpa only [Equiv.symm_apply_apply] using b

abbrev LeftSide (X I : Type) (L : ℕ) := (X × I) × Fin L
abbrev Half (X I B : Type) (L : ℕ) := LeftSide X I L × B

variable {L t : ℕ}

def sees (S : B → Finset I) (Y : X → Finset B) (a b : Half X I B L) : Prop :=
  b.2 ∈ Y a.1.1.1 ∧ a.1.1.2 ∈ S b.2

lemma avoids {R : SimpleGraph B} {S : B → Finset I} {Y : X → Finset B}
    {A : SimpleGraph (LeftSide X I L)}
    (proj : ∀ a u, A.Adj a u → (template R S Y t).Adj a.1 u.1) :
    Avoid ((copies A B).comap (Equiv.prodComm _ _)) (copies R (LeftSide X I L))
      (sees S Y) := by
  intro a u z z' w au zw zw' diff az az' aw uz uz'
  have ne : z.2 ≠ z'.2 := fun e => diff (Prod.ext (zw.1.trans zw'.1.symm) e)
  have he := proj a.1 u.1 au.2
  apply he.2.2.1
  apply mem_biUnion.mpr
  refine ⟨(z.2,z'.2), mem_product.mpr ⟨mem_inter.mpr ⟨az.1,uz.1⟩,
    mem_inter.mpr ⟨az'.1,uz'.1⟩⟩, ?_⟩
  exact mem_filter.mpr ⟨az.2, ne, w.2, zw.2, zw'.2, aw.2, az'.2⟩

variable [Fintype I] [Fintype X] [Fintype B]

omit [Fintype X] in
lemma incidence {S : B → Finset I} {Y : X → Finset B}
    (hs : ∀ b, 3 * (S b).card = Fintype.card I)
    (hy : ∀ x, 3 * (Y x).card = Fintype.card B) (x : X) :
    9 * (∑ i : I, ∑ b : B, if b ∈ Y x ∧ i ∈ S b then 1 else 0)
      = Fintype.card I * Fintype.card B := by
  rw [sum_comm]
  have aux (b : B) : 3 * (∑ i : I, if b ∈ Y x ∧ i ∈ S b then 1 else 0)
      = if b ∈ Y x then Fintype.card I else 0 := by
    by_cases h : b ∈ Y x
    · simpa [h, sum_boole] using hs b
    · simp [h]
  rw [show (9:ℕ) = 3 * 3 from rfl, mul_assoc, mul_sum, sum_congr rfl (fun b _ => aux b)]
  rw [← hy x]
  simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

lemma cross_count {S : B → Finset I} {Y : X → Finset B}
    (hs : ∀ b, 3 * (S b).card = Fintype.card I)
    (hy : ∀ x, 3 * (Y x).card = Fintype.card B) :
    9 * countP (fun p : Half X I B L × Half X I B L => sees S Y p.1 p.2)
      = Fintype.card (Half X I B L) ^ 2 := by
  let val (x : X) (i : I) (b : B) : ℕ := if b ∈ Y x ∧ i ∈ S b then 1 else 0
  rw [count_sum]
  have ind (p : Half X I B L × Half X I B L) : (if sees S Y p.1 p.2 then 1 else 0 : ℕ) = val p.1.1.1.1 p.1.1.1.2 p.2.2 := by
    by_cases h : sees S Y p.1 p.2
    · rw [if_pos h]; exact (if_pos (show p.2.2 ∈ Y p.1.1.1.1 ∧ p.1.1.1.2 ∈ S p.2.2 from h)).symm
    · rw [if_neg h]; exact (if_neg (show ¬ (p.2.2 ∈ Y p.1.1.1.1 ∧ p.1.1.1.2 ∈ S p.2.2) from h)).symm
  rw [sum_congr rfl (fun p _ => ind p)]
  simp only [Half, LeftSide, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum, Fintype.card_fin]
  have main : 9 * (∑ x : X, ∑ i : I, ∑ b : B, val x i b)
      = Fintype.card X * (Fintype.card I * Fintype.card B) := by
    rw [mul_sum, sum_const_nat (fun x _ => incidence hs hy x), card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]
  generalize (∑ x : X, ∑ i : I, ∑ b : B, val x i b) = m at *
  calc
    _ = (9 * m) * (Fintype.card B * L * (Fintype.card X * Fintype.card I * L)) := by ring
    _ = _ := by rw [main]; ring

end Oct
end
end

-- === Plane.lean ===
section
/-!
A deterministic alternative to random sparsification.
In the full plane use the symmetric incidence relation (x-s)^2 = y+t,
allowing loops. It is regular, with codegrees at most one. On a suitable
set of ordinates it has no triangles.
-/
open Finset Classical
namespace Oct

variable {K : Type} [Field K]

def link (x y : K × K) : Prop := (x.1 - y.1)^2 = x.2 + y.2

lemma reverse_link {x y : K × K} (h : link x y) : link y x := by
  unfold link at *
  rw [sub_sq_comm, add_comm]
  exact h

lemma unique_link (two : (2 : K) ≠ 0) {x y u v : K × K} (ne : x ≠ y)
    (a : link x u) (b : link y u) (c : link x v) (d : link y v) : u = v := by
  unfold link at *
  have gap : x.1 - y.1 ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    rw [e,b] at a
    exact ne (Prod.ext e (add_right_cancel a.symm))
  have eq : 2 * (x.1-y.1) * (v.1-u.1) = 0 := by
    linear_combination a - b - c + d
  have vu := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero two gap))
  rw [vu, a] at c
  exact Prod.ext vu.symm (add_left_cancel c)

lemma triangle (two : (2 : K) ≠ 0) {x y z : K × K} {c : K} (ns : ¬IsSquare c)
    {i j k : K} (ni : i ≠ 0) (nj : j ≠ 0) (nk : k ≠ 0)
    (xi : x.2 = -c*i^2) (yj : y.2 = -c*j^2) (zk : z.2 = -c*k^2)
    (a : link x y) (b : link x z) (d : link y z) : False := by
  unfold link at *
  have xx : x.2 = (x.1-y.1)*(x.1-z.1) := by
    apply mul_left_cancel₀ two
    linear_combination -a - b + d
  have yy : y.2 = (y.1-x.1)*(y.1-z.1) := by
    apply mul_left_cancel₀ two
    linear_combination -a + b - d
  have zz : z.2 = (z.1-x.1)*(z.1-y.1) := by
    apply mul_left_cancel₀ two
    linear_combination a - b - d
  have nc : c ≠ 0 := fun h => ns (by rw [h]; exact ⟨0, by simp⟩)
  have eq : c ^ 3 * i^2 * j^2 * k^2 = ((x.1-y.1)*(x.1-z.1)*(y.1-z.1))^2 := by
    calc
      _ = -(x.2*y.2*z.2) := by rw [xi,yj,zk]; ring
      _ = _ := by rw [xx,yy,zz]; ring
  apply ns
  refine ⟨((x.1-y.1)*(x.1-z.1)*(y.1-z.1)) / (c*i*j*k), ?_⟩
  rw [← sq, div_pow, ← eq]
  field_simp

variable [Fintype K]

noncomputable def inc (x y : K × K) : ℕ := if link x y then 1 else 0

lemma regular (x : K × K) : ∑ y, inc x y = Fintype.card K := by
  rw [Fintype.sum_prod_type]
  have aux (s : K) : ∑ t : K, inc x (s,t) = 1 := by
    rw [sum_eq_single ((x.1-s)^2-x.2)]
    · exact if_pos (show link x (s,(x.1-s)^2-x.2) by
        unfold link; simp)
    · intro t _ ht
      apply if_neg
      intro he
      simp only [link] at he
      exact ht (by rw [he]; ring)
    · simp
  simp [aux]

lemma codegree (two : (2 : K) ≠ 0) (x y : K × K) :
    (∑ u, inc x u * inc y u) ≤ 1 + (if y = x then Fintype.card K else 0) := by
  by_cases e : y = x
  · subst y
    have b : ∀ u, inc x u * inc x u = inc x u := by intro u; unfold inc; split <;> simp
    simp [b, regular]
  rw [if_neg e, add_zero]
  let S := univ.filter (fun u => link x u ∧ link y u)
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨a,b⟩ := (mem_filter.mp hu).2
    obtain ⟨c,d⟩ := (mem_filter.mp hv).2
    exact unique_link two (Ne.symm e) a b c d
  apply le_trans _ one
  unfold S
  rw [card_filter]
  apply sum_le_sum
  intro u _
  unfold inc
  by_cases a : link x u <;> by_cases b : link y u <;> simp [a,b]

lemma hole (two : (2 : K) ≠ 0) (S T : Finset (K × K))
    (miss : ∀ x ∈ S, ∀ y ∈ T, ¬link x y) :
    S.card * T.card ≤ Fintype.card K ^ 3 := by
  let p := Fintype.card K
  let D (u : K × K) := ∑ x ∈ S, inc x u
  have first : (∑ u, D u) = S.card * p := by
    unfold D
    rw [sum_comm]
    simp [regular,p]
  have second : (∑ u, D u ^ 2) ≤ S.card * (S.card + p) := by
    have row (x : K × K) (hx : x ∈ S) : (∑ u, inc x u * D u) ≤ S.card + p := by
      unfold D
      simp only [mul_sum]
      rw [sum_comm]
      apply le_trans (sum_le_sum (fun y _ => codegree two x y))
      rw [sum_add_distrib, sum_ite_eq']
      simp [hx,p]
    simp only [sq]
    calc
      _ = ∑ x ∈ S, ∑ u, inc x u * D u := by
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_mul S (fun x => inc x u) (D u)
      _ ≤ ∑ _x ∈ S, (S.card + p) := sum_le_sum row
      _ = _ := by simp
  let U := univ \ T
  have zero (u) (hu : u ∈ T) : D u = 0 :=
    sum_eq_zero fun x hx => if_neg (miss x hx u hu)
  have ss : ∑ u ∈ U, D u = S.card * p := by
    rw [← first]
    apply sum_subset (subset_univ _)
    intro u h hu
    exact zero u (by by_contra ht; exact hu (mem_sdiff.mpr ⟨h, ht⟩))
  have b := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) D
  simp only [one_mul, one_pow, ss, sum_const, smul_eq_mul, mul_one] at b
  have bound : (S.card * p)^2 ≤ U.card * (S.card * (S.card + p)) :=
    b.trans (Nat.mul_le_mul_left _ ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans second))
  have eq : U.card + T.card = p ^ 2 := by
    rw [show U = univ \ T from rfl, card_sdiff_of_subset (subset_univ T),
      card_univ, Nat.sub_add_cancel (card_le_univ _), Fintype.card_prod, sq]
  by_cases pos : 0 < S.card
  · have aux : S.card * p^2 ≤ U.card * (S.card + p) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [bound]
    change S.card * T.card ≤ p^3
    nlinarith only [aux, congrArg (fun r => S.card * r) eq,
      Nat.mul_le_mul_right p (show U.card ≤ p^2 by omega)]
  · simp [Nat.eq_zero_of_not_pos pos]

end Oct
end

-- === Sparse.lean ===
section
open Finset SimpleGraph Classical
noncomputable section
namespace Oct

variable {p M : ℕ} [Fact p.Prime] {X : Type}

/-- First M positive residues. Their squares are distinct for 2M < p. -/
def res (p : ℕ) (j : Fin M) : ZMod p := ((j.val + 1 : ℕ) : ZMod p)

lemma res_nz (b : 2 * M < p) (j : Fin M) : res p j ≠ 0 := by
  intro eq
  have v := congrArg ZMod.val eq
  rw [res, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at v
  omega

lemma res_sq (b : 2 * M < p) (i j : Fin M) (eq : res p i ^ 2 = res p j ^ 2) :
    i = j := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · have v := congrArg ZMod.val e
    unfold res at v
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at v
    exact Fin.ext (by omega)
  · have e' : res p i + res p j = 0 := by rw [e, neg_add_cancel]
    unfold res at e'
    rw [← Nat.cast_add] at e'
    have v := congrArg ZMod.val e'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at v
    omega

lemma params (m N h : ℕ) :
    ∃ p M : ℕ, p.Prime ∧ 2 < p ∧ 2 * M < p ∧ N ≤ 3 * M * M ∧
      m * (3 * M * M) ≤ p * M ∧ h ^ 2 * p ^ 3 ≤ (3 * M * M)^2 := by
  let D := 3 * (m + 1)
  let W := N + 1 + h ^ 2 * (2 * D)^3
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (D * W)
  let M := p / D
  have d : 3 ≤ D := by unfold D; omega
  have w : W ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by rwa [mul_comm])
  have wm : h ^ 2 * (2 * D)^3 ≤ M := by unfold W at w; omega
  have mn : N + 1 ≤ M := by unfold W at w; omega
  have dm : D * M ≤ p := Nat.mul_div_le p D
  have pos : 1 ≤ M := by omega
  have pm : 3 * M ≤ p := (Nat.mul_le_mul_right M d).trans dm
  have up : p ≤ 2 * D * M := by
    have e : D * M + p % D = p := Nat.div_add_mod p D
    have := Nat.mod_lt p (by omega : 0 < D)
    have := Nat.le_mul_of_pos_right D pos
    rw [mul_assoc]
    omega
  refine ⟨p,M,pr,by omega,by omega,?_,?_,?_⟩
  · nlinarith
  · have hdm : (3*m)*M ≤ p := (Nat.mul_le_mul_right M (show 3*m ≤ D by unfold D; omega)).trans dm
    nlinarith only [Nat.mul_le_mul_right M hdm]
  calc
    _ ≤ h ^ 2 * (2 * D * M)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = h ^ 2 * (2 * D)^3 * M^3 := by ring
    _ ≤ M * M^3 := Nat.mul_le_mul_right _ wm
    _ ≤ _ := by nlinarith [show 0 ≤ M^4 from Nat.zero_le _]

def pt (e : X ↪ ZMod p × Fin M) (c : ZMod p) (x : X) : ZMod p × ZMod p :=
  ((e x).1, -c * res p (e x).2 ^ 2)

lemma pt_inj (e : X ↪ ZMod p × Fin M) {c : ZMod p} (ns : ¬IsSquare c)
    (b : 2 * M < p) : Function.Injective (pt e c) := by
  intro x y he
  have nc : -c ≠ 0 := neg_ne_zero.mpr (fun z => ns (by rw [z]; exact ⟨0, by simp⟩))
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  exact e.injective (Prod.ext hx (res_sq b _ _ (mul_left_cancel₀ nc hy)))

variable {L : ℕ}

def thin (T : SimpleGraph X) (f : X × Fin L → ZMod p × ZMod p) :
    SimpleGraph (X × Fin L) where
  Adj x y := T.Adj x.1 y.1 ∧ link (f x) (f y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, reverse_link h.2⟩⟩
  loopless := ⟨fun x h => T.loopless.irrefl x.1 h.1⟩

lemma thin_short (T : SimpleGraph X) (e : (X × Fin L) ↪ ZMod p × Fin M)
    {c : ZMod p} (ns : ¬IsSquare c) (b : 2 * M < p) (two : (2 : ZMod p) ≠ 0) :
    ShortFree (thin T (pt e c)) := by
  constructor
  · intro x y z xy xz yz
    exact triangle two ns (res_nz b (e x).2) (res_nz b (e y).2) (res_nz b (e z).2)
      rfl rfl rfl xy.2 xz.2 yz.2
  intro x y u v ne a b' c' d
  have inj := pt_inj e ns b
  exact inj (unique_link two (fun he => ne (inj he)) a.2 b'.2 c'.2 d.2)

lemma thin_small [Fintype X] {T : SimpleGraph X} {h r : ℕ} (st : Small T h r)
    {f : X × Fin L → ZMod p × ZMod p} (inj : Function.Injective f)
    (two : (2 : ZMod p) ≠ 0) (enough : h^2 * p^3 ≤ L^2) :
    Small (thin T f) h (r+1) := by
  intro g hg
  let fib (x : X) := univ.filter (fun i : Fin L => g (x,i))
  let big (x : X) := L < h * (fib x).card
  let pts (x : X) := (fib x).image (fun i => f (x,i))
  have card (x : X) : (pts x).card = (fib x).card :=
    card_image_of_injective _ (fun i j e => congrArg Prod.snd (inj e))
  have disjoint : ∀ x y, big x → big y → ¬T.Adj x y := by
    intro x y hx hy he
    have hu := hole two (pts x) (pts y) (by
      intro u h1 v h2 huv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h2
      exact hg (x,i) (y,j) (mem_filter.mp hi).2 (mem_filter.mp hj).2 ⟨he,huv⟩)
    rw [card, card, ZMod.card] at hu
    have a : L^2 < h^2 * ((fib x).card * (fib y).card) := by
      rw [sq, sq, mul_mul_mul_comm h]
      exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    exact a.not_ge ((Nat.mul_le_mul_left _ hu).trans enough)
  have bd := st big disjoint
  rw [count_sum] at bd
  have bnd (x : X) : h * countP (fun i : Fin L => g (x,i)) ≤
      L + (if big x then 1 else 0) * (h * L) := by
    split
    · have hL : countP (fun i : Fin L => g (x,i)) ≤ L :=
        (count_le _).trans (Fintype.card_fin _).le
      rw [one_mul]
      exact (Nat.mul_le_mul_left h hL).trans (Nat.le_add_left _ _)
    · rw [zero_mul, add_zero]
      exact le_of_not_gt (show ¬big x by assumption)
  rw [count_prod, mul_sum, Fintype.card_prod, Fintype.card_fin]
  apply le_trans (sum_le_sum (fun x _ => bnd x))
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right L bd]

theorem sparse_proved : Sparsify := by
  intro X fx T h r N _ _ st
  obtain ⟨p,M,pr,p2,b,mn,em,enough⟩ := params (Fintype.card X) N h
  have : Fact p.Prime := ⟨pr⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro eq
    have e : ((2 : ℕ) : ZMod p) = 0 := by simpa using eq
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt p2, ZMod.val_zero] at v
    contradiction
  obtain ⟨c,ns⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
  let L := 3 * M * M
  obtain ⟨e⟩ : Nonempty ((X × Fin L) ↪ ZMod p × Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa [L, ZMod.card] using em)
  exact ⟨L, mn, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    thin T (pt e c), thin_short T e ns b two, thin_small st (pt_inj e ns b) two enough,
    fun _ _ he => he.1⟩
end Oct
end
end

-- === Layers.lean ===
section
/-!
The uniform intersection bound via the Ray-Chaudhuri–Wilson rank argument.
All sets have size k. A linear dependence between the rows of the inclusion
matrix on s-subsets gives zero sums over the supersets of any s-set.
-/
open Finset Classical
namespace Oct

variable {I F : Type} [Fintype F] {k s : ℕ} {a : F → Finset I}

def Vanish (a : F → Finset I) (s : ℕ) (g : F → ℚ) : Prop :=
  ∀ U : Finset I, U.card = s → (∑ x, if U ⊆ a x then g x else 0) = 0

lemma lower [Fintype I] (size : ∀ x, (a x).card = k) {g : F → ℚ}
    (vg : Vanish a (s+1) g) (sk : s < k) : Vanish a s g := by
  intro U hu
  have z : (∑ i ∈ univ \ U, ∑ x, if insert i U ⊆ a x then g x else 0) = 0 := by
    refine sum_eq_zero fun i hi => vg _ ?_
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hu]
  rw [sum_comm] at z
  have aux (x : F) : (∑ i ∈ univ \ U, if insert i U ⊆ a x then g x else 0)
      = ((k - s : ℕ) : ℚ) * (if U ⊆ a x then g x else 0) := by
    by_cases h : U ⊆ a x
    · have eq : ((univ \ U).filter fun i => insert i U ⊆ a x) = a x \ U := by
        ext i
        simp [insert_subset_iff, h, and_comm]
      rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_sdiff_of_subset h, size, hu,
        if_pos h]
    · simp [insert_subset_iff, h]
  rw [sum_congr rfl (fun x _ => aux x), ← mul_sum] at z
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast Nat.sub_ne_zero_of_lt sk)

lemma step [Fintype I] (size : ∀ x, (a x).card = k) {g : F → ℚ}
    (vg : Vanish a (s+1) g) (sk : s < k) (A : Finset I) (r : ℚ) :
    Vanish a s (fun x => ((A ∩ a x).card - r) * g x) := by
  intro U hu
  have v := lower size vg sk
  have z : (∑ i ∈ A, ∑ x, if insert i U ⊆ a x then g x else 0) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ U
    · rw [insert_eq_of_mem hi]
      exact v U hu
    · exact vg _ (by rw [card_insert_of_notMem hi, hu])
  rw [sum_comm] at z
  have aux (x : F) : (if U ⊆ a x then (((A ∩ a x).card : ℚ) - r) * g x else 0)
      = (∑ i ∈ A, if insert i U ⊆ a x then g x else 0) -
        r * (if U ⊆ a x then g x else 0) := by
    by_cases h : U ⊆ a x
    · have eq : (A.filter fun i => insert i U ⊆ a x) = A ∩ a x := by
        ext i
        simp [insert_subset_iff, h]
      rw [← sum_filter, eq, sum_const, nsmul_eq_mul, if_pos h, if_pos h, sub_mul]
    · simp [insert_subset_iff, h]
  rw [sum_congr rfl (fun x _ => aux x), sum_sub_distrib, z, ← mul_sum, v _ hu, mul_zero, sub_zero]

lemma isolate [Fintype I] (size : ∀ x, (a x).card = k) (inj : Function.Injective a)
    (u : F) (sk : s ≤ k) (g : F → ℚ) (vg : Vanish a s g)
    (supp : ∀ x, g x ≠ 0 → k ≤ (a u ∩ a x).card + s) : g u = 0 := by
  induction s generalizing g with
  | zero =>
    have t := vg ∅ rfl
    simp only [empty_subset, ↓reduceIte] at t
    rw [sum_eq_single u] at t
    · exact t
    · intro x _ ne
      by_contra hn
      have sub : a u ∩ a x = a u := eq_of_subset_of_card_le inter_subset_left
        (by rw [size]; exact supp x hn)
      have same : a u = a x := eq_of_subset_of_card_le
        (by rw [← sub]; exact inter_subset_right) (by rw [size, size])
      exact ne (inj same.symm)
    · simp
  | succ s ih =>
    have st := step size vg sk (a u) ((k - (s + 1) : ℕ) : ℚ)
    have h := ih (by omega) _ st (by
      intro x hx
      obtain ⟨hd,hx⟩ := mul_ne_zero_iff.mp hx
      have hne : (a u ∩ a x).card ≠ k - (s+1) := by
        exact_mod_cast sub_ne_zero.mp hd
      have := supp x hx
      omega)
    rw [inter_self, size] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by
      exact_mod_cast (show k ≠ k - (s+1) by omega)))

lemma intersection_bound [Fintype I] (size : ∀ x, (a x).card = k)
    (inj : Function.Injective a) (sk : s ≤ k)
    (meet : ∀ x y, k ≤ (a x ∩ a y).card + s) :
    Fintype.card F ≤ (Fintype.card I).choose s := by
  let D := (univ : Finset I).powersetCard s
  let row : F → (↥D → ℚ) := fun x U => if U.val ⊆ a x then 1 else 0
  have li : LinearIndependent ℚ row := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg u
    apply isolate size inj u sk g _ (fun x _ => meet u x)
    intro U hu
    have e := congrFun hg (⟨U, mem_powersetCard.mpr ⟨subset_univ _, hu⟩⟩ : ↥D)
    simpa [Finset.sum_apply, row] using e
  have b := li.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe] at b
  simpa [D] using b

lemma ratio (k s : ℕ) (sk : s ≤ k) :
    (s+1) * (3*k).choose (k-s) ≤ (3*k).choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    let r := k - (s + 1)
    have h : r + 1 = k - s := by unfold r; omega
    have d : 2 * (3*k).choose r ≤ (3*k).choose (k-s) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
      rw [← h, Nat.choose_succ_right_eq]
      have m : 2 * (r+1) ≤ 3*k - r := by omega
      nlinarith [Nat.mul_le_mul_left ((3*k).choose r) m]
    change (s + 1 + 1) * (3*k).choose r ≤ _
    exact le_trans (by nlinarith [Nat.mul_le_mul_left (s+1) d]) (ih (by omega))

theorem layers_proved : Layers := by
  intro h hh
  refine ⟨h,hh,?_⟩
  intro I fi div big
  obtain ⟨k,hk⟩ := div
  have sk : h ≤ k := by omega
  let X := (univ : Finset I).powersetCard k
  have cx : Fintype.card ↥X = (3*k).choose k := by simp [X, hk]
  refine ⟨↥X, inferInstance, Subtype.val, Fintype.card_pos_iff.mp
    (by rw [cx]; exact Nat.choose_pos (by omega)), ?_, ?_⟩
  · intro x
    rw [(mem_powersetCard.mp x.property).2, hk]
  intro f hf
  let F := (univ : Finset ↥X).filter f
  let a : ↥F → Finset I := fun x => x.val.val
  have sz (x : ↥F) : (a x).card = k := (mem_powersetCard.mp x.val.property).2
  have meet (x y : ↥F) : k ≤ (a x ∩ a y).card + (k-h) := by
    by_cases e : x.val = y.val
    · have eq : a x = a y := congrArg Subtype.val e
      rw [eq, inter_self, sz]
      omega
    have hn : h ≤ (a x ∩ a y).card := le_of_not_gt (fun b =>
      hf x.val y.val (mem_filter.mp x.property).2 (mem_filter.mp y.property).2 ⟨e,b⟩)
    omega
  have b := intersection_bound sz (fun x y e => Subtype.ext (Subtype.ext e)) (by omega) meet
  rw [hk, Fintype.card_coe] at b
  rw [one_mul, cx]
  exact (Nat.mul_le_mul (Nat.le_succ h) b).trans (ratio k h sk)
end Oct
end

-- === Proof.lean ===
section
/-!
The lemmas `construct` and `small_α` are those of the Lean answer to Erdős problem 579 that
this folder builds on, unchanged. `family`, `result` and `claim_gives_answer` restate what
`construct` builds as a claim of its own.
-/

open SimpleGraph Filter Finset Classical
namespace Oct

lemma construct (layers : Layers) (sparse : Sparsify) (h : ℕ) (hh : 1 < h) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), h ≤ Fintype.card V ∧
      octahedron.Free G ∧ Small G h 3 ∧ Fintype.card V ^ 2 ≤ 36 * G.edgeFinset.card := by
  obtain ⟨t, ht, layer⟩ := layers h (by omega)
  let d := 3 * (h * (t * t * t + 1) + t)
  let I := Fin d
  have hd : Fintype.card I = d := Fintype.card_fin d
  have : Nonempty I := Fin.pos_iff_nonempty.mp (by unfold d; omega)
  obtain ⟨P, fp, Z, np, pcard, psmall⟩ := layer I
    (by rw [hd]; exact dvd_mul_right _ _) (by rw [hd]; unfold d; omega)
  obtain ⟨m, hm, dm, R, girth, small, proj⟩ :=
    sparse P (overlap Z t) h 1 (3 * t) hh np psmall
  let B := P × Fin m
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have cb : Fintype.card B = Fintype.card P * m := by simp [B]
  have mb : m ≤ Fintype.card B := cb.symm ▸ Nat.le_mul_of_pos_left m Fintype.card_pos
  let S : B → Finset I := fun b => Z b.1
  obtain ⟨X, fx, Y, nx, ycard, ysmall⟩ := layer B
    (by rw [cb]; exact dvd_mul_of_dvd_right dm _) (hm.trans mb)
  have bound : h * (t * t * t + 1) ≤ Fintype.card I := by rw [hd]; unfold d; omega
  have tm := template_small (S := S) bound girth (fun z w e => (proj z w e).2) ysmall
  obtain ⟨L, hl, _, A, girthA, smallA, projA⟩ :=
    sparse (X × I) _ h 2 h hh inferInstance tm
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (by omega)
  let U := Half X I B L
  let left : SimpleGraph U := (copies A B).comap (Equiv.prodComm _ _)
  let right : SimpleGraph U := copies R (LeftSide X I L)
  let C : U → U → Prop := sees S Y
  let G := join left right C
  refine ⟨Bool × U, inferInstance, G, ?_, ?_, ?_, ?_⟩
  · simp only [U, Half, LeftSide, Fintype.card_prod, Fintype.card_fin]
    exact hl.trans ((Nat.le_mul_of_pos_left L (Nat.mul_pos Fintype.card_pos Fintype.card_pos)).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))
  · exact free_join (short_relabel _ (copies_free girthA)) (copies_free girth) (avoids projA)
  · exact join_small (small_relabel _ (copies_small smallA)) (copies_small small)
  · have eq : 9 * countP (fun p : U × U => C p.1 p.2) = Fintype.card U ^ 2 :=
      cross_count (S := S) (fun z => pcard z.1) ycard
    have le := Nat.mul_le_mul_left 9 (join_edges left right C)
    rw [eq] at le
    rw [Fintype.card_prod, Fintype.card_bool]
    change (2 * Fintype.card U)^2 ≤ 36 * (join left right C).edgeFinset.card
    nlinarith

lemma small_α {V : Type} [Fintype V] {G : SimpleGraph V} {h : ℕ}
    (sm : Small G h 3) : h * G.indepNum ≤ 3 * Fintype.card V := by
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  have bd := sm (fun v => v ∈ s) (by
    intro x y hx hy e
    exact (G.isIndepSet_iff.mp hs.isIndepSet) hx hy e.ne e)
  rw [← hs.card_eq]
  have cnt : countP (fun v => v ∈ s) = s.card := by
    unfold countP
    congr 1
    ext x
    simp
  rwa [cnt] at bd

/-- The family in whole numbers: for every `h > 1` a graph on `n ≥ h` numbered vertices with
no octahedron, at least `n² / 36` edges and independence number at most `3n / h`. -/
lemma family (h : ℕ) (hh : 1 < h) :
    ∃ n : ℕ, h ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      octahedron.Free G ∧ n ^ 2 ≤ 36 * G.edgeFinset.card ∧ h * G.indepNum ≤ 3 * n := by
  obtain ⟨V, fv, G, hn, free, small, dense⟩ := construct layers_proved sparse_proved h hh
  let n := Fintype.card V
  let e := (Fintype.equivFin V).symm
  let H : SimpleGraph (Fin n) := G.comap e
  have iso : H ≃g G := Iso.comap e G
  have fr : octahedron.Free H := fun sub => free (sub.trans ⟨iso.toCopy⟩)
  have de : n ^ 2 ≤ 36 * H.edgeFinset.card := by
    rw [iso.card_edgeFinset_eq]
    exact dense
  have low : h * H.indepNum ≤ 3 * n := by
    have hu := small_α (small_relabel e small)
    rw [Fintype.card_fin] at hu
    exact hu
  exact ⟨n, hn, H, fr, de, low⟩

end Oct

open Oct

theorem result : Claim := by
  intro ε hε N
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  let h := m + N + 2
  have hh : 1 < h := by unfold h; omega
  obtain ⟨n, hn, G, free, dense, low⟩ := family h hh
  refine ⟨n, by unfold h at hn; omega, G, free, ?_, ?_⟩
  · have d' : (n : ℝ) ^ 2 ≤ 36 * (G.edgeFinset.card : ℝ) := by exact_mod_cast dense
    linarith
  · have low' : (h : ℝ) * G.indepNum ≤ 3 * (n : ℝ) := by exact_mod_cast low
    have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have big : 3 < (h : ℝ) * ε := by
      apply (div_lt_iff₀ hε).mp
      exact hm.trans_le (by exact_mod_cast (show m ≤ h by unfold h; omega))
    have step : 3 * (n : ℝ) ≤ (h : ℝ) * ε * n :=
      mul_le_mul_of_nonneg_right big.le (Nat.cast_nonneg n)
    have both : (h : ℝ) * G.indepNum ≤ (h : ℝ) * (ε * n) := by linarith
    exact le_of_mul_le_mul_left both hpos

/-- The claim is stronger than the negative answer to Erdős problem 579: it gives that answer
with `δ = 1/36`. (The negative answer itself was first proved by "Jordan", with `δ = 3/2048`.) -/
theorem claim_gives_answer : Claim → ¬ Oct.Question := by
  intro claim question
  obtain ⟨c, hc, eventually⟩ := question (1 / 36) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually
  obtain ⟨n, hn, G, free, dense, low⟩ := claim (c / 2) (by positivity) (N + 1)
  have high := hN n (by omega) G free (by linarith)
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  nlinarith
end

theorem OMA.disproof : ¬ (type_of% @Erdos579.erdos_579) := by
  exact claim_gives_answer result

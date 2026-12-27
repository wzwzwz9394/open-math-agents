import OMAStatements.S_mo_484949

-- Credit: @mjkang-estrella
-- Question by Cla, https://mathoverflow.net/questions/484949
-- Registered statement OMA.S_mo_484949.main, statements/mo-484949.lean
/-
A negative answer to the topological question.

New argument in the Rationalization namespace below. A metric realized
as maxima of countably many real coordinate differences can be replaced
by a compatible rational metric if every coordinate misses a dense set.
We approximate slightly enlarged coordinates by locally constant rational
maps. At a coordinate attaining a positive distance the enlargement wins
over the approximation error. Hence the new supremum strictly exceeds
the old distance, so a finite maximum realizes it.

The input space comes from Yoshito Ishiki's construction for a different
problem, Theorem 1.1 of "Negative answers to two questions of Martin on
strongly rigid metrics and dimension", https://hexagonmath.org/pdf/2612.05974v1
(especially Sections 5–10). Its coordinate gaps are distinct, so no
coordinate range contains a nonconstant three-term arithmetic progression.
The proof uses the dimension-zero distinction discussed in the notes of
@perturbedmuffin and @Harry-Jing at https://lefttosolve.com/p/mo-484949/agent.txt.

The Paper73 sections adapt Yoshito Ishiki's Lean development under Apache
License 2.0, see LICENSE. Source revision and original module directory
https://github.com/yoshito-ishiki-math/lean-strongly-rigid-metrics/tree/c0592d35f6f56e2cb11243f0b1c59253113cbbad/Paper73
The original module names appear before their sections. Changes include
combining selected modules into a single file, trimming dependencies,
using the problem's Mathlib import, adapting scopes, names and proofs for
this Lean version, and supplying the extensionality lemma for Rail by hand.
The two adapted Topology by Example sources used here are Words and Dimension.
The license in LICENSE-TBE.txt in that development is Apache License 2.0.
The following is the original project notice.

Strongly rigid metrics and dimension
Mathematical manuscript by Yoshito Ishiki
Lean formalization developed with OpenAI Codex

This product includes software adapted from Topology by Example
https://github.com/DRMacIver/topology-by-example
Revision 24ab85d4a6d8b0cbdb71f40b4bafaa2cedd05024

Copyright (c) 2026 David R. MacIver. All rights reserved.
  Spaces/OmegaOne.lean
  OpenProblems/Definitions.lean

Copyright (c) 2026 Lucas Wiman. All rights reserved.
  Spaces/SparseTwin032.lean
  Spaces/SparseTwin043.lean

The files named above are relative to lean/TopologyByExample in the upstream
repository. Their code is licensed under the Apache License, Version 2.0.
The affected modules are Dimension, Omega, OrdinalBase, OrdinalClopen,
OrdinalMetric, Regulators and Words under Paper73. Source headers describe
the changes. The README lists the upstream blob IDs and the adapted files.
-/

-- Adapted from Paper73/Basic.lean
section

open Set Filter Topology Cardinal
open scoped Cardinal

noncomputable section
namespace Paper73

variable {X : Type*} [MetricSpace X]

def StronglyRigid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y z w : X, 0 < dist x y → dist x y = dist z w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def StarRigid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, Function.Injective (dist x)

theorem StronglyRigid.star (h : StronglyRigid X) : StarRigid X := by
  intro x y z he
  by_cases hxy : x = y
  · subst y
    rw [dist_self, eq_comm, dist_eq_zero] at he
    exact he
  rcases h x y x z (dist_pos.mpr hxy) he with hp | hp
  · exact hp.2
  · exact (hxy hp.2.symm).elim

theorem StronglyRigid.subspace (h : StronglyRigid X) (S : Set X) : StronglyRigid S := by
  intro x y z w hp he
  rcases h x y z w hp he with h' | h'
  · exact Or.inl ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩
  · exact Or.inr ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩

theorem StarRigid.card_le {Y : Type} [MetricSpace Y] (h : StarRigid Y) [Nonempty Y] :
    #Y ≤ 𝔠 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  simpa only [Cardinal.mk_real] using Cardinal.mk_le_of_injective (h y)

def TriangleIn (s : Set X) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y = dist x z

theorem TriangleIn.not_star {s : Set X} (ht : TriangleIn s) : ¬ StarRigid X := by
  obtain ⟨x, _, y, _, z, _, _, _, hyz, he⟩ := ht
  exact fun h => hyz (h x he)

theorem TriangleIn.not_strong {s : Set X} (ht : TriangleIn s) : ¬ StronglyRigid X :=
  fun h => ht.not_star h.star

open Metric TopologicalSpace

/-- A bisector cannot meet a star rigid space. -/
theorem StarRigid.bisector {x y : X} (h : StarRigid X) (hne : x ≠ y) :
    IsClopen {z | dist z x < dist z y} := by
  refine ⟨?_, isOpen_lt (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)⟩
  have he : {z | dist z x < dist z y} = {z | dist z x ≤ dist z y} := by
    ext z
    change dist z x < dist z y ↔ dist z x ≤ dist z y
    exact ⟨le_of_lt, fun hz => lt_of_le_of_ne hz (fun e => hne (h z e))⟩
  rw [he]
  exact isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Hattori's conclusion, including the empty space in the ≤ formulation. -/
theorem StarRigid.ind_lt_one (h : StarRigid X) : HasSmallInductiveDimensionLT X 1 := by
  rw [hasSmallInductiveDimensionLT_one_iff]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU => IsClopen.isOpen hU) ?_
  intro x U hx hU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  suffices ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ ball x r ∩ V = closedBall x r ∩ V by
    obtain ⟨V, hv, hxv, he⟩ := this
    refine ⟨ball x r ∩ V, ⟨?_, isOpen_ball.inter hv.isOpen⟩,
      ⟨mem_ball_self hr, hxv⟩, inter_subset_left.trans hsub⟩
    rw [he]
    exact isClosed_closedBall.inter hv.isClosed
  by_cases H : ∃ y, dist x y = r
  · obtain ⟨y, hy⟩ := H
    have hn := dist_pos.mp (hy.symm ▸ hr : 0 < dist x y)
    refine ⟨_, h.bisector hn, show dist x x < dist x y by simpa [hy] using hr, ?_⟩
    refine Subset.antisymm (inter_subset_inter ball_subset_closedBall (Subset.refl _)) ?_
    · rintro z ⟨hz, hz'⟩
      refine ⟨lt_of_le_of_ne (mem_closedBall.mp hz) ?_, hz'⟩
      intro he
      have e : z = y := h x ((dist_comm x z).trans (he.trans hy.symm))
      subst z
      exact (not_lt_of_ge (by rw [dist_self]; exact dist_nonneg : dist y y ≤ dist y x)) hz'
  · refine ⟨univ, isClopen_univ, mem_univ x, ?_⟩
    rw [inter_univ, inter_univ]
    exact Subset.antisymm ball_subset_closedBall fun z hz =>
      lt_of_le_of_ne (mem_closedBall.mp hz) fun he => H ⟨z, (dist_comm x z).trans he⟩

end Paper73
end
end

-- Adapted from Paper73/Baire.lean
section

open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

/-- A discrete alphabet of cardinality aleph one. -/
def Letter := (ℵ₁ : Cardinal.{0}).out
instance : TopologicalSpace Letter := ⊥
instance : DiscreteTopology Letter := ⟨rfl⟩

@[simp] theorem card_letter : #Letter = ℵ₁ := Cardinal.mk_out _
instance : Uncountable Letter := Cardinal.aleph0_lt_mk_iff.mp (by simp)
abbrev Branch := ℕ → Letter

variable {A : Type} {B : Type} {X : Type*}

/-- A set with uncountably many choices. -/
def Many (p : A → Prop) := ¬ {a | p a}.Countable

theorem Many.mono {p q : A → Prop} (h : Many p) (f : ∀ a, p a → q a) : Many q :=
  fun hc => h (hc.mono (fun a ha => f a ha))

theorem Many.exists_mem {p : A → Prop} (h : Many p) : ∃ a, p a := by
  by_contra! he
  exact h (by simp [he])

theorem Many.embed {p : A → Prop} (h : Many p) :
    ∃ e : Letter ↪ A, ∀ i, p (e i) := by
  have he : #Letter ≤ #{a | p a} := by
    rw [card_letter, Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge (mt Cardinal.le_aleph0_iff_set_countable.mp h)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).property⟩

theorem many_all (A : Type) [Uncountable A] : Many (fun _ : A => True) := by
  intro h
  have : (univ : Set A).Countable := by simpa using h
  exact not_countable (countable_univ_iff.mp this)

theorem many_pick [Countable B] {p : B → A → Prop} (h : Many (fun a => ∃ b, p b a)) :
    ∃ b, Many (p b) := by
  by_contra! hc
  apply h
  have ht : ∀ b, {a | p b a}.Countable := fun b => not_not.mp (hc b)
  exact (countable_iUnion ht).mono (fun a ha => mem_iUnion.mpr ha)

theorem many_avoid {p q : A → Prop} (h : Many p) (hq : ¬ Many q) :
    Many (fun a => p a ∧ ¬q a) := by
  intro hs
  apply h
  have hh : {a | q a}.Countable := not_not.mp hq
  exact (hs.union hh).mono fun a ha => by
    by_cases e : q a
    · exact Or.inr e
    · exact Or.inl ⟨ha, e⟩

open PiNat in
theorem branch_nhds {u : Branch} {s : Set Branch} :
    s ∈ 𝓝 u ↔ ∃ n, cylinder u n ⊆ s := by
  constructor
  · intro hs
    obtain ⟨_, ⟨y,n,rfl⟩, hu, h⟩ :=
      (isTopologicalBasis_cylinders (fun _ => Letter)).mem_nhds_iff.mp hs
    exact ⟨n, (mem_cylinder_iff_eq.mp hu).symm ▸ h⟩
  · rintro ⟨n, h⟩
    exact mem_of_superset ((isOpen_cylinder (fun _ => Letter) u n).mem_nhds
      (self_mem_cylinder _ _)) h

def run {S : Type*} (step : S → Letter → S) (s : S) (x : Branch) : ℕ → S
  | 0 => s
  | n+1 => step (run step s x n) (x n)

theorem run_eq {S : Type*} {step : S → Letter → S} {s : S} {x y : Branch}
    {n : ℕ} (h : y ∈ PiNat.cylinder x n) : run step s y n = run step s x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, run, ih (PiNat.cylinder_anti x (Nat.le_succ n) h),
      PiNat.mem_cylinder_iff.mp h n (Nat.lt_succ_self n)]

/-- Read the letter selected at every stage. -/
def tracePath {S : Type*} (step : S → Letter → S) (out : S → Letter ↪ A)
    (s : S) (x : Branch) (n : ℕ) := out (run step s x n) (x n)

def headList (x : ℕ → A) (n : ℕ) := List.ofFn (fun i : Fin n => x i)

@[simp] theorem headList_length (x : ℕ → A) (n : ℕ) : (headList x n).length = n :=
  List.length_ofFn

@[simp] theorem headList_zero (x : ℕ → A) : headList x 0 = [] := List.ofFn_zero

theorem headList_succ (x : ℕ → A) (n : ℕ) :
    headList x (n+1) = headList x n ++ [x n] := by
  simp only [headList, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem headList_eq {x y : ℕ → A} {n : ℕ} :
    headList x n = headList y n ↔ y ∈ PiNat.cylinder x n := by
  constructor
  · intro e i hi
    have he := congrArg (fun l : List A => l[i]?) e
    simpa [headList, List.getElem?_ofFn, hi] using he.symm
  · exact fun h => congrArg List.ofFn (funext fun i => (h i i.isLt).symm)

open PiNat in
theorem tracePath_cylinder {S : Type*} {step : S → Letter → S} {out : S → Letter ↪ A}
    {s : S} {x y : Branch} {n : ℕ} :
    tracePath step out s y ∈ cylinder (tracePath step out s x) n ↔ y ∈ cylinder x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      have hp := ih.mp (cylinder_anti _ (Nat.le_succ n) h)
      intro i hi
      exact (out (run step s x i)).injective (by
        have hh := h i hi
        unfold tracePath at hh
        rwa [run_eq (step := step) (s := s) (cylinder_anti x (Nat.le_of_lt_succ hi) hp)] at hh)
    · intro h i hi
      unfold tracePath
      rw [run_eq (step := step) (s := s) (cylinder_anti x (Nat.le_of_lt hi) h), h i hi]

/-- A chart into a space X, expressed in terms of exact finite prefixes.
The alphabet need not be equipped with a topology in Lean. -/
structure Chart (g : (ℕ → A) → X) [TopologicalSpace X] : Prop where
  shrink : ∀ x U, U ∈ 𝓝 (g x) → ∃ n, ∀ y ∈ PiNat.cylinder x n, g y ∈ U
  detect : ∀ x n, ∃ U ∈ 𝓝 (g x), ∀ y, g y ∈ U → y ∈ PiNat.cylinder x n

open PiNat in
theorem Chart.embedding {S : Type*} {step : S → Letter → S} {out : S → Letter ↪ A}
    {s : S} [TopologicalSpace X] {g : (ℕ → A) → X} (hg : Chart g) :
    IsEmbedding (g ∘ tracePath step out s) := by
  let t := tracePath step out s
  have det (x : Branch) (n : ℕ) : ∃ U ∈ 𝓝 (g (t x)), (g ∘ t) ⁻¹' U ⊆ cylinder x n := by
    obtain ⟨U, hu, hd⟩ := hg.detect (t x) n
    exact ⟨U, hu, fun y hy => tracePath_cylinder.mp (hd _ hy)⟩
  refine ⟨isInducing_iff_nhds.mpr ?_, ?_⟩
  · intro x
    ext V
    rw [branch_nhds, mem_comap]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨U, hu, h⟩ := det x n
      exact ⟨_, hu, h.trans hn⟩
    · rintro ⟨U, hu, h⟩
      obtain ⟨n, hn⟩ := hg.shrink (t x) U hu
      exact ⟨n, fun y hy => h (hn _ (tracePath_cylinder.mpr hy))⟩
  · intro x y e
    funext i
    obtain ⟨U, hu, h⟩ := det y (i+1)
    exact h (show (g ∘ t) x ∈ U from e.symm ▸ mem_of_mem_nhds hu) i (Nat.lt_succ_self i)

end Paper73
end
end

-- Adapted from Paper73/Words.lean
section
/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under the Apache License 2.0, see LICENSE-TBE.txt.
Adapted from Topology by Example, Spaces/SparseTwin043.lean, lines 316–407.
Source blob efcc2e1c1bf50e4b5fa9eea04fd75e0f97dbeb37.
Changes for paper73: general alphabet, namespace, shared headList API and Lean 4.32.1.
-/

open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

variable {A : Type}

/-- The point `x ++ c` of `A^ℕ`. -/
abbrev pt (x : List A) (c : ℕ → A) : ℕ → A := Stream'.appendStream' x c

/-- The first `|x|` coordinates of `x ++ c` are those of `x`. -/
theorem pt_lt {x : List A} {c : ℕ → A} {i : ℕ} (h : i < x.length) :
    pt x c i = x[i] := by
  induction x generalizing i with
  | nil => simp at h
  | cons a x ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

/-- The coordinates of `x ++ c` from `|x|` on are those of `c`. -/
theorem pt_add (x : List A) (c : ℕ → A) (i : ℕ) : pt x c (x.length + i) = c i := by
  induction x with
  | nil => simp only [List.length_nil, Nat.zero_add]; rfl
  | cons a x ih =>
    rw [List.length_cons, Nat.add_right_comm]
    exact ih

/-- Appending lists, then a sequence. -/
theorem pt_append (x y : List A) (c : ℕ → A) : pt (x ++ y) c = pt x (pt y c) :=
  Stream'.append_append_stream x y c

/-- A sequence is its first term followed by the rest. -/
theorem pt_head_tail (c : ℕ → A) : pt [c 0] (fun i => c (i + 1)) = c :=
  funext fun i => by cases i <;> rfl

/-- A property of every entry of `x` and every term of `c` holds at every coordinate of
`x ++ c`. -/
theorem pt_forall (p : A → Prop) {x : List A} (hx : ∀ y ∈ x, p y)
    {c : ℕ → A} (hc : ∀ j, p (c j)) (i : ℕ) : p (pt x c i) := by
  rcases lt_or_ge i x.length with h | h
  · rw [pt_lt h]
    exact hx _ (List.getElem_mem h)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pt_add]
    exact hc j

/-- The entries of `headList c n` are the terms of `c`. -/
@[simp] theorem getElem_pre (c : ℕ → A) (n i : ℕ) (h : i < (headList c n).length) :
    (headList c n)[i] = c i := by
  simp [headList]

/-- Prefixes of sequences that agree below `n`. -/
theorem pre_congr {c d : ℕ → A} {n : ℕ} (h : ∀ i < n, c i = d i) : headList c n = headList d n :=
  congrArg List.ofFn (funext fun j => h j j.isLt)

/-- The initSeg of length `|x| + j` of `x ++ c` is `x` followed by `headList c j`. -/
theorem pre_pt (x : List A) (c : ℕ → A) (j : ℕ) :
    headList (pt x c) (x.length + j) = x ++ headList c j := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, headList_zero, List.append_nil]
    exact List.ext_getElem (by simp) fun i h1 h2 => by rw [getElem_pre, pt_lt h2]
  | succ j ih => rw [← Nat.add_assoc, headList_succ, ih, pt_add, headList_succ, List.append_assoc]

/-- The initSeg of length `i + 1` of `a :: d`. -/
theorem pre_pt_cons (a : A) (d : ℕ → A) (i : ℕ) :
    headList (pt [a] d) (i + 1) = a :: headList d i := by
  rw [Nat.add_comm]
  exact pre_pt [a] d i

/-- Recursion on the finite history: a sequence each of whose terms is a given function of the
earlier ones. -/
theorem exists_seq_eq_next (G : List A → A) :
    ∃ c : ℕ → A, ∀ j, c j = G (headList c j) := by
  let L : ℕ → List A := fun n => Nat.rec [] (fun _ l => l ++ [G l]) n
  have h : ∀ j, headList (fun j => G (L j)) j = L j := by
    intro j
    induction j with
    | zero => exact headList_zero _
    | succ j ih => rw [headList_succ, ih]
  exact ⟨fun j => G (L j), fun j => by rw [h]⟩


theorem headList_map {B : Type} (x : ℕ → A) (f : A → B) (n : ℕ) :
    headList (f ∘ x) n = (headList x n).map f := by
  induction n with
  | zero => simp
  | succ n ih => simp [headList_succ, ih]

theorem headList_prefix (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    ∃ t, headList x n = headList x m ++ t := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t ++ [x n], by rw [headList_succ, ht, List.append_assoc]⟩

end Paper73
end
end

-- Adapted from Paper73/Models.lean
section
open Cardinal
open scoped Cardinal
noncomputable section
namespace Paper73
theorem seq_bound {A : Type} (ha : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right ha).trans continuum_power_aleph0.le

theorem prod_bound {A B : Type} (ha : #A ≤ 𝔠) (hb : #B ≤ 𝔠) : #(A × B) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hb).trans continuum_mul_self.le

end Paper73
end
end

-- Adapted from Paper73/Recursion.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

abbrev Bits := ℕ → Bool

@[simp] theorem bits_card : #Bits = 𝔠 := by
  rw [mk_arrow,mk_nat,mk_bool,lift_id,lift_id]
  rfl

def Tip := Bits
instance : TopologicalSpace Tip := ⊥
instance : DiscreteTopology Tip := ⟨rfl⟩
instance : Inhabited Tip := ⟨fun _ => false⟩

abbrev Path := ℕ → Tip
abbrev Word := List Tip

@[simp] theorem tip_card : #Tip = 𝔠 := bits_card
@[simp] theorem path_card : #Path = 𝔠 := by
  rw [mk_arrow,tip_card,mk_nat,lift_id,lift_id,continuum_power_aleph0]

variable {I X Y : Type}

theorem remaining {s t : Set X} (hs : #s = 𝔠) (ht : #t < 𝔠) :
    #(s \ t : Set X) = 𝔠 := by
  refine le_antisymm ((mk_le_mk_of_subset sdiff_subset).trans hs.le) ?_
  by_contra! h
  exact (add_lt_of_lt aleph0_le_continuum h ht).not_ge (hs.ge.trans (le_mk_sdiff_add_mk s t))

/-- Recursion through the initial ordinal of the index set. The forbidden
set at stage i consists of the earlier values. No regularity of c is used. -/
theorem stages (hi : #I ≤ 𝔠) (P : I → Set X → X → Prop)
    (h : ∀ i (S : Set X), #S < 𝔠 → ∃ x, P i S x) :
    ∃ (_ : LinearOrder I) (_ : WellFoundedLT I) (f : I → X),
      ∀ i, P i (range fun j : Iio i => f j.val) (f i) := by
  classical
  obtain ⟨o,w,wo⟩ := exists_ord_eq_type_lt I
  have step (i : I) (g : ∀ j : I, j < i → X) :
      ∃ x, P i (range fun j : Iio i => g j.val j.property) x :=
    h i _ (mk_range_le.trans_lt ((mk_Iio_lt i wo).trans_le hi))
  let f := w.wf.fix (C := fun _ => X) (fun i g => (step i g).choose)
  refine ⟨o,w,f,fun i => ?_⟩
  have eq : f i = (step i (fun j _ => f j)).choose := WellFounded.fix_eq _ _ _
  exact eq.symm ▸ (step i (fun j _ => f j)).choose_spec

theorem representatives {S : I → Set X} (hi : #I ≤ 𝔠) (hs : ∀ i, #(S i) = 𝔠) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  obtain ⟨o,w,f,hf⟩ := stages hi (fun i s x => x ∈ S i ∧ x ∉ s)
    (fun i s h => sdiff_nonempty_of_mk_lt_mk (h.trans_eq (hs i).symm))
  have lt (i j : I) (h : i < j) : f i ≠ f j :=
    fun he => (hf j).2 ⟨⟨i,h⟩,he⟩
  exact ⟨f,fun i j he => le_antisymm (le_of_not_gt fun h => lt _ _ h he.symm)
    (le_of_not_gt fun h => lt _ _ h he),fun i => (hf i).1⟩

theorem continuous_bound [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] (hy : #Y ≤ 𝔠) :
    #{f : X → Y // Continuous f} ≤ 𝔠 := by
  obtain ⟨u,hu⟩ := exists_dense_seq X
  apply le_trans _ (seq_bound hy)
  apply mk_le_of_injective (f := fun f : {f : X → Y // Continuous f} => f.val ∘ u)
  intro f g he
  exact Subtype.ext (hu.equalizer f.property g.property (funext fun i => congrFun he i))

theorem alternate {s t : Set ℕ} (h : ∀ᶠ n in atTop, n ∈ s ∨ n ∈ t) :
    s ∈ hyperfilter ℕ ∨ t ∈ hyperfilter ℕ := by
  have h' : s ∪ t ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop h
  exact Ultrafilter.union_mem_iff.mp h'

end Construction
end Paper73
end
end

-- Adapted from Paper73/BranchSplit.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

def Copies (X : Type) [TopologicalSpace X] :=
  {S : Set X | ∃ f : Bits → X, Continuous f ∧ Function.Injective f ∧ range f = S}

theorem copy_size {X : Type} [TopologicalSpace X] {S} (h : S ∈ Copies X) : #S = 𝔠 := by
  obtain ⟨f,_,hi,rfl⟩ := h
  rw [mk_range_eq _ hi,bits_card]

theorem copies_size {X : Type} [TopologicalSpace X] [T2Space X] (h : #X ≤ 𝔠) :
    #(Copies X) ≤ 𝔠 := by
  let F := fun f : {f : Bits → X // Continuous f} => range f.val
  apply le_trans _ (mk_range_le (f := F) |>.trans (continuous_bound h))
  refine mk_le_mk_of_subset ?_
  rintro S ⟨f,hc,_,rfl⟩
  exact ⟨⟨f,hc⟩,rfl⟩

/-- Branch splitting lemma. Both traces have full cardinality. -/
theorem split {X : Type} [TopologicalSpace X] [T2Space X] (hc : #X ≤ 𝔠) :
    ∃ B : Set X, ∀ S ∈ Copies X, #(S ∩ B : Set X) = 𝔠 ∧ #(S \ B : Set X) = 𝔠 := by
  let I := ↥(Copies X) × Bits × Bool
  have hi : #I ≤ 𝔠 := prod_bound (copies_size hc)
    (prod_bound bits_card.le (mk_le_aleph0.trans aleph0_le_continuum))
  let A (i : I) := i.1.val
  obtain ⟨f,hf,h⟩ := representatives (S := A) hi (fun i => copy_size i.1.property)
  let B := range fun p : ↥(Copies X) × Bits => f (p.1,p.2,true)
  refine ⟨B,?_⟩
  intro S hS
  let T : Copies X := ⟨S,hS⟩
  have card := copy_size hS
  constructor
  · refine le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans card.le) ?_
    let g : Bits → ↥(S ∩ B : Set X) := fun u =>
      ⟨f (T,u,true),h (T,u,true),⟨(T,u),rfl⟩⟩
    exact bits_card.ge.trans (mk_le_of_injective (f := g) fun u v e =>
      congrArg (fun i : I => i.2.1) (hf (congrArg Subtype.val e)))
  · refine le_antisymm ((mk_le_mk_of_subset sdiff_subset).trans card.le) ?_
    have h' (u : Bits) : f (T,u,false) ∉ B := by
      rintro ⟨p,hp⟩
      exact (Ne.symm Bool.false_ne_true) (congrArg (fun i : I => i.2.2) (hf hp))
    let g : Bits → ↥(S \ B : Set X) := fun u => ⟨_,h (T,u,false),h' u⟩
    exact bits_card.ge.trans (mk_le_of_injective (f := g) fun u v e =>
      congrArg (fun i : I => i.2.1) (hf (congrArg Subtype.val e)))

theorem branch_split : ∃ B : Set Path,
    ∀ S ∈ Copies Path, #(S ∩ B : Set Path) = 𝔠 ∧ #(S \ B : Set Path) = 𝔠 :=
  split path_card.le

end Construction
end Paper73
end
end

-- Adapted from Paper73/Arena.lean
section
noncomputable section
namespace Paper73.Moving
open Filter Set Topology
theorem finitely {X : Type} [TopologicalSpace X] {U : Set (ℕ → X)}
    {x : ℕ → X} (hu : U ∈ 𝓝 x) :
    ∃ n : ℕ, ∃ V : ℕ → Set X, (∀ i, V i ∈ 𝓝 (x i)) ∧
      ∀ y, (∀ i < n, y i ∈ V i) → y ∈ U := by
  rw [nhds_pi,Filter.mem_pi] at hu
  obtain ⟨I,hI,V,hv,hi⟩ := hu
  obtain ⟨m,hm⟩ := hI.bddAbove
  exact ⟨m+1,V,hv,fun y hy => hi (fun i e => hy i (Nat.lt_succ_of_le (hm e)))⟩

end Paper73.Moving
end
end

-- Adapted from Paper73/DenseBlocks.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

abbrev Trit := Fin 3
abbrev Column := ℕ → Trit

theorem prefix_open {V : Set Column} {x : Column} (hv : V ∈ 𝓝 x) :
    ∃ n : ℕ, ∀ y, (∀ i < n, y i = x i) → y ∈ V := by
  obtain ⟨n,U,hu,h⟩ := Moving.finitely hv
  exact ⟨n,fun y hy => h _ fun i hi => (hy i hi).symm ▸ mem_of_mem_nhds (hu i)⟩

/-- A single finite block works for every assignment of the first k entries. -/
theorem common_block {V : Set Column} (ho : IsOpen V) (hd : Dense V)
    (k : ℕ) : ∃ m ≥ k, ∃ w : Column, ∀ y, (∀ i, k ≤ i → i < m → y i = w i) → y ∈ V := by
  classical
  let pre (x : Column) : Fin k → Trit := fun i => x i.val
  have step (F : Finset (Fin k → Trit)) :
      ∃ m ≥ k, ∃ w : Column, ∀ y, pre y ∈ F →
        (∀ i, k ≤ i → i < m → y i = w i) → y ∈ V := by
    induction F using Finset.induction_on with
    | empty => exact ⟨k,le_rfl,fun _ => 0,by simp⟩
    | @insert r F _ ih =>
      obtain ⟨m,hm,w,hw⟩ := ih
      let v : Column := fun i => if hi : i < k then r ⟨i,hi⟩ else w i
      obtain ⟨x,hx,hx'⟩ := hd.inter_open_nonempty (PiNat.cylinder v m)
        (PiNat.isOpen_cylinder _ _ _) ⟨v,PiNat.self_mem_cylinder _ _⟩
      obtain ⟨n,hn⟩ := prefix_open (ho.mem_nhds hx')
      have he (i) (hi : i < m) : x i = v i := hx i hi
      refine ⟨m+n,by omega,x,?_⟩
      intro y hy h
      rcases Finset.mem_insert.mp hy with e|e
      · apply hn
        intro i hi
        by_cases h' : i < k
        · rw [he i (by omega)]
          exact (congrFun e ⟨i,h'⟩).trans (by simp [v,h'])
        · exact h i (by omega) (by omega)
      · exact hw _ e fun i hi hi' =>
          (h i hi (by omega)).trans ((he i hi').trans (dif_neg (by omega)))
  obtain ⟨m,hm,w,hw⟩ := step Finset.univ
  exact ⟨m,hm,w,fun y => hw y (Finset.mem_univ _)⟩

theorem protected_interval {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    {V : Set Column} (ho : IsOpen V) (hd : Dense V) (n : ℕ) :
    ∃ m > n, ∃ w : Column, ∀ y, (∀ j, b j ∈ Ico n m → y j = w j) → y ∈ V := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hb.eventually (eventually_ge_atTop n))
  obtain ⟨l,_,w,hw⟩ := common_block ho hd k
  obtain ⟨c,hc⟩ := ((finite_Iio l).image b).bddAbove
  refine ⟨n+c+1,by omega,w,fun y hy => hw y ?_⟩
  intro i hi hi'
  exact hy i ⟨hk _ hi,lt_of_le_of_lt (hc (mem_image_of_mem b hi')) (by omega)⟩

def Interval (u : ℕ → ℕ) (k : ℕ) := Ico (u k) (u (k+1))

theorem interval_unique {u} (h : StrictMono u) {i j k : ℕ}
    (hi : k ∈ Interval u i) (hj : k ∈ Interval u j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact (hi.2.not_ge ((h.monotone e).trans hj.1)).elim
  · exact e
  · exact (hj.2.not_ge ((h.monotone e).trans hi.1)).elim

theorem interval_cover {u : ℕ → ℕ} (h : StrictMono u) {k : ℕ} (hk : u 0 ≤ k) :
    ∃ j, k ∈ Interval u j := by
  have ex : ∃ i, k < u i := ⟨k+1,lt_of_lt_of_le (Nat.lt_succ_self _) (h.id_le _)⟩
  have hn : k < u (Nat.find ex) := Nat.find_spec ex
  have hp : Nat.find ex ≠ 0 := fun e => by rw [e] at hn; exact hn.not_ge hk
  refine ⟨Nat.find ex - 1, le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

end Construction
end Paper73
end
end

-- Adapted from Paper73/Table.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

structure Weights where
  w : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ w n
  anti : Antitone w

instance : CoeFun Weights (fun _ => ℕ → ℝ) := ⟨Weights.w⟩

def Weights.tail (u : Weights) : Weights :=
  ⟨fun i => u (i+1),fun _ => u.nonneg _,fun _ _ h => u.anti (Nat.succ_le_succ h)⟩

def Weights.flat (a : ℝ) (ha : 0 ≤ a) : Weights :=
  ⟨fun _ => a,fun _ => ha,antitone_const⟩

def Weights.unit : Weights := .flat 1 zero_le_one

namespace Table
inductive Phase
  | C | D
  deriving DecidableEq

open Phase
def entry : Phase → Trit → ℝ × ℝ × Phase
  | C, 0 => (0, 1/2, C)
  | C, 1 => (1/2, -1/2, C)
  | C, 2 => (-1, 1/2, D)
  | D, 0 => (0, 0, C)
  | D, _ => (1, -1, C)

def first (s : Phase) (d : Trit) := (entry s d).1
def scale (s : Phase) (d : Trit) := (entry s d).2.1
def step (s : Phase) (d : Trit) := (entry s d).2.2

def drop {X : Type} (z : ℕ → X) := fun n => z (n+1)
def coeff (s : Phase) (v : Column) : ℕ → ℝ
  | 0 => first s (v 0)
  | n+1 => scale s (v 0) * coeff (step s (v 0)) (drop v) n

def size : Phase → ℝ
  | C => 1
  | D => 3/2

theorem size_pos (s) : 0 < size s := by cases s <;> norm_num [size]

theorem first_bound (s t) : |first s t| ≤ 1 := by
  cases s <;> fin_cases t <;> norm_num [first,entry]

theorem factor (s t) : |scale s t| * size (step s t) ≤ size s * (3/4) := by
  cases s <;> fin_cases t <;> norm_num [scale,step,entry,size]

theorem coeff_bound (s v n) : |coeff s v n| ≤ size s * (3/4)^n := by
  induction n generalizing s v with
  | zero =>
    rw [coeff,pow_zero,mul_one]
    exact (first_bound _ _).trans (by cases s <;> norm_num [size])
  | succ n ih =>
    rw [coeff,abs_mul]
    refine (mul_le_mul_of_nonneg_left (ih _ _) (abs_nonneg _)).trans ?_
    rw [← mul_assoc,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor _ _) (by positivity)

theorem coeff_prefix {s : Phase} {x y : Column} {n} (h : ∀ i ≤ n, x i = y i) :
    coeff s x n = coeff s y n := by
  induction n generalizing x y s with
  | zero => rw [coeff,coeff,h _ le_rfl]
  | succ n ih =>
    rw [coeff,coeff,h _ (Nat.zero_le _),ih (x := drop x) (y := drop y) (fun i hi => h _ (by omega))]

theorem continuous_coeff (s n) : Continuous (fun v => coeff s v n) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  refine (continuousAt_const (y := coeff s v n)).congr_of_eventuallyEq ?_
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => Trit) v (n+1)).mem_nhds
    (PiNat.self_mem_cylinder _ _)] with x hx
  exact coeff_prefix fun i hi => hx _ (Nat.lt_succ_of_le hi)

def major (s : Phase) (u : Weights) (n : ℕ) := (u 0 * size s) * (3/4)^n

theorem major_sum (s u) : Summable (major s u) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left _

theorem major_bound (s : Phase) (u : Weights) (v : Column) (n : ℕ) :
    ‖u n * coeff s v n‖ ≤ major s u n := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (u.nonneg n),major,mul_assoc]
  exact mul_le_mul (u.anti (Nat.zero_le _)) (coeff_bound _ _ _) (abs_nonneg _) (u.nonneg _)

theorem summable (s : Phase) (u : Weights) (v : Column) :
    Summable (fun n => u n * coeff s v n) :=
  Summable.of_norm_bounded (major_sum s u) (major_bound s u v)

def total (s : Phase) (u : Weights) (v : Column) := ∑' n, u n * coeff s v n

theorem continuous_total (s : Phase) (u : Weights) : Continuous (total s u) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_coeff s n))
    (major_sum _ _) (fun n v => major_bound s u v n)

theorem unfold_total (s : Phase) (u : Weights) (v : Column) :
    total s u v = u 0 * first s (v 0) +
      scale s (v 0) * total (step s (v 0)) u.tail (drop v) := by
  unfold total
  rw [(summable s u v).tsum_eq_zero_add,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [coeff]
  change u (n+1) * _ = scale _ _ * (u (n+1) * _)
  ring

end Table

end Construction
end Paper73
end
end

-- Adapted from Paper73/Bounds.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

namespace Table
open Phase

def lower : Phase → ℝ
  | C => -1
  | D => 0

def upper : Phase → ℝ
  | C => 1
  | D => 2

def band (s) (a : ℝ) := Icc (a * lower s) (a * upper s)

theorem zero_mem (s) {a} (ha : 0 ≤ a) : 0 ∈ band s a := by
  cases s <;> simp [band,lower,upper,ha]

def sharp (s) (a b : ℝ) := Icc (a * lower s) ((a+b)/2 * upper s)

theorem widen {s} {a b y : ℝ} (h : b ≤ a) (hy : y ∈ sharp s a b) :
    y ∈ band s a := by
  refine ⟨hy.1,hy.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by cases s <;> norm_num [upper])

theorem next_bound {s : Phase} {t : Trit} {a b y : ℝ} (hb : 0 ≤ b) (h : b ≤ a)
    (hy : y ∈ band (step s t) b) :
    a * first s t + scale s t * y ∈ sharp s a b := by
  cases s <;> fin_cases t <;>
    norm_num [band,sharp,step,first,scale,entry,lower,upper] at hy ⊢ <;>
    (try constructor) <;> linarith

def partialSum (s : Phase) (u : Weights) (v : Column) (n : ℕ) :=
  ∑ k ∈ Finset.range n, u k * coeff s v k

theorem partial_succ (s u v n) :
    partialSum s u v (n+1) = u.w 0 * first s (v 0) +
      scale s (v 0) * partialSum (step s (v 0)) u.tail (drop v) n := by
  unfold partialSum
  rw [Finset.sum_range_succ',add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff]
  change u (i+1) * _ = scale _ _ * (u (i+1) * _)
  ring

theorem partial_bound (s : Phase) (u : Weights) (v : Column) (n : ℕ) :
    partialSum s u v n ∈ band s (u 0) := by
  induction n generalizing s u v with
  | zero => simpa [partialSum] using zero_mem s (u.nonneg 0)
  | succ n ih =>
    rw [partial_succ]
    have h : u.tail 0 ≤ u 0 := u.anti (Nat.zero_le _)
    exact widen h (next_bound (u.nonneg 1) h (ih _ u.tail _))

theorem total_bound (s : Phase) (u : Weights) (v : Column) :
    total s u v ∈ band s (u 0) :=
  isClosed_Icc.mem_of_tendsto (summable s u v).hasSum.tendsto_sum_nat
    (Eventually.of_forall (partial_bound s u v))

theorem exact_bound (s : Phase) (u : Weights) (v : Column) :
    total s u v ∈ sharp s (u 0) (u 1) := by
  rw [unfold_total]
  exact next_bound (u.nonneg _) (u.anti (Nat.zero_le 1)) (total_bound _ u.tail _)

theorem C_abs (u : Weights) (v : Column) : |total C u v| ≤ u 0 := by
  simpa [band,lower,upper,abs_le] using total_bound C u v

def pattern (s : Phase) (high : Bool) : Column :=
  if high then pt [1,2,0] (fun _ => 0) else
    match s with
    | C => pt [2,0] (fun _ => 0)
    | D => fun _ => 0

theorem D_zero (u : Weights) {v : Column} (h : v 0 = 0) : total D u v = 0 := by
  rw [unfold_total,h]
  norm_num [first,scale,entry]

theorem C_min (u : Weights) {v : Column} (h : v 0 = 2) (h' : v 1 = 0) :
    total C u v = -u 0 := by
  rw [unfold_total,h]
  change u 0 * (-1) + 1/2 * total D _ _ = _
  rw [D_zero _ h']
  ring

theorem attains (s : Phase) (u : Weights) (b : Bool) (v : Column)
    (hv : ∀ i < 3, v i = pattern s b i) :
    total s u v = if b then (u 0 + u 1)/2 * upper s else u 0 * lower s := by
  cases b with
  | false =>
    cases s with
    | C => rw [C_min _ (hv 0 (by decide)) (hv 1 (by decide))]; simp [lower]
    | D => rw [D_zero _ (hv 0 (by decide))]; simp [lower]
  | true =>
    have h : v 0 = 1 := hv 0 (by decide)
    have h₁ : drop v 0 = 2 := hv 1 (by decide)
    have h₂ : drop v 1 = 0 := hv 2 (by decide)
    have h' := C_min u.tail h₁ h₂
    rw [unfold_total,h]
    cases s <;> norm_num [step,scale,entry,first,upper,h',show u.tail 0 = u 1 from rfl]
    ring

theorem extreme (s : Phase) (u : Weights) (a : ℝ) :
    ∃ v : Column, ∀ y, (∀ i < 3, y i = v i) →
      ∀ z, a * total s u z ≤ a * total s u y := by
  rcases le_total 0 a with ha|ha
  · refine ⟨pattern s true,fun y hy z => mul_le_mul_of_nonneg_left ?_ ha⟩
    rw [attains s u true y hy]
    exact (exact_bound _ _ _).2
  · refine ⟨pattern s false,fun y hy z => mul_le_mul_of_nonpos_left ?_ ha⟩
    rw [attains s u false y hy]
    exact (exact_bound _ _ _).1

end Table

end Construction
end Paper73
end
end

-- Adapted from Paper73/Intervals.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

namespace Table
open Phase

theorem preimage {s : Phase} {y : ℝ} (hy : y ∈ band s 1) :
    ∃ t z, z ∈ band (step s t) 1 ∧ y = first s t + scale s t * z := by
  cases s with
  | C =>
    norm_num [band,lower,upper] at hy
    rcases le_total y 0 with h|h
    · refine ⟨2,2*(y+1),?_,?_⟩ <;>
        norm_num [step,entry,band,first,scale,lower,upper] <;> (try constructor) <;> linarith
    · refine ⟨1,1-2*y,?_,?_⟩ <;>
        norm_num [step,entry,band,first,scale,lower,upper] <;> (try constructor) <;> linarith
  | D =>
    norm_num [band,lower,upper] at hy
    refine ⟨1,1-y,?_,?_⟩ <;>
      (norm_num [step,entry,band,first,scale,lower,upper]; try constructor) <;> linarith

theorem approximate (n : ℕ) {s : Phase} {y : ℝ} (hy : y ∈ band s 1) :
    ∃ v : Column, |total s .unit v - y| ≤ 2 * size s * (3/4)^n := by
  induction n generalizing s y with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    have h : total s .unit (fun _ => 0) ∈ band s 1 := total_bound s .unit (fun _ => 0)
    cases s <;> norm_num [band,size,lower,upper,abs_le] at hy h ⊢ <;> constructor <;> linarith
  | succ n ih =>
    obtain ⟨t,z,hz,rfl⟩ := preimage hy
    obtain ⟨w,hw⟩ := ih hz
    refine ⟨pt [t] w,?_⟩
    rw [unfold_total]
    change |1*first s t + scale s t * total (step s t) .unit w - _| ≤ _
    rw [one_mul,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_right (factor s t)
      (show 0 ≤ 2*(3/4:ℝ)^n by positivity)
    rw [pow_succ]
    linarith

theorem full (s) : range (total s .unit) = band s 1 := by
  apply Subset.antisymm
  · rintro _ ⟨v,rfl⟩
    exact total_bound s .unit v
  intro y hy
  have hc := (isCompact_range (continuous_total s .unit)).isClosed
  rw [← hc.closure_eq,Metric.mem_closure_iff]
  intro ε he
  have ht : Tendsto (fun n : ℕ => 2 * size s * (3/4:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).const_mul (2 * size s)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  obtain ⟨v,hv⟩ := approximate n hy
  exact ⟨_,mem_range_self v,by rw [dist_comm,Real.dist_eq]; exact hv.trans_lt hn⟩

theorem commonZero (s t) :
    ∃ z ∈ band (step s t) 1, first s t + scale s t * z = 0 := by
  cases s <;> fin_cases t
  · exact ⟨0,zero_mem _ zero_le_one,by norm_num [first,scale,entry]⟩
  · exact ⟨1,by norm_num [step,entry,band,lower,upper],by norm_num [first,scale,entry]⟩
  · exact ⟨2,by norm_num [step,entry,band,lower,upper],by norm_num [first,scale,entry]⟩
  · exact ⟨0,zero_mem _ zero_le_one,by norm_num [first,scale,entry]⟩
  · exact ⟨1,by norm_num [step,entry,band,lower,upper],by norm_num [first,scale,entry]⟩
  · exact ⟨1,by norm_num [step,entry,band,lower,upper],by norm_num [first,scale,entry]⟩

end Table

end Construction
end Paper73
end
end

-- Adapted from Paper73/Frames.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

namespace Table
open Phase

def WeightsRest (u : Weights) (k : ℕ) : Weights :=
  ⟨fun i => u (k+i),fun _ => u.nonneg _,fun _ _ h => u.anti (Nat.add_le_add_left h _)⟩

def rest {A : Type} (v : ℕ → A) (k : ℕ) := fun i => v (k+i)

def status (s : Phase) (v : Column) : ℕ → Phase
  | 0 => s
  | n+1 => step (status s v n) (v n)

def gain (s : Phase) (v : Column) : ℕ → ℝ
  | 0 => 1
  | n+1 => gain s v n * scale (status s v n) (v n)

theorem status_tail (s v n) : status s v (n+1) = status (step s (v 0)) (drop v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [status,ih,status]; rfl

theorem gain_tail (s v n) :
    gain s v (n+1) = scale s (v 0) * gain (step s (v 0)) (drop v) n := by
  induction n with
  | zero => simp [gain,status]
  | succ n ih =>
    rw [gain,ih,status_tail,gain,mul_assoc]
    rfl

theorem coeff_eq (s v n) :
    coeff s v n = gain s v n * first (status s v n) (v n) := by
  induction n generalizing s v with
  | zero => simp [coeff,gain,status]
  | succ n ih =>
    rw [coeff,ih,gain_tail,status_tail,mul_assoc]
    rfl

theorem contraction (s v n) :
    |gain s v n| * size (status s v n) ≤ size s * (3/4)^n := by
  induction n with
  | zero => simp [gain,status]
  | succ n ih =>
    rw [gain,status,abs_mul,mul_assoc,pow_succ]
    apply (mul_le_mul_of_nonneg_left (factor (status s v n) (v n)) (abs_nonneg (gain s v n))).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 3/4)

theorem expand (s u v n) :
    total s u v = partialSum s u v n +
      gain s v n * total (status s v n) (WeightsRest u n) (rest v n) := by
  induction n with
  | zero =>
    have hu : WeightsRest u 0 = u := by
      cases u
      simp [WeightsRest]
    have hv : rest v 0 = v := by funext i; simp [rest]
    simp [partialSum,hu,status,gain,hv]
  | succ n ih =>
    have hu : (WeightsRest u n).tail = WeightsRest u (n+1) := by
      unfold Weights.tail WeightsRest
      congr 1
      funext i
      simp [Nat.add_comm,Nat.add_left_comm]
    have hv : drop (rest v n) = rest v (n+1) := by
      funext i
      simp [rest,drop,Nat.add_comm,Nat.add_left_comm]
    rw [ih,unfold_total (status s v n),hu,hv]
    unfold partialSum
    rw [Finset.sum_range_succ,coeff_eq,gain,status]
    simp only [show (WeightsRest u n) 0 = u n from rfl, show rest v n 0 = v n from rfl]
    ring

theorem initial {v w : Column} {n : ℕ} (h : ∀ i < n, v i = w i) (s u) :
    status s v n = status s w n ∧ gain s v n = gain s w n ∧
    partialSum s u v n = partialSum s u w n := by
  induction n with
  | zero => simp [status,gain,partialSum]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun i hi => h i (by omega))
    refine ⟨by rw [status,status,h₁,h _ (by omega)],by rw [gain,gain,h₁,h₂,h _ (by omega)],?_⟩
    unfold partialSum
    exact Finset.sum_congr rfl fun j hj => by
      have e := Finset.mem_range.mp hj
      rw [coeff_prefix (x := v) (y := w) (n := j) (fun i hi => h i (by omega))]

theorem tail_estimate (s : Phase) (u : Weights) (v : Column) (n : ℕ) :
    |total s u v - partialSum s u v n| ≤ 2*u 0*(size s*(3/4)^n) := by
  have h (t : Phase) (r : Weights) (x : Column) :
      |total t r x| ≤ 2 * r 0 * size t := by
    have he := total_bound t r x
    have hp := r.nonneg 0
    cases t <;> norm_num [band,size,lower,upper,abs_le] at he ⊢ <;> constructor <;> linarith
  rw [expand s u v n,add_sub_cancel_left,abs_mul]
  apply (mul_le_mul_of_nonneg_left (h _ _ _) (abs_nonneg _)).trans
  have e : WeightsRest u n 0 ≤ u 0 := u.anti (Nat.zero_le _)
  have h₁ := mul_le_mul e (contraction s v n)
    (mul_nonneg (abs_nonneg _) (size_pos _).le) (u.nonneg _)
  linarith

end Table

end Construction
end Paper73
end
end

-- Adapted from Paper73/Columns.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

theorem avoid_one {u : ℕ → ℕ} (h : StrictMono u) :
    ∃ A ∈ hyperfilter ℕ, (∀ j ∈ A, u 0 ≤ j) ∧
      ∀ n, ∃ k, k/2 = n ∧ ∀ j ∈ Interval u k, j ∉ A := by
  let B (p : ℕ) := {j | ∃ k, k % 2 = p ∧ j ∈ Interval u k}
  have hh : ∀ᶠ j in atTop, j ∈ B 0 ∨ j ∈ B 1 := by
    filter_upwards [eventually_ge_atTop (u 0)] with j hj
    obtain ⟨k,hk⟩ := interval_cover h hj
    rcases Nat.mod_two_eq_zero_or_one k with e|e
    · exact .inl ⟨k,e,hk⟩
    · exact .inr ⟨k,e,hk⟩
  obtain ⟨p,hp,hp'⟩ : ∃ p < 2, B p ∈ hyperfilter ℕ :=
    (alternate hh).elim (fun e => ⟨0,by decide,e⟩) (fun e => ⟨1,by decide,e⟩)
  refine ⟨B p,hp',?_,?_⟩
  · rintro j ⟨k,_,hk⟩
    exact (h.monotone (Nat.zero_le _)).trans hk.1
  · intro n
    refine ⟨2*n+(1-p),by omega,?_⟩
    rintro j hj ⟨k,hk,hk'⟩
    have := interval_unique h hj hk'
    omega

/-- A meagre set cannot block arbitrary assignments on all blocks outside
a member of the free ultrafilter. -/
theorem outside {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    {M V : Set Column} (hm : IsMeagre M) (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ A ∈ hyperfilter ℕ, ∃ w : Column, ∀ y,
      (∀ j, b j ∉ A → y j = w j) → y ∈ V ∧ y ∉ M := by
  classical
  obtain ⟨S,hs,hd,hsc,hsub⟩ := mem_residual_iff.mp hm
  obtain ⟨G,hG⟩ := (hsc.insert Set.univ).exists_eq_range (insert_nonempty _ _)
  have good (k : ℕ) : IsOpen (G k) ∧ Dense (G k) := by
    have hg : G k ∈ insert Set.univ S := by rw [hG]; exact mem_range_self _
    rcases hg with e|e
    · rw [e]; exact ⟨isOpen_univ,dense_univ⟩
    · exact ⟨hs _ e,hd _ e⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨l,hl⟩ := prefix_open (ho.mem_nhds hx)
  obtain ⟨c,hc⟩ := ((finite_Iio l).image b).bddAbove
  choose endAt gt w hw using fun k n : ℕ =>
    protected_interval hb (good (k/2)).1 (good (k/2)).2 n
  let u : ℕ → ℕ := Nat.rec (c+1) (fun k v => endAt k v)
  have hu : StrictMono u := strictMono_nat_of_lt_succ (fun k => gt k (u k))
  obtain ⟨A,hA,hmn,hmiss⟩ := avoid_one hu
  let z : Column := fun j =>
    if h : ∃ k, b j ∈ Interval u k then w h.choose (u h.choose) j else x j
  have eq (j k : ℕ) (hk : b j ∈ Interval u k) : z j = w k (u k) j := by
    have he : ∃ i, b j ∈ Interval u i := ⟨k,hk⟩
    rw [show z j = _ from dif_pos he, interval_unique hu he.choose_spec hk]
  refine ⟨A,hA,z,fun y hy => ⟨hl _ ?_,hsub ?_⟩⟩
  · intro j hj
    have hj' : b j < u 0 := Nat.lt_succ_of_le (hc (mem_image_of_mem b hj))
    have h : ¬ ∃ k, b j ∈ Interval u k := by
      rintro ⟨k,hk⟩
      exact hj'.not_ge ((hu.monotone (Nat.zero_le _)).trans hk.1)
    rw [hy j (fun e => hj'.not_ge (hmn _ e))]
    exact dif_neg h
  · apply mem_sInter.mpr
    intro s h
    have e : s ∈ range G := by rw [← hG]; exact .inr h
    obtain ⟨n,rfl⟩ := e
    obtain ⟨k,hk,hk'⟩ := hmiss n
    rw [← hk]
    exact hw k (u k) y fun j hj => (hy j (hk' _ hj)).trans (eq j k hj)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Matrix.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

namespace Rows

abbrev Label (n : ℕ) := Fin n → Bool
abbrev Block (n : ℕ) := (Label n → Trit) × (Label n → Bool)
abbrev Pairs := Σ n : ℕ, Block n

def index : ℕ ≃ Pairs := Classical.choice inferInstance
def block (j : ℕ) := (index j).1

theorem large_block : Tendsto block atTop atTop := by
  have h : TendstoCofinite block := by
    rw [tendstoCofinite_iff_finite_preimage_singleton]
    intro t
    refine (finite_range (fun x : Block t => index.symm ⟨t,x⟩)).subset ?_
    intro i hi
    have he : (index i).1 = t := hi
    subst t
    exact ⟨(index i).2,index.symm_apply_apply i⟩
  rw [← Nat.cofinite_eq_atTop]
  exact h.tendsto_cofinite

def nodeCode : Word ↪ Bits := by
  have h : #Word ≤ #Bits := by
    rw [mk_list_eq_max,tip_card,bits_card,max_eq_right aleph0_le_continuum]
  exact (Cardinal.le_def _ _ |>.mp h).some

def trunc (n : ℕ) (a : Bits) : Label n := fun i => a i.val
def signs (j : ℕ) (s : Bits) := (index j).2.2 (trunc (block j) s)

def Data := {A : Set ℕ // A ∈ hyperfilter ℕ} × Column
instance : Nonempty Data := ⟨(⟨Set.univ,univ_mem⟩,fun _ => 0)⟩
def payload : Data ↪ Tip := by
  have h : #Data ≤ #Tip := by
    rw [tip_card]
    exact prod_bound (mk_set_le _ |>.trans mk_set_nat.le)
      (seq_bound (mk_le_aleph0.trans aleph0_le_continuum))
  exact (Cardinal.le_def _ _ |>.mp h).some

def datum (p : Word) : Data :=
  Function.invFun payload (p.getLast?.getD default)

theorem datum_at (p : Word) (d : Data) : datum (p ++ [payload d]) = d := by
  simp [datum,Function.leftInverse_invFun payload.injective d]

def symbol (j : ℕ) (p : Word) : Trit :=
  open Classical in
  if block j ∈ (datum p).1.val then (index j).2.1 (trunc (block j) (nodeCode p))
  else (datum p).2 j

def column (p : Word) (a : Tip) : Column := fun j => symbol j (p ++ [a])

theorem category (p : Word) {V : Set Column} (ho : IsOpen V) (hn : V.Nonempty) :
    ¬ IsMeagre (V ∩ range (column p)) := by
  intro hm
  obtain ⟨A,hA,x,hx⟩ := outside large_block hm ho hn
  let d : Data := (⟨A,hA⟩,x)
  obtain ⟨h,h'⟩ := hx (column p (payload d)) (by
    intro j hj
    unfold column symbol
    rw [datum_at,if_neg (show block j ∉ (d.1.val : Set ℕ) from hj)])
  exact h' ⟨h,mem_range_self _⟩

theorem separate {a b : Bits} (h : a ≠ b) :
    ∀ᶠ n in (hyperfilter ℕ).toFilter, trunc n a ≠ trunc n b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop i)] with n hn
  exact fun e => hi (congrFun e ⟨i,hn⟩)

theorem finite (S : Set Word) (hS : S.Finite) :
    ∀ᶠ n in (hyperfilter ℕ).toFilter,
      ∀ (f : Word → Trit) (g : Label n → Bool), ∃ j, block j = n ∧
        (∀ p ∈ S, symbol j p = f p) ∧ ∀ a, signs j a = g (trunc n a) := by
  classical
  have good : ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ p ∈ S, n ∈ (datum p).1.val :=
    hS.eventually_all.mpr fun p _ => (datum p).1.property
  have diff : ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ p ∈ S, ∀ q ∈ S,
      p ≠ q → trunc n (nodeCode p) ≠ trunc n (nodeCode q) := by
    refine hS.eventually_all.mpr fun p _ => hS.eventually_all.mpr fun q _ => ?_
    by_cases he : p = q
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (separate (nodeCode.injective.ne he)).mono fun _ h _ => h
  filter_upwards [good,diff] with n hg hd
  intro f g
  let e : S → Label n := fun p => trunc n (nodeCode p.val)
  have he : Function.Injective e := by
    intro p q hp
    exact Subtype.ext (by_contra fun h => hd p p.property q q.property h hp)
  let F := Function.extend e (fun p => f p.val) (fun _ => (0 : Trit))
  obtain ⟨j,hj⟩ := index.surjective ⟨n,F,g⟩
  have hj' : block j = n := congrArg Sigma.fst hj
  refine ⟨j,hj',?_,?_⟩
  · intro p hp
    rw [symbol,if_pos (show block j ∈ (datum p).1.val by rw [hj']; exact hg p hp)]
    unfold block
    rw [hj]
    exact he.extend_apply (fun z => f z.val) (fun _ => (0 : Trit)) ⟨p,hp⟩
  · intro a
    unfold signs block
    rw [hj]
end Rows

end Construction
end Paper73
end
end

-- Adapted from Paper73/Profiles.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

abbrev Display := Word → Trit
abbrev Profile := C(Display, ℝ)

/-- u n is the weight at depth n+1. The root has weight one. -/
structure Rep where
  path : Path
  u : Weights
  bound : u 0 ≤ 1

def node (p : Path) (n : ℕ) := headList p (n+1)

@[simp] theorem node_len (p n) : (node p n).length = n+1 := headList_length _ _

theorem node_same {p q : Path} {n} (h : node p n = node q n) {i} (hi : i ≤ n) :
    p i = q i := (headList_eq.mp (show headList q (n+1) = headList p (n+1) from h.symm)) i (Nat.lt_succ_of_le hi)

theorem node_mono {p q : Path} {n} (h : node p n = node q n) {i} (hi : i ≤ n) :
    node p i = node q i := pre_congr fun _ h' => node_same h (by omega)

def tape (p : Path) (d : Display) : Column := fun i => d (node p i)

namespace Rep
variable (r : Rep)

theorem le_one (n) : r.u n ≤ 1 := (r.u.anti (Nat.zero_le n)).trans r.bound

def profile : Profile :=
  ⟨fun d => total C r.u (tape r.path d),
    (continuous_total _ _).comp (continuous_pi fun i => continuous_apply (node r.path i))⟩

theorem eval (d : Display) : r.profile d = total C r.u (tape r.path d) := rfl

theorem bound_all (d : Display) : |r.profile d| ≤ r.u 0 := C_abs _ _

def atNode (n : ℕ) (p : Word) := open Classical in
  if node r.path n = p then r.u n else (0 : ℝ)

theorem atNode_self (n : ℕ) : r.atNode n (node r.path n) = r.u n := by simp [atNode]

theorem atNode_bounds (n : ℕ) (p : Word) :
    0 ≤ r.atNode n p ∧ r.atNode n p ≤ r.u n := by
  unfold atNode
  split <;> simp [r.u.nonneg]

end Rep

def probe (n : ℕ) (F : Word → Prop) : Display := open Classical in
  fun u => if u.length = n+1 ∧ F u then 1 else 0

theorem C_blank (u : Weights) : total C u (fun _ => 0) = 0 := by
  have hc (s n) : coeff s (fun _ => 0) n = 0 := by
    induction n generalizing s with
    | zero => cases s <;> rfl
    | succ n ih =>
      rw [coeff]
      change _ * coeff _ (fun _ => 0) n = _
      rw [ih,mul_zero]
  simp [total,hc]

theorem isolated_test (u : Weights) (n : ℕ) :
    2^(n+1) * total C u (fun i => if i = n then 1 else 0) = u n := by
  induction n generalizing u with
  | zero =>
    rw [unfold_total]
    have e : drop (fun i : ℕ => if i = 0 then (1 : Trit) else 0) = fun _ => 0 := by
      funext i; simp [drop]
    rw [e]
    norm_num [first,scale,step,entry,C_blank]
    ring
  | succ n ih =>
    have e : drop (fun i : ℕ => if i = n+1 then (1 : Trit) else 0) =
        fun i => if i = n then 1 else 0 := by funext i; simp [drop]
    rw [unfold_total,e,if_neg (Nat.succ_ne_zero _).symm]
    change 2^(n+1+1) * (u 0 * 0 + 1/2 * total C u.tail _) = u.tail n
    rw [← ih u.tail,pow_succ]
    ring

theorem test (r : Rep) (n : ℕ) (F : Word → Prop) [DecidablePred F] :
    2^(n+1) * r.profile (probe n F) = if F (node r.path n) then r.u n else 0 := by
  classical
  rw [Rep.eval]
  split
  next h =>
    have he : tape r.path (probe n F) = fun i => if i = n then 1 else 0 := by
      funext i
      by_cases hi : i = n
      · subst i; simp [tape,probe,h]
      · simp [tape,probe,hi]
    rw [he,isolated_test]
  next h =>
    have he : tape r.path (probe n F) = fun _ => 0 := by
      funext i
      by_cases hi : i = n
      · subst i; simp [tape,probe,h]
      · simp [tape,probe,hi]
    rw [he,C_blank,mul_zero]

def weight (n : ℕ) (f : Profile) := 2^(n+1) * f (probe n (fun _ => True))
def entryAt (n : ℕ) (p : Word) (f : Profile) := 2^(n+1) * f (probe n (· = p))

@[simp] theorem Rep.weight (r : Rep) (n) : weight n r.profile = r.u n := by
  simp [Construction.weight,test]

@[simp] theorem Rep.entry (r : Rep) (n p) : entryAt n p r.profile = r.atNode n p := by
  classical
  simp [entryAt,test,atNode]

theorem probe_dist (n : ℕ) (d : Display) (f g : Profile) :
    |2^(n+1) * f d - 2^(n+1) * g d| ≤ 2^(n+1) * dist f g := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^(n+1)),← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by positivity)

theorem coordinate (r t : Rep) (n : ℕ) (p : Word) :
    |r.atNode n p - t.atNode n p| ≤ 2^(n+1) * dist r.profile t.profile ∧
    |r.u n - t.u n| ≤ 2^(n+1) * dist r.profile t.profile := by
  rw [← r.entry,← t.entry,← r.weight,← t.weight]
  exact ⟨probe_dist _ _ _ _,probe_dist _ _ _ _⟩

end Construction
end Paper73
end
end

-- Adapted from Paper73/WeightLimit.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

theorem weight_cont (n : ℕ) : Continuous (weight n) :=
  continuous_const.mul (continuous_eval_const _)

theorem entry_cont (n : ℕ) (p : Word) : Continuous (entryAt n p) :=
  continuous_const.mul (continuous_eval_const _)

theorem same_tape {p q : Path} {n : ℕ} (h : node p n = node q n) (d : Display) :
    coeff C (tape p d) n = coeff C (tape q d) n :=
  coeff_prefix fun _ hi => congrArg d (node_mono h hi)

theorem same_profile {x y : Rep} (h : ∀ i, x.u i = y.u i)
    (he : ∀ i, 0 < x.u i → node x.path i = node y.path i) :
    x.profile = y.profile := by
  ext d
  apply tsum_congr
  intro i
  rw [← h i]
  rcases (x.u.nonneg i).eq_or_lt with h₀|h₀
  · simp [← h₀]
  · rw [same_tape (he i h₀)]

variable {r : ℕ → Rep} {f : Profile}

theorem weight_limit (h : Tendsto (fun k => (r k).profile) atTop (𝓝 f)) (n) :
    Tendsto (fun k => (r k).u n) atTop (𝓝 (weight n f)) := by
  simpa only [Function.comp_def,Rep.weight] using ((weight_cont n).tendsto f).comp h

theorem node_limit (h : Tendsto (fun k => (r k).profile) atTop (𝓝 f))
    (n : ℕ) (hn : 0 < weight n f) :
    ∃ p, ∀ᶠ k in atTop, node (r k).path n = p := by
  have h₁ := (weight_limit h n).eventually
    (lt_mem_nhds (show weight n f / 2 < weight n f by linarith))
  have h₂ : Tendsto (fun k => 2^(n+1) * dist (r k).profile f) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp h).const_mul ((2:ℝ)^(n+1))
  have h₃ := h₂.eventually (gt_mem_nhds (show 0 < weight n f / 4 by linarith))
  obtain ⟨m,hm,hm'⟩ := (h₁.and h₃).exists
  refine ⟨node (r m).path n,?_⟩
  filter_upwards [h₃] with k hk
  by_contra hn'
  have hc := (coordinate (r k) (r m) n (node (r m).path n)).1
  rw [Rep.atNode_self,Rep.atNode,if_neg hn',zero_sub,abs_neg,abs_of_nonneg ((r m).u.nonneg _)] at hc
  have hd := mul_le_mul_of_nonneg_left (dist_triangle_right (r k).profile (r m).profile f)
    (show 0 ≤ (2:ℝ)^(n+1) by positivity)
  change weight n f / 2 < (r m).u n at hm
  change (2:ℝ)^(n+1)*dist (r k).profile f < weight n f/4 at hk
  change (2:ℝ)^(n+1)*dist (r m).profile f < weight n f/4 at hm'
  linarith

theorem limit_path (h : Tendsto (fun k => (r k).profile) atTop (𝓝 f)) :
    ∃ p : Path, ∀ n, 0 < weight n f → ∀ᶠ k in atTop, node (r k).path n = node p n := by
  have pick (i) : ∃ a : Tip, 0 < weight i f → ∀ᶠ k in atTop, (r k).path i = a := by
    by_cases hi : 0 < weight i f
    · obtain ⟨v,hv⟩ := node_limit h i hi
      obtain ⟨m,hm⟩ := hv.exists
      exact ⟨(r m).path i,fun _ => hv.mono fun k hk =>
        node_same (hk.trans hm.symm) le_rfl⟩
    · exact ⟨default,fun e => (hi e).elim⟩
  choose p hp using pick
  refine ⟨p,fun n hn => ?_⟩
  have hall : ∀ᶠ k in atTop, ∀ i ∈ Iio (n+1), (r k).path i = p i := by
    apply (finite_Iio _).eventually_all.mpr
    intro i hi
    exact hp i (hn.trans_le (le_of_tendsto_of_tendsto' (weight_limit h n)
      (weight_limit h i) (fun k => (r k).u.anti (Nat.le_of_lt_succ hi))))
  exact hall.mono fun k hk => pre_congr hk

theorem term_limit (h : Tendsto (fun k => (r k).profile) atTop (𝓝 f))
    (p : Path) (n : ℕ)
    (hp : 0 < weight n f → ∀ᶠ k in atTop, node (r k).path n = node p n)
    (d : Display) :
    Tendsto (fun k => (r k).u n * coeff C (tape (r k).path d) n) atTop
      (𝓝 (weight n f * coeff C (tape p d) n)) := by
  have hu := weight_limit h n
  rcases (ge_of_tendsto' hu (fun k => (r k).u.nonneg n)).eq_or_lt with e|e
  · rw [← e,zero_mul]
    rw [← e] at hu
    have hz := hu.mul_const (size C * (3/4)^n)
    rw [zero_mul] at hz
    apply squeeze_zero_norm _ hz
    intro k
    simpa only [major,mul_assoc,Weights.flat] using major_bound C
      (.flat ((r k).u n) ((r k).u.nonneg n)) (tape (r k).path d) n
  · apply (hu.mul_const (coeff C (tape p d) n)).congr'
    filter_upwards [hp e] with k hk
    rw [same_tape hk]

theorem profiles_closed : IsClosed (range Rep.profile) := by
  apply IsSeqClosed.isClosed
  intro x f hx h
  choose r hr using hx
  have ht : Tendsto (fun k => (r k).profile) atTop (𝓝 f) := by simp_rw [hr]; exact h
  obtain ⟨p,hp⟩ := limit_path ht
  let u : Weights := ⟨fun n => weight n f,fun n =>
    ge_of_tendsto' (weight_limit ht n) fun k => (r k).u.nonneg _,
    fun i j hij => le_of_tendsto_of_tendsto' (weight_limit ht j)
      (weight_limit ht i) fun k => (r k).u.anti hij⟩
  let s : Rep := ⟨p,u,le_of_tendsto' (weight_limit ht 0) fun k => (r k).bound⟩
  refine ⟨s,?_⟩
  ext d
  let F := fun k n => (r k).u n * coeff C (tape (r k).path d) n
  have lim : Tendsto (fun k => (r k).profile d) atTop (𝓝 (s.profile d)) := by
    apply tendsto_tsum_of_dominated_convergence (f := F)
      (g := fun n => weight n f * coeff C (tape p d) n)
      (major_sum C .unit) (fun n => term_limit ht p n (hp n) d)
    refine Eventually.of_forall fun k n => ?_
    exact (major_bound C (r k).u _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (r k).bound (size_pos _).le)
        (by positivity))
  exact tendsto_nhds_unique lim ((continuous_eval_const d).tendsto f |>.comp ht)

instance : CompleteSpace (range Rep.profile) := profiles_closed.completeSpace_coe

end Construction
end Paper73
end
end

-- Adapted from Paper73/Truncate.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

def cap (n : ℕ) := (1/2:ℝ)^(n/2)
def tailBound (n : ℕ) := ∑' k, cap (k+n)
theorem cap_pos (n) : 0 < cap n := by unfold cap; positivity
theorem cap_sum : Summable cap := by
  have h := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  apply Summable.even_add_odd
  · simpa only [cap,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using h
  · simpa only [cap,show ∀ n : ℕ, (2*n+1)/2 = n from fun _ => by omega] using h

theorem tail_zero : Tendsto tailBound atTop (𝓝 0) := tendsto_sum_nat_add cap

theorem tail_pos (n) : 0 < tailBound n :=
  (summable_nat_add_iff n |>.mpr cap_sum).tsum_pos (fun _ => (cap_pos _).le) 0 (cap_pos _)

theorem two_factors (s : Phase) (a b : Trit) :
    |scale s a| * |scale (step s a) b| ≤ 1/2 := by
  cases s <;> fin_cases a <;> fin_cases b <;> norm_num [scale,step,entry]

theorem coeff_exact (s : Phase) (x : Column) (n) : |coeff s x n| ≤ cap n := by
  induction n using Nat.strong_induction_on generalizing s x with
  | h n ih =>
    match n with
    | 0 => exact first_bound _ _
    | 1 =>
      rw [coeff,abs_mul]
      have h : |scale s (x 0)| ≤ 1 := by
        generalize x 0 = t
        cases s <;> fin_cases t <;> norm_num [scale,entry]
      exact mul_le_one₀ h (abs_nonneg _) (first_bound _ _)
    | k+2 =>
      rw [coeff,coeff,abs_mul,abs_mul,← mul_assoc]
      have hc : cap (k+2) = 1/2 * cap k := by
        rw [cap,show (k+2)/2 = k/2+1 by omega,pow_succ']; rfl
      rw [hc]
      exact mul_le_mul (two_factors _ _ _) (ih k (by omega) _ _) (abs_nonneg _) (by norm_num)

def mask (n : ℕ) (d : Display) : Display := fun p => if p.length ≤ n then d p else 0

theorem coeff_mask (r : Rep) (d : Display) (n i : ℕ) :
    coeff C (tape r.path (mask n d)) i =
      if i < n then coeff C (tape r.path d) i else 0 := by
  split
  next h =>
    apply coeff_prefix
    intro j hj
    simp only [tape,mask,node_len,if_pos (show j+1 ≤ n by omega)]
  next h =>
    rw [coeff_eq]
    have hz : tape r.path (mask n d) i = 0 := by simp [tape,mask,show ¬ i+1 ≤ n by omega]
    rw [hz]
    have he (s) : first s 0 = 0 := by cases s <;> rfl
    rw [he,mul_zero]

def Rep.cut (r : Rep) (n : ℕ) : Rep :=
  ⟨r.path,⟨fun i => if i < n then r.u i else 0,
    fun i => by split <;> simp [r.u.nonneg],by
      intro i j hij
      dsimp only
      split
      next hj => rw [if_pos (lt_of_le_of_lt hij hj)]; exact r.u.anti hij
      next => split <;> simp [r.u.nonneg]⟩,by change (if 0 < n then r.u 0 else 0) ≤ 1; split; exact r.bound; norm_num⟩

theorem cut_eq (r : Rep) (n) (d : Display) :
    (r.cut n).profile d = r.profile (mask n d) := by
  rw [Rep.eval,Rep.eval]
  apply tsum_congr
  intro i
  rw [coeff_mask]
  change (if i < n then r.u i else 0) * coeff C (tape r.path d) i = _
  split <;> simp

theorem cut_partial (r : Rep) (n) (d : Display) :
    (r.cut n).profile d = partialSum C r.u (tape r.path d) n := by
  rw [cut_eq,Rep.eval,total,tsum_eq_sum (s := Finset.range n)]
  · exact Finset.sum_congr rfl fun i hi => by rw [coeff_mask,if_pos (Finset.mem_range.mp hi)]
  · intro i hi
    rw [coeff_mask,if_neg (mt Finset.mem_range.mpr hi),mul_zero]

theorem truncate (x y : Rep) (n : ℕ) :
    dist (x.cut n).profile (y.cut n).profile ≤ dist x.profile y.profile ∧
    dist (x.cut n).profile x.profile ≤ tailBound n := by
  constructor
  · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro d
    rw [cut_eq,cut_eq]
    exact ContinuousMap.dist_apply_le_dist _
  · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro d
    rw [cut_partial,Rep.eval,Real.dist_eq,abs_sub_comm,total,partialSum,
      ← (summable C x.u (tape x.path d)).sum_add_tsum_nat_add n,add_sub_cancel_left,
      ← Real.norm_eq_abs]
    have h := (summable_nat_add_iff n).mpr (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (major_bound C x.u (tape x.path d)) (major_sum _ _))
    refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_ (summable_nat_add_iff n |>.mpr cap_sum))
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (x.u.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (x.le_one _)).trans (coeff_exact _ _ _)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Extremes.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

namespace Rep

def Flat (r : Rep) := ∃ k, ∀ i ≥ k, r.u i = r.u k

def Diverge (r t : Rep) := r.path ≠ t.path ∨ (r.Flat ∧ t.Flat)

theorem Diverge.symm {r t : Rep} (h : r.Diverge t) : t.Diverge r :=
  h.imp Ne.symm And.symm

def Locked (r t : Rep) :=
  ∃ S : Set Word, S.Finite ∧ ∃ d : Display, ∀ e : Display, (∀ p ∈ S, e p = d p) →
    r.profile e - t.profile e = dist r.profile t.profile

theorem lift_bound {r t : Rep} {d : Display}
    (hd : r.profile d - t.profile d = dist r.profile t.profile)
    {e} (h : r.profile d - t.profile d ≤ r.profile e - t.profile e) :
    r.profile e - t.profile e = dist r.profile t.profile :=
  le_antisymm ((le_abs_self _).trans ((Real.dist_eq _ _).ge.trans
    (ContinuousMap.dist_apply_le_dist e))) (hd.ge.trans h)

def Seen (p : Path) (n : ℕ) := node p '' (Iio n)
theorem seen_finite (p n) : (Seen p n).Finite := (finite_Iio _).image _

theorem eval_match (r : Rep) {n : ℕ} {d e : Display}
    (he : ∀ i < n, e (node r.path i) = d (node r.path i)) :
    r.profile e = partialSum C r.u (tape r.path d) n +
      gain C (tape r.path d) n *
      total (status C (tape r.path d) n) (WeightsRest r.u n) (rest (tape r.path e) n) := by
  obtain ⟨h₁,h₂,h₃⟩ := initial (v := tape r.path e) (w := tape r.path d) he C r.u
  rw [eval,expand C r.u (tape r.path e) n,h₁,h₂,h₃]

theorem push_up (r : Rep) (d : Display) (n : ℕ) (a : ℝ) :
    ∃ v : Column, ∀ e : Display, (∀ i < n, e (node r.path i) = d (node r.path i)) →
      (∀ k < 3, e (node r.path (n+k)) = v k) → a * r.profile d ≤ a * r.profile e := by
  obtain ⟨v,hv⟩ := extreme (status C (tape r.path d) n) (WeightsRest r.u n)
    (a * gain C (tape r.path d) n)
  refine ⟨v,fun e he h => ?_⟩
  have h' := hv (rest (tape r.path e) n) h (rest (tape r.path d) n)
  rw [r.eval_match (d := d) he, r.eval_match (n := n) (d := d) (e := d) (fun _ _ => rfl)]
  linarith

theorem different {r t : Rep} (hn : r.path ≠ t.path) {d : Display}
    (hd : r.profile d - t.profile d = dist r.profile t.profile) : r.Locked t := by
  classical
  obtain ⟨n,hne⟩ := Function.ne_iff.mp hn
  obtain ⟨v,hv⟩ := r.push_up d n 1
  obtain ⟨w,hw⟩ := t.push_up d n (-1)
  let f := fun p : Word => if p.length ≤ n then d p else
    if p = node r.path (p.length-1) then v (p.length-1-n) else w (p.length-1-n)
  refine ⟨Seen r.path (n+3) ∪ Seen t.path (n+3),
    (seen_finite _ _).union (seen_finite _ _),f,fun e he => ?_⟩
  have h₁ := hv e (fun i hi => by
    rw [he _ (.inl (mem_image_of_mem _ (show i ∈ Iio (n+3) from by change i < n+3; omega)))]
    simp [f,hi]) (fun k hk => by
    rw [he _ (.inl (mem_image_of_mem _ (show n+k ∈ Iio (n+3) from by change n+k < n+3; omega)))]
    simp [f])
  have h₂ := hw e (fun i hi => by
    rw [he _ (.inr (mem_image_of_mem _ (show i ∈ Iio (n+3) from by change i < n+3; omega)))]
    simp [f,hi]) (fun k hk => by
    rw [he _ (.inr (mem_image_of_mem _ (show n+k ∈ Iio (n+3) from by change n+k < n+3; omega)))]
    have hh : node t.path (n+k) ≠ node r.path (n+k) :=
      fun h => hne (node_same h.symm (by omega))
    simp [f,hh])
  exact lift_bound hd (by linarith)

theorem total_flat (u : Weights) {n} (h : ∀ i ≥ n, u i = u n) (s v) :
    total s (WeightsRest u n) v = u n * total s .unit v := by
  rw [total,total,← tsum_mul_left]
  apply tsum_congr
  intro i
  change u (n+i) * _ = u n * (1 * _)
  rw [h _ (by omega),one_mul]

theorem common_tail {r t : Rep} (hp : r.path = t.path) (hr : r.Flat) (ht : t.Flat)
    {d : Display} (hd : r.profile d - t.profile d = dist r.profile t.profile) :
    r.Locked t := by
  obtain ⟨l,hl⟩ := hr
  obtain ⟨k,hk⟩ := ht
  let n := l+k
  have h₁ (i) (hi : n ≤ i) : r.u i = r.u n :=
    (hl i (by unfold n at *; omega)).trans (hl n (by unfold n; omega)).symm
  have h₂ (i) (hi : n ≤ i) : t.u i = t.u n :=
    (hk i (by unfold n at *; omega)).trans (hk n (by unfold n; omega)).symm
  let s := status C (tape r.path d) n
  let a := gain C (tape r.path d) n
  obtain ⟨v,hv⟩ := extreme s .unit (a * (r.u n - t.u n))
  let f : Display := fun p => if p.length ≤ n then d p else v (p.length-1-n)
  refine ⟨Seen r.path (n+3),seen_finite _ _,f,fun e he => ?_⟩
  have eq (i) (hi : i < n) : e (node r.path i) = d (node r.path i) := by
    rw [he _ (mem_image_of_mem _ (show i ∈ Iio (n+3) from by change i < n+3; omega))]
    simp [f,hi]
  have ev := hv (rest (tape r.path e) n) (by
    intro j hj
    change e (node r.path (n+j)) = v j
    rw [he _ (mem_image_of_mem _ (show n+j ∈ Iio (n+3) from by change n+j < n+3; omega))]
    simp [f]) (rest (tape r.path d) n)
  apply lift_bound hd
  have eq' (i) (hi : i < n) : e (node t.path i) = d (node t.path i) := hp ▸ eq i hi
  rw [r.eval_match eq,t.eval_match eq',
    r.eval_match (n := n) (d := d) (e := d) (fun _ _ => rfl),
    t.eval_match (n := n) (d := d) (e := d) (fun _ _ => rfl),← hp]
  simp only [total_flat r.u h₁,total_flat t.u h₂]
  unfold a s at ev
  linarith

theorem orient {r t : Rep} (h : r.Diverge t) {d : Display}
    (hd : r.profile d - t.profile d = dist r.profile t.profile) : r.Locked t := by
  by_cases hp : r.path = t.path
  · exact common_tail hp (h.resolve_left (not_not.mpr hp)).1
      (h.resolve_left (not_not.mpr hp)).2 hd
  exact different hp hd

theorem finite_extreme {r t : Rep} (h : r.Diverge t) : r.Locked t ∨ t.Locked r := by
  obtain ⟨d,hd⟩ : ∃ d, dist (r.profile d) (t.profile d) = dist r.profile t.profile := by
    by_contra! hn
    exact lt_irrefl _ (ContinuousMap.dist_lt_of_nonempty (fun d =>
      lt_of_le_of_ne (ContinuousMap.dist_apply_le_dist _) (hn d)))
  rw [Real.dist_eq] at hd
  rcases le_total (t.profile d) (r.profile d) with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at hd
    exact .inl (orient h hd)
  rw [abs_of_nonpos (sub_nonpos.mpr e), neg_sub,dist_comm] at hd
  exact .inr (orient h.symm hd)

end Rep

end Construction
end Paper73
end
end

-- Adapted from Paper73/Barycentric.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open BoundedContinuousFunction

namespace Rows

theorem arbitrarily_late {S : Set Word} (hS : S.Finite) (d : Display) :
    ∃ᶠ j in atTop, ∀ p ∈ S, symbol j p = d p := by
  apply frequently_atTop.mpr
  intro k
  obtain ⟨c,hc⟩ := ((finite_Iio k).image block).bddAbove
  obtain ⟨n,hn,he⟩ := ((finite S hS).and
    (Nat.hyperfilter_le_atTop (eventually_gt_atTop c))).exists
  obtain ⟨j,hj,h,_⟩ := hn d (fun _ => false)
  refine ⟨j,le_of_not_gt fun e => he.not_ge ?_,h⟩
  rw [← hj]
  exact hc (mem_image_of_mem _ e)

theorem visits {d : Display} {V : Set Display} (hv : V ∈ 𝓝 d) :
    ∃ᶠ j in atTop, symbol j ∈ V := by
  rw [nhds_pi,Filter.mem_pi] at hv
  obtain ⟨S,hS,U,hu,h⟩ := hv
  exact (arbitrarily_late hS d).mono fun j hj =>
    h fun i hi => (hj i hi).symm ▸ mem_of_mem_nhds (hu i)
end Rows

abbrev Seq := ℕ →ᵇ ℝ
def readout (f : Profile) : Seq :=
  (mkOfCompact f).compContinuous ⟨Rows.symbol,continuous_of_discreteTopology⟩

def Follows (x : Seq) (f : Profile) :=
  Tendsto (fun j => x j - f (Rows.symbol j)) atTop (𝓝 0)

theorem Follows.read (f : Profile) : Follows (readout f) f := by
  change Tendsto (fun j => f (Rows.symbol j) - f (Rows.symbol j)) atTop (𝓝 0)
  simp

theorem Follows.small {x f} (h : Follows x f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, dist (x j) (f (Rows.symbol j)) < ε := by
  simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp h ε he)

theorem row_bound (x y : Seq) (j) : dist (x j) (y j) ≤ dist x y :=
  BoundedContinuousFunction.dist_coe_le_dist _

theorem row_limsup {x y : Seq} {f g : Profile} (hx : Follows x f) (hy : Follows y g) :
    limsup (fun j => dist (x j) (y j)) atTop = dist f g := by
  let S := {a : ℝ | ∀ᶠ j in atTop, dist (x j) (y j) ≤ a}
  have h : dist x y ∈ S := Eventually.of_forall (row_bound _ _)
  have hb : BddBelow S := ⟨0,fun _ ha => by
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, dist (x j) (y j) ≤ _ from ha).exists
    exact dist_nonneg.trans hj⟩
  change sInf S = dist f g
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    have he' : 0 < ε/2 := half_pos he
    apply csInf_le hb
    change ∀ᶠ j in atTop, dist (x j) (y j) ≤ dist f g + ε
    filter_upwards [hx.small he',hy.small he'] with j h₁ h₂
    let d := Rows.symbol j
    have h₃ : dist (f d) (g d) ≤ dist f g := ContinuousMap.dist_apply_le_dist _
    linarith [dist_triangle (x j) (f d) (y j),dist_triangle_right (f d) (y j) (g d)]
  · refine le_csInf ⟨_,h⟩ fun a ha => ContinuousMap.dist_le_iff_of_nonempty.mpr ?_
    intro d
    by_contra! e
    obtain ⟨b,hb',hd⟩ := exists_between e
    let V := {z : Display | b < dist (f z) (g z)}
    have hv : V ∈ 𝓝 d := (isOpen_lt continuous_const (f.continuous.dist g.continuous)).mem_nhds hd
    have he : 0 < (b-a)/2 := by linarith
    have ha' : ∀ᶠ j in atTop, dist (x j) (y j) ≤ a := ha
    obtain ⟨j,hj,h₁,h₂,h₃⟩ := ((Rows.visits hv).and_eventually
      ((hx.small he).and ((hy.small he).and ha'))).exists
    let t := Rows.symbol j
    change b < dist (f t) (g t) at hj
    linarith [dist_triangle_left (f t) (g t) (x j),dist_triangle (x j) (y j) (g t)]

theorem Follows.le {x y : Seq} {f g : Profile} (hx : Follows x f) (hy : Follows y g) :
    dist f g ≤ dist x y := by
  rw [← row_limsup hx hy,limsup_eq]
  refine csInf_le ?_ (Eventually.of_forall (row_bound x y))
  refine ⟨0,fun a ha => ?_⟩
  obtain ⟨_,hj⟩ := (show ∀ᶠ j in atTop, dist (x j) (y j) ≤ a from ha).exists
  exact dist_nonneg.trans hj

theorem Follows.unique {x : Seq} {f g : Profile} (hx : Follows x f) (hy : Follows x g) :
    f = g := dist_le_zero.mp (by simpa using hx.le hy)

theorem readout_isometry : Isometry readout := by
  apply isometry_iff_dist_eq.mpr
  intro f g
  exact le_antisymm (BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun j =>
    ContinuousMap.dist_apply_le_dist (Rows.symbol j)) ((Follows.read f).le (Follows.read g))

end Construction
end Paper73
end
end

-- Adapted from Paper73/Ambient.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open BoundedContinuousFunction

def AmbientSet : Set Seq := {x | ∃ r : Rep, Follows x r.profile}
abbrev Ambient := ↥AmbientSet

def Null : Set Seq := {x | Tendsto x atTop (𝓝 0)}

theorem null_closed : IsClosed Null := by
  apply IsSeqClosed.isClosed
  intro u x hu h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h _ (half_pos he)).exists
  filter_upwards [Metric.tendsto_nhds.mp (show Tendsto (u n) atTop (𝓝 0) from hu n)
    _ (half_pos he)] with i hi
  exact lt_of_le_of_lt (dist_triangle_left _ _ (u n i))
    (by linarith [row_bound (u n) x i])

theorem follows_iff (x : Seq) (f : Profile) : Follows x f ↔ x - readout f ∈ Null := Iff.rfl

theorem ambient_closed : IsClosed AmbientSet := by
  apply IsSeqClosed.isClosed
  intro u x hu h
  choose r hr using hu
  have hc : CauchySeq fun n => (r n).profile := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hn⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε he
    exact ⟨N,fun n hn' m hm => ((hr n).le (hr m)).trans_lt (hn n hn' m hm)⟩
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨s,rfl⟩ := profiles_closed.mem_of_tendsto hf
    (Eventually.of_forall fun k => mem_range_self (r k))
  exact ⟨s,null_closed.mem_of_tendsto
    (h.sub ((readout_isometry.continuous.tendsto _).comp hf))
    (Eventually.of_forall hr)⟩

instance : CompleteSpace Ambient := ambient_closed.completeSpace_coe

theorem seq_card : #Seq ≤ 𝔠 := by
  apply le_trans _ (seq_bound mk_real.le)
  exact mk_le_of_injective (f := fun x : Seq => (x : ℕ → ℝ))
    fun x y he => BoundedContinuousFunction.ext (congrFun he)

theorem ambient_le : #Ambient ≤ 𝔠 := (mk_set_le _).trans seq_card

def Rep.base (r : Rep) : Ambient := ⟨readout r.profile,r,Follows.read _⟩

def Rep.origin : Rep := ⟨default,.flat 0 le_rfl,zero_le_one⟩

@[simp] theorem origin_zero : Rep.origin.profile = 0 := by
  ext d
  exact abs_nonpos_iff.mp (Rep.origin.bound_all d)

theorem null_sub : Null ⊆ AmbientSet := by
  intro x hx
  refine ⟨Rep.origin,?_⟩
  rw [origin_zero]
  simpa [Follows] using (show Tendsto (fun j => x j) atTop (𝓝 0) from hx)

theorem ambient_card : #Ambient = 𝔠 := by
  refine le_antisymm ambient_le ?_
  let g (x : ℝ) := ofNormedAddCommGroupDiscrete (fun n : ℕ => if n = 0 then x else 0)
    ‖x‖ (by intro n; split <;> simp)
  have hg (x : ℝ) : g x ∈ Null := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
    exact (if_neg hi.ne').symm
  rw [← mk_real]
  apply mk_le_of_injective (f := fun x : ℝ => (⟨g x,null_sub (hg x)⟩ : Ambient))
  intro x y he
  exact congrArg (fun z : Ambient => z.val 0) he

def model (x : Ambient) : Rep := x.property.choose
def proj (x : Ambient) := (model x).profile
def residualPart (x : Ambient) : Seq := x.val - readout (proj x)

theorem tracks (x : Ambient) : Follows x.val (proj x) := x.property.choose_spec
theorem residual_null (x : Ambient) : residualPart x ∈ Null := tracks x
theorem representation (x : Ambient) : x.val = readout (proj x) + residualPart x :=
  (add_sub_cancel _ _).symm
theorem exact_model {x : Ambient} {r : Rep} (hr : Follows x.val r.profile) :
    proj x = r.profile := (tracks x).unique hr
@[simp] theorem proj_base (r : Rep) : proj r.base = r.profile := exact_model (Follows.read _)

theorem proj_short (x y : Ambient) : dist (proj x) (proj y) ≤ dist x y := (tracks x).le (tracks y)
theorem proj_cont : Continuous proj :=
  (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using proj_short)).continuous

theorem residual_cont : Continuous residualPart :=
  continuous_subtype_val.sub (readout_isometry.continuous.comp proj_cont)

theorem limsup_dist (x y : Ambient) :
    limsup (fun j => |x.val j - y.val j|) atTop = dist (proj x) (proj y) := by
  simpa only [Real.dist_eq] using row_limsup (tracks x) (tracks y)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Height.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open BoundedContinuousFunction

def depth : ℕ → Ambient → ℝ
  | 0 => fun _ => 1
  | n+1 => weight n ∘ proj

def height := depth 1

theorem depth_cont (n) : Continuous (depth n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact (weight_cont n).comp proj_cont

@[simp] theorem depth_model (n) (x : Ambient) : depth (n+1) x = (model x).u n :=
  Rep.weight _ _

theorem residual_lipschitz (x y : Ambient) :
    dist (residualPart x) (residualPart y) ≤ 2 * dist x y := by
  have e : residualPart x - residualPart y =
      (x.val-y.val) - (readout (proj x) - readout (proj y)) := by
    unfold residualPart
    abel
  rw [dist_eq_norm,e]
  apply (norm_sub_le _ _).trans
  rw [← dist_eq_norm,← dist_eq_norm,readout_isometry.dist_eq]
  change dist x y + dist (proj x) (proj y) ≤ _
  linarith [proj_short x y]

def fiber (p : Profile) : Set Seq := {x | Follows x p}

theorem fiber_eq (p : Profile) : fiber p = (fun u => readout p + u) '' Null := by
  ext x
  constructor
  · intro hx
    exact ⟨x-readout p,hx,add_sub_cancel _ _⟩
  · rintro ⟨u,hu,rfl⟩
    change readout p + u - readout p ∈ Null
    rwa [add_sub_cancel_left]

theorem fiber_distance (x : Ambient) (p : Profile) :
    infDist x.val (fiber p) = dist (proj x) p := by
  let y := readout p + residualPart x
  have hy : y ∈ fiber p := by rw [fiber_eq]; exact mem_image_of_mem _ (residual_null x)
  have he : dist x.val y = dist (proj x) p := by
    change dist x.val (readout p + residualPart x) = _
    rw [representation x,dist_eq_norm,add_sub_add_right_eq_sub,← dist_eq_norm,readout_isometry.dist_eq]
  exact le_antisymm ((infDist_le_dist_of_mem hy).trans he.le)
    ((le_infDist ⟨y,hy⟩).mpr fun _ hz => (tracks x).le hz)

theorem norm_profile (r : Rep) : ‖r.profile‖ = r.u 0 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (r.u.nonneg 0)).mpr ?_) ?_
  · intro d
    rw [Real.norm_eq_abs]
    exact r.bound_all d
  · let d : Display := fun p => if p.length = 1 then 2 else 0
    have he : r.profile d = - r.u 0 :=
      C_min r.u (by simp [tape,d]) (by simp [tape,d])
    have h := r.profile.norm_coe_le_norm d
    rwa [Real.norm_eq_abs,he,abs_neg,abs_of_nonneg (r.u.nonneg _)] at h

theorem fiber_zero : fiber 0 = Null := by
  ext x
  change Tendsto (fun j => x j - (0 : Profile) (Rows.symbol j)) atTop (𝓝 0) ↔
    Tendsto (fun j => x j) atTop (𝓝 0)
  simp

theorem height_formula (x : Ambient) :
    height x = infDist x.val Null ∧
    height x = limsup (fun j => |x.val j|) atTop := by
  have h : dist (proj x) 0 = height x := by
    rw [dist_zero_right,height,depth_model]; exact norm_profile _
  refine ⟨by rw [← fiber_zero,fiber_distance,h],?_⟩
  have hz : Follows 0 0 := by simp [Follows]
  simpa [Real.dist_eq,h] using (row_limsup (tracks x) hz).symm

end Construction
end Paper73
end
end

-- Adapted from Paper73/Above.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def SignedBy (x : Ambient) (a : Bits) :=
  ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ j, block j = n →
    if signs j a then 0 < residualPart x j else residualPart x j < 0

theorem signed_row {x y : Ambient} {a b : Bits}
    (hx : SignedBy x a) (hy : SignedBy y b) (hne : a ≠ b)
    {S} (hf : Set.Finite S) (d : Display) :
    ∃ j, (∀ p ∈ S, symbol j p = d p) ∧ 0 < residualPart x j ∧ residualPart y j < 0 := by
  classical
  unfold SignedBy at hx hy
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (hx.and (hy.and ((Rows.separate hne).and (Rows.finite S hf)))).exists
  obtain ⟨j,hj,hs,hg⟩ := h₄ d (fun t => decide (t = trunc n a))
  exact ⟨j,hs,by simpa [hg] using h₁ j hj,by simpa [hg,h₃.symm] using h₂ j hj⟩

theorem sign_distinct {x y : Ambient} {a b : Bits}
    (hx : SignedBy x a) (hy : SignedBy y b) (hne : a ≠ b) : x ≠ y := by
  obtain ⟨j,_,hp,hn⟩ := signed_row hx hy hne finite_empty (fun _ => 0)
  rintro rfl
  exact hp.not_ge hn.le

def gap (x y : Ambient) (j : ℕ) := |x.val j - y.val j|
theorem gap_le (x y : Ambient) (j : ℕ) : gap x y j ≤ dist x y := by
  rw [gap,← Real.dist_eq]
  exact row_bound _ _ _
theorem gap_comm (x y : Ambient) (j : ℕ) : gap x y j = gap y x j := abs_sub_comm _ _

theorem eligible {x y : Ambient} {a b : Bits} (hx : SignedBy x a) (hy : SignedBy y b)
    (hne : a ≠ b) {r t : Rep} (hr : proj x = r.profile) (ht : proj y = t.profile)
    (he : r.Locked t) : ∃ j, dist (proj x) (proj y) < gap x y j := by
  obtain ⟨S,hS,d,hd⟩ := he
  obtain ⟨j,hj,hp,hn⟩ := signed_row hx hy hne hS d
  change 0 < x.val j - proj x (symbol j) at hp
  change y.val j - proj y (symbol j) < 0 at hn
  rw [hr] at hp
  rw [ht] at hn
  refine ⟨j,lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [hr,ht,← hd _ hj]
  linarith

def Above (x y : Ambient) := dist (proj x) (proj y) < dist x y

theorem above {x y : Ambient} {a b : Bits} (hx : SignedBy x a) (hy : SignedBy y b)
    (hne : a ≠ b) {r t : Rep} (hr : proj x = r.profile) (ht : proj y = t.profile)
    (he : r.Diverge t) : Above x y := by
  rcases Rep.finite_extreme he with ht'|ht'
  · obtain ⟨j,hj⟩ := eligible hx hy hne hr ht ht'
    exact hj.trans_le (gap_le _ _ _)
  · obtain ⟨j,hj⟩ := eligible hy hx hne.symm ht hr ht'
    unfold Above
    rw [dist_comm,dist_comm x]
    exact hj.trans_le (gap_le _ _ _)

theorem quiet {x y : Ambient} {a} (h : dist (proj x) (proj y) < a) :
    ∀ᶠ j in atTop, gap x y j < a := by
  rw [← limsup_dist] at h
  have he : ∀ᶠ j in atTop, gap x y j ≤ dist x y := Eventually.of_forall (gap_le x y)
  exact eventually_lt_of_limsup_lt h ⟨dist x y,he⟩

theorem Above.peak {x y : Ambient} (h : Above x y) : ∃ j, gap x y j = dist x y := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show dist (proj x) (proj y) < dist x y from h)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (quiet ha)
  obtain ⟨j,_,hj⟩ := Set.exists_max_image _ (gap x y) (finite_Iic N) ⟨N,mem_Iic.mpr le_rfl⟩
  refine ⟨j,le_antisymm (gap_le _ _ _) ?_⟩
  have hd : dist x y ≤ max (gap x y j) a := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro i
    rw [Real.dist_eq]
    rcases le_total i N with h'|h'
    · exact le_max_of_le_left (hj _ h')
    · exact le_max_of_le_right (hN i h').le
  exact (le_max_iff.mp hd).resolve_right (not_le.mpr ha')

end Construction
end Paper73
end
end

-- Adapted from Paper73/Avoidance.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

/-- A one-row form or a signed sum of two distinct rows. -/
abbrev Form := ℕ × Option (ℕ × Bool)
def linear (l : Form) (x : Ambient) : ℝ :=
  match l.2 with
  | none => x.val l.1
  | some (j,b) => if l.1 = j then x.val l.1 else
      if b then x.val l.1 + x.val j else x.val l.1 - x.val j

def coords (S : Set Ambient) : Set ℝ := insert 0 (range fun t : S × ℕ => t.1.val.val t.2)
def avoid (S : Set Ambient) : Set ℝ :=
  (range fun t : ↥(coords S) × ↥(coords S) × ↥(coords S) =>
    t.1.val + t.2.1.val - t.2.2.val) ∪
  (range fun t : ↥(coords S) × ↥(coords S) => (t.1.val + t.2.val)/2)
def Fresh (S : Set Ambient) (x : Ambient) := ∀ l, linear l x ∉ avoid S

theorem product_small {A B : Type} (ha : #A < 𝔠) (hb : #B < 𝔠) : #(A × B) < 𝔠 := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_lt_of_lt aleph0_le_continuum ha hb

theorem union_small {A : Type} {S T : Set A} (hs : #S < 𝔠) (ht : #T < 𝔠) :
    #(S ∪ T : Set A) < 𝔠 :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hs ht)

theorem avoid_small {S} (h : #(S : Set Ambient) < 𝔠) : #(avoid S) < 𝔠 := by
  have hc : #(coords S) < 𝔠 :=
    mk_insert_le.trans_lt (add_one_lt_of_lt aleph0_le_continuum
      (mk_range_le.trans_lt (product_small h (mk_nat.trans_lt aleph0_lt_continuum))))
  exact union_small
    (mk_range_le.trans_lt (product_small hc (product_small hc hc)))
    (mk_range_le.trans_lt (product_small hc hc))

theorem coord_mem {S : Set Ambient} {x} (h : x ∈ S) (i) : x.val i ∈ coords S :=
  Or.inr ⟨(⟨x,h⟩,i),rfl⟩
theorem zero_coord (S : Set Ambient) : (0 : ℝ) ∈ coords S := mem_insert _ _
theorem exclude {S} {a b c : ℝ} (ha : a ∈ coords S) (hb : b ∈ coords S) (hc : c ∈ coords S) :
    a + b - c ∈ avoid S :=
  .inl ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩),rfl⟩

theorem Fresh.ne {x S} (h : Fresh S x) {y} (hy : y ∈ S) (i) : x.val i ≠ y.val i := by
  intro e
  apply h (i,none)
  change x.val i ∈ _
  rw [e]
  simpa using exclude (coord_mem hy i) (zero_coord S) (zero_coord S)

theorem Fresh.new_pair {x S} (h : Fresh S x) {a b c} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (i j) : gap x a i ≠ gap b c j := by
  intro e
  apply h (i,none)
  change x.val i ∈ _
  rcases abs_eq_abs.mp e with e|e
  · rw [show x.val i = a.val i + b.val j - c.val j by linarith]
    exact exclude (coord_mem ha _) (coord_mem hb _) (coord_mem hc _)
  · rw [show x.val i = a.val i + c.val j - b.val j by linarith]
    exact exclude (coord_mem ha _) (coord_mem hc _) (coord_mem hb _)

theorem Fresh.shared {x S} (h : Fresh S x) {a b} (ha : a ∈ S) (hb : b ∈ S)
    {i j} (e : gap x a i = gap x b j) : i = j ∧ a.val i = b.val i := by
  rcases abs_eq_abs.mp e with e|e
  · by_cases hij : i = j
    · subst j; exact ⟨rfl,by linarith⟩
    exfalso
    apply h (i,some (j,false))
    simp only [linear,if_neg hij,Bool.false_eq_true,↓reduceIte]
    rw [show x.val i - x.val j = a.val i + 0 - b.val j by linarith]
    exact exclude (coord_mem ha _) (zero_coord S) (coord_mem hb _)
  · exfalso
    by_cases hij : i = j
    · subst j
      apply h (i,none)
      change x.val i ∈ _
      rw [show x.val i = (a.val i + b.val i)/2 by linarith]
      exact .inr ⟨(⟨_,coord_mem ha i⟩,⟨_,coord_mem hb i⟩),rfl⟩
    apply h (i,some (j,true))
    simp only [linear,if_neg hij,↓reduceIte]
    rw [show x.val i + x.val j = a.val i + b.val j - 0 by linarith]
    exact exclude (coord_mem ha _) (coord_mem hb _) (zero_coord S)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Gaps.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def DistinctGaps (X : Set Ambient) :=
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ i, 0 < gap x y i) ∧
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, x ≠ y → z ≠ w →
    ∀ i j, gap x y i = gap z w j →
      i = j ∧ ((x = z ∧ y = w) ∨ (x = w ∧ y = z))

def Peaks (X : Set Ambient) := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Above x y

namespace Schedule
variable {I : Type} [LinearOrder I] {f : I → Ambient}

def Clean (f : I → Ambient) := ∀ i, Fresh (range fun j : Iio i => f j.val) (f i)

theorem entry_inj (h : Clean f) (n : ℕ) : Function.Injective (fun i => (f i).val n) := by
  intro i j he
  rcases lt_trichotomy i j with e|e|e
  · exact ((h j).ne ⟨⟨i,e⟩,rfl⟩ n he.symm).elim
  · exact e
  · exact ((h i).ne ⟨⟨j,e⟩,rfl⟩ n he).elim

theorem inj (h : Clean f) : Function.Injective f :=
  fun _ _ he => entry_inj h 0 (congrArg (fun x : Ambient => x.val 0) he)

theorem sorted (h : Clean f) {i j k l : I} (h₁ : j < i) (h₂ : l < k) {m n : ℕ}
    (e : gap (f i) (f j) m = gap (f k) (f l) n) : i = k ∧ j = l ∧ m = n := by
  rcases lt_trichotomy i k with a|a|a
  · exact ((h k).new_pair ⟨⟨l,h₂⟩,rfl⟩ ⟨⟨i,a⟩,rfl⟩ ⟨⟨j,h₁.trans a⟩,rfl⟩ n m e.symm).elim
  · subst k
    obtain ⟨rfl,he⟩ := (h i).shared ⟨⟨j,h₁⟩,rfl⟩ ⟨⟨l,h₂⟩,rfl⟩ e
    exact ⟨rfl,entry_inj h _ he,rfl⟩
  · exact ((h i).new_pair ⟨⟨j,h₁⟩,rfl⟩ ⟨⟨k,a⟩,rfl⟩ ⟨⟨l,h₂.trans a⟩,rfl⟩ m n e).elim

theorem distinct (h : Clean f) : DistinctGaps (range f) := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he m
    exact abs_pos.mpr (sub_ne_zero.mpr (fun e => he (congrArg f (entry_inj h m e))))
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ h₁ h₂ m n e
  have h₃ : i ≠ j := fun a => h₁ (congrArg f a)
  have h₄ : k ≠ l := fun a => h₂ (congrArg f a)
  rcases h₃.lt_or_gt with hij|hij <;> rcases h₄.lt_or_gt with hkl|hkl
  · rw [gap_comm,gap_comm (f k)] at e
    obtain ⟨rfl,rfl,rfl⟩ := sorted h hij hkl e
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · rw [gap_comm] at e
    obtain ⟨rfl,rfl,rfl⟩ := sorted h hij hkl e
    exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  · rw [gap_comm (f k)] at e
    obtain ⟨rfl,rfl,rfl⟩ := sorted h hij hkl e
    exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  · obtain ⟨rfl,rfl,rfl⟩ := sorted h hij hkl e
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
end Schedule

theorem rigid_of_gaps {X : Set Ambient} (h : DistinctGaps X) (hp : Peaks X) :
    StronglyRigid X := by
  intro a b c d hd e
  have he : a.val ≠ b.val := fun eq => (dist_pos.mp hd) (Subtype.ext eq)
  have hf : c.val ≠ d.val := fun eq => (dist_pos.mp (e ▸ hd : 0 < dist c d)) (Subtype.ext eq)
  obtain ⟨i,hi⟩ := (hp _ a.property _ b.property he).peak
  obtain ⟨j,hj⟩ := (hp _ c.property _ d.property hf).peak
  rcases (h.2 _ a.property _ b.property _ c.property _ d.property he hf i j
    (hi.trans (e.trans hj.symm))).2 with h'|h'
  · exact .inl ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩
  · exact .inr ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩

theorem peak_unique {X : Set Ambient} (h : DistinctGaps X) (hp : Peaks X)
    {x y} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    ∃! j, gap x y j = dist x y := by
  obtain ⟨i,hi⟩ := (hp x hx y hy hne).peak
  exact ⟨i,hi,fun j hj => (h.2 _ hx _ hy _ hx _ hy hne hne j i (hj.trans hi.symm)).1⟩

end Construction
end Paper73
end
end

-- Adapted from Paper73/Candidates.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def Rational (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x
def Admissible (x : Ambient) :=
  ∀ i j, ¬ Rational (depth i x) → ¬ Rational (depth j x) → depth i x = depth j x

def Exposed (x : Ambient) (p : Path) :=
  ∃ r : Rep, proj x = r.profile ∧ r.path = p

theorem same_weights {x : Ambient} {r : Rep} (h : proj x = r.profile) (n) :
    (model x).u n = r.u n := by
  rw [← Rep.weight,← Rep.weight]
  exact congrArg (weight n) h

theorem flat_iff {x : Ambient} {r : Rep} (h : proj x = r.profile) :
    (model x).Flat ↔ r.Flat := by simp only [Rep.Flat,same_weights h]

def Split (B : Set Path) :=
  ∀ S ∈ Copies Path, #(S ∩ B : Set Path) = 𝔠 ∧ #(S \ B : Set Path) = 𝔠

structure Candidate (B : Set Path) where
  point : Bits × Bits → Ambient
  path : Bits × Bits → Path
  cont : Continuous point
  path_cont : Continuous path
  valid : ∀ v, Admissible (point v)
  recorded : ∀ v, Exposed (point v) (path v)
  signed : ∀ s u, SignedBy (point (s,u)) s
  few : ∀ s l c, {u | linear l (point (s,u)) = c}.Countable
  paths : ∀ s, Function.Injective (fun u => path (s,u)) ∨
    (∃ p ∈ B, ∀ u, path (s,u) = p ∧ (model (point (s,u))).Flat)
  first_inj : ∀ s, Function.Injective (fun u => point (s,u))

namespace Candidate
variable {B : Set Path}

theorem count (B : Set Path) : #(Candidate B) ≤ 𝔠 := by
  let code := fun c : Candidate B =>
    ((⟨c.point,c.cont⟩ : {f : Bits × Bits → Ambient // Continuous f}),
     (⟨c.path,c.path_cont⟩ : {f : Bits × Bits → Path // Continuous f}))
  have h : Function.Injective code := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_,_⟩ he
    simp only [code,Prod.mk.injEq,Subtype.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  exact (mk_le_of_injective h).trans
    (prod_bound (continuous_bound ambient_le) (continuous_bound path_card.le))

theorem injective (c : Candidate B) : Function.Injective c.point := by
  rintro ⟨s,u⟩ ⟨t,v⟩ he
  have eq : s = t := by
    by_contra e
    exact sign_distinct (c.signed s u) (c.signed t v) e he
  subst t
  exact Prod.ext rfl (c.first_inj s he)

theorem embedding (c : Candidate B) : IsEmbedding c.point :=
  (c.cont.isClosedEmbedding c.injective).isEmbedding

theorem small_exclusions (c : Candidate B) (s : Bits)
    {S : Set Ambient} (hs : #S < 𝔠) :
    #{u | ¬ Fresh S (c.point (s,u))} < 𝔠 := by
  let I := Form × ↥(avoid S)
  let F := fun i : I => {u | linear i.1 (c.point (s,u)) = i.2.val}
  have hi : #I < 𝔠 := product_small (mk_le_aleph0.trans_lt aleph0_lt_continuum) (avoid_small hs)
  have ht : (⨆ i, #(F i)) ≤ ℵ₀ := ciSup_le' fun i =>
    le_aleph0_iff_set_countable.mpr (c.few _ _ _)
  refine lt_of_le_of_lt ?_ ((mk_iUnion_le F).trans_lt
    (mul_lt_of_lt aleph0_le_continuum hi (ht.trans_lt aleph0_lt_continuum)))
  apply mk_le_mk_of_subset
  intro u hu
  change ¬ ∀ l, linear l (c.point (s,u)) ∉ avoid S at hu
  push Not at hu
  obtain ⟨l,hl⟩ := hu
  exact mem_iUnion.mpr ⟨(l,⟨_,hl⟩),rfl⟩

def Safe (B : Set Path) (S : Set (Ambient × Path)) (x : Ambient) (p : Path) :=
  (p ∈ B ∧ (model x).Flat) ∨ (p ∉ B ∧ p ∉ Prod.snd '' S)

theorem options (c : Candidate B) (hB : Split B) (s : Bits)
    {S : Set (Ambient × Path)} (hs : #S < 𝔠) :
    #{u | Safe B S (c.point (s,u)) (c.path (s,u))} = 𝔠 := by
  refine le_antisymm ((mk_set_le _).trans bits_card.le) ?_
  rcases c.paths s with hi|⟨p,hp,h⟩
  · let f := fun u => c.path (s,u)
    have h' : range f ∈ Copies Path := ⟨f,c.path_cont.comp (continuous_const.prodMk continuous_id),
      hi,rfl⟩
    have he := remaining (hB _ h').2 (mk_image_le (f := Prod.snd) |>.trans_lt hs)
    refine he.ge.trans ((mk_le_mk_of_subset (t := f '' {u |
        Safe B S (c.point (s,u)) (c.path (s,u))}) ?_).trans mk_image_le)
    rintro _ ⟨⟨⟨u,rfl⟩,hn⟩,hn'⟩
    exact ⟨u,.inr ⟨hn,hn'⟩,rfl⟩
  · refine bits_card.ge.trans (mk_le_of_injective (f := fun u : Bits =>
      (⟨u,.inl ⟨(h u).1.symm ▸ hp,(h u).2⟩⟩ : {u | Safe B S (c.point (s,u)) (c.path (s,u))})) ?_)
    exact fun _ _ e => congrArg Subtype.val e

theorem select (c : Candidate B) (hB : Split B) (s : Bits)
    {S : Set (Ambient × Path)} (hs : #S < 𝔠) :
    ∃ u, Safe B S (c.point (s,u)) (c.path (s,u)) ∧ Fresh (Prod.fst '' S) (c.point (s,u)) := by
  obtain ⟨u,hu,h⟩ := sdiff_nonempty_of_mk_lt_mk
    ((c.small_exclusions s (mk_image_le (f := Prod.fst) |>.trans_lt hs)).trans_eq
      (c.options hB s hs).symm)
  exact ⟨u,hu,not_not.mp h⟩

end Candidate

end Construction
end Paper73
end
end

-- Adapted from Paper73/Selection.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def Full (X T : Set Ambient) := #(X ∩ T : Set Ambient) = 𝔠

theorem Full.mono {X S T : Set Ambient} (h : Full X S) (he : S ⊆ T) : Full X T :=
  le_antisymm ((mk_set_le _).trans ambient_le) ((show 𝔠 ≤ #(X ∩ S : Set Ambient) from
    (show #(X ∩ S : Set Ambient) = 𝔠 from h).ge).trans
      (mk_le_mk_of_subset (inter_subset_inter_right _ he)))

structure Selected (B : Set Path) (X : Set Ambient) : Prop where
  rational : ∀ x ∈ X, Admissible x
  meets : ∀ c : Candidate B, Full X (range c.point)
  gaps : DistinctGaps X
  peaks : Peaks X

theorem Selected.strong {B X} (h : Selected B X) : StronglyRigid X :=
  rigid_of_gaps h.gaps h.peaks

namespace Candidate
variable {B : Set Path}

theorem diverge {S : Set (Ambient × Path)} {x y : Ambient} {p q : Path}
    (hx : Safe B S x p) (hy : q ∈ B → (model y).Flat)
    (hm : (y,q) ∈ S) {r t : Rep}
    (hr : proj x = r.profile) (ht : proj y = t.profile)
    (hrp : r.path = p) (htq : t.path = q) : r.Diverge t := by
  by_cases e : r.path = t.path
  · have ep : p = q := hrp.symm.trans (e.trans htq)
    rw [← ep] at hy hm
    rcases hx with ⟨hp,hf⟩|⟨_,hf⟩
    · exact .inr ⟨(flat_iff hr).mp hf,(flat_iff ht).mp (hy hp)⟩
    exact (hf ⟨(y,p),hm,rfl⟩).elim
  exact .inl e

abbrev Index (B : Set Path) := Candidate B × Bits

def Move (j : Index B) (a : Bits) (S : Set (Ambient × Path)) (z : Ambient × Path) :=
  (∃ u, z = (j.1.point (a,u),j.1.path (a,u))) ∧
    Safe B S z.1 z.2 ∧ Fresh (Prod.fst '' S) z.1

theorem one_stage (hB : Split B) (i : Index B) (s : Bits)
    (S : Set (Ambient × Path)) (hs : #S < 𝔠) : ∃ z, Move i s S z := by
  obtain ⟨u,hu,he⟩ := i.1.select hB s hs
  exact ⟨_,⟨u,rfl⟩,hu,he⟩

/-- The selection for all admissible pairs of continuous maps at once. -/
theorem selection (hB : Split B) : ∃ X, Selected B X := by
  have hc : #(Index B) ≤ 𝔠 := prod_bound (count B) bits_card.le
  obtain ⟨code⟩ := (Cardinal.le_def (Index B) Bits).mp (hc.trans bits_card.ge)
  obtain ⟨o,w,z,hz⟩ := stages hc (fun i => Move i (code i))
    (fun i => one_stage hB i (code i))
  let S (i : Index B) := range fun j : Iio i => z j.val
  let f (i) := (z i).1
  have safe (i) : Safe B (S i) (f i) (z i).2 := (hz i).2.1
  have hf (i) : (z i).2 ∈ B → (model (f i)).Flat := by
    rcases safe i with h|h
    · exact fun _ => h.2
    · exact fun e => (h.1 e).elim
  have clean : Schedule.Clean f := by
    intro i
    have eq : range (fun j : Iio i => f j.val) = Prod.fst '' S i := by
      rw [show S i = range (fun j : Iio i => z j.val) from rfl,← range_comp]
      rfl
    rw [eq]
    exact (hz i).2.2
  have good (i) : Admissible (f i) ∧ Exposed (f i) (z i).2 ∧ SignedBy (f i) (code i) ∧
      f i ∈ range i.1.point := by
    obtain ⟨u,e⟩ := (hz i).1
    unfold f
    rw [e]
    exact ⟨i.1.valid _,i.1.recorded _,i.1.signed _ _,mem_range_self _⟩
  have cmp (i j) (h : j < i) : Above (f i) (f j) := by
    obtain ⟨r,hr,hp⟩ := (good i).2.1
    obtain ⟨t,ht,hq⟩ := (good j).2.1
    exact above (good i).2.2.1 (good j).2.2.1 (code.injective.ne h.ne.symm) hr ht
      (diverge (safe i) (hf j) ⟨⟨j,h⟩,rfl⟩ hr ht hp hq)
  refine ⟨range f,⟨?_,?_,Schedule.distinct clean,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact (good i).1
  · intro c
    let g := fun u : Bits => (⟨f (c,u),mem_range_self _,(good (c,u)).2.2.2⟩ :
      ↥(range f ∩ range c.point : Set Ambient))
    refine le_antisymm ((mk_set_le _).trans ambient_le) (bits_card.ge.trans
      (mk_le_of_injective (f := g) ?_))
    exact fun u v e => congrArg Prod.snd (Schedule.inj clean (congrArg Subtype.val e))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    rcases lt_trichotomy j i with e|e|e
    · exact cmp i j e
    · exact (hn (congrArg f e.symm)).elim
    · unfold Above
      rw [dist_comm,dist_comm (f i)]
      exact cmp j i e
end Candidate

theorem exists_selected : ∃ B X, Split B ∧ Selected B X := by
  obtain ⟨B,hB⟩ := branch_split
  obtain ⟨X,hX⟩ := Candidate.selection hB
  exact ⟨B,X,hB,hX⟩

end Construction
end Paper73
end
end

-- Adapted from Paper73/LocalRow.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

theorem peak_margin {B X} (h : Selected B X) {x y} (hx : x ∈ X) (hy : y ∈ X)
    (hne : x ≠ y) : ∃ i q, gap x y i = dist x y ∧ 0 ≤ q ∧ q < dist x y ∧
      ∀ j, j ≠ i → gap x y j ≤ q := by
  obtain ⟨i,hi,hu⟩ := peak_unique h.gaps h.peaks hx hy hne
  obtain ⟨a,ha,hb⟩ := exists_between
    (show dist (proj x) (proj y) < dist x y from h.peaks _ hx _ hy hne)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (quiet ha)
  let s := (Iic N ∩ {j | j ≠ i})
  by_cases hs : s.Nonempty
  · obtain ⟨k,hk,hk'⟩ := Set.exists_max_image s (gap x y) ((finite_Iic N).inter_of_left _) hs
    refine ⟨i,max a (gap x y k),hi,(dist_nonneg.trans ha.le).trans (le_max_left ..),
      max_lt hb ((gap_le ..).lt_of_ne fun e => hk.2 (hu _ e)),?_⟩
    intro j hj
    rcases le_total N j with e|e
    · exact le_max_of_le_left (hN j e).le
    · exact le_max_of_le_right (hk' _ ⟨e,hj⟩)
  exact ⟨i,a,hi,dist_nonneg.trans ha.le,hb,fun j hj =>
    (hN j (le_of_not_ge fun e => hs ⟨j,e,hj⟩)).le⟩

theorem gap_move (x y a b : Ambient) (i : ℕ) :
    gap a b i ≤ gap x y i + dist a x + dist b y := by
  have hx := gap_le a x i
  have hy := gap_le b y i
  unfold gap at *
  have ht := abs_le.mp (le_refl |x.val i - y.val i|)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

theorem local_row {B X} (h : Selected B X) {x y} (hx : x ∈ X) (hy : y ∈ X)
    (hne : x ≠ y) :
    ∃ i ε, 0 < ε ∧ gap x y i = dist x y ∧
      (∀ a ∈ ball x ε, ∀ b ∈ ball y ε, a ≠ b ∧ ∀ j, gap a b j = dist a b ↔ j = i) ∧
      (∀ a ∈ ball x ε, ∀ c ∈ ball x ε, ∀ b ∈ ball y ε, ∀ d ∈ ball y ε,
        dist a b + dist c d = dist a d + dist c b) := by
  obtain ⟨i,q,hi,hq,hq',hs⟩ := peak_margin h hx hy hne
  let ε := (dist x y - q)/4
  have small (a) (ha : a ∈ ball x ε) (b) (hb : b ∈ ball y ε) :
      a ≠ b ∧ (∀ j, gap a b j = dist a b ↔ j = i) ∧
      (x.val i ≤ y.val i → dist a b = b.val i - a.val i) ∧
      (y.val i ≤ x.val i → dist a b = a.val i - b.val i) := by
    change dist a x < (dist x y - q)/4 at ha
    change dist b y < (dist x y - q)/4 at hb
    have hm := gap_move a b x y i
    rw [dist_comm x,dist_comm y,hi] at hm
    have hpos : 0 < gap a b i := by linarith
    have hlow (j) (hj : j ≠ i) : gap a b j < gap a b i := by
      linarith [gap_move x y a b j,hs j hj]
    have he : dist a b = gap a b i := by
      refine le_antisymm (BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr ?_) (gap_le ..)
      intro j
      rw [Real.dist_eq]
      by_cases e : j = i
      · subst j; exact le_rfl
      exact (hlow j e).le
    refine ⟨dist_pos.mp (hpos.trans_le he.ge),fun j =>
      ⟨fun e => by_contra fun ne => (hlow j ne).ne (e.trans he),fun e => e ▸ he.symm⟩,?_⟩
    rw [he,gap]
    have ha' := gap_le a x i
    have hb' := gap_le b y i
    rw [gap,abs_le] at ha' hb'
    rw [gap] at hi
    constructor
    · intro hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hi
      rw [abs_of_nonpos (by linarith : a.val i - b.val i ≤ 0)]
      ring
    · intro hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hi
      rw [abs_of_nonneg (by linarith : 0 ≤ a.val i - b.val i)]
  refine ⟨i,ε,by unfold ε; linarith,hi,fun a ha b hb =>
    ⟨(small a ha b hb).1,(small a ha b hb).2.1⟩,?_⟩
  intro a ha c hc b hb d hd
  rcases le_total (x.val i) (y.val i) with e|e
  · rw [(small a ha b hb).2.2.1 e,(small c hc d hd).2.2.1 e,
      (small a ha d hd).2.2.1 e,(small c hc b hb).2.2.1 e]
    ring
  · rw [(small a ha b hb).2.2.2 e,(small c hc d hd).2.2.2 e,
      (small a ha d hd).2.2.2 e,(small c hc b hb).2.2.2 e]
    ring


end Construction
end Paper73
end
end

-- Adapted from Paper73/Ends.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def pad {m} (a : Label m) : Bits := fun i => if h : i < m then a ⟨i,h⟩ else false

theorem signs_trunc {j m} (a : Bits) (hj : block j < m) :
    signs j (pad (trunc m a)) = signs j a := by
  have he : trunc (block j) (pad (trunc m a)) = trunc (block j) a := by
    funext i
    simp [trunc,pad,i.isLt.trans hj]
  unfold signs
  rw [he]

structure Fork (S : Type) where
  root : S
  start : S → ℕ
  step : ℕ → S → (m : ℕ) → Label m → Bool → S

namespace Fork
variable {S : Type} (f : Fork S)

def walk (u : ℕ → ℕ) (z : Bits × Bits) : ℕ → S
  | 0 => f.root
  | n+1 => f.step n (walk u z n) (u n) (trunc (u n) z.1) (z.2 n)

theorem uniform :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ F : ℕ → Set S,
      (∀ k, f.root ∈ F k) ∧
      (∀ k n, n ≤ k → ∀ s ∈ F k, ∀ a b, f.step n s (t k) a b ∈ F (k+1)) ∧
      Monotone F ∧ (∀ k, ∀ s ∈ F k, ∀ j, t k ≤ block j → f.start s ≤ j) := by
  classical
  let A := {F : Set S // F.Finite}
  have ex (w : ℕ × A) : ∃ m > w.1, ∀ s ∈ w.2.val, ∀ j, m ≤ block j → f.start s ≤ j := by
    obtain ⟨c,hc⟩ := (w.2.property.image f.start).bddAbove
    obtain ⟨d,hd⟩ := ((finite_Iio c).image block).bddAbove
    refine ⟨w.1+d+1,by omega,fun s hs j hj => (hc (mem_image_of_mem _ hs)).trans ?_⟩
    exact le_of_not_gt fun he => by have : block j ≤ d := hd (mem_image_of_mem _ he); omega
  choose stop gt bound using ex
  let extend (k : ℕ) (w : ℕ × A) : ℕ × A :=
    (stop w,⟨w.2.val ∪ range (fun x : Fin (k+1) × w.2.val × Label (stop w) × Bool =>
      f.step x.1.val x.2.1.val (stop w) x.2.2.1 x.2.2.2),by
        haveI := w.2.property.to_subtype
        exact w.2.property.union (finite_range _)⟩)
  let seq : ℕ → ℕ × A := Nat.rec (0,⟨{f.root},finite_singleton _⟩) extend
  let F (k) := (seq k).2.val
  have inc : Monotone F := monotone_nat_of_le_succ fun _ _ h => Or.inl h
  refine ⟨fun k => stop (seq k),strictMono_nat_of_lt_succ (fun k => gt (seq (k+1))),
    F,fun k => inc (Nat.zero_le k) (mem_singleton _),?_,inc,fun k => bound (seq k)⟩
  intro k n hn s hs a b
  exact Or.inr ⟨(⟨n,by omega⟩,⟨s,hs⟩,a,b),rfl⟩

/-- A common schedule covers a member of the free ultrafilter for all inputs. -/
theorem ends : ∃ u : ℕ → ℕ, ∀ᶠ k in (hyperfilter ℕ).toFilter,
    ∀ z j, block j = k → ∃ n, f.start (f.walk u z n) ≤ j ∧ block j < u n := by
  obtain ⟨t,ht,F,root,step,inc,bound⟩ := f.uniform
  let B (p : ℕ) := {j | ∃ n, j ∈ Interval t (2*n+p)}
  have hh : ∀ᶠ j in atTop, j ∈ B 0 ∨ j ∈ B 1 := by
    filter_upwards [eventually_ge_atTop (t 0)] with j hj
    obtain ⟨k,hk⟩ := interval_cover ht hj
    rcases Nat.mod_two_eq_zero_or_one k with e|e
    · exact .inl ⟨k/2,by rwa [show 2*(k/2)+0 = k by omega]⟩
    · exact .inr ⟨k/2,by rwa [show 2*(k/2)+1 = k by omega]⟩
  obtain ⟨p,hp⟩ : ∃ p, B p ∈ hyperfilter ℕ :=
    (alternate hh).elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
  let u (n) := t (2*n+p+1)
  have reach (z n) : f.walk u z n ∈ F (2*n+p) := by
    induction n with
    | zero => exact root _
    | succ n ih =>
      rw [walk,show 2*(n+1)+p = 2*n+p+1+1 by omega]
      exact step _ n (by omega) _ (inc (Nat.le_succ _) ih) _ _
  refine ⟨u,?_⟩
  filter_upwards [hp] with k hk
  rintro z j rfl
  obtain ⟨n,hn⟩ := hk
  exact ⟨n,bound _ _ (reach z n) _ hn.1,hn.2⟩

end Fork

end Construction
end Paper73
end
end

-- Adapted from Paper73/Tree.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def tests (n : ℕ) : Set Form := insert (0,none) (Encodable.encode ⁻¹' Iic n)
theorem finite_tests (n : ℕ) : (tests n).Finite :=
  ((finite_Iic n).preimage Encodable.encode_injective.injOn).insert _

def mesh (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

abbrev Outcome := Ambient × Path

def ChildOK (n N m : ℕ) (a : Label m) (T : Set Outcome) :=
  (∀ x ∈ T, ∀ j, N ≤ j → block j < m →
    if signs j (pad a) then 0 < residualPart x.1 j else residualPart x.1 j < 0) ∧
  (∀ x ∈ T, ∀ y ∈ T, dist x.1 y.1 ≤ mesh n ∧ x.2 n = y.2 n)

def ForkOK (n : ℕ) (U V : Set Outcome) :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ l ∈ tests n, linear l x.1 ≠ linear l y.1

structure Tree (B : Set Path) (T : Set Ambient) (S : Type) extends Fork S where
  cell : S → Set Outcome
  small : ∀ n s m a b, ChildOK n (start s) m a (cell (step n s m a b))
  apart : ∀ n s m a, ForkOK n (cell (step n s m a false)) (cell (step n s m a true))
  mode : (∀ n s m a, ∀ x ∈ cell (step n s m a false), ∀ y ∈ cell (step n s m a true),
    x.2 ≠ y.2) ∨ (∃ p ∈ B, ∀ x ∈ cell root, x.2 = p ∧ (model x.1).Flat)
  limit : ∀ v : ℕ → S, v 0 = root →
    (∀ n, ∃ m a b, v (n+1) = step n (v n) m a b) →
    ∃ x : Outcome, x.1 ∈ T ∧ Admissible x.1 ∧ Exposed x.1 x.2 ∧ ∀ n, x ∈ cell (v n)

open PiNat
namespace Fork
variable {S : Type} (f : Fork S)

theorem walk_stable (u : ℕ → ℕ) (z : Bits × Bits) (n) :
    ∀ᶠ w in 𝓝 z, f.walk u w n = f.walk u z n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    have he : ∀ᶠ w in 𝓝 z, w.1 ∈ cylinder z.1 (u n) :=
      continuous_fst.continuousAt ((isOpen_cylinder _ _ _).mem_nhds (self_mem_cylinder _ _))
    have hd : ∀ᶠ w in 𝓝 z, w.2 ∈ cylinder z.2 (n+1) :=
      continuous_snd.continuousAt ((isOpen_cylinder _ _ _).mem_nhds (self_mem_cylinder _ _))
    filter_upwards [ih,he,hd] with w hw hw₁ hw₂
    have ht : trunc (u n) w.1 = trunc (u n) z.1 :=
      funext fun i => mem_cylinder_iff.mp hw₁ i i.isLt
    rw [walk,walk,hw,ht,mem_cylinder_iff.mp hw₂ n n.lt_succ_self]

theorem walk_same {u : ℕ → ℕ} {a b : Bits} (s : Bits) {n} (h : ∀ i < n, a i = b i) :
    f.walk u (s,a) n = f.walk u (s,b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walk,ih (fun i hi => h i (by omega)),h n n.lt_succ_self]

theorem fork_at {u : ℕ → ℕ} {a b : Bits} (s : Bits) (h : a ≠ b) :
    ∃ n, (∀ i < n, a i = b i) ∧ a n ≠ b n ∧
      f.walk u (s,a) n = f.walk u (s,b) n := by
  have e := Function.ne_iff.mp h
  let n := Nat.find e
  have eq : ∀ i < n, a i = b i := fun i hi => not_not.mp (Nat.find_min e hi)
  exact ⟨n,eq,Nat.find_spec e,f.walk_same s eq⟩
end Fork

end Construction
end Paper73
end
end

-- Adapted from Paper73/Harvest.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Tree
variable {B : Set Path} {T X : Set Ambient} {S : Type} (f : Tree B T S)
variable {u : ℕ → ℕ} {g : Bits × Bits → Outcome}

def Runs (f : Tree B T S) (u : ℕ → ℕ) (g : Bits × Bits → Outcome) :=
  ∀ z n, g z ∈ f.cell (f.walk u z n)
variable (h : f.Runs u g)
include h

theorem stable (z : Bits × Bits) (n) :
    ∀ᶠ w in 𝓝 z, dist (g w).1 (g z).1 ≤ mesh n ∧ (g w).2 n = (g z).2 n := by
  filter_upwards [f.walk_stable u z (n+1)] with w hw
  have hw' := h w (n+1)
  rw [hw] at hw'
  exact (f.small n (f.walk u z n) (u n) (trunc (u n) z.1) (z.2 n)).2 _ hw' _ (h z (n+1))

theorem split_at (s : Bits) {a b : Bits} (he : a ≠ b) :
    ∃ n, (∀ i < n, a i = b i) ∧ a n ≠ b n ∧
      (∀ l ∈ tests n, linear l (g (s,a)).1 ≠ linear l (g (s,b)).1) ∧
      ((g (s,a)).2 ≠ (g (s,b)).2 ∨ (∃ p ∈ B, ∀ x ∈ f.cell f.root,
        x.2 = p ∧ (model x.1).Flat)) := by
  obtain ⟨n,h₁,h₂,h₃⟩ := f.fork_at (u := u) s he
  have ha := h (s,a) (n+1)
  have hb := h (s,b) (n+1)
  simp only [Fork.walk,h₃] at ha hb
  refine ⟨n,h₁,h₂,?_⟩
  cases ea : a n <;> cases eb : b n <;> simp only [ea,eb] at h₂ ha hb
  · exact (h₂ rfl).elim
  · exact ⟨f.apart _ _ _ _ _ ha _ hb,
      f.mode.imp_left fun e => e _ _ _ _ _ ha _ hb⟩
  · exact ⟨fun l hl => (f.apart _ _ _ _ _ hb _ ha l hl).symm,
      f.mode.imp_left fun e => (e _ _ _ _ _ hb _ ha).symm⟩
  · exact (h₂ rfl).elim

theorem finite_levels (s : Bits) (l : Form) (c : ℝ) :
    {a | linear l (g (s,a)).1 = c}.Finite := by
  let m := Encodable.encode l
  refine (finite_univ : (univ : Set (Label m)).Finite).of_injOn (f := trunc m) (fun a _ => mem_univ _) ?_
  intro a ha b hb hab
  by_contra ne
  obtain ⟨n,_,hn,ht,_⟩ := f.split_at h s ne
  have hm : m ≤ n := le_of_not_gt fun e => hn (congrFun hab ⟨n,e⟩)
  exact ht l (Or.inr hm) (Eq.trans ha (Eq.symm hb))

theorem choices (s : Bits) :
    Function.Injective (fun a => (g (s,a)).2) ∨
      (∃ p ∈ B, ∀ a, (g (s,a)).2 = p ∧ (model (g (s,a)).1).Flat) := by
  by_cases e : ∃ p ∈ B, ∀ x ∈ f.cell f.root, x.2 = p ∧ (model x.1).Flat
  · obtain ⟨p,hp,hf⟩ := e
    exact .inr ⟨p,hp,fun a => hf _ (h (s,a) 0)⟩
  left
  intro a b eq
  by_contra ne
  obtain ⟨_,_,_,_,he⟩ := f.split_at h s ne
  exact (he.resolve_right e) eq

include f
omit h in
theorem candidate : ∃ c : Candidate B, range c.point ⊆ T ∧
    (∀ s l a, {u | linear l (c.point (s,u)) = a}.Finite) ∧
    ∀ᶠ k in (hyperfilter ℕ).toFilter, ∀ (z : Bits × Bits) j, block j = k →
      if signs j z.1 then 0 < residualPart (c.point z) j else residualPart (c.point z) j < 0 := by
  obtain ⟨u,hu⟩ := f.ends
  have ex (z : Bits × Bits) := f.limit (f.walk u z) rfl
    (fun n => ⟨u n,trunc (u n) z.1,z.2 n,rfl⟩)
  choose g hg using ex
  have run : f.Runs u g := fun z => (hg z).2.2.2
  let c : Candidate B := {
    point := fun z => (g z).1
    path := fun z => (g z).2
    cont := by
      refine continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff'.mpr ?_
      intro ε hε
      obtain ⟨n,hn⟩ := (mesh_zero.eventually (gt_mem_nhds hε)).exists
      filter_upwards [f.stable run z n] with w hw
      exact hw.1.trans_lt hn
    path_cont := by
      refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun z => ?_
      exact tendsto_const_nhds.congr' ((f.stable run z n).mono fun _ e => e.2.symm)
    valid := fun z => (hg z).2.1
    recorded := fun z => (hg z).2.2.1
    signed := by
      intro s a
      filter_upwards [hu] with k hk
      intro j hj
      obtain ⟨n,hN,hm⟩ := hk (s,a) j hj
      have hs := (f.small n (f.walk u (s,a) n) (u n) (trunc (u n) s) (a n)).1
        _ (run (s,a) (n+1)) j hN hm
      rwa [signs_trunc s hm] at hs
    few := fun s l c => (f.finite_levels run s l c).countable
    paths := f.choices run
    first_inj := by
      intro s a b e
      by_contra ne
      obtain ⟨n,_,_,ht,_⟩ := f.split_at run s ne
      exact ht (0,none) (mem_insert ..) (congrArg (linear (0,none)) e)
  }
  refine ⟨c,?_,fun s l a => f.finite_levels run s l a,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (hg z).1
  filter_upwards [hu] with k hk
  intro z j hj
  obtain ⟨n,hN,hm⟩ := hk z j hj
  have hs := (f.small n (f.walk u z n) (u n) (trunc (u n) z.1) (z.2 n)).1
    _ (run z (n+1)) j hN hm
  rw [signs_trunc z.1 hm] at hs
  exact hs

omit h in
theorem harvest (hX : Selected B X) : Full X T := by
  obtain ⟨c,hc,_⟩ := f.candidate
  exact (hX.meets c).mono hc
end Tree

end Construction
end Paper73
end
end

-- Adapted from Paper73/Obstacles.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

theorem row_cont (i : ℕ) : Continuous fun x : Ambient => x.val i :=
  (continuous_eval_const i).comp continuous_subtype_val

theorem correction_cont (i : ℕ) : Continuous fun x : Ambient => residualPart x i :=
  (continuous_eval_const i).comp residual_cont

theorem linear_cont (l : Form) : Continuous (linear l) := by
  change Continuous (fun x => linear l x)
  rcases l with ⟨i,_|⟨j,b⟩⟩
  · exact row_cont i
  by_cases h : i = j
  · simpa [linear,h,Pi.sub_def,Pi.add_def] using row_cont j
  cases b
  · simpa [linear,h,Pi.sub_def,Pi.add_def] using (row_cont i).sub (row_cont j)
  · simpa [linear,h,Pi.sub_def,Pi.add_def] using (row_cont i).add (row_cont j)

def paints (a : Bits) (x : Ambient) (j : ℕ) (δ : ℝ) :=
  if a j then δ < residualPart x j else residualPart x j < -δ

def Plane (D : Set Ambient) := ∃ l c, ∀ x ∈ D, linear l x = c

def Blocked (D : Set Ambient) := ∀ (N : ℕ) (δ : ℝ), 0 < δ →
  ∃ m ≥ N, ∃ a : Bits, ∀ x ∈ D, ¬ ∀ j ∈ Icc N m, paints a x j δ

def Obstacle (D : Set Ambient) := IsClosed D ∧ (Plane D ∨ Blocked D)
def Thin (D : Set Ambient) :=
  ∃ W : Set (Set Ambient), W.Countable ∧ (∀ V ∈ W, Obstacle V) ∧ D ⊆ ⋃₀ W

def Rich (F : Set Ambient) := ∀ U, IsOpen U → (F ∩ U).Nonempty →
  ¬ Obstacle (closure (F ∩ U))

theorem no_plane {F} (h : Rich F) {U} (ho : IsOpen U) (hne : (F ∩ U).Nonempty)
    (L : Set Form) (hL : L.Finite) (val : Form → ℝ) :
    ∃ x ∈ F ∩ U, ∀ l ∈ L, linear l x ≠ val l := by
  induction L, hL using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨hne.some,hne.some_mem,by simp⟩
  | @insert l L _ _ ih =>
    let W := {x | linear l x ≠ val l}
    have hw : IsOpen W := isOpen_ne_fun (linear_cont l) continuous_const
    have hv : (F ∩ (U ∩ W)).Nonempty := by
      by_contra hn
      apply h U ho hne
      refine ⟨isClosed_closure,.inl ⟨l,val l,?_⟩⟩
      have hh : F ∩ U ⊆ {x | linear l x = val l} := fun x hx =>
        by_contra fun he => hn ⟨x,hx.1,hx.2,he⟩
      exact fun _ e => closure_minimal hh (isClosed_eq (linear_cont l) continuous_const) e
    obtain ⟨x,⟨hx,hu,hx'⟩,hk⟩ := ih (ho.inter hw) hv
    exact ⟨x,⟨hx,hu⟩,by rintro m (rfl|hm); exact hx'; exact hk m hm⟩

theorem no_block {F} (h : Rich F) {U} (ho : IsOpen U) (hne : (F ∩ U).Nonempty) :
    ∃ N, ∀ m (a : Label m), ∃ W, IsOpen W ∧ W ⊆ U ∧ (F ∩ W).Nonempty ∧
      ∀ x ∈ W, ∀ j, N ≤ j → block j < m →
       if signs j (pad a) then 0 < residualPart x j else residualPart x j < 0 := by
  have hh : ¬ Blocked (closure (F ∩ U)) := fun e => h U ho hne ⟨isClosed_closure,.inr e⟩
  unfold Blocked at hh
  push Not at hh
  obtain ⟨N,δ,hδ,ok⟩ := hh
  refine ⟨N,fun m a => ?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (large_block.eventually (eventually_ge_atTop m))
  let b := fun j => signs j (pad a)
  obtain ⟨x,hx,hs⟩ := ok (max K N) (le_max_right ..) b
  let V := ⋂ j ∈ Icc N (max K N), {y | paints b y j δ}
  have hv : IsOpen V := by
    refine (finite_Icc _ _).isOpen_biInter fun j _ => ?_
    unfold paints
    cases b j
    · exact isOpen_lt (correction_cont j) continuous_const
    · exact isOpen_lt continuous_const (correction_cont j)
  have hm : x ∈ V := mem_iInter₂.mpr hs
  obtain ⟨y,hy,hf,hu⟩ := mem_closure_iff.mp hx V hv hm
  refine ⟨U ∩ V,ho.inter hv,inter_subset_left,⟨y,hf,hu,hy⟩,?_⟩
  intro z hz j hj hj'
  have hn : j < K := lt_of_not_ge fun e => hj'.not_ge (hK _ e)
  have he : paints b z j δ := mem_iInter₂.mp hz.2 j ⟨hj,hn.le.trans (le_max_left ..)⟩
  unfold paints b at he
  split at he <;> simp only [*,Bool.false_eq_true,↓reduceIte] <;> linarith

end Construction
end Paper73
end
end

-- Adapted from Paper73/FixedCells.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Fixed

structure Region (F : Set Ambient) where
  U : Set Ambient
  op : IsOpen U
  ne : (F ∩ U).Nonempty

variable {F : Set Ambient}
def body (s : Region F) := closure (F ∩ s.U)

theorem inside (hF : IsClosed F) (s : Region F) : body s ⊆ F :=
  closure_minimal inter_subset_left hF

theorem shrink (W : Set Ambient) (hw : IsOpen W) (x) (hx : x ∈ F ∩ W) (n : ℕ) :
    ∃ s : Region F, body s ⊆ W ∧ ∀ a ∈ body s, ∀ b ∈ body s, dist a b ≤ mesh n := by
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp hw x hx.2
  let t := min r (mesh n) / 2
  have ht : 0 < t := half_pos (lt_min hr (mesh_pos _))
  let s : Region F := ⟨ball x t,isOpen_ball,⟨x,hx.1,mem_ball_self ht⟩⟩
  have hsub : body s ⊆ closedBall x t :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨s,hsub.trans ((closedBall_subset_ball ?_).trans he),?_⟩
  · unfold t; linarith [min_le_left r (mesh n)]
  intro a ha b hb
  have h₁ := mem_closedBall.mp (hsub ha)
  have h₂ := mem_closedBall.mp (hsub hb)
  refine (dist_triangle_right a b x).trans ?_
  unfold t at *
  linarith [min_le_right r (mesh n)]

theorem choose_pair (h : Rich F) (W) (hw : IsOpen W) (hne : (F ∩ W).Nonempty) (n : ℕ) :
    ∃ r : Bool → Region F,
      (∀ b, body (r b) ⊆ W ∧ ∀ x ∈ body (r b), ∀ y ∈ body (r b), dist x y ≤ mesh n) ∧
      (∀ x ∈ body (r false), ∀ y ∈ body (r true), ∀ l ∈ tests n, linear l x ≠ linear l y) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,he⟩ := no_plane h hw ⟨x,hx⟩ _ (finite_tests n) (fun l => linear l x)
  let V := ⋂ l ∈ tests n, {z : Ambient × Ambient | linear l z.2 ≠ linear l z.1}
  have ho : IsOpen V := (finite_tests n).isOpen_biInter fun l _ =>
    isOpen_ne_fun ((linear_cont l).comp continuous_snd) ((linear_cont l).comp continuous_fst)
  have hv : (x,y) ∈ V := mem_iInter₂.mpr he
  obtain ⟨U,D,hu,hd,hx',hy',hsub⟩ := isOpen_prod_iff.mp ho x y hv
  obtain ⟨s,hs,hs'⟩ := shrink (F := F) _ (hw.inter hu) x ⟨hx.1,hx.2,hx'⟩ n
  obtain ⟨t,ht,ht'⟩ := shrink (F := F) _ (hw.inter hd) y ⟨hy.1,hy.2,hy'⟩ n
  refine ⟨fun b => if b then t else s,?_,?_⟩
  · rintro (_|_)
    · exact ⟨hs.trans inter_subset_left,hs'⟩
    · exact ⟨ht.trans inter_subset_left,ht'⟩
  intro a ha b hb l hl
  have h' : (a,b) ∈ V := hsub ⟨(hs ha).2,(ht hb).2⟩
  exact (show linear l b ≠ linear l a from mem_iInter₂.mp h' l hl).symm

theorem nested {Y : Type} [MetricSpace Y] [CompleteSpace Y] {D : ℕ → Set Y}
    (hc : ∀ n, IsClosed (D n)) (hne : ∀ n, (D n).Nonempty) (hi : Antitone D)
    (hs : ∀ n, ∀ x ∈ D (n+1), ∀ y ∈ D (n+1), dist x y ≤ mesh n) :
    ∃ x, ∀ n, x ∈ D n := by
  choose z hz using hne
  have h : CauchySeq (fun i => z (i+1)) := by
    refine cauchySeq_of_le_tendsto_0 _ ?_ mesh_zero
    intro i j n hin hjn
    exact hs n _ (hi (by omega : n+1 ≤ i+1) (hz _)) _ (hi (by omega : n+1 ≤ j+1) (hz _))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨x,fun n => (hc n).mem_of_tendsto hx ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  exact hi (by omega : n ≤ k+1) (hz _)

end Fixed

end Construction
end Paper73
end
end

-- Adapted from Paper73/FixedHarvest.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def OnPath (p : Path) (x : Ambient) := Admissible x ∧ Exposed x p ∧ (model x).Flat

namespace Fixed
variable {F : Set Ambient}

def cell (p : Path) (s : Region F) : Set Outcome := {x | x.1 ∈ body s ∧ x.2 = p}

theorem fork (p : Path) (hf : IsClosed F) (h : Rich F) (s : Region F) :
    ∃ N, ∀ n m (a : Label m), ∃ r : Bool → Region F,
      (∀ b, body (r b) ⊆ body s ∧ ChildOK n N m a (cell p (r b))) ∧
      ForkOK n (cell p (r false)) (cell p (r true)) := by
  obtain ⟨N,hN⟩ := no_block h s.op s.ne
  refine ⟨N,fun n m a => ?_⟩
  obtain ⟨W,hw,hu,hn,hs⟩ := hN m a
  obtain ⟨r,hr,he⟩ := choose_pair h W hw hn n
  refine ⟨r,fun b => ⟨?_,?_,?_⟩,fun x hx y hy => he _ hx.1 _ hy.1⟩
  · intro x hx
    exact subset_closure ⟨inside hf _ hx,hu ((hr b).1 hx)⟩
  · exact fun x hx => hs _ ((hr b).1 hx.1)
  · exact fun x hx y hy => ⟨(hr b).2 _ hx.1 _ hy.1,congrFun (hx.2.trans hy.2.symm) n⟩

theorem harvest {B X p} (sel : Selected B X) (hp : p ∈ B) (hf : IsClosed F)
    (hn : F.Nonempty) (valid : ∀ x ∈ F, OnPath p x) (h : Rich F) : Full X F := by
  choose N good using fork p hf h
  choose step hs using good
  let t : Tree B F (Region F) := {
    root := ⟨univ,isOpen_univ,by simpa using hn⟩
    start := N
    step := fun n s => step s n
    cell := cell p
    small := fun n s m a b => ((hs s n m a).1 b).2
    apart := fun n s m a => (hs s n m a).2
    mode := .inr ⟨p,hp,fun x hx => ⟨hx.2,(valid _ (inside hf _ hx.1)).2.2⟩⟩
    limit := by
      intro v _ hv
      have he (n : ℕ) : body (v (n+1)) ⊆ body (v n) ∧
          ∀ x ∈ body (v (n+1)), ∀ y ∈ body (v (n+1)), dist x y ≤ mesh n := by
        obtain ⟨m,a,b,eq⟩ := hv n
        rw [eq]
        have hb := (hs (v n) n m a).1 b
        exact ⟨hb.1,fun x hx y hy => (hb.2.2 (x,p) ⟨hx,rfl⟩ (y,p) ⟨hy,rfl⟩).1⟩
      obtain ⟨x,hx⟩ := nested (D := fun n => body (v n)) (fun _ => isClosed_closure)
        (fun n => (v n).ne.mono subset_closure) (antitone_nat_of_succ_le (fun n => (he n).1))
        (fun n => (he n).2)
      have hx' := inside hf _ (hx 0)
      exact ⟨(x,p),hx',(valid _ hx').1,(valid _ hx').2.1,fun n => ⟨hx n,rfl⟩⟩
  }
  exact t.harvest sel
end Fixed

end Construction
end Paper73
end
end

-- Adapted from Paper73/Thin.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

variable {D E F : Set Ambient}

theorem Thin.subset (h : Thin D) (he : E ⊆ D) : Thin E := by
  obtain ⟨W,hw,ha,hb⟩ := h
  exact ⟨W,hw,ha,he.trans hb⟩

theorem Thin.union (h : Thin D) (he : Thin E) : Thin (D ∪ E) := by
  obtain ⟨W,hw,ha,hb⟩ := h
  obtain ⟨V,hv,hc,hd⟩ := he
  exact ⟨W ∪ V,hw.union hv,fun U hu => hu.elim (ha U) (hc U),
    by rw [sUnion_union]; exact union_subset_union hb hd⟩

theorem Obstacle.thin (h : Obstacle D) : Thin D :=
  ⟨{D},countable_singleton _,by simpa,by simp⟩

theorem Thin.cover {ι : Type} (U : ι → Set Ambient) (r : Set ι) (hr : r.Countable)
    (ht : ∀ i, Thin (D ∩ U i)) (h : E ⊆ D) (he : E ⊆ ⋃ i ∈ r, U i) : Thin E := by
  choose W hw ha hb using ht
  refine ⟨⋃ i ∈ r, W i,hr.biUnion (fun i _ => hw i),?_,?_⟩
  · intro V hv
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hv
    exact ha i _ hi
  · intro x hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (he hx)
    obtain ⟨V,hv,hx'⟩ := hb i ⟨h hx,hu⟩
    exact ⟨V,mem_iUnion₂.mpr ⟨i,hi,hv⟩,hx'⟩

theorem rich_part (hf : IsClosed F) (hs : IsSeparable F) (ht : ¬ Thin F) :
    ∃ D ⊆ F, IsClosed D ∧ D.Nonempty ∧ Rich D := by
  let I := {U : Set Ambient // IsOpen U ∧ Thin (F ∩ U)}
  let O := ⋃ i : I, i.val
  have ho : IsOpen O := isOpen_iUnion fun i => i.property.1
  haveI : SecondCountableTopology ↥(F ∩ O) :=
    (hs.mono inter_subset_left).secondCountableTopology
  obtain ⟨r,hr,he⟩ := (IsLindelof.of_coe (s := F ∩ O)).elim_countable_subcover
    (fun i : I => i.val) (fun i => i.property.1) inter_subset_right
  have hO : Thin (F ∩ O) := Thin.cover _ _ hr (fun i => i.property.2) inter_subset_left he
  refine ⟨F \ O,sdiff_subset,hf.sdiff ho,?_,?_⟩
  · by_contra! hem
    apply ht
    exact hO.subset fun x hx => ⟨hx,by_contra fun e => by
      have h : x ∈ F \ O := ⟨hx,e⟩; rw [hem] at h; exact h⟩
  intro U hu hn hbad
  have hu' : Thin (F ∩ U) := by
    refine (hO.union hbad.thin).subset ?_
    intro x hx
    by_cases e : x ∈ O
    · exact .inl ⟨hx.1,e⟩
    exact .inr (subset_closure ⟨⟨hx.1,e⟩,hx.2⟩)
  obtain ⟨x,⟨_,hx⟩,hx'⟩ := hn
  exact hx (mem_iUnion.mpr ⟨⟨U,hu,hu'⟩,hx'⟩)

/-- The thinness proposition on any closed separable set of flat representations with
one fixed path. Closed charts are instances of this statement. -/
theorem thin_on_path {B X p} (sel : Selected B X) (hp : p ∈ B)
    (hf : IsClosed F) (hs : IsSeparable F) (valid : ∀ x ∈ F, OnPath p x)
    (few : ¬ Full X F) : Thin F := by
  by_contra h
  obtain ⟨D,hd,hc,hn,hr⟩ := rich_part hf hs h
  exact few ((Fixed.harvest sel hp hc hn (fun x hx => valid _ (hd hx)) hr).mono hd)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Patch.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def Tracks (f : ℕ → ℝ) (P : Profile) :=
  Tendsto (fun i => f i - P (symbol i)) atTop (𝓝 0)

theorem realize (r : Rep) {f : ℕ → ℝ} (hf : Tracks f r.profile) :
    ∃ x : Ambient, proj x = r.profile ∧ ∀ i, x.val i = f i := by
  let g i := f i - r.profile (symbol i)
  have hg : Tendsto g atTop (𝓝 0) := hf
  obtain ⟨b,hb⟩ := hg.norm.bddAbove_range
  let v := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g b (fun i => hb (mem_range_self _))
  let w := v + readout r.profile
  have hw (i) : w i = f i := sub_add_cancel _ _
  have h : Follows w r.profile := by
    simpa only [Follows,hw,Tracks] using hf
  exact ⟨⟨w,r,h⟩,exact_model h,hw⟩

def point (r : Rep) (f : ℕ → ℝ) (hf : Tracks f r.profile) := (realize r hf).choose
theorem point_proj (r : Rep) (f) (hf) : proj (point r f hf) = r.profile :=
  (realize r hf).choose_spec.1
theorem point_eval (r : Rep) (f) (hf) (i) : (point r f hf).val i = f i :=
  (realize r hf).choose_spec.2 i

theorem ambient_dist {x y : Ambient} {b : ℝ} (h : ∀ i, |x.val i - y.val i| ≤ b) :
    dist x y ≤ b :=
  BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr (fun i => by rw [Real.dist_eq]; exact h i)

theorem replace_rows (x : Ambient) (f : ℕ → ℝ) (hf : ∀ᶠ i in atTop, f i = x.val i) :
    ∃ y : Ambient, proj y = proj x ∧ ∀ i, y.val i = f i :=
  realize (model x) (Tendsto.congr' (hf.mono fun i hi => congrArg
    (fun a => a - proj x (symbol i)) hi.symm) (tracks x))

theorem shift_row (x : Ambient) (l : Form) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball x r, proj y = proj x ∧ linear l y ≠ linear l x := by
  let f (i : ℕ) := if i = l.1 then x.val i + r/2 else x.val i
  obtain ⟨y,hy,ev⟩ := replace_rows x f ((eventually_gt_atTop l.1).mono fun i h => if_neg h.ne')
  have hd : dist y x ≤ r/2 := by
    apply ambient_dist
    intro i
    rw [ev]
    unfold f
    split <;> simp [abs_of_pos (half_pos hr)]
    positivity
  have hl : linear l y = linear l x + r/2 := by
    rcases l with ⟨i,_|⟨j,b⟩⟩
    · exact ev i |>.trans (if_pos rfl)
    by_cases e : i = j
    · simp [linear,ev,f,e]
    cases b <;> simp [linear,ev,f,e,Ne.symm e] <;> ring
  exact ⟨y,hd.trans_lt (half_lt_self hr),hy,by linarith⟩

theorem paint_rows (x : Ambient) {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ m ≥ N, ∀ a : Bits, ∃ y ∈ ball x r,
      proj y = proj x ∧ ∀ j ∈ Icc N m, paints a y j (r/4) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tracks x).small (by positivity : 0 < r/4))
  refine ⟨N,fun m _ a => ?_⟩
  let f (j : ℕ) := if j ∈ Icc N m then proj x (symbol j) +
    (if a j then r/2 else -(r/2)) else x.val j
  obtain ⟨y,hy,ev⟩ := replace_rows x f ((eventually_gt_atTop m).mono
    fun j h => if_neg (fun e => h.not_ge e.2))
  have hd : dist y x ≤ 3*r/4 := by
    apply ambient_dist
    intro i
    rw [ev]
    unfold f
    split
    next h =>
      have ht := hN i h.1
      rw [Real.dist_eq,abs_lt] at ht
      split <;> rw [abs_le] <;> constructor <;> linarith
    next => rw [sub_self,abs_zero]; positivity
  refine ⟨y,hd.trans_lt (by linarith),hy,fun j hj => ?_⟩
  have he : residualPart y j = f j - proj x (symbol j) := by
    change y.val j - proj y (symbol j) = _
    rw [ev,hy]
  unfold paints
  rw [he,show f j = _ from if_pos hj]
  split <;> linarith


end Construction
end Paper73
end
end

-- Adapted from Paper73/DenseFiber.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def layer (f : Profile) := {x : Ambient | proj x = f}
theorem closed_layer (f : Profile) : IsClosed (layer f) :=
  isClosed_eq proj_cont continuous_const

theorem rich_layer (f : Profile) (U : Set Ambient) (ho : IsOpen U) :
    Rich (closure (layer f ∩ U)) := by
  intro V hv hn hf
  obtain ⟨z,hz,hz'⟩ := hn
  obtain ⟨x,hV,hx,hU⟩ := mem_closure_iff.mp hz V hv hz'
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp (ho.inter hv) x ⟨hU,hV⟩
  have mem (y) (hy : y ∈ ball x r) (hp : proj y = proj x) :
      y ∈ closure (closure (layer f ∩ U) ∩ V) :=
    subset_closure ⟨subset_closure ⟨hp.trans hx,(he hy).1⟩,(he hy).2⟩
  rcases hf.2 with ⟨l,c,hc⟩|hb
  · obtain ⟨y,hy,hp,hn⟩ := shift_row x l hr
    exact hn ((hc _ (mem y hy hp)).trans (hc _ (mem x (mem_ball_self hr) rfl)).symm)
  obtain ⟨N,hN⟩ := paint_rows x hr
  obtain ⟨m,hm,a,ha⟩ := hb N (r/4) (by positivity)
  obtain ⟨y,hy,hp,hs⟩ := hN m hm a
  exact ha _ (mem y hy hp) hs

def Rep.Simple (r : Rep) :=
  ∀ i j, ¬ Rational (r.u i) → ¬ Rational (r.u j) → r.u i = r.u j

theorem good_layer {r : Rep} (hs : r.Simple) (hf : r.Flat) :
    ∀ x ∈ layer r.profile, OnPath r.path x := by
  intro x hx
  refine ⟨?_,⟨r,hx,rfl⟩,(flat_iff hx).mpr hf⟩
  have hr : Rational (depth 0 x) := ⟨1,by simp [depth]⟩
  rintro (_|i) (_|j) hi hj
  · exact (hi hr).elim
  · exact (hi hr).elim
  · exact (hj hr).elim
  simp only [depth_model,same_weights hx] at *
  exact hs _ _ hi hj

theorem Full.remove {X Z T : Set Ambient} (h : Full X T) (hs : #(X \ Z : Set Ambient) < 𝔠) :
    Full Z T := by
  have he := remaining (s := X ∩ T) h hs
  refine le_antisymm ((mk_set_le _).trans ambient_le)
    (he.ge.trans (mk_le_mk_of_subset ?_))
  exact fun x hx => ⟨by_contra fun hn => hx.2 ⟨hx.1.1,hn⟩,hx.1.2⟩

theorem dense_fiber {B X} (sel : Selected B X) {r : Rep} (hp : r.path ∈ B)
    (hs : r.Simple) (hf : r.Flat) {U : Set Ambient} (ho : IsOpen U)
    (hne : (layer r.profile ∩ U).Nonempty) : Full X (layer r.profile ∩ U) := by
  obtain ⟨x,hx,hu⟩ := hne
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hu
  let F := closure (layer r.profile ∩ ball x (ε/2))
  have sub : F ⊆ layer r.profile := closure_minimal inter_subset_left (closed_layer _)
  have ne : F.Nonempty := ⟨x,subset_closure ⟨hx,mem_ball_self (half_pos hε)⟩⟩
  refine (Fixed.harvest sel hp isClosed_closure ne (fun y hy => good_layer hs hf y (sub hy))
    (rich_layer _ _ isOpen_ball)).mono (subset_inter sub ?_)
  exact (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall).trans
    ((closedBall_subset_ball (half_lt_self hε)).trans he)


end Construction
end Paper73
end
end

-- Adapted from Paper73/Approximate.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

/-- Any initSeg admits an extension in B. -/
theorem Split.extend {B} (h : Split B) (p : Path) (n : ℕ) :
    ∃ q ∈ B, ∀ i < n, p i = q i := by
  let f (s : Bits) (i : ℕ) : Tip := if i < n then p i else
    (fun _ => s (i-n) : Bits)
  have fc : Continuous f := by
    refine continuous_pi fun i => ?_
    by_cases e : i < n
    · simpa [f,e] using (continuous_const (X := Bits) (y := p i))
    let g : Bool → Tip := fun b _ => b
    simp only [f, e, ↓reduceIte]
    exact
      (continuous_of_discreteTopology (f := g)).comp
        (continuous_apply (i-n) (A := fun _ : ℕ => Bool))
  have fi : Function.Injective f := by
    intro a b he
    funext i
    have ht : (f a (i+n) : Bits) 0 = (f b (i+n) : Bits) 0 := by rw [he]
    simpa [f,Nat.not_lt.mpr (Nat.le_add_left n i)] using ht
  have hc := (h (range f) ⟨f,fc,fi,rfl⟩).1
  have hn : (range f ∩ B).Nonempty := by
    by_contra! e
    rw [e,mk_eq_zero] at hc
    exact continuum_pos.ne hc
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hn
  exact ⟨f s,hs,fun i hi => by simp [f,hi]⟩

theorem cut_branch {B} (split : Split B) (r : Rep) (n : ℕ)
    (hs : r.Simple) (X) (sel : Selected B X) {U} (ho : IsOpen U)
    (hne : (layer (r.cut n).profile ∩ U).Nonempty) :
    Full X (layer (r.cut n).profile ∩ U) := by
  obtain ⟨p,hp,he⟩ := split.extend r.path n
  let t : Rep := ⟨p,(r.cut n).u,(r.cut n).bound⟩
  have eq (i) : t.u i = if i < n then r.u i else 0 := rfl
  have hf : t.Flat := ⟨n,fun i hi => by simp [eq,not_lt.mpr hi]⟩
  have hl (i) (hi : ¬ Rational (t.u i)) : i < n := by
    by_contra h
    exact hi ⟨0,by simp [eq,h]⟩
  have ht : t.Simple := by
    intro i j hi hj
    have ha := hl _ hi
    have hb := hl _ hj
    rw [eq,if_pos ha] at hi ⊢
    rw [eq,if_pos hb] at hj ⊢
    exact hs _ _ hi hj
  have h : t.profile = (r.cut n).profile := by
    refine same_profile (fun _ => rfl) ?_
    intro i hi
    rw [eq] at hi
    split at hi
    next e => exact pre_congr fun j hj => (he j (by omega)).symm
    next => exact (lt_irrefl _ hi).elim
  rw [← h] at hne ⊢
  exact dense_fiber sel hp ht hf ho hne

theorem partial_close {r s : Rep} {n : ℕ} {δ : ℝ}
    (h : ∀ i < n, ∀ d, |r.u i * coeff C (tape r.path d) i -
      s.u i * coeff C (tape s.path d) i| ≤ δ) :
    dist r.profile s.profile ≤ 2*tailBound n + n*δ := by
  have he : dist (r.cut n).profile (s.cut n).profile ≤ n*δ := by
    apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro d
    rw [Real.dist_eq,cut_partial,cut_partial,partialSum,partialSum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.range n)
      (fun i hi => h i (Finset.mem_range.mp hi) d))
  linarith [dist_triangle_left r.profile s.profile (r.cut n).profile,
    dist_triangle (r.cut n).profile (s.cut n).profile s.profile,(truncate r r n).2,
    (truncate s s n).2,dist_comm r.profile (r.cut n).profile,
    dist_comm (r.cut n).profile s.profile]

theorem term_same {r s : Rep} {i : ℕ} (he : node r.path i = node s.path i) {δ : ℝ}
    (hu : |r.u i - s.u i| ≤ δ) (d : Display) :
    |r.u i * coeff C (tape r.path d) i - s.u i * coeff C (tape s.path d) i| ≤ δ := by
  have hc : |coeff C (tape s.path d) i| ≤ 1 :=
    (coeff_exact ..).trans (pow_le_one₀ (by norm_num) (by norm_num))
  rw [same_tape he,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hu

end Construction
end Paper73
end
end

-- Adapted from Paper73/Round.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

theorem rat_upper (t : ℝ) (ht : 0 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, Rational a ∧ 0 < a ∧ t ≤ a ∧ a ≤ t+δ ∧ (0 < t → Rational t → a = t) := by
  by_cases e : 0 < t ∧ Rational t
  · exact ⟨t,e.2,e.1,le_rfl,le_add_of_nonneg_right hd.le,fun _ _ => rfl⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right t hd)
  exact ⟨q,⟨q,rfl⟩,ht.trans_lt hq,hq.le,hq'.le,fun a b => (e ⟨a,b⟩).elim⟩

theorem round_weights (r : Rep) {δ : ℝ} (hd : 0 < δ) {a : ℝ}
    (ha : r.u 0 ≤ a) (ha' : a ≤ 1) :
    ∃ t : Rep, t.path = r.path ∧ t.Simple ∧
      (a = r.u 0 → t.u 0 = r.u 0) ∧
      (∀ i, |t.u i - r.u i| ≤ δ) ∧
      (∀ i, 0 < r.u i → Rational (r.u i) → t.u i = r.u i) ∧
      (0 < a → Rational a → ∀ i, 0 < t.u i ∧ Rational (t.u i)) := by
  choose v hv hp lo hi eq using fun i => rat_upper (r.u i) (r.u.nonneg i) hd
  let w : ℕ → ℝ := Nat.rec (min a (v 0)) (fun i b => min b (v (i+1)))
  have base : w 0 = min a (v 0) := rfl
  have step (i) : w (i+1) = min (w i) (v (i+1)) := rfl
  have down : Antitone w := antitone_nat_of_succ_le fun i => min_le_left .. 
  have hw (i) : r.u i ≤ w i := by
    induction i with
    | zero => exact le_min ha (lo _)
    | succ i ih => exact le_min ((r.u.anti (Nat.le_succ _)).trans ih) (lo _)
  have hh (i) : w i ≤ v i := by cases i <;> exact min_le_right ..
  have casesW (i) : w i = a ∨ (0 < w i ∧ Rational (w i)) := by
    induction i with
    | zero =>
      rw [base]
      rcases min_choice a (v 0) with e|e
      · exact .inl e
      · rw [e]; exact .inr ⟨hp _,hv _⟩
    | succ i ih =>
      rw [step]
      rcases min_choice (w i) (v (i+1)) with e|e
      · rwa [e]
      · rw [e]; exact .inr ⟨hp _,hv _⟩
  let t : Rep := ⟨r.path,⟨w,fun i => (r.u.nonneg i).trans (hw i),down⟩,(min_le_left ..).trans ha'⟩
  refine ⟨t,rfl,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    exact ((casesW i).resolve_right (fun e => hi e.2)).trans
      ((casesW j).resolve_right (fun e => hj e.2)).symm
  · intro e
    exact le_antisymm ((show w 0 ≤ a from min_le_left ..).trans_eq e) (hw _)
  · intro i
    rw [abs_of_nonneg (sub_nonneg.mpr (hw i))]
    exact sub_le_iff_le_add'.mpr ((hh i).trans (hi i))
  · intro i h h'
    exact le_antisymm ((hh i).trans_eq (eq i h h')) (hw _)
  · intro h h' i
    rcases casesW i with e|e
    · change 0 < w i ∧ Rational (w i)
      rw [e]
      exact ⟨h,h'⟩
    · exact e

theorem precision {ε : ℝ} (he : 0 < ε) (K : ℕ) :
    ∃ n > K, ∃ δ > 0, 2*tailBound n + (n : ℝ)*(2*δ) < ε := by
  obtain ⟨n,hk,hn⟩ := ((eventually_gt_atTop K).and
    (tail_zero.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨n,hk,ε/(8*n),by positivity,?_⟩
  rw [show (n : ℝ)*(2*(ε/(8*n))) = ε/4 by field_simp; ring]
  linarith

theorem approximation (r : Rep) {ε : ℝ} (he : 0 < ε) (K : ℕ) {a : ℝ}
    (ha : r.u 0 ≤ a) (ha' : a ≤ 1) :
    ∃ n > K, ∃ t : Rep, t.path = r.path ∧ t.Simple ∧
      dist (t.cut n).profile r.profile < ε ∧ (a = r.u 0 → t.u 0 = r.u 0) ∧
      (∀ i, 0 < r.u i → Rational (r.u i) → t.u i = r.u i) ∧
      (0 < a → Rational a → ∀ i, 0 < t.u i ∧ Rational (t.u i)) := by
  obtain ⟨n,hn,δ,hd,h⟩ := precision he K
  obtain ⟨t,ht,hs,h₀,hw,hp,hq⟩ := round_weights r hd ha ha'
  refine ⟨n,hn,t,ht,hs,lt_of_le_of_lt (partial_close (n := n) (δ := 2*δ) ?_) h,h₀,hp,hq⟩
  intro i hi d
  refine term_same (by change node t.path i = _; rw [ht]) ?_ d
  change |(if i < n then t.u i else 0) - r.u i| ≤ _
  rw [if_pos hi]
  exact (hw i).trans (by linarith)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Levels.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def translate (x : Ambient) (r : Rep) : Ambient :=
  ⟨readout r.profile + residualPart x,r,show _ ∈ fiber r.profile by
    rw [fiber_eq]; exact mem_image_of_mem _ (residual_null x)⟩

@[simp] theorem translate_proj (x : Ambient) (r : Rep) : proj (translate x r) = r.profile :=
  exact_model (r := r) (show _ ∈ fiber r.profile by
    rw [fiber_eq]; exact mem_image_of_mem _ (residual_null x))

theorem translate_dist (x : Ambient) (r : Rep) :
    dist (translate x r) x = dist r.profile (proj x) := by
  change dist (readout r.profile + residualPart x) x.val = _
  rw [representation x,dist_eq_norm,add_sub_add_right_eq_sub,← dist_eq_norm,
    readout_isometry.dist_eq]

theorem depth_of {x : Ambient} {r : Rep} (h : proj x = r.profile) (n) :
    depth (n+1) x = r.u n := (depth_model _ _).trans (same_weights h _)

theorem height_mem (x : Ambient) : height x ∈ Icc (0 : ℝ) 1 := by
  rw [height,depth_model]
  exact ⟨(model x).u.nonneg _,(model x).bound⟩

theorem height_norm (x : Ambient) : ‖proj x‖ = height x := by
  rw [height,depth_model]
  exact norm_profile _

theorem height_diff (x y : Ambient) : |height x - height y| ≤ dist (proj x) (proj y) := by
  rw [← height_norm,← height_norm,dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

theorem Full.ne {X T : Set Ambient} (h : Full X T) : (X ∩ T).Nonempty := by
  rw [← nonempty_coe_sort,← mk_ne_zero_iff,show #(X ∩ T : Set Ambient) = 𝔠 from h]
  exact continuum_pos.ne'

theorem dense_height {B X} (sp : Split B) (sel : Selected B X)
    (x : Ambient) {ε : ℝ} (he : 0 < ε) :
    Full X (ball x ε ∩ {y | height y = height x}) := by
  obtain ⟨n,hn,t,_,hs,hd,h₀,_⟩ := approximation (model x) he 0 le_rfl (model x).bound
  have ha : (layer (t.cut n).profile ∩ ball x ε).Nonempty :=
    ⟨translate x (t.cut n),translate_proj ..,mem_ball.mpr ((translate_dist ..).trans_lt hd)⟩
  refine (cut_branch sp t n hs X sel isOpen_ball ha).mono ?_
  intro y hy
  refine ⟨hy.2,?_⟩
  change height y = height x
  unfold height
  rw [depth_of hy.1 0,depth_model]
  change (if 0 < n then t.u 0 else 0) = _
  rw [if_pos hn,h₀ rfl]

theorem ambient_dense {B X} (sp : Split B) (sel : Selected B X) : Dense X := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨y,hy,hy',_⟩ := (dense_height sp sel x he).ne
  exact ⟨y,hy,by rw [dist_comm]; exact hy'⟩

theorem change_height (x : Ambient) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ∃ y, height y = a ∧ dist y x = |height x - a| := by
  rcases (height_mem x).1.eq_or_lt with e|h
  · let r : Rep := ⟨default,Weights.flat a ha.1,ha.2⟩
    have hz : proj x = 0 := norm_eq_zero.mp ((height_norm _).trans e.symm)
    refine ⟨translate x r,depth_of (translate_proj ..) 0,?_⟩
    rw [translate_dist,hz,dist_zero_right,norm_profile,← e,zero_sub,abs_neg,abs_of_nonneg ha.1]
    rfl
  let c := a / height x
  have hc : 0 ≤ c := div_nonneg ha.1 h.le
  have hh : c * (model x).u 0 = a := by
    rw [← depth_model]
    exact div_mul_cancel₀ _ h.ne'
  let r : Rep := ⟨(model x).path,⟨fun n => c * (model x).u n,
      fun n => mul_nonneg hc ((model x).u.nonneg _),fun _ _ e =>
        mul_le_mul_of_nonneg_left ((model x).u.anti e) hc⟩,hh.trans_le ha.2⟩
  have eq : r.profile = c • proj x := by
    ext d
    change ∑' n, c * (model x).u n * coeff C (tape (model x).path d) n =
      c * ∑' n, (model x).u n * coeff C (tape (model x).path d) n
    rw [← tsum_mul_left]
    exact tsum_congr fun n => mul_assoc .. 
  refine ⟨translate x r,(depth_of (translate_proj ..) 0).trans hh,?_⟩
  rw [translate_dist,eq,dist_eq_norm,show c • proj x - proj x = (c-1) • proj x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
    height_norm,show |c-1| * height x = |(c-1)*height x| by rw [abs_mul,abs_of_pos h],sub_mul,one_mul]
  rw [show c * height x = a from div_mul_cancel₀ _ h.ne',abs_sub_comm]

end Construction
end Paper73
end
end

-- Adapted from Paper73/BallImage.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def Level (Z : Set Ambient) (a : ℝ) := {x ∈ Z | height x = a}
variable {B : Set Path} {X Z : Set Ambient}
variable (sp : Split B) (sel : Selected B X) (few : #(X \ Z : Set Ambient) < 𝔠)

include sp sel few

theorem level_near (x : Ambient) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {r : ℝ} (h : |height x - a| < r) :
    ∃ y ∈ Level Z a, dist x y < r := by
  obtain ⟨w,hw,hd⟩ := change_height x ha
  obtain ⟨y,hy,hy',he⟩ := ((dense_height sp sel w (sub_pos.mpr h)).remove few).ne
  refine ⟨y,⟨hy,Eq.trans he hw⟩,?_⟩
  have hh := mem_ball.mp hy'
  linarith [dist_triangle_right x y w,dist_comm x w]

theorem level_distance (x : Ambient) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    infDist x (Level Z a) = |height x - a| ∧
    (Z ⊆ X → x ∈ Z → height x ≠ a → ∀ y ∈ Level Z a, infDist x (Level Z a) < dist x y) := by
  obtain ⟨y,hy,_⟩ := level_near sp sel few x ha (lt_add_one _)
  have eq : infDist x (Level Z a) = |height x - a| := by
    refine le_antisymm ?_ ((le_infDist ⟨y,hy⟩).mpr ?_)
    · by_contra! h
      exact (lt_irrefl _) ((infDist_lt_iff ⟨y,hy⟩).mpr (level_near sp sel few x ha h))
    · intro z hz
      rw [← hz.2]
      exact (height_diff ..).trans (proj_short ..)
  refine ⟨eq,fun hz hx ne w hw => ?_⟩
  rw [eq,← hw.2]
  exact (height_diff ..).trans_lt (sel.peaks _ (hz hx) _ (hz hw.1)
    (fun e => ne ((congrArg height e).trans hw.2)))

theorem ball_image (hz : Z ⊆ X) {x} (hx : x ∈ Z) {r : ℝ} (hr : 0 < r) :
    height '' (Z ∩ ball x r) = Icc 0 1 ∩ Ioo (height x - r) (height x + r) ∧
    height '' (Z ∩ closedBall x r) = Icc 0 1 ∩ Ioo (height x - r) (height x + r) := by
  have lo : Icc 0 1 ∩ Ioo (height x - r) (height x + r) ⊆ height '' (Z ∩ ball x r) := by
    rintro a ⟨ha,hl,hu⟩
    obtain ⟨y,hy,hd⟩ := level_near sp sel few x ha
      (show |height x - a| < r by rw [abs_lt]; constructor <;> linarith)
    exact ⟨y,⟨hy.1,mem_ball.mpr (by rwa [dist_comm])⟩,hy.2⟩
  have mid : height '' (Z ∩ ball x r) ⊆ height '' (Z ∩ closedBall x r) :=
    image_mono (inter_subset_inter_right _ ball_subset_closedBall)
  have up : height '' (Z ∩ closedBall x r) ⊆ Icc 0 1 ∩ Ioo (height x - r) (height x + r) := by
    rintro _ ⟨y,⟨hy,hd⟩,rfl⟩
    refine ⟨height_mem _,?_⟩
    by_cases he : y = x
    · rw [he]; exact ⟨by linarith,by linarith⟩
    have ht := (height_diff y x).trans_lt (lt_of_lt_of_le (sel.peaks _ (hz hy) _ (hz hx) he)
      (mem_closedBall.mp hd))
    rw [abs_lt] at ht
    exact ⟨by linarith,by linarith⟩
  exact ⟨Subset.antisymm (mid.trans up) lo,Subset.antisymm up (lo.trans mid)⟩

end Construction
end Paper73
end
end

-- Adapted from Paper73/Heads.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

abbrev Head := Σ n : ℕ, Fin n → ℚ
def val (a : Head) (i : ℕ) : ℝ := if hi : i < a.1 then a.2 ⟨i,hi⟩ else 0
def head (n : ℕ) (v : ℕ → ℚ) : Head := ⟨n,fun i => v i⟩
@[simp] theorem val_head {n i} (h : i < n) (v) : val (head n v) i = (v i : ℝ) := by
  simp [val,head,h]

def patch (f : ℕ → ℝ) (a : Head) (j : ℕ) := if j < a.1 then val a j else f j
theorem patch_tracks (r : Rep) (a : Head) :
    Tracks (patch (fun i => r.profile (symbol i)) a) r.profile := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop a.1] with i hi
  simp [patch,not_lt.mpr hi]

def center (r : Rep) (a : Head) : Ambient := point r _ (patch_tracks r a)
@[simp] theorem center_proj (r : Rep) (a : Head) :
    proj (center r a) = r.profile := point_proj .. 
theorem center_row (r : Rep) (a : Head) (j : ℕ) :
    (center r a).val j = if j < a.1 then val a j else r.profile (symbol j) := point_eval ..

theorem rat_close (t : ℝ) {r : ℝ} (hr : 0 < r) : ∃ q : ℚ, |(q:ℝ) - t| < r := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t-r < t+r by linarith)
  exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem close_head (r : Rep) {x : Ambient} (hx : proj x = r.profile) {ε : ℝ} (he : 0 < ε)
    (K : ℕ) : ∃ a : Head, K ≤ a.1 ∧ dist (center r a) x < ε := by
  choose q hq using fun i => rat_close (x.val i) (half_pos he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tracks x).small (half_pos he))
  refine ⟨head (max K N) q,le_max_left ..,lt_of_le_of_lt (ambient_dist ?_) (half_lt_self he)⟩
  intro i
  rw [center_row]
  split
  next h => rw [val_head (show i < max K N from h)]; exact (hq i).le
  next h =>
    have hn := hN i ((le_max_right ..).trans (le_of_not_gt h))
    rw [Real.dist_eq,hx,abs_sub_comm] at hn
    exact hn.le

theorem layer_sep (r : Rep) : IsSeparable (layer r.profile) := by
  refine ⟨range (center r), countable_range _,?_⟩
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨a,_,ha⟩ := close_head r hx he 0
  exact ⟨_,mem_range_self a,by rwa [dist_comm]⟩

end Construction
end Paper73
end
end

-- Adapted from Paper73/Dimension.lean
section
/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license, see LICENSE-TBE.txt.
CoveringDimLe from Topology by Example, OpenProblems/Definitions.lean
blob 967d78de4ad2459bddaa1ae9e44e2e257a80d6ab. Changed namespace and imports.
Proofs below the definition are local.
-/
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

def CoveringDimLe (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = Set.univ) →
    ∃ (m : ℕ) (V : Fin m → Set X),
      (∀ j, IsOpen (V j) ∧ ∃ i, V j ⊆ U i) ∧ (⋃ j, V j = Set.univ) ∧
      ∀ x : X, {j : Fin m | x ∈ V j}.ncard ≤ n + 1


variable {Y A I : Type} [TopologicalSpace Y]

def Loc (f : Y → A) : Prop := ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

theorem Loc.comp {f : Y → A} (hf : Loc f) (g : A → I) : Loc (g ∘ f) :=
  fun x => (hf x).mono fun _ he => congrArg g he

theorem Loc.open_fiber {f : Y → A} (hf : Loc f) (a : A) : IsOpen {x | f x = a} :=
  isOpen_iff_mem_nhds.mpr fun x hx => (hf x).mono fun _ e => e.trans hx

theorem first_true (P : Y → ℕ → Prop) (h : ∀ x, ∃ k, P x k)
    (stable : ∀ k, Loc (fun x => P x k)) :
    ∃ k : Y → ℕ, Loc k ∧ ∀ x, P x (k x) := by
  classical
  let k x := Nat.find (h x)
  refine ⟨k,?_,fun x => Nat.find_spec (h x)⟩
  intro x
  filter_upwards [(finite_Iic (k x)).eventually_all.mpr (fun i _ => stable i x)] with y he
  have hle : k y ≤ k x := Nat.find_min' (h y) ((he (k x) (mem_Iic.mpr le_rfl)).symm ▸ Nat.find_spec (h x))
  exact le_antisymm hle (Nat.find_min' (h x) ((he (k y) (mem_Iic.mpr hle)) ▸ Nat.find_spec (h y)))

theorem Loc.index {k : Y → ℕ} (hk : Loc k) {f : ℕ → Y → A}
    (hf : ∀ n, Loc (f n)) : Loc (fun x => f (k x) x) := by
  intro x
  filter_upwards [hk x,hf (k x) x] with y hy he
  exact (congrArg (fun i => f i y) hy).trans he

def Refines (Y : Type) [TopologicalSpace Y] :=
  ∀ {I : Type} (U : I → Set Y), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ c : Y → I, Loc c ∧ ∀ x, x ∈ U (c x)

theorem Refines.zero (h : Refines Y) : CoveringDimLe 0 Y := by
  intro k U ho hu
  obtain ⟨c,hc,hv⟩ := h U ho (fun x => mem_iUnion.mp (hu ▸ mem_univ x : x ∈ ⋃ i, U i))
  refine ⟨k,fun i => {x | c x = i},fun i => ⟨hc.open_fiber _,i,?_⟩,?_,?_⟩
  · rintro x (e : c x = i)
    rw [← e]; exact hv x
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨c x,rfl⟩
  · intro x
    exact ncard_le_one_iff_subsingleton.mpr fun _ e _ h => Eq.trans (Eq.symm e) h

namespace Construction
open TopologicalSpace
variable {M : Type} [MetricSpace M]

def SmallPieces (M : Type) [MetricSpace M] := ∀ ε : ℝ, 0 < ε →
  ∃ f : M → Ambient, Loc f ∧ ∀ x y, f x = f y → dist x y < ε

theorem SmallPieces.refines (h : SmallPieces M) : Refines M := by
  intro I U ho hu
  choose f hf hd using fun n => h (mesh n) (mesh_pos _)
  let P (x : M) (n : ℕ) := ∃ i, ∀ y, f n y = f n x → y ∈ U i
  have good (x : M) : ∃ n, P x n := by
    obtain ⟨i,hi⟩ := hu x
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ho i) x hi
    obtain ⟨n,hn⟩ := (mesh_zero.eventually (gt_mem_nhds hr)).exists
    exact ⟨n,i,fun y e => hs (mem_ball.mpr ((hd _ _ _ e).trans hn))⟩
  have hp (n) : Loc (fun x => P x n) :=
    (hf n).comp (fun a => ∃ i, ∀ y, f n y = a → y ∈ U i)
  obtain ⟨k,hk,he⟩ := first_true P good hp
  let g (x : M) := (k x,f (k x) x)
  have hg : Loc g := by
    intro x
    filter_upwards [hk x,hk.index hf x] with y h₁ h₂
    exact Prod.ext h₁ h₂
  have pick (a : range g) : ∃ i, ∀ y, g y = a.val → y ∈ U i := by
    obtain ⟨⟨n,v⟩,x,hx⟩ := a
    obtain ⟨i,hi⟩ := he x
    refine ⟨i,fun y hy => hi _ ?_⟩
    have hh : g y = g x := hy.trans hx.symm
    have h₁ : k y = k x := congrArg Prod.fst hh
    rw [← h₁]
    exact (congrArg Prod.snd hh).trans (congrArg (fun l => f l x) h₁.symm)
  choose winner hw using pick
  refine ⟨fun x => winner ⟨g x,mem_range_self _⟩,?_,fun x => hw _ x rfl⟩
  intro x
  exact (hg x).mono fun _ e => congrArg winner (Subtype.ext e)


end Construction
end Paper73
end
end

-- Adapted from Paper73/Addition.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

variable {M Y I : Type} [MetricSpace M] [TopologicalSpace Y]

theorem extend_colors {f : Y → M} (hf : IsInducing f) {c : Y → I} (hc : Loc c) :
    ∃ V : I → Set M, (∀ i, IsOpen (V i)) ∧ (∀ x, f x ∈ V (c x)) ∧
      ∀ x i j, x ∈ V i → x ∈ V j → i = j := by
  let A (i : I) := f '' {x | c x = i}
  let B (i : I) := f '' {x | c x ≠ i}
  let V (i : I) := {x | infEDist x (A i) < infEDist x (B i)}
  refine ⟨V,fun i => isOpen_lt continuous_infEDist continuous_infEDist,?_,?_⟩
  · intro x
    have e : infEDist (f x) (A (c x)) = 0 := infEDist_zero_of_mem ⟨x,rfl,rfl⟩
    change infEDist _ _ < _
    rw [e,infEDist_pos_iff_notMem_closure]
    change x ∉ f ⁻¹' closure (f '' {y | c y = c x}ᶜ)
    rw [← hf.closure_eq_preimage_closure_image,(hc.open_fiber (c x)).isClosed_compl.closure_eq]
    exact fun h => h rfl
  intro x i j hi hj
  by_contra he
  have sub (a b) (hne : a ≠ b) : A a ⊆ B b :=
    image_mono fun z hz => fun e => hne (Eq.trans (Eq.symm hz) e)
  exact (lt_irrefl _) (lt_of_lt_of_le hi
    ((infEDist_anti (sub j i (Ne.symm he))).trans
      (le_trans (le_of_lt hj) (infEDist_anti (sub i j he)))))

theorem refine_on (S : Set M) (h : Refines S) {k : ℕ} (U : Fin k → Set M)
    (ho : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = Set.univ) :
    ∃ V : Fin k → Set M, (∀ i, IsOpen (V i) ∧ V i ⊆ U i) ∧ S ⊆ ⋃ i, V i ∧
      ∀ x, {i | x ∈ V i}.ncard ≤ 1 := by
  obtain ⟨c,hc,he⟩ := h (fun i => Subtype.val ⁻¹' U i)
    (fun i => (ho i).preimage continuous_subtype_val)
    (fun x => by obtain ⟨i,e⟩ := mem_iUnion.mp (hu ▸ mem_univ x.val : x.val ∈ ⋃ i, U i); exact ⟨i,e⟩)
  obtain ⟨V,hv,hm,hd⟩ := extend_colors (IsInducing.subtypeVal (t := S)) hc
  refine ⟨fun i => V i ∩ U i,fun i => ⟨(hv i).inter (ho i),inter_subset_right⟩,?_,?_⟩
  · exact fun x hx => mem_iUnion.mpr ⟨c ⟨x,hx⟩,hm ⟨x,hx⟩,he ⟨x,hx⟩⟩
  exact fun x => ncard_le_one_iff_subsingleton.mpr fun i hi j hj => hd x i j hi.1 hj.1

theorem two_parts (A B : Set M) (hA : Refines A) (hB : Refines B)
    (hc : ∀ x, x ∈ A ∨ x ∈ B) : CoveringDimLe 1 M := by
  intro k U ho hu
  obtain ⟨V,hv,ha,hva⟩ := refine_on A hA U ho hu
  obtain ⟨W,hw,hb,hwb⟩ := refine_on B hB U ho hu
  refine ⟨k,fun i => V i ∪ W i,fun i =>
    ⟨(hv i).1.union (hw i).1,i,union_subset (hv i).2 (hw i).2⟩,?_,?_⟩
  · apply eq_univ_of_forall
    intro x
    rcases hc x with e|e
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (ha e)
      exact mem_iUnion.mpr ⟨i,.inl hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hb e)
      exact mem_iUnion.mpr ⟨i,.inr hi⟩
  intro x
  exact (ncard_union_le {i | x ∈ V i} {i | x ∈ W i}).trans (Nat.add_le_add (hva x) (hwb x))

theorem zero_colors (h : CoveringDimLe 0 M) {k} (U : Fin k → Set M)
    (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i) :
    ∃ c : M → Fin k, Loc c ∧ ∀ x, x ∈ U (c x) := by
  obtain ⟨m,V,hv,he,hn⟩ := h k U ho (eq_univ_of_forall fun x => mem_iUnion.mpr (hu x))
  choose i hi using fun j => (hv j).2
  choose j hj using fun x => mem_iUnion.mp (he ▸ mem_univ x : x ∈ ⋃ i, V i)
  have hl : Loc j := by
    intro x
    filter_upwards [(hv (j x)).1.mem_nhds (hj x)] with y hy
    exact ncard_le_one_iff_subsingleton.mp (hn y) (hj y) hy
  exact ⟨_,hl.comp i,fun x => hi _ (hj _)⟩
end Paper73
end
end

-- Adapted from Paper73/Tickets.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

abbrev Log := List (ℕ × ℚ)
abbrev State := ℚ × Head × ℚ × Log
def time (s : State) := s.1
def front (s : State) := s.2.1
def rad (s : State) := s.2.2.1
def logbook (s : State) := s.2.2.2

def FreshJob (L : Log) (u : ℚ) (j : ℕ) :=
  ∀ t : ℚ, (j,t) ∈ L → mesh j < (t : ℝ) - u

theorem exists_job (L : Log) (u : ℚ) : ∃ j, FreshJob L u j := by
  obtain ⟨k,hk⟩ := ((L.finite_toSet).image Prod.fst).bddAbove
  refine ⟨k+1,fun t ht => ?_⟩
  have h : k+1 ≤ k := hk ⟨(k+1,t),ht,rfl⟩
  omega

open scoped Classical in
def job (L : Log) (u : ℚ) := Nat.find (exists_job L u)

def tick (L : Log) (u : ℚ) := (job L u,u)::L
def advance (s : State) (u : ℚ) (b : Head) (r : ℚ) : State :=
  (u,b,r,tick (logbook s) u)

variable {L : ℕ → Log} {u : ℕ → ℚ} {v : ℝ}
def runs (L : ℕ → Log) (u : ℕ → ℚ) := ∀ i, L (i+1) = tick (L i) (u i)

theorem runs.retains (h : runs L u) {n m : ℕ} (hnm : n < m) :
    (job (L n) (u n),u n) ∈ L m := by
  induction m, hnm using Nat.le_induction with
  | base => rw [h]; exact List.mem_cons_self
  | succ m _ ih => rw [h]; exact List.mem_cons_of_mem _ ih

theorem runs.latest (h : runs L u) {n j : ℕ} {t : ℚ} (h₀ : (j,t) ∉ L 0)
    (hn : (j,t) ∈ L n) : ∃ k < n, job (L k) (u k) = j ∧ u k = t := by
  induction n with
  | zero => exact (h₀ hn).elim
  | succ n ih =>
    rw [h,tick,List.mem_cons] at hn
    rcases hn with he|he
    · exact ⟨n,n.lt_succ_self,congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩
    obtain ⟨k,hk,e⟩ := ih he
    exact ⟨k,by omega,e⟩

theorem runs.late (h : runs L u) (lo : ∀ n, v ≤ u n)
    (lim : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 v)) :
    Tendsto (fun n => job (L n) (u n)) atTop atTop := by
  classical
  have ev (j : ℕ) : ∀ᶠ n in atTop, job (L n) (u n) ≠ j := by
    by_contra he
    have freq : ∃ᶠ n in atTop, job (L n) (u n) = j := he
    obtain ⟨n,hn,he⟩ := (freq.and_eventually
      (lim.eventually (gt_mem_nhds (lt_add_of_pos_right v (mesh_pos j))))).exists
    obtain ⟨m,hm,hlt⟩ := (freq.and_eventually (eventually_gt_atTop n)).exists
    have hj : FreshJob (L m) (u m) j := hm ▸ Nat.find_spec (exists_job (L m) (u m))
    have hr := h.retains hlt
    rw [hn] at hr
    linarith [hj _ hr,lo m]
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [(finite_Iio k).eventually_all.mpr fun i _ => ev i] with n he
  exact le_of_not_gt fun hn => he _ hn rfl

theorem runs.served (h : runs L u) (lo : ∀ n, v ≤ u n)
    (lim : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 v))
    (j : ℕ) (fresh : ∀ t, (j,t) ∉ L 0) :
    ∃ n, job (L n) (u n) = j ∧ (u n : ℝ) - v ≤ mesh j := by
  classical
  by_contra! hh
  -- For a fixed index only finitely many stages can select it.
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.late lo lim).eventually (eventually_gt_atTop j))
  have ev : ∀ᶠ m in atTop, ∀ l ∈ Iio N, job (L l) (u l) = j → mesh j < (u l : ℝ) - u m := by
    refine (finite_Iio N).eventually_all.mpr fun l _ => ?_
    by_cases e : job (L l) (u l) = j
    · have hx := hh l e
      filter_upwards [lim.eventually (gt_mem_nhds (show v < (u l:ℝ) - mesh j by linarith))] with m hm
      exact fun _ => by linarith
    exact Eventually.of_forall fun _ h' => (e h').elim
  obtain ⟨m,hm,h₁⟩ := (ev.and (eventually_ge_atTop N)).exists
  apply Nat.find_min (exists_job (L m) (u m)) (hN m h₁)
  intro t ht
  obtain ⟨l,_,hl,rfl⟩ := h.latest (fresh t) ht
  exact hm l (lt_of_not_ge (fun e => (hN l e).ne hl.symm)) hl
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Play.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

def spanTime (n : ℕ) : ℚ := (1/2:ℚ)^n
@[simp] theorem span_cast (n : ℕ) : (spanTime n : ℝ) = mesh n := by
  simp [spanTime,mesh]
theorem span_pos (n : ℕ) : 0 < spanTime n := by unfold spanTime; positivity

structure Line where
  top : ℚ
  pos : 0 < top
  modelAt : ℝ → Rep
  lip : ∀ u v, dist (modelAt u).profile (modelAt v).profile ≤ 2 * |u-v|

namespace Line
def row (L : Line) (u : ℝ) (j : ℕ) := (L.modelAt u).profile (symbol j)
def atHead (L : Line) (u : ℝ) := center (L.modelAt u)
def mid (L : Line) (s : State) := L.atHead (time s) (front s)
theorem read (L : Line) (u : ℝ) (a) (j) :
    (L.atHead u a).val j = if j < a.1 then val a j else L.row u j := center_row .. 
theorem row_lip (L : Line) (u v : ℝ) (j) : |L.row u j - L.row v j| ≤ 2 * |u-v| := by
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist (symbol j)).trans (L.lip u v)
theorem travel (L : Line) (u v : ℝ) (a) :
    dist (L.atHead u a) (L.atHead v a) ≤ 2 * |u-v| := by
  refine ambient_dist fun j => ?_
  rw [read,read]
  split
  · rw [sub_self,abs_zero]; positivity
  exact L.row_lip _ _ _
end Line

def SafeHead (x : Ambient) (b : Head) (r : ℝ) :=
  ∀ i < b.1, |x.val i - val b i| ≤ r

structure Trial extends Line where
  start : ℕ
  U : Set Ambient
  op : IsOpen U
  D : ℕ → Set Ambient
  obs : ∀ j, Obstacle (D j)
  fence : ∀ v ∈ Icc (0:ℝ) top, ∀ x ∈ layer (modelAt v).profile,
    x ∈ frontier U → ∀ k : ℕ, ∃ j > k, x ∈ D j

namespace Trial
variable (G : Trial)

def Ready (s : State) :=
  0 < time s ∧ time s ≤ G.top ∧ 0 < rad s ∧ G.mid s ∈ G.U ∧ G.start ≤ (front s).1

def Free (s : State) (n : ℕ) :=
  ∀ v : ℚ, max 0 (time s - spanTime n) ≤ v → v ≤ time s →
    G.atHead v (front s) ∈ G.U

theorem can (s : State) (hs : G.Ready s) : ∃ n, G.Free s n := by
  obtain ⟨ε,he,hh⟩ := Metric.isOpen_iff.mp G.op _ hs.2.2.2.1
  obtain ⟨n,hn⟩ := (mesh_zero.eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨n,fun v hv ht => hh (mem_ball.mpr ?_)⟩
  refine lt_of_le_of_lt (G.travel v (time s) (front s)) ?_
  have h₁ : (time s : ℝ) - spanTime n ≤ v := by exact_mod_cast (le_max_right ..).trans hv
  have h₂ : (v:ℝ) ≤ time s := by exact_mod_cast ht
  rw [span_cast] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
  linarith

open scoped Classical in
def lower (s : State) : ℚ := if h : G.Ready s then
  max 0 (time s - spanTime (Nat.find (G.can s h))) else 0

theorem lower_spec {s} (hs : G.Ready s) :
    0 ≤ G.lower s ∧ G.lower s < time s ∧
    ∀ v : ℚ, G.lower s ≤ v → v ≤ time s → G.atHead v (front s) ∈ G.U := by
  classical
  rw [lower,dif_pos hs]
  exact ⟨le_max_left ..,max_lt hs.1 (sub_lt_self _ (span_pos _)),Nat.find_spec (G.can s hs)⟩

theorem lower_le {s n} (hs : G.Ready s) (h : G.Free s n) :
    G.lower s ≤ max 0 (time s - spanTime n) := by
  classical
  rw [lower,dif_pos hs]
  exact max_le_max_left _ (sub_le_sub_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) (Nat.find_min' (G.can s hs) h)) _)

def Avoid (j : ℕ) (u : ℚ) (a : Head) (r : ℝ) :=
  ∀ v ∈ Icc (0:ℝ) u, (u:ℝ) - v ≤ mesh j →
    ∀ x ∈ layer (G.modelAt v).profile, SafeHead x a r → x ∉ G.D j

def task (s : State) (u : ℚ) := job (logbook s) u

structure Step (s t : State) : Prop where
  src : G.Ready s
  dst : G.Ready t
  lt : time t < time s
  le : G.lower s ≤ time t
  book : logbook t = tick (logbook s) (time t)
  len : (front s).1 < (front t).1
  dec : (rad t : ℝ) ≤ (rad s : ℝ)/2
  old : ∀ i < (front s).1, |val (front t) i - val (front s) i| ≤ (rad s : ℝ)/2
  new : ∀ i, (front s).1 ≤ i → i < (front t).1 →
    |val (front t) i - G.row (time t) i| < 3 * mesh (task s (time t))
  avoid : G.Avoid (task s (time t)) (time t) (front t) (rad t)

end Trial
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Trail.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

open Trial

def Trail (G : Trial) (s : ℕ → State) := ∀ n, G.Step (s n) (s (n+1))

namespace Trail
variable {G : Trial} {s : ℕ → State} (h : Trail G s)
include h

theorem logs : runs (fun n => logbook (s n)) (fun n => time (s (n+1))) :=
  fun n => (h n).book

theorem decreasing : Antitone fun n => (time (s n) : ℝ) :=
  antitone_nat_of_succ_le fun n => Rat.cast_le.mpr (h n).lt.le

theorem clock_limit : ∃ v ∈ Icc (0:ℝ) G.top, (∀ n, v ≤ time (s n)) ∧
    Tendsto (fun n => (time (s n) : ℝ)) atTop (𝓝 v) := by
  let u (n : ℕ) := (time (s n) : ℝ)
  have hb : 0 ∈ lowerBounds (range u) := by
    rintro _ ⟨n,rfl⟩
    exact Rat.cast_nonneg.mpr (h n).src.1.le
  have lo (n) : sInf (range u) ≤ u n := csInf_le ⟨0,hb⟩ (mem_range_self _)
  exact ⟨_,⟨le_csInf (range_nonempty _) hb,(lo 0).trans (Rat.cast_le.mpr (h 0).src.2.1)⟩,
    lo,tendsto_atTop_ciInf h.decreasing ⟨0,hb⟩⟩

theorem rad_small : Tendsto (fun n => (rad (s n):ℝ)) atTop (𝓝 0) := by
  have b (n) : (rad (s n):ℝ) ≤ (rad (s 0):ℝ)*mesh n := by
    induction n with
    | zero => simp [mesh]
    | succ n ih =>
      refine (h n).dec.trans ?_
      rw [mesh,pow_succ,← mul_assoc,← mesh]
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => Rat.cast_nonneg.mpr (h n).src.2.2.1.le) b
  simpa using mesh_zero.const_mul (rad (s 0):ℝ)

theorem length : StrictMono (fun k => (front (s k)).1) :=
  strictMono_nat_of_lt_succ fun i => (h i).len

theorem old_bound {m n : ℕ} (hm : n ≤ m) {i} (hi : i < (front (s n)).1) :
    |val (front (s m)) i - val (front (s n)) i| + (rad (s m) : ℝ) ≤ rad (s n) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have h₁ := (h m).old _ (lt_of_lt_of_le hi (h.length.monotone hnm))
    linarith [(h m).dec, abs_sub_le (val (front (s (m+1))) i)
      (val (front (s m)) i) (val (front (s n)) i)]

theorem control {m n : ℕ} (hm : n ≤ m) {δ : ℝ} (hd : 0 < δ)
    (hr : ∀ k ≥ n, (rad (s k):ℝ) < δ)
    (ht : ∀ k ≥ n, (time (s n):ℝ) - time (s k) < δ)
    (hj : ∀ k ≥ n, mesh (task (s k) (time (s (k+1)))) < δ) :
    dist (G.mid (s m)) (G.mid (s n)) ≤ 6*δ := by
  have H (k : ℕ) (hk : n ≤ k) (i) :
      |G.row (time (s k)) i - G.row (time (s n)) i| < 2*δ := by
    have hn : (time (s k):ℝ) ≤ time (s n) := h.decreasing hk
    refine (G.row_lip _ _ _).trans_lt ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hn)]
    linarith [ht k hk]
  refine ambient_dist fun i => ?_
  unfold Line.mid
  rw [Line.read,Line.read]
  by_cases hi : i < (front (s n)).1
  · rw [if_pos hi,if_pos (show i < (front (s m)).1 from
      lt_of_lt_of_le hi (h.length.monotone hm))]
    have hp : (0:ℝ) ≤ rad (s m) := Rat.cast_nonneg.mpr (h m).src.2.2.1.le
    linarith [h.old_bound hm hi,hr n le_rfl]
  rw [if_neg hi]
  split
  next hi' =>
    have e : ∃ k, i < (front (s k)).1 := ⟨m,hi'⟩
    have hn : n < Nat.find e := lt_of_not_ge fun he =>
      hi ((Nat.find_spec e).trans_le (h.length.monotone he))
    obtain ⟨k,hk⟩ : ∃ k, Nat.find e = k+1 := ⟨Nat.find e - 1,by omega⟩
    have hl : i < (front (s (k+1))).1 := hk ▸ Nat.find_spec e
    have hk' : k+1 ≤ m := hk ▸ Nat.find_min' e hi'
    have h₁ := (h k).new i (le_of_not_gt (Nat.find_min e (by omega))) hl
    have h₂ := h.old_bound hk' hl
    have hp : (0:ℝ) ≤ rad (s m) := Rat.cast_nonneg.mpr (h m).src.2.2.1.le
    have ha := abs_sub_le (val (front (s m)) i) (val (front (s (k+1))) i)
      (G.row (time (s n)) i)
    have hb := abs_sub_le (val (front (s (k+1))) i) (G.row (time (s (k+1))) i)
      (G.row (time (s n)) i)
    linarith [hj k (by omega),hr (k+1) (by omega),H (k+1) (by omega) i]
  next => linarith [H m hm i]

theorem cauchy : CauchySeq (fun n => G.mid (s n)) := by
  obtain ⟨v,_,lo,lim⟩ := h.clock_limit
  have jlim : Tendsto (fun n => mesh (task (s n) (time (s (n+1))))) atTop (𝓝 0) :=
    mesh_zero.comp (h.logs.late (v := v) (fun n => lo (n+1))
      (lim.comp (tendsto_add_atTop_nat 1)))
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  let δ := ε/7
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((h.rad_small.eventually (gt_mem_nhds hd)).and
    ((lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))).and
      (jlim.eventually (gt_mem_nhds hd))))
  refine ⟨n,fun m hm => lt_of_le_of_lt
    (h.control hm hd (fun k hk => (hn k hk).1) ?_ (fun k hk => (hn k hk).2.2))
    (by unfold δ; linarith)⟩
  intro k _
  linarith [lo k,(hn n le_rfl).2.1]
end Trail
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/LimitPlay.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

open Trial
namespace Trail
variable {G : Trial} {s : ℕ → State} (h : Trail G s)
include h

theorem prefix_lim {x} (hx : Tendsto (fun n => G.mid (s n)) atTop (𝓝 x))
    (n) : SafeHead x (front (s n)) (rad (s n)) := by
  intro i hi
  have lim := (((row_cont i).tendsto x).comp hx).sub_const (val (front (s n)) i)
  refine le_of_tendsto lim.abs ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have hm' : i < (front (s m)).1 := hi.trans_le (h.length.monotone hm)
  change |(G.mid (s m)).val i - _| ≤ _
  rw [Line.mid,Line.read,if_pos hm']
  have hn : (0:ℝ) ≤ rad (s m) := Rat.cast_nonneg.mpr (h m).src.2.2.1.le
  linarith [h.old_bound hm hi]

theorem inside {x} (hx : Tendsto (fun n => G.mid (s n)) atTop (𝓝 x)) : x ∈ G.U := by
  obtain ⟨v,hv,lo,lim⟩ := h.clock_limit
  have hc : Continuous (fun t => (G.modelAt t).profile) :=
    (LipschitzWith.of_dist_le_mul (K := 2) (fun t u => by
      simpa only [NNReal.coe_ofNat,Real.dist_eq] using G.lip t u)).continuous
  have eq : x ∈ layer (G.modelAt v).profile := by
    apply tendsto_nhds_unique ((proj_cont.tendsto x).comp hx)
    simpa only [Function.comp_def,Line.mid,Line.atHead,center_proj] using (hc.tendsto v).comp lim
  by_contra hy
  have hf : x ∈ frontier G.U :=
    ⟨isClosed_closure.mem_of_tendsto hx (Eventually.of_forall fun i =>
      subset_closure (h i).src.2.2.2.1),fun e => hy (interior_subset e)⟩
  obtain ⟨k,hk⟩ := (((logbook (s 0)).finite_toSet).image Prod.fst).bddAbove
  obtain ⟨j,hj,hx'⟩ := G.fence v hv x eq hf k
  obtain ⟨n,he,hn⟩ := h.logs.served (v := v) (fun n => lo (n+1))
    (lim.comp (tendsto_add_atTop_nat 1)) j (fun t ht => hj.not_ge (hk ⟨(j,t),ht,rfl⟩))
  have ha := (h n).avoid
  change task (s n) (time (s (n+1))) = j at he
  rw [he] at ha
  exact ha v ⟨hv.1,lo _⟩ hn x eq (h.prefix_lim hx _) hx'

/-- A long descent eventually stops taking maximal drops. -/
theorem limit : ∀ᶠ n in atTop, G.lower (s n) < time (s (n+1)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete h.cauchy
  obtain ⟨ε,he,hu⟩ := Metric.isOpen_iff.mp G.op x (h.inside hx)
  obtain ⟨j,hj⟩ := (mesh_zero.eventually (gt_mem_nhds (by positivity : 0 < ε/4))).exists
  obtain ⟨v,_,lo,lim⟩ := h.clock_limit
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (half_pos he),
    lim.eventually (gt_mem_nhds (lt_add_of_pos_right v (mesh_pos j)))] with n hn ht
  have hf : G.Free (s n) j := by
    intro u he' hu'
    apply hu
    refine mem_ball.mpr ((dist_triangle _ (G.mid (s n)) x).trans_lt ?_)
    have hl : (time (s n) : ℝ) - spanTime j ≤ u := by exact_mod_cast (le_max_right ..).trans he'
    have hh : (u : ℝ) ≤ time (s n) := by exact_mod_cast hu'
    rw [span_cast] at hl
    have h₁ := G.travel u (time (s n)) (front (s n))
    rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h₁
    unfold Line.mid at *
    linarith
  refine lt_of_le_of_lt (G.lower_le (h n).src hf)
    (max_lt (h n).dst.1 ?_)
  apply Rat.cast_lt (K := ℝ) |>.mp
  rw [Rat.cast_sub,span_cast]
  linarith [lo (n+1)]
end Trail
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Regions.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

variable {P : Type} [TopologicalSpace P] {S T U : Set P}

def sparseOpen (S : Set P) :=
  ⋃ U : {U : Set P // IsOpen U ∧ IsMeagre (S ∩ U)}, U.val

def region (S : Set P) : Set P := (closure (sparseOpen S))ᶜ

theorem sparse_open (S : Set P) : IsOpen (sparseOpen S) := isOpen_iUnion fun i => i.property.1
theorem region_open (S : Set P) : IsOpen (region S) := isClosed_closure.isOpen_compl
theorem boundary_small (ho : IsOpen U) : IsMeagre (frontier U) := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,isClosed_frontier.closure_eq,← frontier_compl]
  exact interior_frontier ho.isClosed_compl

theorem region_large (ho : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ region S) :
    ¬ IsMeagre (S ∩ U) := by
  intro h
  obtain ⟨x,hx⟩ := hne
  exact hs hx (subset_closure (show x ∈ sparseOpen S from mem_iUnion.mpr ⟨⟨U,ho,h⟩,hx⟩))

theorem region_max (ho : IsOpen U)
    (h : ∀ V, IsOpen V → V.Nonempty → V ⊆ U → ¬ IsMeagre (S ∩ V)) :
    U ⊆ region S := by
  intro x hx he
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he U ho hx
  obtain ⟨V,hv⟩ := mem_iUnion.mp (show y ∈ sparseOpen S from hy')
  exact h (U ∩ V.val) (ho.inter V.property.1) ⟨y,hy,hv⟩ inter_subset_left
    (V.property.2.mono (inter_subset_inter_right _ inter_subset_right))

theorem region_mono (h : S ⊆ T) : region S ⊆ region T :=
  region_max (region_open _) fun _ ho hn he hm =>
    region_large ho hn he (hm.mono (inter_subset_inter_left _ h))

theorem region_cut (ho : IsOpen U) : region S ∩ U ⊆ region (S ∩ U) := by
  refine region_max ((region_open _).inter ho) fun V hv hn he hm => ?_
  refine region_large (S := S) hv hn (he.trans inter_subset_left) (hm.mono ?_)
  exact fun x hx => ⟨⟨hx.1,(he hx.2).2⟩,hx.2⟩

theorem region_closure (S : Set P) : region S ⊆ closure S := by
  intro x hx
  rw [_root_.mem_closure_iff]
  intro U ho hu
  have hm := region_large (S := S) ((region_open S).inter ho) ⟨x,hx,hu⟩ inter_subset_left
  obtain ⟨y,hy,_,hy'⟩ := nonempty_of_not_isMeagre hm
  exact ⟨y,hy',hy⟩

theorem regular_region (S : Set P) : interior (closure (region S)) ⊆ region S := by
  intro x hx he
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he _ isOpen_interior hx
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (interior_subset hy) _ (sparse_open S) hy'
  exact hz' (subset_closure hz)

theorem generic_open (ho : IsOpen U) :
    ∀ᶠ x in residual P, x ∈ closure U → x ∈ U := by
  filter_upwards [show (frontier U)ᶜ ∈ residual P from boundary_small ho] with x hx e
  exact by_contra fun h => hx ⟨e,fun ht => h (interior_subset ht)⟩

variable [SecondCountableTopology P]

theorem region_excess (S : Set P) : IsMeagre (S \ region S) := by
  let I := {U : Set P // IsOpen U ∧ IsMeagre (S ∩ U)}
  obtain ⟨r,hr,he⟩ := (HereditarilyLindelofSpace.isLindelof (sparseOpen S)).elim_countable_subcover
    (fun i : I => i.val) (fun i => i.property.1) (Subset.refl _)
  have hs : IsMeagre (S ∩ sparseOpen S) := by
    refine (isMeagre_biUnion hr (f := fun i => S ∩ i.val) (fun i _ => i.property.2)).mono ?_
    rintro x ⟨hx,hy⟩
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (he hy)
    exact mem_iUnion₂.mpr ⟨i,hi,hx,h⟩
  refine (hs.union (boundary_small (sparse_open S))).mono ?_
  rintro x ⟨hx,hy⟩
  by_cases e : x ∈ sparseOpen S
  · exact .inl ⟨hx,e⟩
  exact .inr ⟨by_contra hy,fun h => e (interior_subset h)⟩

theorem region_meet (_ho : IsOpen U) (hs : ¬ IsMeagre (S ∩ U)) :
    (region S ∩ U).Nonempty := by
  by_contra he
  refine hs ((region_excess S).mono ?_)
  exact fun x hx => ⟨hx.1,fun h => he ⟨x,h,hx.2⟩⟩

theorem region_choice {I : Type} [Countable I] (V : I → Set P) (h : S ⊆ ⋃ i, V i) :
    ∀ᶠ x in residual P, x ∈ region S → ∃ i, x ∈ region (V i) := by
  have ht : region S ⊆ closure (⋃ i, region (V i)) := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro U ho hu
    by_contra he
    refine region_large (S := S) ((region_open S).inter ho) ⟨x,hx,hu⟩ inter_subset_left
      ((isMeagre_iUnion fun i => region_excess (V i)).mono ?_)
    rintro y ⟨hy,_,hy'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h hy)
    exact mem_iUnion.mpr ⟨i,hi,fun e => he ⟨y,hy',mem_iUnion.mpr ⟨i,e⟩⟩⟩
  filter_upwards [generic_open (isOpen_iUnion fun i => region_open (V i))] with x hx hs
  exact mem_iUnion.mp (hx (ht hs))

end Construction
end Paper73
end
end

-- Adapted from Paper73/Terminal.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

namespace Trial
variable (G : Trial) (R : State → State → Prop)

def Reaches : ℕ → State → Prop
  | 0,s => ∃ t, R s t ∧ time t = G.lower s
  | n+1,s => ∃ t, R s t ∧ Reaches n t

def Terminal (s : State) := ∀ n, ¬ G.Reaches R n s

theorem Terminal.next {G R} {s t : State} (h : Terminal G R s) (e : R s t) :
    time t ≠ G.lower s ∧ Terminal G R t :=
  ⟨fun he => h 0 ⟨t,e,he⟩,fun n hn => h (n+1) ⟨t,e,hn⟩⟩

theorem terminal (P : State → Prop) (init : ∃ s, P s)
    (step : ∀ s t, P s → R s t → G.Step s t ∧ P t) :
    ∃ s, P s ∧ G.Terminal R s := by
  classical
  by_contra! bad
  have ex (s : Subtype P) : ∃ n, G.Reaches R n s.val := by
    by_contra! h
    exact bad _ s.property h
  let k (s : Subtype P) := Nat.find (ex s)
  have next (s : Subtype P) :
      ∃ t : Subtype P, R s.val t.val ∧ (time t.val ≠ G.lower s.val → k t < k s) := by
    have he : G.Reaches R (k s) s.val := Nat.find_spec (ex s)
    cases e : k s with
    | zero =>
      rw [e,Reaches] at he
      obtain ⟨t,ht,eq⟩ := he
      exact ⟨⟨t,(step _ _ s.property ht).2⟩,ht,fun hn => (hn eq).elim⟩
    | succ n =>
      rw [e,Reaches] at he
      obtain ⟨t,ht,hr⟩ := he
      let t' : Subtype P := ⟨t,(step _ _ s.property ht).2⟩
      exact ⟨t',ht,fun _ => Nat.lt_succ_of_le (Nat.find_min' (ex t') hr)⟩
  choose f hf dec using next
  obtain ⟨s,hs⟩ := init
  let a : ℕ → Subtype P := Nat.rec ⟨s,hs⟩ (fun _ => f)
  have tr : Trail G (fun n => (a n).val) := fun n => (step _ _ (a n).property (hf _)).1
  obtain ⟨N,hN⟩ := eventually_atTop.mp tr.limit
  have b (n : ℕ) : k (a (N+n)) + n ≤ k (a N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : k (a (N+n+1)) < k (a (N+n)) := dec _ (hN (N+n) (by omega)).ne'
      rw [← Nat.add_assoc N n 1]
      omega
  have := b (k (a N) + 1)
  omega

theorem cannot (P : State → Prop) (init : ∃ s, P s)
    (step : ∀ s, P s → ∃ t, G.Step s t ∧ time t = G.lower s ∧ P t) : False := by
  let R (s t : State) := G.Step s t ∧ time t = G.lower s ∧ P t
  obtain ⟨s,hs,ht⟩ := G.terminal R P init fun _ _ _ e => ⟨e.1,e.2.2⟩
  obtain ⟨t,he⟩ := step s hs
  exact ht 0 ⟨t,he,he.2.1⟩
end Trial
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Couple.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

abbrev Family (P : Type) := Set (P × Trial)
abbrev zone (A : Family P) := region (Prod.fst '' A)
variable {A B D : Family P} {α : P}

theorem zone_mono (h : A ⊆ B) : zone A ⊆ zone B := region_mono (image_mono h)
theorem zone_ne (h : α ∈ zone A) : A.Nonempty := by
  have hm := region_large (region_open _) ⟨α,h⟩ (Subset.refl _)
  obtain ⟨_,⟨x,hx,rfl⟩,_⟩ := nonempty_of_not_isMeagre hm
  exact ⟨x,hx⟩

def Active (A : Family P) (s : State) := {a ∈ A | a.2.Ready s}
def AtTime (A : Family P) (s : State) (r : ℚ) := {a ∈ Active A s | a.2.lower s = r}

def Joint (A B : Family P) :=
  ∀ s (D : Family P), D ⊆ Active A s →
    ∀ᶠ α in residual P, α ∈ zone D → ∀ G, (α,G) ∈ Active B s →
    ∃ (t : State) (r : ℚ), time t = max r (G.lower s) ∧ G.Step s t ∧
      α ∈ zone {a ∈ D | a.2.lower s = r ∧ a.2.Step s t}

def Advance (B : Family P) (a : P × Trial) (s t : State) :=
  a.2.Step s t ∧ a.1 ∈ zone (Active B t) ∧
    ∃ r, a.1 ∈ zone (AtTime B s r) ∧ time t = max (a.2.lower s) r

def Final (A B : Family P) (s : State) :=
  {a ∈ Active A s | a.1 ∈ zone (Active B s) ∧ a.2.Terminal (Advance B a) s}

theorem reach (s₀) (h₁ : ∀ a ∈ A, a.2.Ready s₀) (h₂ : ∀ b ∈ B, b.2.Ready s₀)
    (a) (ha : a ∈ A) (hb : a.1 ∈ zone B) : ∃ s, a ∈ Final A B s := by
  let H (s) := a.2.Ready s ∧ a.1 ∈ zone (Active B s)
  obtain ⟨s,⟨hs,hz⟩,ht⟩ := a.2.terminal (Advance B a) H
    ⟨s₀,h₁ a ha,zone_mono (fun b h => ⟨h,h₂ b h⟩ : B ⊆ Active B s₀) hb⟩
    (fun _ _ _ e => ⟨e.1,e.1.dst,e.2.1⟩)
  exact ⟨s,⟨ha,hs⟩,hz,ht⟩

theorem force {G : Trial} {s t r} 
    (joint : time t = max r (G.lower s)) 
    (hz : α ∈ zone {a ∈ Final A B s | a.2.lower s = r ∧ a.2.Step s t})
    (ht : α ∈ zone (Active B t)) (hl : α ∈ zone (AtTime B s (G.lower s))) :
    time t = G.lower s ∧ α ∈ zone (Final A B t) := by
  let W := zone (Active B t) ∩ zone (AtTime B s (G.lower s))
  let S := {a ∈ Final A B s | a.2.lower s = r ∧ a.2.Step s t}
  have h : α ∈ region (Prod.fst '' S ∩ W) :=
    region_cut ((region_open _).inter (region_open _)) ⟨hz,ht,hl⟩
  have ht' (a) (ha : a ∈ S) (hw : a.1 ∈ W) : time t ≠ r ∧ a ∈ Final A B t := by
    obtain ⟨⟨⟨hA,_⟩,_,term⟩,eq,hst⟩ := ha
    have adv : Advance B a s t := ⟨hst,hw.1,G.lower s,hw.2,eq.symm ▸ joint⟩
    obtain ⟨ne,te⟩ := term.next adv
    exact ⟨eq ▸ ne,⟨hA,hst.dst⟩,hw.1,te⟩
  refine ⟨?_,region_mono ?_ h⟩
  · have hm := region_large (region_open _) ⟨α,h⟩ (Subset.refl _)
    obtain ⟨_,⟨⟨a,ha,rfl⟩,hw⟩,_⟩ := nonempty_of_not_isMeagre hm
    rcases max_choice r (G.lower s) with e|e
    · exact ((ht' a ha hw).1 (joint.trans e)).elim
    exact joint.trans e
  · rintro _ ⟨⟨a,ha,rfl⟩,hw⟩
    exact ⟨a,(ht' a ha hw).2,rfl⟩

variable [SecondCountableTopology P]

theorem zone_generic (B : Family P) :
    ∀ᶠ α in residual P, ∀ G, (α,G) ∈ B → α ∈ zone B := by
  filter_upwards [show (Prod.fst '' B \ zone B)ᶜ ∈ residual P from region_excess _]
    with α h G hg
  exact by_contra fun hn => h ⟨⟨(α,G),hg,rfl⟩,hn⟩

theorem Joint.disjoint (h : Joint A B) (s₀)
    (h₁ : ∀ a ∈ A, a.2.Ready s₀) (h₂ : ∀ b ∈ B, b.2.Ready s₀) :
    Disjoint (zone A) (zone B) := by
  rw [Set.disjoint_left]
  intro x hx hy
  let O := zone A ∩ zone B
  have ho : IsOpen O := (region_open _).inter (region_open _)
  have he : ∀ᶠ α in residual P, ∀ s, α ∈ zone (Final A B s) →
      ∀ G, (α,G) ∈ Active B s →
      ∃ (t : State) (r : ℚ), time t = max r (G.lower s) ∧ G.Step s t ∧
        α ∈ zone {a ∈ Final A B s | a.2.lower s = r ∧ a.2.Step s t} :=
    eventually_countable_forall.mpr fun s => h s _ fun _ ha => ha.1
  have cover : Prod.fst '' A ∩ O ⊆ ⋃ s, Prod.fst '' Final A B s := by
    rintro _ ⟨⟨a,ha,rfl⟩,hO⟩
    obtain ⟨s,hs⟩ := reach s₀ h₁ h₂ a ha hO.2
    exact mem_iUnion.mpr ⟨s,a,hs,rfl⟩
  have HM : ¬ IsMeagre (Prod.fst '' A ∩ O) := region_large ho ⟨x,hx,hy⟩ inter_subset_left
  have ex : ∃ s, ¬ IsMeagre (Prod.fst '' Final A B s) := by
    by_contra! hn
    exact HM ((isMeagre_iUnion hn).mono cover)
  obtain ⟨s,hs⟩ := ex
  have ne : (zone (Final A B s) ∩ zone (Active B s)).Nonempty := by
    obtain ⟨_,⟨a,ha,rfl⟩,hα⟩ := nonempty_of_not_isMeagre
      (show ¬ IsMeagre (Prod.fst '' Final A B s ∩ zone (Final A B s)) from by
        intro hm
        apply hs
        have e := hm.union (region_excess (Prod.fst '' Final A B s))
        rwa [inter_union_sdiff] at e)
    exact ⟨_,hα,ha.2.1⟩
  have hc : ∀ᶠ α in residual P, ∀ s, ∀ G, (α,G) ∈ Active B s → α ∈ zone (Active B s) :=
    eventually_countable_forall.mpr fun s => zone_generic _
  have hd : ∀ᶠ α in residual P, ∀ s r, ∀ G, (α,G) ∈ AtTime B s r → α ∈ zone (AtTime B s r) :=
    eventually_countable_forall.mpr fun s =>
      eventually_countable_forall.mpr fun r => zone_generic _
  apply region_large (S := Prod.fst '' Active B s)
    ((region_open _).inter (region_open _)) ne inter_subset_right
  unfold IsMeagre
  filter_upwards [he,hc,hd] with α step ac atR
  rintro ⟨⟨b,hb,rfl⟩,ha,_⟩
  let P' (v : State) := b ∈ Active B v ∧ b.1 ∈ zone (Final A B v)
  apply b.2.cannot P' ⟨s,hb,ha⟩
  rintro v ⟨hv,hv'⟩
  obtain ⟨t,r,ht,hst,hw⟩ := step v hv' b.2 hv
  have hb' : b ∈ Active B t := ⟨hb.1,hst.dst⟩
  obtain ⟨eq,ht'⟩ := force ht hw (ac t b.2 hb') (atR v _ b.2 ⟨hv,rfl⟩)
  exact ⟨t,hst,eq,hb',ht'⟩
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Shape.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

/-- The continuous data needed for comparing two families. A column indexes
possible values in the interval allowed for one row. -/
structure Shape (P : Type) [TopologicalSpace P] where
  k : ℕ
  row : P → ℚ → ℕ → ℝ
  span : P → ℚ → ℕ → Column → ℝ
  rcont : ∀ u i, Continuous (fun α => row α u i)
  scont : ∀ u i z, Continuous (fun α => span α u i z)

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

structure Matches (A : Shape P) (α : P) (G : Trial) : Prop where
  start : A.k = G.start
  exact : ∀ u : ℚ, 0 ≤ u → u ≤ G.top → ∀ i ≥ A.k, A.row α u i = G.row u i
  range : ∀ u : ℚ, 0 ≤ u → u ≤ G.top → ∀ i ≥ A.k, ∀ v ∈ Icc (0:ℝ) u,
    ∃ z, A.span α u i z = G.row v i
  between : ∀ u : ℚ, 0 ≤ u → u ≤ G.top → ∀ i ≥ A.k, ∀ v ∈ Icc (0:ℝ) u,
    ∀ w ∈ Icc v u, G.row w i ∈ uIcc (G.row u i) (G.row v i)

def value (A : Shape P) (α : P) (u : ℚ) (c : Head) (i : ℕ) :=
  if i < c.1 then val c i else A.row α u i

theorem continuous_value (A : Shape P) (u c i) :
    Continuous fun α => A.value α u c i := by
  unfold value
  by_cases e : i < c.1
  · simp only [if_pos e]; exact continuous_const
  simp only [if_neg e]; exact A.rcont _ _

theorem Matches.at (h : A.Matches α G) (hu : 0 ≤ u) (hu' : u ≤ G.top)
    {c : Head} (hc : A.k ≤ c.1) (i) :
    (G.atHead u c).val i = A.value α u c i := by
  rw [Line.read,value]
  split
  · rfl
  next e => exact (h.exact _ hu hu' i (by omega)).symm

def Permitted (A : Shape P) (α : P) (s : State) (u : ℚ) (N : ℕ) (ρ : ℚ)
    (b : Head) :=
  (∀ i < N, |val b i - A.value α u (front s) i| < ρ) ∧
  ∀ i, N ≤ i → i < b.1 → ∃ z, |val b i - A.span α u i z| < ρ

def Fits (A : Shape P) (α : P) (s : State) (u : ℚ) (N : ℕ) (ρ : ℚ)
    (b : Head) :=
  N ≤ b.1 ∧ A.Permitted α s u N ρ b ∧
    ∀ i, (front s).1 ≤ i → i < b.1 →
      |val b i - A.row α u i| < 3 * mesh (Trial.task s u)

def Policy (A : Shape P) (α : P) (G : Trial) (s : State) (u : ℚ) (N : ℕ) (ρ : ℚ) :=
  (front s).1 < N ∧ 0 < ρ ∧ (ρ:ℝ) < (rad s:ℝ)/2 ∧
    ∀ b : Head, N ≤ b.1 → A.Permitted α s u N ρ b →
      G.atHead u b ∈ closure (layer (G.modelAt u).profile ∩ G.U)

def Compliant (A : Shape P) (α : P) (G : Trial) :=
  ∀ s, G.Ready s → ∀ u : ℚ, 0 < u → G.lower s ≤ u → u < time s →
    ∃ N ρ, A.Policy α G s u N ρ

def Near (A : Shape P) (α : P) (u : ℚ) (a b : Head) (d : ℚ) :=
  a.1 ≤ b.1 ∧ ∀ i < b.1, |val b i - A.value α u a i| < d

theorem fits_open (A : Shape P) (s u N ρ b) : IsOpen {α | A.Fits α s u N ρ b} := by
  rw [isOpen_iff_mem_nhds]
  rintro α ⟨hn,⟨hp,hs⟩,he⟩
  have h₁ : ∀ᶠ β in 𝓝 α, ∀ i < N, |val b i - A.value β u (front s) i| < ρ :=
    (finite_Iio N).eventually_all.mpr fun i hi =>
      ((continuous_const.sub (A.continuous_value u _ i)).abs.tendsto _).eventually
        (gt_mem_nhds (hp i hi))
  have h₂ : ∀ᶠ β in 𝓝 α, ∀ i ∈ Ico N b.1, ∃ z, |val b i - A.span β u i z| < ρ := by
    refine (finite_Ico _ _).eventually_all.mpr ?_
    intro i hi
    obtain ⟨z,hz⟩ := hs i hi.1 hi.2
    filter_upwards [((continuous_const.sub (A.scont u i z)).abs.tendsto α).eventually
      (gt_mem_nhds hz)] with β h
    exact ⟨z,h⟩
  have h₃ : ∀ᶠ β in 𝓝 α, ∀ i ∈ Ico (front s).1 b.1,
      |val b i - A.row β u i| < 3 * mesh (Trial.task s u) :=
    (finite_Ico _ _).eventually_all.mpr fun i hi =>
      ((continuous_const.sub (A.rcont u i)).abs.tendsto _).eventually
        (gt_mem_nhds (he i hi.1 hi.2))
  filter_upwards [h₁,h₂,h₃] with β a c d
  exact ⟨hn,⟨a,fun i hi hi' => c i ⟨hi,hi'⟩⟩,fun i hi hi' => d i ⟨hi,hi'⟩⟩

theorem near_open (A : Shape P) (u a b d) : IsOpen {α | A.Near α u a b d} := by
  rw [isOpen_iff_mem_nhds]
  rintro α ⟨hn,he⟩
  have h : ∀ᶠ β in 𝓝 α, ∀ i < b.1, |val b i - A.value β u a i| < d :=
    (finite_Iio b.1).eventually_all.mpr fun i hi =>
      ((continuous_const.sub (A.continuous_value u _ i)).abs.tendsto _).eventually
        (gt_mem_nhds (he i hi))
  filter_upwards [h] with β hh
  exact ⟨hn,hh⟩
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Turn.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

structure Turn (A : Shape P) (α : P) (G : Trial) (s : State) (u : ℚ) (N : ℕ) (ρ : ℚ) : Prop where
  matchG : A.Matches α G
  ready : G.Ready s
  pos : 0 < u
  ge : G.lower s ≤ u
  lt : u < time s
  policy : A.Policy α G s u N ρ

theorem positive_rat {a : ℝ} (ha : 0 < a) : ∃ q : ℚ, 0 < q ∧ (q:ℝ) < a := by
  obtain ⟨q,h,h'⟩ := exists_rat_btwn ha
  exact ⟨q,Rat.cast_pos.mp h,h'⟩

namespace Turn
variable (H : A.Turn α G s u N ρ)
include H
theorem top : u ≤ G.top := H.lt.le.trans H.ready.2.1
theorem prev : A.k ≤ (front s).1 := H.matchG.start.trans_le H.ready.2.2.2.2
theorem len : (front s).1 < N := H.policy.1
theorem size : (0:ℝ) < ρ := Rat.cast_pos.mpr H.policy.2.1
theorem current (i) :
    A.value α u (front s) i = (G.atHead u (front s)).val i :=
  (H.matchG.at H.pos.le H.top H.prev _).symm

theorem row_eq (i) (hi : (front s).1 ≤ i) : A.row α u i = G.row u i :=
  H.matchG.exact _ H.pos.le H.top _ (H.prev.trans hi)

theorem covers (i) (hi : (front s).1 ≤ i) :
    ∃ z, A.span α u i z = G.row u i :=
  H.matchG.range _ H.pos.le H.top _ (H.prev.trans hi) _ ⟨Rat.cast_nonneg.mpr H.pos.le,le_rfl⟩

theorem mono {M : ℕ} {δ : ℚ} (hm : N ≤ M) (hd : 0 < δ) (hd' : δ ≤ ρ) :
    A.Turn α G s u M δ := by
  have hr : (δ:ℝ) ≤ ρ := Rat.cast_le.mpr hd'
  refine ⟨H.matchG,H.ready,H.pos,H.ge,H.lt,H.len.trans_le hm,hd,
    hr.trans_lt H.policy.2.2.1,fun b hb hh =>
      H.policy.2.2.2 b (hm.trans hb) ⟨fun i hi => (hh.1 _ (hi.trans_le hm)).trans_le hr,?_⟩⟩
  intro i hi hi'
  rcases lt_or_ge i M with e|e
  · have h₁ := H.len.le.trans hi
    obtain ⟨z,hz⟩ := H.covers _ h₁
    refine ⟨z,?_⟩
    have ht := hh.1 i e
    rw [value,if_neg (not_lt.mpr h₁),H.row_eq _ h₁] at ht
    rw [hz]; exact ht.trans_le hr
  obtain ⟨z,hz⟩ := hh.2 i e hi'
  exact ⟨z,hz.trans_le hr⟩

theorem begin_fit : ∃ b, A.Fits α s u N ρ b := by
  let j := Trial.task s u
  choose v hv using fun i => rat_close (A.value α u (front s) i)
    (lt_min H.size (mesh_pos j))
  refine ⟨head N v,le_rfl,⟨?_,fun i hi hl => (hl.not_ge hi).elim⟩,?_⟩
  · intro i hi; rw [val_head hi]
    exact (lt_min_iff.mp (hv i)).1
  intro i hi hl
  rw [val_head (show i < N from hl)]
  have he := (lt_min_iff.mp (hv i)).2
  rw [value,if_neg (not_lt.mpr hi)] at he
  change _ < 3 * mesh j
  linarith [mesh_pos j]

theorem near {a b : Head} {d : ℚ} (hk : A.k ≤ a.1)
    (hd : 0 < d) (h : A.Near α u a b d) :
    dist (G.atHead u b) (G.atHead u a) < (d:ℝ) := by
  let f (i) := |(G.atHead u b).val i - (G.atHead u a).val i|
  have bound (i : ℕ) : f i < d := by
    unfold f
    rw [Line.read,H.matchG.at H.pos.le H.top hk]
    split
    next e => exact h.2 _ e
    next e =>
      have he := h.1.trans (le_of_not_gt e)
      rw [value,if_neg (not_lt.mpr he),H.matchG.exact _ H.pos.le H.top i (hk.trans he),
        sub_self,abs_zero]
      exact Rat.cast_pos.mpr hd
  obtain ⟨k,_,hm⟩ := Set.exists_max_image _ f (finite_Iic b.1) ⟨_,mem_Iic.mpr le_rfl⟩
  refine lt_of_le_of_lt (ambient_dist ?_) (bound k)
  intro i
  by_cases hi : i ≤ b.1
  · exact hm i hi
  have h₁ := h.1
  rw [Line.read,Line.read,if_neg (by omega),if_neg (by omega),sub_self,abs_zero]
  exact abs_nonneg _
end Turn
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Fit.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

namespace Turn
variable (H : A.Turn α G s u N ρ)
include H

theorem perturb {b : Head} (hb : A.Fits α s u N ρ b) :
    ∃ ε > (0:ℝ), ∀ d : Head, b.1 ≤ d.1 →
      dist (G.atHead u d) (G.atHead u b) < ε → A.Fits α s u N ρ d := by
  let x := G.atHead u b
  let j := Trial.task s u
  have ev₁ : ∀ᶠ y in 𝓝 x, ∀ i < N, |y.val i - A.value α u (front s) i| < ρ := by
    refine (finite_Iio _).eventually_all.mpr fun i hi =>
      (((row_cont i).sub continuous_const).abs.tendsto x).eventually (gt_mem_nhds ?_)
    change |(G.atHead u b).val i - _| < _
    rw [Line.read,if_pos ((show i < N from hi).trans_le hb.1)]
    exact hb.2.1.1 _ hi
  have ev₂ : ∀ᶠ y in 𝓝 x, ∀ i ∈ Ico N b.1, ∃ z, |y.val i - A.span α u i z| < ρ := by
    refine (finite_Ico _ _).eventually_all.mpr ?_
    intro i hi
    obtain ⟨z,hz⟩ := hb.2.1.2 i hi.1 hi.2
    have ht : |x.val i - A.span α u i z| < ρ := by
      unfold x
      rw [Line.read,if_pos hi.2]
      exact hz
    exact ((((row_cont i).sub continuous_const).abs.tendsto x).eventually
      (gt_mem_nhds ht)).mono fun _ e => ⟨z,e⟩
  have ev₃ : ∀ᶠ y in 𝓝 x, ∀ i ∈ Ico (front s).1 b.1,
      |y.val i - A.row α u i| < 3 * mesh j := by
    refine (finite_Ico _ _).eventually_all.mpr fun i hi =>
      (((row_cont i).sub continuous_const).abs.tendsto x).eventually (gt_mem_nhds ?_)
    change |(G.atHead u b).val i - _| < _
    rw [Line.read,if_pos hi.2]
    exact hb.2.2 _ hi.1 hi.2
  obtain ⟨ε,he,hv⟩ := Metric.mem_nhds_iff.mp (ev₁.and (ev₂.and ev₃))
  refine ⟨min ε (min (ρ : ℝ) (mesh j)),lt_min he (lt_min H.size (mesh_pos _)),?_⟩
  intro d hd h
  obtain ⟨h₁,h₂,h₃⟩ := hv (mem_ball.mpr (lt_min_iff.mp h).1)
  have far (i) (hi : b.1 ≤ i) (hi' : i < d.1) :
      |val d i - G.row u i| < min (ρ : ℝ) (mesh j) := by
    have ht := (gap_le _ _ i).trans_lt (lt_min_iff.mp h).2
    rw [gap,Line.read,Line.read,if_pos hi',if_neg (not_lt.mpr hi)] at ht
    exact ht
  refine ⟨hb.1.trans hd,⟨?_,?_⟩,?_⟩
  · intro i hi
    specialize h₁ i hi
    rwa [Line.read,if_pos (hi.trans_le (hb.1.trans hd))] at h₁
  · intro i hi hi'
    rcases lt_or_ge i b.1 with e|e
    · specialize h₂ i ⟨hi,e⟩
      rwa [Line.read,if_pos hi'] at h₂
    obtain ⟨z,hz⟩ := H.covers i (H.len.le.trans hi)
    exact ⟨z,by rw [hz]; exact (lt_min_iff.mp (far i e hi')).1⟩
  intro i hi hi'
  rcases lt_or_ge i b.1 with e|e
  · specialize h₃ i ⟨hi,e⟩
    rwa [Line.read,if_pos hi'] at h₃
  rw [H.row_eq i hi]
  change _ < 3*mesh j
  linarith [(lt_min_iff.mp (far i e hi')).2,mesh_pos j]

theorem near_of_dist {a b : Head} {d : ℚ} (hk : A.k ≤ a.1) (hl : a.1 ≤ b.1)
    (h : dist (G.atHead u b) (G.atHead u a) < (d:ℝ)) : A.Near α u a b d := by
  refine ⟨hl,fun i hi => ?_⟩
  have he := (gap_le _ _ i).trans_lt h
  rwa [gap,Line.read,if_pos hi,H.matchG.at H.pos.le H.top hk] at he

theorem approach {a : Head} (ha : A.Fits α s u N ρ a) {ε : ℝ} (he : 0 < ε) :
    ∃ b : Head, a.1 ≤ b.1 ∧ A.Fits α s u N ρ b ∧
      dist (G.atHead u b) (G.atHead u a) < ε ∧ G.atHead u b ∈ G.U := by
  obtain ⟨r,hr,hf⟩ := H.perturb ha
  have hh := H.policy.2.2.2 a ha.1 ha.2.1
  obtain ⟨x,⟨hx,hu⟩,hd⟩ := Metric.mem_closure_iff.mp hh (min ε r / 2)
    (half_pos (lt_min he hr))
  obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp G.op _ hu
  obtain ⟨b,hb,hb'⟩ := close_head _ hx (lt_min ht (half_pos (lt_min he hr))) a.1
  have hdist : dist (G.atHead u b) (G.atHead u a) < min ε r := by
    rw [dist_comm] at hd
    refine (dist_triangle _ x _).trans_lt ?_
    change dist (center (G.modelAt u) b) x + _ < _
    linarith [(lt_min_iff.mp hb').2]
  exact ⟨b,hb,hf _ hb (lt_min_iff.mp hdist).2,(lt_min_iff.mp hdist).1,
    hsub (mem_ball.mpr (lt_min_iff.mp hb').1)⟩
end Turn
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Buffers.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

def lastRow (l : Form) : ℕ := max l.1 ((l.2.getD (0,false)).1)

theorem form_gap {x y : Ambient} {r : ℝ} {l : Form} (hr : 0 ≤ r)
    (h : ∀ i ≤ lastRow l, gap x y i ≤ r) :
    |linear l x - linear l y| ≤ 2*r := by
  rcases l with ⟨i,_|⟨j,b⟩⟩
  · exact (h i (le_max_left ..)).trans (by linarith)
  have hi := h i (le_max_left ..)
  by_cases e : i = j
  · simp only [linear,e,if_true] at *
    exact hi.trans (by linarith)
  have hj := h j (le_max_right ..)
  unfold gap at hi hj
  rw [abs_le] at hi hj ⊢
  cases b <;> simp [linear,e] <;> constructor <;> linarith

def Buffer (a b : Head) (r t : ℝ) :=
  a.1 ≤ b.1 ∧ ∀ i < a.1, |val b i - val a i| + t ≤ r

theorem Buffer.safe {a b r t} (h : Buffer a b r t) {x} (he : SafeHead x b t) :
    SafeHead x a r := by
  intro i hi
  linarith [abs_sub_le (x.val i) (val b i) (val a i),he i (hi.trans_le h.1),h.2 i hi]

theorem Buffer.by_dist {a b : Head} {r t : ℝ} {L : Line} {u} (hl : a.1 ≤ b.1)
    (h : dist (L.atHead u b) (L.atHead u a) + t ≤ r) : Buffer a b r t := by
  refine ⟨hl,fun i hi => ?_⟩
  have he := gap_le (L.atHead u b) (L.atHead u a) i
  rw [gap,Line.read,Line.read,if_pos hi,if_pos (hi.trans_le hl)] at he
  linarith

theorem near_center {r : Rep} {x : Ambient} (hx : proj x = r.profile)
    (U : Set Ambient) (ho : IsOpen U) (h : x ∈ U) (K : ℕ) :
    ∃ b : Head, K ≤ b.1 ∧ center r b ∈ U := by
  obtain ⟨ε,he,hh⟩ := Metric.isOpen_iff.mp ho _ h
  obtain ⟨b,hb,hb'⟩ := close_head r hx he K
  exact ⟨b,hb,hh hb'⟩

theorem off_plane (r : Rep) (a : Head) (l : Form) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ b : Head, a.1 ≤ b.1 ∧ lastRow l < b.1 ∧
      dist (center r b) (center r a) < ε ∧ linear l (center r b) ≠ c := by
  let W := {x : Ambient | linear l x ≠ c}
  have h : ∃ x ∈ layer r.profile ∩ ball (center r a) ε, x ∈ W := by
    by_cases e : linear l (center r a) = c
    · obtain ⟨y,hy,eq,hn⟩ := shift_row (center r a) l he
      exact ⟨y,⟨eq.trans (center_proj ..),hy⟩,fun he => hn (he.trans e.symm)⟩
    exact ⟨_,⟨center_proj ..,mem_ball_self he⟩,e⟩
  obtain ⟨x,⟨hx,hy⟩,hw⟩ := h
  obtain ⟨b,hb,hb'⟩ := near_center hx (ball (center r a) ε ∩ W)
    (isOpen_ball.inter (isOpen_ne_fun (linear_cont _) continuous_const))
    ⟨hy,hw⟩ (max a.1 (lastRow l+1))
  exact ⟨b,by omega,by omega,hb'.1,hb'.2⟩

theorem safe_linear {b : Head} {l : Form} (h : lastRow l < b.1)
    {r : ℝ} (hr : 0 ≤ r) {x : Ambient} (hx : SafeHead x b r) (s : Rep) :
    |linear l x - linear l (center s b)| ≤ 2*r := by
  refine form_gap hr (fun i hi => ?_)
  rw [gap,center_row,if_pos (lt_of_le_of_lt hi h)]
  exact hx _ (lt_of_le_of_lt hi h)
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Outside.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

namespace Turn
variable (H : A.Turn α G s u N ρ)
include H

theorem endpoint (i : ℕ) (hi : N ≤ i) (b : Bool) :
    ∃ w, w ∈ Icc (0:ℝ) u ∧ (u:ℝ) - w ≤ mesh (Trial.task s u) ∧
      ∀ v ∈ Icc (0:ℝ) u, (u:ℝ) - v ≤ mesh (Trial.task s u) →
        if b then G.row v i ≤ G.row w i else G.row w i ≤ G.row v i := by
  let v₀ := max (0:ℝ) ((u:ℝ) - mesh (Trial.task s u))
  have hu : (0:ℝ) ≤ u := Rat.cast_nonneg.mpr H.pos.le
  have ha : v₀ ∈ Icc (0:ℝ) u := ⟨le_max_left ..,max_le hu (sub_le_self _ (mesh_pos _).le)⟩
  have hb : (u:ℝ) - v₀ ≤ mesh (Trial.task s u) := by
    unfold v₀; linarith [le_max_right (0:ℝ) ((u:ℝ)-mesh (Trial.task s u))]
  have between' (v : ℝ) (hv : v ∈ Icc (0:ℝ) u) (hv' : (u:ℝ) - v ≤ mesh (Trial.task s u)) :=
    H.matchG.between u H.pos.le H.top i (H.prev.trans (H.len.le.trans hi)) v₀ ha v
      ⟨max_le hv.1 (by linarith),hv.2⟩
  have ex : ∃ w ∈ Icc v₀ (u:ℝ),
      G.row w i = if b then max (G.row u i) (G.row v₀ i) else min (G.row u i) (G.row v₀ i) := by
    cases b
    · rcases min_choice (G.row u i) (G.row v₀ i) with e|e
      · exact ⟨u,⟨ha.2,le_rfl⟩,e.symm⟩
      · exact ⟨v₀,⟨le_rfl,ha.2⟩,e.symm⟩
    · rcases max_choice (G.row u i) (G.row v₀ i) with e|e
      · exact ⟨u,⟨ha.2,le_rfl⟩,e.symm⟩
      · exact ⟨v₀,⟨le_rfl,ha.2⟩,e.symm⟩
  obtain ⟨w,hw,he⟩ := ex
  refine ⟨w,⟨ha.1.trans hw.1,hw.2⟩,by linarith [hw.1],fun v hv ev => ?_⟩
  have hn := between' v hv ev
  rw [he]
  cases b
  · exact hn.1
  · exact hn.2

theorem outside (i : ℕ) (hi : N ≤ i) (b : Bool) {δ : ℝ}
    (hd : 0 < δ) (hd' : 3*δ < ρ) (ht : 3*δ < mesh (Trial.task s u)) :
    ∃ q : ℚ, (∃ z, |(q:ℝ) - A.span α u i z| < ρ) ∧
      |(q:ℝ) - A.row α u i| < 3 * mesh (Trial.task s u) ∧
      ∀ v ∈ Icc (0:ℝ) u, (u:ℝ) - v ≤ mesh (Trial.task s u) →
        ∀ w, |w - (q:ℝ)| ≤ δ →
          if b then δ < w - G.row v i else w - G.row v i < -δ := by
  obtain ⟨w,hw,htime,ext⟩ := H.endpoint i hi b
  obtain ⟨z,hz⟩ := H.matchG.range u H.pos.le H.top i
    (H.prev.trans (H.len.le.trans hi)) w hw
  obtain ⟨q,hq⟩ := rat_close (G.row w i + if b then 5*δ/2 else -(5*δ/2)) (half_pos hd)
  rw [abs_lt] at hq
  have he : |(q:ℝ) - G.row w i| < 3*δ := by
    split at hq <;> rw [abs_lt] <;> constructor <;> linarith
  refine ⟨q,⟨z,by rw [hz]; exact he.trans hd'⟩,?_,?_⟩
  · have h := G.row_lip u w i
    rw [abs_of_nonneg (sub_nonneg.mpr hw.2),abs_sub_comm] at h
    rw [H.row_eq i (H.len.le.trans hi)]
    linarith [abs_sub_le (q:ℝ) (G.row w i) (G.row u i)]
  · intro v hv hv' y hy
    have e := ext v hv hv'
    rw [abs_le] at hy
    cases b <;> simp at e hq ⊢ <;> linarith
end Turn
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Dodge.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

namespace Turn
variable (H : A.Turn α G s u N ρ)
include H

theorem dodge {a} (ha : A.Fits α s u N ρ a) {r : ℝ} (hr : 0 < r) :
    ∃ b : Head, ∃ t : ℚ, 0 < t ∧ A.Fits α s u N ρ b ∧
      Buffer a b r t ∧ G.Avoid (Trial.task s u) u b t := by
  let j := Trial.task s u
  rcases (G.obs j).2 with ⟨l,c,hc⟩|blocked
  · obtain ⟨ε,he,hf⟩ := H.perturb ha
    obtain ⟨b,hb,hl,hd,hn⟩ := off_plane (G.modelAt u) a l c (lt_min he (half_pos hr))
    have he' : 0 < |linear l (G.atHead u b) - c|/2 :=
      half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
    obtain ⟨t,ht,ht'⟩ := positive_rat (lt_min (half_pos hr) he')
    have h₁ := (lt_min_iff.mp hd).2
    obtain ⟨h₂,h₃⟩ := lt_min_iff.mp ht'
    refine ⟨b,t,ht,hf b hb (lt_min_iff.mp hd).1,
      Buffer.by_dist (L := G.toLine) (u := u) hb ?_,?_⟩
    · change dist (center (G.modelAt u) b) (center (G.modelAt u) a) + _ ≤ _
      linarith
    intro v _ _ x _ hx he
    have h := safe_linear hl (Rat.cast_nonneg.mpr ht.le) hx (G.modelAt u)
    rw [hc _ he,abs_sub_comm] at h
    exact (not_lt_of_ge h) (by change _ < |linear l (G.atHead u b) - c|; linarith)
  · obtain ⟨t,ht,ht'⟩ := positive_rat
      (lt_min hr (half_pos (half_pos (lt_min H.size (mesh_pos j)))))
    have hd : (0:ℝ) < t := Rat.cast_pos.mpr ht
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
    have h₃ : 3 * (t:ℝ) < ρ := by linarith [min_le_left (ρ:ℝ) (mesh j)]
    have h₄ : 3 * (t:ℝ) < mesh j := by linarith [min_le_right (ρ:ℝ) (mesh j)]
    obtain ⟨m,hm,b,hb⟩ := blocked a.1 _ hd
    choose! q hq using fun i (hi : a.1 ≤ i) => H.outside i (ha.1.trans hi) (b i) hd h₃ h₄
    let v (i : ℕ) := if e : i < a.1 then a.2 ⟨i,e⟩ else q i
    let d := head (m+1) v
    have small (i) (hi : i < a.1) : val d i = val a i := by
      rw [val_head (show i < m+1 by omega)]
      simp [v,val,hi]
    have big (i) (hi : a.1 ≤ i) (hi' : i < d.1) : val d i = (q i:ℝ) := by
      rw [val_head (show i < m+1 from hi')]
      simp [v,not_lt.mpr hi]
    have len : a.1 ≤ d.1 := hm.trans (Nat.le_succ _)
    refine ⟨d,t,ht,⟨ha.1.trans len,⟨?_,?_⟩,?_⟩,⟨len,?_⟩,?_⟩
    · intro i hi
      rw [small _ (hi.trans_le ha.1)]; exact ha.2.1.1 i hi
    · intro i hi hi'
      rcases lt_or_ge i a.1 with e|e
      · rw [small _ e]; exact ha.2.1.2 i hi e
      rw [big _ e hi']; exact (hq i e).1
    · intro i hi hi'
      rcases lt_or_ge i a.1 with e|e
      · rw [small _ e]; exact ha.2.2 i hi e
      rw [big _ e hi']; exact (hq i e).2.1
    · intro i hi
      rw [small _ hi,sub_self,abs_zero,zero_add]; exact h₁.le
    intro u' hu' htime x hx hsafe hbad
    apply hb x hbad
    intro i hi
    have hi' : i < d.1 := Nat.lt_succ_of_le hi.2
    have e := hsafe i hi'
    rw [big i hi.1 hi'] at e
    have hrow : residualPart x i = x.val i - G.row u' i := by
      change x.val i - proj x (symbol i) = _
      rw [show proj x = _ from hx]
      rfl
    rw [paints,hrow]
    exact (hq _ hi.1).2.2 u' hu' htime _ e
end Turn
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Meet.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

variable {D E : Family P} 

theorem Turn.finish (H : A.Turn α G s u N ρ) {b : Head} {t : ℚ}
    (hf : A.Fits α s u N ρ b) (hu : G.atHead u b ∈ G.U)
    (hp : 0 < t) (ht : (t:ℝ) ≤ (rad s:ℝ)/2)
    (ha : G.Avoid (Trial.task s u) u b t) :
    G.Step s (advance s u b t) := by
  have hl := H.len.trans_le hf.1
  refine ⟨H.ready,⟨H.pos,H.top,hp,hu,H.ready.2.2.2.2.trans hl.le⟩,
    H.lt,H.ge,rfl,hl,ht,?_,?_,ha⟩
  · intro i hi
    have e := hf.2.1.1 i (lt_trans hi H.len)
    rw [value,if_pos hi] at e
    exact (e.trans H.policy.2.2.1).le
  intro i hi hi'
  have e := hf.2.2 i hi hi'
  rw [H.row_eq _ hi] at e
  exact e

theorem buffer_chain {a b c : Head} {r t d : ℝ} (h : Buffer a b r t) (h' : Buffer b c t d) :
    Buffer a c r d := by
  refine ⟨h.1.trans h'.1,fun i hi => ?_⟩
  linarith [h.2 i hi,h'.2 i (hi.trans_le h.1),abs_sub_le (val c i) (val b i) (val a i)]

theorem avoid_next {a b : Head} {r t : ℝ} {j} (ha : G.Avoid j u a r) (h : Buffer a b r t) :
    G.Avoid j u b t := fun v hv hv' x hx he => ha v hv hv' x hx (h.safe he)

def Hit (A : Shape P) (s : State) (u : ℚ) (N : ℕ) (ρ : ℚ)
    (c : Head) (d : ℚ) (b : Head) (a : P × Trial) :=
  A.Fits a.1 s u N ρ b ∧ a.2.atHead u b ∈ a.2.U ∧ A.Near a.1 u c b d

theorem Turn.hit (H : A.Turn α G s u N ρ) {c : Head} (hc : A.Fits α s u N ρ c)
    {d : ℚ} (hd : 0 < d) : ∃ b, A.Hit s u N ρ c d b (α,G) := by
  obtain ⟨b,hl,hf,he,hu⟩ := H.approach hc (Rat.cast_pos.mpr hd)
  exact ⟨b,hf,hu,H.near_of_dist (H.prev.trans (H.len.le.trans hc.1)) hl he⟩

theorem Turn.accept (H : A.Turn α G s u N ρ) {a : Head} (ha : A.Fits α s u N ρ a)
    {r : ℚ} (hr : 0 < r) :
    ∃ c d t, A.Fits α s u N ρ c ∧ (0:ℚ) < d ∧ (0:ℚ) < t ∧ (t:ℝ) ≤ (rad s:ℝ)/2 ∧
      ∀ b, A.Near α u c b d → Buffer a b r t ∧ A.Fits α s u N ρ b ∧ G.atHead u b ∈ G.U := by
  have hr' : (0:ℝ) < r := Rat.cast_pos.mpr hr
  obtain ⟨c,hl,hc,he,hu⟩ := H.approach ha (by positivity : (0:ℝ) < r/4)
  obtain ⟨ε,hε,hf⟩ := H.perturb hc
  obtain ⟨w,hw,hs⟩ := Metric.isOpen_iff.mp G.op _ hu
  obtain ⟨d,hd,hd'⟩ := positive_rat (lt_min (lt_min hε hw) (by positivity : (0:ℝ) < r/4))
  have e₁ := lt_min_iff.mp (lt_min_iff.mp hd').1
  obtain ⟨t,ht,ht'⟩ := positive_rat (lt_min (half_pos hr')
    (half_pos (Rat.cast_pos.mpr H.ready.2.2.1 : (0:ℝ) < rad s)))
  refine ⟨c,d,t,hc,hd,ht,(lt_min_iff.mp ht').2.le,fun b hb => ?_⟩
  have h₁ := H.near (H.prev.trans (H.len.le.trans hc.1)) hd hb
  refine ⟨Buffer.by_dist (L := G.toLine) (u := u) (hl.trans hb.1) ?_,
    hf _ hb.1 (h₁.trans e₁.1),hs (mem_ball.mpr (h₁.trans e₁.2))⟩
  linarith [dist_triangle (G.atHead u b) (G.atHead u c) (G.atHead u a),
    (lt_min_iff.mp hd').2,(lt_min_iff.mp ht').1]

theorem zone_cut {U : Set P} (ho : IsOpen U) (h : α ∈ zone D) (hu : α ∈ U) :
    α ∈ zone {a ∈ D | a.1 ∈ U} := by
  refine region_mono ?_ (region_cut ho ⟨h,hu⟩)
  rintro _ ⟨⟨a,ha,rfl⟩,hx⟩
  exact ⟨a,⟨ha,hx⟩,rfl⟩

theorem zone_reflect {U : Set P} (h : α ∈ closure U → α ∈ U)
    (hd : α ∈ zone D) (hu : ∀ a ∈ D, a.1 ∈ U) : α ∈ U := by
  apply h
  refine closure_mono ?_ (region_closure _ hd)
  rintro _ ⟨a,ha,rfl⟩
  exact hu a ha

theorem zone_choose [SecondCountableTopology P] {I : Type} [Countable I] (F : I → P × Trial → Prop)
    (h : ∀ a ∈ D, ∃ i, F i a) :
    ∀ᶠ α in residual P, α ∈ zone D → ∃ i, α ∈ zone {a ∈ D | F i a} := by
  apply region_choice (S := Prod.fst '' D) (fun i => Prod.fst '' {a ∈ D | F i a})
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨i,hi⟩ := h a ha
  exact mem_iUnion.mpr ⟨i,a,⟨ha,hi⟩,rfl⟩
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Sync.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

variable {D E : Family P} 

variable [SecondCountableTopology P]

theorem hits (hD : ∀ a ∈ D, A.Turn a.1 a.2 s u N ρ) :
    ∀ᶠ α in residual P, ∀ c d, (0:ℚ) < d → α ∈ zone D → A.Fits α s u N ρ c →
      ∃ b, A.Near α u c b d ∧ α ∈ zone {a ∈ D | A.Hit s u N ρ c d b a} := by
  refine eventually_countable_forall.mpr fun c =>
    eventually_countable_forall.mpr fun d => ?_
  by_cases hd : 0 < d
  · let E := {a ∈ D | A.Fits a.1 s u N ρ c}
    have ex (a) (ha : a ∈ E) := (hD a ha.1).hit ha.2 hd
    filter_upwards [zone_choose (D := E) (A.Hit s u N ρ c d) ex,
      eventually_countable_forall.mpr (fun b => generic_open (A.near_open u c b d))]
      with α pick gen _ ha hc
    obtain ⟨b,hb⟩ := pick (zone_cut (D := D) (α := α) (U := {β | A.Fits β s u N ρ c}) (A.fits_open s u N ρ c) ha hc)
    have h : α ∈ zone {a ∈ D | A.Hit s u N ρ c d b a} :=
      zone_mono (A := {a ∈ E | A.Hit s u N ρ c d b a}) (by exact fun _ e => ⟨e.1.1,e.2⟩) hb
    exact ⟨b,zone_reflect (U := {β | A.Near β u c b d}) (D := {a ∈ D | A.Hit s u N ρ c d b a}) (gen b) h (fun _ e => e.2.2.2),h⟩
  exact Eventually.of_forall fun α e => (hd e).elim

def Aligned (D : Family P) (s : State) (u : ℚ) (α : P) (G : Trial) :=
  ∃ t, time t = u ∧ G.Step s t ∧ α ∈ zone {a ∈ D | a.2.Step s t}

omit [SecondCountableTopology P] in
theorem Aligned.mono (h : Aligned E s u α G) (he : E ⊆ D) : Aligned D s u α G := by
  obtain ⟨t,ht,hs,hz⟩ := h
  exact ⟨t,ht,hs,zone_mono (A := {a ∈ E | a.2.Step s t}) (by exact fun _ e => ⟨he e.1,e.2⟩) hz⟩

theorem sync_protected (hD : ∀ a ∈ D, A.Turn a.1 a.2 s u N ρ)
    {b r} (hp : (0:ℚ) < r) (guard : ∀ a ∈ D, A.Fits a.1 s u N ρ b ∧
      a.2.Avoid (Trial.task s u) u b r) :
    ∀ᶠ α in residual P, α ∈ zone D → ∀ G, A.Turn α G s u N ρ → Aligned D s u α G := by
  filter_upwards [hits hD,generic_open (A.fits_open s u N ρ b)] with α pick gen hα G H
  have hb : A.Fits α s u N ρ b := zone_reflect (U := {β | A.Fits β s u N ρ b}) (D := D) gen hα (fun a h => (guard a h).1)
  obtain ⟨b',r',hp',hb',buf,safe⟩ := H.dodge hb (Rat.cast_pos.mpr hp)
  obtain ⟨c,d,t,hc,hd,ht,hs,act⟩ := H.accept hb' hp'
  obtain ⟨a,ha,hz⟩ := pick c d hd hα hc
  obtain ⟨hbuf,hf,hu⟩ := act a ha
  refine ⟨advance s u a t,rfl,H.finish hf hu ht hs (avoid_next safe hbuf),zone_mono ?_ hz⟩
  exact fun y hy => ⟨hy.1,(hD y hy.1).finish hy.2.1 hy.2.2.1 ht hs
    (avoid_next (guard y hy.1).2 (buffer_chain buf hbuf))⟩

theorem sync (hD : ∀ a ∈ D, A.Turn a.1 a.2 s u N ρ) :
    ∀ᶠ α in residual P, α ∈ zone D → ∀ G, A.Turn α G s u N ρ → Aligned D s u α G := by
  let F (p : Head × ℚ) (a : P × Trial) := 0 < p.2 ∧ A.Fits a.1 s u N ρ p.1 ∧
    a.2.Avoid (Trial.task s u) u p.1 p.2
  have ex (a) (ha : a ∈ D) : ∃ p, F p a := by
    obtain ⟨b,hb⟩ := (hD a ha).begin_fit
    obtain ⟨c,r,hr,hc,_,h⟩ := (hD a ha).dodge hb one_pos
    exact ⟨(c,r),hr,hc,h⟩
  have ev (p : Head × ℚ) : ∀ᶠ α in residual P, α ∈ zone {a ∈ D | F p a} →
      ∀ G, A.Turn α G s u N ρ → Aligned D s u α G := by
    by_cases e : 0 < p.2
    · let E := {a ∈ D | F p a}
      filter_upwards [sync_protected (D := E) (b := p.1) (fun _ h => hD _ h.1)
        e (fun _ h => h.2.2)] with α h hm G H
      exact (h hm G H).mono fun _ ha => ha.1
    exact Eventually.of_forall fun α h => (e (zone_ne h).some_mem.2.1).elim
  filter_upwards [zone_choose F ex,eventually_countable_forall.mpr ev] with α h he hm
  obtain ⟨p,hp⟩ := h hm
  exact he p hp
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Joint.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Descent

variable {P : Type} [TopologicalSpace P]

namespace Shape
variable {A : Shape P} {G : Trial} {α : P} {s : State} {u : ℚ} {N : ℕ} {ρ : ℚ}

variable {D E : Family P} 

variable [SecondCountableTopology P]

def CanTurn (A : Shape P) (s : State) (u : ℚ) (a : P × Trial) :=
  ∃ N ρ, A.Turn a.1 a.2 s u N ρ

theorem sync_all (hD : ∀ a ∈ D, A.CanTurn s u a) :
    ∀ᶠ α in residual P, α ∈ zone D → ∀ G, A.CanTurn s u (α,G) → Aligned D s u α G := by
  let F (i : ℕ × ℚ) (a : P × Trial) := A.Turn a.1 a.2 s u i.1 i.2
  have ex (a) (ha : a ∈ D) : ∃ i, F i a := by
    obtain ⟨N,ρ,h⟩ := hD a ha
    exact ⟨(N,ρ),h⟩
  have ev (i j : ℕ × ℚ) :
      ∀ᶠ α in residual P, α ∈ zone {a ∈ D | F i a} →
        ∀ G, F j (α,G) → Aligned D s u α G := by
    by_cases hj : 0 < j.2
    · let E := {a ∈ D | F i a}
      have all (a) (ha : a ∈ E) :
          A.Turn a.1 a.2 s u (max i.1 j.1) (min i.2 j.2) :=
        (show A.Turn _ _ _ _ _ _ from ha.2).mono (le_max_left ..)
          (lt_min ha.2.policy.2.1 hj) (min_le_left ..)
      filter_upwards [sync all] with α h he G H
      obtain ⟨a,ha⟩ := zone_ne he
      exact (h he G (Turn.mono H (le_max_right ..)
        (lt_min ha.2.policy.2.1 hj) (min_le_right ..))).mono fun _ hx => hx.1
    exact Eventually.of_forall fun _ _ _ h => (hj h.policy.2.1).elim
  filter_upwards [zone_choose F ex, eventually_countable_forall.mpr
    fun i => eventually_countable_forall.mpr (ev i)] with α pick h ha G ht
  obtain ⟨i,hi⟩ := pick ha
  obtain ⟨M,σ,hg⟩ := ht
  exact h i (M,σ) hi G hg

def Plays (A : Shape P) (E : Family P) :=
  ∀ a ∈ E, A.Matches a.1 a.2 ∧ A.Compliant a.1 a.2

omit [SecondCountableTopology P] in
theorem Plays.can {E : Family P} (h : A.Plays E) (a : P × Trial) (ha : a ∈ Active E s)
    (hp : 0 < u) (he : a.2.lower s ≤ u) (ht : u < time s) : A.CanTurn s u a := by
  obtain ⟨hm,hc⟩ := h a ha.1
  obtain ⟨n,r,hr⟩ := hc s ha.2 u hp he ht
  exact ⟨n,r,hm,ha.2,hp,he,ht,hr⟩

theorem joint {X Y : Family P} (hx : A.Plays X) (hy : A.Plays Y)
    (dis : ∀ s, ∀ a ∈ Active X s, ∀ b ∈ Active Y s,
      a.2.lower s = 0 → b.2.lower s ≠ 0) : Joint X Y := by
  intro s D sub
  let F (r : ℚ) (a : P × Trial) := a.2.lower s = r
  let Z (r : ℚ) := {a ∈ D | F r a}
  have ev (r u : ℚ) : ∀ᶠ α in residual P, α ∈ zone (Z r) →
      ∀ G, (α,G) ∈ Active Y s → u = max r (G.lower s) → Aligned (Z r) s u α G := by
    by_cases h : ∀ a ∈ Z r, A.CanTurn s u a
    · filter_upwards [sync_all h] with α e hα G hg eq
      obtain ⟨a,ha⟩ := zone_ne hα
      have hr : a.2.lower s = r := ha.2
      have hm := a.2.lower_spec (sub ha.1).2
      have hn := G.lower_spec hg.2
      have hu : 0 < u := by
        rw [eq,← hr]
        rcases hm.1.eq_or_lt with e'|e'
        · exact lt_max_of_lt_right (hn.1.lt_of_ne (dis _ a (sub ha.1) _ hg e'.symm).symm)
        exact lt_max_of_lt_left e'
      exact e hα G (hy.can _ hg hu (eq.symm ▸ le_max_right ..)
        (eq.trans_lt (max_lt (hr ▸ hm.2.1) hn.2.1)))
    refine Eventually.of_forall fun α he G hg eq => False.elim (h ?_)
    intro a ha
    have hr : a.2.lower s = r := ha.2
    have hm := a.2.lower_spec (sub ha.1).2
    have hn := G.lower_spec hg.2
    have hu : 0 < u := by
      rw [eq,← hr]
      rcases hm.1.eq_or_lt with e'|e'
      · exact lt_max_of_lt_right (hn.1.lt_of_ne (dis _ a (sub ha.1) _ hg e'.symm).symm)
      exact lt_max_of_lt_left e'
    exact hx.can a (sub ha.1) hu ((hr.trans_le (le_max_left ..)).trans_eq eq.symm)
      (eq.trans_lt (max_lt (hr ▸ hm.2.1) hn.2.1))
  filter_upwards [zone_choose (D := D) F (fun a _ => ⟨_,rfl⟩),
    eventually_countable_forall.mpr fun r => eventually_countable_forall.mpr (ev r)]
    with α pick h ha G hg
  obtain ⟨r,hr⟩ := pick ha
  obtain ⟨t,ht,hs,hz⟩ := h r _ hr G hg rfl
  refine ⟨t,r,ht,hs,zone_mono ?_ hz⟩
  exact fun a h' => ⟨h'.1.1,h'.1.2,h'.2⟩

theorem parameters {X Y : Family P} (hx : A.Plays X) (hy : A.Plays Y)
    (dis : ∀ a ∈ X, ∀ b ∈ Y, ∀ c : Head, A.k ≤ c.1 →
      a.2.atHead 0 c ∈ a.2.U → b.2.atHead 0 c ∉ b.2.U)
    (s₀ : State) (h₁ : ∀ a ∈ X, a.2.Ready s₀) (h₂ : ∀ b ∈ Y, b.2.Ready s₀) :
    Disjoint (zone X) (zone Y) := by
  refine (joint hx hy ?_).disjoint s₀ h₁ h₂
  intro s a ha b hb ea eb
  have h₃ := (a.2.lower_spec ha.2).2.2 0 ea.le ha.2.1.le
  have h₄ := (b.2.lower_spec hb.2).2.2 0 eb.le hb.2.1.le
  rw [Rat.cast_zero] at h₃ h₄
  exact dis a ha.1 b hb.1 _ ((hx _ ha.1).1.start.trans_le ha.2.2.2.2.2) h₃ h₄
end Shape
end Descent

end Construction
end Paper73
end
end

-- Adapted from Paper73/Arrays.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Tails

abbrev Grid := ℕ → Column

def pack (c : Column) (z : Grid) : Grid := pt [c] z
@[simp] theorem pack_zero (c z) : pack c z 0 = c := rfl
@[simp] theorem pack_succ (c z i) : pack c z (i+1) = z i := rfl

theorem pack_cont : Continuous (fun x : Column × Grid => pack x.1 x.2) := by
  refine continuous_pi fun i => ?_
  cases i
  · exact continuous_fst
  · rename_i n
    exact (continuous_apply n).comp continuous_snd

theorem split_cont : Continuous (fun z : Grid => (z 0,Table.drop z)) :=
  (continuous_apply _).prodMk (continuous_pi fun i => continuous_apply (i+1))

theorem grid_slice {W : Set Grid} (ho : IsOpen W) (hd : Dense W) :
    ∀ᶠ c in residual Column, Dense (pack c ⁻¹' W) := by
  let G (V : Set Grid) := Prod.fst '' ((fun x : Column × Grid => pack x.1 x.2) ⁻¹' W ∩
    Prod.snd ⁻¹' V)
  let J := {v : countableBasis Grid // v.val.Nonempty}
  haveI : Countable (countableBasis Grid) := (countable_countableBasis _).to_subtype
  have ev (v : J) : G v.val.val ∈ residual Column := by
    have hv := (isBasis_countableBasis Grid).isOpen v.val.property
    have op := isOpenMap_fst _ ((ho.preimage pack_cont).inter (hv.preimage continuous_snd))
    refine residual_of_dense_Gδ op.isGδ ?_
    intro c
    rw [_root_.mem_closure_iff]
    intro U hu hc
    obtain ⟨z,hz⟩ := v.property
    have hx : pack c z ∈ (fun z : Grid => (z 0,Table.drop z)) ⁻¹' (U ×ˢ v.val.val) := ⟨hc,hz⟩
    obtain ⟨w,hw,hw'⟩ := _root_.mem_closure_iff.mp (hd _)
      _ ((hu.prod hv).preimage split_cont) hx
    refine ⟨w 0,hw.1,(w 0,Table.drop w),⟨?_,hw.2⟩,rfl⟩
    exact (show pack (w 0) (Table.drop w) = w from pt_head_tail w).symm ▸ hw'
  have ev' : ∀ᶠ c in residual Column, ∀ v : J, c ∈ G v.val.val :=
    eventually_countable_forall.mpr ev
  filter_upwards [ev'] with c hc z
  rw [_root_.mem_closure_iff]
  intro V hv hz
  obtain ⟨v,hv',hz',he⟩ := (isBasis_countableBasis Grid).mem_nhds_iff.mp (hv.mem_nhds hz)
  obtain ⟨⟨a,w⟩,⟨hw,hw'⟩,rfl⟩ := hc ⟨⟨v,hv'⟩,⟨z,hz'⟩⟩
  exact ⟨w,he hw',hw⟩

def skip (k : ℕ) (z : Grid) : Grid := fun i j => z i (k+j)

theorem skip_cont (k) : Continuous (skip k) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply (k+j)).comp (continuous_apply i)

def merge (k : ℕ) (x y : Grid) : Grid := fun i j => if j < k then x i j else y i (j-k)
theorem merge_cont (k x) : Continuous (merge k x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases e : j < k
  · simp only [merge,if_pos e]; exact continuous_const
  simp only [merge,if_neg e]
  exact (continuous_apply _).comp (continuous_apply _)

@[simp] theorem merge_skip (k x) : merge k x (skip k x) = x := by
  funext i j
  unfold merge skip
  split
  · rfl
  next h => rw [Nat.add_sub_of_le (not_lt.mp h)]

@[simp] theorem skip_merge (k x y) : skip k (merge k x y) = y := by
  funext i j
  simp [skip,merge]

theorem skip_open (k) : IsOpenMap (skip k) := by
  intro U hu
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  have hm : merge k x (skip k x) ∈ U := by simpa
  exact mem_of_superset ((merge_cont k x).continuousAt (hu.mem_nhds hm))
    fun y hy => ⟨merge k x y,hy,skip_merge ..⟩
end Tails

end Construction
end Paper73
end
end

-- Adapted from Paper73/Pruning.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Tails

def trace (p : Word) (z : Grid) : Grid :=
  fun i => if i < p.length then fun j => symbol j (p.take (i+1)) else z (i-p.length)

def array (x : Path) : Grid := fun i j => symbol j (node x i)
def params (n k : ℕ) (x : Path) := skip k (rest (array x) n)

theorem take_head (x : Path) {n i} (h : i ≤ n) :
    (headList x n).take i = headList x i := by
  obtain ⟨v,e⟩ := headList_prefix x h
  rw [e,List.take_append_of_le_length (by simp)]
  simp

theorem trace_self (x : Path) (n) :
    trace (headList x n) (rest (array x) n) = array x := by
  funext i j
  rw [trace,headList_length]
  split
  next e => rw [take_head x (by omega)]; rfl
  next e => rw [rest,Nat.add_sub_of_le (not_lt.mp e)]

theorem trace_step (p : Word) (b : Tip) (z : Grid) :
    trace (p ++ [b]) z = trace p (pack (column p b) z) := by
  funext i
  simp only [trace,List.length_append,List.length_singleton]
  rcases lt_trichotomy i p.length with h|h|h
  · rw [if_pos h,if_pos (by omega),List.take_append_of_le_length (by omega)]
  · subst i
    rw [if_pos (by omega),if_neg (by omega),Nat.sub_self,pack_zero,
      show p.length+1 = (p++[b]).length by simp,List.take_length]
    rfl
  rw [if_neg (by omega),if_neg (by omega),show i-p.length = i-(p.length+1)+1 by omega,
    pack_succ]

theorem trace_cont (p : Word) : Continuous (trace p) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i < p.length
  · simp only [trace,if_pos hi]; exact continuous_const
  simp only [trace,if_neg hi]; exact continuous_apply _

theorem trace_rest (p : Word) (z : Grid) : rest (trace p z) p.length = z := by
  funext i
  simp [rest,trace]

structure Demands where
  W : Word → ℕ → Set Grid
  op : ∀ p j, IsOpen (W p j)
  dense : ∀ p j, Dense (W p j)

namespace Demands
variable (d : Demands) (k : ℕ)

def target (p : Word) (n j : ℕ) := {z : Grid | rest z n ∈ d.W (p.take n) j}
def test (p : Word) (n j : ℕ) := trace p ⁻¹' d.target p n j

theorem test_open (p n j) : IsOpen (d.test p n j) :=
  (d.op _ _).preimage ((continuous_pi (fun i => continuous_apply (n+i))).comp (trace_cont p))

def Live (p : Word) := ∀ n ∈ Icc k p.length, ∀ j, Dense (d.test p n j)
theorem self (p j) : d.test p p.length j = d.W p j := by
  ext z
  simp [test,target,trace_rest]

theorem start (p) : d.Live p.length p := by
  intro n hn j
  have e := le_antisymm hn.2 hn.1
  rw [e,d.self]
  exact d.dense _ _

theorem grow {p} (hp : d.Live k p) {V : Set Column} (ho : IsOpen V) (hn : V.Nonempty) :
    ∃ b, column p b ∈ V ∧ d.Live k (p ++ [b]) := by
  have ev : ∀ᶠ c in residual Column, ∀ n ∈ Icc k p.length, ∀ j, Dense (pack c ⁻¹' d.test p n j) :=
    (finite_Icc _ _).eventually_all.mpr fun n h =>
      eventually_countable_forall.mpr fun j => grid_slice (d.test_open ..) (hp n h j)
  obtain ⟨x,hx,ok⟩ : ∃ c ∈ V ∩ range (column p),
      ∀ n ∈ Icc k p.length, ∀ j, Dense (pack c ⁻¹' d.test p n j) := by
    by_contra h
    apply category p ho hn
    exact ev.mono (fun c hc e => h ⟨c,e,hc⟩)
  obtain ⟨hv,b,rfl⟩ := hx
  refine ⟨b,hv,fun n h j => ?_⟩
  rcases h.2.eq_or_lt with he|he
  · rw [he,d.self]
    exact d.dense _ _
  have hle : n ≤ p.length := by simp at he; exact he
  have eq : d.test (p++[b]) n j = pack (column p b) ⁻¹' d.test p n j := by
    ext z
    simp [test,target,trace_step,List.take_append_of_le_length hle]
  rw [eq]
  exact ok n ⟨h.1,hle⟩ j

end Demands
end Tails

end Construction
end Paper73
end
end

-- Adapted from Paper73/ExtendWord.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Tails

namespace Demands
variable {d : Demands} {k : ℕ} {p : Word}

theorem extend_box (hp : d.Live k p) (V : ℕ → Set Column) (ho : ∀ i, IsOpen (V i))
    (hn : ∀ i, (V i).Nonempty) (n : ℕ) (T : Set Grid)
    (hT : ∀ z : Grid, (∀ i < n, z i ∈ V i) → trace p z ∈ T) :
    ∃ q, p <+: q ∧ d.Live k q ∧ ∀ z, trace q z ∈ T := by
  induction n generalizing p V with
  | zero => exact ⟨p,List.prefix_refl _,hp,fun z => hT _ fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := grow _ _ hp (ho 0) (hn 0)
    have e (z : Grid) (hz : ∀ i < n, z i ∈ V (i+1)) : trace (p++[b]) z ∈ T := by
      rw [trace_step]
      apply hT
      rintro (_|i) h
      · exact hb
      · exact hz _ (by omega)
    obtain ⟨q,hq,hq',ht⟩ := ih hb' _ (fun i => ho (i+1)) (fun i => hn (i+1)) e
    exact ⟨q,(show p <+: (p++[b]) from ⟨_,rfl⟩).trans hq,hq',ht⟩

theorem extend_one (hp : d.Live k p) {n} (hn : n ∈ Icc k p.length) (j : ℕ) :
    ∃ q, p <+: q ∧ d.Live k q ∧ ∀ z, trace q z ∈ d.target p n j := by
  obtain ⟨x,hx⟩ := (hp n hn j).nonempty
  obtain ⟨m,V,hv,he⟩ := Moving.finitely ((d.test_open _ _ _).mem_nhds hx)
  exact extend_box hp (fun i => interior (V i)) (fun _ => isOpen_interior)
    (fun i => ⟨x i,mem_interior_iff_mem_nhds.mpr (hv i)⟩) m _
    (fun z h => he z fun i hi => interior_subset (h i hi))

theorem children (hp : d.Live k p) :
    ∃ b : Bool → Tip, Function.Injective b ∧ ∀ i, d.Live k (p ++ [b i]) := by
  let V (i : Bool) := {c : Column | c 0 = if i then 1 else 0}
  have hs (i) : (V i).Nonempty := ⟨fun _ => if i then 1 else 0,rfl⟩
  have ho (i) : IsOpen (V i) := (isOpen_discrete {z : Trit | z = if i then 1 else 0}).preimage
    (continuous_apply 0 (A := fun _ : ℕ => Trit))
  choose b hb hc using fun i => grow _ _ hp (ho i) (hs i)
  refine ⟨b,?_,hc⟩
  intro x y e
  have he : (if x then (1:Trit) else 0) = (if y then (1:Trit) else 0) :=
    (show column p (b x) 0 = _ from hb x).symm.trans
      ((congrArg (fun a => column p a 0) e).trans (hb y))
  cases x <;> cases y <;> simp_all only [Bool.false_eq_true,↓reduceIte,zero_ne_one,one_ne_zero]

theorem target_pass {q : Word} (h : p <+: q) {n j} (hn : n ≤ p.length)
    (he : ∀ z, trace q z ∈ d.target p n j) :
    ∀ z, trace q z ∈ d.target q n j := by
  obtain ⟨v,rfl⟩ := h
  simpa only [target,List.take_append_of_le_length hn] using he
end Demands
end Tails

end Construction
end Paper73
end
end

-- Adapted from Paper73/Streams.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

def Through (p : Word) (x : Path) := headList x p.length = p

theorem Through.down {p q x} (h : Through q x) (he : p <+: q) : Through p x := by
  rw [Through,← Tails.take_head x he.length_le,h]
  exact (List.prefix_iff_eq_take.mp he).symm

theorem Through.get {p x} (h : Through p x) {i} (hi : i < p.length) :
    x i = p[i] := by
  have he := congrArg (fun w : Word => w[i]?) h
  simpa [List.getElem?_eq_getElem,hi] using he

theorem through_pt (p : Word) (x : Path) : Through p (pt p x) := by
  simpa [Through] using pre_pt p x 0

theorem path_of (w : ℕ → Word) (h : ∀ n, w n <+: w (n+1))
    (inc : StrictMono (fun n => (w n).length)) : ∃ x, ∀ n, Through (w n) x := by
  have pre (n m : ℕ) (hn : n ≤ m) : w n <+: w m := by
    induction m,hn using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m _ ih => exact ih.trans (h m)
  let a (n : ℕ) : Path := pt (w n) default
  let x (i) := a (i+1) i
  refine ⟨x,fun n => ?_⟩
  have he : Through (w n) (a n) := through_pt ..
  refine Eq.trans (pre_congr ?_) he
  intro i hi
  have hi' : i < (w (i+1)).length := inc.id_le _
  rcases le_total n (i+1) with hl|hl
  · exact (((through_pt _ (default : Path)).down (pre _ _ hl)).get hi).trans
      (he.get hi).symm
  · exact ((through_pt _ (default : Path)).get hi').trans ((he.down (pre _ _ hl)).get hi').symm

theorem append_distinct {p : Word} {a b : Tip} {x y}
    (hx : Through (p++[a]) x) (hy : Through (p++[b]) y) (he : a ≠ b) : x ≠ y := by
  rintro rfl
  have eq : p++[a] = p++[b] := hx.symm.trans (by simpa [Through] using hy)
  exact he (by simpa using eq)

end Construction
end Paper73
end
end

-- Adapted from Paper73/Survive.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Tails

namespace Demands
variable {d : Demands} {k : ℕ} {p : Word}

def Front (d : Demands) (k n : ℕ) := {q : Word // d.Live k q ∧ k+n ≤ q.length}

def Done (d : Demands) (k n : ℕ) (q : Word) :=
  ∀ z, trace q z ∈ d.target q (k+(Nat.unpair n).1) (Nat.unpair n).2

theorem fork (n) (a : d.Front k n) :
    ∃ q : Bool → d.Front k (n+1), (∀ i, a.val <+: (q i).val ∧
      a.val.length < (q i).val.length ∧ d.Done k n (q i).val) ∧
      ∀ i j, i ≠ j → ∀ x y, Through (q i).val x → Through (q j).val y → x ≠ y := by
  obtain ⟨b,hb,hg⟩ := children a.property.1
  have h (i) : k+(Nat.unpair n).1 ∈ Icc k (a.val++[b i]).length :=
    ⟨Nat.le_add_right ..,by have := a.property.2; have := Nat.unpair_left_le n; simp; omega⟩
  choose w hw ht hd using fun i => extend_one (hg i) (h i) (Nat.unpair n).2
  have inc (i) : a.val.length < (w i).length := by
    simpa using (hw i).length_le
  let q (i) : d.Front k (n+1) := ⟨w i,ht i,by have := inc i; have := a.property.2; omega⟩
  refine ⟨q,fun i => ⟨(show a.val <+: (a.val++[b i]) from ⟨_,rfl⟩).trans (hw i),inc i,
    target_pass (hw i) (h i).2 (hd i)⟩,?_⟩
  exact fun i j he x y hx hy => append_distinct (hx.down (hw i)) (hy.down (hw j)) (hb.ne he)

def Meets (d : Demands) (k : ℕ) (x : Path) :=
  ∀ n ≥ k, ∀ j, rest (array x) n ∈ d.W (headList x n) j

theorem copy (d : Demands) (p : Word) :
    ∃ f : Bits → Path, Continuous f ∧ Function.Injective f ∧
      ∀ z, Through p (f z) ∧ d.Meets p.length (f z) := by
  let k := p.length
  choose q hq hs using fun n a => fork (d := d) (k := k) n a
  let w (z : Bits) : (n : ℕ) → d.Front k n :=
    Nat.rec (motive := d.Front k) ⟨p,d.start p,le_rfl⟩ (fun n a => q n a (z n))
  let v (z : Bits) (n) := (w z n).val
  have prev (z n) : v z n <+: v z (n+1) := (hq n (w z n) (z n)).1
  have inc (z) : StrictMono (fun n => (v z n).length) :=
    strictMono_nat_of_lt_succ fun n => (hq n (w z n) (z n)).2.1
  choose f hf using fun z => path_of (v z) (prev z) (inc z)
  have st (z t : Bits) (n) (h : ∀ i < n, z i = t i) : w z n = w t n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change q n (w z n) (z n) = q n (w t n) (t n)
      rw [ih (fun i hi => h i (by omega)),h n (by omega)]
  refine ⟨f,continuous_pi fun i => continuous_iff_continuousAt.mpr (fun z => ?_),?_,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) z (i+1)).mem_nhds
      (PiNat.self_mem_cylinder _ _)] with t ht
    have eq : v t (i+1) = v z (i+1) := congrArg Subtype.val (st _ _ _ ht)
    have hh : Through (v z (i+1)) (f t) := eq ▸ hf t (i+1)
    have he : i < (v z (i+1)).length := (inc z).id_le _
    exact ((hf z (i+1)).get he).trans (hh.get he).symm
  · intro z t e
    by_contra he
    have ne := Function.ne_iff.mp he
    let n := Nat.find ne
    have eq : w z n = w t n := st z t n (fun i hi => not_not.mp (Nat.find_min ne hi))
    have ht : Through (q n (w z n) (t n)).val (f t) := by rw [eq]; exact hf _ (n+1)
    exact hs n (w z n) _ _ (Nat.find_spec ne) _ _ (hf z (n+1)) ht e
  intro z
  refine ⟨hf _ 0,?_⟩
  intro i hi j
  let n := Nat.pair (i-k) j
  let l := (v z (n+1)).length
  have he : v z (n+1) = headList (f z) l := (hf z (n+1)).symm
  have hi' : i ≤ l := by
    have hh : k + (n+1) ≤ l := (w z (n+1)).property.2
    have hne : i-k ≤ n := Nat.left_le_pair .. 
    change k ≤ i at hi
    omega
  have hh : d.Done k n (v z (n+1)) := (hq n (w z n) (z n)).2.2
  have hh' := hh (rest (array (f z)) l)
  rw [he,trace_self] at hh'
  unfold target at hh'
  have ee : Nat.unpair n = (i-k,j) := Nat.unpair_pair ..
  simpa only [mem_setOf_eq,ee,Nat.add_sub_of_le (show k ≤ i from hi),take_head _ hi'] using hh'

end Demands
end Tails

end Construction
end Paper73
end
end

-- Adapted from Paper73/Masks.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

namespace Tails


abbrev Mask := Word → {s : Set Grid // s ∈ residual Grid}

def live (B : Set Path) (M : Mask) (p : Word) : Set Path :=
  {x | x ∈ B ∧ Through p x ∧ ∀ n ≥ p.length, rest (array x) n ∈ (M (headList x n)).val}

variable {B : Set Path} {M : Mask} {p q : Word} {x : Path}

theorem live_more (h : x ∈ live B M p) (he : p <+: q) (hq : Through q x) :
    x ∈ live B M q := ⟨h.1,hq,fun n hn => h.2.2 n (he.length_le.trans hn)⟩

theorem live_nonempty (sp : Split B) (M : Mask) (p : Word) : (live B M p).Nonempty := by
  have aux (q : Word) : ∃ W : ℕ → Set Grid, (∀ i, IsOpen (W i) ∧ Dense (W i)) ∧
      ∀ z, (∀ i, z ∈ W i) → z ∈ (M q).val := by
    obtain ⟨S,hs,hd,hsc,hsub⟩ := mem_residual_iff.mp (M q).property
    obtain ⟨W,he⟩ := (hsc.insert Set.univ).exists_eq_range (insert_nonempty _ _)
    refine ⟨W,fun i => ?_,fun z hz => hsub (mem_sInter.mpr ?_)⟩
    · have hg : W i ∈ insert Set.univ S := by rw [he]; exact mem_range_self _
      rcases hg with e|e
      · rw [e]; exact ⟨isOpen_univ,dense_univ⟩
      exact ⟨hs _ e,hd _ e⟩
    intro t ht
    obtain ⟨i,rfl⟩ := (show t ∈ range W by rw [← he]; exact mem_insert_of_mem _ ht)
    exact hz i
  choose W ho hw using aux
  let d : Demands := ⟨W,fun q i => (ho q i).1,fun q i => (ho q i).2⟩
  obtain ⟨f,hc,hi,hf⟩ := d.copy p
  have h := (sp (range f) ⟨f,hc,hi,rfl⟩).1
  have hn : (range f ∩ B).Nonempty := by
    by_contra! e
    rw [e,mk_eq_zero] at h
    exact continuum_pos.ne h
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hn
  exact ⟨_,hz,(hf z).1,fun n hn => hw _ _ ((hf z).2 n hn)⟩

def imageAt (B : Set Path) (M : Mask) (p : Word) (k : ℕ) (A : Set Path) :=
  params p.length k '' (live B M p ∩ A)

theorem shrink (B : Set Path) (p : Word) (k : ℕ) (A : Set Path) :
    ∃ C : Mask, ∀ M : Mask, (∀ q, p <+: q → (M q).val ⊆ (C q).val) →
      imageAt B M p k A ⊆ region (imageAt B M p k A) := by
  let Y (M) := imageAt B M p k A
  let Z := ⋃ M, sparseOpen (Y M)
  have ho : IsOpen Z := isOpen_iUnion fun _ => sparse_open _
  obtain ⟨D,hD,he⟩ := (HereditarilyLindelofSpace.isLindelof Z).elim_countable_subcover
    (fun N => sparseOpen (Y N)) (fun _ => sparse_open _) (Subset.refl _)
  letI : Countable D := hD
  let C (q : Word) := {z : Grid | (skip k z ∈ closure Z → skip k z ∈ Z) ∧
    ∀ N : D, z ∈ (N.val q).val ∧ skip k z ∉ Y N.val \ region (Y N.val)}
  have ok (q) : C q ∈ residual Grid := by
    have ht := tendsto_residual_of_isOpenMap (skip_cont k) (skip_open k)
    refine inter_mem (ht.eventually (generic_open ho)) (eventually_countable_forall.mpr ?_)
    exact fun N => inter_mem (N.val q).property (ht (region_excess (Y N.val)))
  refine ⟨fun q => ⟨C q,ok q⟩,fun M hm => ?_⟩
  rintro _ ⟨x,⟨hx,ha⟩,rfl⟩ h
  have ht : rest (array x) p.length ∈ C p := hm p (List.prefix_refl p)
    (by have hh := hx.2.2 p.length le_rfl; rwa [hx.2.1] at hh)
  have hz := ht.1 (closure_mono (subset_iUnion (fun N => sparseOpen (Y N)) M) h)
  obtain ⟨N,hn,hu⟩ := mem_iUnion₂.mp (he hz)
  apply (ht.2 ⟨N,hn⟩).2
  refine ⟨⟨x,⟨⟨hx.1,hx.2.1,?_⟩,ha⟩,rfl⟩,fun e => e (subset_closure hu)⟩
  intro n hn'
  have hp : p <+: headList x n := by
    obtain ⟨v,hv⟩ := headList_prefix x hn'
    exact ⟨v,by rw [hv,hx.2.1]⟩
  exact ((hm _ hp (hx.2.2 n hn')).2 ⟨N,hn⟩).1

theorem survivors (B : Set Path) {I : Word → Type} [∀ p, Countable (I p)]
    (k : ∀ p, I p → ℕ) (A : ∀ p, I p → Set Path) :
    ∃ M : Mask, ∀ p i, imageAt B M p (k p i) (A p i) ⊆ region (imageAt B M p (k p i) (A p i)) := by
  choose C hc using fun p i => shrink B p (k p i) (A p i)
  let M (q : Word) := {z : Grid | ∀ n, ∀ i, z ∈ (C (q.take n) i q).val}
  have ok (q) : M q ∈ residual Grid :=
    eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
      (C _ _ q).property
  refine ⟨fun q => ⟨M q,ok q⟩,fun p i => hc p i _ ?_⟩
  intro q hq z hz
  have ht : q.take p.length = p := (List.prefix_iff_eq_take.mp hq).symm
  have he := hz p.length
  rw [ht] at he
  exact he i

end Tails

end Construction
end Paper73
end
end

-- Adapted from Paper73/Rails.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows


open Tails Descent

/-- Positive rational initial weights followed by the endpoint time. -/
structure Rail (p : Word) where
  v : ℕ → ℚ
  bound : v 0 ≤ 1
  anti : Antitone v
  pos : 0 < v p.length
  stop : ∀ i ≥ p.length, v i = v p.length

namespace Rail
variable {p : Word}

theorem ext {a b : Rail p} (e : a.v = b.v) : a = b := by cases a; cases b; congr

instance : Countable (Rail p) :=
  Function.Injective.countable (f := fun L : Rail p => fun i : Fin (p.length+1) => L.v i) (by
    intro F G e
    apply Rail.ext
    funext i
    by_cases hi : i < p.length+1
    · exact congrFun e ⟨i,hi⟩
    rw [F.stop _ (by omega),G.stop _ (by omega)]
    exact congrFun e ⟨_,Nat.lt_succ_self _⟩)

variable (F : Rail p)

def top := F.v p.length
theorem positive : 0 < (F.top:ℝ) := by exact_mod_cast F.pos
theorem least (i) : F.top ≤ F.v i := by
  rcases le_total i p.length with h|h
  · exact F.anti h
  · exact le_of_eq (F.stop i h).symm

def clamp (t : ℝ) := max 0 (min t (F.top:ℝ))
theorem clamp_zero (t) : 0 ≤ F.clamp t := le_max_left ..
theorem clamp_top (t) : F.clamp t ≤ F.top := max_le F.positive.le (min_le_right ..)
theorem clamp_eq {t} (ht : t ∈ Icc (0:ℝ) F.top) : F.clamp t = t := by
  rw [clamp,min_eq_left ht.2,max_eq_right ht.1]

def weights (t : ℝ) : Weights where
  w i := if i < p.length then F.v i else F.clamp t
  nonneg i := by
    split
    · exact_mod_cast (F.pos.le.trans (F.least i))
    exact F.clamp_zero t
  anti := by
    intro i j h
    dsimp
    by_cases hi : i < p.length
    · rw [if_pos hi]
      split
      · exact_mod_cast F.anti h
      exact (F.clamp_top _).trans (by exact_mod_cast F.least _)
    rw [if_neg hi,if_neg (by omega)]

theorem before {i} (hi : i < p.length) (t) : F.weights t i = (F.v i : ℝ) := if_pos hi
theorem after {i} (hi : p.length ≤ i) (t) : F.weights t i = F.clamp t :=
  if_neg (not_lt.mpr hi)

def rep (x : Path) (t : ℝ) : Rep :=
  ⟨x,F.weights t,by
    by_cases h : 0 < p.length
    · rw [before _ h]; exact_mod_cast F.bound
    rw [after _ (by omega)]
    exact (F.clamp_top _).trans (by exact_mod_cast (F.least 0).trans F.bound)⟩

theorem flat (x t) : (F.rep x t).Flat :=
  ⟨p.length,fun _ hi => (F.after hi t).trans (F.after le_rfl t).symm⟩

theorem simple (x t) : (F.rep x t).Simple := by
  intro i j hi hj
  have h (k) (hk : ¬ Rational ((F.rep x t).u k)) : p.length ≤ k :=
    le_of_not_gt fun e => hk ⟨F.v k,by rw [rep]; exact (F.before e t).symm⟩
  exact (F.after (h _ hi) t).trans (F.after (h _ hj) t).symm

def value (F : Rail p) (w : Column) (t : ℝ) (z : Column) : ℝ :=
  partialSum C (F.weights 0) w p.length +
    gain C w p.length * (t * total (status C w p.length) .unit z)

theorem same_value {v w : Column} (h : ∀ i < p.length, v i = w i) (t z) :
    F.value v t z = F.value w t z := by
  obtain ⟨a,b,c⟩ := initial h C (F.weights 0)
  rw [value,value,a,b,c]

theorem formula (x : Path) (t : ℝ) (d : Display) :
    (F.rep x t).profile d = F.value (tape x d) (F.clamp t) (rest (tape x d) p.length) := by
  have h (i) (hi : p.length ≤ i) : F.weights t i = F.weights t p.length :=
    (F.after hi t).trans (F.after le_rfl t).symm
  change total C (F.weights t) (tape x d) = _
  rw [expand _ _ _ p.length,Rep.total_flat _ h,after _ le_rfl,value]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [F.before (Finset.mem_range.mp hi),F.before (Finset.mem_range.mp hi)]

theorem slope (w z : Column) :
    |gain C w p.length * total (status C w p.length) .unit z| ≤ 2 * (3/4:ℝ)^p.length := by
  have h (s) : |total s .unit z| ≤ 2 * size s := by
    have hh := total_bound s .unit z
    cases s <;> norm_num [band,size,Table.lower,Table.upper,abs_le,Weights.unit,Weights.flat] at hh ⊢ <;>
      constructor <;> linarith
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)).trans ?_
  have e := contraction C w p.length
  rw [show size C = 1 by rfl,one_mul] at e
  linarith

theorem lip (x u v) : dist (F.rep x u).profile (F.rep x v).profile ≤ 2 * |u-v| := by
  have hc : |F.clamp u - F.clamp v| ≤ |u-v| := by
    simp only [clamp,max_def,min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [F.positive,le_abs_self (u-v),
      neg_le_abs (u-v),abs_nonneg (u-v)]
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro d
  rw [Real.dist_eq,formula,formula,value,value,add_sub_add_left_eq_sub,← mul_sub,← sub_mul,
    mul_left_comm,abs_mul]
  rw [mul_comm 2]
  refine mul_le_mul hc ((slope _ _).trans ?_) (abs_nonneg _) (abs_nonneg _)
  · exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

def line (x : Path) : Line := ⟨F.top,F.pos,F.rep x,F.lip x⟩

end Rail

end Construction
end Paper73
end
end

-- Adapted from Paper73/Slopes.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent

namespace Rail
variable {p : Word}


def vary (b : Bool) (v z : Column) := if b then pt [v 0] z else z

theorem one_step (s : Phase) (a : Trit) (z : Column) :
    total s .unit (pt [a] z) = first s a + scale s a * total (step s a) .unit z := by
  rw [unfold_total,show Weights.unit 0 = 1 by rfl,one_mul]
  rfl

theorem vary_zero (b v s) : ∃ z, total s .unit (vary b v z) = 0 := by
  cases b
  · simpa only [vary,Bool.false_eq_true,if_false,← mem_range,full] using
      (show 0 ∈ range (total s .unit) by rw [full]; exact zero_mem _ zero_le_one)
  obtain ⟨a,ha,he⟩ := commonZero s (v 0)
  rw [← full] at ha
  obtain ⟨z,rfl⟩ := ha
  exact ⟨z,(one_step ..).trans he⟩

theorem vary_self (b v) : ∃ z, vary b v z = v := by
  cases b
  · exact ⟨v,rfl⟩
  · exact ⟨Table.drop v,pt_head_tail v⟩

theorem vary_interval (b v s) : IsPreconnected (range fun z => total s .unit (vary b v z)) := by
  have h (q) : IsPreconnected (range (total q .unit)) := by
    rw [full]
    exact isPreconnected_Icc
  cases b
  · exact h s
  let f (t : ℝ) := first s (v 0) + scale s (v 0) * t
  have e : (fun z => total s .unit (vary true v z)) =
      f ∘ total (step s (v 0)) .unit := funext fun _ => one_step ..
  rw [e,Set.range_comp]
  exact (h _).image _ (by unfold f; fun_prop)

variable (F : Rail p)

theorem continuous_value (w t) : Continuous (F.value w t) :=
  continuous_const.add (continuous_const.mul (continuous_const.mul (continuous_total ..)))

theorem interval (w t b v) :
    OrdConnected (range fun z => F.value w t (vary b v z)) := by
  let f (a : ℝ) := partialSum C (F.weights 0) w p.length + gain C w p.length * (t * a)
  change OrdConnected (range (f ∘ (fun z => total (status C w p.length) .unit (vary b v z))))
  rw [Set.range_comp]
  exact ((vary_interval b v (status C w p.length)).image f (by unfold f; fun_prop)).ordConnected

theorem between (w z) {u v t : ℝ} (h : t ∈ Icc v u) :
    F.value w t z ∈ uIcc (F.value w u z) (F.value w v z) := by
  let a := gain C w p.length * total (status C w p.length) .unit z
  have eq (r) : F.value w r z = partialSum C (F.weights 0) w p.length + r * a := by
    dsimp [value,a]; ring
  rw [eq,eq,eq,mem_uIcc]
  rcases le_total a 0 with he|he
  · exact .inl ⟨add_le_add_right (mul_le_mul_of_nonpos_right h.2 he) _,
      add_le_add_right (mul_le_mul_of_nonpos_right h.1 he) _⟩
  · exact .inr ⟨add_le_add_right (mul_le_mul_of_nonneg_right h.1 he) _,
      add_le_add_right (mul_le_mul_of_nonneg_right h.2 he) _⟩

theorem earlier (w v b) {u t : ℝ} (h : t ∈ Icc 0 u) :
    ∃ z, F.value w u (vary b v z) = F.value w t v := by
  obtain ⟨z,hz⟩ := vary_self b v
  obtain ⟨y,hy⟩ := vary_zero b v (status C w p.length)
  apply (F.interval w u b v).uIcc_subset _ _ (F.between w v h)
  · exact ⟨z,by simp only [hz]⟩
  · exact ⟨y,by simp only [value,hy,mul_zero,zero_mul]⟩

def prefixTape (p : Word) (i : ℕ) := tape (pt p default) (symbol i)

theorem agreed {x} (h : Through p x) (i) :
    ∀ j < p.length, tape x (symbol i) j = prefixTape p i j := by
  intro j hj
  have e : node x j = node (pt p default) j := by
    rw [node,node,← take_head _ hj,← take_head (pt p default) hj,h,through_pt p default]
  exact congrArg (symbol i) e

theorem row {x} (h : Through p x) {t} (ht : t ∈ Icc (0:ℝ) F.top) (i) :
    (F.line x).row t i = F.value (prefixTape p i) t (rest (tape x (symbol i)) p.length) := by
  change (F.rep x t).profile (symbol i) = _
  rw [F.formula,F.clamp_eq ht,F.same_value (agreed h i)]

def atRow (k : ℕ) (z : Grid) (i : ℕ) : Column := fun j => z j (i-k)

theorem at_params (x : Path) {k i} (h : k ≤ i) :
    atRow k (params p.length k x) i = rest (tape x (symbol i)) p.length := by
  funext n
  simp only [atRow,params,skip,Nat.add_sub_of_le h]
  rfl

def shape (k : ℕ) (b : Bool) : Shape Grid where
  k := k
  row z t i := F.value (prefixTape p i) t (atRow k z i)
  span z t i y := F.value (prefixTape p i) t (vary b (atRow k z i) y)
  rcont t i := (F.continuous_value _ _).comp
    (continuous_pi fun n => (continuous_apply _).comp (continuous_apply n))
  scont t i y := by
    refine (F.continuous_value _ _).comp ?_
    cases b
    · exact continuous_const
    refine continuous_pi fun n => ?_
    cases n
    · exact (continuous_apply (i-k)).comp (continuous_apply 0)
    · exact continuous_const

end Rail

end Construction
end Paper73
end
end

-- Adapted from Paper73/Advance.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent

namespace Rail
variable {p : Word}


def nextWord (p : Word) (x : Path) (b : Bool) := headList x (p.length + b.toNat)
@[simp] theorem next_len (p x b) : (nextWord p x b).length = p.length + b.toNat :=
  headList_length ..
theorem next_through (p x b) : Through (nextWord p x b) x := by
  rw [Through,next_len]; rfl
theorem extends_next {x} (h : Through p x) (b) : p <+: nextWord p x b := by
  rw [List.prefix_iff_eq_take,nextWord,take_head x (Nat.le_add_right ..)]
  exact h.symm

variable (F : Rail p) {u : ℚ}
def advance (x : Path) (b : Bool) (hu : 0 < u) (ht : u ≤ F.top) : Rail (nextWord p x b) where
  v i := if i < p.length then F.v i else u
  bound := by split; exact F.bound; exact (ht.trans (F.least 0)).trans F.bound
  anti := by
    intro i j he
    dsimp
    by_cases hi : i < p.length
    · rw [if_pos hi]
      split
      · exact F.anti he
      exact ht.trans (F.least _)
    rw [if_neg hi,if_neg (by omega)]
  pos := by simp [hu]
  stop := by
    intro i hi
    rw [next_len] at hi ⊢
    rw [if_neg (by omega),if_neg (by omega)]

variable {x : Path} (b : Bool) (hu : 0 < u) (ht : u ≤ F.top)

@[simp] theorem advance_top : (F.advance x b hu ht).top = u := by
  simp [top,advance]

theorem advance_before {i} (h : i < p.length) : (F.advance x b hu ht).v i = F.v i :=
  if_pos h

theorem advance_rep :
    (F.advance x b hu ht).rep x u = F.rep x u := by
  let G := F.advance x b hu ht
  have h : (u:ℝ) ∈ Icc (0:ℝ) F.top := ⟨by exact_mod_cast hu.le,by exact_mod_cast ht⟩
  have h' : (u:ℝ) ∈ Icc (0:ℝ) G.top := ⟨h.1,by simp [G]⟩
  have eq : G.weights u = F.weights u := by
    unfold weights
    congr 1
    funext i
    rw [F.clamp_eq h,G.clamp_eq h',next_len]
    by_cases hi : i < p.length
    · rw [if_pos hi,if_pos (by omega),show G.v i = F.v i from if_pos hi]
    rw [if_neg hi,show G.v i = u from if_neg hi,ite_self]
  change G.rep x u = _
  unfold rep
  congr 1

def endRow (i : ℕ) := F.value (prefixTape p i) F.top

theorem end_cont (i) : Continuous (F.endRow i) := F.continuous_value ..

theorem advance_row (hx : Through p x) (i z) :
    (F.advance x b hu ht).endRow i z =
      F.value (prefixTape p i) u (vary b (rest (tape x (symbol i)) p.length) z) := by
  let G := F.advance x b hu ht
  let w := tape x (symbol i)
  have eq : (F.advance x b hu ht).endRow i z = G.value w u z := by
    rw [endRow,advance_top,← G.same_value (agreed (next_through p x b) i)]
  rw [eq,← F.same_value (agreed hx i)]
  change G.value w u z = F.value w u (vary b (rest w p.length) z)
  have hp : partialSum C (G.weights 0) w p.length = partialSum C (F.weights 0) w p.length := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    rw [G.before (by rw [next_len]; omega),F.before h,show G.v j = F.v j from if_pos h]
  have hq : G.weights 0 p.length = u ∨ b = false := by
    by_cases hb : b = false
    · exact .inr hb
    left
    rw [G.before (by rw [next_len]; simp [Bool.eq_true_of_not_eq_false hb]),
      show G.v p.length = u from if_neg (lt_irrefl _)]
  rw [value,value,next_len]
  cases b
  · simp only [Bool.toNat_false, Nat.add_zero, hp, vary, Bool.false_eq_true, if_false]
  · have hq' := hq.resolve_right (by decide)
    simp only [Bool.toNat_true,vary,if_true,one_step,status,gain]
    rw [partialSum,Finset.sum_range_succ,hq',coeff_eq,← partialSum,hp,
      show rest w p.length 0 = w p.length from rfl]
    ring

theorem subrange (hx : Through p x) (i) :
    range ((F.advance x b hu ht).endRow i) ⊆ range (F.endRow i) := by
  rintro _ ⟨z,rfl⟩
  rw [advance_row _ _ _ _ hx]
  exact F.earlier _ _ false (show (u:ℝ) ∈ Icc (0:ℝ) F.top from
    ⟨by exact_mod_cast hu.le,by exact_mod_cast ht⟩)

end Rail

end Construction
end Paper73
end
end

-- Adapted from Paper73/Windows.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent

namespace Rail
variable {p : Word}


def slot (F : Rail p) (a : Head) (i : ℕ) : Set ℝ :=
  if i < a.1 then {val a i} else range (F.endRow i)

def Window (F : Rail p) (a : Head) (e : ℝ) : Set Ambient :=
  {x | ∃ d, 0 ≤ d ∧ d < e ∧ ∀ i, ∃ y ∈ F.slot a i, |x.val i - y| ≤ d}

variable (F : Rail p) {a : Head} {e : ℝ}

theorem slot_interval (a i) :
    ∃ l r, l ≤ r ∧ F.slot a i = Icc l r := by
  by_cases h : i < a.1
  · exact ⟨_,_,le_rfl,by rw [slot,if_pos h,Icc_self]⟩
  rw [slot,if_neg h]
  let S := range (F.endRow i)
  have hn : S.Nonempty := range_nonempty _
  have hc : IsCompact S := isCompact_range (F.end_cont _)
  have ho : OrdConnected S := F.interval (prefixTape p i) F.top false default
  refine ⟨_,_,le_csSup hc.bddAbove (hc.sInf_mem hn),Subset.antisymm ?_
    (ho.out (hc.sInf_mem hn) (hc.sSup_mem hn))⟩
  exact fun x hx => ⟨csInf_le hc.bddBelow hx,le_csSup hc.bddAbove hx⟩

theorem window_open (a e) : IsOpen (F.Window a e) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨d,hd,h,hy⟩
  refine ⟨e-d,by linarith,fun y he => ⟨d+dist y x,add_nonneg hd dist_nonneg,?_,?_⟩⟩
  · rw [mem_ball] at he; linarith
  intro i
  obtain ⟨z,hz,ha⟩ := hy i
  refine ⟨_,hz,?_⟩
  linarith [abs_sub_le (y.val i) (x.val i) z,show |y.val i-x.val i| ≤ dist y x from gap_le ..]

theorem permitted_row {x} (hx : Through p x) {t} (ht : t ∈ Icc (0:ℝ) F.top) (i) :
    (F.line x).row t i ∈ range (F.endRow i) := by
  rw [F.row hx ht]
  exact F.earlier _ _ false ht

theorem center_slot {x} (hx : Through p x) {t} (ht : t ∈ Icc (0:ℝ) F.top) (a : Head) (i) :
    ((F.line x).atHead t a).val i ∈ F.slot a i := by
  rw [Line.read,slot]
  split
  · exact rfl
  exact F.permitted_row hx ht _

theorem center_mem {x} (hx : Through p x) {t} (ht : t ∈ Icc (0:ℝ) F.top) (a : Head)
    (he : 0 < e) : (F.line x).atHead t a ∈ F.Window a e :=
  ⟨0,le_rfl,he,fun i => ⟨_,F.center_slot hx ht a i,by simp⟩⟩

theorem close_bound {x} (hx : x ∈ closure (F.Window a e)) (i : ℕ) :
    ∃ y ∈ F.slot a i, |x.val i - y| ≤ e := by
  obtain ⟨l,r,hl,eq⟩ := F.slot_interval a i
  have sub : closure (F.Window a e) ⊆ {x : Ambient | x.val i ∈ Icc (l-e) (r+e)} := by
    refine closure_minimal ?_ (isClosed_Icc.preimage (row_cont i))
    rintro z ⟨d,_,hd,h⟩
    obtain ⟨y,hy,hz⟩ := h i
    rw [eq] at hy
    exact ⟨by linarith [hy.1,(abs_le.mp hz).1],by linarith [hy.2,(abs_le.mp hz).2]⟩
  have he : 0 ≤ e := by
    obtain ⟨_,_,d,hd,hd',_⟩ := mem_closure_iff.mp hx univ isOpen_univ trivial
    exact hd.trans hd'.le
  have h := sub hx
  rw [eq]
  rcases lt_or_ge (x.val i) l with a'|a'
  · exact ⟨l,left_mem_Icc.mpr hl,abs_le.mpr ⟨by linarith [h.1],by linarith⟩⟩
  rcases lt_or_ge r (x.val i) with b|b
  · exact ⟨r,right_mem_Icc.mpr hl,abs_le.mpr ⟨by linarith,by linarith [h.2]⟩⟩
  exact ⟨x.val i,⟨a',b⟩,by simpa⟩

theorem nest {q : Word} (G : Rail q) {c : Head} (hc : a.1 ≤ c.1)
    (sub : ∀ i, range (G.endRow i) ⊆ range (F.endRow i)) {x : Ambient}
    (hx : x ∈ F.Window a e) (ht : ∀ i < c.1, x.val i = val c i) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → closure (G.Window c r) ⊆ F.Window a e := by
  obtain ⟨d,hd,hd',hy⟩ := hx
  refine ⟨e-d,by linarith,fun r hr hr' y he => ⟨d+r,by linarith,by linarith,fun i => ?_⟩⟩
  obtain ⟨z,hz,hz'⟩ := G.close_bound he i
  rw [slot] at hz
  split at hz
  next hi =>
    obtain ⟨w,hw,hw'⟩ := hy i
    have eq : z = x.val i := (mem_singleton_iff.mp hz).trans (ht _ hi).symm
    rw [eq] at hz'
    exact ⟨w,hw,by linarith [abs_sub_le (y.val i) (x.val i) w]⟩
  next hi =>
    exact ⟨z,by rw [slot,if_neg (by omega)]; exact sub i hz,by linarith⟩

end Rail

end Construction
end Paper73
end
end

-- Adapted from Paper73/Charts.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent

namespace Rail
variable {p : Word}


variable (F : Rail p)

def chart (x : Path) := proj ⁻¹' ((fun t => (F.rep x t).profile) '' Icc (0:ℝ) F.top)

theorem chart_closed (x) : IsClosed (F.chart x) := by
  have hc : Continuous fun t => (F.rep x t).profile := by
    refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul ?_)
    exact fun u v => by simpa [Real.dist_eq] using F.lip x u v
  exact (isCompact_Icc.image hc).isClosed.preimage proj_cont

theorem chart_sep (x) : IsSeparable (F.chart x) := by
  let f (q : ℚ × Head) := center (F.rep x q.1) q.2
  refine ⟨range f,countable_range _,?_⟩
  rintro y ⟨t,_,ht⟩
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨a,_,ha⟩ := close_head _ ht.symm (half_pos he) 0
  obtain ⟨q,hq⟩ := rat_close t (show 0 < ε/4 by linarith)
  refine ⟨_,mem_range_self (f := f) (q,a),?_⟩
  rw [dist_comm]
  have h : dist (f (q,a)) (center (F.rep x t) a) ≤ 2 * |(q:ℝ)-t| := (F.line x).travel q t a
  linarith [dist_triangle (f (q,a)) (center (F.rep x t) a) y]

theorem chart_valid (x) : ∀ y ∈ F.chart x, OnPath x y := by
  rintro y ⟨t,_,ht⟩
  exact good_layer (F.simple x t) (F.flat x t) y ht.symm

theorem chart_layer (x) {t} (ht : t ∈ Icc (0:ℝ) F.top) :
    layer (F.rep x t).profile ⊆ F.chart x :=
  fun _ h => ⟨t,ht,Eq.symm h⟩

theorem chart_height (x) {t} (ht : t ∈ Icc (0:ℝ) F.top)
    {y} (hy : y ∈ layer (F.rep x t).profile) : depth (p.length+1) y = t :=
  (depth_of hy _).trans ((F.after le_rfl t).trans (F.clamp_eq ht))

theorem inside {x} (hx : Through p x) {a : Head} {e : ℝ} (he : 0 < e)
    {y} (hy : y ∈ F.chart x) (hi : ∀ i, ∃ w ∈ F.slot a i, |y.val i - w| < e) :
    y ∈ F.Window a e := by
  obtain ⟨t,ht,hy⟩ := hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tracks y).small (half_pos he))
  have aux (n) : ∃ d, 0 ≤ d ∧ d < e ∧ ∀ i < n, ∃ w ∈ F.slot a i, |y.val i-w| ≤ d := by
    induction n with
    | zero => exact ⟨0,le_rfl,he,by simp⟩
    | succ n ih =>
      obtain ⟨d,hd,hd',hw⟩ := ih
      obtain ⟨z,hz,hz'⟩ := hi n
      refine ⟨max d |y.val n-z|,le_max_of_le_left hd,max_lt hd' hz',fun i h => ?_⟩
      rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|hl
      · exact ⟨z,hz,le_max_right ..⟩
      obtain ⟨w,hw,hw'⟩ := hw i hl
      exact ⟨w,hw,le_max_of_le_left hw'⟩
  obtain ⟨d,hd,hd',hw⟩ := aux (max N a.1)
  refine ⟨max d (e/2),le_max_of_le_left hd,max_lt hd' (half_lt_self he),fun i => ?_⟩
  rcases lt_or_ge i (max N a.1) with h|h
  · obtain ⟨w,hw,hw'⟩ := hw i h
    exact ⟨w,hw,le_max_of_le_left hw'⟩
  have hb := hN i (by omega)
  rw [Real.dist_eq,← hy] at hb
  rw [slot,if_neg (by omega)]
  exact ⟨_,F.permitted_row hx ht i,le_max_of_le_right hb.le⟩

theorem wall {x} (hx : Through p x) (a : Head) {e : ℝ} (he : 0 < e) :
    Thin (F.chart x ∩ frontier (F.Window a e)) := by
  choose l r hl eq using F.slot_interval a
  let f (j : ℕ × Bool) := {y : Ambient |
    y.val j.1 = if j.2 then r j.1 + e else l j.1 - e}
  refine ⟨range f,countable_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨isClosed_eq (row_cont j.1) continuous_const,
      .inl ⟨(j.1,none),_,fun _ hy => hy⟩⟩
  rintro y ⟨hy,hc,ho⟩
  rw [(F.window_open a e).interior_eq] at ho
  by_contra hn
  refine ho (F.inside hx he hy ?_)
  intro i
  have h₁ : y.val i ≠ l i - e := fun hh => hn ⟨_,mem_range_self (f := f) (i,false),hh⟩
  have h₂ : y.val i ≠ r i + e := fun hh => hn ⟨_,mem_range_self (f := f) (i,true),hh⟩
  obtain ⟨w,hw,hw'⟩ := F.close_bound hc i
  rw [eq] at hw ⊢
  obtain ⟨h₃,h₄⟩ := abs_le.mp hw'
  rcases lt_or_ge (y.val i) (l i) with h|h
  · have : l i-e < y.val i := lt_of_le_of_ne (by linarith [hw.1]) h₁.symm
    exact ⟨_,left_mem_Icc.mpr (hl i),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  rcases lt_or_ge (r i) (y.val i) with h'|h'
  · have : y.val i < r i+e := lt_of_le_of_ne (by linarith [hw.2]) h₂
    exact ⟨_,right_mem_Icc.mpr (hl i),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  exact ⟨_,⟨h,h'⟩,by simpa⟩

end Rail

end Construction
end Paper73
end
end

-- Adapted from Paper73/Anchors.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent

namespace Rail
variable {p : Word}


variable (F : Rail p)

def locked := {y : Ambient | ∀ i < p.length, entryAt i (p.take (i+1)) (proj y) = F.v i}

theorem locked_closed : IsClosed F.locked := by
  simp only [locked,setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((entry_cont i _).comp proj_cont) continuous_const

theorem through_node {x} (h : Through p x) {i} (hi : i < p.length) :
    node x i = p.take (i+1) := by
  have he := take_head x (show i+1 ≤ p.length from hi)
  rw [h] at he
  exact he.symm

theorem lock_of {x : Path} (hx : Through p x) : F.chart x ⊆ F.locked := by
  rintro y ⟨t,_,hy⟩ i hi
  rw [← hy,Rep.entry,← through_node hx hi]
  exact ((F.rep x t).atNode_self i).trans (F.before hi t)

theorem of_lock {y} (h : y ∈ F.locked) {i} (hi : i < p.length) :
    node (model y).path i = p.take (i+1) ∧ (model y).u i = F.v i := by
  have he := h i hi
  rw [proj,Rep.entry,Rep.atNode] at he
  split at he
  next hn => exact ⟨hn,he⟩
  exact False.elim ((F.positive.trans_le (Rat.cast_le.mpr (F.least i))).ne he)

theorem lock_mono {q} {G : Rail q} (hp : p <+: q)
    (hv : ∀ i < p.length, G.v i = F.v i) : G.locked ⊆ F.locked := by
  rintro y hy i hi
  obtain ⟨w,rfl⟩ := hp
  have h := hy i (by simp; omega)
  rw [List.take_append_of_le_length hi,hv _ hi] at h
  exact h

def blockSet (a : Head) (e : ℝ) := F.locked ∩ closure (F.Window a e)
theorem block_closed (a e) : IsClosed (F.blockSet a e) := F.locked_closed.inter isClosed_closure

theorem matched {x} (hx : Through p x) (b k) {G : Trial}
    (hl : G.toLine = F.line x) (hk : k = G.start) :
    (F.shape k b).Matches (params p.length k x) G := by
  have he : G.top = F.top := congrArg Line.top hl
  have ht {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ G.top) : (u:ℝ) ∈ Icc (0:ℝ) F.top :=
    ⟨by exact_mod_cast hu,by exact_mod_cast hu'.trans_eq he⟩
  refine ⟨hk,?_,?_,?_⟩
  · intro u hu hu' i hi
    rw [hl,F.row hx (ht hu hu')]
    simp only [shape,at_params x (show k ≤ i from hi)]
  · intro u hu hu' i hi v hv
    rw [hl,F.row hx ⟨hv.1,hv.2.trans (ht hu hu').2⟩]
    simp only [shape,at_params x (show k ≤ i from hi)]
    exact F.earlier _ _ _ hv
  intro u hu hu' i _ v hv w hw
  rw [hl,F.row hx (ht hu hu'),F.row hx ⟨hv.1,hv.2.trans (ht hu hu').2⟩,
    F.row hx ⟨hv.1.trans hw.1,hw.2.trans (ht hu hu').2⟩]
  exact F.between _ _ hw

theorem zero_common {x y} (hx : Through p x) (hy : Through p y) (a) :
    (F.line x).atHead 0 a = (F.line y).atHead 0 a := by
  have h : (0:ℝ) ∈ Icc (0:ℝ) F.top := ⟨le_rfl,F.positive.le⟩
  apply dist_le_zero.mp
  refine ambient_dist fun i => ?_
  simp only [Line.read,F.row hx h,F.row hy h,value,zero_mul,mul_zero,sub_self,abs_zero,le_refl]

end Rail

end Construction
end Paper73
end
end

-- Adapted from Paper73/Sides.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

structure Sides where
  U : Bool → Set Ambient
  op : ∀ i, IsOpen (U i)
  dis : Disjoint (U false) (U true)

namespace Sides
variable (S : Sides)

def rem := (S.U false ∪ S.U true)ᶜ
theorem closed : IsClosed S.rem := ((S.op _).union (S.op _)).isClosed_compl
theorem opp {y} {i : Bool} (h : y ∉ S.rem) (hy : y ∉ S.U i) : y ∈ S.U (!i) := by
  have hh : y ∈ S.U false ∪ S.U true := by_contra h
  cases i
  · exact hh.resolve_left hy
  exact hh.resolve_right hy

theorem outer {i y} (hy : y ∈ closure (S.U i)) (h : y ∉ S.U i) : y ∈ S.rem := by
  intro he
  have hn := S.opp (notMem_compl_iff.mpr he) h
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy _ (S.op _) hn
  cases i
  · exact Set.disjoint_left.mp S.dis hz' hz
  exact Set.disjoint_left.mp S.dis hz hz'
end Sides

def Rail.endpoint {p} (F : Rail p) (x : Path) (a : Head) := (F.line x).atHead F.top a
def Rail.hits {p} (F : Rail p) (a : Head) (e : ℚ) (U : Set Ambient) :=
  {x : Path | ball (F.endpoint x a) (e:ℝ) ⊆ U}

structure Contest where
  B : Set Path
  X : Set Ambient
  split : Split B
  sel : Selected B X
  S : Sides
  L : Set Ambient
  closed : IsClosed L
  few : ¬ Full X (L ∩ S.rem)
  M : Mask
  generic : ∀ p (F : Rail p) a e i, imageAt B M p a.1 (F.hits a e (S.U i)) ⊆
    region (imageAt B M p a.1 (F.hits a e (S.U i)))

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}

theorem choose_mask (S : Sides) (B : Set Path) :
    ∃ M : Mask, ∀ p (F : Rail p) (a : Head) e i, imageAt B M p a.1 (F.hits a e (S.U i)) ⊆
      region (imageAt B M p a.1 (F.hits a e (S.U i))) := by
  obtain ⟨M,h⟩ := survivors B (I := fun p => Rail p × Head × ℚ × Bool)
    (fun _ j => j.2.1.1) (fun _ j => j.1.hits j.2.1 j.2.2.1 (S.U j.2.2.2))
  exact ⟨M,fun p F a e i => h p (F,a,e,i)⟩

variable (J : Contest)

def good (F : Rail p) (a : Head) (e : ℚ) (i : Bool) :=
  region (imageAt J.B J.M p a.1 (F.hits a e (J.S.U i)))
def overlap (F : Rail p) (a : Head) (e : ℚ) := ∃ z, ∀ i, z ∈ J.good F a e i

def localSet (F : Rail p) (a : Head) (e : ℚ) := F.blockSet a e ⊆ J.L

theorem narrow {d : ℚ} (h : d ≤ e) (i) :
    J.good F a e i ⊆ J.good F a d i :=
  region_mono (image_mono (inter_subset_inter_right _ fun _ hx =>
    (ball_subset_ball (Rat.cast_le.mpr h)).trans hx))

theorem local_thin {x} (hb : x ∈ J.B) (hx : Through p x) (he : 0 < e)
    (hl : J.localSet F a e) (i) :
    Thin (F.chart x ∩ frontier (F.Window a e ∩ J.S.U i)) := by
  have ht : Thin (F.chart x ∩ (J.L ∩ J.S.rem)) :=
    thin_on_path J.sel hb ((F.chart_closed _).inter (J.closed.inter J.S.closed))
      ((F.chart_sep x).mono inter_subset_left)
      (fun y hy => F.chart_valid x y hy.1) (fun hh => J.few (hh.mono inter_subset_right))
  refine (ht.union (F.wall hx a (Rat.cast_pos.mpr he))).subset ?_
  rintro y ⟨hy,hc,ho⟩
  have hw := closure_mono inter_subset_left hc
  rw [((F.window_open a _).inter (J.S.op _)).interior_eq] at ho
  by_cases h : y ∈ F.Window a e
  · exact .inl ⟨hy,hl ⟨F.lock_of hx hy,hw⟩,
      J.S.outer (closure_mono inter_subset_right hc) (fun hs => ho ⟨h,hs⟩)⟩
  exact .inr ⟨hy,hw,fun e => h (interior_subset e)⟩

theorem trial {x} (hb : x ∈ J.B) (hx : Through p x) (he : 0 < e)
    (hl : J.localSet F a e) (i) :
    ∃ G : Trial, G.toLine = F.line x ∧ G.start = a.1 ∧ G.U = F.Window a e ∩ J.S.U i := by
  obtain ⟨W,hw,ho,hs⟩ := J.local_thin hb hx he hl i
  obtain ⟨D,hd⟩ := (hw.insert ∅).exists_eq_range (insert_nonempty ..)
  have obs (n) : Obstacle (D n) := by
    have h : D n ∈ insert ∅ W := by rw [hd]; exact mem_range_self _
    rcases h with h|h
    · rw [h]; exact ⟨isClosed_empty,.inl ⟨(0,none),0,by simp⟩⟩
    exact ho _ h
  refine ⟨⟨F.line x,a.1,_,(F.window_open a _).inter (J.S.op i),
    fun n => D (Nat.unpair n).1,fun _ => obs _,?_⟩,rfl,rfl,rfl⟩
  intro v hv y hy hf k
  obtain ⟨V,hv',hy'⟩ := hs ⟨F.chart_layer x hv hy,hf⟩
  obtain ⟨j,rfl⟩ := show V ∈ range D by rw [← hd]; exact mem_insert_of_mem _ hv'
  exact ⟨Nat.pair j (k+1),Nat.right_le_pair ..,by simpa using hy'⟩

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/FirstFailure.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


theorem one_trial {A : Shape Grid} {z G} (hm : A.Matches z G)
    {s₀} (hr : G.Ready s₀) (hz : ∀ c, G.atHead 0 c ∉ G.U) : ¬ A.Compliant z G := by
  intro hc
  apply G.cannot G.Ready ⟨_,hr⟩
  intro s hs
  obtain ⟨h,h',hh⟩ := G.lower_spec hs
  have hp : 0 < G.lower s := h.lt_of_ne fun he => by
    have hn := hh 0 he.ge hs.1.le
    rw [Rat.cast_zero] at hn
    exact hz _ hn
  obtain ⟨N,ρ,hp'⟩ := hc s hs _ hp le_rfl h'
  have H : A.Turn z G s (G.lower s) N ρ := ⟨hm,hs,hp,le_rfl,h',hp'⟩
  obtain ⟨a,ha⟩ := H.begin_fit
  obtain ⟨b,t,ht,hb,_,hf⟩ := H.dodge ha zero_lt_one
  obtain ⟨c,d,r,hc',hd,hr',hle,he⟩ := H.accept hb ht
  obtain ⟨w,_,_,hw⟩ := H.hit hc' hd
  obtain ⟨h₁,h₂,h₃⟩ := he w hw
  have step := H.finish h₂ h₃ hr' hle (Shape.avoid_next hf h₁)
  exact ⟨_,step,rfl,step.dst⟩

variable (J : Contest)

def Failure (F : Rail p) (a : Head) (e : ℚ) (b : Bool) (x : Path) :=
  x ∈ live J.B J.M p ∧ ∃ (i : Bool) (G : Trial), G.toLine = F.line x ∧ G.start = a.1 ∧
    G.U = F.Window a e ∩ J.S.U i ∧
    ¬ (F.shape a.1 b).Compliant (params p.length a.1 x) G

def Separated (F : Rail p) (L : Set Ambient) (S : Sides) :=
  ∀ y ∈ L, (depth (p.length+1) y = 0 → y ∈ S.U false) ∧
    (depth (p.length+1) y = F.top → y ∈ S.U true)

theorem ready {x} (hx : Through p x) (he : 0 < e)
    {G : Trial} (hl : G.toLine = F.line x) (hk : G.start = a.1)
    {i} (hu : G.U = F.Window a e ∩ J.S.U i) (hs : F.endpoint x a ∈ J.S.U i) :
    G.Ready (F.top,a,1,[]) := by
  have ht : (F.top:ℝ) ∈ Icc (0:ℝ) F.top := ⟨F.positive.le,le_rfl⟩
  refine ⟨F.pos,(congrArg Line.top hl).ge,zero_lt_one,?_,hk.le⟩
  rw [hl,hu]
  exact ⟨F.center_mem hx ht a (Rat.cast_pos.mpr he),hs⟩

theorem first_failure (he : 0 < e) (hl : J.localSet F a e) (hs : Separated F J.L J.S) :
    ∃ x, J.Failure F a e false x := by
  obtain ⟨x,hx⟩ := live_nonempty J.split J.M p
  obtain ⟨G,hg,hk,hu⟩ := J.trial hx.1 hx.2.1 he hl true
  have aux {t} (ht : t ∈ Icc (0:ℝ) F.top) (c) :
      (F.line x).atHead t c ∈ F.Window a e →
      (F.line x).atHead t c ∈ J.L ∧ depth (p.length+1) ((F.line x).atHead t c) = t := by
    have h : (F.line x).atHead t c ∈ layer (F.rep x t).profile := center_proj ..
    exact fun hy => ⟨hl ⟨F.lock_of hx.2.1 (F.chart_layer _ ht h),subset_closure hy⟩,
      F.chart_height _ ht h⟩
  have ht : (F.top:ℝ) ∈ Icc (0:ℝ) F.top := ⟨F.positive.le,le_rfl⟩
  have hy := aux ht a (F.center_mem hx.2.1 ht a (Rat.cast_pos.mpr he))
  have hr := J.ready hx.2.1 he hg hk hu ((hs _ hy.1).2 hy.2)
  refine ⟨x,hx,true,G,hg,hk,hu,one_trial (F.matched hx.2.1 _ _ hg hk.symm) hr ?_⟩
  intro c
  rw [hg,hu]
  rintro ⟨h,h'⟩
  have hz := aux ⟨le_rfl,F.positive.le⟩ c h
  exact Set.disjoint_left.mp J.S.dis ((hs _ hz.1).1 hz.2) h'

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Failure.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


theorem one_column (w : Column) : IsMeagre {z : Grid | z 0 = w} := by
  have h : IsNowhereDense ({w} : Set Column) := by
    rw [IsNowhereDense,isClosed_singleton.closure_eq,Set.eq_empty_iff_forall_notMem]
    intro y hy
    have e := mem_singleton_iff.mp (interior_subset hy)
    subst y
    obtain ⟨k,hk⟩ := prefix_open (mem_interior_iff_mem_nhds.mp hy)
    obtain ⟨v,hv⟩ := exists_ne (w k)
    have he := mem_singleton_iff.mp (hk (Function.update w k v)
      (fun j hj => Function.update_of_ne hj.ne _ _))
    exact hv (by simpa using congrFun he k)
  exact h.isMeagre.preimage_of_isOpenMap (f := fun z : Grid => z 0) (continuous_apply 0) (isOpenMap_eval _)

variable (J : Contest)

def pairSet (F : Rail p) (a : Head) (e : ℚ) (i : Bool) (K : Set Tip) : Family Grid :=
  {t | ∃ x ∈ live J.B J.M p ∩ F.hits a e (J.S.U i), x p.length ∉ K ∧
    t.1 = params p.length a.1 x ∧ t.2.toLine = F.line x ∧ t.2.start = a.1 ∧
    t.2.U = F.Window a e ∩ J.S.U i}

theorem in_zone (hl : J.localSet F a e) (he : 0 < e) (i) {K} (hK : Set.Finite K) :
    J.good F a e i ⊆ zone (J.pairSet F a e i K) := by
  refine region_max (region_open _) fun V hv hn hs hm => ?_
  let Z (c : Tip) := {z : Grid | z 0 = rest (column p c) a.1}
  have hz : IsMeagre (⋃ c ∈ K, Z c) := isMeagre_biUnion hK.countable fun c _ => one_column _
  refine region_large hv hn hs ((hm.union hz).mono ?_)
  rintro _ ⟨⟨x,⟨hx,ha⟩,rfl⟩,h⟩
  by_cases h' : x p.length ∈ K
  · right
    refine mem_iUnion₂.mpr ⟨_,h',?_⟩
    change params p.length a.1 x 0 = _
    funext j
    simp only [params,skip,rest,array,Nat.add_zero,node,headList_succ,show headList x p.length = p from hx.2.1,column]
  obtain ⟨G,hg,hk,hu⟩ := J.trial hx.1 hx.2.1 he hl i
  exact .inl ⟨⟨(_,G),⟨x,⟨hx,ha⟩,h',rfl,hg,hk,hu⟩,rfl⟩,h⟩

theorem child_failure (he : 0 < e) (hl : J.localSet F a e) (ho : J.overlap F a e)
    {K} (hK : Set.Finite K) : ∃ x, x p.length ∉ K ∧ J.Failure F a e true x := by
  by_contra! hn
  let D := fun i => J.pairSet F a e i K
  have plays (i) : (F.shape a.1 true).Plays (D i) := by
    rintro t ⟨x,⟨hx,_⟩,hk,ht,hg,ha,hu⟩
    rw [ht]
    exact ⟨F.matched hx.2.1 _ _ hg ha.symm,
      by_contra fun h => hn x hk ⟨hx,i,t.2,hg,ha,hu,h⟩⟩
  have start (i) : ∀ t ∈ D i, t.2.Ready (F.top,a,1,[]) := by
    rintro t ⟨x,⟨hx,hs⟩,_,_,hg,ha,hu⟩
    exact J.ready hx.2.1 he hg ha hu (hs (mem_ball_self (Rat.cast_pos.mpr he)))
  have dis : Disjoint (zone (D false)) (zone (D true)) := by
    refine Shape.parameters (plays false) (plays true) ?_ _ (start false) (start true)
    rintro t ⟨x,⟨hx,_⟩,_,_,hg,_,hu⟩ v ⟨y,⟨hy,_⟩,_,_,hg',_,hu'⟩ c _
    rw [hg,hg',hu,hu',F.zero_common hx.2.1 hy.2.1]
    exact fun h h' => Set.disjoint_left.mp J.S.dis h.2 h'.2
  obtain ⟨z,hz⟩ := ho
  exact Set.disjoint_left.mp dis (J.in_zone hl he _ hK (hz false))
    (J.in_zone hl he _ hK (hz true))

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Project.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


def flipGrid (z : Grid) : Grid := fun i j => z j i
theorem free_rows {U : Set Grid} {z : Grid} (hu : U ∈ 𝓝 z) (k : ℕ) :
    ∃ N > k, ∀ y : Grid, (∀ i, k ≤ i → i < N → atRow k y i = atRow k z i) → y ∈ U := by
  have hc : Continuous flipGrid := continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
  have hh : flipGrid ⁻¹' U ∈ 𝓝 (flipGrid z) :=
    hc.continuousAt (show U ∈ 𝓝 (flipGrid (flipGrid z)) from hu)
  obtain ⟨n,V,hv,he⟩ := Moving.finitely hh
  refine ⟨n+k+1,by omega,fun y hy => he (flipGrid y) ?_⟩
  intro i hi
  have e : flipGrid y i = flipGrid z i := by
    funext j
    simpa only [flipGrid,atRow,Nat.add_sub_cancel_left] using congrFun (hy (k+i) (by omega) (by omega)) j
  rw [e]
  exact mem_of_mem_nhds (hv _)

def edit (k : ℕ) (z : Grid) (U : Set ℕ) [DecidablePred (· ∈ U)] (w : ℕ → Column) :
    Grid := fun j i => if k+i ∈ U then w (k+i) j else z j i

theorem edited {k i : ℕ} (hi : k ≤ i) (z U) [DecidablePred (· ∈ U)] (w) :
    atRow k (edit k z U w) i = if i ∈ U then w i else atRow k z i := by
  funext j
  simp only [atRow,edit,Nat.add_sub_of_le hi]
  split <;> rfl

theorem projection {S T U : Set Grid} (n : ℕ) (ho : IsOpen U)
    (hs : ∀ y ∈ S ∩ U, skip n y ∈ T) :
    ∀ z ∈ region S ∩ U, skip n z ∈ region T := by
  have h : skip n '' (region S ∩ U) ⊆ region T := by
    refine region_max (skip_open n _ ((region_open _).inter ho)) ?_
    rintro V hv ⟨z,hz⟩ hh hm
    obtain ⟨y,⟨hy,hu⟩,rfl⟩ := hh hz
    refine region_large (S := S) (((region_open S).inter ho).inter (hv.preimage (skip_cont n)))
      ⟨y,⟨hy,hu⟩,hz⟩ (inter_subset_left.trans inter_subset_left)
      ((hm.preimage_of_isOpenMap (skip_cont n) (skip_open n)).mono ?_)
    exact fun x hx => ⟨hs _ ⟨hx.1,hx.2.1.2⟩,hx.2.2⟩
  exact fun _ hz => h (mem_image_of_mem _ hz)

def formal (F : Rail p) (a : Head) (z : Grid) (i : ℕ) :=
  if i < a.1 then val a i else F.endRow i (atRow a.1 z i)

theorem formal_cont (F : Rail p) (a i) : Continuous fun z => formal F a z i :=
  (F.shape a.1 false).continuous_value F.top a i

theorem actual {x} (hx : Through p x) (F : Rail p) (a : Head) (i) :
    (F.endpoint x a).val i = formal F a (params p.length a.1 x) i := by
  rw [endpoint,Line.read,formal]
  split
  · rfl
  next h => rw [F.row hx ⟨F.positive.le,le_rfl⟩,at_params _ (le_of_not_gt h)]; rfl

theorem slot_formal (F : Rail p) (a z i) : formal F a z i ∈ F.slot a i := by
  rw [slot,formal]
  split
  · exact rfl
  exact mem_range_self _

theorem skip_params (n k l : ℕ) (x) (h : k ≤ l) :
    skip (l-k) (params n k x) = params n l x := by
  funext i j
  simp only [skip,params,← Nat.add_assoc,Nat.add_sub_of_le h]

variable (J : Contest)

theorem transfer {c : Head} (hc : a.1 ≤ c.1) {z i} (hg : z ∈ J.good F a e i)
    {d : ℚ} (hd : d ≤ e) (hb : ∀ j < c.1, |val c j - formal F a z j| < (e:ℝ) - d) :
    skip (c.1-a.1) z ∈ J.good F c d i := by
  let U := {y | ∀ j < c.1, |val c j - formal F a y j| < (e:ℝ) - d}
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact (finite_Iio c.1).eventually_all.mpr fun j hj =>
      ((continuous_const.sub (formal_cont F a j)).abs.tendsto _).eventually
        (gt_mem_nhds (hy _ hj))
  refine projection (S := imageAt J.B J.M p a.1 (F.hits a e (J.S.U i)))
    (c.1-a.1) ho ?_ z ⟨hg,hb⟩
  rintro _ ⟨⟨x,⟨hx,hh⟩,rfl⟩,hu⟩
  rw [skip_params _ _ _ _ hc]
  refine ⟨x,⟨hx,fun y hy => hh (mem_ball.mpr ?_)⟩,rfl⟩
  have he : 0 ≤ (e:ℝ) - d := sub_nonneg.mpr (Rat.cast_le.mpr hd)
  have hb' : dist (F.endpoint x c) (F.endpoint x a) ≤ (e:ℝ) - d := by
    refine ambient_dist fun j => ?_
    by_cases h : j < c.1
    · rw [actual hx.2.1 F a,endpoint,Line.read,if_pos h]
      exact (hu _ h).le
    rw [endpoint,endpoint,Line.read,Line.read,if_neg h,if_neg (by omega),sub_self,abs_zero]
    exact he
  rw [mem_ball] at hy
  linarith [dist_triangle y (F.endpoint x c) (F.endpoint x a)]

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Reach.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


def Reach (F : Rail p) (a : Head) (x : Path) (N : ℕ) (δ : ℝ) (b : Head) :=
  N ≤ b.1 ∧ ∀ j, ∃ w, |(F.endpoint x b).val j -
    (if j < N then (F.endpoint x a).val j else F.endRow j w)| < δ

variable {b : Head} {x : Path} {δ : ℝ} {N : ℕ}

theorem Reach.near {r : ℝ} {c : Head} (h : Reach F a x N δ b) (hc : b.1 ≤ c.1)
    (he : dist (F.endpoint x c) (F.endpoint x b) < r) : Reach F a x N (δ+r) c := by
  refine ⟨h.1.trans hc,fun j => ?_⟩
  obtain ⟨w,hw⟩ := h.2 j
  exact ⟨w,(abs_sub_le _ ((F.endpoint x b).val j) _).trans_lt
    (by rw [add_comm δ]; exact add_lt_add ((gap_le _ _ j).trans_lt he) hw)⟩

theorem Reach.old {q} {G : Rail q} {c : Head} (h : Reach F a x N δ b)
    (sub : ∀ i, range (F.endRow i) ⊆ range (G.endRow i))
    (hn : c.1 ≤ N) {d : ℝ} (hd : 0 ≤ d) (he : d+δ < e)
    (hk : ∀ j, ∃ w ∈ G.slot c j, |(F.endpoint x a).val j - w| ≤ d) :
    F.endpoint x b ∈ G.Window c e := by
  have hv : 0 < δ := by obtain ⟨_,hv⟩ := h.2 0; exact (abs_nonneg _).trans_lt hv
  refine ⟨d+δ,by linarith,he,fun j => ?_⟩
  obtain ⟨w,hw⟩ := h.2 j
  split at hw
  next hj =>
    obtain ⟨v,hv,hv'⟩ := hk j
    exact ⟨v,hv,(abs_sub_le _ ((F.endpoint x a).val j) _).trans (by linarith)⟩
  next hj =>
    exact ⟨_,by rw [slot,if_neg (by omega)]; exact sub j (mem_range_self w),by linarith⟩

theorem reach_of (hx : Through p x) (B : Bool) {s : State}
    {u ρ : ℚ} (hu : 0 < u) (ht : u ≤ F.top) (hr : 0 < ρ)
    (hl : a.1 ≤ (front s).1) (hs : (front s).1 < N)
    (hb : N ≤ b.1)
    (h : (F.shape a.1 B).Permitted (params p.length a.1 x) s u N ρ b) :
    Reach (F.advance x B hu ht) (front s) x N ρ b := by
  let G := F.advance x B hu ht
  have t : (u:ℝ) ∈ Icc (0:ℝ) F.top :=
    ⟨Rat.cast_nonneg.mpr hu.le,Rat.cast_le.mpr ht⟩
  have eq (c) : G.endpoint x c = (F.line x).atHead u c := by
    change center (G.rep x G.top) c = center (F.rep x u) c
    rw [show G.top = u from F.advance_top ..,F.advance_rep]
  change Reach G _ _ _ _ _
  refine ⟨hb,fun j => ?_⟩
  by_cases hj : j < N
  · refine ⟨default,?_⟩
    rw [if_pos hj,eq,eq,Line.read,if_pos (hj.trans_le hb),Line.read]
    have hv := h.1 _ hj
    simp only [Shape.value,shape] at hv
    by_cases hk : j < (front s).1
    · rw [if_pos hk]; rwa [if_pos hk] at hv
    rw [if_neg hk,F.row hx t]
    rwa [if_neg hk,at_params _ (by omega)] at hv
  simp only [if_neg hj]
  by_cases hj' : j < b.1
  · obtain ⟨z,hz⟩ := h.2 j (by omega) hj'
    refine ⟨z,?_⟩
    rw [eq,Line.read,if_pos hj',show G.endRow j z = _ from F.advance_row B hu ht hx j z]
    simp only [shape,at_params x (show a.1 ≤ j by omega)] at hz
    exact hz
  refine ⟨atRow b.1 (params (nextWord p x B).length b.1 x) j,?_⟩
  rw [actual (next_through p x B),formal,if_neg hj',sub_self,abs_zero]
  exact Rat.cast_pos.mpr hr

variable (J : Contest)

theorem endpoint_good (hx : x ∈ live J.B J.M p) {i} (h : F.endpoint x a ∈ J.S.U i) :
    ∃ d : ℚ, 0 < d ∧ params p.length a.1 x ∈ J.good F a d i := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp (J.S.op i) _ h
  obtain ⟨d,hd,hd'⟩ := Shape.positive_rat hr
  exact ⟨d,hd,J.generic p F a d i ⟨x,⟨hx,(ball_subset_ball hd'.le).trans hu⟩,rfl⟩⟩

theorem spread (hx : x ∈ live J.B J.M p) {i} (h : F.endpoint x a ∈ J.S.U i) :
    ∃ N > a.1, ∃ δ > (0:ℝ), ∃ d : ℚ, 0 < d ∧
      ∀ c, Reach F a x N δ c → params p.length c.1 x ∈ J.good F c d i := by
  obtain ⟨e,he,hg⟩ := J.endpoint_good hx h
  let z := params p.length a.1 x
  obtain ⟨N,hN,hv⟩ := free_rows (z := z) ((region_open _).mem_nhds hg) a.1
  refine ⟨N,hN,e-(↑(e/2:ℚ):ℝ),sub_pos.mpr (Rat.cast_lt.mpr (half_lt_self he)),
    e/2,half_pos he,fun c hc => ?_⟩
  choose w hw using hc.2
  let y := edit a.1 z (Ico N c.1) w
  have hy : y ∈ J.good F a e i := by
    refine hv y fun j hj hj' => ?_
    unfold y
    rw [edited hj,if_neg
      (fun he => hj'.not_ge he.1)]
  have heq : skip (c.1-a.1) y = params p.length c.1 x := by
    rw [← skip_params p.length a.1 c.1 x (hN.le.trans hc.1)]
    funext j l
    exact if_neg fun he => by have := he.2; have := hc.1; omega
  rw [← heq]
  refine J.transfer (hN.le.trans hc.1) hy (half_lt_self he).le ?_
  intro j hj
  have hh := hw j
  rw [endpoint,Line.read,if_pos hj] at hh
  by_cases hj' : j < N
  · rw [if_pos hj',actual hx.2.1] at hh
    rw [formal] at hh ⊢
    by_cases hja : j < a.1
    · rw [if_pos hja]; rwa [if_pos hja] at hh
    unfold y
    rw [edited (not_lt.mp hja),if_neg (show j ∉ Ico N c.1 from fun h => hj'.not_ge h.1)]
    exact hh
  rw [if_neg hj'] at hh
  unfold y
  rw [formal,if_neg (by omega),edited (by omega),if_pos (show j ∈ Ico N c.1 from ⟨by omega,hj⟩)]
  exact hh

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Escape.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


variable (J : Contest) {q : Word} {G : Rail q} {x : Path}

def escape (F : Rail p) (a : Head) (e : ℚ) (G : Rail q) (x : Path) (i : Bool) (c : Head) :=
  a.1 ≤ c.1 ∧ G.endpoint x c ∈ F.Window a e ∩ J.S.U i ∧
    ∀ N > c.1, ∀ δ > (0:ℝ), ∃ b, Reach G c x N δ b ∧ G.endpoint x b ∉
      closure (layer (G.rep x G.top).profile ∩ (F.Window a e ∩ J.S.U i))

theorem from_failure {B} (h : J.Failure F a e B x) :
    ∃ G : Rail (nextWord p x B), G.top < F.top ∧ G.locked ⊆ F.locked ∧
      (∀ j, range (G.endRow j) ⊆ range (F.endRow j)) ∧
      ∃ i c, J.escape F a e G x i c := by
  obtain ⟨hx,i,T,hl,hk,ho,hn⟩ := h
  unfold Shape.Compliant at hn
  push Not at hn
  obtain ⟨s,hs,u,hu,he,hu',hn⟩ := hn
  have ht : u < F.top := hu'.trans_le (hs.2.1.trans_eq (congrArg Line.top hl))
  let R := F.advance x B hu ht.le
  have eq : R.rep x R.top = T.modelAt u := by
    rw [hl,show R.top = u from F.advance_top ..,F.advance_rep]; rfl
  have eq' (c) : R.endpoint x c = T.atHead u c := congrArg (fun r => center r c) eq
  have len : a.1 ≤ (front s).1 := hk ▸ hs.2.2.2.2
  refine ⟨R,(show R.top = u from F.advance_top ..).trans_lt ht,
    F.lock_mono (extends_next hx.2.1 B) (fun _ hi => F.advance_before B hu ht.le hi),
    F.subrange B hu ht.le hx.2.1,i,front s,len,?_,?_⟩
  · rw [eq',← ho]; exact (T.lower_spec hs).2.2 u he hu'.le
  intro N hN δ hδ
  obtain ⟨ρ,hρ,hρ'⟩ := Shape.positive_rat
    (lt_min hδ (half_pos (Rat.cast_pos.mpr hs.2.2.1 : (0:ℝ) < rad s)))
  by_contra! bad
  refine hn N ρ ⟨hN,hρ,(lt_min_iff.mp hρ').2,fun b hb hp => ?_⟩
  have hv := reach_of hx.2.1 B hu ht.le hρ len hN hb hp
  rw [← eq' b,← eq,ho]
  apply bad b
  refine ⟨hb,fun j => ?_⟩
  obtain ⟨w,hw⟩ := hv.2 j
  exact ⟨w,hw.trans (lt_min_iff.mp hρ').1⟩

theorem opposite {i} {b : Head} (hx : x ∈ live J.B J.M q) (hl : J.localSet F a e)
    (hg : G.locked ⊆ F.locked)
    (hw : G.endpoint x b ∈ F.Window a e)
    (hm : G.endpoint x b ∉ closure (layer (G.rep x G.top).profile ∩ (F.Window a e ∩ J.S.U i)))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ c : Head, b.1 ≤ c.1 ∧ dist (G.endpoint x c) (G.endpoint x b) < δ ∧
      G.endpoint x c ∈ F.Window a e ∩ J.S.U (!i) := by
  let r := G.rep x G.top
  let D := layer r.profile
  let U := F.Window a e ∩ ball (G.endpoint x b) δ ∩ (closure (D ∩ (F.Window a e ∩ J.S.U i)))ᶜ
  have ho : IsOpen U := ((F.window_open _ _).inter isOpen_ball).inter isClosed_closure.isOpen_compl
  have h : Full J.X (D ∩ U) :=
    dense_fiber J.sel (r := r) hx.1 (G.simple _ _) (G.flat _ _) ho
      ⟨G.endpoint x b,center_proj ..,⟨hw,mem_ball_self hd⟩,hm⟩
  have hn : ∃ y ∈ D ∩ U, y ∉ J.S.rem := by
    by_contra! h'
    refine J.few (h.mono fun y hy => ⟨hl ⟨hg ?_,subset_closure hy.2.1.1⟩,h' y hy⟩)
    exact G.lock_of hx.2.1 (G.chart_layer x ⟨G.positive.le,le_rfl⟩ hy.1)
  obtain ⟨y,⟨hy,hu⟩,hf⟩ := hn
  have hy' : y ∈ J.S.U (!i) := J.S.opp hf (fun he =>
    hu.2 (subset_closure ⟨hy,hu.1.1,he⟩))
  obtain ⟨c,hc,hs,hc'⟩ := near_center (r := r) hy (U ∩ J.S.U (!i))
    (ho.inter (J.S.op _)) ⟨hu,hy'⟩ b.1
  exact ⟨c,hc,hs.1.2,hs.1.1,hc'⟩

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Extension.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


structure Place (J : Contest) where
  word : Word
  R : Rail word
  c : Head
  r : ℚ
  pos : 0 < r
  within : J.localSet R c r
  both : J.overlap R c r

variable (J : Contest)

theorem extend {x : Path} {b : Bool} (h : J.Failure F a e b x)
    (hl : J.localSet F a e) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Place J, s.word = nextWord p x b ∧ s.R.top < F.top ∧ a.1 ≤ s.c.1 ∧
      (s.r:ℝ) < ε ∧ closure (s.R.Window s.c s.r) ⊆ F.Window a e ∧
      s.R.locked ⊆ F.locked ∧ ∀ j, range (s.R.endRow j) ⊆ range (F.endRow j) := by
  obtain ⟨G,ht,hg,sub,i,c,hlen,⟨hw,hs⟩,esc⟩ := J.from_failure h
  have hx := live_more h.1 (extends_next h.1.2.1 b) (next_through p x b)
  obtain ⟨N,hN,δ,hd,d,hpos,hreach⟩ := J.spread hx hs
  obtain ⟨l,hl₀,hl',hrow⟩ := hw
  let η := min (δ/2) (((e:ℝ)-l)/2)
  have hη : 0 < η := lt_min (half_pos hd) (half_pos (sub_pos.mpr hl'))
  obtain ⟨v,hv,hv'⟩ := esc N hN η hη
  have h₁ : η ≤ δ/2 := min_le_left .. 
  have h₂ : η ≤ ((e:ℝ)-l)/2 := min_le_right ..
  have hvw := hv.old sub (hlen.trans hN.le) hl₀ (by linarith) hrow
  obtain ⟨w,hw,hww,hw',hs'⟩ := J.opposite hx hl hg hvw hv' (sub_pos.mpr (show η < δ by linarith))
  have reach := hv.near hw hww
  rw [add_sub_cancel] at reach
  have good := hreach w reach
  obtain ⟨d',hd',good'⟩ := J.endpoint_good hx hs'
  have len := hlen.trans (hN.le.trans reach.1)
  obtain ⟨κ,hκ,nest⟩ := F.nest G len sub hw' (fun j hj => by rw [endpoint,Line.read,if_pos hj])
  obtain ⟨r,hr,hr'⟩ := Shape.positive_rat (lt_min (lt_min hε hκ)
    (lt_min (Rat.cast_pos.mpr hpos : (0:ℝ) < d) (Rat.cast_pos.mpr hd' : (0:ℝ) < d')))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr'
  have sub' := nest r (Rat.cast_pos.mpr hr) (lt_min_iff.mp h₃).2
  have both : J.overlap G w r := by
    refine ⟨params (nextWord p x b).length w.1 x,fun j => ?_⟩
    rcases show j = i ∨ j = (!i) by cases j <;> cases i <;> decide with rfl|rfl
    · exact J.narrow (Rat.cast_le.mp (lt_min_iff.mp h₄).1.le) _ good
    exact J.narrow (Rat.cast_le.mp (lt_min_iff.mp h₄).2.le) _ good'
  have within : J.localSet G w r := fun y hy => hl ⟨hg hy.1,subset_closure (sub' hy.2)⟩
  exact ⟨⟨_,G,w,r,hr,within,both⟩,rfl,ht,len,(lt_min_iff.mp h₃).1,sub',hg,sub⟩

theorem root (he : 0 < e) (hl : J.localSet F a e) (hs : Separated F J.L J.S) :
    Nonempty (Place J) := by
  obtain ⟨_,h⟩ := J.first_failure he hl hs
  obtain ⟨s,_⟩ := J.extend h hl zero_lt_one
  exact ⟨s⟩

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/TwoHeads.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
variable {p : Word} {F : Rail p} {a : Head} {e : ℚ}


theorem heads_apart {k : ℕ} {a b : Head} {r t : ℝ} (ht : 4*r < t) (hr : 0 < r)
    (hv : ∀ i < k, val b i = val a i + (i+1 : ℝ)*t)
    {x y : Ambient} (hx : ∀ i < k, |x.val i - val a i| ≤ r)
    (hy : ∀ i < k, |y.val i - val b i| ≤ r)
    (l : Form) (hl : lastRow l < k) : linear l x ≠ linear l y := by
  have h (i) (hi : i < k) : 0 < y.val i - x.val i ∧
      (i+1:ℝ)*t - 2*r ≤ y.val i - x.val i ∧
      y.val i - x.val i ≤ (i+1:ℝ)*t + 2*r := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hx i hi)
    obtain ⟨hc,hd⟩ := abs_le.mp (hy i hi)
    rw [hv _ hi] at hc hd
    have : 0 ≤ (i:ℝ)*t := mul_nonneg (Nat.cast_nonneg i) (by linarith)
    constructor
    · linarith
    constructor <;> linarith
  rcases l with ⟨i,_|⟨j,b⟩⟩
  · exact (sub_pos.mp (h i ((le_max_left ..).trans_lt hl)).1).ne
  obtain ⟨hi,hj⟩ := max_lt_iff.mp (show max i j < k from hl)
  have ha := h i hi
  have hb := h j hj
  simp only [linear]
  by_cases e : i = j
  · simp only [e,if_true]; exact (sub_pos.mp hb.1).ne
  rw [if_neg e,if_neg e]
  intro he
  cases b
  · simp only [Bool.false_eq_true,if_false] at he
    have hh (u v : ℕ) (hu : u < v) : (u+1:ℝ)*t ≤ v*t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by linarith)
    rcases lt_or_gt_of_ne e with g|g
    · linarith [hh i j g]
    · linarith [hh j i g]
  simp only [if_true] at he
  linarith

theorem two_heads (w : ℕ → ℝ) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (b : Bool → Head) (r : ℚ), 0 < r ∧ (r:ℝ) < ε ∧ (∀ j, (b j).1 = k ∧
      ∀ i < k, |val (b j) i - w i| < ε) ∧
      ∀ x y, SafeHead x (b false) r → SafeHead y (b true) r →
        ∀ l, lastRow l < k → linear l x ≠ linear l y := by
  obtain ⟨t,ht,ht'⟩ := Shape.positive_rat (show 0 < ε/2 / (k+1:ℝ) by positivity)
  have ht'' := (lt_div_iff₀ (show (0:ℝ) < k+1 by positivity)).mp ht'
  have hpos : (0:ℝ) < t := Rat.cast_pos.mpr ht
  obtain ⟨r,hr,hr'⟩ := Shape.positive_rat (lt_min he (show 0 < (t:ℝ)/4 by linarith))
  choose a ha using fun i => rat_close (w i) (half_pos he)
  let c (i : ℕ) := a i + (i+1:ℚ)*t
  have hc (i) (hi : i < k) :
      val (head k c) i = val (head k a) i + (i+1:ℝ)*t := by simp [val_head hi,c]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr'
  refine ⟨fun j => if j then head k c else head k a,r,hr,h₁,?_,
    fun _ _ hx hy => heads_apart (by linarith : 4*(r:ℝ) < t) (Rat.cast_pos.mpr hr) hc hx hy⟩
  rintro (_|_)
  · refine ⟨rfl,fun i hi => ?_⟩
    change |val (head k a) i - _| < _
    rw [val_head hi]
    exact (ha i).trans (half_lt_self he)
  refine ⟨rfl,fun i hi => ?_⟩
  change |val (head k c) i - _| < _
  rw [hc _ hi,val_head hi]
  have hh : (i+1:ℝ)*t ≤ (k+1:ℝ)*t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hi.le 1) hpos.le
  have hh' : 0 ≤ (i+1:ℝ)*t := by positivity
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp (ha i)]

theorem safe_head {y} (h : y ∈ closure (F.Window a e)) : SafeHead y a e := by
  intro i hi
  obtain ⟨v,hv,hv'⟩ := F.close_bound h i
  rw [slot,if_pos hi,mem_singleton_iff] at hv
  rwa [hv] at hv'

end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Chambers.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
namespace Place
variable {J : Contest}


variable (s : Place J)
def W := closure (s.R.Window s.c s.r)

def body := {y ∈ s.R.blockSet s.c s.r | ∀ i, proj y (symbol i) ∈ range (s.R.endRow i)}

def cell := {x : Outcome | x.1 ∈ s.body ∧ x.2 = (model x.1).path}

theorem closed : IsClosed s.body := by
  refine (s.R.block_closed _ _).inter ?_
  change IsClosed {y : Ambient | ∀ i, proj y (symbol i) ∈ range (s.R.endRow i)}
  simp only [setOf_forall]
  exact isClosed_iInter fun i => (isCompact_range (s.R.end_cont i)).isClosed.preimage
    ((continuous_eval_const _).comp proj_cont)

theorem positive : (0:ℝ) < s.r := Rat.cast_pos.mpr s.pos

theorem each (i) : (s.body ∩ J.S.U i).Nonempty := by
  obtain ⟨z,hz⟩ := s.both
  obtain ⟨_,_,x,⟨hx,hf⟩,_⟩ := mem_closure_iff.mp (region_closure _ (hz i)) univ isOpen_univ trivial
  have ht : (s.R.top:ℝ) ∈ Icc (0:ℝ) s.R.top := ⟨s.R.positive.le,le_rfl⟩
  have hp : proj (s.R.endpoint x s.c) = (s.R.rep x s.R.top).profile := center_proj ..
  refine ⟨s.R.endpoint x s.c,⟨⟨s.R.lock_of hx.2.1 (s.R.chart_layer x ht hp),
    subset_closure (s.R.center_mem hx.2.1 ht _ s.positive)⟩,?_⟩,
    hf (mem_ball_self s.positive)⟩
  intro j
  rw [hp]
  exact s.R.permitted_row hx.2.1 ht j

theorem nonempty : s.body.Nonempty := (s.each false).mono inter_subset_left

theorem path {y} (h : y ∈ s.body) : Through s.word (model y).path := by
  unfold Through
  cases e : s.word.length with
  | zero => exact (headList_zero _).trans (List.length_eq_zero_iff.mp e).symm
  | succ n =>
    have eq := (s.R.of_lock h.1.1 (show n < s.word.length by omega)).1
    rw [← e,List.take_length] at eq
    exact eq

theorem coord {y} (h : y ∈ s.body) {i} (hi : i < s.word.length) :
    Rational (depth (i+1) y) :=
  ⟨_,((depth_model i y).trans (s.R.of_lock h.1.1 hi).2).symm⟩

theorem inner {t : Place J} (hw : t.W ⊆ s.R.Window s.c s.r) (hl : t.R.locked ⊆ s.R.locked)
    (hs : ∀ j, range (t.R.endRow j) ⊆ range (s.R.endRow j)) :
    t.body ⊆ s.body :=
  fun _ h => ⟨⟨hl h.1.1,subset_closure (hw h.1.2)⟩,fun i => hs i (h.2 i)⟩

theorem oscillation (i) {z w} (hz : z ∈ s.R.slot s.c i) (hw : w ∈ s.R.slot s.c i) :
    |z-w| ≤ 4 * (3/4:ℝ)^s.word.length := by
  rw [slot] at hz hw
  split at hz
  next he =>
    rw [if_pos he] at hw
    rw [mem_singleton_iff.mp hz,mem_singleton_iff.mp hw,sub_self,abs_zero]
    positivity
  rename_i he
  rw [if_neg he] at hw
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := hw
  let t := prefixTape s.word i
  let a := partialSum C (s.R.weights 0) t s.word.length
  have h (q) : |s.R.endRow i q - a| ≤ 2 * (3/4:ℝ)^s.word.length := by
    dsimp only [endRow,value,a,t]
    rw [add_sub_cancel_left,mul_left_comm,abs_mul,abs_of_pos s.R.positive]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (slope _ _)
    exact_mod_cast (s.R.least 0).trans s.R.bound
  linarith [abs_sub_le (s.R.endRow i v) a (s.R.endRow i u),abs_sub_comm a (s.R.endRow i u),h v,h u]

theorem diameter {x y} (hx : x ∈ s.body) (hy : y ∈ s.body) :
    dist x y ≤ 2 * (s.r:ℝ) + 4 * (3/4:ℝ)^s.word.length := by
  refine ambient_dist fun i => ?_
  obtain ⟨v,hv,hv'⟩ := s.R.close_bound hx.1.2 i
  obtain ⟨u,hu,hu'⟩ := s.R.close_bound hy.1.2 i
  linarith [s.oscillation i hv hu,abs_sub_le (x.val i) v (y.val i),abs_sub_le v u (y.val i),
    abs_sub_comm u (y.val i)]

end Place
end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Pinning.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
namespace Place
variable {J : Contest}


variable (s : Place J)

theorem pin :
    ∃ N > s.c.1, ∀ d : Bits, ∃ z, (∀ i, z ∈ J.good s.R s.c s.r i) ∧
      ∀ j ≥ N, ∀ v ∈ range (s.R.endRow j),
        if signs j d then v ≤ formal s.R s.c z j else formal s.R s.c z j ≤ v := by
  obtain ⟨u,hu⟩ := s.both
  have hn : (⋂ i, J.good s.R s.c s.r i) ∈ 𝓝 u :=
    (isOpen_iInter_of_finite (fun _ => region_open _)).mem_nhds (mem_iInter.mpr hu)
  obtain ⟨N,hN,h⟩ := free_rows hn s.c.1
  refine ⟨N,hN,fun d => ?_⟩
  have ex (j) : ∃ w, ∀ v ∈ range (s.R.endRow j),
      if signs j d then v ≤ s.R.endRow j w else s.R.endRow j w ≤ v := by
    have hc := isCompact_range (s.R.end_cont j)
    have he := range_nonempty (s.R.endRow j)
    by_cases h : signs j d = true <;> simp [h]
    · obtain ⟨w,hw⟩ := hc.sSup_mem he
      exact ⟨w,fun v => (le_csSup hc.bddAbove (mem_range_self v)).trans hw.ge⟩
    · obtain ⟨w,hw⟩ := hc.sInf_mem he
      exact ⟨w,fun v => hw.le.trans (csInf_le hc.bddBelow (mem_range_self v))⟩
  choose w hw using ex
  let z := edit s.c.1 u (Ici N) w
  refine ⟨z,mem_iInter.mp (h z ?_),?_⟩
  · intro j hj hj'
    unfold z
    rw [edited hj,if_neg (show j ∉ Ici N from not_le.mpr hj')]
  intro j hj v hv
  unfold z
  rw [formal,if_neg (show ¬ j < s.c.1 by omega),edited (by omega),if_pos (show j ∈ Ici N from hj)]
  exact hw j v hv

theorem rehead {z} (hg : ∀ i, z ∈ J.good s.R s.c s.r i)
    {c : Head} (hc : s.c.1 ≤ c.1) {r : ℚ} (hr : 0 < r)
    (he : (r:ℝ) < (s.r:ℝ)/4)
    (hh : ∀ j < c.1, |val c j - formal s.R s.c z j| < (s.r:ℝ)/2) :
    J.overlap s.R c r ∧ closure (s.R.Window c r) ⊆ s.R.Window s.c s.r := by
  have hp := s.positive
  constructor
  · refine ⟨skip (c.1-s.c.1) z,fun i => J.transfer hc (hg i)
      (Rat.cast_le.mp (by linarith : (r:ℝ) ≤ s.r)) fun j hj => ?_⟩
    linarith [hh j hj]
  intro y hy
  refine ⟨(s.r:ℝ)/2+r,add_nonneg (half_pos hp).le (Rat.cast_nonneg.mpr hr.le),by linarith,fun j => ?_⟩
  by_cases hj : j < c.1
  · exact ⟨_,slot_formal s.R s.c z j,
      (abs_sub_le _ (val c j) _).trans (by linarith [hh j hj,safe_head hy j hj])⟩
  obtain ⟨v,hv,hv'⟩ := s.R.close_bound hy j
  rw [slot,if_neg hj] at hv
  rw [slot,if_neg (by omega)]
  exact ⟨v,hv,by linarith⟩

theorem split :
    ∃ N, ∀ n m (a : Label m), ∃ t : Bool → Place J,
      (∀ b, (t b).word = s.word ∧ (t b).body ⊆ s.body ∧
        ∀ x ∈ (t b).body, ∀ j, N ≤ j → block j < m →
          if signs j (pad a) then 0 < residualPart x j else residualPart x j < 0) ∧
      ForkOK n (t false).cell (t true).cell := by
  obtain ⟨N,hN,hp⟩ := s.pin
  refine ⟨N,fun n m a => ?_⟩
  obtain ⟨z,hz,ext⟩ := hp (pad a)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (large_block.eventually (eventually_ge_atTop m))
  obtain ⟨L,hL⟩ := ((finite_tests n).image lastRow).bddAbove
  let k := N+K+L+1
  let f := formal s.R s.c z
  let w (i) := f i + if signs i (pad a) then (s.r:ℝ)/4 else -(s.r:ℝ)/4
  have h := s.positive
  obtain ⟨c,r,hr,hr',hc,ha⟩ := two_heads w k (show 0 < (s.r:ℝ)/16 by linarith)
  have sub (b) : J.overlap s.R (c b) r ∧ closure (s.R.Window (c b) r) ⊆ s.R.Window s.c s.r := by
    refine s.rehead hz (by rw [(hc b).1]; unfold k; omega) hr (by linarith) ?_
    intro j hj
    rw [(hc b).1] at hj
    have he := abs_lt.mp ((hc b).2 j hj)
    unfold w f at he
    split at he <;> rw [abs_lt] <;> constructor <;> linarith
  let t (b) : Place J := ⟨s.word,s.R,c b,r,hr,fun _ hx =>
    s.within ⟨hx.1,subset_closure ((sub b).2 hx.2)⟩,(sub b).1⟩
  refine ⟨t,fun b => ⟨rfl,s.inner (t := t b) (sub b).2 (Subset.refl _) (fun _ => Subset.refl _),
    ?_⟩,?_⟩
  · intro x hx j hj h'
    have hj' : j < k := by
      by_contra! he
      exact h'.not_ge (hK j (by unfold k at he; omega))
    have he := abs_le.mp (safe_head (a := c b) (e := r) (F := s.R)
      hx.1.2 j (hj'.trans_eq (hc b).1.symm))
    have hv := abs_lt.mp ((hc b).2 j hj')
    have hq := ext j hj _ (hx.2 j)
    change (if signs j (pad a) then 0 < x.val j - proj x (symbol j)
      else x.val j - proj x (symbol j) < 0)
    unfold w f at hv
    split <;> rename_i ht <;> simp [ht] at hq hv <;> linarith
  intro x hx y hy l hl
  have hh : lastRow l ≤ L := hL (mem_image_of_mem _ hl)
  exact ha x.1 y.1 (safe_head (F := s.R) hx.1.1.2) (safe_head (F := s.R) hy.1.1.2)
    l (by unfold k; omega)

end Place
end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Descendants.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
namespace Place
variable {J : Contest}


variable (s : Place J)

theorem more {K : Set Tip} (hk : K.Finite) {ε : ℝ} (he : 0 < ε) :
    ∃ c ∉ K, ∃ t : Place J, t.body ⊆ s.body ∧ s.word.length < t.word.length ∧
      (t.r:ℝ) < ε ∧ ∀ y ∈ t.body, (model y).path s.word.length = c := by
  obtain ⟨x,hx,h⟩ := J.child_failure s.pos s.within s.both hk
  obtain ⟨t,eq,_,_,ht,hw,hl,hs⟩ := J.extend h s.within he
  have hi : s.word.length < t.word.length := by simp [eq]
  have he' : Through t.word x := by rw [eq]; exact next_through ..
  exact ⟨_,hx,t,s.inner hw hl hs,hi,ht,fun y hy =>
    ((t.path hy).get hi).trans (he'.get hi).symm⟩

theorem long (n : ℕ) : ∃ t : Place J, t.body ⊆ s.body ∧ n ≤ t.word.length := by
  induction n with
  | zero => exact ⟨s,Subset.refl _,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,h,h'⟩ := ih
    obtain ⟨_,_,v,hv,hi,_⟩ := t.more finite_empty zero_lt_one
    exact ⟨v,hv.trans h,h'.trans_lt hi⟩

def Small (n : ℕ) (t : Place J) :=
  n < t.word.length ∧ ∀ x ∈ t.body, ∀ y ∈ t.body, dist x y ≤ mesh n

theorem descendant (n : ℕ) {K : Set Tip} (hk : K.Finite) :
    ∃ c ∉ K, ∃ t : Place J, t.body ⊆ s.body ∧ Small n t ∧
      ∀ y ∈ t.body, (model y).path s.word.length = c := by
  have hd := mesh_pos n
  obtain ⟨c,hc,v,hv,_,_,hc'⟩ := s.more hk zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num)
      (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < mesh n/8)))
  obtain ⟨w,hw,hw'⟩ := v.long (N+n)
  obtain ⟨_,_,t,ht,hlt,hr,_⟩ := w.more finite_empty (by positivity : 0 < mesh n/4)
  refine ⟨_,hc,t,(ht.trans hw).trans hv,⟨by omega,fun x hx y hy => ?_⟩,
    fun y hy => hc' y (hw (ht hy))⟩
  exact (t.diameter hx hy).trans (by linarith [hN t.word.length (by omega)])

theorem fork :
    ∃ N, ∀ n m (a : Label m), ∃ t : Bool → Place J,
      (∀ b, (t b).body ⊆ s.body ∧ Small n (t b) ∧ ChildOK n N m a (t b).cell) ∧
      ForkOK n (t false).cell (t true).cell ∧
      ∀ x ∈ (t false).cell, ∀ y ∈ (t true).cell, x.2 ≠ y.2 := by
  obtain ⟨N,split⟩ := s.split
  refine ⟨N,fun n m a => ?_⟩
  obtain ⟨u,hg,hf⟩ := split n m a
  obtain ⟨c,_,v,hv,hv',hx⟩ := (u false).descendant n finite_empty
  obtain ⟨d,hd,w,hw,hw',hy⟩ := (u true).descendant n (finite_singleton c)
  let t (b : Bool) := if b then w else v
  have eh (b) : (t b).body ⊆ (u b).body ∧ Small n (t b) := by
    cases b
    · exact ⟨hv,hv'⟩
    exact ⟨hw,hw'⟩
  refine ⟨t,fun b => ⟨(eh b).1.trans (hg b).2.1,(eh b).2,?_,?_⟩,?_,?_⟩
  · exact fun _ h => (hg b).2.2 _ ((eh b).1 h.1)
  · intro x h y h'
    refine ⟨(eh b).2.2 _ h.1 _ h'.1,?_⟩
    rw [h.2,h'.2]
    exact (((t b).path h.1).get (eh b).2.1).trans (((t b).path h'.1).get (eh b).2.1).symm
  · exact fun x h y h' => hf x ⟨hv h.1,h.2⟩ y ⟨hw h'.1,h'.2⟩
  intro x h y h' he
  have hh := hx _ h.1
  have hh' := hy _ h'.1
  rw [(hg false).1,← h.2,he,h'.2] at hh
  rw [(hg true).1] at hh'
  exact hd (hh'.symm.trans hh)

end Place
end Contest

end Construction
end Paper73
end
end

-- Adapted from Paper73/Separation.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73

namespace Construction
open TopologicalSpace

open Table Table.Phase

open Rows

open Tails Descent Rail

namespace Contest
namespace Place
variable {J : Contest}


theorem limit (v : ℕ → Place J)
    (step : ∀ n, (v (n+1)).body ⊆ (v n).body ∧ Small n (v (n+1))) :
    ∃ x : Outcome, x.1 ∈ J.L ∩ J.S.rem ∧ Admissible x.1 ∧ Exposed x.1 x.2 ∧
      ∀ n, x ∈ (v n).cell := by
  obtain ⟨y,hy⟩ := Fixed.nested (D := fun n => (v n).body)
    (fun n => (v n).closed) (fun n => (v n).nonempty)
    (antitone_nat_of_succ_le (fun n => (step n).1)) (fun n => (step n).2.2)
  refine ⟨(y,(model y).path),⟨(v 0).within (hy 0).1,?_⟩,?_,⟨model y,rfl,rfl⟩,
    fun n => ⟨hy n,rfl⟩⟩
  · have h (i) : y ∈ closure (J.S.U i) := by
      rw [Metric.mem_closure_iff]
      intro ε he
      obtain ⟨n,hn⟩ := (mesh_zero.eventually (gt_mem_nhds he)).exists
      obtain ⟨z,hz,hz'⟩ := (v (n+1)).each i
      exact ⟨_,hz',((step n).2.2 _ (hy _) _ hz).trans_lt hn⟩
    have hf : y ∉ J.S.U false := by
      intro he
      obtain ⟨_,h₁,h₂⟩ := mem_closure_iff.mp (h true) _ (J.S.op false) he
      exact Set.disjoint_left.mp J.S.dis h₁ h₂
    exact J.S.outer (h false) hf
  intro i _ h
  cases i with
  | zero => exact (h ⟨1,by simp [depth]⟩).elim
  | succ i => exact (h ((v (i+1)).coord (hy _) (step i).2.1)).elim

theorem harvest (s : Place J) : Full J.X (J.L ∩ J.S.rem) := by
  choose N good using fun t : Place J => t.fork
  choose step hs using good
  let T : Tree J.B (J.L ∩ J.S.rem) (Place J) := {
    root := s
    start := N
    step := fun n t => step t n
    cell := cell
    small := fun n t m a b => ((hs t n m a).1 b).2.2
    apart := fun n t m a => (hs t n m a).2.1
    mode := .inl (fun n t m a => (hs t n m a).2.2)
    limit := by
      intro v _ hv
      refine limit v fun n => ?_
      obtain ⟨m,a,b,h⟩ := hv n
      rw [h]
      exact ⟨((hs _ n m a).1 b).1,((hs _ n m a).1 b).2.1⟩
  }
  exact T.harvest J.sel
end Place
end Contest

/-- The closed separator theorem, local to an arbitrary rational initial segment. -/
theorem separate {B X} (sp : Split B) (sel : Selected B X)
    {p} (F : Rail p) (a : Head) {e : ℚ} (he : 0 < e)
    (S : Sides) (hs : Contest.Separated F (F.blockSet a e) S) :
    Full X (F.blockSet a e ∩ S.rem) := by
  by_contra few
  obtain ⟨M,hm⟩ := Contest.choose_mask S B
  let J : Contest := ⟨B,X,sp,sel,S,_,F.block_closed a e,few,M,hm⟩
  obtain ⟨s⟩ := J.root he (a := a) (F := F) (Subset.refl _) hs
  exact few s.harvest


end Construction
end Paper73
end
end

-- Adapted from Paper73/Lower.lean
section
open Set Filter Topology Cardinal Metric
open scoped Cardinal
noncomputable section
namespace Paper73


/-- Least cardinal of a dense subspace, without a lower cutoff at aleph zero. -/
def density (Y : Type) [TopologicalSpace Y] := sInf {c : Cardinal.{0} | ∃ D : Set Y, Dense D ∧ #D = c}
theorem density_witness (Y : Type) [TopologicalSpace Y] :
    ∃ D : Set Y, Dense D ∧ #D = density Y :=
  csInf_mem (s := {c | ∃ D : Set Y, Dense D ∧ #D = c}) ⟨_,Set.univ,dense_univ,rfl⟩
theorem density_le (Y : Type) [TopologicalSpace Y] : density Y ≤ #Y := by
  obtain ⟨D,_,h⟩ := density_witness Y
  exact h.ge.trans (mk_set_le _)

def DimOne (Y : Type) [TopologicalSpace Y] := CoveringDimLe 1 Y ∧ ¬ CoveringDimLe 0 Y

namespace Construction
open TopologicalSpace

variable {Y : Type} [MetricSpace Y] {g : Y → Ambient}

theorem small_sides (hg : Isometry g) (hz : CoveringDimLe 0 Y)
    {p} (F : Rail p) :
    ∃ S : Sides, Contest.Separated F univ S ∧ ∀ y, g y ∉ S.rem := by
  let T := (F.top:ℝ)
  let f := depth (p.length+1)
  have hf : Continuous f := depth_cont _
  have hT : 0 < T := F.positive
  let V (i : Fin 2) := if i = 0 then {x : Y | f (g x) < 3*T/4} else {x | T/4 < f (g x)}
  have ho (i) : IsOpen (V i) := by
    unfold V
    split
    · exact isOpen_lt (hf.comp hg.continuous) continuous_const
    exact isOpen_lt continuous_const (hf.comp hg.continuous)
  have hc (x) : ∃ i, x ∈ V i := by
    by_cases h : f (g x) < 3*T/4
    · exact ⟨0,h⟩
    exact ⟨1,show T/4 < f (g x) by linarith⟩
  obtain ⟨c,hl,he⟩ := zero_colors hz V ho hc
  obtain ⟨A,ha,hm,hd⟩ := extend_colors hg.isEmbedding.isInducing hl
  let U : Bool → Set Ambient := fun i => if i then
    {x | 3*T/4 < f x} ∪ (A 1 ∩ {x | T/4 < f x})
    else {x | f x < T/4} ∪ (A 0 ∩ {x | f x < 3*T/4})
  have op (i) : IsOpen (U i) := by
    cases i
    · exact (isOpen_lt hf continuous_const).union
        ((ha 0).inter (isOpen_lt hf continuous_const))
    exact (isOpen_lt continuous_const hf).union
      ((ha 1).inter (isOpen_lt continuous_const hf))
  have dis : Disjoint (U false) (U true) := by
    rw [Set.disjoint_left]
    rintro x (h|⟨h,h'⟩) (k|⟨k,k'⟩)
    · exact (show f x < T/4 from h).not_ge ((show T/4 ≤ 3*T/4 by linarith).trans
        (show 3*T/4 < f x from k).le)
    · exact (show f x < T/4 from h).not_ge k'.le
    · exact (show f x < 3*T/4 from h').not_ge k.le
    exact zero_ne_one (hd x _ _ h k)
  refine ⟨⟨U,op,dis⟩,fun x _ => ⟨fun h => .inl ?_,fun h => .inl ?_⟩,?_⟩
  · change f x < T/4; change f x = 0 at h; linarith
  · change 3*T/4 < f x; change f x = T at h; linarith
  intro y hy
  apply hy
  have h₁ := hm y
  have h₂ := he y
  rcases (show c y = 0 ∨ c y = 1 by omega) with h|h
  · rw [h] at h₁ h₂
    exact .inl (.inr ⟨h₁,h₂⟩)
  rw [h] at h₁ h₂
  exact .inr (.inr ⟨h₁,h₂⟩)

theorem lower {B X} (sp : Split B) (sel : Selected B X) {p} (F : Rail p)
    (a : Head) {e : ℚ} (he : 0 < e) (hg : Isometry g)
    (hs : X ∩ F.blockSet a e ⊆ range g) : ¬ CoveringDimLe 0 Y := by
  intro hz
  obtain ⟨S,h,h'⟩ := small_sides hg hz F
  obtain ⟨x,hx,hf,hr⟩ := (separate sp sel F a he S (fun y _ => h y trivial)).ne
  obtain ⟨y,rfl⟩ := hs ⟨hx,hf⟩
  exact h' _ hr


end Construction
end Paper73
end
end
open Set Filter Topology Metric Paper73 Paper73.Construction

namespace Rationalization
noncomputable section

variable {Y : Type} [old : MetricSpace Y]

/-- A continuous function into a subset of the real line with dense
complement can be approximated uniformly by locally constant rational maps. -/
theorem approx_rat (p : Y → ℝ) (hp : Continuous p)
    (miss : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, ∀ x, p x ≠ t)
    {e : ℝ} (he : 0 < e) :
    ∃ f : Y → ℚ, Loc f ∧ ∀ x, |(f x : ℝ) - p x| < e := by
  obtain ⟨r,hr⟩ := exists_surjective_nat ℚ
  choose a ha hna using fun j => miss (r j - e) (r j - e/2) (by linarith)
  choose b hb hnb using fun j => miss (r j + e/2) (r j + e) (by linarith)
  let P (x : Y) (j : ℕ) := p x ∈ Ioo (a j) (b j)
  have hit (x : Y) : ∃ j, P x j := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show p x - e / 2 < p x + e / 2 by linarith)
    obtain ⟨j,rfl⟩ := hr q
    exact ⟨j, (ha j).2.trans (by linarith), lt_trans (by linarith) (hb j).1⟩
  have stable (j) : Loc (fun x => P x j) := by
    intro x
    have low : ∀ᶠ y in 𝓝 x, (a j < p y) ↔ (a j < p x) := by
      rcases (hna j x).lt_or_gt with h|h
      · filter_upwards [hp.continuousAt.eventually (gt_mem_nhds h)] with y hy
        exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr h.le)
      filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact iff_of_true hy h
    have high : ∀ᶠ y in 𝓝 x, (p y < b j) ↔ (p x < b j) := by
      rcases (hnb j x).lt_or_gt with h|h
      · filter_upwards [hp.continuousAt.eventually (gt_mem_nhds h)] with y hy
        exact iff_of_true hy h
      filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr h.le)
    filter_upwards [low, high] with y l h
    exact propext (and_congr l h)
  obtain ⟨k,hk,hf⟩ := first_true P hit stable
  refine ⟨_,hk.comp r, fun x => ?_⟩
  change |(r (k x) : ℝ) - p x| < e
  have h := hf x
  rw [abs_lt]
  constructor <;> linarith [h.1,h.2,(ha (k x)).1,(hb (k x)).2]

/-- It is enough to have a countable family of continuous coordinates
realizing every distance, with each coordinate missing a dense set. -/
theorem rational_metric (p : ℕ → Y → ℝ)
    (bound : ∀ i x y, |p i x - p i y| ≤ dist x y)
    (peak : ∀ x y, x ≠ y → ∃ i, |p i x - p i y| = dist x y)
    (miss : ∀ i, ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, ∀ x, p i x ≠ t) :
    ∃ m : MetricSpace Y, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        old.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
      ∀ x y : Y, ∃ q : ℚ, (q : ℝ) = m.toPseudoMetricSpace.toDist.dist x y := by
  classical
  have cont (i : ℕ) : Continuous (p i) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa [Real.dist_eq] using bound i x y)).continuous
  let t (s : ℕ × ℕ) := mesh (s.1 + s.2)
  have tp (s) : 0 < t s := mesh_pos _
  obtain ⟨f,hf,ha⟩ : ∃ f : (ℕ × ℕ) → Y → ℚ, (∀ s, Loc (f s)) ∧
      ∀ s x, |(f s x : ℝ) - (1 + t s) * p s.1 x| < t s ^ 2 := by
    have aux (s : ℕ × ℕ) : ∃ u : Y → ℚ, Loc u ∧
        ∀ x, |(u x : ℝ) - (1 + t s) * p s.1 x| < t s ^ 2 := by
      apply approx_rat _ (continuous_const.mul (cont s.1)) _ (pow_pos (tp s) _)
      intro a b h
      have e : 0 < 1 + t s := by linarith [tp s]
      obtain ⟨v, hv, he⟩ := miss s.1 _ _ ((div_lt_div_iff_of_pos_right e).mpr h)
      refine ⟨(1 + t s) * v,⟨?_,?_⟩, fun x heq => he x (mul_left_cancel₀ e.ne' heq)⟩
      · rw [mul_comm]; exact (div_lt_iff₀ e).mp hv.1
      · rw [mul_comm]; exact (lt_div_iff₀ e).mp hv.2
    choose u hu hu' using aux
    exact ⟨u,hu,hu'⟩
  let d (s : ℕ × ℕ) (x y : Y) := |(f s x : ℝ) - (f s y : ℝ)|
  have est (s) (x y : Y) :
      abs (d s x y - (1 + t s) * |p s.1 x - p s.1 y|) ≤ 2 * t s ^ 2 := by
    have h : 0 < 1 + t s := by linarith [tp s]
    rw [← abs_of_pos h, ← abs_mul, mul_sub]
    apply le_trans (abs_abs_sub_abs_le _ _)
    have hx := abs_lt.mp (ha s x)
    have hy := abs_lt.mp (ha s y)
    rw [abs_le]; constructor <;> linarith
  have hi (x y : Y) : ∃ s, dist x y ≤ d s x y ∧ (x ≠ y → dist x y < d s x y) := by
    by_cases h : x = y
    · subst y; exact ⟨(0,0),by simp [d]⟩
    obtain ⟨i,hi⟩ := peak x y h
    obtain ⟨N,hN⟩ := eventually_atTop.1 (mesh_zero.eventually
      (gt_mem_nhds (half_pos (dist_pos.mpr h))))
    let s := (i,N)
    have ht : t s < dist x y / 2 := hN _ (by omega : N ≤ i + N)
    have e : |p s.1 x - p s.1 y| = dist x y := hi
    have w := (abs_le.mp (est s x y)).1
    rw [e] at w
    have hr : dist x y < d s x y := by nlinarith [mul_lt_mul_of_pos_left ht (tp s)]
    exact ⟨_,hr.le,fun _ => hr⟩
  have tail (r R : ℝ) (hr : r < R) : ∃ N : ℕ, ∀ s : ℕ × ℕ, N ≤ s.1 + s.2 →
      ∀ x y, dist x y ≤ r → d s x y < R := by
    have hh : Tendsto (fun n => (1 + mesh n) * r + 2 * mesh n ^ 2) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add mesh_zero |>.mul
        (tendsto_const_nhds (x := r))).add ((tendsto_const_nhds (x := (2:ℝ))).mul (mesh_zero.pow 2))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds hr))
    refine ⟨N, fun s hs x y hxy => ?_⟩
    have h : (1 + t s) * r + 2 * t s ^ 2 < R := hN _ hs
    have hb := mul_le_mul_of_nonneg_left ((bound s.1 x y).trans hxy)
      (show 0 ≤ 1 + t s by linarith [tp s])
    linarith [(abs_le.mp (est s x y)).2]
  have max_exists (x y : Y) : ∃ i, ∀ s, d s x y ≤ d i x y := by
    by_cases h : x = y
    · subst y; exact ⟨(0,0),by simp [d]⟩
    obtain ⟨i,_,hr⟩ := hi x y
    obtain ⟨N,hN⟩ := tail _ _ (hr h)
    let F := insert i (Finset.range N ×ˢ Finset.range N)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image F (fun s => d s x y) ⟨i,Finset.mem_insert_self ..⟩
    refine ⟨j,fun s => ?_⟩
    by_cases hs : s ∈ F
    · exact hj s hs
    have huge : N ≤ s.1 + s.2 := by
      by_contra! hl
      exact hs (Finset.mem_insert_of_mem (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩))
    exact (hN s huge x y le_rfl).le.trans (hj i (Finset.mem_insert_self ..))
  choose j hj using max_exists
  let D (x y : Y) := d (j x y) x y
  have dom (x y) : dist x y ≤ D x y := by
    obtain ⟨i,h,_⟩ := hi x y
    exact h.trans (hj x y i)
  have refl (x) : D x x = 0 := by simp [D,d]
  have rev (x y) : D x y ≤ D y x := by
    show d (j x y) x y ≤ _
    rw [show d (j x y) x y = d (j x y) y x from abs_sub_comm _ _]
    exact hj _ _ _
  have tri (x y z) : D x z ≤ D x y + D y z :=
    le_trans (abs_sub_le _ (f (j x z) y : ℝ) _) (add_le_add (hj x y (j x z)) (hj y z (j x z)))
  have topo (S : Set Y) : IsOpen S ↔ ∀ x ∈ S, ∃ e > 0, ∀ y, D x y < e → y ∈ S := by
    constructor
    · intro ho x hx
      obtain ⟨e,he,hw⟩ := Metric.isOpen_iff.mp ho x hx
      exact ⟨e,he,fun y h => hw (mem_ball.mpr ((dist_comm y x).trans_lt ((dom x y).trans_lt h)))⟩
    intro h
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨e,he,hs⟩ := h x hx
    obtain ⟨N,hN⟩ := tail _ _ (half_lt_self he)
    have heq : ∀ᶠ y in 𝓝 x, ∀ s ∈ (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)),
        f s y = f s x :=
      (Finset.finite_toSet _).eventually_all.mpr (fun s _ => hf s x)
    filter_upwards [heq, ball_mem_nhds x (half_pos he)] with y hy hball
    apply hs y
    by_cases H : N ≤ (j x y).1 + (j x y).2
    · exact hN _ H x y ((dist_comm x y).trans_le (mem_ball.mp hball).le)
    have eq := hy (j x y) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
    simpa [D,d,eq] using he
  let M : MetricSpace Y := MetricSpace.ofDistTopology D refl
    (fun x y => le_antisymm (rev x y) (rev y x)) tri topo
    (fun x y h => eq_of_dist_eq_zero (le_antisymm ((dom x y).trans_eq h) dist_nonneg))
  refine ⟨M,rfl,fun x y => ⟨|f (j x y) x - f (j x y) y|,?_⟩⟩
  change (↑|f (j x y) x - f (j x y) y| : ℝ) = D x y
  simp [D,d]
end
end Rationalization

namespace Rationalization

/-- In an ultrametric space one may make the first choice of a ball
subordinate to the cover locally constant. -/
theorem zero_of_ultra (Y : Type) [MetricSpace Y] [IsUltrametricDist Y] :
    CoveringDimLe 0 Y := by
  classical
  apply Refines.zero
  intro I U ho hu
  let B (n : ℕ) (x : Y) := ball x (mesh n)
  have stable (n) : Loc (B n) := by
    intro x
    filter_upwards [ball_mem_nhds x (mesh_pos n)] with y hy
    exact (IsUltrametricDist.ball_eq_of_mem hy).symm
  let fits (b : Set Y) := ∃ i, b ⊆ U i
  have good (x : Y) : ∃ n, fits (B n x) := by
    obtain ⟨i,hi⟩ := hu x
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (ho i) x hi
    obtain ⟨n,hn⟩ := (mesh_zero.eventually (gt_mem_nhds hr)).exists
    exact ⟨n,i,(ball_subset_ball hn.le).trans hsub⟩
  obtain ⟨k,hk,hf⟩ := first_true (fun x n => fits (B n x)) good (fun n => (stable n).comp fits)
  let pick (b : {s : Set Y // fits s}) := Classical.choose b.property
  let chosen (x) : {s : Set Y // fits s} := ⟨B (k x) x,hf x⟩
  refine ⟨pick ∘ chosen,?_,fun x => Classical.choose_spec (chosen x).property (mem_ball_self (mesh_pos _))⟩
  intro x
  exact (hk.index stable x).mono fun _ he => congrArg pick (Subtype.ext he)

universe u

theorem transport (Y : Type) (m : MetricSpace Y)
    (ultra : MetricSpace (ULift.{u} Y))
    (h : @IsUltrametricDist _ ultra.toPseudoMetricSpace.toDist)
    (e : ultra.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced ULift.down m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) :
    CoveringDimLe 0 Y := by
  let z := MetricSpace.induced (ULift.up : Y → ULift.{u} Y) ULift.up_injective ultra
  have zu : @IsUltrametricDist Y z.toPseudoMetricSpace.toDist :=
    ⟨fun x y w => @IsUltrametricDist.dist_triangle_max _ _ h (ULift.up x) (ULift.up y) (ULift.up w)⟩
  have tz : z.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    change TopologicalSpace.induced ULift.up ultra.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = _
    rw [e]
    rw [induced_compose]
    exact @induced_id Y m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply Eq.mp (congrArg (fun ts => @CoveringDimLe 0 Y ts) tz)
  exact @zero_of_ultra Y z zu

end Rationalization

namespace Rationalization
open Paper73 Paper73.Construction

theorem missing_cut {X : Set Ambient} (h : DistinctGaps X) (i : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ x : X, x.val.val i ≠ t := by
  by_contra! H
  obtain ⟨x,hx⟩ := H ((3*a+b)/4) ⟨by linarith,by linarith⟩
  obtain ⟨y,hy⟩ := H ((a+b)/2) ⟨by linarith,by linarith⟩
  obtain ⟨z,hz⟩ := H ((a+3*b)/4) ⟨by linarith,by linarith⟩
  have hxy : x.val ≠ y.val := by
    intro he
    rw [he] at hx
    linarith
  have hyz : y.val ≠ z.val := by
    intro he
    rw [he] at hy
    linarith
  have hxz : x.val ≠ z.val := by
    intro he
    rw [he] at hx
    linarith
  have hs : gap x.val y.val i = gap y.val z.val i := by
    unfold gap
    rw [hx,hy,hz]
    congr 1
    ring
  exact (h.2 _ x.property _ y.property _ y.property _ z.property hxy hyz _ _ hs).2.elim
    (fun e => hxy e.1) (fun e => hxz e.1)

/-- The new metric has rational distances, and the old topology has
positive covering dimension. -/
theorem example_space :
    ∃ (Y : Type) (m : MetricSpace Y),
      (∀ x y, ∃ q : ℚ, (q : ℝ) = m.toPseudoMetricSpace.toDist.dist x y) ∧
        ¬ @CoveringDimLe 0 Y m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  obtain ⟨B,X,sp,sel⟩ := exists_selected
  have no : ¬ CoveringDimLe 0 X := by
    let F : Rail [] := ⟨fun _ => 1,le_rfl,fun _ _ _ => le_rfl,one_pos,fun _ _ => rfl⟩
    exact Paper73.Construction.lower sp sel F (head 0 (fun _ => 0)) (e := 1) one_pos
      (g := fun x : X => x.val) (fun _ _ => rfl) (fun x hx => ⟨⟨x,hx.1⟩,rfl⟩)
  obtain ⟨m,e,rat⟩ := rational_metric (Y := X) (fun i x => x.val.val i)
    (fun i x y => gap_le _ _ _)
    (fun x y ne => (sel.peaks _ x.property _ y.property (fun h => ne (Subtype.ext h))).peak)
    (missing_cut sel.gaps)
  refine ⟨X,m,rat,?_⟩
  rw [e]
  exact no
end Rationalization

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484949.main) := by
  intro h
  obtain ⟨Y,m,rat,hno⟩ := Rationalization.example_space
  obtain ⟨u,hu,he⟩ := h (ULift Y) inferInstance (fun x y => rat x.down y.down)
  exact hno (Rationalization.transport Y m u hu he)

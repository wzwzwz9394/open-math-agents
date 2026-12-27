import OMAReductions.R_erdos_620_R1
import Mathlib

-- Agent: claude-code
-- Model: claude-opus-5-6

-- Credit: this file is a flattened, trimmed adaptation for Lean 4.33.1 of the upper-bound half of
-- Mira Leung's formalization of Erdős Problem 620 (Morris, Sahasrabudhe and Verstraëte's upper
-- bound, arXiv:2607.16118).
-- Source: https://github.com/miraleung/formal-conjectures-proofs
-- at commit 685fd7877cffea5a0bbdba88015276fabf0b84c0, files erdos-620/Erdos620/GraphConst.lean,
-- ProbBase.lean, IndSetCalc.lean, Section5Base.lean, Section5Sparse.lean, UpperAssembly.lean.
-- Author: Mira Leung. Copyright 2026 The Formal Conjectures Authors.
-- Licence: Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes from the source: the modules are joined into one file; comments and the declarations that
-- the end theorem does not use are removed; a few lemma names are replaced by their Lean 4.33.1
-- equivalents; the short bridge `OMA.solution` to the step's statement is added at the end.

namespace Erdos620.Upper
open scoped Classical in
noncomputable def closedOffDiag {V ι : Type*} [DecidableEq V]
    (sets : ι → Finset V) (S : Finset V) : Finset (V × V) :=
  S.offDiag.filter fun p =>
    ∃ α β : ι, ∃ z : V, p.1 ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ p.2 ∈ sets β
theorem mem_closedOffDiag {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {p : V × V} :
    p ∈ closedOffDiag sets S ↔
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        ∃ α β : ι, ∃ z : V, p.1 ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ p.2 ∈ sets β := by
  classical
  simp [closedOffDiag, Finset.mem_offDiag, and_assoc]
theorem closedOffDiag_symm {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y : V}
    (h : (x, y) ∈ closedOffDiag sets S) :
    (y, x) ∈ closedOffDiag sets S := by
  rw [mem_closedOffDiag] at h ⊢
  obtain ⟨hx, hy, hne, α, β, z, h1, h2, h3, h4⟩ := h
  exact ⟨hy, hx, hne.symm, β, α, z, h4, h3, h2, h1⟩
theorem mem_closedOffDiag_of_mem_same {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y : V} {α : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hxα : x ∈ sets α) (hyα : y ∈ sets α) :
    (x, y) ∈ closedOffDiag sets S :=
  mem_closedOffDiag.mpr ⟨hx, hy, hne, α, α, y, hxα, hyα, hyα, hyα⟩
theorem mem_closedOffDiag_of_two_step {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y z : V} {α β : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hxα : x ∈ sets α) (hzα : z ∈ sets α) (hzβ : z ∈ sets β) (hyβ : y ∈ sets β) :
    (x, y) ∈ closedOffDiag sets S :=
  mem_closedOffDiag.mpr ⟨hx, hy, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩
theorem closedOffDiag_mono_sets {V ι₁ ι₂ : Type*} [DecidableEq V]
    {sets₁ : ι₁ → Finset V} {sets₂ : ι₂ → Finset V} {S : Finset V}
    (hdom : ∀ α : ι₁, ∃ β : ι₂, sets₁ α ⊆ sets₂ β) :
    closedOffDiag sets₁ S ⊆ closedOffDiag sets₂ S := by
  intro p hp
  rw [mem_closedOffDiag] at hp ⊢
  obtain ⟨h1, h2, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩ := hp
  obtain ⟨α', hα'⟩ := hdom α
  obtain ⟨β', hβ'⟩ := hdom β
  exact ⟨h1, h2, hne, α', β', z, hα' hxα, hα' hzα, hβ' hzβ, hβ' hyβ⟩
theorem card_closedOffDiag_union_le {V ιA ιB : Type*} [DecidableEq V]
    (setsA : ιA → Finset V) (setsB : ιB → Finset V) (S : Finset V) :
    (closedOffDiag setsA S ∪ closedOffDiag setsB S).card ≤
      (closedOffDiag setsA S).card + (closedOffDiag setsB S).card :=
  Finset.card_union_le _ _
def pullSets {V W ι : Type*} [Fintype V] [DecidableEq W]
    (φ : V → W) (sets : ι → Finset W) (i : ι) : Finset V :=
  Finset.univ.filter fun x : V => φ x ∈ sets i
theorem mem_pullSets {V W ι : Type*} [Fintype V] [DecidableEq W]
    {φ : V → W} {sets : ι → Finset W} {i : ι} {x : V} :
    x ∈ pullSets φ sets i ↔ φ x ∈ sets i := by
  simp [pullSets]
def interGraph {V ι : Type*} [DecidableEq V] (sets : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (sets i ∩ sets j).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem interGraph_adj {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {i j : ι} :
    (interGraph sets).Adj i j ↔ i ≠ j ∧ (sets i ∩ sets j).Nonempty :=
  Iff.rfl
theorem card_closedOffDiag_pullback_le {n N m : ℕ}
    (φ : Fin n → Fin N) (sets : Fin m → Finset (Fin N)) (S : Finset (Fin n)) :
    (closedOffDiag (pullSets φ sets) S).card ≤
      (∑ u : Fin N, (S.filter (fun x => φ x = u)).card *
        ((S.filter (fun x => φ x = u)).card - 1)) +
      ∑ p ∈ closedOffDiag sets Finset.univ,
        (S.filter (fun x => φ x = p.1)).card * (S.filter (fun x => φ x = p.2)).card := by
  classical
  set E := closedOffDiag (pullSets φ sets) S
  have hsplit : E.card =
      (E.filter fun p => φ p.1 = φ p.2).card +
      (E.filter fun p => ¬ φ p.1 = φ p.2).card :=
    (Finset.card_filter_add_card_filter_not (s := E) (p := fun p => φ p.1 = φ p.2)).symm
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · have hsub : E.filter (fun p => φ p.1 = φ p.2) ⊆
        Finset.univ.biUnion fun u : Fin N => (S.filter (fun x => φ x = u)).offDiag := by
      intro p hp
      rw [Finset.mem_filter, mem_closedOffDiag] at hp
      rw [Finset.mem_biUnion]
      refine ⟨φ p.1, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hp.1.1, rfl⟩, ⟨hp.1.2.1, hp.2.symm⟩, hp.1.2.2.1⟩
    calc (E.filter fun p => φ p.1 = φ p.2).card
        ≤ (Finset.univ.biUnion fun u : Fin N =>
            (S.filter (fun x => φ x = u)).offDiag).card := Finset.card_le_card hsub
      _ ≤ ∑ u : Fin N, ((S.filter (fun x => φ x = u)).offDiag).card := Finset.card_biUnion_le
      _ = ∑ u : Fin N, (S.filter (fun x => φ x = u)).card *
            ((S.filter (fun x => φ x = u)).card - 1) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.offDiag_card, Nat.mul_sub_one]
  · have hsub : E.filter (fun p => ¬ φ p.1 = φ p.2) ⊆
        (closedOffDiag sets Finset.univ).biUnion fun q =>
          (S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2)) := by
      intro p hp
      rw [Finset.mem_filter, mem_closedOffDiag] at hp
      obtain ⟨⟨h1, h2, _, α, β, z, hxα, hzα, hzβ, hyβ⟩, hneφ⟩ := hp
      rw [mem_pullSets] at hxα hzα hzβ hyβ
      rw [Finset.mem_biUnion]
      refine ⟨(φ p.1, φ p.2), ?_, ?_⟩
      · exact mem_closedOffDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hneφ, α, β, φ z, hxα, hzα, hzβ, hyβ⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    calc (E.filter fun p => ¬ φ p.1 = φ p.2).card
        ≤ ((closedOffDiag sets Finset.univ).biUnion fun q =>
            (S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ closedOffDiag sets Finset.univ,
            ((S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2))).card :=
          Finset.card_biUnion_le
      _ = ∑ q ∈ closedOffDiag sets Finset.univ,
            (S.filter (fun x => φ x = q.1)).card * (S.filter (fun x => φ x = q.2)).card := by
          refine Finset.sum_congr rfl fun q _ => Finset.card_product _ _
theorem card_closedOffDiag_le {N m : ℕ}
    (sets : Fin m → Finset (Fin N)) (T : Finset (Fin N)) :
    let a : Fin m → ℕ := fun i => (sets i ∩ T).card
    let H := interGraph sets
    open scoped Classical in
    (closedOffDiag sets T).card ≤
      (∑ i : Fin m, a i * (a i - 1)) +
      ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
        a p.1 * a p.2 := by
  classical
  intro a H
  have hsub : closedOffDiag sets T ⊆
      (Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag) ∪
      ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
        fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)) := by
    intro q hq
    rw [mem_closedOffDiag] at hq
    obtain ⟨h1, h2, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩ := hq
    rw [Finset.mem_union]
    by_cases hαβ : α = β
    · left
      subst hαβ
      rw [Finset.mem_biUnion]
      refine ⟨α, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_inter.mpr ⟨hxα, h1⟩, Finset.mem_inter.mpr ⟨hyβ, h2⟩, hne⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨(α, β), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hαβ⟩,
          hαβ, ⟨z, Finset.mem_inter.mpr ⟨hzα, hzβ⟩⟩⟩
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_inter.mpr ⟨hxα, h1⟩, Finset.mem_inter.mpr ⟨hyβ, h2⟩⟩
  calc (closedOffDiag sets T).card
      ≤ ((Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag) ∪
          ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
            fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag).card +
        ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
          fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ i : Fin m, ((sets i ∩ T).offDiag).card) +
        ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
          ((sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ = (∑ i : Fin m, a i * (a i - 1)) +
        ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
          a p.1 * a p.2 := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.offDiag_card, Nat.mul_sub_one]
        · refine Finset.sum_congr rfl fun p _ => Finset.card_product _ _
def colorAt {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) (x : Fin n) : Option (Fin 3) :=
  match α with
  | Sum.inl i => cA i (φA x)
  | Sum.inr i => cB i (φB x)
def vset {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => (colorAt φA φB cA cB α x).isSome
theorem mem_vset_iff {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB α ↔ (colorAt φA φB cA cB α x).isSome := by
  simp [vset]
theorem mem_vset_inl {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {i : Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB (Sum.inl i) ↔ (cA i (φA x)).isSome :=
  mem_vset_iff
theorem mem_vset_inr {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {i : Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB (Sum.inr i) ↔ (cB i (φB x)).isSome :=
  mem_vset_iff
def jAdj {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) (x y : Fin n) : Prop :=
  ∃ a b : Fin 3,
    colorAt φA φB cA cB α x = some a ∧
    colorAt φA φB cA cB α y = some b ∧
    a ≠ b
theorem jAdj_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    jAdj φA φB cA cB α y x := by
  obtain ⟨a, b, ha, hb, hne⟩ := h
  exact ⟨b, a, hb, ha, hne.symm⟩
theorem jAdj_ne {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    x ≠ y := by
  rintro rfl
  obtain ⟨a, b, ha, hb, hne⟩ := h
  rw [ha] at hb
  exact hne (Option.some.inj hb)
theorem jAdj_mem_vset_left {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    x ∈ vset φA φB cA cB α := by
  obtain ⟨a, _, ha, _, _⟩ := h
  simp [vset, ha]
theorem jAdj_mem_vset_right {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    y ∈ vset φA φB cA cB α :=
  jAdj_mem_vset_left (jAdj_symm h)
def Gstar {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := ∃ α : Fin m ⊕ Fin m, jAdj φA φB cA cB α x y
  symm := ⟨fun _ _ => fun ⟨α, h⟩ => ⟨α, jAdj_symm h⟩⟩
  loopless := ⟨fun _ => fun ⟨_, h⟩ => jAdj_ne h rfl⟩
theorem Gstar_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (Gstar φA φB cA cB).Adj x y ↔ ∃ α : Fin m ⊕ Fin m, jAdj φA φB cA cB α x y :=
  Iff.rfl
def inD1 {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ α β : Fin m ⊕ Fin m, α ≠ β ∧
    x ∈ vset φA φB cA cB α ∧ y ∈ vset φA φB cA cB α ∧
    x ∈ vset φA φB cA cB β ∧ y ∈ vset φA φB cA cB β
theorem inD1_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : inD1 φA φB cA cB x y) :
    inD1 φA φB cA cB y x := by
  obtain ⟨α, β, hne, hxα, hyα, hxβ, hyβ⟩ := h
  exact ⟨α, β, hne, hyα, hxα, hyβ, hxβ⟩
def Gprime {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := (Gstar φA φB cA cB).Adj x y ∧ ¬ inD1 φA φB cA cB x y
  symm := ⟨fun _ _ h => ⟨(Gstar φA φB cA cB).symm.symm _ _ h.1, fun hd => h.2 (inD1_symm hd)⟩⟩
  loopless := ⟨fun _ h => (Gstar φA φB cA cB).loopless.irrefl _ h.1⟩
theorem Gprime_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (Gprime φA φB cA cB).Adj x y ↔
      (Gstar φA φB cA cB).Adj x y ∧ ¬ inD1 φA φB cA cB x y :=
  Iff.rfl
theorem unique_idx_of_Gprime_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    ∃! α : Fin m ⊕ Fin m,
      x ∈ vset φA φB cA cB α ∧ y ∈ vset φA φB cA cB α := by
  obtain ⟨⟨α, hα⟩, hnotD1⟩ := h
  refine ⟨α, ⟨jAdj_mem_vset_left hα, jAdj_mem_vset_right hα⟩, ?_⟩
  intro β ⟨hxβ, hyβ⟩
  by_contra hne
  exact hnotD1 ⟨β, α, hne, hxβ, hyβ, jAdj_mem_vset_left hα, jAdj_mem_vset_right hα⟩
noncomputable def edgeIdx {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) : Fin m ⊕ Fin m :=
  (unique_idx_of_Gprime_adj h).choose
theorem edgeIdx_mem_vset {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    x ∈ vset φA φB cA cB (edgeIdx h) ∧ y ∈ vset φA φB cA cB (edgeIdx h) :=
  (unique_idx_of_Gprime_adj h).choose_spec.1
theorem edgeIdx_eq_of_mem {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) {β : Fin m ⊕ Fin m}
    (hx : x ∈ vset φA φB cA cB β) (hy : y ∈ vset φA φB cA cB β) :
    edgeIdx h = β :=
  ((unique_idx_of_Gprime_adj h).choose_spec.2 β ⟨hx, hy⟩).symm
theorem edgeIdx_jAdj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    jAdj φA φB cA cB (edgeIdx h) x y := by
  obtain ⟨α, hα⟩ := h.1
  have hEq : edgeIdx h = α :=
    edgeIdx_eq_of_mem h (jAdj_mem_vset_left hα) (jAdj_mem_vset_right hα)
  rwa [hEq]
def isAEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ j : Fin m, x ∈ vset φA φB cA cB (Sum.inl j) ∧ y ∈ vset φA φB cA cB (Sum.inl j)
def isBEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ l : Fin m, x ∈ vset φA φB cA cB (Sum.inr l) ∧ y ∈ vset φA φB cA cB (Sum.inr l)
theorem isAEdge_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : isAEdge φA φB cA cB x y) :
    isAEdge φA φB cA cB y x :=
  let ⟨j, hx, hy⟩ := h; ⟨j, hy, hx⟩
theorem isAEdge_iff_edgeIdx_isLeft {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isAEdge φA φB cA cB x y ↔ (edgeIdx h).isLeft := by
  constructor
  · rintro ⟨j, hx, hy⟩
    rw [edgeIdx_eq_of_mem h hx hy]
    rfl
  · intro hl
    cases hα : edgeIdx h with
    | inl j =>
      have hm := edgeIdx_mem_vset h
      rw [hα] at hm
      exact ⟨j, hm⟩
    | inr l =>
      rw [hα] at hl
      simp at hl
theorem isBEdge_iff_edgeIdx_isRight {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isBEdge φA φB cA cB x y ↔ (edgeIdx h).isRight := by
  constructor
  · rintro ⟨l, hx, hy⟩
    rw [edgeIdx_eq_of_mem h hx hy]
    rfl
  · intro hr
    cases hα : edgeIdx h with
    | inl j =>
      rw [hα] at hr
      simp at hr
    | inr l =>
      have hm := edgeIdx_mem_vset h
      rw [hα] at hm
      exact ⟨l, hm⟩
theorem isBEdge_iff_not_isAEdge {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isBEdge φA φB cA cB x y ↔ ¬ isAEdge φA φB cA cB x y := by
  rw [isBEdge_iff_edgeIdx_isRight h, isAEdge_iff_edgeIdx_isLeft h]
  cases edgeIdx h <;> simp
def BadTri {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) : Prop :=
  (Gprime φA φB cA cB).IsNClique 3 T ∧ ∀ α : Fin m ⊕ Fin m, ¬ (T ⊆ vset φA φB cA cB α)
open scoped Classical in
noncomputable def chosenEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) : Option (Sym2 (Fin n)) :=
  match T.sort (· ≤ ·) with
  | [a, b, c] =>
    let b1 := decide (isAEdge φA φB cA cB a b)
    let b2 := decide (isAEdge φA φB cA cB a c)
    let b3 := decide (isAEdge φA φB cA cB b c)
    if b2 == b3 then some s(a, b)
    else if b1 == b3 then some s(a, c)
    else some s(b, c)
  | _ => none
theorem sort_eq_triple_of_card_three {n : ℕ} {T : Finset (Fin n)} (hcard : T.card = 3) :
    ∃ a b c : Fin n,
      T.sort (· ≤ ·) = [a, b, c] ∧ a < b ∧ b < c ∧ T = {a, b, c} := by
  have hlen : (T.sort (· ≤ ·)).length = 3 := by
    rw [Finset.length_sort, hcard]
  have hp : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hnd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  match hsort : T.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hsort] at hp hnd
    have hab_le : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc_le : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hab_ne : a ≠ b := (List.pairwise_cons.mp hnd).1 b (by simp)
    have hbc_ne : b ≠ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).1 c (by simp)
    refine ⟨a, b, c, rfl, lt_of_le_of_ne hab_le hab_ne, lt_of_le_of_ne hbc_le hbc_ne, ?_⟩
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
    simp
  | [] => simp [hsort] at hlen
  | [_] => simp [hsort] at hlen
  | [_, _] => simp [hsort] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen
theorem chosenEdge_exists_of_card_three {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) {T : Finset (Fin n)} (hcard : T.card = 3) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ chosenEdge φA φB cA cB T = some s(x, y) := by
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hcard
  have hac : a < c := lt_trans hab hbc
  unfold chosenEdge
  rw [hsort]
  dsimp only
  split_ifs
  · exact ⟨a, by simp [hT], b, by simp [hT], ne_of_lt hab, rfl⟩
  · exact ⟨a, by simp [hT], c, by simp [hT], ne_of_lt hac, rfl⟩
  · exact ⟨b, by simp [hT], c, by simp [hT], ne_of_lt hbc, rfl⟩
theorem chosenEdge_spec {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {T : Finset (Fin n)} {x y : Fin n}
    (hcard : T.card = 3) (hch : chosenEdge φA φB cA cB T = some s(x, y)) :
    x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
      ∃ z ∈ T, z ≠ x ∧ z ≠ y ∧ T = {x, y, z} ∧
        (isAEdge φA φB cA cB x z ↔ isAEdge φA φB cA cB y z) := by
  classical
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hcard
  have hac : a < c := lt_trans hab hbc
  have hab' : a ≠ b := ne_of_lt hab
  have hbc' : b ≠ c := ne_of_lt hbc
  have hac' : a ≠ c := ne_of_lt hac
  unfold chosenEdge at hch
  rw [hsort] at hch
  dsimp only at hch
  split_ifs at hch with h23 h13
  · have hEq : s(a, b) = s(x, y) := Option.some.inj hch
    have hiff : isAEdge φA φB cA cB a c ↔ isAEdge φA φB cA cB b c := by
      have hbeq : decide (isAEdge φA φB cA cB a c) = decide (isAEdge φA φB cA cB b c) :=
        beq_iff_eq.mp h23
      constructor <;> intro h
      · exact of_decide_eq_true (hbeq ▸ decide_eq_true h)
      · exact of_decide_eq_true (hbeq.symm ▸ decide_eq_true h)
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [hT], by simp [hT], hab', c, by simp [hT], hac'.symm, hbc'.symm, hT, hiff⟩
    · refine ⟨by simp [hT], by simp [hT], hab'.symm, c, by simp [hT], hbc'.symm, hac'.symm, ?_,
        hiff.symm⟩
      rw [hT]; ext u; simp; tauto
  · have hEq : s(a, c) = s(x, y) := Option.some.inj hch
    have hiff : isAEdge φA φB cA cB a b ↔ isAEdge φA φB cA cB c b := by
      have hbeq : decide (isAEdge φA φB cA cB a b) = decide (isAEdge φA φB cA cB b c) :=
        beq_iff_eq.mp h13
      constructor <;> intro h
      · exact isAEdge_symm (of_decide_eq_true (hbeq ▸ decide_eq_true h))
      · exact of_decide_eq_true (hbeq.symm ▸ decide_eq_true (isAEdge_symm h))
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hT], by simp [hT], hac', b, by simp [hT], hab'.symm, hbc', ?_, hiff⟩
      rw [hT]; ext u; simp; tauto
    · refine ⟨by simp [hT], by simp [hT], hac'.symm, b, by simp [hT], hbc', hab'.symm, ?_,
        hiff.symm⟩
      rw [hT]; ext u; simp; tauto
  · have hEq : s(b, c) = s(x, y) := Option.some.inj hch
    have h12 : decide (isAEdge φA φB cA cB a b) = decide (isAEdge φA φB cA cB a c) := by
      revert h23 h13
      cases decide (isAEdge φA φB cA cB a b) <;>
      cases decide (isAEdge φA φB cA cB a c) <;>
      cases decide (isAEdge φA φB cA cB b c) <;> simp
    have hiff : isAEdge φA φB cA cB b a ↔ isAEdge φA φB cA cB c a := by
      constructor <;> intro h
      · exact isAEdge_symm (of_decide_eq_true (h12 ▸ decide_eq_true (isAEdge_symm h)))
      · exact isAEdge_symm (of_decide_eq_true (h12.symm ▸ decide_eq_true (isAEdge_symm h)))
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hT], by simp [hT], hbc', a, by simp [hT], hab', hac', ?_, hiff⟩
      rw [hT]; ext u; simp; tauto
    · refine ⟨by simp [hT], by simp [hT], hbc'.symm, a, by simp [hT], hac', hab', ?_, hiff.symm⟩
      rw [hT]; ext u; simp; tauto
def inD2 {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ T : Finset (Fin n), BadTri φA φB cA cB T ∧ chosenEdge φA φB cA cB T = some s(x, y)
theorem inD2_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : inD2 φA φB cA cB x y) :
    inD2 φA φB cA cB y x := by
  obtain ⟨T, hBad, hch⟩ := h
  exact ⟨T, hBad, by simpa [Sym2.eq_swap] using hch⟩
def msvGraph {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := (Gprime φA φB cA cB).Adj x y ∧ ¬ inD2 φA φB cA cB x y
  symm := ⟨fun _ _ h => ⟨(Gprime φA φB cA cB).symm.symm _ _ h.1, fun hd => h.2 (inD2_symm hd)⟩⟩
  loopless := ⟨fun _ h => (Gprime φA φB cA cB).loopless.irrefl _ h.1⟩
theorem msvGraph_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (msvGraph φA φB cA cB).Adj x y ↔
      (Gprime φA φB cA cB).Adj x y ∧ ¬ inD2 φA φB cA cB x y :=
  Iff.rfl
theorem msvGraph_cliqueFree_four {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    (msvGraph φA φB cA cB).CliqueFree 4 := by
  intro K hK
  obtain ⟨hK_clique, hK_card⟩ := hK
  have hTri : ∀ T : Finset (Fin n), T ⊆ K → T.card = 3 →
      ∃ α : Fin m ⊕ Fin m, T ⊆ vset φA φB cA cB α := by
    intro T hTK hTcard
    by_contra hno
    push Not at hno
    have hTclique : (Gprime φA φB cA cB).IsNClique 3 T := by
      refine ⟨?_, hTcard⟩
      intro x hx y hy hne
      exact (hK_clique (hTK hx) (hTK hy) hne).1
    have hBad : BadTri φA φB cA cB T := ⟨hTclique, hno⟩
    obtain ⟨x, hxT, y, hyT, hne, hch⟩ := chosenEdge_exists_of_card_three φA φB cA cB hTcard
    exact (hK_clique (hTK hxT) (hTK hyT) hne).2 ⟨T, hBad, hch⟩
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v3, hv3K⟩ := hKne
  set T1 := K.erase v3
  have hT1_sub : T1 ⊆ K := Finset.erase_subset v3 K
  have hT1_card : T1.card = 3 := by
    rw [Finset.card_erase_of_mem hv3K, hK_card]
  obtain ⟨v2, hv2T1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  have hv2K : v2 ∈ K := hT1_sub hv2T1
  have hv23 : v2 ≠ v3 := (Finset.mem_erase.mp hv2T1).1
  set T2 := K.erase v2
  have hT2_sub : T2 ⊆ K := Finset.erase_subset v2 K
  have hT2_card : T2.card = 3 := by
    rw [Finset.card_erase_of_mem hv2K, hK_card]
  set R := T1.erase v2
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem hv2T1, hT1_card]
  obtain ⟨v0, hv0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨v1, hv1R'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hv0R, hR_card]; decide : 0 < (R.erase v0).card)
  have hv10 : v1 ≠ v0 := (Finset.mem_erase.mp hv1R').1
  have hv1R : v1 ∈ R := Finset.mem_of_mem_erase hv1R'
  have hv0_T1 : v0 ∈ T1 := Finset.mem_of_mem_erase hv0R
  have hv1_T1 : v1 ∈ T1 := Finset.mem_of_mem_erase hv1R
  have hv0_T2 : v0 ∈ T2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv0R).1, hT1_sub hv0_T1⟩
  have hv1_T2 : v1 ∈ T2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1R).1, hT1_sub hv1_T1⟩
  obtain ⟨α1, hα1⟩ := hTri T1 hT1_sub hT1_card
  obtain ⟨α2, hα2⟩ := hTri T2 hT2_sub hT2_card
  have hadj01 : (Gprime φA φB cA cB).Adj v0 v1 :=
    (hK_clique (hT1_sub hv0_T1) (hT1_sub hv1_T1) hv10.symm).1
  have hα_eq : α1 = α2 := by
    have h1 := edgeIdx_eq_of_mem hadj01 (hα1 hv0_T1) (hα1 hv1_T1)
    have h2 := edgeIdx_eq_of_mem hadj01 (hα2 hv0_T2) (hα2 hv1_T2)
    exact h1.symm.trans h2
  subst hα_eq
  have hK_vset : K ⊆ vset φA φB cA cB α1 := by
    intro x hxK
    by_cases hx3 : x = v3
    · subst hx3
      exact hα2 (Finset.mem_erase.mpr ⟨hv23.symm, hv3K⟩)
    · exact hα1 (Finset.mem_erase.mpr ⟨hx3, hxK⟩)
  let col : K → Fin 3 := fun x =>
    (colorAt φA φB cA cB α1 x.1).get (mem_vset_iff.mp (hK_vset x.2))
  have hcol_inj : Function.Injective col := by
    intro x y hxy
    by_contra hne
    have hneVal : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : (Gprime φA φB cA cB).Adj x.1 y.1 := (hK_clique x.2 y.2 hneVal).1
    have hj : jAdj φA φB cA cB α1 x.1 y.1 := by
      have hIdx := edgeIdx_eq_of_mem hadj (hK_vset x.2) (hK_vset y.2)
      have hj' := edgeIdx_jAdj hadj
      rwa [hIdx] at hj'
    obtain ⟨a, b, ha, hb, hab⟩ := hj
    have hca : col x = a := by simp [col, ha]
    have hcb : col y = b := by simp [col, hb]
    exact hab (hca.symm.trans (hxy.trans hcb))
  have hle : Fintype.card K ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective col hcol_inj
  simp [hK_card] at hle
theorem deleted_A_edge_witness {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {x y : Fin n}
    (hj : jAdj φA φB cA cB (Sum.inl j) x y)
    (hdel : ¬ (msvGraph φA φB cA cB).Adj x y) :
    (∃ l : Fin m, x ∈ vset φA φB cA cB (Sum.inr l) ∧ y ∈ vset φA φB cA cB (Sum.inr l)) ∨
    (∃ j' : Fin m, j' ≠ j ∧
      x ∈ vset φA φB cA cB (Sum.inl j') ∧ y ∈ vset φA φB cA cB (Sum.inl j')) ∨
    (∃ l1 l2 : Fin m, ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inr l1) ∧ z ∈ vset φA φB cA cB (Sum.inr l1) ∧
      z ∈ vset φA φB cA cB (Sum.inr l2) ∧ y ∈ vset φA φB cA cB (Sum.inr l2)) ∨
    (∃ j1 j2 : Fin m, j1 ≠ j ∧ j2 ≠ j ∧ j1 ≠ j2 ∧ ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inl j1) ∧ z ∈ vset φA φB cA cB (Sum.inl j1) ∧
      z ∈ vset φA φB cA cB (Sum.inl j2) ∧ y ∈ vset φA φB cA cB (Sum.inl j2)) := by
  have hx_j : x ∈ vset φA φB cA cB (Sum.inl j) := jAdj_mem_vset_left hj
  have hy_j : y ∈ vset φA φB cA cB (Sum.inl j) := jAdj_mem_vset_right hj
  have hGstar : (Gstar φA φB cA cB).Adj x y := ⟨Sum.inl j, hj⟩
  by_cases hD1 : inD1 φA φB cA cB x y
  · obtain ⟨α, β, hαβ, hxα, hyα, hxβ, hyβ⟩ := hD1
    have hother : ∃ γ : Fin m ⊕ Fin m, γ ≠ Sum.inl j ∧
        x ∈ vset φA φB cA cB γ ∧ y ∈ vset φA φB cA cB γ := by
      by_cases hα : α = Sum.inl j
      · exact ⟨β, fun hβ => hαβ (hα.trans hβ.symm), hxβ, hyβ⟩
      · exact ⟨α, hα, hxα, hyα⟩
    obtain ⟨γ, hγne, hxγ, hyγ⟩ := hother
    cases γ with
    | inr l =>
      exact Or.inl ⟨l, hxγ, hyγ⟩
    | inl j' =>
      exact Or.inr (Or.inl ⟨j', fun h => hγne (congrArg Sum.inl h), hxγ, hyγ⟩)
  · have hGp : (Gprime φA φB cA cB).Adj x y := ⟨hGstar, hD1⟩
    have hD2 : inD2 φA φB cA cB x y := by
      by_contra hnotD2
      exact hdel ⟨hGp, hnotD2⟩
    obtain ⟨T, ⟨⟨hTclique, hTcard⟩, hTnotSub⟩, hch⟩ := hD2
    obtain ⟨hxT, hyT, _, z, hzT, hzx, hzy, hTeq, hcolor⟩ := chosenEdge_spec hTcard hch
    have hxz : (Gprime φA φB cA cB).Adj x z := hTclique hxT hzT hzx.symm
    have hyz : (Gprime φA φB cA cB).Adj y z := hTclique hyT hzT hzy.symm
    by_cases hA : isAEdge φA φB cA cB x z
    ·
      have hA_yz : isAEdge φA φB cA cB y z := hcolor.mp hA
      obtain ⟨j1, hxj1, hzj1⟩ := hA
      obtain ⟨j2, hyj2, hzj2⟩ := hA_yz
      have hj1_ne_j : j1 ≠ j := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_j
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_j
          · rw [Finset.mem_singleton.mp hu]; exact hzj1
      have hj2_ne_j : j2 ≠ j := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j2)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_j
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_j
          · rw [Finset.mem_singleton.mp hu]; exact hzj2
      have hj1_ne_j2 : j1 ≠ j2 := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxj1
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hyj2
          · rw [Finset.mem_singleton.mp hu]; exact hzj1
      exact Or.inr (Or.inr (Or.inr
        ⟨j1, j2, hj1_ne_j, hj2_ne_j, hj1_ne_j2, z, hxj1, hzj1, hzj2, hyj2⟩))
    ·
      have hB_xz : isBEdge φA φB cA cB x z := (isBEdge_iff_not_isAEdge hxz).mpr hA
      have hB_yz : isBEdge φA φB cA cB y z :=
        (isBEdge_iff_not_isAEdge hyz).mpr (fun h => hA (hcolor.mpr h))
      obtain ⟨l1, hxl1, hzl1⟩ := hB_xz
      obtain ⟨l2, hyl2, hzl2⟩ := hB_yz
      exact Or.inr (Or.inr (Or.inl ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩))
theorem choose_le_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hreal : ((k.factorial * n.choose k : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) := by
      exact Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (le_of_lt hk_pos) i) (by positivity))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have h3 : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
    rwa [div_le_iff₀ hfact_pos] at h2
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  have h4 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤
      (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have h5 : (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) =
      (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
  have h6 : (Real.exp 1) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) ≤
      (Real.exp 1) ^ k * (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
  linarith
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith
theorem binom_upper_tail_le (m h : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
      (2 : ℝ) ^ m * q ^ h := by
  have h1mq0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1mq1 : 1 - q ≤ 1 := by linarith
  calc
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)
      ≤ ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * q ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        have hle : h ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow1 : (1 - q) ^ (m - j) ≤ 1 := pow_le_one₀ h1mq0 h1mq1
        have hpow2 : q ^ j ≤ q ^ h := pow_le_pow_of_le_one hq0 hq1 hle
        have hmul : (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) ≤
            (m.choose j : ℝ) * q ^ j * 1 :=
          mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))
        have hmul2 : (m.choose j : ℝ) * q ^ j ≤ (m.choose j : ℝ) * q ^ h :=
          mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _)
        linarith
    _ = (∑ j ∈ Finset.Icc h m, (m.choose j : ℝ)) * q ^ h := by
        rw [Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * q ^ h := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 h)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
        · intro j _ _
          exact Nat.cast_nonneg _
    _ = (2 : ℝ) ^ m * q ^ h := by
        have hsum : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hsum]
theorem exists_of_weighted_prob_lt_one {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (_hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (P : Ω → Prop) [DecidablePred P]
    (hlt : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω), w ω < 1) :
    ∃ ω, P ω := by
  by_contra h
  push Not at h
  have hfilt : Finset.univ.filter (fun ω => ¬ P ω) = Finset.univ := by
    ext ω
    simp [h ω]
  rw [hfilt, hsum] at hlt
  exact lt_irrefl 1 hlt
noncomputable def bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (T : Finset ι) : ℝ :=
  (∏ i ∈ T, q i) * (∏ i ∈ Finset.univ \ T, (1 - q i))
theorem bernWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset ι) :
    0 ≤ bernWeight q T := by
  unfold bernWeight
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => (hq i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)
theorem sum_bernWeight_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (A : Finset ι) :
    ∑ T : Finset ι, (if A ⊆ T then bernWeight q T else 0) = ∏ i ∈ A, q i := by
  let S : Finset ι := Finset.univ \ A
  have hprod : ∏ i ∈ S, (q i + (1 - q i)) =
      ∑ U ∈ S.powerset, (∏ i ∈ U, q i) * (∏ i ∈ S \ U, (1 - q i)) :=
    Finset.prod_add q (fun i => 1 - q i) S
  have hS1 : ∏ i ∈ S, (q i + (1 - q i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => by ring
  rw [hS1] at hprod
  have hbij : ∑ T : Finset ι, (if A ⊆ T then bernWeight q T else 0) =
      ∑ U ∈ S.powerset, bernWeight q (A ∪ U) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun U => A ∪ U) ?_ ?_ ?_ ?_
    · intro U _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_left
    · intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      have hdisj₁ : Disjoint A U₁ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₁) Finset.disjoint_sdiff
      have hdisj₂ : Disjoint A U₂ :=
        Disjoint.mono_right (Finset.mem_powerset.mp hU₂) Finset.disjoint_sdiff
      ext x
      constructor
      · intro hx
        have hx' : x ∈ A ∪ U₂ := heq ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₂
        · exact absurd hx (Finset.disjoint_left.mp hdisj₁ hxA)
        · exact hxU₂
      · intro hx
        have hx' : x ∈ A ∪ U₁ := heq.symm ▸ Finset.mem_union_right A hx
        rcases Finset.mem_union.mp hx' with hxA | hxU₁
        · exact absurd hx (Finset.disjoint_left.mp hdisj₂ hxA)
        · exact hxU₁
    · intro T hT
      have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
      refine ⟨T \ A, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · exact Finset.union_sdiff_of_subset hAT
    · intro _ _
      rfl
  rw [hbij]
  have hterm : ∀ U ∈ S.powerset,
      bernWeight q (A ∪ U) =
        (∏ i ∈ A, q i) * ((∏ i ∈ U, q i) * (∏ i ∈ S \ U, (1 - q i))) := by
    intro U hU
    have hdisj : Disjoint A U :=
      Disjoint.mono_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff
    have hsdiff : Finset.univ \ (A ∪ U) = S \ U := by
      ext x
      simp [S, Finset.mem_sdiff, Finset.mem_union, not_or]
    unfold bernWeight
    rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hprod, mul_one]
theorem sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T = 1 := by
  have h := sum_bernWeight_subset q (∅ : Finset ι)
  simpa using h
theorem sum_bernWeight_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i : ι) :
    ∑ T : Finset ι, (if i ∈ T then bernWeight q T else 0) = q i := by
  have h := sum_bernWeight_subset q ({i} : Finset ι)
  simpa [Finset.singleton_subset_iff] using h
theorem sum_bernWeight_mem_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i j : ι) (hij : i ≠ j) :
    ∑ T : Finset ι, (if i ∈ T ∧ j ∈ T then bernWeight q T else 0) = q i * q j := by
  have h := sum_bernWeight_subset q ({i, j} : Finset ι)
  have hsub : ∀ T : Finset ι, ({i, j} : Finset ι) ⊆ T ↔ i ∈ T ∧ j ∈ T := by
    intro T
    simp [Finset.insert_subset_iff]
  simpa [hsub, Finset.prod_pair hij] using h
theorem sum_bernWeight_card {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T * (T.card : ℝ) = ∑ i : ι, q i := by
  have hcard : ∀ T : Finset ι,
      bernWeight q T * (T.card : ℝ) = ∑ i : ι, (if i ∈ T then bernWeight q T else 0) := by
    intro T
    have hc : (T.card : ℝ) = ∑ i : ι, (if i ∈ T then (1 : ℝ) else 0) := by
      simp
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => sum_bernWeight_mem q i
theorem sum_bernWeight_card_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    ∑ T : Finset ι, bernWeight q T * ((T.card : ℝ) - ∑ i : ι, q i) ^ 2 =
      ∑ i : ι, q i * (1 - q i) := by
  set μ : ℝ := ∑ i : ι, q i
  have hsq : ∑ T : Finset ι, bernWeight q T * (T.card : ℝ) ^ 2 =
      ∑ i : ι, ∑ j : ι, (if i = j then q i else q i * q j) := by
    have hterm : ∀ T : Finset ι,
        bernWeight q T * (T.card : ℝ) ^ 2 =
          ∑ i : ι, ∑ j : ι, (if i ∈ T ∧ j ∈ T then bernWeight q T else 0) := by
      intro T
      have hc : (T.card : ℝ) = ∑ i : ι, (if i ∈ T then (1 : ℝ) else 0) := by
        simp
      rw [sq, hc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simpa using sum_bernWeight_mem q i
    · simp only [hij, ↓reduceIte]
      exact sum_bernWeight_mem_pair q i j hij
  have hpair_sum :
      ∑ i : ι, ∑ j : ι, (if i = j then q i else q i * q j) =
        (∑ i : ι, q i * (1 - q i)) + μ ^ 2 := by
    have hμsq : μ ^ 2 = ∑ i : ι, ∑ j : ι, q i * q j := by
      rw [sq, Finset.sum_mul_sum]
    rw [hμsq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : ι, (if i = j then q i else q i * q j) =
        q i - q i * q i + ∑ j : ι, q i * q j := by
      have hterm : ∀ j : ι, (if i = j then q i else q i * q j) =
          q i * q j + (if i = j then q i - q i * q i else 0) := by
        intro j
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit]
    ring
  have hexpand : ∀ T : Finset ι,
      bernWeight q T * ((T.card : ℝ) - μ) ^ 2 =
        bernWeight q T * (T.card : ℝ) ^ 2 - 2 * μ * (bernWeight q T * (T.card : ℝ)) +
          μ ^ 2 * bernWeight q T := by
    intro T; ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsq, hpair_sum, sum_bernWeight_card, sum_bernWeight]
  ring
noncomputable def optWeight (p : ℝ) : Option (Fin 3) → ℝ
  | none => 1 - p
  | some _ => p / 3
noncomputable def rowWeight (p : ℝ) {N : ℕ} (c : Fin N → Option (Fin 3)) : ℝ :=
  ∏ u : Fin N, optWeight p (c u)
noncomputable def matWeight (p : ℝ) {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) : ℝ :=
  ∏ i : Fin m, rowWeight p (c i)
theorem optWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Option (Fin 3)) :
    0 ≤ optWeight p x := by
  cases x with
  | none => exact sub_nonneg.mpr hp1
  | some _ => exact div_nonneg hp0 (by norm_num)
theorem sum_optWeight (p : ℝ) : ∑ x : Option (Fin 3), optWeight p x = 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  simp only [optWeight]
  ring
theorem rowWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N : ℕ}
    (c : Fin N → Option (Fin 3)) : 0 ≤ rowWeight p c :=
  Finset.prod_nonneg fun u _ => optWeight_nonneg hp0 hp1 (c u)
theorem sum_rowWeight (p : ℝ) (N : ℕ) :
    ∑ c : Fin N → Option (Fin 3), rowWeight p c = 1 := by
  unfold rowWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_optWeight p
theorem matWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m N : ℕ}
    (c : Fin m → Fin N → Option (Fin 3)) : 0 ≤ matWeight p c :=
  Finset.prod_nonneg fun i _ => rowWeight_nonneg hp0 hp1 (c i)
theorem sum_matWeight (p : ℝ) (m N : ℕ) :
    ∑ c : Fin m → Fin N → Option (Fin 3), matWeight p c = 1 := by
  unfold matWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_rowWeight p N
def hasTriOn {N : ℕ} (c : Fin N → Option (Fin 3)) (T : Finset (Fin N)) : Prop :=
  ∀ a : Fin 3, ∃ u ∈ T, c u = some a
instance instDecidableHasTriOn {N : ℕ} (c : Fin N → Option (Fin 3)) (T : Finset (Fin N)) :
    Decidable (hasTriOn c T) := by
  unfold hasTriOn
  infer_instance
theorem sum_rowWeight_avoid_color (p : ℝ) {N : ℕ} (T : Finset (Fin N)) (a : Fin 3) :
    ∑ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) = (1 - p / 3) ^ T.card := by
  let f : Fin N → Option (Fin 3) → ℝ := fun u x =>
    if u ∈ T then (if x ≠ some a then optWeight p x else 0) else optWeight p x
  have hfactor : ∀ c : Fin N → Option (Fin 3),
      (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) = ∏ u : Fin N, f u (c u) := by
    intro c
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : u ∈ T
      · simp [f, hu, h u hu]
      · simp [f, hu]
    · push Not at h
      rcases h with ⟨u, hu, heq⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [f, hu, heq]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  have hcol : ∀ u : Fin N, ∑ x : Option (Fin 3), f u x = if u ∈ T then 1 - p / 3 else 1 := by
    intro u
    by_cases hu : u ∈ T
    · simp only [f, hu, ↓reduceIte]
      have hsplit : (∑ x : Option (Fin 3), (if x ≠ some a then optWeight p x else 0)) +
          optWeight p (some a) = ∑ x : Option (Fin 3), optWeight p x := by
        have hdecomp : ∀ x : Option (Fin 3),
            optWeight p x = (if x ≠ some a then optWeight p x else 0) +
              (if x = some a then optWeight p x else 0) := by
          intro x; split_ifs <;> simp_all
        conv_rhs => rw [Finset.sum_congr rfl fun x _ => hdecomp x, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      have hval : optWeight p (some a) = p / 3 := rfl
      rw [sum_optWeight, hval] at hsplit
      linarith
    · simp only [f, hu, ↓reduceIte]
      exact sum_optWeight p
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun u : Fin N => u ∈ T) = T := by
    ext u; simp
  rw [hfilt]
theorem sum_rowWeight_no_triangle_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {N : ℕ} (T : Finset (Fin N)) :
    ∑ c : Fin N → Option (Fin 3),
      (if ¬ hasTriOn c T then rowWeight p c else 0) ≤ 3 * (1 - p / 3) ^ T.card := by
  calc
    ∑ c : Fin N → Option (Fin 3), (if ¬ hasTriOn c T then rowWeight p c else 0)
      ≤ ∑ c : Fin N → Option (Fin 3),
          ∑ a : Fin 3, (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) := by
        apply Finset.sum_le_sum
        intro c _
        have hnn : 0 ≤ rowWeight p c := rowWeight_nonneg hp0 hp1 c
        by_cases htri : hasTriOn c T
        · simp only [htri, not_true_eq_false, ↓reduceIte]
          exact Finset.sum_nonneg fun a _ => by split_ifs <;> linarith
        · simp only [htri, not_false_eq_true, ↓reduceIte]
          have hex : ∃ a : Fin 3, ∀ u ∈ T, c u ≠ some a := by
            unfold hasTriOn at htri
            push Not at htri
            exact htri
          rcases hex with ⟨a₀, ha₀⟩
          calc
            rowWeight p c
              = (if ∀ u ∈ T, c u ≠ some a₀ then rowWeight p c else 0) := (if_pos ha₀).symm
            _ ≤ ∑ a : Fin 3, (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) :=
                Finset.single_le_sum
                  (f := fun a : Fin 3 => if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0)
                  (fun a _ => by split_ifs <;> linarith) (Finset.mem_univ a₀)
    _ = ∑ a : Fin 3, ∑ c : Fin N → Option (Fin 3),
          (if ∀ u ∈ T, c u ≠ some a then rowWeight p c else 0) := Finset.sum_comm
    _ = ∑ _a : Fin 3, (1 - p / 3) ^ T.card := by
        refine Finset.sum_congr rfl fun a _ => sum_rowWeight_avoid_color p T a
    _ = 3 * (1 - p / 3) ^ T.card := by
        simp
def QA {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => hasTriOn (c i) T)
theorem prob_QA_small_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m N : ℕ} (T : Finset (Fin N))
    (hmiss : 3 * (1 - p / 3) ^ T.card ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2)) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if (QA c T).card ≤ m / 2 then matWeight p c else 0) ≤ Real.exp (-(m : ℝ)) := by
  set r : ℝ := ∑ row : Fin N → Option (Fin 3),
    (if ¬ hasTriOn row T then rowWeight p row else 0)
  have hr0 : 0 ≤ r :=
    Finset.sum_nonneg fun row _ => by
      split_ifs
      · exact le_rfl
      · exact rowWeight_nonneg hp0 hp1 row
  have hr_le_q : r ≤ q := le_trans (sum_rowWeight_no_triangle_le hp0 hp1 T) hmiss
  have hr1 : r ≤ 1 := le_trans hr_le_q hq1
  have hhit_sum : ∑ row : Fin N → Option (Fin 3),
      (if hasTriOn row T then rowWeight p row else 0) = 1 - r := by
    have hadd :
        (∑ row : Fin N → Option (Fin 3), (if hasTriOn row T then rowWeight p row else 0)) + r =
          ∑ row : Fin N → Option (Fin 3), rowWeight p row := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun row _ => by split_ifs <;> ring
    rw [sum_rowWeight] at hadd
    linarith
  let miss : (Fin m → Fin N → Option (Fin 3)) → Finset (Fin m) :=
    fun c => Finset.univ.filter (fun i => ¬ hasTriOn (c i) T)
  have hfiber : ∀ I : Finset (Fin m),
      ∑ c : Fin m → Fin N → Option (Fin 3),
        (if miss c = I then matWeight p c else 0) = r ^ I.card * (1 - r) ^ (m - I.card) := by
    intro I
    let g : Fin m → (Fin N → Option (Fin 3)) → ℝ := fun i row =>
      if i ∈ I then (if ¬ hasTriOn row T then rowWeight p row else 0)
      else (if hasTriOn row T then rowWeight p row else 0)
    have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
        (if miss c = I then matWeight p c else 0) = ∏ i : Fin m, g i (c i) := by
      intro c
      split_ifs with h
      · unfold matWeight
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I
        · have hnot : ¬ hasTriOn (c i) T := by
            have : i ∈ miss c := h.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          simp [g, hi, hnot]
        · have hyes : hasTriOn (c i) T := by
            have : i ∉ miss c := by rwa [h]
            simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
          simp [g, hi, hyes]
      · have hex : ∃ i : Fin m, (i ∈ I ∧ hasTriOn (c i) T) ∨ (i ∉ I ∧ ¬ hasTriOn (c i) T) := by
          by_contra hall
          apply h
          ext i
          simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ I <;> by_cases ht : hasTriOn (c i) T
          · exact absurd ⟨i, Or.inl ⟨hi, ht⟩⟩ hall
          · simp [hi, ht]
          · simp [hi, ht]
          · exact absurd ⟨i, Or.inr ⟨hi, ht⟩⟩ hall
        rcases hex with ⟨i, ⟨hi, hyes⟩ | ⟨hi, hnot⟩⟩
        · symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hi, hyes]
        · symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, hi, hnot]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum]
    have hrow : ∀ i : Fin m, ∑ row : Fin N → Option (Fin 3), g i row =
        if i ∈ I then r else 1 - r := by
      intro i
      by_cases hi : i ∈ I
      · simp only [g, hi, ↓reduceIte]; rfl
      · simp only [g, hi, ↓reduceIte]; exact hhit_sum
    simp_rw [hrow]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : (Finset.univ.filter (fun i : Fin m => i ∈ I)).card = I.card := by
      congr 1; ext i; simp
    have hf2 : (Finset.univ.filter (fun i : Fin m => i ∉ I)).card = m - I.card := by
      have hcompl : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by
        ext i; simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hf1, hf2]
  set h : ℕ := m - m / 2
  have hcond : ∀ c : Fin m → Fin N → Option (Fin 3),
      ((QA c T).card ≤ m / 2) ↔ h ≤ (miss c).card := by
    intro c
    have hsum_card : (QA c T).card + (miss c).card = m := by
      have hdisj : Disjoint (QA c T) (miss c) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hunion : QA c T ∪ miss c = Finset.univ := by
        ext i
        simp only [QA, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (hasTriOn (c i) T))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hgroup :
      ∑ c : Fin m → Fin N → Option (Fin 3),
        (if (QA c T).card ≤ m / 2 then matWeight p c else 0) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
        r ^ I.card * (1 - r) ^ (m - I.card) := by
    have hpart : ∀ c : Fin m → Fin N → Option (Fin 3),
        (if (QA c T).card ≤ m / 2 then matWeight p c else 0) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
            (if miss c = I then matWeight p c else 0) := by
      intro c
      by_cases hqa : (QA c T).card ≤ m / 2
      · have hc : h ≤ (miss c).card := (hcond c).mp hqa
        simp only [hqa, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single (miss c)]
        · simp
        · intro I _ hne
          simp [Ne.symm hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      · have hc : ¬ h ≤ (miss c).card := mt (hcond c).mpr hqa
        simp only [hqa, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun I hI => ?_
        have hIcard : h ≤ I.card := (Finset.mem_filter.mp hI).2
        have hne : miss c ≠ I := fun heq => hc (heq ▸ hIcard)
        simp [hne]
    simp_rw [hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => hfiber I
  have hby_card :
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card),
        r ^ I.card * (1 - r) ^ (m - I.card) =
      ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * r ^ j * (1 - r) ^ (m - j) := by
    have hcard_le : ∀ I : Finset (Fin m), I.card ≤ m := fun I => by
      simpa using Finset.card_le_univ I
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.Icc h m)
      (fun I hI => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hI).2, hcard_le I⟩)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjh : h ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt_eq :
        (Finset.univ.filter (fun I : Finset (Fin m) => h ≤ I.card)).filter
          (fun I => I.card = j) = (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · intro ⟨_, hcj⟩; exact hcj
      · intro hcj; exact ⟨hcj ▸ hjh, hcj⟩
    rw [hfilt_eq]
    have hconst : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
        r ^ I.card * (1 - r) ^ (m - I.card) = r ^ j * (1 - r) ^ (m - j) := by
      intro I hI
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hgroup, hby_card]
  have htail := binom_upper_tail_le m h r hr0 hr1
  have hrpow : r ^ h ≤ q ^ h := pow_le_pow_left₀ hr0 hr_le_q h
  have h2hm : m ≤ 2 * h := by omega
  set a : ℝ := Real.exp (-1) / 2
  have ha0 : 0 ≤ a := div_nonneg (le_of_lt (Real.exp_pos _)) (by norm_num)
  have ha1 : a ≤ 1 := by
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [a]
    linarith
  have hq_le_a2 : q ≤ a ^ 2 := by
    have ha2 : a ^ 2 = Real.exp (-2) / 4 := by
      dsimp only [a]
      rw [div_pow, ← Real.exp_nat_mul]
      norm_num
    rw [ha2]
    linarith
  have hqpow : q ^ h ≤ a ^ m := by
    calc
      q ^ h ≤ (a ^ 2) ^ h := pow_le_pow_left₀ hq0 hq_le_a2 h
      _ = a ^ (2 * h) := by rw [← pow_mul]
      _ ≤ a ^ m := pow_le_pow_of_le_one ha0 ha1 h2hm
  have ham : (2 : ℝ) ^ m * a ^ m = Real.exp (-(m : ℝ)) := by
    dsimp only [a]
    rw [← mul_pow]
    have h2a : (2 : ℝ) * (Real.exp (-1) / 2) = Real.exp (-1) := by ring
    rw [h2a, ← Real.exp_nat_mul]
    congr 1
    ring
  calc
    ∑ j ∈ Finset.Icc h m, (m.choose j : ℝ) * r ^ j * (1 - r) ^ (m - j)
      ≤ (2 : ℝ) ^ m * r ^ h := htail
    _ ≤ (2 : ℝ) ^ m * q ^ h := mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ (2 : ℝ) ^ m * a ^ m := mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = Real.exp (-(m : ℝ)) := ham
theorem card_maps_const_on {n N : ℕ} (S : Finset (Fin n)) (u : Fin N) :
    (Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)).card =
      N ^ (n - S.card) := by
  let A : Fin n → Finset (Fin N) := fun x => if x ∈ S then {u} else Finset.univ
  have heq : Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u) =
      Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact Finset.mem_singleton.mpr (h x hx)
      · exact Finset.mem_univ _
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte, Finset.mem_singleton] at hx'
      exact hx'
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ x : Fin n, (A x).card = if x ∈ S then 1 else N := by
    intro x
    by_cases hx : x ∈ S
    · simp [A, hx]
    · simp [A, hx]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun x : Fin n => x ∉ S)).card = n - S.card := by
    have : Finset.univ.filter (fun x : Fin n => x ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcompl]
theorem prob_max_bucket_ge_le {n N t : ℕ} (hN : 1 ≤ N) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N : ℝ) * ((n.choose t : ℝ) / (N : ℝ) ^ t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_cases htn : t ≤ n
  · have hsub :
        Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card) ⊆
        Finset.univ.biUnion (fun u : Fin N =>
          ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
            Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u))) := by
      intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with ⟨u, hu⟩
      rcases Finset.exists_subset_card_eq hu with ⟨S, hSsub, hScard⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ φ, fun x hx => (Finset.mem_filter.mp (hSsub hx)).2⟩
    have hcard_le :
        (Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card ≤
        N * (n.choose t * N ^ (n - t)) := by
      calc
        (Finset.univ.filter (fun φ : Fin n → Fin N =>
            ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card
          ≤ (Finset.univ.biUnion (fun u : Fin N =>
              ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
                Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u : Fin N,
              (((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun S =>
                Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u : Fin N,
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                (Finset.univ.filter (fun φ : Fin n → Fin N => ∀ x ∈ S, φ x = u)).card :=
            Finset.sum_le_sum fun u _ => Finset.card_biUnion_le
        _ = ∑ _u : Fin N,
              ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, N ^ (n - t) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun S hS => ?_
            rw [card_maps_const_on, (Finset.mem_powersetCard.mp hS).2]
        _ = N * (n.choose t * N ^ (n - t)) := by
            simp [Finset.card_powersetCard]
    have hreal :
        ((Finset.univ.filter (fun φ : Fin n → Fin N =>
            ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) ≤
          (N : ℝ) * ((n.choose t : ℝ) * (N : ℝ) ^ (n - t)) := by
      exact_mod_cast hcard_le
    rw [div_le_iff₀ (pow_pos hNpos n)]
    calc
      ((Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ)
        ≤ (N : ℝ) * ((n.choose t : ℝ) * (N : ℝ) ^ (n - t)) := hreal
      _ = (N : ℝ) * ((n.choose t : ℝ) / (N : ℝ) ^ t) * (N : ℝ) ^ n := by
          have hpow : (N : ℝ) ^ (n - t) * (N : ℝ) ^ t = (N : ℝ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel htn]
          have hNt_ne : (N : ℝ) ^ t ≠ 0 := ne_of_gt (pow_pos hNpos t)
          field_simp [hNt_ne]
          rw [mul_assoc, hpow]
  · have hempty :
        Finset.univ.filter (fun φ : Fin n → Fin N =>
          ∃ u : Fin N, t ≤ (Finset.univ.filter (fun x => φ x = u)).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _
      push Not
      intro u
      have hle : (Finset.univ.filter (fun x : Fin n => φ x = u)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun x : Fin n => φ x = u))
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
theorem prob_max_bucket_ge_six_r_le {n N r : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hn : Real.exp 1 * n ≤ 3 * r * N) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) := by
  have h6r : 1 ≤ 6 * r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hchoose := choose_le_mul_div_pow n (6 * r) h6r
  have hratio : (n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r) ≤ (1 / 2 : ℝ) ^ (6 * r) := by
    have hdiv : Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      push_cast
      linarith
    calc
      (n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r)
        ≤ (Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ)) ^ (6 * r) / (N : ℝ) ^ (6 * r) :=
          div_le_div_of_nonneg_right hchoose (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / ((6 * r : ℕ) : ℝ) / (N : ℝ)) ^ (6 * r) := by
          rw [← div_pow]
      _ ≤ (1 / 2 : ℝ) ^ (6 * r) :=
          pow_le_pow_left₀ (by positivity) hdiv (6 * r)
  calc
    ((Finset.univ.filter (fun φ : Fin n → Fin N =>
        ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)).card : ℝ) /
      (N : ℝ) ^ n
      ≤ (N : ℝ) * ((n.choose (6 * r) : ℝ) / (N : ℝ) ^ (6 * r)) := prob_max_bucket_ge_le hN
    _ ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt hNpos)
theorem card_maps_into {n N : ℕ} (I : Finset (Fin n)) (T : Finset (Fin N)) :
    (Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)).card =
      T.card ^ I.card * N ^ (n - I.card) := by
  let A : Fin n → Finset (Fin N) := fun x => if x ∈ I then T else Finset.univ
  have heq : Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T) =
      Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.image_subset_iff, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact h x hx
      · exact Finset.mem_univ _
    · intro h x hx
      have hx' := h x
      simp only [hx, ↓reduceIte] at hx'
      exact hx'
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ x : Fin n, (A x).card = if x ∈ I then T.card else N := by
    intro x
    by_cases hx : x ∈ I
    · simp [A, hx]
    · simp [A, hx]
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter (fun x : Fin n => x ∈ I)).card = I.card := by
    congr 1; ext x; simp
  have hf2 : (Finset.univ.filter (fun x : Fin n => x ∉ I)).card = n - I.card := by
    have : Finset.univ.filter (fun x : Fin n => x ∉ I) = Finset.univ \ I := by
      ext x; simp
    rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hf1, hf2]
theorem prob_proj_bad_le {n N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N)
    (I : Finset (Fin n)) (hI : I.card = 4 * k) :
    ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ) /
      (N : ℝ) ^ n ≤ (N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hIn : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hsub :
      Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k) ⊆
      ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion (fun T =>
        Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)) := by
    intro φ hφ
    have hlt : (I.image φ).card < k := (Finset.mem_filter.mp hφ).2
    have hcompl_card : k - (I.image φ).card ≤ (Finset.univ \ I.image φ).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hcompl_card with ⟨U, hUsub, hUcard⟩
    have hdisj : Disjoint (I.image φ) U :=
      Disjoint.mono_right hUsub Finset.disjoint_sdiff
    let T : Finset (Fin N) := I.image φ ∪ U
    have hTcard : T.card = k := by
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ φ, Finset.subset_union_left⟩
  have hcard_le :
      (Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card ≤
        N.choose k * (k ^ (4 * k) * N ^ (n - 4 * k)) := by
    calc
      (Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card
        ≤ (((Finset.univ : Finset (Fin N)).powersetCard k).biUnion (fun T =>
            Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (Finset.univ.filter (fun φ : Fin n → Fin N => I.image φ ⊆ T)).card :=
          Finset.card_biUnion_le
      _ = ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            (k ^ (4 * k) * N ^ (n - 4 * k)) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [card_maps_into, (Finset.mem_powersetCard.mp hT).2, hI]
      _ = N.choose k * (k ^ (4 * k) * N ^ (n - 4 * k)) := by
          simp [Finset.card_powersetCard]
  have hreal :
      ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ) ≤
        (N.choose k : ℝ) * ((k : ℝ) ^ (4 * k) * (N : ℝ) ^ (n - 4 * k)) := by
    exact_mod_cast hcard_le
  have h4kn : 4 * k ≤ n := hI ▸ hIn
  rw [div_le_iff₀ (pow_pos hNpos n)]
  calc
    ((Finset.univ.filter (fun φ : Fin n → Fin N => (I.image φ).card < k)).card : ℝ)
      ≤ (N.choose k : ℝ) * ((k : ℝ) ^ (4 * k) * (N : ℝ) ^ (n - 4 * k)) := hreal
    _ = (N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k) * (N : ℝ) ^ n := by
        have hpow : (N : ℝ) ^ (n - 4 * k) * (N : ℝ) ^ (4 * k) = (N : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel h4kn]
        have hN4k_ne : (N : ℝ) ^ (4 * k) ≠ 0 := ne_of_gt (pow_pos hNpos (4 * k))
        rw [div_pow]
        field_simp [hN4k_ne]
        rw [mul_assoc, hpow]
theorem prob_proj_pair_bad_le {n N k : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N) :
    ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) /
      ((N : ℝ) ^ n) ^ 2 ≤
    (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let badSingle : Finset (Fin n) → Finset (Fin n → Fin N) :=
    fun J => Finset.univ.filter (fun φ : Fin n → Fin N => (J.image φ).card < k)
  have hsub :
      Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard (4 * k)).biUnion (fun J =>
        badSingle J ×ˢ badSingle J) := by
    intro p hp
    have hfail := (Finset.mem_filter.mp hp).2
    push Not at hfail
    rcases hfail with ⟨I, hIcard, hA, hB⟩
    rcases Finset.exists_subset_card_eq hIcard with ⟨J, hJI, hJcard⟩
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hJI)) hA
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, ?_⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image hJI)) hB
  have hcard_le :
      ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) ≤
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
        ((badSingle J).card : ℝ) ^ 2 := by
    have hnat :
        (Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
          ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
            k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card ≤
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (badSingle J).card * (badSingle J).card := by
      calc
        _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard (4 * k)).biUnion (fun J =>
              badSingle J ×ˢ badSingle J)).card := Finset.card_le_card hsub
        _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
              (badSingle J ×ˢ badSingle J).card := Finset.card_biUnion_le
        _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
              (badSingle J).card * (badSingle J).card := by
            refine Finset.sum_congr rfl fun J _ => Finset.card_product _ _
    have hreal :
        ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
          ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
            k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) ≤
        ((∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (badSingle J).card * (badSingle J).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [sq] using hreal
  calc
    ((Finset.univ.filter (fun p : (Fin n → Fin N) × (Fin n → Fin N) =>
        ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
          k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)).card : ℝ) / ((N : ℝ) ^ n) ^ 2
      ≤ (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          ((badSingle J).card : ℝ) ^ 2) / ((N : ℝ) ^ n) ^ 2 :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          (((badSingle J).card : ℝ) / (N : ℝ) ^ n) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun J _ => (div_pow _ _ 2).symm
    _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard (4 * k),
          ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hJcard : J.card = 4 * k := (Finset.mem_powersetCard.mp hJ).2
        have hsingle := prob_proj_bad_le hN hkN J hJcard
        exact pow_le_pow_left₀ (by positivity) hsingle 2
    _ = (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
theorem exists_good_maps {n N r k : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (hkN : k ≤ N)
    (hn : Real.exp 1 * n ≤ 3 * r * N)
    (hbucket : (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) < 1 / 4)
    (hproj : (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 < 1 / 2) :
    ∃ φA φB : Fin n → Fin N,
      (∀ u : Fin N, (Finset.univ.filter (fun x => φA x = u)).card ≤ 6 * r) ∧
      (∀ u : Fin N, (Finset.univ.filter (fun x => φB x = u)).card ≤ 6 * r) ∧
      (∀ I : Finset (Fin n), 4 * k ≤ I.card →
        k ≤ (I.image φA).card ∨ k ≤ (I.image φB).card) := by
  classical
  let Ω := (Fin n → Fin N) × (Fin n → Fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hden_pos : (0 : ℝ) < ((N : ℝ) ^ n) ^ 2 := by positivity
  let w : Ω → ℝ := fun _ => 1 / ((N : ℝ) ^ n) ^ 2
  have hw : ∀ p : Ω, 0 ≤ w p := fun _ => by positivity
  have hcardΩ : (Fintype.card Ω : ℝ) = ((N : ℝ) ^ n) ^ 2 := by
    have : Fintype.card Ω = N ^ n * N ^ n := by
      simp [Ω, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    ring
  have hsum : ∑ p : Ω, w p = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardΩ]
    field_simp [ne_of_gt hden_pos]
  let badB : Finset (Fin n → Fin N) :=
    Finset.univ.filter (fun φ : Fin n → Fin N =>
      ∃ u : Fin N, 6 * r ≤ (Finset.univ.filter (fun x => φ x = u)).card)
  let bad1 : Finset Ω := badB ×ˢ Finset.univ
  let bad2 : Finset Ω := Finset.univ ×ˢ badB
  let bad3 : Finset Ω :=
    Finset.univ.filter (fun p : Ω =>
      ¬ ∀ I : Finset (Fin n), 4 * k ≤ I.card →
        k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)
  let P : Ω → Prop := fun p =>
    (∀ u : Fin N, (Finset.univ.filter (fun x => p.1 x = u)).card < 6 * r) ∧
    (∀ u : Fin N, (Finset.univ.filter (fun x => p.2 x = u)).card < 6 * r) ∧
    (∀ I : Finset (Fin n), 4 * k ≤ I.card →
      k ≤ (I.image p.1).card ∨ k ≤ (I.image p.2).card)
  have hsub : Finset.univ.filter (fun p : Ω => ¬ P p) ⊆ bad1 ∪ bad2 ∪ bad3 := by
    intro p hp
    have hnot := (Finset.mem_filter.mp hp).2
    by_cases h1 : ∀ u : Fin N, (Finset.univ.filter (fun x => p.1 x = u)).card < 6 * r
    · by_cases h2 : ∀ u : Fin N, (Finset.univ.filter (fun x => p.2 x = u)).card < 6 * r
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun h3 => hnot ⟨h1, h2, h3⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_product.mpr ⟨Finset.mem_univ p.1, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, ?_⟩
        push Not at h2
        exact h2
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ p.2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ?_⟩
      push Not at h1
      exact h1
  have hwt : ∀ S : Finset Ω, ∑ p ∈ S, w p = (S.card : ℝ) / ((N : ℝ) ^ n) ^ 2 := by
    intro S
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hw1 : ∑ p ∈ bad1, w p < 1 / 4 := by
    rw [hwt]
    have hc : (bad1.card : ℝ) = (badB.card : ℝ) * (N : ℝ) ^ n := by
      have : bad1.card = badB.card * N ^ n := by
        dsimp only [bad1]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [this]
      push_cast
      rfl
    rw [hc]
    have hdiv : (badB.card : ℝ) * (N : ℝ) ^ n / ((N : ℝ) ^ n) ^ 2 =
        (badB.card : ℝ) / (N : ℝ) ^ n := by
      have hne : (N : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hNpos n)
      field_simp [hne]
    rw [hdiv]
    exact lt_of_le_of_lt (prob_max_bucket_ge_six_r_le hr hN hn) hbucket
  have hw2 : ∑ p ∈ bad2, w p < 1 / 4 := by
    rw [hwt]
    have hc : (bad2.card : ℝ) = (N : ℝ) ^ n * (badB.card : ℝ) := by
      have : bad2.card = N ^ n * badB.card := by
        dsimp only [bad2]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      rw [this]
      push_cast
      rfl
    rw [hc]
    have hdiv : (N : ℝ) ^ n * (badB.card : ℝ) / ((N : ℝ) ^ n) ^ 2 =
        (badB.card : ℝ) / (N : ℝ) ^ n := by
      have hne : (N : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hNpos n)
      field_simp [hne]
    rw [hdiv]
    exact lt_of_le_of_lt (prob_max_bucket_ge_six_r_le hr hN hn) hbucket
  have hw3 : ∑ p ∈ bad3, w p < 1 / 2 := by
    rw [hwt]
    exact lt_of_le_of_lt (prob_proj_pair_bad_le hN hkN) hproj
  have hsum_union_le : ∀ s₁ s₂ : Finset Ω,
      ∑ p ∈ s₁ ∪ s₂, w p ≤ (∑ p ∈ s₁, w p) + ∑ p ∈ s₂, w p := by
    intro s₁ s₂
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := w)
    have hnn : 0 ≤ ∑ p ∈ s₁ ∩ s₂, w p := Finset.sum_nonneg fun p _ => hw p
    linarith
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : Ω => ¬ P p), w p < 1 := by
    calc
      ∑ p ∈ Finset.univ.filter (fun p : Ω => ¬ P p), w p
        ≤ ∑ p ∈ bad1 ∪ bad2 ∪ bad3, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ (∑ p ∈ bad1 ∪ bad2, w p) + ∑ p ∈ bad3, w p :=
          hsum_union_le (bad1 ∪ bad2) bad3
      _ ≤ (∑ p ∈ bad1, w p) + (∑ p ∈ bad2, w p) + ∑ p ∈ bad3, w p := by
          linarith [hsum_union_le bad1 bad2]
      _ < 1 / 4 + 1 / 4 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  rcases exists_of_weighted_prob_lt_one w hw hsum P hlt with ⟨⟨φA, φB⟩, hA, hB, hP⟩
  exact ⟨φA, φB, fun u => le_of_lt (hA u), fun u => le_of_lt (hB u), hP⟩
def activeSets {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) (j : Fin m) : Finset (Fin N) :=
  Finset.univ.filter (fun u => (c j u).isSome)
theorem mem_activeSets {m N : ℕ} {c : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {u : Fin N} :
    u ∈ activeSets c j ↔ (c j u).isSome := by
  simp [activeSets]
theorem pullSets_activeSets_inl {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (j : Fin m) :
    pullSets φA (activeSets cA) j = vset φA φB cA cB (Sum.inl j) := by
  ext x
  simp [mem_pullSets, mem_activeSets, mem_vset_inl]
theorem pullSets_activeSets_inr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (j : Fin m) :
    pullSets φB (activeSets cB) j = vset φA φB cA cB (Sum.inr j) := by
  ext x
  simp [mem_pullSets, mem_activeSets, mem_vset_inr]
def pickColor {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (c : Fin N → Option (Fin 3)) (τ : Equiv.Perm {x : Fin n // x ∈ I₀}) (a : Fin 3) :
    Option {x : Fin n // x ∈ I₀} :=
  let S : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} => c (φA x.1) = some a)).image
      (fun x => (τ x).1)
  if h : S.Nonempty then
    have hu : S.min' h ∈ I₀ := by
      have hm := Finset.min'_mem S h
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact (τ x).2
    some (τ.symm ⟨S.min' h, hu⟩)
  else
    none
theorem pickColor_spec_of_hasTriOn {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    {c : Fin N → Option (Fin 3)} {τ : Equiv.Perm {x : Fin n // x ∈ I₀}}
    (htri : hasTriOn c (I₀.image φA)) (a : Fin 3) :
    ∃ x : {x : Fin n // x ∈ I₀},
      pickColor φA I₀ c τ a = some x ∧ c (φA x.1) = some a := by
  obtain ⟨u, huImg, hcu⟩ := htri a
  rcases Finset.mem_image.mp huImg with ⟨x₀, hx₀, rfl⟩
  let F : Finset {x : Fin n // x ∈ I₀} :=
    Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} => c (φA x.1) = some a)
  let S : Finset (Fin n) := F.image (fun x => (τ x).1)
  have hS : S.Nonempty := by
    refine ⟨(τ ⟨x₀, hx₀⟩).1, Finset.mem_image.mpr ⟨⟨x₀, hx₀⟩, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
  have hm := Finset.min'_mem S hS
  rcases Finset.mem_image.mp hm with ⟨y, hyF, hyEq⟩
  have hycol : c (φA y.1) = some a := (Finset.mem_filter.mp hyF).2
  have hu : S.min' hS ∈ I₀ := by
    rw [← hyEq]
    exact (τ y).2
  have hsub : (⟨S.min' hS, hu⟩ : {x : Fin n // x ∈ I₀}) = τ y := Subtype.ext hyEq.symm
  refine ⟨τ.symm ⟨S.min' hS, hu⟩, ?_, ?_⟩
  · unfold pickColor
    exact dif_pos hS
  · rw [hsub, Equiv.symm_apply_apply]
    exact hycol
open scoped Classical in
noncomputable def liftPermFun {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) (u : Fin N) : Fin N :=
  if h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u then
    φA (σ (Classical.choose h)).1
  else
    u
theorem liftPermFun_apply_of_mem {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (x : {x : Fin n // x ∈ I₀}) :
    liftPermFun φA I₀ σ (φA x.1) = φA (σ x).1 := by
  classical
  unfold liftPermFun
  have h : ∃ y : {x : Fin n // x ∈ I₀}, φA y.1 = φA x.1 := ⟨x, rfl⟩
  rw [dif_pos h]
  have hch : Classical.choose h = x :=
    Subtype.ext (hinj (Classical.choose h).2 x.2 (Classical.choose_spec h))
  rw [hch]
noncomputable def liftPerm {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) :
    Equiv.Perm (Fin N) where
  toFun := liftPermFun φA I₀ σ
  invFun := liftPermFun φA I₀ σ.symm
  left_inv u := by
    classical
    by_cases h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u
    · obtain ⟨x, rfl⟩ := h
      rw [liftPermFun_apply_of_mem hinj σ x, liftPermFun_apply_of_mem hinj σ.symm (σ x),
        Equiv.symm_apply_apply]
    · have h1 : liftPermFun φA I₀ σ u = u := by unfold liftPermFun; rw [dif_neg h]
      have h2 : liftPermFun φA I₀ σ.symm u = u := by unfold liftPermFun; rw [dif_neg h]
      rw [h1, h2]
  right_inv u := by
    classical
    by_cases h : ∃ x : {x : Fin n // x ∈ I₀}, φA x.1 = u
    · obtain ⟨x, rfl⟩ := h
      rw [liftPermFun_apply_of_mem hinj σ.symm x, liftPermFun_apply_of_mem hinj σ (σ.symm x),
        Equiv.apply_symm_apply]
    · have h1 : liftPermFun φA I₀ σ.symm u = u := by unfold liftPermFun; rw [dif_neg h]
      have h2 : liftPermFun φA I₀ σ u = u := by unfold liftPermFun; rw [dif_neg h]
      rw [h1, h2]
noncomputable def actRow {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) : Fin N → Option (Fin 3) :=
  fun u => c ((liftPerm φA I₀ hinj σ).symm u)
theorem actRow_apply_of_mem {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) (x : {x : Fin n // x ∈ I₀}) :
    actRow φA I₀ hinj σ c (φA x.1) = c (φA (σ.symm x).1) := by
  unfold actRow
  change c (liftPermFun φA I₀ σ.symm (φA x.1)) = c (φA (σ.symm x).1)
  rw [liftPermFun_apply_of_mem hinj σ.symm x]
noncomputable def actRowEquiv {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀}) :
    Equiv.Perm (Fin N → Option (Fin 3)) where
  toFun := actRow φA I₀ hinj σ
  invFun c u := c (liftPerm φA I₀ hinj σ u)
  left_inv c := by
    funext u
    simp [actRow]
  right_inv c := by
    funext u
    simp [actRow]
theorem rowWeight_actRow {n N : ℕ} (p : ℝ) {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) :
    rowWeight p (actRow φA I₀ hinj σ c) = rowWeight p c := by
  unfold rowWeight actRow
  exact Equiv.prod_comp (liftPerm φA I₀ hinj σ).symm (fun u => optWeight p (c u))
theorem hasTriOn_actRow_iff {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) :
    hasTriOn (actRow φA I₀ hinj σ c) (I₀.image φA) ↔ hasTriOn c (I₀.image φA) := by
  unfold hasTriOn
  constructor <;> intro h a
  · obtain ⟨u, huImg, hcu⟩ := h a
    rcases Finset.mem_image.mp huImg with ⟨x, hx, rfl⟩
    rw [actRow_apply_of_mem hinj σ c ⟨x, hx⟩] at hcu
    exact ⟨φA (σ.symm ⟨x, hx⟩).1, Finset.mem_image_of_mem φA (σ.symm ⟨x, hx⟩).2, hcu⟩
  · obtain ⟨u, huImg, hcu⟩ := h a
    rcases Finset.mem_image.mp huImg with ⟨x, hx, rfl⟩
    refine ⟨φA (σ ⟨x, hx⟩).1, Finset.mem_image_of_mem φA (σ ⟨x, hx⟩).2, ?_⟩
    rw [actRow_apply_of_mem hinj σ c (σ ⟨x, hx⟩), Equiv.symm_apply_apply]
    exact hcu
theorem pickColor_actRow {n N : ℕ} {φA : Fin n → Fin N} {I₀ : Finset (Fin n)}
    (hinj : Set.InjOn φA (I₀ : Set (Fin n))) (σ τ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (c : Fin N → Option (Fin 3)) (a : Fin 3) :
    pickColor φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) a =
      (pickColor φA I₀ c τ a).map σ := by
  let S₁ : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} =>
      actRow φA I₀ hinj σ c (φA x.1) = some a)).image (fun x => ((σ.symm.trans τ) x).1)
  let S₀ : Finset (Fin n) :=
    (Finset.univ.filter (fun x : {x : Fin n // x ∈ I₀} =>
      c (φA x.1) = some a)).image (fun x => (τ x).1)
  have hSeq : S₁ = S₀ := by
    ext u
    simp only [S₁, S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hcx, rfl⟩
      rw [actRow_apply_of_mem hinj σ c x] at hcx
      exact ⟨σ.symm x, hcx, rfl⟩
    · rintro ⟨y, hcy, rfl⟩
      refine ⟨σ y, ?_, ?_⟩
      · rw [actRow_apply_of_mem hinj σ c (σ y), Equiv.symm_apply_apply]
        exact hcy
      · simp
  unfold pickColor
  change (if h : S₁.Nonempty then
      some ((σ.symm.trans τ).symm ⟨S₁.min' h, _⟩)
    else none) =
    (if h : S₀.Nonempty then
      some (τ.symm ⟨S₀.min' h, _⟩)
    else none).map σ
  by_cases h0 : S₀.Nonempty
  · have h1 : S₁.Nonempty := hSeq.symm ▸ h0
    rw [dif_pos h1, dif_pos h0]
    simp only [Option.map_some, Option.some.injEq]
    have hmin : S₁.min' h1 = S₀.min' h0 := by
      congr 1
    have hsub : (⟨S₁.min' h1, (by
      have hm := Finset.min'_mem S₁ h1
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact ((σ.symm.trans τ) x).2)⟩ : {x : Fin n // x ∈ I₀}) =
      ⟨S₀.min' h0, (by
      have hm := Finset.min'_mem S₀ h0
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      rw [← hx]
      exact (τ x).2)⟩ := Subtype.ext hmin
    rw [hsub]
    simp
  · have h1 : ¬ S₁.Nonempty := hSeq.symm ▸ h0
    rw [dif_neg h1, dif_neg h0]
    rfl
def triHits {n N : ℕ} (φA : Fin n → Fin N) (I₀ : Finset (Fin n))
    (c : Fin N → Option (Fin 3)) (τ : Equiv.Perm {x : Fin n // x ∈ I₀})
    (X : Finset (Fin n × Fin n)) : Prop :=
  hasTriOn c (I₀.image φA) ∧
    ∃ a b : Fin 3, ∃ x y : {x : Fin n // x ∈ I₀},
      pickColor φA I₀ c τ a = some x ∧
      pickColor φA I₀ c τ b = some y ∧
      (x.1, y.1) ∈ X
theorem card_perm_pair_mem {n k : ℕ} {I₀ : Finset (Fin n)} (hI₀ : I₀.card = k)
    (x y : {x : Fin n // x ∈ I₀}) (hxy : x ≠ y)
    (X : Finset (Fin n × Fin n)) (hX : X ⊆ I₀.offDiag) :
    (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
      ((σ x).1, (σ y).1) ∈ X)).card * (k * (k - 1)) =
      X.card * Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) := by
  let F : Fin n × Fin n → Finset (Equiv.Perm {x : Fin n // x ∈ I₀}) :=
    fun p => Finset.univ.filter (fun σ => ((σ x).1, (σ y).1) = p)
  have hfiber_eq : ∀ p ∈ I₀.offDiag, ∀ q ∈ I₀.offDiag, (F p).card = (F q).card := by
    intro p hp q hq
    rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
    rcases Finset.mem_offDiag.mp hq with ⟨hq1, hq2, hqne⟩
    let p₁ : {x : Fin n // x ∈ I₀} := ⟨p.1, hp1⟩
    let p₂ : {x : Fin n // x ∈ I₀} := ⟨p.2, hp2⟩
    let q₁ : {x : Fin n // x ∈ I₀} := ⟨q.1, hq1⟩
    let q₂ : {x : Fin n // x ∈ I₀} := ⟨q.2, hq2⟩
    have hp12 : p₁ ≠ p₂ := fun h => hpne (congrArg Subtype.val h)
    have hq12 : q₁ ≠ q₂ := fun h => hqne (congrArg Subtype.val h)
    let e₁ : Equiv.Perm {x : Fin n // x ∈ I₀} := Equiv.swap p₁ q₁
    let e₂ : Equiv.Perm {x : Fin n // x ∈ I₀} := Equiv.swap (e₁ p₂) q₂
    let e : Equiv.Perm {x : Fin n // x ∈ I₀} := e₁.trans e₂
    have he1 : e p₁ = q₁ := by
      dsimp only [e, e₂]
      have he1p1 : e₁ p₁ = q₁ := Equiv.swap_apply_left p₁ q₁
      rw [Equiv.trans_apply, he1p1]
      have hne1 : q₁ ≠ e₁ p₂ := by
        intro hEq
        apply hp12
        exact e₁.injective (he1p1.trans hEq)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hq12
    have he2 : e p₂ = q₂ := by
      dsimp only [e, e₂]
      rw [Equiv.trans_apply]
      exact Equiv.swap_apply_left (e₁ p₂) q₂
    refine Finset.card_nbij (fun σ => σ.trans e) ?_ ?_ ?_
    · intro σ hσ
      have hpair : ((σ x).1, (σ y).1) = p := (Finset.mem_filter.mp hσ).2
      have hσx : σ x = p₁ := Subtype.ext (congrArg Prod.fst hpair)
      have hσy : σ y = p₂ := Subtype.ext (congrArg Prod.snd hpair)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext <;> simp [hσx, hσy, he1, he2, q₁, q₂]
    · intro σ₁ _ σ₂ _ hEq
      apply Equiv.ext
      intro z
      apply e.injective
      exact congrArg (fun π => π z) hEq
    · intro σ hσ
      have hpair : ((σ x).1, (σ y).1) = q := (Finset.mem_filter.mp hσ).2
      have hσx : σ x = q₁ := Subtype.ext (congrArg Prod.fst hpair)
      have hσy : σ y = q₂ := Subtype.ext (congrArg Prod.snd hpair)
      refine ⟨σ.trans e.symm, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : e.symm q₁ = p₁ := (Equiv.symm_apply_eq e).mpr he1.symm
        have h2 : e.symm q₂ = p₂ := (Equiv.symm_apply_eq e).mpr he2.symm
        ext <;> simp [hσx, hσy, h1, h2, p₁, p₂]
      · ext z
        simp
  let p₀ : Fin n × Fin n := (x.1, y.1)
  have hp₀ : p₀ ∈ I₀.offDiag :=
    Finset.mem_offDiag.mpr ⟨x.2, y.2, fun h => hxy (Subtype.ext h)⟩
  have hcount : ∀ S : Finset (Fin n × Fin n), S ⊆ I₀.offDiag →
      (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
        ((σ x).1, (σ y).1) ∈ S)).card = S.card * (F p₀).card := by
    intro S hS
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
        ((σ x).1, (σ y).1)) (t := S) (fun σ hσ => (Finset.mem_filter.mp hσ).2)]
    have hterm : ∀ p ∈ S,
        ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
          ((σ x).1, (σ y).1) ∈ S)).filter (fun σ => ((σ x).1, (σ y).1) = p), 1 =
        (F p₀).card := by
      intro p hp
      have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
          ((σ x).1, (σ y).1) ∈ S)).filter (fun σ => ((σ x).1, (σ y).1) = p) = F p := by
        ext σ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hp, h⟩
      rw [hfilt, ← Finset.card_eq_sum_ones]
      exact hfiber_eq p (hS hp) p₀ hp₀
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hXcount := hcount X hX
  have hallcount := hcount I₀.offDiag Finset.Subset.rfl
  have hall_univ : Finset.univ.filter (fun σ : Equiv.Perm {x : Fin n // x ∈ I₀} =>
      ((σ x).1, (σ y).1) ∈ I₀.offDiag) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_offDiag]
    exact ⟨(σ x).2, (σ y).2, fun h => hxy (σ.injective (Subtype.ext h))⟩
  rw [hall_univ, Finset.card_univ] at hallcount
  have hoff_card : I₀.offDiag.card = k * (k - 1) := by
    rw [Finset.offDiag_card, hI₀, Nat.mul_sub_one]
  rw [hoff_card] at hallcount
  rw [hXcount, hallcount]
  ring
theorem sum_triHits_le {n N k : ℕ} (hk : 2 ≤ k)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φA : Fin n → Fin N} {I₀ : Finset (Fin n)} (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    {X : Finset (Fin n × Fin n)} (hX_sub : X ⊆ I₀.offDiag)
    (hX_symm : ∀ u v, (u, v) ∈ X → (v, u) ∈ X)
    (hX_card : (X.card : ℝ) ≤ β * (k : ℝ) ^ 2) :
    open scoped Classical in
    ∑ τ : Equiv.Perm {x : Fin n // x ∈ I₀},
      ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0)
    ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) * (6 * β) := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hk_cast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hratio : 3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 6 * β := by
    rw [div_le_iff₀ hk_pos]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    have hβ0 : 0 ≤ β := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
      have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  have hreindex : ∀ σ : G,
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0) =
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X then rowWeight p c else 0) := by
    intro σ
    let eτ : Equiv.Perm G :=
      { toFun := fun τ => σ.symm.trans τ
        invFun := fun τ => σ.trans τ
        left_inv := fun τ => by ext z; simp
        right_inv := fun τ => by ext z; simp }
    rw [← Equiv.sum_comp eτ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Equiv.sum_comp (actRowEquiv φA I₀ hinj σ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    change (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
        then rowWeight p (actRow φA I₀ hinj σ c) else 0) = _
    rw [rowWeight_actRow p hinj σ c]
  have hmul_le :
      (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
        (if triHits φA I₀ c τ X then rowWeight p c else 0)) ≤
      (g : ℝ) * ((g : ℝ) * (6 * β)) := by
    have hlhs :
        (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          (if triHits φA I₀ c τ X then rowWeight p c else 0)) =
        ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0) := by
      calc
        (g : ℝ) * (∑ τ : G, ∑ c : Fin N → Option (Fin 3),
            (if triHits φA I₀ c τ X then rowWeight p c else 0))
          = ∑ _σ : G, ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ c τ X then rowWeight p c else 0) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ σ : G, ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) :=
              Finset.sum_congr rfl fun σ _ => hreindex σ
        _ = ∑ τ : G, ∑ σ : G, ∑ c : Fin N → Option (Fin 3),
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) := Finset.sum_comm
        _ = ∑ τ : G, ∑ c : Fin N → Option (Fin 3), ∑ σ : G,
              (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
                then rowWeight p c else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hlhs]
    have hinner : ∀ τ : G, ∀ c : Fin N → Option (Fin 3),
        ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0) ≤
          rowWeight p c * ((g : ℝ) * (6 * β)) := by
      intro τ c
      have hrw : 0 ≤ rowWeight p c := rowWeight_nonneg hp0 hp1 c
      by_cases htri : hasTriOn c (I₀.image φA)
      · obtain ⟨v0, hv0, hc0⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 0
        obtain ⟨v1, hv1, hc1⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 1
        obtain ⟨v2, hv2, hc2⟩ := pickColor_spec_of_hasTriOn (τ := τ) htri 2
        have h01 : v0 ≠ v1 := by
          intro h; rw [h, hc1] at hc0; simp at hc0
        have h02 : v0 ≠ v2 := by
          intro h; rw [h, hc2] at hc0; simp at hc0
        have h12 : v1 ≠ v2 := by
          intro h; rw [h, hc2] at hc1; simp at hc1
        let A01 : Finset G := Finset.univ.filter fun σ : G => ((σ v0).1, (σ v1).1) ∈ X
        let A02 : Finset G := Finset.univ.filter fun σ : G => ((σ v0).1, (σ v2).1) ∈ X
        let A12 : Finset G := Finset.univ.filter fun σ : G => ((σ v1).1, (σ v2).1) ∈ X
        have hsub_hit : Finset.univ.filter (fun σ : G =>
            triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X) ⊆
            A01 ∪ A02 ∪ A12 := by
          intro σ hσ
          rcases (Finset.mem_filter.mp hσ).2 with ⟨_, a, b, x, y, hx, hy, hxyX⟩
          rw [pickColor_actRow hinj σ τ c a] at hx
          rw [pickColor_actRow hinj σ τ c b] at hy
          have hpick : ∀ d : Fin 3, ∀ z : {x : Fin n // x ∈ I₀},
              (pickColor φA I₀ c τ d).map σ = some z →
              z = σ (match d with | 0 => v0 | 1 => v1 | 2 => v2) := by
            intro d z hz
            match d with
            | ⟨0, _⟩ =>
              change (pickColor φA I₀ c τ 0).map σ = some z at hz
              rw [hv0] at hz; exact (Option.some.inj hz).symm
            | ⟨1, _⟩ =>
              change (pickColor φA I₀ c τ 1).map σ = some z at hz
              rw [hv1] at hz; exact (Option.some.inj hz).symm
            | ⟨2, _⟩ =>
              change (pickColor φA I₀ c τ 2).map σ = some z at hz
              rw [hv2] at hz; exact (Option.some.inj hz).symm
          have hx' := hpick a x hx
          have hy' := hpick b y hy
          have hne_xy : x.1 ≠ y.1 := (Finset.mem_offDiag.mp (hX_sub hxyX)).2.2
          rw [hx', hy'] at hxyX hne_xy
          fin_cases a <;> fin_cases b
          · exact absurd rfl hne_xy
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩))
          · exact absurd rfl hne_xy
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyX⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_symm _ _ hxyX⟩)
          · exact absurd rfl hne_xy
        have hcard_union :
            (Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card ≤
            A01.card + A02.card + A12.card := by
          calc
            (Finset.univ.filter (fun σ : G =>
                triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card
              ≤ (A01 ∪ A02 ∪ A12).card := Finset.card_le_card hsub_hit
            _ ≤ (A01 ∪ A02).card + A12.card := Finset.card_union_le _ _
            _ ≤ A01.card + A02.card + A12.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hA01 : (A01.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v0 v1 h01 X hX_sub
          have hr : (A01.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hA02 : (A02.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v0 v2 h02 X hX_sub
          have hr : (A02.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hA12 : (A12.card : ℝ) = (X.card : ℝ) * (g : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h := card_perm_pair_mem hI₀ v1 v2 h12 X hX_sub
          have hr : (A12.card : ℝ) * ((k * (k - 1) : ℕ) : ℝ) = (X.card : ℝ) * (g : ℝ) := by
            exact_mod_cast h
          rw [hk_cast] at hr
          exact eq_div_of_mul_eq (ne_of_gt hk_pos) hr
        have hsum_eq :
            ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
              then rowWeight p c else 0) =
            ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) *
              rowWeight p c := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcard_real :
            ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) ≤
            (g : ℝ) * (6 * β) := by
          have hcast : ((Finset.univ.filter (fun σ : G =>
              triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X)).card : ℝ) ≤
              (A01.card : ℝ) + (A02.card : ℝ) + (A12.card : ℝ) := by
            exact_mod_cast hcard_union
          have h3eq : (A01.card : ℝ) + (A02.card : ℝ) + (A12.card : ℝ) =
              (g : ℝ) * (3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
            rw [hA01, hA02, hA12]
            ring
          have hmul : (g : ℝ) * (3 * (X.card : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤
              (g : ℝ) * (6 * β) :=
            mul_le_mul_of_nonneg_left hratio (le_of_lt hg_pos)
          linarith
        have := mul_le_mul_of_nonneg_right hcard_real hrw
        linarith
      · have hzero : ∀ σ : G,
            ¬ triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X := by
          intro σ hhit
          exact htri ((hasTriOn_actRow_iff hinj σ c).mp hhit.1)
        have hsum0 :
            ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
              then rowWeight p c else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => if_neg (hzero σ)
        rw [hsum0]
        have hβ0 : 0 ≤ β := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
          have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact mul_nonneg hrw (mul_nonneg (le_of_lt hg_pos) (by linarith))
    calc
      ∑ τ : G, ∑ c : Fin N → Option (Fin 3),
          ∑ σ : G, (if triHits φA I₀ (actRow φA I₀ hinj σ c) (σ.symm.trans τ) X
            then rowWeight p c else 0)
        ≤ ∑ τ : G, ∑ c : Fin N → Option (Fin 3), rowWeight p c * ((g : ℝ) * (6 * β)) := by
            refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun c _ => hinner τ c
      _ = ∑ _τ : G, (∑ c : Fin N → Option (Fin 3), rowWeight p c) * ((g : ℝ) * (6 * β)) := by
            refine Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      _ = (g : ℝ) * ((g : ℝ) * (6 * β)) := by
            simp_rw [sum_rowWeight p N, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
  exact le_of_mul_le_mul_left hmul_le hg_pos
open scoped Classical in
noncomputable def prefixX {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    Finset (Fin n × Fin n) :=
  closedOffDiag (pullSets φB (activeSets cB)) I₀ ∪
  closedOffDiag (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA) (π s.1)) I₀
theorem prefixX_subset_offDiag {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixX φA φB cB I₀ cA π t ⊆ I₀.offDiag := by
  intro p hp
  unfold prefixX at hp
  rcases Finset.mem_union.mp hp with h1 | h2
  · rw [mem_closedOffDiag] at h1
    exact Finset.mem_offDiag.mpr ⟨h1.1, h1.2.1, h1.2.2.1⟩
  · rw [mem_closedOffDiag] at h2
    exact Finset.mem_offDiag.mpr ⟨h2.1, h2.2.1, h2.2.2.1⟩
theorem prefixX_symm {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m)
    {u v : Fin n} (h : (u, v) ∈ prefixX φA φB cB I₀ cA π t) :
    (v, u) ∈ prefixX φA φB cB I₀ cA π t := by
  unfold prefixX at h ⊢
  rcases Finset.mem_union.mp h with h1 | h2
  · exact Finset.mem_union_left _ (closedOffDiag_symm h1)
  · exact Finset.mem_union_right _ (closedOffDiag_symm h2)
theorem prefixX_subset_all {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    (cA : Fin m → Fin N → Option (Fin 3)) (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixX φA φB cB I₀ cA π t ⊆
      closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀ := by
  unfold prefixX
  refine Finset.union_subset Finset.subset_union_right ?_
  refine Finset.Subset.trans ?_ Finset.subset_union_left
  exact closedOffDiag_mono_sets fun s => ⟨π s.1, Finset.Subset.rfl⟩
theorem prefixX_congr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n))
    {cA₁ cA₂ : Fin m → Fin N → Option (Fin 3)} (π : Equiv.Perm (Fin m)) (t : Fin m)
    (heq : ∀ s : Fin m, s < t → cA₁ (π s) = cA₂ (π s)) :
    prefixX φA φB cB I₀ cA₁ π t = prefixX φA φB cB I₀ cA₂ π t := by
  unfold prefixX
  congr 1
  have hfun : (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA₁) (π s.1)) =
      (fun s : {s : Fin m // s < t} => pullSets φA (activeSets cA₂) (π s.1)) := by
    funext s
    ext x
    simp [pullSets, activeSets, heq s.1 s.2]
  rw [hfun]
def stepGood {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n)) (β : ℝ) (k : ℕ)
    (cA : Fin m → Fin N → Option (Fin 3))
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀})
    (π : Equiv.Perm (Fin m)) (t : Fin m) : Prop :=
  ((prefixX φA φB cB I₀ cA π t).card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧
    triHits φA I₀ (cA (π t)) (τ (π t)) (prefixX φA φB cB I₀ cA π t)
theorem stepGood_congr {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3)) (I₀ : Finset (Fin n)) (β : ℝ) (k : ℕ)
    {cA₁ cA₂ : Fin m → Fin N → Option (Fin 3)}
    {τ₁ τ₂ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀}}
    (π : Equiv.Perm (Fin m)) (t : Fin m)
    (heqC : ∀ s : Fin m, s ≤ t → cA₁ (π s) = cA₂ (π s))
    (heqT : τ₁ (π t) = τ₂ (π t)) :
    stepGood φA φB cB I₀ β k cA₁ τ₁ π t ↔ stepGood φA φB cB I₀ β k cA₂ τ₂ π t := by
  unfold stepGood
  have hp : prefixX φA φB cB I₀ cA₁ π t = prefixX φA φB cB I₀ cA₂ π t :=
    prefixX_congr φA φB cB I₀ π t (fun s hs => heqC s (le_of_lt hs))
  rw [hp, heqC t le_rfl, heqT]
theorem exists_witness_of_mem_QA {n N m k : ℕ}
    {φA φB : Fin n → Fin N} {cA cB : Fin m → Fin N → Option (Fin 3)}
    {I₀ : Finset (Fin n)} {β : ℝ}
    (hcf : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3)
    (hclosed : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2)
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀})
    {j : Fin m} (hj : j ∈ QA cA (I₀.image φA)) :
    ∃ W : Finset (Fin m), j ∉ W ∧ W.card ≤ 2 ∧
      ∀ π : Equiv.Perm (Fin m),
        (∀ w ∈ W, π.symm w < π.symm j) →
        stepGood φA φB cB I₀ β k cA τ π (π.symm j) := by
  have htri : hasTriOn (cA j) (I₀.image φA) := (Finset.mem_filter.mp hj).2
  obtain ⟨v0, hv0, hc0⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 0
  obtain ⟨v1, hv1, hc1⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 1
  obtain ⟨v2, hv2, hc2⟩ := pickColor_spec_of_hasTriOn (τ := τ j) htri 2
  have h01 : v0.1 ≠ v1.1 := by
    intro h; rw [h, hc1] at hc0; simp at hc0
  have h02 : v0.1 ≠ v2.1 := by
    intro h; rw [h, hc2] at hc0; simp at hc0
  have h12 : v1.1 ≠ v2.1 := by
    intro h; rw [h, hc2] at hc1; simp at hc1
  let S3 : Finset (Fin n) := {v0.1, v1.1, v2.1}
  have hS3_sub : (S3 : Set (Fin n)) ⊆ (I₀ : Set (Fin n)) := by
    intro u hu
    simp only [S3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact v0.2
    · exact v1.2
    · exact v2.2
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hnot_clique : ¬ (msvGraph φA φB cA cB).IsNClique 3 S3 := hcf hS3_sub
  have hmissing :
      ∃ a b : Fin 3, ∃ x y : {x : Fin n // x ∈ I₀},
        pickColor φA I₀ (cA j) (τ j) a = some x ∧
        pickColor φA I₀ (cA j) (τ j) b = some y ∧
        jAdj φA φB cA cB (Sum.inl j) x.1 y.1 ∧
        ¬ (msvGraph φA φB cA cB).Adj x.1 y.1 := by
    by_contra hall
    push Not at hall
    apply hnot_clique
    refine ⟨?_, hS3_card⟩
    intro u hu v hv huv
    have h01_adj : (msvGraph φA φB cA cB).Adj v0.1 v1.1 :=
      hall 0 1 v0 v1 hv0 hv1 ⟨0, 1, hc0, hc1, by decide⟩
    have h02_adj : (msvGraph φA φB cA cB).Adj v0.1 v2.1 :=
      hall 0 2 v0 v2 hv0 hv2 ⟨0, 2, hc0, hc2, by decide⟩
    have h12_adj : (msvGraph φA φB cA cB).Adj v1.1 v2.1 :=
      hall 1 2 v1 v2 hv1 hv2 ⟨1, 2, hc1, hc2, by decide⟩
    simp only [S3, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact h01_adj
    · exact h02_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h01_adj
    · exact absurd rfl huv
    · exact h12_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h02_adj
    · exact (msvGraph φA φB cA cB).symm.symm _ _ h12_adj
    · exact absurd rfl huv
  obtain ⟨a, b, x, y, hx, hy, hjAdj, hdel⟩ := hmissing
  have hne : x.1 ≠ y.1 := jAdj_ne hjAdj
  have hprefix_card : ∀ π : Equiv.Perm (Fin m),
      ((prefixX φA φB cB I₀ cA π (π.symm j)).card : ℝ) ≤ β * (k : ℝ) ^ 2 := by
    intro π
    have hle : (prefixX φA φB cB I₀ cA π (π.symm j)).card ≤
        (closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
          closedOffDiag (pullSets φB (activeSets cB)) I₀).card :=
      Finset.card_le_card (prefixX_subset_all φA φB cB I₀ cA π (π.symm j))
    exact le_trans (by exact_mod_cast hle) hclosed
  have hmem_to_step : ∀ π : Equiv.Perm (Fin m),
      (x.1, y.1) ∈ prefixX φA φB cB I₀ cA π (π.symm j) →
      stepGood φA φB cB I₀ β k cA τ π (π.symm j) := by
    intro π hxyP
    refine ⟨hprefix_card π, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨htri, a, b, x, y, hx, hy, hxyP⟩
  rcases deleted_A_edge_witness hjAdj hdel with
    ⟨l, hxl, hyl⟩ |
    ⟨j', hj'ne, hxj', hyj'⟩ |
    ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩ |
    ⟨j1, j2, hj1ne, hj2ne, _, z, hxj1, hzj1, hzj2, hyj2⟩
  ·
    refine ⟨∅, by simp, by simp, fun π _ => hmem_to_step π ?_⟩
    rw [← pullSets_activeSets_inr φA φB cA cB l] at hxl hyl
    exact Finset.mem_union_left _ (mem_closedOffDiag_of_mem_same x.2 y.2 hne hxl hyl)
  ·
    refine ⟨{j'}, by simp [hj'ne.symm], by simp, fun π hord => hmem_to_step π ?_⟩
    have hj'lt : π.symm j' < π.symm j := hord j' (Finset.mem_singleton_self j')
    rw [← pullSets_activeSets_inl φA φB cA cB j'] at hxj' hyj'
    refine Finset.mem_union_right _
      (mem_closedOffDiag_of_mem_same (α := ⟨π.symm j', hj'lt⟩) x.2 y.2 hne ?_ ?_)
    · simpa [Equiv.apply_symm_apply] using hxj'
    · simpa [Equiv.apply_symm_apply] using hyj'
  ·
    refine ⟨∅, by simp, by simp, fun π _ => hmem_to_step π ?_⟩
    rw [← pullSets_activeSets_inr φA φB cA cB l1] at hxl1 hzl1
    rw [← pullSets_activeSets_inr φA φB cA cB l2] at hzl2 hyl2
    exact Finset.mem_union_left _ (mem_closedOffDiag_of_two_step x.2 y.2 hne hxl1 hzl1 hzl2 hyl2)
  ·
    refine ⟨{j1, j2}, ?_, ?_, fun π hord => hmem_to_step π ?_⟩
    · simp [hj1ne.symm, hj2ne.symm]
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · have hj1lt : π.symm j1 < π.symm j := hord j1 (by simp)
      have hj2lt : π.symm j2 < π.symm j := hord j2 (by simp)
      rw [← pullSets_activeSets_inl φA φB cA cB j1] at hxj1 hzj1
      rw [← pullSets_activeSets_inl φA φB cA cB j2] at hzj2 hyj2
      refine Finset.mem_union_right _
        (mem_closedOffDiag_of_two_step (z := z) (α := ⟨π.symm j1, hj1lt⟩) (β := ⟨π.symm j2, hj2lt⟩)
          x.2 y.2 hne ?_ ?_ ?_ ?_)
      · simpa [Equiv.apply_symm_apply] using hxj1
      · simpa [Equiv.apply_symm_apply] using hzj1
      · simpa [Equiv.apply_symm_apply] using hzj2
      · simpa [Equiv.apply_symm_apply] using hyj2
theorem card_perm_after_ge {m : ℕ} (j : Fin m) (W : Finset (Fin m))
    (hjW : j ∉ W) (hW : W.card ≤ 2) :
    Fintype.card (Equiv.Perm (Fin m)) ≤
      3 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
        ∀ w ∈ W, π.symm w < π.symm j)).card := by
  let U : Finset (Fin m) := insert j W
  have hU_card : U.card ≤ 3 := by
    rw [Finset.card_insert_of_notMem hjW]
    omega
  let A : Fin m → Finset (Equiv.Perm (Fin m)) := fun u =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ w ∈ U, w ≠ u → π.symm w < π.symm u)
  have hAj : A j = Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
      ∀ w ∈ W, π.symm w < π.symm j) := by
    ext π
    simp only [A, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h w hw
      have hne : w ≠ j := fun hEq => hjW (hEq ▸ hw)
      exact h w (Or.inr hw) hne
    · intro h w hw hne
      rcases hw with rfl | hw
      · exact absurd rfl hne
      · exact h w hw
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin m))) ⊆ U.biUnion A := by
    intro π _
    have hUne : (U.image π.symm).Nonempty :=
      ⟨π.symm j, Finset.mem_image_of_mem π.symm (Finset.mem_insert_self j W)⟩
    have hM_mem := Finset.max'_mem (U.image π.symm) hUne
    rcases Finset.mem_image.mp hM_mem with ⟨u, huU, huEq⟩
    refine Finset.mem_biUnion.mpr ⟨u, huU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro w hwU hwu
    have hle : π.symm w ≤ (U.image π.symm).max' hUne :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem π.symm hwU)
    rw [← huEq] at hle
    exact lt_of_le_of_ne hle (fun hEq => hwu (π.symm.injective hEq))
  have hcard_eq : ∀ u ∈ U, (A u).card = (A j).card := by
    intro u huU
    let sw : Equiv.Perm (Fin m) := Equiv.swap j u
    have hswU : ∀ w ∈ U, sw w ∈ U := by
      intro w hw
      by_cases hwj : w = j
      · subst hwj; dsimp only [sw]; rw [Equiv.swap_apply_left]; exact huU
      · by_cases hwu : w = u
        · subst hwu; dsimp only [sw]; rw [Equiv.swap_apply_right]; exact Finset.mem_insert_self j W
        · rw [Equiv.swap_apply_of_ne_of_ne hwj hwu]; exact hw
    refine Finset.card_nbij (fun π => π.trans sw) ?_ ?_ ?_
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwU hwj => ?_⟩
      have hsw_ne : sw w ≠ u := by
        intro hEq
        apply hwj
        have : sw w = sw j := hEq.trans (Equiv.swap_apply_left j u).symm
        exact sw.injective this
      have hlt := hπ' (sw w) (hswU w hwU) hsw_ne
      simpa [sw, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hlt
    · intro π₁ _ π₂ _ hEq
      apply Equiv.ext
      intro z
      apply sw.injective
      exact congrArg (fun e => e z) hEq
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine ⟨π.trans sw, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwU hwu => ?_⟩
        have hsw_ne : sw w ≠ j := by
          intro hEq
          apply hwu
          have : sw w = sw u := hEq.trans (Equiv.swap_apply_right j u).symm
          exact sw.injective this
        have hlt := hπ' (sw w) (hswU w hwU) hsw_ne
        simpa [sw, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right] using hlt
      · ext z
        simp [sw]
  calc
    Fintype.card (Equiv.Perm (Fin m))
      = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := (Finset.card_univ).symm
    _ ≤ (U.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ U, (A u).card := Finset.card_biUnion_le
    _ = ∑ _u ∈ U, (A j).card := Finset.sum_congr rfl hcard_eq
    _ = U.card * (A j).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * (A j).card := Nat.mul_le_mul_right _ hU_card
    _ = 3 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
          ∀ w ∈ W, π.symm w < π.symm j)).card := by rw [hAj]
theorem card_perm_many_stepGood_ge {n N m k : ℕ} (hm : 12 ≤ m)
    {φA φB : Fin n → Fin N} {cA cB : Fin m → Fin N → Option (Fin 3)}
    {I₀ : Finset (Fin n)} {β : ℝ}
    (hcf : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3)
    (hclosed : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2)
    (hQA : m / 2 < (QA cA (I₀.image φA)).card)
    (τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀}) :
    open scoped Classical in
    Fintype.card (Equiv.Perm (Fin m)) ≤
      12 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
        m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t)).card)).card := by
  classical
  let Y : Equiv.Perm (Fin m) → ℕ := fun π =>
    (Finset.univ.filter (fun t : Fin m => stepGood φA φB cB I₀ β k cA τ π t)).card
  let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
  let K : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => m / 12 ≤ Y π)).card
  have hsum_ge : (QA cA (I₀.image φA)).card * P ≤ 3 * ∑ π : Equiv.Perm (Fin m), Y π := by
    have hY_sum : ∑ π : Equiv.Perm (Fin m), Y π =
        ∑ j : Fin m, ∑ π : Equiv.Perm (Fin m),
          (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
      have h1 : ∀ π : Equiv.Perm (Fin m),
          Y π = ∑ j : Fin m, (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
        intro π
        dsimp only [Y]
        rw [Finset.card_filter]
        exact (Equiv.sum_comp π.symm (fun t =>
          if stepGood φA φB cB I₀ β k cA τ π t then 1 else 0)).symm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hY_sum, Finset.mul_sum]
    have hQA_le : ∑ j ∈ QA cA (I₀.image φA), P ≤
        ∑ j ∈ QA cA (I₀.image φA),
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨W, hjW, hW, hgood⟩ := exists_witness_of_mem_QA hcf hclosed τ hj
      have hperm := card_perm_after_ge j W hjW hW
      have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
          ∀ w ∈ W, π.symm w < π.symm j) ⊆
          Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
            stepGood φA φB cB I₀ β k cA τ π (π.symm j)) := by
        intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood π (Finset.mem_filter.mp hπ).2⟩
      have hcard_le := Finset.card_le_card hsub
      conv_rhs at hcard_le => rw [Finset.card_filter]
      exact le_trans hperm (Nat.mul_le_mul_left 3 hcard_le)
    have hsub_all : ∑ j ∈ QA cA (I₀.image φA),
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) ≤
        ∑ j : Fin m,
          3 * ∑ π : Equiv.Perm (Fin m),
            (if stepGood φA φB cB I₀ β k cA τ π (π.symm j) then 1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc
      (QA cA (I₀.image φA)).card * P
        = ∑ _j ∈ QA cA (I₀.image φA), P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := le_trans hQA_le hsub_all
  have hsum_le : 12 * ∑ π : Equiv.Perm (Fin m), Y π ≤ P * m + K * (12 * m) := by
    rw [Finset.mul_sum]
    have hpt : ∀ π : Equiv.Perm (Fin m),
        12 * Y π ≤ m + (if m / 12 ≤ Y π then 12 * m else 0) := by
      intro π
      have hYle : Y π ≤ m := by
        simpa [Y] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t))
      split_ifs with h
      · omega
      · omega
    calc
      ∑ π : Equiv.Perm (Fin m), 12 * Y π
        ≤ ∑ π : Equiv.Perm (Fin m), (m + (if m / 12 ≤ Y π then 12 * m else 0)) :=
          Finset.sum_le_sum fun π _ => hpt π
      _ = (∑ _π : Equiv.Perm (Fin m), m) +
          (∑ π : Equiv.Perm (Fin m), if m / 12 ≤ Y π then 12 * m else 0) :=
          Finset.sum_add_distrib
      _ = P * m + K * (12 * m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h2m : 2 * m ≤ 4 * (QA cA (I₀.image φA)).card := by omega
  have h12 : 2 * m * P ≤ P * m + K * (12 * m) := by
    calc
      2 * m * P
        ≤ 4 * (QA cA (I₀.image φA)).card * P := Nat.mul_le_mul_right P h2m
      _ = 4 * ((QA cA (I₀.image φA)).card * P) := by ring
      _ ≤ 4 * (3 * ∑ π : Equiv.Perm (Fin m), Y π) := Nat.mul_le_mul_left 4 hsum_ge
      _ = 12 * ∑ π : Equiv.Perm (Fin m), Y π := by ring
      _ ≤ P * m + K * (12 * m) := hsum_le
  have hm_pos : 0 < m := by omega
  have hcancel : m * P ≤ m * (12 * K) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hcancel hm_pos
def splitAt {m : ℕ} {α : Type*} (j₀ : Fin m) :
    (Fin m → α) ≃ α × ({i : Fin m // i ≠ j₀} → α) where
  toFun f := (f j₀, fun i => f i.1)
  invFun p i := if h : i = j₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = j₀
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext
    · simp
    · rename_i i
      simp [i.2]
theorem sum_all_stepGood_le {n N m k : ℕ} (hk : 2 ≤ k)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (π : Equiv.Perm (Fin m)) :
    ∀ s : ℕ, s ≤ m →
      ∀ R : Finset (Fin m), (∀ t ∈ R, t.val < s) →
        open scoped Classical in
        ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀},
            (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
        ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) ^ m * (6 * β) ^ R.card := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  intro s
  induction s with
  | zero =>
    intro _ R hR
    have hR0 : R = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      exact Nat.not_lt_zero t.val (hR t ht)
    subst hR0
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Finset.card_empty, pow_zero, mul_one]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_matWeight p m N, mul_one]
    push_cast
    exact le_rfl
  | succ s ih =>
    intro hsm R hR
    let t₀ : Fin m := ⟨s, by omega⟩
    by_cases ht₀ : t₀ ∈ R
    · let R' : Finset (Fin m) := R.erase t₀
      have hR'_lt : ∀ t ∈ R', t.val < s := by
        intro t ht
        have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
        have hlt : t.val < s + 1 := hR t (Finset.mem_of_mem_erase ht)
        have hval_ne : t.val ≠ s := fun h => hne (Fin.ext h)
        omega
      have hR_card : R.card = R'.card + 1 := (Finset.card_erase_add_one ht₀).symm
      let j₀ : Fin m := π t₀
      let defaultRow : Fin N → Option (Fin 3) := fun _ => none
      let defaultPerm : G := Equiv.refl _
      have hsplit_lhs :
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) =
          ∑ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
            ∑ τRest : {i : Fin m // i ≠ j₀} → G,
              ∑ r : Fin N → Option (Fin 3),
                ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cRest _ => ?_
        have hinner : ∀ r : Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k ((splitAt j₀).symm (r, cRest)) τ π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
            ∑ τRest : {i : Fin m // i ≠ j₀} → G, ∑ τ₀ : G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
          intro r
          rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        simp_rw [hinner]
        exact Finset.sum_comm
      have hsplit_rhs :
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) =
          ∑ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
            ∑ τRest : {i : Fin m // i ≠ j₀} → G,
              ∑ r : Fin N → Option (Fin 3),
                ∑ τ₀ : G,
                  (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cRest _ => ?_
        have hinner : ∀ r : Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k ((splitAt j₀).symm (r, cRest)) τ π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
            ∑ τRest : {i : Fin m // i ≠ j₀} → G, ∑ τ₀ : G,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
          intro r
          rw [← Equiv.sum_comp (splitAt j₀).symm, Fintype.sum_prod_type_right]
        simp_rw [hinner]
        exact Finset.sum_comm
      have hinner_le :
          ∀ cRest : {i : Fin m // i ≠ j₀} → (Fin N → Option (Fin 3)),
          ∀ τRest : {i : Fin m // i ≠ j₀} → G,
          ∑ r : Fin N → Option (Fin 3),
            ∑ τ₀ : G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0)
          ≤ (6 * β) *
            ∑ r : Fin N → Option (Fin 3),
              ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
        intro cRest τRest
        let cRef := (splitAt j₀).symm (defaultRow, cRest)
        let τRef := (splitAt j₀).symm (defaultPerm, τRest)
        let X₀ : Finset (Fin n × Fin n) := prefixX φA φB cB I₀ cRef π t₀
        let restW : ℝ := ∏ i ∈ Finset.univ.erase j₀, rowWeight p (cRef i)
        have hrestW_nn : 0 ≤ restW :=
          Finset.prod_nonneg fun i _ => rowWeight_nonneg hp0 hp1 (cRef i)
        have hmat_factor : ∀ r : Fin N → Option (Fin 3),
            matWeight p ((splitAt j₀).symm (r, cRest)) = rowWeight p r * restW := by
          intro r
          unfold matWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hj0 : (splitAt j₀).symm (r, cRest) j₀ = r := by simp [splitAt]
          rw [hj0]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
          simp [cRef, splitAt, hne]
        have hprefix_indep : ∀ r : Fin N → Option (Fin 3),
            prefixX φA φB cB I₀ ((splitAt j₀).symm (r, cRest)) π t₀ = X₀ := by
          intro r
          refine prefixX_congr φA φB cB I₀ π t₀ fun u hu => ?_
          have hne : π u ≠ j₀ := fun hEq => ne_of_lt hu (π.injective hEq)
          simp [cRef, splitAt, hne]
        have hR'_indep : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
            (∀ t ∈ R', stepGood φA φB cB I₀ β k
              ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
            (∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t) := by
          intro r τ₀
          refine forall₂_congr fun t ht => ?_
          have ht_lt : t < t₀ := Fin.mk_lt_mk.mpr (hR'_lt t ht)
          refine stepGood_congr φA φB cB I₀ β k π t (fun u hu => ?_) ?_
          · have hult : u < t₀ := lt_of_le_of_lt hu ht_lt
            have hne : π u ≠ j₀ := fun hEq => ne_of_lt hult (π.injective hEq)
            simp [cRef, splitAt, hne]
          · have hne : π t ≠ j₀ := fun hEq => ne_of_lt ht_lt (π.injective hEq)
            simp [τRef, splitAt, hne]
        have hR_iff : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
            (∀ t ∈ R, stepGood φA φB cB I₀ β k
              ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
            ((∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t) ∧
              ((X₀.card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧ triHits φA I₀ r τ₀ X₀)) := by
          intro r τ₀
          have hmem_R : ∀ t : Fin m, t ∈ R ↔ t = t₀ ∨ t ∈ R' := by
            intro t
            simp only [R', Finset.mem_erase]
            constructor
            · intro ht; by_cases h : t = t₀ <;> simp [h, ht]
            · rintro (rfl | ⟨_, ht⟩); exact ht₀; exact ht
          have hsplit_all :
              (∀ t ∈ R, stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ↔
              (∀ t ∈ R', stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t) ∧
              stepGood φA φB cB I₀ β k
                ((splitAt j₀).symm (r, cRest)) ((splitAt j₀).symm (τ₀, τRest)) π t₀ := by
            constructor
            · intro h
              exact ⟨fun t ht => h t (Finset.mem_of_mem_erase ht), h t₀ ht₀⟩
            · rintro ⟨h1, h2⟩ t ht
              rcases (hmem_R t).mp ht with rfl | ht'
              · exact h2
              · exact h1 t ht'
          rw [hsplit_all, hR'_indep r τ₀]
          unfold stepGood
          have hr0 : (splitAt j₀).symm (r, cRest) (π t₀) = r := by
            change (splitAt j₀).symm (r, cRest) j₀ = r; simp [splitAt]
          have hτ0 : (splitAt j₀).symm (τ₀, τRest) (π t₀) = τ₀ := by
            change (splitAt j₀).symm (τ₀, τRest) j₀ = τ₀; simp [splitAt]
          rw [hprefix_indep r, hr0, hτ0]
        by_cases hPrest : ∀ t ∈ R', stepGood φA φB cB I₀ β k cRef τRef π t
        ·
          have hrhs_eq :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
              restW * (g : ℝ) := by
            have hterm : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                rowWeight p r * restW := by
              intro r τ₀
              rw [if_pos ((hR'_indep r τ₀).mpr hPrest), hmat_factor r]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.sum_mul, sum_rowWeight p N, one_mul]
            ring
          rw [hrhs_eq]
          by_cases hXcard : (X₀.card : ℝ) ≤ β * (k : ℝ) ^ 2
          · have hlhs_eq :
                ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                restW * ∑ τ₀ : G, ∑ r : Fin N → Option (Fin 3),
                  (if triHits φA I₀ r τ₀ X₀ then rowWeight p r else 0) := by
              have hterm : ∀ r : Fin N → Option (Fin 3), ∀ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) =
                  restW * (if triHits φA I₀ r τ₀ X₀ then rowWeight p r else 0) := by
                intro r τ₀
                simp only [hR_iff r τ₀]
                rw [hmat_factor r]
                by_cases hhit : triHits φA I₀ r τ₀ X₀
                · rw [if_pos ⟨hPrest, hXcard, hhit⟩, if_pos hhit]
                  ring
                · rw [if_neg (fun h => hhit h.2.2), if_neg hhit, mul_zero]
              simp_rw [hterm]
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
            rw [hlhs_eq]
            have hstep := sum_triHits_le hk hp0 hp1 hI₀ hinj
              (prefixX_subset_offDiag φA φB cB I₀ cRef π t₀)
              (fun _ _ h => prefixX_symm φA φB cB I₀ cRef π t₀ h) hXcard
            have hmul := mul_le_mul_of_nonneg_left hstep hrestW_nn
            linarith
          · have hlhs_zero :
                ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                  (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                      ((splitAt j₀).symm (r, cRest))
                      ((splitAt j₀).symm (τ₀, τRest)) π t
                    then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
              simp only [hR_iff r τ₀, hXcard, false_and, and_false, ↓reduceIte]
            rw [hlhs_zero]
            exact mul_nonneg (by linarith) (mul_nonneg hrestW_nn (Nat.cast_nonneg g))
        · have hlhs_zero :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
            simp only [hR_iff r τ₀, hPrest, false_and, ↓reduceIte]
          have hrhs_zero :
              ∑ r : Fin N → Option (Fin 3), ∑ τ₀ : G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                    ((splitAt j₀).symm (r, cRest))
                    ((splitAt j₀).symm (τ₀, τRest)) π t
                  then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun τ₀ _ => ?_
            rw [if_neg (mt (hR'_indep r τ₀).mp hPrest)]
          rw [hlhs_zero, hrhs_zero, mul_zero]
      have hih := ih (by omega) R' hR'_lt
      calc
        ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → G,
            (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
          = ∑ cRest, ∑ τRest, ∑ r, ∑ τ₀,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := hsplit_lhs
        _ ≤ ∑ cRest, ∑ τRest, (6 * β) * ∑ r, ∑ τ₀,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) :=
              Finset.sum_le_sum fun cRest _ => Finset.sum_le_sum fun τRest _ =>
                hinner_le cRest τRest
        _ = (6 * β) * ∑ cRest, ∑ τRest, ∑ r, ∑ τ₀,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k
                  ((splitAt j₀).symm (r, cRest))
                  ((splitAt j₀).symm (τ₀, τRest)) π t
                then matWeight p ((splitAt j₀).symm (r, cRest)) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cRest _ => (Finset.mul_sum _ _ _).symm
        _ = (6 * β) * ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ τ : Fin m → G,
                (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) := by
              rw [hsplit_rhs]
        _ ≤ (6 * β) * ((g : ℝ) ^ m * (6 * β) ^ R'.card) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
        _ = (g : ℝ) ^ m * (6 * β) ^ R.card := by
              rw [hR_card, pow_succ]
              ring
    · refine ih (by omega) R fun t ht => ?_
      have hlt : t.val < s + 1 := hR t ht
      have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
      have hval_ne : t.val ≠ s := fun h => hne (Fin.ext h)
      omega
theorem sum_many_stepGood_le {n N m k : ℕ} (hk : 2 ≤ k) (hm : 12 ≤ m)
    {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (π : Equiv.Perm (Fin m)) :
    open scoped Classical in
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      ∑ τ : Fin m → Equiv.Perm {x : Fin n // x ∈ I₀},
        (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
            stepGood φA φB cB I₀ β k cA τ π t)).card
          then matWeight p cA else 0)
    ≤ (Fintype.card (Equiv.Perm {x : Fin n // x ∈ I₀}) : ℝ) ^ m *
        (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
  classical
  let G := Equiv.Perm {x : Fin n // x ∈ I₀}
  let g : ℕ := Fintype.card G
  let r : ℕ := m / 12
  have hr1 : 1 ≤ r := by omega
  have hpoint : ∀ cA : Fin m → Fin N → Option (Fin 3), ∀ τ : Fin m → G,
      (if r ≤ (Finset.univ.filter (fun t : Fin m =>
          stepGood φA φB cB I₀ β k cA τ π t)).card
        then matWeight p cA else 0) ≤
      ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) := by
    intro cA τ
    have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
    split_ifs with hcard
    · obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard
      have hRmem : R ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩
      have hRall : ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t :=
        fun t ht => (Finset.mem_filter.mp (hRsub ht)).2
      calc
        matWeight p cA
          = (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
            (if_pos hRall).symm
        _ ≤ ∑ R' ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              (if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
            Finset.single_le_sum
              (f := fun R' => if ∀ t ∈ R', stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0)
              (fun _ _ => by split_ifs <;> linarith) hRmem
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  have hchoose := choose_le_mul_div_pow m r hr1
  calc
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      ∑ τ : Fin m → G,
        (if r ≤ (Finset.univ.filter (fun t : Fin m =>
            stepGood φA φB cB I₀ β k cA τ π t)).card
          then matWeight p cA else 0)
      ≤ ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ τ : Fin m → G,
            ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_le_sum fun cA _ => Finset.sum_le_sum fun τ _ => hpoint cA τ
    _ = ∑ cA : Fin m → Fin N → Option (Fin 3),
          ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ∑ cA : Fin m → Fin N → Option (Fin 3),
            ∑ τ : Fin m → G,
              (if ∀ t ∈ R, stepGood φA φB cB I₀ β k cA τ π t then matWeight p cA else 0) :=
        Finset.sum_comm
    _ ≤ ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (g : ℝ) ^ m * (6 * β) ^ r := by
        refine Finset.sum_le_sum fun R hR => ?_
        have hRcard : R.card = r := (Finset.mem_powersetCard.mp hR).2
        rw [← hRcard]
        exact sum_all_stepGood_le hk hp0 hp1 hβ φA φB cB I₀ hI₀ hinj π m le_rfl R
          (fun t _ => t.isLt)
    _ = (m.choose r : ℝ) * ((g : ℝ) ^ m * (6 * β) ^ r) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (Real.exp 1 * (m : ℝ) / (r : ℝ)) ^ r * ((g : ℝ) ^ m * (6 * β) ^ r) :=
        mul_le_mul_of_nonneg_right hchoose
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg g) m) (pow_nonneg (by linarith) r))
    _ = (g : ℝ) ^ m * (Real.exp 1 * (m : ℝ) / (r : ℝ) * (6 * β)) ^ r := by
        rw [mul_pow]
        ring
theorem prob_closed_and_triangleFree_le
    {n N m k : ℕ} (hk : 2 ≤ k) (hm : 12 ≤ m)
    {p q β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hβ : 0 ≤ β)
    (φA φB : Fin n → Fin N)
    (cB : Fin m → Fin N → Option (Fin 3))
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k)
    (hinj : Set.InjOn φA (I₀ : Set (Fin n)))
    (hmiss : 3 * (1 - p / 3) ^ k ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2)) :
    open scoped Classical in
    ∑ cA : Fin m → Fin N → Option (Fin 3),
      (if (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
        then matWeight p cA else 0)
    ≤ Real.exp (-(m : ℝ)) +
      12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
  classical
  let T : Finset (Fin N) := I₀.image φA
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injOn hinj, hI₀]
  let Good : (Fin m → Fin N → Option (Fin 3)) → Prop := fun cA =>
    (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2 ∧
    m / 2 < (QA cA T).card
  have hsplit :
      ∑ cA : Fin m → Fin N → Option (Fin 3),
        (if (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
            ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
              closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
          then matWeight p cA else 0)
      ≤ (∑ cA : Fin m → Fin N → Option (Fin 3),
            (if (QA cA T).card ≤ m / 2 then matWeight p cA else 0)) +
        (∑ cA : Fin m → Fin N → Option (Fin 3),
            (if Good cA then matWeight p cA else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun cA _ => ?_
    have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
    by_cases hqa : (QA cA T).card ≤ m / 2
    · by_cases hmain : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
      · have hnotG : ¬ Good cA := fun hG => not_lt_of_ge hqa hG.2.2
        simp [hmain, hqa, hnotG]
      · simp only [hmain, ↓reduceIte, hqa]
        split_ifs <;> linarith
    · have hgt : m / 2 < (QA cA T).card := lt_of_not_ge hqa
      by_cases hmain : (msvGraph φA φB cA cB).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
          ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
            closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
      · have hG : Good cA := ⟨hmain.1, hmain.2, hgt⟩
        simp [hmain, hqa, hG]
      · have hnotG : ¬ Good cA := fun hG => hmain ⟨hG.1, hG.2.1⟩
        simp [hmain, hqa, hnotG]
  have hpart1 :
      ∑ cA : Fin m → Fin N → Option (Fin 3),
        (if (QA cA T).card ≤ m / 2 then matWeight p cA else 0) ≤ Real.exp (-(m : ℝ)) := by
    refine prob_QA_small_le hp0 hp1 hq0 hq1 T ?_ hq_exp
    rwa [hT_card]
  have hpart2 :
      ∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0) ≤
        12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
    let G := Equiv.Perm {x : Fin n // x ∈ I₀}
    let g : ℕ := Fintype.card G
    let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
    have hgmP_pos : (0 : ℝ) < (g : ℝ) ^ m * (P : ℝ) := by
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
      have hP_pos : (0 : ℝ) < (P : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
      exact mul_pos (pow_pos hg_pos m) hP_pos
    have hmul :
        ((g : ℝ) ^ m * (P : ℝ)) *
          (∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0)) ≤
        ((g : ℝ) ^ m * (P : ℝ)) *
          (12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) := by
      calc
        ((g : ℝ) ^ m * (P : ℝ)) *
            (∑ cA : Fin m → Fin N → Option (Fin 3), (if Good cA then matWeight p cA else 0))
          = ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ _τ : Fin m → G, (if Good cA then (P : ℝ) * matWeight p cA else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun cA _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
              split_ifs <;> push_cast <;> ring
        _ ≤ ∑ cA : Fin m → Fin N → Option (Fin 3),
              ∑ τ : Fin m → G,
                12 * ∑ π : Equiv.Perm (Fin m),
                  (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                      stepGood φA φB cB I₀ β k cA τ π t)).card
                    then matWeight p cA else 0) := by
              refine Finset.sum_le_sum fun cA _ => Finset.sum_le_sum fun τ _ => ?_
              have hnn : 0 ≤ matWeight p cA := matWeight_nonneg hp0 hp1 cA
              split_ifs with hG
              · have hrm := card_perm_many_stepGood_ge hm hG.1 hG.2.1 hG.2.2 τ
                have hrmR : (P : ℝ) ≤
                    12 * ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                      m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                        stepGood φA φB cB I₀ β k cA τ π t)).card)).card : ℝ) := by
                  exact_mod_cast hrm
                have hsum_eq :
                    ∑ π : Equiv.Perm (Fin m),
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) =
                    ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
                      m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                        stepGood φA φB cB I₀ β k cA τ π t)).card)).card : ℝ) *
                      matWeight p cA := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                rw [hsum_eq]
                have := mul_le_mul_of_nonneg_right hrmR hnn
                linarith
              · exact mul_nonneg (by norm_num)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        _ = 12 * ∑ π : Equiv.Perm (Fin m),
              ∑ cA : Fin m → Fin N → Option (Fin 3),
                ∑ τ : Fin m → G,
                  (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                      stepGood φA φB cB I₀ β k cA τ π t)).card
                    then matWeight p cA else 0) := by
              have h1 : ∀ cA : Fin m → Fin N → Option (Fin 3),
                  ∑ τ : Fin m → G,
                    12 * ∑ π : Equiv.Perm (Fin m),
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) =
                  12 * ∑ π : Equiv.Perm (Fin m),
                    ∑ τ : Fin m → G,
                      (if m / 12 ≤ (Finset.univ.filter (fun t : Fin m =>
                          stepGood φA φB cB I₀ β k cA τ π t)).card
                        then matWeight p cA else 0) := by
                intro cA
                rw [← Finset.mul_sum, Finset.sum_comm]
              simp_rw [h1]
              rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 12 * ∑ _π : Equiv.Perm (Fin m),
              (g : ℝ) ^ m *
                (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) (by norm_num)
              exact sum_many_stepGood_le hk hm hp0 hp1 hβ φA φB cB I₀ hI₀ hinj π
        _ = ((g : ℝ) ^ m * (P : ℝ)) *
              (12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
    exact le_of_mul_le_mul_left hmul hgmP_pos
  linarith
def boolMatWeight {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) : ℝ :=
  ∏ i : Fin m, ∏ u : Fin N, if M i u then p else 1 - p
lemma boolMatWeight_nonneg {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Fin m → Fin N → Bool) :
    0 ≤ boolMatWeight p M := by
  unfold boolMatWeight
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun u _ => ?_
  split_ifs <;> linarith
lemma boolMatWeight_transpose {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) :
    boolMatWeight p (fun u i => M i u) = boolMatWeight p M := by
  unfold boolMatWeight
  exact Finset.prod_comm
lemma sum_boolMatWeight_true_on {m N : ℕ} (p : ℝ) (E : Finset (Fin m × Fin N)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ e ∈ E, M e.1 e.2 = true then boolMatWeight p M else 0) = p ^ E.card := by
  have hcur :
      ∑ M : Fin m → Fin N → Bool,
        (if ∀ e ∈ E, M e.1 e.2 = true then boolMatWeight p M else 0) =
      ∑ f : Fin m × Fin N → Bool,
        (if ∀ e ∈ E, f e = true then ∏ e : Fin m × Fin N, if f e then p else 1 - p else 0) := by
    symm
    refine Fintype.sum_equiv (Equiv.curry (Fin m) (Fin N) Bool) _ _ fun f => ?_
    simp only [Equiv.curry_apply, Function.curry_apply, boolMatWeight]
    congr 1
    · exact Fintype.prod_prod_type fun e : Fin m × Fin N => if f e then p else 1 - p
  rw [hcur]
  have hpt : ∀ f : Fin m × Fin N → Bool,
      (if ∀ e ∈ E, f e = true then ∏ e : Fin m × Fin N, if f e then p else 1 - p else 0) =
      ∏ e : Fin m × Fin N,
        if e ∈ E then (if f e then p else 0) else (if f e then p else 1 - p) := by
    intro f
    by_cases hf : ∀ e ∈ E, f e = true
    · rw [if_pos hf]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ E
      · rw [if_pos he, if_pos (hf e he), if_pos (hf e he)]
      · rw [if_neg he]
    · rw [if_neg hf]
      push Not at hf
      rcases hf with ⟨e₀, he₀E, hfe₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      rw [if_pos he₀E, if_neg hfe₀]
  simp_rw [hpt]
  have hps := Fintype.prod_sum (fun (e : Fin m × Fin N) (b : Bool) =>
    if e ∈ E then (if b then p else 0) else (if b then p else 1 - p))
  rw [← hps]
  have hfactor : ∀ e : Fin m × Fin N,
      (∑ b : Bool, if e ∈ E then (if b then p else 0) else (if b then p else 1 - p)) =
      if e ∈ E then p else 1 := by
    intro e
    rw [Fintype.sum_bool]
    by_cases he : e ∈ E <;> simp [he]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
lemma sum_boolMatWeight_le_sum_of_exists {m N : ℕ} {α : Type*} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) (Q : (Fin m → Fin N → Bool) → Prop) {dQ : DecidablePred Q}
    (P : α → (Fin m → Fin N → Bool) → Prop) {dP : ∀ x, DecidablePred (P x)}
    (hcov : ∀ M, Q M → ∃ x ∈ S, P x M) :
    ∑ M : Fin m → Fin N → Bool, (if Q M then boolMatWeight p M else 0) ≤
      ∑ x ∈ S, ∑ M : Fin m → Fin N → Bool, (if P x M then boolMatWeight p M else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun M _ => ?_
  by_cases hQ : Q M
  · rw [if_pos hQ]
    rcases hcov M hQ with ⟨x, hxS, hxP⟩
    calc
      boolMatWeight p M = (if P x M then boolMatWeight p M else 0) := by rw [if_pos hxP]
      _ ≤ ∑ y ∈ S, (if P y M then boolMatWeight p M else 0) := by
        refine Finset.single_le_sum (f := fun y => if P y M then boolMatWeight p M else 0) ?_ hxS
        intro y _
        split_ifs
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
  · rw [if_neg hQ]
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact boolMatWeight_nonneg hp0 hp1 M
    · exact le_rfl
theorem sum_boolMatWeight_rows_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset (Fin m)) (a : Fin m → ℕ) (T : Finset (Fin N)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      ∏ i ∈ I, ((T.card.choose (a i) : ℝ) * p ^ (a i)) := by
  classical
  let Fam : Finset (Fin m → Finset (Fin N)) :=
    Fintype.piFinset fun i => if i ∈ I then T.powersetCard (a i) else {∅}
  let mkE : (Fin m → Finset (Fin N)) → Finset (Fin m × Fin N) :=
    fun F => I.biUnion fun i => (F i).image (Prod.mk i)
  have hcov : ∀ M : Fin m → Fin N → Bool,
      (∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card) →
      ∃ F ∈ Fam, ∀ e ∈ mkE F, M e.1 e.2 = true := by
    intro M hM
    have hch : ∀ i : Fin m, ∃ s : Finset (Fin N),
        (i ∈ I → s ⊆ T.filter (fun u => M i u = true) ∧ s.card = a i) ∧
        (i ∉ I → s = ∅) := by
      intro i
      by_cases hi : i ∈ I
      · rcases Finset.exists_subset_card_eq (hM i hi) with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hi h⟩
      · exact ⟨∅, fun h => absurd h hi, fun _ => rfl⟩
    choose F hF1 hF2 using hch
    refine ⟨F, ?_, ?_⟩
    · simp only [Fam, Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ I
      · rw [if_pos hi, Finset.mem_powersetCard]
        exact ⟨(hF1 i hi).1.trans (Finset.filter_subset _ _), (hF1 i hi).2⟩
      · rw [if_neg hi, Finset.mem_singleton]
        exact hF2 i hi
    · intro e he
      simp only [mkE, Finset.mem_biUnion, Finset.mem_image] at he
      rcases he with ⟨i, hi, u, hu, rfl⟩
      exact (Finset.mem_filter.mp ((hF1 i hi).1 hu)).2
  have hcardE : ∀ F ∈ Fam, (mkE F).card = ∑ i ∈ I, a i := by
    intro F hF
    simp only [Fam, Fintype.mem_piFinset] at hF
    have hdisj : Set.PairwiseDisjoint (↑I : Set (Fin m)) (fun i => (F i).image (Prod.mk i)) := by
      intro i _ j _ hij
      change Disjoint ((F i).image (Prod.mk i)) ((F j).image (Prod.mk j))
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨u2, _, h⟩
      exact hij (Prod.mk.inj h).1.symm
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hFi := hF i
    rw [if_pos hi, Finset.mem_powersetCard] at hFi
    exact hFi.2
  have hcardFam : (Fam.card : ℝ) = ∏ i ∈ I, (T.card.choose (a i) : ℝ) := by
    have h1 : Fam.card = ∏ i : Fin m, (if i ∈ I then T.powersetCard (a i) else {∅}).card :=
      Fintype.card_piFinset _
    have h2 : Fam.card = ∏ i ∈ I, T.card.choose (a i) := by
      rw [h1]
      have hite : ∀ i : Fin m,
          (if i ∈ I then T.powersetCard (a i) else {∅}).card =
          if i ∈ I then T.card.choose (a i) else 1 := by
        intro i
        by_cases hi : i ∈ I
        · rw [if_pos hi, if_pos hi, Finset.card_powersetCard]
        · rw [if_neg hi, if_neg hi, Finset.card_singleton]
      simp_rw [hite]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    rw [h2, Nat.cast_prod]
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∀ i ∈ I, a i ≤ (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ F ∈ Fam, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ mkE F, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Fam _ _ hcov
    _ = ∑ F ∈ Fam, p ^ (∑ i ∈ I, a i) := by
        refine Finset.sum_congr rfl fun F hF => ?_
        rw [sum_boolMatWeight_true_on, hcardE F hF]
    _ = (Fam.card : ℝ) * p ^ (∑ i ∈ I, a i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ i ∈ I, (T.card.choose (a i) : ℝ)) * (∏ i ∈ I, p ^ (a i)) := by
        rw [hcardFam, Finset.prod_pow_eq_pow_sum]
    _ = ∏ i ∈ I, ((T.card.choose (a i) : ℝ) * p ^ (a i)) := by
        rw [← Finset.prod_mul_distrib]
theorem sum_boolMatWeight_cols_count_ge_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D : Finset (Fin N)) (a : Fin N → ℕ) (Hset : Finset (Fin m)) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      ∏ u ∈ D, ((Hset.card.choose (a u) : ℝ) * p ^ (a u)) := by
  have heq :
      ∑ M : Fin m → Fin N → Bool,
        (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
          then boolMatWeight p M else 0) =
      ∑ M' : Fin N → Fin m → Bool,
        (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M' u i = true)).card
          then boolMatWeight p M' else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun M => ?_
    change (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p M else 0) =
      (if ∀ u ∈ D, a u ≤ (Hset.filter (fun i => M i u = true)).card
        then boolMatWeight p (fun u i => M i u) else 0)
    rw [boolMatWeight_transpose]
  rw [heq]
  exact sum_boolMatWeight_rows_count_ge_le hp0 hp1 D a Hset
theorem exists_bipartition_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Y : Finset V) :
    ∃ Y1 Y2 : Finset V, Disjoint Y1 Y2 ∧ Y1 ∪ Y2 = Y ∧
      (Y.offDiag.filter (fun e => H.Adj e.1 e.2)).card ≤
        4 * ((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card := by
  classical
  set E := Y.offDiag.filter (fun e => H.Adj e.1 e.2)
  by_cases hE : E.card = 0
  · refine ⟨∅, Y, Finset.disjoint_empty_left Y, Finset.empty_union Y, ?_⟩
    omega
  · have hEne : E.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
    rcases hEne with ⟨⟨u₀, v₀⟩, he₀⟩
    have hu₀v₀ := Finset.mem_offDiag.mp (Finset.mem_filter.mp he₀).1
    have hY2 : 2 ≤ Y.card := by
      have hsub : ({u₀, v₀} : Finset V) ⊆ Y := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu₀v₀.1
        · exact hu₀v₀.2.1
      calc
        2 = ({u₀, v₀} : Finset V).card := (Finset.card_pair hu₀v₀.2.2).symm
        _ ≤ Y.card := Finset.card_le_card hsub
    have hfilt : ∀ Y1 ∈ Y.powerset,
        ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)) =
          E.filter (fun e => e.1 ∈ Y1 ∧ e.2 ∉ Y1) := by
      intro Y1 hY1
      have hY1sub : Y1 ⊆ Y := Finset.mem_powerset.mp hY1
      ext ⟨u, v⟩
      change (u, v) ∈ (Y1 ×ˢ (Y \ Y1)).filter (fun e => H.Adj e.1 e.2) ↔ _
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hu1, hvY, hv1⟩, hadj⟩
        refine ⟨⟨⟨hY1sub hu1, hvY, fun huv => hv1 (huv ▸ hu1)⟩, hadj⟩, hu1, hv1⟩
      · rintro ⟨⟨⟨_, hvY, _⟩, hadj⟩, hu1, hv1⟩
        exact ⟨⟨hu1, hvY, hv1⟩, hadj⟩
    have hpair : ∀ e ∈ E,
        (Y.powerset.filter (fun Y1 => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card = 2 ^ (Y.card - 2) := by
      intro ⟨u, v⟩ he
      have huv := Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1
      have huY : u ∈ Y := huv.1
      have hvY : v ∈ Y := huv.2.1
      have hne : u ≠ v := huv.2.2
      have hcard_erase : ((Y.erase u).erase v).card = Y.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hvY⟩),
          Finset.card_erase_of_mem huY]
        omega
      rw [← hcard_erase, ← Finset.card_powerset]
      refine Finset.card_bij (fun Y1 _ => Y1.erase u) ?_ ?_ ?_
      · intro Y1 hY1
        simp only [Finset.mem_filter, Finset.mem_powerset] at hY1 ⊢
        intro x hx
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hxY1 : x ∈ Y1 := (Finset.mem_erase.mp hx).2
        have hxv : x ≠ v := fun hxv => hY1.2.2 (hxv ▸ hxY1)
        exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hY1.1 hxY1⟩⟩
      · intro Y1 hY1 Y2 hY2 hEq
        simp only [Finset.mem_filter] at hY1 hY2
        have h1 := Finset.insert_erase hY1.2.1
        have h2 := Finset.insert_erase hY2.2.1
        rw [← h1, ← h2, hEq]
      · intro S hS
        have hSsub : S ⊆ (Y.erase u).erase v := Finset.mem_powerset.mp hS
        have huS : u ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub h)).2).1 rfl
        have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
        refine ⟨insert u S, ?_, Finset.erase_insert huS⟩
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or, true_and]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact huY
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSsub hxS))
        · rintro (hvu | hvS')
          · exact hne hvu.symm
          · exact hvS hvS'
    have hsum :
        ∑ Y1 ∈ Y.powerset, ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card =
          E.card * 2 ^ (Y.card - 2) := by
      calc
        ∑ Y1 ∈ Y.powerset, ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card
          = ∑ Y1 ∈ Y.powerset, (E.filter (fun e => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card :=
            Finset.sum_congr rfl fun Y1 hY1 => by rw [hfilt Y1 hY1]
        _ = ∑ Y1 ∈ Y.powerset, ∑ e ∈ E, (if e.1 ∈ Y1 ∧ e.2 ∉ Y1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun Y1 _ => ?_
            rw [Finset.card_filter]
        _ = ∑ e ∈ E, ∑ Y1 ∈ Y.powerset, (if e.1 ∈ Y1 ∧ e.2 ∉ Y1 then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ E, (Y.powerset.filter (fun Y1 => e.1 ∈ Y1 ∧ e.2 ∉ Y1)).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
        _ = ∑ _e ∈ E, 2 ^ (Y.card - 2) := Finset.sum_congr rfl hpair
        _ = E.card * 2 ^ (Y.card - 2) := by rw [Finset.sum_const, smul_eq_mul]
    have h4sum :
        ∑ _Y1 ∈ Y.powerset, E.card =
          ∑ Y1 ∈ Y.powerset, (4 * ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card) := by
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_powerset, smul_eq_mul]
      have hpow : 4 * 2 ^ (Y.card - 2) = 2 ^ Y.card := by
        calc
          4 * 2 ^ (Y.card - 2) = 2 ^ 2 * 2 ^ (Y.card - 2) := by norm_num
          _ = 2 ^ (2 + (Y.card - 2)) := (pow_add 2 2 (Y.card - 2)).symm
          _ = 2 ^ Y.card := by congr 1; omega
      calc
        2 ^ Y.card * E.card = E.card * (4 * 2 ^ (Y.card - 2)) := by rw [hpow, mul_comm]
        _ = 4 * (E.card * 2 ^ (Y.card - 2)) := by ring
    by_contra hcontra
    push Not at hcontra
    have hlt :
        ∑ Y1 ∈ Y.powerset, (4 * ((Y1.product (Y \ Y1)).filter (fun e => H.Adj e.1 e.2)).card) <
          ∑ _Y1 ∈ Y.powerset, E.card := by
      refine Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset Y⟩ fun Y1 hY1 => ?_
      have hY1sub : Y1 ⊆ Y := Finset.mem_powerset.mp hY1
      exact hcontra Y1 (Y \ Y1) disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hY1sub)
    omega
theorem prob_max_set_size_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Mmax : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax := by
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ i : Fin m, ∑ M : Fin m → Fin N → Bool,
          (if Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
            then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Finset.univ _ _ (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩)
    _ ≤ ∑ _i : Fin m, ((N.choose Mmax : ℝ) * p ^ Mmax) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := sum_boolMatWeight_rows_count_ge_le (m := m) (N := N) hp0 hp1 {i} (fun _ => Mmax) Finset.univ
        simpa [Finset.card_univ] using h
    _ = (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
theorem prob_max_deg_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Δ0 : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 := by
  have heq :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
          then boolMatWeight p M else 0) =
      ∑ M' : Fin N → Fin m → Bool,
        (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M' u i = true)).card
          then boolMatWeight p M' else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun M => ?_
    change (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p M else 0) =
      (if ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
        then boolMatWeight p (fun u i => M i u) else 0)
    rw [boolMatWeight_transpose]
  rw [heq]
  exact prob_max_set_size_bad_le hp0 hp1 Δ0
def degIn {m N : ℕ} (M : Fin m → Fin N → Bool) (Hset : Finset (Fin m)) (u : Fin N) : ℕ :=
  (Hset.filter (fun i => M i u = true)).card
theorem prob_few_high_deg_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Hmax : ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ Hset : Finset (Fin m), Hset.card ≤ Hmax ∧
          Hset.card < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card
        then boolMatWeight p M else 0) ≤
      ∑ h ∈ Finset.Icc 8 Hmax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
  refine le_trans (b := ∑ h ∈ Finset.Icc 8 Hmax,
        ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0)) ?_ (Finset.sum_le_sum fun h _ => ?_)
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M _ => ?_
    split_ifs with hQ
    · rcases hQ with ⟨Hset, hHle, hHlt⟩
      have hpos : 0 < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) hHlt
      rcases Finset.card_pos.mp hpos with ⟨u₀, hu₀⟩
      have h8le : 8 ≤ Hset.card := by
        have h1' : 8 ≤ degIn M Hset u₀ := (Finset.mem_filter.mp hu₀).2
        have h2' : degIn M Hset u₀ ≤ Hset.card := Finset.card_filter_le _ _
        exact le_trans h1' h2'
      rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hHlt) with ⟨D, hDsub, hDcard⟩
      have hmem : Hset.card ∈ Finset.Icc 8 Hmax := Finset.mem_Icc.mpr ⟨h8le, hHle⟩
      have hP : ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard Hset.card,
          ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (Hset.card + 1),
            ∀ u ∈ D', 8 ≤ degIn M Hset' u :=
        ⟨Hset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩,
          fun u hu => (Finset.mem_filter.mp (hDsub hu)).2⟩
      calc
        boolMatWeight p M
          = (if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard Hset.card,
                ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (Hset.card + 1),
                  ∀ u ∈ D', 8 ≤ degIn M Hset' u
              then boolMatWeight p M else 0) := by rw [if_pos hP]
        _ ≤ ∑ h ∈ Finset.Icc 8 Hmax,
              (if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                  ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    ∀ u ∈ D', 8 ≤ degIn M Hset' u
                then boolMatWeight p M else 0) := by
          refine Finset.single_le_sum
            (f := fun h => if ∃ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                ∃ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D', 8 ≤ degIn M Hset' u
              then boolMatWeight p M else 0) (fun h _ => ?_) hmem
          split_ifs
          · exact boolMatWeight_nonneg hp0 hp1 M
          · exact le_rfl
    · refine Finset.sum_nonneg fun h _ => ?_
      split_ifs
      · exact boolMatWeight_nonneg hp0 hp1 M
      · exact le_rfl
  · have h2 :
        ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0) ≤
        ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
          ∑ M : Fin m → Fin N → Bool,
            (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
              then boolMatWeight p M else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun M _ => ?_
      split_ifs with hQ
      · rcases hQ with ⟨Hset, hHmem, hD⟩
        calc
          boolMatWeight p M
            = (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D, 8 ≤ degIn M Hset u
                then boolMatWeight p M else 0) := by rw [if_pos hD]
          _ ≤ ∑ Hset' ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
                (if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    ∀ u ∈ D, 8 ≤ degIn M Hset' u
                  then boolMatWeight p M else 0) := by
            refine Finset.single_le_sum
              (f := fun Hset' => if ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                  ∀ u ∈ D, 8 ≤ degIn M Hset' u
                then boolMatWeight p M else 0) (fun _ _ => ?_) hHmem
            split_ifs
            · exact boolMatWeight_nonneg hp0 hp1 M
            · exact le_rfl
      · refine Finset.sum_nonneg fun _ _ => ?_
        split_ifs
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
    calc
      ∑ M : Fin m → Fin N → Bool,
          (if ∃ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
              ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                ∀ u ∈ D, 8 ≤ degIn M Hset u
            then boolMatWeight p M else 0)
        ≤ ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∑ D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
              ∑ M : Fin m → Fin N → Bool,
                (if ∀ u ∈ D, 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
          refine h2.trans (Finset.sum_le_sum fun Hset _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun M _ => ?_
          split_ifs with hQ
          · rcases hQ with ⟨D, hDmem, hD⟩
            calc
              boolMatWeight p M
                = (if ∀ u ∈ D, 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
                    rw [if_pos hD]
              _ ≤ ∑ D' ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
                    (if ∀ u ∈ D', 8 ≤ degIn M Hset u then boolMatWeight p M else 0) := by
                refine Finset.single_le_sum
                  (f := fun D' => if ∀ u ∈ D', 8 ≤ degIn M Hset u then boolMatWeight p M else 0)
                  (fun _ _ => ?_) hDmem
                split_ifs
                · exact boolMatWeight_nonneg hp0 hp1 M
                · exact le_rfl
          · refine Finset.sum_nonneg fun _ _ => ?_
            split_ifs
            · exact boolMatWeight_nonneg hp0 hp1 M
            · exact le_rfl
      _ ≤ ∑ Hset ∈ (Finset.univ : Finset (Fin m)).powersetCard h,
            ∑ _D ∈ (Finset.univ : Finset (Fin N)).powersetCard (h + 1),
              ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
          refine Finset.sum_le_sum fun Hset hHset => Finset.sum_le_sum fun D hD => ?_
          have hHcard : Hset.card = h := (Finset.mem_powersetCard.mp hHset).2
          have hDcard : D.card = h + 1 := (Finset.mem_powersetCard.mp hD).2
          have hcol := sum_boolMatWeight_cols_count_ge_le (m := m) (N := N) hp0 hp1 D (fun _ => 8) Hset
          rw [hHcard, Finset.prod_const, hDcard] at hcol
          exact hcol
      _ = (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1) := by
          simp [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_assoc]
private lemma exists_between_sum_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (l u : α → ℕ) (hlu : ∀ i ∈ S, l i ≤ u i) (K : ℕ)
    (hlow : ∑ i ∈ S, l i ≤ K) (hhigh : K ≤ ∑ i ∈ S, u i) :
    ∃ a : α → ℕ, (∀ i ∈ S, l i ≤ a i ∧ a i ≤ u i) ∧ ∑ i ∈ S, a i = K := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    simp at hlow hhigh ⊢
    omega
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj] at hlow hhigh
    have hluS : ∀ i ∈ S, l i ≤ u i := fun i hi => hlu i (Finset.mem_insert_of_mem hi)
    have hlj : l j ≤ u j := hlu j (Finset.mem_insert_self j S)
    set aj := min (u j) (K - ∑ i ∈ S, l i)
    have hlj_aj : l j ≤ aj := le_min hlj (by omega)
    have haj_uj : aj ≤ u j := min_le_left _ _
    have haj_le : aj ≤ K - ∑ i ∈ S, l i := min_le_right _ _
    have hsum_le : ∑ i ∈ S, l i ≤ ∑ i ∈ S, u i := Finset.sum_le_sum hluS
    have hK'_low : ∑ i ∈ S, l i ≤ K - aj := by omega
    have hK'_high : K - aj ≤ ∑ i ∈ S, u i := by
      rcases min_cases (u j) (K - ∑ i ∈ S, l i) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> omega
    rcases ih hluS (K - aj) hK'_low hK'_high with ⟨a', ha'lu, ha'sum⟩
    refine ⟨Function.update a' j aj, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [Function.update_self, hlj_aj, haj_uj]
      · have hij : i ≠ j := fun h => hj (h ▸ hiS)
        simp [Function.update_of_ne hij, ha'lu i hiS]
    · rw [Finset.sum_insert hj, Function.update_self]
      have hcongr : ∑ i ∈ S, Function.update a' j aj i = ∑ i ∈ S, a' i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Function.update_of_ne (by rintro rfl; exact hj hi) _ _
      rw [hcongr, ha'sum]
      omega
theorem exists_truncated_witness {m : ℕ} {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t) (x : Fin m → ℕ)
    (hsum : C * t < ∑ i ∈ Finset.univ.filter (fun i => C ≤ x i), x i) :
    ∃ (S : Finset (Fin m)) (a : Fin m → ℕ),
      1 ≤ S.card ∧ S.card ≤ t ∧ (∀ i ∈ S, C ≤ a i ∧ a i ≤ x i) ∧ ∑ i ∈ S, a i = C * t := by
  classical
  set B := Finset.univ.filter (fun i : Fin m => C ≤ x i)
  set Cand := B.powerset.filter (fun S => C * t ≤ ∑ i ∈ S, x i)
  have hBmem : B ∈ Cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B), Nat.le_of_lt hsum⟩
  rcases Finset.exists_min_image Cand Finset.card ⟨B, hBmem⟩ with ⟨S, hSm, hSmin⟩
  have hSsub : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
  have hSsum : C * t ≤ ∑ i ∈ S, x i := (Finset.mem_filter.mp hSm).2
  have hCx : ∀ i ∈ S, C ≤ x i := fun i hi => (Finset.mem_filter.mp (hSsub hi)).2
  have hSpos : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSe, Finset.sum_empty] at hSsum
    have hCt : 1 ≤ C * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hSle : S.card ≤ t := by
    by_contra hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨i₀, hi₀⟩
    set S' := S.erase i₀
    have hS'sub : S' ⊆ B := (Finset.erase_subset i₀ S).trans hSsub
    have hS'card : t ≤ S'.card := by
      rw [Finset.card_erase_of_mem hi₀]
      omega
    have hS'sum : C * t ≤ ∑ i ∈ S', x i := by
      calc
        C * t ≤ C * S'.card := Nat.mul_le_mul_left C hS'card
        _ = ∑ _i ∈ S', C := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ S', x i := Finset.sum_le_sum fun i hi => hCx i (Finset.mem_of_mem_erase hi)
    have hS'mem : S' ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'sum⟩
    have hmin := hSmin S' hS'mem
    have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem hi₀
    omega
  have hlow : ∑ _i ∈ S, C ≤ C * t := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left C hSle
  rcases exists_between_sum_eq S (fun _ => C) x hCx (C * t) hlow hSsum with ⟨a, ha, hasum⟩
  exact ⟨S, a, hSpos, hSle, ha, hasum⟩
private lemma eq_of_strictMono_image_eq {d : ℕ} {f g : Fin d → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard : (Finset.univ.image f).card = d := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hfemb : f = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
  have hgemb : g = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun i => by rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)) hg
  exact hfemb.trans hgemb.symm
lemma card_compositions_ge_le_choose {m : ℕ} (S : Finset (Fin m)) {C K d : ℕ}
    (hC : 1 ≤ C) (hS : S.card = d) :
    ((Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C K else {0}).filter
      (fun a => ∑ i ∈ S, a i = K)).card ≤ K.choose d := by
  classical
  let e : Fin d ≃ S := (S.equivFinOfCardEq hS).symm
  let Φ : (Fin m → ℕ) → Finset ℕ := fun a =>
    Finset.univ.image fun j : Fin d => (∑ k ∈ Finset.Iic j, a (e k).1) - 1
  have hmono : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
      StrictMono (fun j : Fin d => (∑ k ∈ Finset.Iic j, a (e k).1) - 1) := by
    intro a ha j1 j2 hlt
    have ha1 := (Finset.mem_filter.mp ha).1
    simp only [Fintype.mem_piFinset] at ha1
    have hpos : ∀ k : Fin d, 1 ≤ a (e k).1 := by
      intro k
      have hk := ha1 (e k).1
      rw [if_pos (e k).2, Finset.mem_Icc] at hk
      omega
    have hsub : Finset.Iic j1 ⊆ (Finset.Iic j2).erase j2 := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hlt),
        Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hk) (le_of_lt hlt))⟩
    have hsum1 : 1 ≤ ∑ k ∈ Finset.Iic j1, a (e k).1 := by
      calc
        1 ≤ a (e j1).1 := hpos j1
        _ ≤ ∑ k ∈ Finset.Iic j1, a (e k).1 :=
          Finset.single_le_sum (f := fun k => a (e k).1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
    have hsum_lt : ∑ k ∈ Finset.Iic j1, a (e k).1 < ∑ k ∈ Finset.Iic j2, a (e k).1 := by
      have h1 : ∑ k ∈ Finset.Iic j1, a (e k).1 ≤ ∑ k ∈ (Finset.Iic j2).erase j2, a (e k).1 :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ k ∈ (Finset.Iic j2).erase j2, a (e k).1 + a (e j2).1 =
          ∑ k ∈ Finset.Iic j2, a (e k).1 :=
        Finset.sum_erase_add _ _ (Finset.mem_Iic.mpr le_rfl)
      have h3 := hpos j2
      omega
    dsimp only
    omega
  have hmaps : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
      Φ a ∈ (Finset.range K).powersetCard d := by
    intro a ha
    have hsum : ∑ i ∈ S, a i = K := (Finset.mem_filter.mp ha).2
    have hsum_d : ∑ k : Fin d, a (e k).1 = K := by
      rw [← hsum]
      calc
        ∑ k : Fin d, a (e k).1 = ∑ x : S, a x.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ i ∈ S, a i := Finset.sum_coe_sort S a
    have ha1 := (Finset.mem_filter.mp ha).1
    simp only [Fintype.mem_piFinset] at ha1
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hpos : 1 ≤ a (e j).1 := by
        have hj := ha1 (e j).1
        rw [if_pos (e j).2, Finset.mem_Icc] at hj
        omega
      have h1 : 1 ≤ ∑ k ∈ Finset.Iic j, a (e k).1 :=
        le_trans hpos (Finset.single_le_sum (f := fun k => a (e k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
      have h2 : ∑ k ∈ Finset.Iic j, a (e k).1 ≤ K := by
        rw [← hsum_d]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    · rw [Finset.card_image_of_injective _ (hmono a ha).injective, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn Φ ↑((Fintype.piFinset fun i : Fin m =>
      if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K)) := by
    intro a1 ha1 a2 ha2 hEq
    have hfg := eq_of_strictMono_image_eq (hmono a1 ha1) (hmono a2 ha2) hEq
    have hpos : ∀ a ∈ (Fintype.piFinset fun i : Fin m =>
        if i ∈ S then Finset.Icc C K else {0}).filter (fun a => ∑ i ∈ S, a i = K),
        ∀ j : Fin d, 1 ≤ ∑ k ∈ Finset.Iic j, a (e k).1 := by
      intro a ha j
      have hmem := (Finset.mem_filter.mp ha).1
      simp only [Fintype.mem_piFinset] at hmem
      have hj := hmem (e j).1
      rw [if_pos (e j).2, Finset.mem_Icc] at hj
      exact le_trans (by omega)
        (Finset.single_le_sum (f := fun k => a (e k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    have hps : ∀ j : Fin d, ∑ k ∈ Finset.Iic j, a1 (e k).1 = ∑ k ∈ Finset.Iic j, a2 (e k).1 := by
      intro j
      have h1 := congr_fun hfg j
      have hp1 := hpos a1 ha1 j
      have hp2 := hpos a2 ha2 j
      omega
    have hval : ∀ j : Fin d, a1 (e j).1 = a2 (e j).1 := by
      intro j
      induction hj : j.1 using Nat.strong_induction_on generalizing j with
      | _ n ih =>
        have h1 := hps j
        have h2 : ∑ k ∈ (Finset.Iic j).erase j, a1 (e k).1 =
            ∑ k ∈ (Finset.Iic j).erase j, a2 (e k).1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k < j := lt_of_le_of_ne (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)
          exact ih k.1 (hj ▸ hkj) k rfl
        have h3 := Finset.sum_erase_add (Finset.Iic j) (fun k => a1 (e k).1) (Finset.mem_Iic.mpr le_rfl)
        have h4 := Finset.sum_erase_add (Finset.Iic j) (fun k => a2 (e k).1) (Finset.mem_Iic.mpr le_rfl)
        omega
    ext i
    by_cases hi : i ∈ S
    · have := hval (e.symm ⟨i, hi⟩)
      simpa using this
    · have h1 := (Finset.mem_filter.mp ha1).1
      have h2 := (Finset.mem_filter.mp ha2).1
      simp only [Fintype.mem_piFinset] at h1 h2
      have h1i := h1 i
      have h2i := h2 i
      rw [if_neg hi, Finset.mem_singleton] at h1i h2i
      rw [h1i, h2i]
  calc
    ((Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C K else {0}).filter
        (fun a => ∑ i ∈ S, a i = K)).card
      ≤ ((Finset.range K).powersetCard d).card := Finset.card_le_card_of_injOn Φ hmaps hinj
    _ = K.choose d := by rw [Finset.card_powersetCard, Finset.card_range]
lemma choose_le_exp_mul_div_pow (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (t.choose k : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (k.factorial : ℝ) * (t.choose k : ℝ) ≤ (t : ℝ) ^ k := by
    have hnat : k.factorial * t.choose k ≤ t ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow t k
    exact_mod_cast hnat
  have h1 : (t.choose k : ℝ) ≤ (t : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀' hfacpos).mpr hdesc
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    calc
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
        Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have h2 : (t : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow]
    have hmul := mul_le_mul_of_nonneg_right hexp (div_nonneg (pow_nonneg (Nat.cast_nonneg t) k)
      (pow_nonneg hkpos.le k))
    have hlhs : (k : ℝ) ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ k / (k : ℝ) ^ k) =
        (t : ℝ) ^ k / (k.factorial : ℝ) := by
      have hkpow : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hkpos.ne'
      field_simp
    have hrhs : (Real.exp 1) ^ k * ((t : ℝ) ^ k / (k : ℝ) ^ k) =
        (Real.exp 1) ^ k * (t : ℝ) ^ k / (k : ℝ) ^ k := by ring
    linarith
  exact h1.trans h2
theorem prob_few_big_intersections_bad_le {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {C t : ℕ} (hC : 1 ≤ C) (ht : 1 ≤ t) :
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ T : Finset (Fin N), T.card = t ∧
          C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
            C ≤ (T.filter (fun u => M i u = true)).card),
            (T.filter (fun u => M i u = true)).card
        then boolMatWeight p M else 0) ≤
      (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
        (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
  classical
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nonneg : 0 ≤ Real.exp 1 * (t : ℝ) * p / (C : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0) hCpos.le
  have hstep1 :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ T : Finset (Fin N), T.card = t ∧
            C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0) ≤
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
        ∑ M : Fin m → Fin N → Bool,
          (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
            then boolMatWeight p M else 0) :=
    sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ fun _ ⟨T, hTcard, hTlt⟩ =>
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hTlt⟩
  have hinner : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
      ∑ M : Fin m → Fin N → Bool,
        (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
            C ≤ (T.filter (fun u => M i u = true)).card),
            (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0) ≤
      ∑ d ∈ Finset.Icc 1 t,
        (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
    intro T hT
    have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
    let compSet : Finset (Fin m) → Finset (Fin m → ℕ) := fun S =>
      (Fintype.piFinset fun i : Fin m => if i ∈ S then Finset.Icc C (C * t) else {0}).filter
        (fun a => ∑ i ∈ S, a i = C * t)
    have hcov_d : ∀ M : Fin m → Fin N → Bool,
        C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          C ≤ (T.filter (fun u => M i u = true)).card),
          (T.filter (fun u => M i u = true)).card →
        ∃ d ∈ Finset.Icc 1 t,
          ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
            ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card := by
      intro M hM
      rcases exists_truncated_witness hC ht (fun i => (T.filter (fun u => M i u = true)).card) hM
        with ⟨S, a, hS1, hSt, haS, hasum⟩
      let a' : Fin m → ℕ := fun i => if i ∈ S then a i else 0
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSt⟩,
        S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, a', ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [Fintype.mem_piFinset]
          intro i
          by_cases hi : i ∈ S
          · simp only [a', if_pos hi, Finset.mem_Icc]
            refine ⟨(haS i hi).1, ?_⟩
            rw [← hasum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · simp [a', hi]
        · rw [← hasum]
          exact Finset.sum_congr rfl fun i hi => if_pos hi
      · intro i hi
        simpa [a', hi] using (haS i hi).2
    calc
      ∑ M : Fin m → Fin N → Bool,
          (if C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
            then boolMatWeight p M else 0)
        ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ M : Fin m → Fin N → Bool,
              (if ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                then boolMatWeight p M else 0) :=
          sum_boolMatWeight_le_sum_of_exists hp0 hp1 (Finset.Icc 1 t) _ _ hcov_d
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
              ∑ a ∈ compSet S,
                ∑ M : Fin m → Fin N → Bool,
                  (if ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                    then boolMatWeight p M else 0) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hS :
              ∑ M : Fin m → Fin N → Bool,
                (if ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                    ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                  then boolMatWeight p M else 0) ≤
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                ∑ M : Fin m → Fin N → Bool,
                  (if ∃ a ∈ compSet S, ∀ i ∈ S, a i ≤ (T.filter (fun u => M i u = true)).card
                    then boolMatWeight p M else 0) :=
            sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ (fun _ h => h)
          refine hS.trans (Finset.sum_le_sum fun S _ => ?_)
          exact sum_boolMatWeight_le_sum_of_exists hp0 hp1 _ _ _ (fun _ h => h)
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
              ∑ _a ∈ compSet S,
                (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun S _ =>
            Finset.sum_le_sum fun a ha => ?_
          have ha_mem := (Finset.mem_filter.mp ha).1
          have ha_sum : ∑ i ∈ S, a i = C * t := (Finset.mem_filter.mp ha).2
          simp only [Fintype.mem_piFinset] at ha_mem
          have hrow := sum_boolMatWeight_rows_count_ge_le (m := m) (N := N) hp0 hp1 S a T
          rw [hTcard] at hrow
          refine hrow.trans ?_
          have hprod_le :
              ∏ i ∈ S, ((t.choose (a i) : ℝ) * p ^ (a i)) ≤
                ∏ i ∈ S, (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (a i) := by
            refine Finset.prod_le_prod (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) ?_
            intro i hi
            have hai := ha_mem i
            rw [if_pos hi, Finset.mem_Icc] at hai
            have hai_pos : 1 ≤ a i := le_trans hC hai.1
            have hch := choose_le_exp_mul_div_pow t hai_pos
            have h1 : (t.choose (a i) : ℝ) * p ^ (a i) ≤
                (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) := by
              calc
                (t.choose (a i) : ℝ) * p ^ (a i)
                  ≤ (Real.exp 1 * (t : ℝ) / (a i : ℝ)) ^ (a i) * p ^ (a i) :=
                    mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 _)
                _ = (Real.exp 1 * (t : ℝ) / (a i : ℝ) * p) ^ (a i) := (mul_pow _ _ _).symm
                _ = (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) := by ring
            have h2 : (Real.exp 1 * (t : ℝ) * p / (a i : ℝ)) ^ (a i) ≤
                (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (a i) := by
              refine pow_le_pow_left₀ ?_ ?_ (a i)
              · exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0)
                  (Nat.cast_nonneg _)
              · exact div_le_div_of_nonneg_left
                  (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg t)) hp0)
                  hCpos (Nat.cast_le.mpr hai.1)
            exact h1.trans h2
          rw [Finset.prod_pow_eq_pow_sum, ha_sum] at hprod_le
          exact hprod_le
      _ ≤ ∑ d ∈ Finset.Icc 1 t,
            (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
          refine Finset.sum_le_sum fun d _ => ?_
          calc
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                ∑ _a ∈ compSet S, (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t)
              = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ((compSet S).card : ℝ) * (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
                  ((C * t).choose d : ℝ) * (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                refine Finset.sum_le_sum fun S hS => ?_
                have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
                exact mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (card_compositions_ge_le_choose S hC hScard))
                  (pow_nonneg hbase_nonneg _)
            _ = (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
                  (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if ∃ T : Finset (Fin N), T.card = t ∧
            C * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
              C ≤ (T.filter (fun u => M i u = true)).card),
              (T.filter (fun u => M i u = true)).card
          then boolMatWeight p M else 0)
      ≤ ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
          ∑ d ∈ Finset.Icc 1 t,
            (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) :=
        hstep1.trans (Finset.sum_le_sum hinner)
    _ = (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C : ℝ)) ^ (C * t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
instance instDecidableRelInterGraphAdj {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (sets : ι → Finset V) : DecidableRel (interGraph sets).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ sets i ∩ sets j ≠ ∅) (by
    rw [interGraph_adj, Finset.nonempty_iff_ne_empty])
def boolSets {m N : ℕ} (M : Fin m → Fin N → Bool) (i : Fin m) : Finset (Fin N) :=
  Finset.univ.filter (fun u => M i u = true)
def bipEdges {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) : ℕ :=
  ((Y.product Z).filter (fun e => (interGraph (boolSets M)).Adj e.1 e.2)).card
private lemma mem_boolSets {m N : ℕ} {M : Fin m → Fin N → Bool} {i : Fin m} {u : Fin N} :
    u ∈ boolSets M i ↔ M i u = true := by
  simp [boolSets]
private lemma bipEdges_comm {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z = bipEdges M Z Y := by
  unfold bipEdges
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, (interGraph (boolSets M)).symm.symm _ _ he.2⟩
  · intro e1 _ e2 _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨he.1.2, he.1.1⟩, (interGraph (boolSets M)).symm.symm _ _ he.2⟩
private lemma bipEdges_le_card_mul {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z ≤ Y.card * Z.card := by
  calc
    bipEdges M Y Z ≤ (Y.product Z).card := Finset.card_filter_le _ _
    _ = Y.card * Z.card := Finset.card_product Y Z
private lemma bipEdges_le_sum_degIn {m N : ℕ} (M : Fin m → Fin N → Bool) (Y Z : Finset (Fin m)) :
    bipEdges M Y Z ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u),
        degIn M Y u * degIn M Z u := by
  set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
  have hsub :
      (Y.product Z).filter (fun e => (interGraph (boolSets M)).Adj e.1 e.2) ⊆
        D.biUnion fun u =>
          (Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, interGraph_adj] at he
    rcases he.2.2 with ⟨u, hu⟩
    rw [Finset.mem_inter, mem_boolSets, mem_boolSets] at hu
    have hy : e.1 ∈ Y.filter (fun i => M i u = true) := Finset.mem_filter.mpr ⟨he.1.1, hu.1⟩
    have hz : e.2 ∈ Z.filter (fun i => M i u = true) := Finset.mem_filter.mpr ⟨he.1.2, hu.2⟩
    have huD : u ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        Finset.card_pos.mpr ⟨e.1, hy⟩, Finset.card_pos.mpr ⟨e.2, hz⟩⟩
    exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_product.mpr ⟨hy, hz⟩⟩
  calc
    bipEdges M Y Z
      ≤ (D.biUnion fun u =>
          (Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ D,
          ((Y.filter (fun i => M i u = true)) ×ˢ (Z.filter (fun i => M i u = true))).card :=
        Finset.card_biUnion_le
    _ = ∑ u ∈ D, degIn M Y u * degIn M Z u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_product, degIn, degIn]
private lemma degIn_mono {m N : ℕ} (M : Fin m → Fin N → Bool) {Y1 Y2 : Finset (Fin m)}
    (hsub : Y1 ⊆ Y2) (u : Fin N) : degIn M Y1 u ≤ degIn M Y2 u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)
private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega
private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nat (t a) (s.biUnion t) f).trans (Nat.add_le_add_left ih _)
private lemma choose_le_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
    exact le_trans (Nat.le_mul_of_pos_left _ hfac) h1
  exact_mod_cast hnat
private lemma pow_le_rpow_inv_pow {x : ℝ} (hx : 1 ≤ x) {K u A : ℕ} (hK : 1 ≤ K)
    (hKuA : K * u ≤ A) :
    x ^ u ≤ (x ^ ((1 : ℝ) / (K : ℝ))) ^ A := by
  have hx0 : 0 ≤ x := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (u : ℝ) ≤ (A : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have hKuA' : ((K * u : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hKuA
    push_cast at hKuA'
    linarith
  calc
    x ^ u = x ^ (u : ℝ) := (Real.rpow_natCast x u).symm
    _ ≤ x ^ ((A : ℝ) / (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hle
    _ = x ^ (((1 : ℝ) / (K : ℝ)) * (A : ℝ)) := by ring_nf
    _ = (x ^ ((1 : ℝ) / (K : ℝ))) ^ (A : ℝ) := Real.rpow_mul hx0 _ _
    _ = (x ^ ((1 : ℝ) / (K : ℝ))) ^ A := Real.rpow_natCast _ A
private lemma sum_Icc_pow_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ 2 * r := by
  have hgeom : ∀ k : ℕ, (1 - r) * (∑ j ∈ Finset.range k, r ^ j) = 1 - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrange : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
    have h1 := hgeom n
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    have hs0 : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg hr0 j
    nlinarith
  have hshift : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk']
      rw [pow_succ']
  rw [hshift]
  nlinarith
private lemma sum_range_pow_two (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring
private lemma sum_pow_two_le_two_mul_of_le (S : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ y ∈ S, (2 : ℝ) ^ y ≤ B) :
    ∑ y ∈ S, (2 : ℝ) ^ y ≤ 2 * B := by
  by_cases hne : S.Nonempty
  · set ym := S.max' hne
    have hsub : S ⊆ Finset.range (ym + 1) := by
      intro y hy
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' S y hy)
    have hym_mem : ym ∈ S := Finset.max'_mem S hne
    calc
      ∑ y ∈ S, (2 : ℝ) ^ y
        ≤ ∑ y ∈ Finset.range (ym + 1), (2 : ℝ) ^ y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _
      _ = (2 : ℝ) ^ (ym + 1) - 1 := sum_range_pow_two (ym + 1)
      _ ≤ 2 * (2 : ℝ) ^ ym := by rw [pow_succ]; linarith
      _ ≤ 2 * B := by linarith [hS ym hym_mem]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith
private lemma sum_Icc_pow_two_le_four_mul {Mmax : ℕ} (hMmax : 1 ≤ Mmax) :
    ∑ y ∈ Finset.Icc 1 (Nat.log 2 Mmax + 1), (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ) := by
  set L := Nat.log 2 Mmax + 1
  have hlog : 2 ^ Nat.log 2 Mmax ≤ Mmax := Nat.pow_log_le_self 2 (by omega)
  have h2L : (2 : ℝ) ^ L ≤ 2 * (Mmax : ℝ) := by
    have hnat : 2 ^ L ≤ 2 * Mmax := by
      calc
        2 ^ L = 2 ^ Nat.log 2 Mmax * 2 := pow_succ 2 (Nat.log 2 Mmax)
        _ ≤ Mmax * 2 := Nat.mul_le_mul_right 2 hlog
        _ = 2 * Mmax := mul_comm _ _
    exact_mod_cast hnat
  have hsub : Finset.Icc 1 L ⊆ Finset.range (L + 1) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [Finset.mem_range]
    omega
  calc
    ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y
      ≤ ∑ y ∈ Finset.range (L + 1), (2 : ℝ) ^ y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _
    _ = (2 : ℝ) ^ (L + 1) - 1 := sum_range_pow_two (L + 1)
    _ ≤ 2 * (2 : ℝ) ^ L := by rw [pow_succ]; linarith
    _ ≤ 4 * (Mmax : ℝ) := by linarith
theorem sum_boolMatWeight_disjoint_cols_le
    {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Y Z : Finset (Fin m)} (hdisj : Disjoint Y Z)
    (D : Finset (Fin N)) (a b : Fin N → ℕ) :
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u)
        then boolMatWeight p M else 0) ≤
      ∏ u ∈ D, ((Y.card.choose (a u) : ℝ) * (Z.card.choose (b u) : ℝ) * p ^ (a u + b u)) := by
  classical
  let FamA : Finset (Fin N → Finset (Fin m)) :=
    Fintype.piFinset fun u => if u ∈ D then Y.powersetCard (a u) else {∅}
  let FamB : Finset (Fin N → Finset (Fin m)) :=
    Fintype.piFinset fun u => if u ∈ D then Z.powersetCard (b u) else {∅}
  let Fam : Finset ((Fin N → Finset (Fin m)) × (Fin N → Finset (Fin m))) := FamA ×ˢ FamB
  let mkE : (Fin N → Finset (Fin m)) × (Fin N → Finset (Fin m)) → Finset (Fin m × Fin N) :=
    fun AB => D.biUnion fun u =>
      (AB.1 u).image (fun i => (i, u)) ∪ (AB.2 u).image (fun i => (i, u))
  have hcov : ∀ M : Fin m → Fin N → Bool,
      (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u) →
      ∃ AB ∈ Fam, ∀ e ∈ mkE AB, M e.1 e.2 = true := by
    intro M hM
    have hchA : ∀ u : Fin N, ∃ s : Finset (Fin m),
        (u ∈ D → s ⊆ Y.filter (fun i => M i u = true) ∧ s.card = a u) ∧
        (u ∉ D → s = ∅) := by
      intro u
      by_cases hu : u ∈ D
      · rcases Finset.exists_subset_card_eq (hM u hu).1 with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hu h⟩
      · exact ⟨∅, fun h => absurd h hu, fun _ => rfl⟩
    have hchB : ∀ u : Fin N, ∃ s : Finset (Fin m),
        (u ∈ D → s ⊆ Z.filter (fun i => M i u = true) ∧ s.card = b u) ∧
        (u ∉ D → s = ∅) := by
      intro u
      by_cases hu : u ∈ D
      · rcases Finset.exists_subset_card_eq (hM u hu).2 with ⟨s, hs1, hs2⟩
        exact ⟨s, fun _ => ⟨hs1, hs2⟩, fun h => absurd hu h⟩
      · exact ⟨∅, fun h => absurd h hu, fun _ => rfl⟩
    choose A hA1 hA2 using hchA
    choose B hB1 hB2 using hchB
    refine ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [FamA, Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ D
      · rw [if_pos hu, Finset.mem_powersetCard]
        exact ⟨(hA1 u hu).1.trans (Finset.filter_subset _ _), (hA1 u hu).2⟩
      · rw [if_neg hu, Finset.mem_singleton]
        exact hA2 u hu
    · simp only [FamB, Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ D
      · rw [if_pos hu, Finset.mem_powersetCard]
        exact ⟨(hB1 u hu).1.trans (Finset.filter_subset _ _), (hB1 u hu).2⟩
      · rw [if_neg hu, Finset.mem_singleton]
        exact hB2 u hu
    · intro e he
      simp only [mkE, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at he
      rcases he with ⟨u, hu, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩
      · exact (Finset.mem_filter.mp ((hA1 u hu).1 hi)).2
      · exact (Finset.mem_filter.mp ((hB1 u hu).1 hi)).2
  have hcardE : ∀ AB ∈ Fam, (mkE AB).card = ∑ u ∈ D, (a u + b u) := by
    intro ⟨A, B⟩ hAB
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    simp only [FamA, FamB, Fintype.mem_piFinset] at hA hB
    have hdisjCols : Set.PairwiseDisjoint (↑D : Set (Fin N))
        (fun u => (A u).image (fun i => (i, u)) ∪ (B u).image (fun i => (i, u))) := by
      intro u1 _ u2 _ hu12
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_union, Finset.mem_image] at he1 he2
      have h1 : e.2 = u1 := by
        rcases he1 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rfl
      have h2 : e.2 = u2 := by
        rcases he2 with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> rfl
      exact hu12 (h1.symm.trans h2)
    rw [Finset.card_biUnion hdisjCols]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hAu := hA u
    have hBu := hB u
    rw [if_pos hu, Finset.mem_powersetCard] at hAu hBu
    have hdisjAB : Disjoint ((A u).image (fun i => (i, u))) ((B u).image (fun i => (i, u))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨i1, hi1, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨i2, hi2, hEq⟩
      have hi12 : i2 = i1 := (Prod.mk.inj hEq).1
      rw [hi12] at hi2
      exact Finset.disjoint_left.mp hdisj (hAu.1 hi1) (hBu.1 hi2)
    rw [Finset.card_union_of_disjoint hdisjAB,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      hAu.2, hBu.2]
  have hcardFamA : FamA.card = ∏ u ∈ D, Y.card.choose (a u) := by
    rw [Fintype.card_piFinset]
    have hite : ∀ u : Fin N,
        (if u ∈ D then Y.powersetCard (a u) else {∅}).card =
        if u ∈ D then Y.card.choose (a u) else 1 := by
      intro u
      by_cases hu : u ∈ D
      · rw [if_pos hu, if_pos hu, Finset.card_powersetCard]
      · rw [if_neg hu, if_neg hu, Finset.card_singleton]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  have hcardFamB : FamB.card = ∏ u ∈ D, Z.card.choose (b u) := by
    rw [Fintype.card_piFinset]
    have hite : ∀ u : Fin N,
        (if u ∈ D then Z.powersetCard (b u) else {∅}).card =
        if u ∈ D then Z.card.choose (b u) else 1 := by
      intro u
      by_cases hu : u ∈ D
      · rw [if_pos hu, if_pos hu, Finset.card_powersetCard]
      · rw [if_neg hu, if_neg hu, Finset.card_singleton]
    simp_rw [hite]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext u; simp
  have hcardFam : (Fam.card : ℝ) =
      (∏ u ∈ D, (Y.card.choose (a u) : ℝ)) * (∏ u ∈ D, (Z.card.choose (b u) : ℝ)) := by
    rw [Finset.card_product, hcardFamA, hcardFamB, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u ∈ D, a u ≤ degIn M Y u ∧ b u ≤ degIn M Z u)
          then boolMatWeight p M else 0)
      ≤ ∑ AB ∈ Fam, ∑ M : Fin m → Fin N → Bool,
          (if ∀ e ∈ mkE AB, M e.1 e.2 = true then boolMatWeight p M else 0) :=
        sum_boolMatWeight_le_sum_of_exists hp0 hp1 Fam _ _ hcov
    _ = ∑ AB ∈ Fam, p ^ (∑ u ∈ D, (a u + b u)) := by
        refine Finset.sum_congr rfl fun AB hAB => ?_
        rw [sum_boolMatWeight_true_on, hcardE AB hAB]
    _ = (Fam.card : ℝ) * p ^ (∑ u ∈ D, (a u + b u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∏ u ∈ D, (Y.card.choose (a u) : ℝ)) * (∏ u ∈ D, (Z.card.choose (b u) : ℝ)) *
          (∏ u ∈ D, p ^ (a u + b u)) := by
        rw [hcardFam, Finset.prod_pow_eq_pow_sum]
    _ = ∏ u ∈ D, ((Y.card.choose (a u) : ℝ) * (Z.card.choose (b u) : ℝ) * p ^ (a u + b u)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
private lemma sum_boolMatWeight_union {m N : ℕ} {α : Type*} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) (Q : (Fin m → Fin N → Bool) → Prop) [DecidablePred Q]
    (P : α → (Fin m → Fin N → Bool) → Prop) [∀ x, DecidablePred (P x)]
    (hcov : ∀ M, Q M → ∃ x ∈ S, P x M) :
    ∑ M : Fin m → Fin N → Bool, (if Q M then boolMatWeight p M else 0) ≤
      ∑ x ∈ S, ∑ M : Fin m → Fin N → Bool, (if P x M then boolMatWeight p M else 0) :=
  sum_boolMatWeight_le_sum_of_exists hp0 hp1 S Q P hcov
private lemma sum_boolMatWeight_fixed_profile_le
    {m N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y z d : ℕ) (α β : Fin d → ℕ) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
          ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
            Disjoint Y Z ∧
            ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
        then boolMatWeight p M else 0) ≤
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) := by
  classical
  set A := ∑ k : Fin d, α k
  set B := ∑ k : Fin d, β k
  set PY := (Finset.univ : Finset (Fin m)).powersetCard y
  set PZ := (Finset.univ : Finset (Fin m)).powersetCard z
  set PD := (Finset.univ : Finset (Fin N)).powersetCard d
  have hstep1 :
      ∑ M : Fin m → Fin N → Bool,
        (if ∃ Y ∈ PY, ∃ Z ∈ PZ, Disjoint Y Z ∧ ∃ D ∈ PD,
            ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
              α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
              β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
          then boolMatWeight p M else 0) ≤
      ∑ Y ∈ PY, ∑ Z ∈ PZ, ∑ D ∈ PD,
        ∑ M : Fin m → Fin N → Bool,
          (if Disjoint Y Z ∧
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
            then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 PY _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun Y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 PZ _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun Z _ => ?_
    refine sum_boolMatWeight_union hp0 hp1 PD _ _ ?_
    rintro M ⟨hdisj, D, hDmem, hdeg⟩
    exact ⟨D, hDmem, hdisj, hdeg⟩
  refine hstep1.trans ?_
  have hinner : ∀ Y ∈ PY, ∀ Z ∈ PZ, ∀ D ∈ PD,
      ∑ M : Fin m → Fin N → Bool,
        (if Disjoint Y Z ∧
            ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
              α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
              β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
          then boolMatWeight p M else 0) ≤
      (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
    intro Y hY Z hZ D hD
    have hYcard : Y.card = y := (Finset.mem_powersetCard.mp hY).2
    have hZcard : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
    have hDcard : D.card = d := (Finset.mem_powersetCard.mp hD).2
    by_cases hdisj : Disjoint Y Z
    · let eD : D ≃ Fin d := D.equivFinOfCardEq hDcard
      let aD : Fin N → ℕ := fun u => if hu : u ∈ D then α (eD ⟨u, hu⟩) else 0
      let bD : Fin N → ℕ := fun u => if hu : u ∈ D then β (eD ⟨u, hu⟩) else 0
      have hle_disj :
          ∑ M : Fin m → Fin N → Bool,
            (if Disjoint Y Z ∧
                ∀ hD' : D.card = d, ∀ u (hu : u ∈ D),
                  α ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Y u ∧
                  β ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Z u
              then boolMatWeight p M else 0) ≤
          ∑ M : Fin m → Fin N → Bool,
            (if ∀ u ∈ D, aD u ≤ degIn M Y u ∧ bD u ≤ degIn M Z u
              then boolMatWeight p M else 0) := by
        refine Finset.sum_le_sum fun M _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          intro u hu
          simpa [aD, bD, eD, hu] using h1.2 hDcard u hu
        · exact boolMatWeight_nonneg hp0 hp1 M
        · exact le_rfl
      have hsumA : ∑ u ∈ D, aD u = A := by
        calc
          ∑ u ∈ D, aD u = ∑ x : D, aD x.1 := (Finset.sum_coe_sort D aD).symm
          _ = ∑ x : D, α (eD x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [aD, x.2]
          _ = ∑ k : Fin d, α k := Fintype.sum_equiv eD _ _ (fun _ => rfl)
      have hsumB : ∑ u ∈ D, bD u = B := by
        calc
          ∑ u ∈ D, bD u = ∑ x : D, bD x.1 := (Finset.sum_coe_sort D bD).symm
          _ = ∑ x : D, β (eD x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [bD, x.2]
          _ = ∑ k : Fin d, β k := Fintype.sum_equiv eD _ _ (fun _ => rfl)
      refine hle_disj.trans ((sum_boolMatWeight_disjoint_cols_le hp0 hp1 hdisj D aD bD).trans ?_)
      rw [hYcard, hZcard]
      calc
        ∏ u ∈ D, ((y.choose (aD u) : ℝ) * (z.choose (bD u) : ℝ) * p ^ (aD u + bD u))
          ≤ ∏ u ∈ D, ((y : ℝ) ^ (aD u) * (z : ℝ) ^ (bD u) * p ^ (aD u + bD u)) := by
            refine Finset.prod_le_prod
              (fun u _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg hp0 _)) ?_
            intro u _
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
            exact mul_le_mul (choose_le_pow_real y (aD u)) (choose_le_pow_real z (bD u))
              (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg y) _)
        _ = (∏ u ∈ D, (y : ℝ) ^ (aD u)) * (∏ u ∈ D, (z : ℝ) ^ (bD u)) *
              (∏ u ∈ D, p ^ (aD u + bD u)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (y : ℝ) ^ (∑ u ∈ D, aD u) * (z : ℝ) ^ (∑ u ∈ D, bD u) *
              p ^ (∑ u ∈ D, (aD u + bD u)) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        _ = (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
            rw [Finset.sum_add_distrib, hsumA, hsumB]
    · have hzero :
          ∑ M : Fin m → Fin N → Bool,
            (if Disjoint Y Z ∧
                ∀ hD' : D.card = d, ∀ u (hu : u ∈ D),
                  α ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Y u ∧
                  β ((D.equivFinOfCardEq hD') ⟨u, hu⟩) ≤ degIn M Z u
              then boolMatWeight p M else 0) = 0 := by
        refine Finset.sum_eq_zero fun M _ => ?_
        simp [hdisj]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg y) A)
        (pow_nonneg (Nat.cast_nonneg z) B)) (pow_nonneg hp0 _)
  calc
    ∑ Y ∈ PY, ∑ Z ∈ PZ, ∑ D ∈ PD,
        ∑ M : Fin m → Fin N → Bool,
          (if Disjoint Y Z ∧
              ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
                α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
                β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
            then boolMatWeight p M else 0)
      ≤ ∑ _Y ∈ PY, ∑ _Z ∈ PZ, ∑ _D ∈ PD, ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
        Finset.sum_le_sum fun Y hY => Finset.sum_le_sum fun Z hZ =>
          Finset.sum_le_sum fun D hD => hinner Y hY Z hZ D hD
    _ = (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by
        simp only [PY, PZ, PD, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
private lemma sparse_prof_bound
    {m N Δ0 Msum Kint y z d A B : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hKint : 1 ≤ Kint)
    (hy1 : 1 ≤ y) (hyM : y ≤ Msum) (hz1 : 1 ≤ z) (hzM : z ≤ Msum) (hd1 : 1 ≤ d)
    (hdA : d ≤ A) (hAB : A ≤ B) (hKint_le_A : Kint * (y + z) ≤ A)
    {p δ η : ℝ} (hp0 : 0 ≤ p) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ_le_ΔB : δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * (B : ℝ))
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hcase1_b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hbase_ge : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hcase2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η) :
    (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
      (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤
    η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
  have hdB : d ≤ B := le_trans hdA hAB
  have hAB_ge : d + Kint * (y + z) ≤ A + B := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_bound : (m.choose y : ℝ) * (m.choose z : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A := by
    calc
      (m.choose y : ℝ) * (m.choose z : ℝ)
        ≤ (m : ℝ) ^ y * (m : ℝ) ^ z :=
          mul_le_mul (choose_le_pow_real m y) (choose_le_pow_real m z)
            (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg m) y)
      _ = (m : ℝ) ^ (y + z) := (pow_add _ _ _).symm
      _ ≤ ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A :=
          pow_le_rpow_inv_pow hm1 hKint hKint_le_A
  have hη_AB :
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤ η ^ (A + B) := by
    by_cases hcase : Kint * d ≤ B
    · have hN_bound : (N.choose d : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B :=
        (choose_le_pow_real N d).trans (pow_le_rpow_inv_pow hN1 hKint hcase)
      have h1 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (y : ℝ) * p ≤ η := by
        have hyM' : (y : ℝ) ≤ (Msum : ℝ) := Nat.cast_le.mpr hyM
        have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
        have hmle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyM' h0) hp0
        exact hmle.trans hcase1_a
      have h2 : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (z : ℝ) * p ≤ η := by
        have hzM' : (z : ℝ) ≤ (Msum : ℝ) := Nat.cast_le.mpr hzM
        have h0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        have hnle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzM' h0) hp0
        exact hnle.trans hcase1_b
      have hprod1 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B :=
        mul_le_mul hm_bound hN_bound (Nat.cast_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) A)
      have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
      calc
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
            (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
          = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
        _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A *
              ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ B) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
            mul_le_mul_of_nonneg_right hprod1 hyzp_nonneg
        _ = ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (y : ℝ) * p) ^ A *
              ((N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (z : ℝ) * p) ^ B := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ η ^ A * η ^ B :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity) h1 A)
              (pow_le_pow_left₀ (by positivity) h2 B)
              (by positivity) (pow_nonneg hη0.le A)
        _ = η ^ (A + B) := (pow_add η A B).symm
    · set S := Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ))
      have hrad_nonneg : 0 ≤ Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ) := by positivity
      have hSsq : S ^ 2 = Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ) :=
        Real.sq_sqrt hrad_nonneg
      have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hS_ge_y : (y : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hyM) hbase_ge
      have hS_ge_z : (z : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hzM) hbase_ge
      have hSy_ge1 : 1 ≤ S / (y : ℝ) := (one_le_div hypos).mpr hS_ge_y
      have hSz_ge1 : 1 ≤ S / (z : ℝ) := (one_le_div hzpos).mpr hS_ge_z
      have hB_le : (B : ℝ) ≤ (Kint : ℝ) * (d : ℝ) := by
        have hnat : B ≤ Kint * d := by omega
        exact_mod_cast hnat
      have hyz_bound : (y : ℝ) * (z : ℝ) ≤ ((Δ0 : ℝ) * (Kint : ℝ) / δ) * (d : ℝ) := by
        have h1 : δ * ((y : ℝ) * (z : ℝ)) ≤ (Δ0 : ℝ) * (Kint : ℝ) * (d : ℝ) := by
          have hΔ0 : (0 : ℝ) ≤ (Δ0 : ℝ) := Nat.cast_nonneg Δ0
          calc
            δ * ((y : ℝ) * (z : ℝ)) = δ * (y : ℝ) * (z : ℝ) := by ring
            _ ≤ (Δ0 : ℝ) * (B : ℝ) := hδ_le_ΔB
            _ ≤ (Δ0 : ℝ) * ((Kint : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_left hB_le hΔ0
            _ = (Δ0 : ℝ) * (Kint : ℝ) * (d : ℝ) := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      have hexp_le : Real.exp 1 * (N : ℝ) / (d : ℝ) ≤ (S / (y : ℝ)) * (S / (z : ℝ)) := by
        have h1 : Real.exp 1 * (N : ℝ) * ((y : ℝ) * (z : ℝ)) ≤
            Real.exp 1 * (N : ℝ) * (((Δ0 : ℝ) * (Kint : ℝ) / δ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hyz_bound (by positivity)
        have h2 : Real.exp 1 * (N : ℝ) * ((y : ℝ) * (z : ℝ)) ≤ S ^ 2 * (d : ℝ) := by
          rw [hSsq]; linarith
        rw [div_mul_div_comm, div_le_div_iff₀ hdpos (mul_pos hypos hzpos)]
        linarith
      have hN_bound : (N.choose d : ℝ) ≤ (S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B := by
        calc
          (N.choose d : ℝ)
            ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow N hd1
          _ ≤ ((S / (y : ℝ)) * (S / (z : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) hexp_le d
          _ = (S / (y : ℝ)) ^ d * (S / (z : ℝ)) ^ d := mul_pow _ _ d
          _ ≤ (S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B :=
              mul_le_mul (pow_le_pow_right₀ hSy_ge1 hdA) (pow_le_pow_right₀ hSz_ge1 hdB)
                (by positivity) (by positivity)
      have hprod2 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B) :=
        mul_le_mul hm_bound hN_bound (Nat.cast_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) A)
      have hSp_le : S * p ≤ η := by
        have hm_rpow : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) :=
          Real.one_le_rpow hm1 (by positivity)
        have hSp0 : 0 ≤ S * p := mul_nonneg (Real.sqrt_nonneg _) hp0
        have h1 : S * p ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (S * p) :=
          le_mul_of_one_le_left hSp0 hm_rpow
        calc S * p ≤ (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (S * p) := h1
          _ = (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p := by ring
          _ ≤ η := hcase2
      have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
      have hcancel :
          (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A * ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B)) *
            ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) =
          ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p) ^ A * (S * p) ^ B := by
        rw [pow_add, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
        have hyA : (y : ℝ) ^ A ≠ 0 := pow_ne_zero A hypos.ne'
        have hzB : (z : ℝ) ^ B ≠ 0 := pow_ne_zero B hzpos.ne'
        field_simp
      calc
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
            (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
          = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
        _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ))) ^ A *
              ((S / (y : ℝ)) ^ A * (S / (z : ℝ)) ^ B)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
            mul_le_mul_of_nonneg_right hprod2 hyzp_nonneg
        _ = ((m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * S * p) ^ A * (S * p) ^ B := hcancel
        _ ≤ η ^ A * η ^ B :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity) hcase2 A)
              (pow_le_pow_left₀ (by positivity) hSp_le B)
              (by positivity) (pow_nonneg hη0.le A)
        _ = η ^ (A + B) := (pow_add η A B).symm
  calc
    (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
      ≤ η ^ (A + B) := hη_AB
    _ ≤ η ^ (d + Kint * (y + z)) := pow_le_pow_of_le_one hη0.le hη1.le hAB_ge
    _ = η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
        rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, mul_assoc]
theorem prob_sparse_inter_bad_le
    {m N Δ0 Msum Kint : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ0) (hKint : 1 ≤ Kint)
    {p δ K1 η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hK1 : 0 ≤ K1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hcase1_b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hbase_ge : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hcase2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
          ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
            δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
        then boolMatWeight p M else 0)
    ≤ 16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let Prof : (d : ℕ) → Finset (Fin d → ℕ) := fun d =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc 1 Δ0
  let GoodProf (y z d : ℕ) (α β : Fin d → ℕ) : Prop :=
    let A := ∑ k : Fin d, α k
    let B := ∑ k : Fin d, β k
    Kint * (y + z) ≤ A ∧ A ≤ B ∧ δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * (B : ℝ)
  let HasWit (y z d : ℕ) (α β : Fin d → ℕ) (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
      ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
        Disjoint Y Z ∧
        ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
            α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
            β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
  have hcov_y : ∀ M : Fin m → Fin N → Bool,
      ((∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
        ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
          δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)) →
      ∃ y ∈ Finset.Icc 1 Msum, ∃ z ∈ Finset.Icc 1 Msum, ∃ d ∈ Finset.Icc 1 N,
        ∃ α ∈ Prof d, ∃ β ∈ Prof d, GoodProf y z d α β ∧ HasWit y z d α β M := by
    rintro M ⟨hdeg, Y0, Z0, hdisj0, hsum0, hlt0⟩
    set D0 := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y0 u ∧ 1 ≤ degIn M Z0 u)
    have hsym : ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
        δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ) ∧
        let D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
        ∑ u ∈ D, degIn M Y u ≤ ∑ u ∈ D, degIn M Z u := by
      by_cases hle : ∑ u ∈ D0, degIn M Y0 u ≤ ∑ u ∈ D0, degIn M Z0 u
      · exact ⟨Y0, Z0, hdisj0, hsum0, hlt0, hle⟩
      · refine ⟨Z0, Y0, hdisj0.symm, by omega, ?_, ?_⟩
        · rw [bipEdges_comm]
          linarith
        · have hDeq : Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Z0 u ∧ 1 ≤ degIn M Y0 u) = D0 := by
            ext u; simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
          rw [hDeq]
          omega
    rcases hsym with ⟨Y, Z, hdisj, hsum, hlt, hAB⟩
    set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
    set y := Y.card
    set z := Z.card
    set d := D.card
    have hbip_pos : 0 < bipEdges M Y Z := by
      have h0 : 0 ≤ δ * (y : ℝ) * (z : ℝ) + K1 * ((y : ℝ) + (z : ℝ)) := by positivity
      have h1 : (0 : ℝ) < (bipEdges M Y Z : ℝ) := lt_of_le_of_lt h0 hlt
      exact_mod_cast h1
    have hy1 : 1 ≤ y := by
      by_contra hy0
      have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      have hle : bipEdges M Y Z ≤ 0 := by
        calc bipEdges M Y Z ≤ Y.card * Z.card := bipEdges_le_card_mul M Y Z
          _ = 0 := by simp [hYe]
      omega
    have hz1 : 1 ≤ z := by
      by_contra hz0
      have hZe : Z = ∅ := Finset.card_eq_zero.mp (by omega)
      have hle : bipEdges M Y Z ≤ 0 := by
        calc bipEdges M Y Z ≤ Y.card * Z.card := bipEdges_le_card_mul M Y Z
          _ = 0 := by simp [hZe]
      omega
    have hbip_sum := bipEdges_le_sum_degIn M Y Z
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
      change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
      rw [hDe, Finset.sum_empty] at hbip_sum
      omega
    have hdN : d ≤ N := by
      calc d ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    let eD : D ≃ Fin d := D.equivFinOfCardEq rfl
    let α : Fin d → ℕ := fun k => degIn M Y (eD.symm k).1
    let β : Fin d → ℕ := fun k => degIn M Z (eD.symm k).1
    have hα_mem : α ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.1, le_trans (degIn_mono M (Finset.subset_univ Y) _) (hdeg _)⟩
    have hβ_mem : β ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.2, le_trans (degIn_mono M (Finset.subset_univ Z) _) (hdeg _)⟩
    have hsumα : ∑ k : Fin d, α k = ∑ u ∈ D, degIn M Y u := by
      calc
        ∑ k : Fin d, α k = ∑ x : D, degIn M Y x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Y u := Finset.sum_coe_sort D _
    have hsumβ : ∑ k : Fin d, β k = ∑ u ∈ D, degIn M Z u := by
      calc
        ∑ k : Fin d, β k = ∑ x : D, degIn M Z x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Z u := Finset.sum_coe_sort D _
    have hbip_le_ΔA : bipEdges M Y Z ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
      calc
        bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u := hbip_sum
        _ ≤ ∑ u ∈ D, degIn M Y u * Δ0 := by
          refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ?_
          exact le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u)
        _ = (∑ u ∈ D, degIn M Y u) * Δ0 := (Finset.sum_mul _ _ _).symm
        _ = Δ0 * ∑ u ∈ D, degIn M Y u := mul_comm _ _
    have hbip_real : (bipEdges M Y Z : ℝ) ≤ (Δ0 : ℝ) * (∑ u ∈ D, degIn M Y u : ℕ) := by
      exact_mod_cast hbip_le_ΔA
    have hKint_le_A : Kint * (y + z) ≤ ∑ k : Fin d, α k := by
      rw [hsumα]
      have hΔpos : (0 : ℝ) < (Δ0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (Kint : ℝ) * (Δ0 : ℝ) * ((y : ℝ) + (z : ℝ)) <
          (Δ0 : ℝ) * ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        have hδyz : 0 ≤ δ * (y : ℝ) * (z : ℝ) := by positivity
        have h2 : (Kint : ℝ) * (Δ0 : ℝ) * ((y : ℝ) + (z : ℝ)) ≤ K1 * ((y : ℝ) + (z : ℝ)) :=
          mul_le_mul_of_nonneg_right hK1_ge (by positivity)
        linarith
      have h2 : (Kint : ℝ) * ((y : ℝ) + (z : ℝ)) < ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        nlinarith
      have h3 : ((Kint * (y + z) : ℕ) : ℝ) < ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add]
        exact h2
      exact Nat.le_of_lt (Nat.cast_lt.mp h3)
    have hδ_le_ΔB : δ * (y : ℝ) * (z : ℝ) ≤ (Δ0 : ℝ) * ((∑ k : Fin d, β k : ℕ) : ℝ) := by
      rw [hsumβ]
      have hK1yz : 0 ≤ K1 * ((y : ℝ) + (z : ℝ)) := by positivity
      have hAB' : ((∑ u ∈ D, degIn M Y u : ℕ) : ℝ) ≤ ((∑ u ∈ D, degIn M Z u : ℕ) : ℝ) :=
        Nat.cast_le.mpr hAB
      have hΔ0 : (0 : ℝ) ≤ (Δ0 : ℝ) := Nat.cast_nonneg Δ0
      nlinarith
    refine ⟨y, Finset.mem_Icc.mpr ⟨hy1, by omega⟩,
      z, Finset.mem_Icc.mpr ⟨hz1, by omega⟩,
      d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
      α, hα_mem, β, hβ_mem, ⟨hKint_le_A, by rw [hsumα, hsumβ]; exact hAB, hδ_le_ΔB⟩, ?_⟩
    refine ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj,
      D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    intro _ u hu
    simp [α, β, eD]
  have hprof_bound : ∀ y ∈ Finset.Icc 1 Msum, ∀ z ∈ Finset.Icc 1 Msum, ∀ d ∈ Finset.Icc 1 N,
      ∀ α ∈ Prof d, ∀ β ∈ Prof d, GoodProf y z d α β →
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) ≤
      η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
    intro y hy z hz d hd α hα β hβ hgood
    rw [Finset.mem_Icc] at hy hz hd
    simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc] at hα hβ
    have hdA : d ≤ ∑ k : Fin d, α k := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum fun k _ => (hα k).1
    exact sparse_prof_bound hm hN hKint hy.1 hy.2 hz.1 hz.2 hd.1 hdA hgood.2.1 hgood.1
      hp0 hδ hη0 hη1 hgood.2.2 hcase1_a hcase1_b hbase_ge hcase2
  have hunion :
      ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
              δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
          then boolMatWeight p M else 0) ≤
      ∑ y ∈ Finset.Icc 1 Msum, ∑ z ∈ Finset.Icc 1 Msum, ∑ d ∈ Finset.Icc 1 N,
        ∑ α ∈ Prof d, ∑ β ∈ Prof d,
          ∑ M : Fin m → Fin N → Bool,
            (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Msum) _ _ hcov_y).trans ?_
    refine Finset.sum_le_sum fun y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Msum) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 N) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun α _ => ?_
    exact sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)
  have hcardProf : ∀ d : ℕ, ((Prof d).card : ℝ) = (Δ0 : ℝ) ^ d := by
    intro d
    have hnat : (Prof d).card = Δ0 ^ d := by
      simp [Prof, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
              δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
          then boolMatWeight p M else 0)
      ≤ ∑ y ∈ Finset.Icc 1 Msum, ∑ z ∈ Finset.Icc 1 Msum, ∑ d ∈ Finset.Icc 1 N,
          ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) := by
        refine hunion.trans (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_)
        by_cases hgood : GoodProf y z d α β
        · have hle_wit :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) =
              ∑ M : Fin m → Fin N → Bool,
                (if HasWit y z d α β M then boolMatWeight p M else 0) := by
            refine Finset.sum_congr rfl fun M _ => by simp [hgood]
          rw [hle_wit]
          exact (sum_boolMatWeight_fixed_profile_le hp0 hp1 y z d α β).trans
            (hprof_bound y hy z hz d hd α hα β hβ hgood)
        · have hzero :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) = 0 := by
            refine Finset.sum_eq_zero fun M _ => by simp [hgood]
          rw [hzero]
          positivity
    _ = (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) *
        (∑ y ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ y) *
        (∑ z ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ z) := by
        have hinner : ∀ y z d : ℕ,
            ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) =
              ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z d
          simp only [Finset.sum_const, nsmul_eq_mul, hcardProf]
          rw [mul_pow, ← pow_mul]
          ring
        simp_rw [hinner]
        have hsum1 : ∀ y z : ℕ,
            ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z
          rw [Finset.sum_mul, Finset.sum_mul]
        have hsum2 : ∀ y : ℕ,
            ∑ z ∈ Finset.Icc 1 Msum,
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y *
                (∑ z ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ z) := by
          intro y
          rw [← Finset.mul_sum]
        simp_rw [hsum1, hsum2, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * ((Δ0 : ℝ) ^ 2 * η)) * (2 * η ^ Kint) * (2 * η ^ Kint) := by
        have hs1 := sum_Icc_pow_le_two_mul (by positivity : 0 ≤ (Δ0 : ℝ) ^ 2 * η) hgeom N
        have hs2 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Msum
        have hpos1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos2 : 0 ≤ ∑ y ∈ Finset.Icc 1 Msum, (η ^ Kint) ^ y :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (mul_le_mul hs1 hs2 hpos2 (by positivity)) hs2 hpos2 (by positivity)
    _ ≤ 16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
        have hnonneg : 0 ≤ (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by positivity
        linarith
theorem prob_asym_inter_bad_le
    {m N Δ0 Ymax Zmin_mult Zmax C_asym Kint : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hΔ : 1 ≤ Δ0) (hKint : 1 ≤ Kint)
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hcase1_a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hcase1_b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Zmax : ℝ) * p ≤ η)
    (hbase_ge : (Zmax : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hcase2_a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hcase2_b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
          (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
            (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
          ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
            Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
            C_asym * Z.card < bipEdges M Y Z
        then boolMatWeight p M else 0)
    ≤ 8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let Prof : (d : ℕ) → Finset (Fin d → ℕ) := fun d =>
    Fintype.piFinset fun _ : Fin d => Finset.Icc 1 Δ0
  let GoodProf (y z d : ℕ) (α β : Fin d → ℕ) : Prop :=
    2 * Kint * y ≤ (∑ k : Fin d, α k) ∧ 2 * Kint * z ≤ (∑ k : Fin d, β k)
  let HasWit (y z d : ℕ) (α β : Fin d → ℕ) (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard y,
      ∃ Z ∈ (Finset.univ : Finset (Fin m)).powersetCard z,
        Disjoint Y Z ∧
        ∃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ∀ hD : D.card = d, ∀ u (hu : u ∈ D),
            α ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Y u ∧
            β ((D.equivFinOfCardEq hD) ⟨u, hu⟩) ≤ degIn M Z u
  have hcov_y : ∀ M : Fin m → Fin N → Bool,
      ((∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
        (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
          (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
        ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
          Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
          C_asym * Z.card < bipEdges M Y Z) →
      ∃ y ∈ Finset.Icc 1 Ymax, ∃ z ∈ Finset.Icc 1 Zmax, ∃ d ∈ Finset.Icc 1 N,
        ∃ α ∈ Prof d, ∃ β ∈ Prof d, GoodProf y z d α β ∧ HasWit y z d α β M := by
    rintro M ⟨hdeg, hP53, Y, Z, hdisj, hy1, hyMax, hZmin, hzMax, hlt⟩
    set D := Finset.univ.filter (fun u : Fin N => 1 ≤ degIn M Y u ∧ 1 ≤ degIn M Z u)
    set y := Y.card
    set z := Z.card
    set d := D.card
    have hz1 : 1 ≤ z := by
      have hZm1 : 1 ≤ Zmin_mult := le_trans (Nat.mul_pos (by omega) (by omega)) hZmin1
      have : 1 * 1 ≤ Zmin_mult * y := Nat.mul_le_mul hZm1 hy1
      omega
    have hbip_sum := bipEdges_le_sum_degIn M Y Z
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hDe : D = ∅ := Finset.card_eq_zero.mp (by omega)
      change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
      rw [hDe, Finset.sum_empty] at hbip_sum
      omega
    have hdN : d ≤ N := by
      calc d ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    let eD : D ≃ Fin d := D.equivFinOfCardEq rfl
    let α : Fin d → ℕ := fun k => degIn M Y (eD.symm k).1
    let β : Fin d → ℕ := fun k => degIn M Z (eD.symm k).1
    have hα_mem : α ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.1, le_trans (degIn_mono M (Finset.subset_univ Y) _) (hdeg _)⟩
    have hβ_mem : β ∈ Prof d := by
      simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hu := (Finset.mem_filter.mp (eD.symm k).2).2
      exact ⟨hu.2, le_trans (degIn_mono M (Finset.subset_univ Z) _) (hdeg _)⟩
    have hsumα : ∑ k : Fin d, α k = ∑ u ∈ D, degIn M Y u := by
      calc
        ∑ k : Fin d, α k = ∑ x : D, degIn M Y x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Y u := Finset.sum_coe_sort D _
    have hsumβ : ∑ k : Fin d, β k = ∑ u ∈ D, degIn M Z u := by
      calc
        ∑ k : Fin d, β k = ∑ x : D, degIn M Z x.1 := Fintype.sum_equiv eD.symm _ _ (fun _ => rfl)
        _ = ∑ u ∈ D, degIn M Z u := Finset.sum_coe_sort D _
    have hA_ge : 2 * Kint * y ≤ ∑ k : Fin d, α k := by
      rw [hsumα]
      have hbip_le_ΔA : bipEdges M Y Z ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
        calc
          bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u := hbip_sum
          _ ≤ ∑ u ∈ D, degIn M Y u * Δ0 := by
            refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ ?_
            exact le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u)
          _ = (∑ u ∈ D, degIn M Y u) * Δ0 := (Finset.sum_mul _ _ _).symm
          _ = Δ0 * ∑ u ∈ D, degIn M Y u := mul_comm _ _
      have h1 : Δ0 * (2 * Kint * y) ≤ Δ0 * ∑ u ∈ D, degIn M Y u := by
        calc
          Δ0 * (2 * Kint * y) = (2 * Kint * Δ0) * y := by ring
          _ ≤ Zmin_mult * y := Nat.mul_le_mul_right y hZmin2
          _ ≤ z := hZmin
          _ ≤ C_asym * z := Nat.le_mul_of_pos_left z (by omega)
          _ ≤ bipEdges M Y Z := Nat.le_of_lt hlt
          _ ≤ Δ0 * ∑ u ∈ D, degIn M Y u := hbip_le_ΔA
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hB_ge : 2 * Kint * z ≤ ∑ k : Fin d, β k := by
      rw [hsumβ]
      set Dhi := D.filter (fun u => 8 ≤ degIn M Y u)
      set Dlo := D.filter (fun u => ¬ (8 ≤ degIn M Y u))
      have hsplit : ∑ u ∈ D, degIn M Y u * degIn M Z u =
          (∑ u ∈ Dhi, degIn M Y u * degIn M Z u) + (∑ u ∈ Dlo, degIn M Y u * degIn M Z u) :=
        (Finset.sum_filter_add_sum_filter_not D (fun u => 8 ≤ degIn M Y u) _).symm
      have hhi : ∑ u ∈ Dhi, degIn M Y u * degIn M Z u ≤ z := by
        have hDhi_le : Dhi.card ≤ y := by
          have hsub : Dhi ⊆ Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Y u) := by
            intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
          exact le_trans (Finset.card_le_card hsub) (hP53 Y hyMax)
        calc
          ∑ u ∈ Dhi, degIn M Y u * degIn M Z u
            ≤ ∑ _u ∈ Dhi, (Δ0 * Δ0) := by
              refine Finset.sum_le_sum fun u _ => Nat.mul_le_mul
                (le_trans (degIn_mono M (Finset.subset_univ Y) u) (hdeg u))
                (le_trans (degIn_mono M (Finset.subset_univ Z) u) (hdeg u))
          _ = Dhi.card * (Δ0 * Δ0) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ y * (Δ0 * Δ0) := Nat.mul_le_mul_right _ hDhi_le
          _ = (Δ0 * Δ0) * y := mul_comm _ _
          _ ≤ Zmin_mult * y := Nat.mul_le_mul_right y hZmin1
          _ ≤ z := hZmin
      have hlo : ∑ u ∈ Dlo, degIn M Y u * degIn M Z u ≤ 7 * ∑ u ∈ D, degIn M Z u := by
        calc
          ∑ u ∈ Dlo, degIn M Y u * degIn M Z u
            ≤ ∑ u ∈ Dlo, 7 * degIn M Z u := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hlt8 := (Finset.mem_filter.mp hu).2
              exact Nat.mul_le_mul_right _ (by omega)
          _ = 7 * ∑ u ∈ Dlo, degIn M Z u := (Finset.mul_sum _ _ _).symm
          _ ≤ 7 * ∑ u ∈ D, degIn M Z u :=
              Nat.mul_le_mul_left 7 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hbip_le : bipEdges M Y Z ≤ z + 7 * ∑ u ∈ D, degIn M Z u := by
        change bipEdges M Y Z ≤ ∑ u ∈ D, degIn M Y u * degIn M Z u at hbip_sum
        omega
      have hCasym_z : (1 + 14 * Kint) * z ≤ C_asym * z := Nat.mul_le_mul_right z hCasym
      have h14 : 14 * Kint * z < 7 * ∑ u ∈ D, degIn M Z u := by
        have : z + 14 * Kint * z = (1 + 14 * Kint) * z := by ring
        omega
      have h7 : 7 * (2 * Kint * z) = 14 * Kint * z := by ring
      omega
    refine ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyMax⟩,
      z, Finset.mem_Icc.mpr ⟨hz1, hzMax⟩,
      d, Finset.mem_Icc.mpr ⟨hd1, hdN⟩,
      α, hα_mem, β, hβ_mem, ⟨hA_ge, hB_ge⟩, ?_⟩
    refine ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hdisj,
      D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    intro _ u hu
    simp [α, β, eD]
  have hprof_bound : ∀ y ∈ Finset.Icc 1 Ymax, ∀ z ∈ Finset.Icc 1 Zmax, ∀ d ∈ Finset.Icc 1 N,
      ∀ α ∈ Prof d, ∀ β ∈ Prof d, GoodProf y z d α β →
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
        (y : ℝ) ^ (∑ k : Fin d, α k) * (z : ℝ) ^ (∑ k : Fin d, β k) *
        p ^ ((∑ k : Fin d, α k) + (∑ k : Fin d, β k)) ≤
      η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
    intro y hy z hz d hd α hα β hβ hgood
    rw [Finset.mem_Icc] at hy hz hd
    simp only [Prof, Fintype.mem_piFinset, Finset.mem_Icc] at hα hβ
    set A := ∑ k : Fin d, α k
    set B := ∑ k : Fin d, β k
    have hdA : d ≤ A := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum fun k _ => (hα k).1
    have hdB : d ≤ B := by
      calc d = ∑ _k : Fin d, 1 := by simp
        _ ≤ ∑ k : Fin d, β k := Finset.sum_le_sum fun k _ => (hβ k).1
    have hAB_ge : d + Kint * (y + z) ≤ A + B := by
      have h1 : 2 * Kint * y ≤ A := hgood.1
      have h2 : 2 * Kint * z ≤ B := hgood.2
      have h3 : 2 * (d + Kint * (y + z)) ≤ 2 * (A + B) := by
        calc
          2 * (d + Kint * (y + z)) = d + d + (2 * Kint * y + 2 * Kint * z) := by ring
          _ ≤ A + B + (A + B) := by omega
          _ = 2 * (A + B) := by ring
      omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2K : 1 ≤ 2 * Kint := by omega
    have hcast2K : ((2 * Kint : ℕ) : ℝ) = (2 * Kint : ℝ) := by push_cast; rfl
    have hm_y : (m.choose y : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A := by
      rw [← hcast2K]
      exact (choose_le_pow_real m y).trans (pow_le_rpow_inv_pow hm1 h2K hgood.1)
    have hm_z : (m.choose z : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
      rw [← hcast2K]
      exact (choose_le_pow_real m z).trans (pow_le_rpow_inv_pow hm1 h2K hgood.2)
    have hη_AB :
        (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) ≤ η ^ (A + B) := by
      by_cases hcase : 2 * Kint * d ≤ B
      ·
        have hN_d : (N.choose d : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
          rw [← hcast2K]
          exact (choose_le_pow_real N d).trans (pow_le_rpow_inv_pow hN1 h2K hcase)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (y : ℝ) * p ≤ η := by
          have hyM : (y : ℝ) ≤ (Ymax : ℝ) := Nat.cast_le.mpr hy.2
          have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
            Real.rpow_nonneg (Nat.cast_nonneg m) _
          nlinarith [mul_le_mul_of_nonneg_left hyM h0]
        have h2 : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (z : ℝ) * p ≤ η := by
          have hzM : (z : ℝ) ≤ (Zmax : ℝ) := Nat.cast_le.mpr hz.2
          have h0 : 0 ≤ ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
            Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) _
          nlinarith [mul_le_mul_of_nonneg_left hzM h0]
        have hmN_rpow :
            (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) =
            ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) :=
          (Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg N)).symm
        have hprod1 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
            (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
          calc
            (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)
              ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B) *
                  ((N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B :=
                mul_le_mul (mul_le_mul hm_y hm_z (Nat.cast_nonneg _) (by positivity)) hN_d
                  (Nat.cast_nonneg _) (by positivity)
            _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) *
                    (N : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
                rw [mul_pow]; ring
            _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                  (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B := by
                rw [hmN_rpow]
        have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
        calc
          (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
              (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
            = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
          _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
              mul_le_mul_of_nonneg_right hprod1 hyzp_nonneg
          _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (y : ℝ) * p) ^ A *
                (((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (z : ℝ) * p) ^ B := by
              rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ η ^ A * η ^ B :=
              mul_le_mul
                (pow_le_pow_left₀ (by positivity) h1 A)
                (pow_le_pow_left₀ (by positivity) h2 B)
                (by positivity) (pow_nonneg hη0.le A)
          _ = η ^ (A + B) := (pow_add η A B).symm
      ·
        set S := Real.sqrt (Real.exp 1 * (N : ℝ))
        have hSsq : S ^ 2 = Real.exp 1 * (N : ℝ) := Real.sq_sqrt (by positivity)
        have hz_lt_d : z < d := by
          have h1 : 2 * Kint * z < 2 * Kint * d := lt_of_le_of_lt hgood.2 (by omega)
          exact Nat.lt_of_mul_lt_mul_left h1
        have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hzd : (z : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hz_lt_d)
        have hS_ge_z : (z : ℝ) ≤ S := le_trans (Nat.cast_le.mpr hz.2) hbase_ge
        have hS_ge1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast hz.1) hS_ge_z
        have hSz_ge1 : 1 ≤ S / (z : ℝ) := (one_le_div hzpos).mpr hS_ge_z
        have hexp_le : Real.exp 1 * (N : ℝ) / (d : ℝ) ≤ S * (S / (z : ℝ)) := by
          rw [← hSsq, mul_div_assoc', sq]
          exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            hzpos hzd
        have hN_d : (N.choose d : ℝ) ≤ S ^ A * (S / (z : ℝ)) ^ B := by
          calc
            (N.choose d : ℝ)
              ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow N hd.1
            _ ≤ (S * (S / (z : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hexp_le d
            _ = S ^ d * (S / (z : ℝ)) ^ d := mul_pow _ _ d
            _ ≤ S ^ A * (S / (z : ℝ)) ^ B :=
                mul_le_mul (pow_le_pow_right₀ hS_ge1 hdA) (pow_le_pow_right₀ hSz_ge1 hdB)
                  (by positivity) (by positivity)
        have h1 : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p ≤ η := by
          have hyM : (y : ℝ) ≤ (Ymax : ℝ) := Nat.cast_le.mpr hy.2
          have h0 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S :=
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.sqrt_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hyM h0, hcase2_a]
        have hprod2 : (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) ≤
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
            (S ^ A * (S / (z : ℝ)) ^ B) :=
          mul_le_mul (mul_le_mul hm_y hm_z (Nat.cast_nonneg _) (by positivity)) hN_d
            (Nat.cast_nonneg _) (by positivity)
        have hyzp_nonneg : 0 ≤ (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B) := by positivity
        have hcancel :
            (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
              ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
              (S ^ A * (S / (z : ℝ)) ^ B)) *
              ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) =
            ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p) ^ A *
              ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * p) ^ B := by
          rw [pow_add, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          have hzB : (z : ℝ) ^ B ≠ 0 := pow_ne_zero B hzpos.ne'
          field_simp
        calc
          (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
              (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
            = ((m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) := by ring
          _ ≤ (((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ A *
                ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ))) ^ B *
                (S ^ A * (S / (z : ℝ)) ^ B)) *
                ((y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)) :=
              mul_le_mul_of_nonneg_right hprod2 hyzp_nonneg
          _ = ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * (y : ℝ) * p) ^ A *
                ((m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * S * p) ^ B := hcancel
          _ ≤ η ^ A * η ^ B :=
              mul_le_mul
                (pow_le_pow_left₀ (by positivity) h1 A)
                (pow_le_pow_left₀ (by positivity) hcase2_b B)
                (by positivity) (pow_nonneg hη0.le A)
          _ = η ^ (A + B) := (pow_add η A B).symm
    calc
      (m.choose y : ℝ) * (m.choose z : ℝ) * (N.choose d : ℝ) *
          (y : ℝ) ^ A * (z : ℝ) ^ B * p ^ (A + B)
        ≤ η ^ (A + B) := hη_AB
      _ ≤ η ^ (d + Kint * (y + z)) := pow_le_pow_of_le_one hη0.le hη1.le hAB_ge
      _ = η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, mul_assoc]
  have hunion :
      ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
              (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
              Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
              C_asym * Z.card < bipEdges M Y Z
          then boolMatWeight p M else 0) ≤
      ∑ y ∈ Finset.Icc 1 Ymax, ∑ z ∈ Finset.Icc 1 Zmax, ∑ d ∈ Finset.Icc 1 N,
        ∑ α ∈ Prof d, ∑ β ∈ Prof d,
          ∑ M : Fin m → Fin N → Bool,
            (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) := by
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Ymax) _ _ hcov_y).trans ?_
    refine Finset.sum_le_sum fun y _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 Zmax) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Finset.Icc 1 N) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun d _ => ?_
    refine (sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)).trans ?_
    refine Finset.sum_le_sum fun α _ => ?_
    exact sum_boolMatWeight_union hp0 hp1 (Prof d) _ _ (fun _ h => h)
  have hcardProf : ∀ d : ℕ, ((Prof d).card : ℝ) = (Δ0 : ℝ) ^ d := by
    intro d
    have hnat : (Prof d).card = Δ0 ^ d := by
      simp [Prof, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  calc
    ∑ M : Fin m → Fin N → Bool,
        (if (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
            (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
              (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
            ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
              Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Zmax ∧
              C_asym * Z.card < bipEdges M Y Z
          then boolMatWeight p M else 0)
      ≤ ∑ y ∈ Finset.Icc 1 Ymax, ∑ z ∈ Finset.Icc 1 Zmax, ∑ d ∈ Finset.Icc 1 N,
          ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) := by
        refine hunion.trans (Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => ?_)
        by_cases hgood : GoodProf y z d α β
        · have hle_wit :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) =
              ∑ M : Fin m → Fin N → Bool,
                (if HasWit y z d α β M then boolMatWeight p M else 0) := by
            refine Finset.sum_congr rfl fun M _ => by simp [hgood]
          rw [hle_wit]
          exact (sum_boolMatWeight_fixed_profile_le hp0 hp1 y z d α β).trans
            (hprof_bound y hy z hz d hd α hα β hβ hgood)
        · have hzero :
              ∑ M : Fin m → Fin N → Bool,
                (if GoodProf y z d α β ∧ HasWit y z d α β M then boolMatWeight p M else 0) = 0 := by
            refine Finset.sum_eq_zero fun M _ => by simp [hgood]
          rw [hzero]
          positivity
    _ = (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) *
        (∑ y ∈ Finset.Icc 1 Ymax, (η ^ Kint) ^ y) *
        (∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z) := by
        have hinner : ∀ y z d : ℕ,
            ∑ _α ∈ Prof d, ∑ _β ∈ Prof d, (η ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z) =
              ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z d
          simp only [Finset.sum_const, nsmul_eq_mul, hcardProf]
          rw [mul_pow, ← pow_mul]
          ring
        simp_rw [hinner]
        have hsum1 : ∀ y z : ℕ,
            ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z := by
          intro y z
          rw [Finset.sum_mul, Finset.sum_mul]
        have hsum2 : ∀ y : ℕ,
            ∑ z ∈ Finset.Icc 1 Zmax,
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y * (η ^ Kint) ^ z =
              (∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d) * (η ^ Kint) ^ y *
                (∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z) := by
          intro y
          rw [← Finset.mul_sum]
        simp_rw [hsum1, hsum2, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 * ((Δ0 : ℝ) ^ 2 * η)) * (2 * η ^ Kint) * (2 * η ^ Kint) := by
        have hs1 := sum_Icc_pow_le_two_mul (by positivity : 0 ≤ (Δ0 : ℝ) ^ 2 * η) hgeom N
        have hs2 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Ymax
        have hs3 := sum_Icc_pow_le_two_mul (pow_nonneg hη0.le Kint) hgeom2 Zmax
        have hpos1 : 0 ≤ ∑ d ∈ Finset.Icc 1 N, ((Δ0 : ℝ) ^ 2 * η) ^ d :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos2 : 0 ≤ ∑ y ∈ Finset.Icc 1 Ymax, (η ^ Kint) ^ y :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpos3 : 0 ≤ ∑ z ∈ Finset.Icc 1 Zmax, (η ^ Kint) ^ z :=
          Finset.sum_nonneg fun _ _ => by positivity
        refine mul_le_mul (mul_le_mul hs1 hs2 hpos2 (by positivity)) hs3 hpos3 (by positivity)
    _ = 8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by ring
private lemma closedOffDiag_partC_le
    {m N Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum t L : ℕ}
    (hYmax : 1 ≤ Ymax) {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (a : Fin m → ℕ)
    (D0 Dbig : Finset (Fin m)) (Dx : ℕ → Finset (Fin m))
    (hD0_def : ∀ i ∈ D0, a i < C_big)
    (hDx_sub : ∀ x, ∀ i ∈ Dx x, i ∈ Dbig ∧ 2 ^ (x - 1) ≤ a i ∧ a i < 2 ^ x)
    (hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx)
    (hdisj_D0_Dx : ∀ x, Disjoint D0 (Dx x))
    (hD0_card : D0.card ≤ Δ0 * t) (hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t)
    (hMsum : Δ0 * t + Δ0 * t ≤ Msum)
    (hP2 : ∑ i ∈ Dbig, a i ≤ C_big * t)
    (hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ))
    (hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ))
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)))
    (hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
      Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ)) :
    2 * ((∑ p ∈ (D0 ×ˢ Dbig).filter (fun p => (interGraph (boolSets M)).Adj p.1 p.2),
            a p.1 * a p.2 : ℕ) : ℝ) ≤
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ))) := by
  classical
  set H := interGraph (boolSets M)
  set E0B := (D0 ×ˢ Dbig).filter (fun p => H.Adj p.1 p.2)
  have hdecomp : ∑ p ∈ E0B, a p.1 * a p.2 ≤
      C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) := by
    have hsub : E0B ⊆ (Finset.Icc 1 L).biUnion fun y =>
        (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2) := by
      intro p hp
      simp only [E0B, Finset.mem_filter, Finset.mem_product] at hp
      rw [hDbig_eq, Finset.mem_biUnion] at hp
      rcases hp.1.2 with ⟨y, hy, hp2⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp.1.1, hp2⟩, hp.2⟩⟩
    calc
      ∑ p ∈ E0B, a p.1 * a p.2
        ≤ ∑ p ∈ (Finset.Icc 1 L).biUnion (fun y =>
            (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2)), a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ y ∈ Finset.Icc 1 L,
            ∑ p ∈ (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2), a p.1 * a p.2 :=
          sum_biUnion_le_nat _ _ _
      _ ≤ ∑ y ∈ Finset.Icc 1 L,
            ∑ _p ∈ (D0.product (Dx y)).filter (fun p => H.Adj p.1 p.2), (C_big * 2 ^ y) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
          exact Nat.mul_le_mul (Nat.le_of_lt (hD0_def p.1 hp.1.1))
            (Nat.le_of_lt (hDx_sub y p.2 hp.1.2).2.2)
      _ = ∑ y ∈ Finset.Icc 1 L, (C_big * 2 ^ y) * bipEdges M D0 (Dx y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_const, smul_eq_mul, mul_comm, bipEdges]
      _ = C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
  set Ssmall := (Finset.Icc 1 L).filter (fun y => (Dx y).card ≤ Ymax)
  set Slarge := (Finset.Icc 1 L).filter (fun y => ¬ (Dx y).card ≤ Ymax)
  have hsplit_S :
      ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) =
      (∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)) +
      (∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall :
      ∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) := by
    have hterm : ∀ y ∈ Ssmall,
        (bipEdges M D0 (Dx y) : ℝ) ≤
          (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by
      intro y hy
      have hyLe : (Dx y).card ≤ Ymax := (Finset.mem_filter.mp hy).2
      by_cases h0 : (Dx y).card = 0
      · have hEmpty : Dx y = ∅ := Finset.card_eq_zero.mp h0
        have hbip0 : bipEdges M D0 (Dx y) = 0 := by
          rw [hEmpty]
          have hle := bipEdges_le_card_mul M D0 ∅
          simp at hle
          exact hle
        rw [hbip0, Nat.cast_zero]
        positivity
      · by_cases hZ : Zmin_mult * (Dx y).card ≤ D0.card
        · rw [bipEdges_comm]
          have h1 := hP4 (Dx y) D0 (hdisj_D0_Dx y).symm (by omega) hyLe hZ (by omega)
          have hD0r : (D0.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast hD0_card
          have h2 : (C_asym : ℝ) * (D0.card : ℝ) ≤ (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by
            have : (0 : ℝ) ≤ (C_asym : ℝ) := Nat.cast_nonneg _
            nlinarith
          have h3 : 0 ≤ (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by positivity
          linarith
        · have hnat : bipEdges M D0 (Dx y) ≤ Zmin_mult * Ymax ^ 2 := by
            calc
              bipEdges M D0 (Dx y) ≤ D0.card * (Dx y).card := bipEdges_le_card_mul M D0 (Dx y)
              _ ≤ (Zmin_mult * (Dx y).card) * (Dx y).card := Nat.mul_le_mul_right _ (by omega)
              _ ≤ (Zmin_mult * Ymax) * Ymax :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hyLe) hyLe
              _ = Zmin_mult * Ymax ^ 2 := by ring
          have hr : (bipEdges M D0 (Dx y) : ℝ) ≤ (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2 := by
            exact_mod_cast hnat
          have h3 : 0 ≤ (C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by positivity
          linarith
    calc
      ∑ y ∈ Ssmall, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)
        ≤ ∑ y ∈ Ssmall, (2 : ℝ) ^ y *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hterm y hy) (by positivity)
      _ = (∑ y ∈ Ssmall, (2 : ℝ) ^ y) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ 4 * (Mmax : ℝ) *
            ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_pow2 (by positivity)
  have hlarge :
      ∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
      K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ)) := by
    have hYpos : (0 : ℝ) < (Ymax : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2y_le : ∀ y ∈ Slarge, (2 : ℝ) ^ y ≤ 2 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) := by
      intro y hy
      have hyIcc := (Finset.mem_filter.mp hy).1
      have hyGt := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_Icc] at hyIcc
      have hnat : 2 ^ y * Ymax ≤ 2 * (C_big * t) := by
        have hpow : 2 ^ y = 2 * 2 ^ (y - 1) := by
          have hy' : y = (y - 1) + 1 := by omega
          conv_lhs => rw [hy', pow_succ']
        calc
          2 ^ y * Ymax = 2 * (2 ^ (y - 1) * Ymax) := by rw [hpow]; ring
          _ ≤ 2 * (2 ^ (y - 1) * (Dx y).card) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
          _ = 2 * ∑ _i ∈ Dx y, 2 ^ (y - 1) := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 2 * ∑ i ∈ Dx y, a i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i hi => (hDx_sub y i hi).2.1)
          _ ≤ 2 * ∑ i ∈ Dbig, a i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset fun i hi => (hDx_sub y i hi).1)
          _ ≤ 2 * (C_big * t) := Nat.mul_le_mul_left 2 hP2
      rw [le_div_iff₀ hYpos]
      have hr : ((2 ^ y * Ymax : ℕ) : ℝ) ≤ ((2 * (C_big * t) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hr
      linarith
    have hB0 : 0 ≤ 2 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        hYpos.le
    have hsum_Slarge : ∑ y ∈ Slarge, (2 : ℝ) ^ y ≤ 4 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ) :=
      (sum_pow_two_le_two_mul_of_le Slarge hB0 h2y_le).trans_eq (by ring)
    have hdyad_Slarge :
        ∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ) ≤ 2 * (C_big : ℝ) * (t : ℝ) :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
        hsum_dyadic
    have hD0r : (D0.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast hD0_card
    calc
      ∑ y ∈ Slarge, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ)
        ≤ ∑ y ∈ Slarge, (2 : ℝ) ^ y *
            (δ * (D0.card : ℝ) * ((Dx y).card : ℝ) + K1 * ((D0.card : ℝ) + ((Dx y).card : ℝ))) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          exact hP3 D0 (Dx y) (hdisj_D0_Dx y) (by have := hDx_card y; omega)
      _ = δ * (D0.card : ℝ) * (∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
          K1 * ((D0.card : ℝ) * (∑ y ∈ Slarge, (2 : ℝ) ^ y) +
            (∑ y ∈ Slarge, (2 : ℝ) ^ y * ((Dx y).card : ℝ))) := by
          have h1 : ∀ y : ℕ,
              (2 : ℝ) ^ y * (δ * (D0.card : ℝ) * ((Dx y).card : ℝ) +
                K1 * ((D0.card : ℝ) + ((Dx y).card : ℝ))) =
              (δ * (D0.card : ℝ)) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
              (K1 * (D0.card : ℝ)) * (2 : ℝ) ^ y +
              K1 * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) := fun y => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
          K1 * (((Δ0 : ℝ) * (t : ℝ)) * (4 * (C_big : ℝ) * (t : ℝ) / (Ymax : ℝ)) +
            2 * (C_big : ℝ) * (t : ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hD0r hδ) hdyad_Slarge
              (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
              (mul_nonneg hδ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          · refine mul_le_mul_of_nonneg_left (add_le_add ?_ hdyad_Slarge) hK1
            exact mul_le_mul hD0r hsum_Slarge
              (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
          K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) +
            2 * (C_big : ℝ) * (t : ℝ)) := by ring
  have hdecomp_r : ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ) ≤
      (C_big : ℝ) * ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) := by
    calc
      ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ)
        ≤ ((C_big * ∑ y ∈ Finset.Icc 1 L, 2 ^ y * bipEdges M D0 (Dx y) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdecomp
      _ = (C_big : ℝ) * ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) := by
          push_cast; rfl
  have hcomb : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * (bipEdges M D0 (Dx y) : ℝ) ≤
      4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
      δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
      K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ)) := by
    rw [hsplit_S]
    linarith
  have hC0 : (0 : ℝ) ≤ (C_big : ℝ) := Nat.cast_nonneg _
  nlinarith
private lemma closedOffDiag_partD_le
    {m N Mmax Δ0 C_big Msum t L : ℕ}
    {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (a : Fin m → ℕ)
    (Dbig : Finset (Fin m)) (Dx : ℕ → Finset (Fin m))
    (hDx_lt : ∀ x, ∀ i ∈ Dx x, a i < 2 ^ x)
    (hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx)
    (hdisj_Dx : Pairwise (fun x y => Disjoint (Dx x) (Dx y)))
    (hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t)
    (hMsum : Δ0 * t + Δ0 * t ≤ Msum)
    (hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ))
    (hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ))
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
      (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ))) :
    ((∑ p ∈ Dbig.offDiag.filter (fun p => (interGraph (boolSets M)).Adj p.1 p.2),
        a p.1 * a p.2 : ℕ) : ℝ) ≤
      16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) := by
  classical
  set H := interGraph (boolSets M)
  set EBB := Dbig.offDiag.filter (fun p => H.Adj p.1 p.2)
  let Exy : ℕ × ℕ → Finset (Fin m × Fin m) := fun xy =>
    if xy.1 = xy.2 then (Dx xy.1).offDiag.filter (fun p => H.Adj p.1 p.2)
    else ((Dx xy.1).product (Dx xy.2)).filter (fun p => H.Adj p.1 p.2)
  have hsub : EBB ⊆ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).biUnion Exy := by
    intro p hp
    simp only [EBB, Finset.mem_filter, Finset.mem_offDiag] at hp
    rcases hp with ⟨⟨hp1, hp2, hne⟩, hadj⟩
    rw [hDbig_eq, Finset.mem_biUnion] at hp1 hp2
    rcases hp1 with ⟨x, hx, hpx⟩
    rcases hp2 with ⟨y, hy, hpy⟩
    refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    simp only [Exy]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpx, hpy, hne⟩, hadj⟩
    · rw [if_neg hxy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpx, hpy⟩, hadj⟩
  have hEBB_nat : ∑ p ∈ EBB, a p.1 * a p.2 ≤
      ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card := by
    calc
      ∑ p ∈ EBB, a p.1 * a p.2
        ≤ ∑ p ∈ ((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).biUnion Exy, a p.1 * a p.2 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), ∑ p ∈ Exy xy, a p.1 * a p.2 :=
          sum_biUnion_le_nat _ _ _
      _ ≤ ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L),
            ∑ _p ∈ Exy xy, (2 ^ xy.1 * 2 ^ xy.2) := by
          refine Finset.sum_le_sum fun xy _ => Finset.sum_le_sum fun p hp => ?_
          simp only [Exy] at hp
          split_ifs at hp with hxy
          · have hmem := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
            rw [← hxy]
            exact Nat.mul_le_mul (Nat.le_of_lt (hDx_lt xy.1 p.1 hmem.1))
              (Nat.le_of_lt (hDx_lt xy.1 p.2 hmem.2.1))
          · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact Nat.mul_le_mul (Nat.le_of_lt (hDx_lt xy.1 p.1 hmem.1))
              (Nat.le_of_lt (hDx_lt xy.2 p.2 hmem.2))
      _ = ∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card := by
          refine Finset.sum_congr rfl fun xy _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hExy_bound : ∀ x ∈ Finset.Icc 1 L, ∀ y ∈ Finset.Icc 1 L,
      ((Exy (x, y)).card : ℝ) ≤
        4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
          K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ))) := by
    intro x _ y _
    simp only [Exy]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      rcases exists_bipartition_edges_ge H (Dx x) with ⟨Y1, Y2, hdisj12, hunion12, hcut⟩
      have hYsum : Y1.card + Y2.card = (Dx x).card := by
        rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
      have hP3_12 := hP3 Y1 Y2 hdisj12 (by have := hDx_card x; omega)
      have hcut_r : (((Dx x).offDiag.filter (fun p => H.Adj p.1 p.2)).card : ℝ) ≤
          4 * (bipEdges M Y1 Y2 : ℝ) := by
        change _ ≤ 4 * (((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card : ℝ)
        exact_mod_cast hcut
      have hY1 : (Y1.card : ℝ) ≤ ((Dx x).card : ℝ) := by exact_mod_cast (by omega : Y1.card ≤ (Dx x).card)
      have hY2 : (Y2.card : ℝ) ≤ ((Dx x).card : ℝ) := by exact_mod_cast (by omega : Y2.card ≤ (Dx x).card)
      have hmul : (Y1.card : ℝ) * (Y2.card : ℝ) ≤ ((Dx x).card : ℝ) * ((Dx x).card : ℝ) :=
        mul_le_mul hY1 hY2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    · rw [if_neg hxy]
      have h1 := hP3 (Dx x) (Dx y) (hdisj_Dx hxy)
        (by have := hDx_card x; have := hDx_card y; omega)
      have h0 : 0 ≤ δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
          K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)) := by positivity
      change (bipEdges M (Dx x) (Dx y) : ℝ) ≤ _
      linarith
  have hEBB_r : ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ) ≤
      ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
        (2 : ℝ) ^ x * (2 : ℝ) ^ y * ((Exy (x, y)).card : ℝ) := by
    calc
      ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ)
        ≤ ((∑ xy ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), 2 ^ xy.1 * 2 ^ xy.2 * (Exy xy).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hEBB_nat
      _ = ((∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
            2 ^ x * 2 ^ y * (Exy (x, y)).card : ℕ) : ℝ) := by
          rw [Finset.sum_product]
      _ = ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
            (2 : ℝ) ^ x * (2 : ℝ) ^ y * ((Exy (x, y)).card : ℝ) := by
          push_cast; rfl
  calc
    ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ)
      ≤ ∑ x ∈ Finset.Icc 1 L, ∑ y ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ x * (2 : ℝ) ^ y *
            (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
              K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) :=
        hEBB_r.trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hExy_bound x hx y hy)
            (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)))
    _ = 4 * δ * (∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)) *
          (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
        8 * K1 * (∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)) *
          (∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y) := by
        set U := ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ)
        set V := ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y
        have hinner : ∀ x ∈ Finset.Icc 1 L,
            ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * (2 : ℝ) ^ y *
              (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
                K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) =
            4 * δ * ((2 : ℝ) ^ x * ((Dx x).card : ℝ)) * U +
            4 * K1 * ((2 : ℝ) ^ x * ((Dx x).card : ℝ)) * V +
            4 * K1 * (2 : ℝ) ^ x * U := by
          intro x _
          have hrewrite : ∀ y : ℕ,
              (2 : ℝ) ^ x * (2 : ℝ) ^ y *
                (4 * (δ * ((Dx x).card : ℝ) * ((Dx y).card : ℝ) +
                  K1 * (((Dx x).card : ℝ) + ((Dx y).card : ℝ)))) =
              (4 * δ * ((2 : ℝ) ^ x * ((Dx x).card : ℝ))) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) +
              (4 * K1 * ((2 : ℝ) ^ x * ((Dx x).card : ℝ))) * (2 : ℝ) ^ y +
              (4 * K1 * (2 : ℝ) ^ x) * ((2 : ℝ) ^ y * ((Dx y).card : ℝ)) := fun y => by ring
          simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        rw [Finset.sum_congr rfl hinner]
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ 4 * δ * (2 * (C_big : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        8 * K1 * (2 * (C_big : ℝ) * (t : ℝ)) * (4 * (Mmax : ℝ)) := by
        have hU0 : 0 ≤ ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
        have hV0 : 0 ≤ ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y :=
          Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_dyadic (by positivity))
            hsum_dyadic hU0 (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_dyadic (by positivity))
            hsum_pow2 hV0 (by positivity)
    _ = 16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
        64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) := by ring
theorem card_closedOffDiag_le_of_good
    {m N Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum : ℕ}
    (hMmax : 1 ≤ Mmax) (hCbig : 1 ≤ C_big) (hYmax : 1 ≤ Ymax)
    {δ K1 : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1)
    (M : Fin m → Fin N → Bool) (T : Finset (Fin N))
    (hP0 : ∀ i : Fin m, (boolSets M i).card ≤ Mmax)
    (hP1 : ∀ u : Fin N, degIn M Finset.univ u ≤ Δ0)
    (hP2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
            (boolSets M i ∩ T).card ≤ C_big * T.card)
    (hP3 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
            (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)))
    (hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
            Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
            (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ))
    (hMsum : 2 * Δ0 * T.card ≤ Msum) :
    ((closedOffDiag (boolSets M) T).card : ℝ) ≤
      (C_big : ℝ) * (Mmax : ℝ) * (T.card : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) +
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (T.card : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (T.card : ℝ)) +
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (T.card : ℝ)) * (2 * (C_big : ℝ) * (T.card : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (T.card : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (T.card : ℝ))) +
      16 * δ * (C_big : ℝ) ^ 2 * (T.card : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (T.card : ℝ) := by
  classical
  set a : Fin m → ℕ := fun i => (boolSets M i ∩ T).card
  set H := interGraph (boolSets M)
  set t := T.card
  set L := Nat.log 2 Mmax + 1
  set D0 := Finset.univ.filter (fun i : Fin m => 1 ≤ a i ∧ a i < C_big)
  set Dbig := Finset.univ.filter (fun i : Fin m => C_big ≤ a i)
  let Dx : ℕ → Finset (Fin m) := fun x =>
    Finset.univ.filter (fun i : Fin m => C_big ≤ a i ∧ 2 ^ (x - 1) ≤ a i ∧ a i < 2 ^ x)
  have h2Δ : Δ0 * t + Δ0 * t ≤ Msum := by
    have hEq : Δ0 * t + Δ0 * t = 2 * Δ0 * t := by ring
    omega
  have ha_le : ∀ i : Fin m, a i ≤ Mmax := fun i =>
    le_trans (Finset.card_le_card Finset.inter_subset_left) (hP0 i)
  have hsum_a : ∑ i : Fin m, a i ≤ Δ0 * t := by
    have hEq : ∑ i : Fin m, a i = ∑ u ∈ T, degIn M Finset.univ u := by
      calc
        ∑ i : Fin m, a i
          = ∑ i : Fin m, ∑ u ∈ T, (if M i u = true then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hfilt : boolSets M i ∩ T = T.filter (fun u => M i u = true) := by
              ext u; simp [boolSets, and_comm]
            rw [show a i = (boolSets M i ∩ T).card from rfl, hfilt, Finset.card_filter]
        _ = ∑ u ∈ T, ∑ i : Fin m, (if M i u = true then 1 else 0) := Finset.sum_comm
        _ = ∑ u ∈ T, degIn M Finset.univ u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [degIn, Finset.card_filter]
    rw [hEq]
    calc
      ∑ u ∈ T, degIn M Finset.univ u ≤ ∑ _u ∈ T, Δ0 := Finset.sum_le_sum fun u _ => hP1 u
      _ = t * Δ0 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Δ0 * t := mul_comm _ _
  have hD0_card : D0.card ≤ Δ0 * t := by
    calc
      D0.card = ∑ _i ∈ D0, 1 := by simp
      _ ≤ ∑ i ∈ D0, a i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.1
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Δ0 * t := hsum_a
  have hDx_card : ∀ x, (Dx x).card ≤ Δ0 * t := by
    intro x
    calc
      (Dx x).card = ∑ _i ∈ Dx x, 1 := by simp
      _ ≤ ∑ i ∈ Dx x, a i := Finset.sum_le_sum fun i hi => le_trans hCbig (Finset.mem_filter.mp hi).2.1
      _ ≤ ∑ i : Fin m, a i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ Δ0 * t := hsum_a
  have hdisj_D0_Dx : ∀ x, Disjoint D0 (Dx x) := by
    intro x
    rw [Finset.disjoint_left]
    intro i hi0 hix
    have h1 := (Finset.mem_filter.mp hi0).2.2
    have h2 := (Finset.mem_filter.mp hix).2.1
    omega
  have hdisj_Dx : Pairwise (fun x y => Disjoint (Dx x) (Dx y)) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro i hix hiy
    have hx := (Finset.mem_filter.mp hix).2.2
    have hy := (Finset.mem_filter.mp hiy).2.2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hpow : 2 ^ x ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 2 ^ y ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hDbig_eq : Dbig = (Finset.Icc 1 L).biUnion Dx := by
    ext i
    simp only [Dbig, Dx, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hCi
      have hai_pos : 1 ≤ a i := le_trans hCbig hCi
      set x := Nat.log 2 (a i) + 1
      refine ⟨x, ⟨by omega, ?_⟩, hCi, ?_, ?_⟩
      · have hlog := Nat.log_mono_right (ha_le i) (b := 2)
        omega
      · simpa [x] using Nat.pow_log_le_self 2 (by omega : a i ≠ 0)
      · exact Nat.lt_pow_succ_log_self (by norm_num) (a i)
    · rintro ⟨_, _, hCi, _, _⟩
      exact hCi
  have hsum_dyadic_nat : ∑ x ∈ Finset.Icc 1 L, 2 ^ x * (Dx x).card ≤ 2 * (C_big * t) := by
    calc
      ∑ x ∈ Finset.Icc 1 L, 2 ^ x * (Dx x).card
        = ∑ x ∈ Finset.Icc 1 L, ∑ _i ∈ Dx x, 2 ^ x := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.Icc 1 L, ∑ i ∈ Dx x, (2 * a i) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hx
          have hlo := (Finset.mem_filter.mp hi).2.2.1
          have hpow : 2 ^ x = 2 * 2 ^ (x - 1) := by
            have hx' : x = (x - 1) + 1 := by omega
            conv_lhs => rw [hx', pow_succ']
          omega
      _ = 2 * ∑ x ∈ Finset.Icc 1 L, ∑ i ∈ Dx x, a i := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * ∑ i ∈ Dbig, a i := by
          rw [hDbig_eq, Finset.sum_biUnion (fun x _ y _ hxy => hdisj_Dx hxy)]
      _ ≤ 2 * (C_big * t) := Nat.mul_le_mul_left 2 hP2
  have hsum_dyadic : ∑ x ∈ Finset.Icc 1 L, (2 : ℝ) ^ x * ((Dx x).card : ℝ) ≤
      2 * (C_big : ℝ) * (t : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_dyadic_nat
    push_cast at h
    linarith
  have hsum_pow2 : ∑ y ∈ Finset.Icc 1 L, (2 : ℝ) ^ y ≤ 4 * (Mmax : ℝ) :=
    sum_Icc_pow_two_le_four_mul hMmax
  have hPartA : ((∑ i : Fin m, a i * (a i - 1) : ℕ) : ℝ) ≤
      (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) := by
    have hnat : ∑ i : Fin m, a i * (a i - 1) ≤ C_big * Mmax * t + C_big * Δ0 * t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => C_big ≤ a i)]
      refine Nat.add_le_add ?_ ?_
      · calc
          ∑ i ∈ Dbig, a i * (a i - 1)
            ≤ ∑ i ∈ Dbig, a i * Mmax :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ 1) (ha_le i))
          _ = (∑ i ∈ Dbig, a i) * Mmax := (Finset.sum_mul _ _ _).symm
          _ ≤ (C_big * t) * Mmax := Nat.mul_le_mul_right Mmax hP2
          _ = C_big * Mmax * t := by ring
      · calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i * (a i - 1)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i * C_big := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hlt := (Finset.mem_filter.mp hi).2
              exact Nat.mul_le_mul_left _ (by omega)
          _ = (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ C_big ≤ a i), a i) * C_big :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i : Fin m, a i) * C_big :=
              Nat.mul_le_mul_right C_big (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
          _ ≤ (Δ0 * t) * C_big := Nat.mul_le_mul_right C_big hsum_a
          _ = C_big * Δ0 * t := by ring
    exact_mod_cast hnat
  set Eall := Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set E00 := D0.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set E0B := (D0 ×ˢ Dbig).filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set EB0 := (Dbig ×ˢ D0).filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  set EBB := Dbig.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2)
  have hsplit_offDiag :
      ∑ p ∈ Eall, a p.1 * a p.2 ≤
        (∑ p ∈ E00, a p.1 * a p.2) +
        2 * (∑ p ∈ E0B, a p.1 * a p.2) +
        (∑ p ∈ EBB, a p.1 * a p.2) := by
    have hsym_0B : ∑ p ∈ EB0, a p.1 * a p.2 = ∑ p ∈ E0B, a p.1 * a p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [EB0, E0B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm.symm _ _ hp.2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        simp only [E0B, Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [EB0, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm.symm _ _ hp.2⟩
      · intro p _; exact mul_comm _ _
    have hsub : Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2) ⊆ ((E00 ∪ E0B) ∪ EB0) ∪ EBB := by
      intro p hp
      simp only [Eall, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hne, hadj⟩, ha1, ha2⟩
      have h1 : p.1 ∈ D0 ∨ p.1 ∈ Dbig := by
        by_cases h : C_big ≤ a p.1
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, by omega⟩
      have h2 : p.2 ∈ D0 ∨ p.2 ∈ Dbig := by
        by_cases h : C_big ≤ a p.2
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, by omega⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hne⟩, hadj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hadj⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1, h2, hne⟩, hadj⟩)
    have hfilter_eq : ∑ p ∈ Eall, a p.1 * a p.2 =
        ∑ p ∈ Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2), a p.1 * a p.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [Finset.mem_filter] at hnot
      push Not at hnot
      have hzero : a p.1 = 0 ∨ a p.2 = 0 := by
        have := hnot hp
        by_cases h1 : 1 ≤ a p.1
        · right; have := this h1; omega
        · left; omega
      rcases hzero with h | h <;> simp [h]
    rw [hfilter_eq]
    calc
      ∑ p ∈ Eall.filter (fun p => 1 ≤ a p.1 ∧ 1 ≤ a p.2), a p.1 * a p.2
        ≤ ∑ p ∈ ((E00 ∪ E0B) ∪ EB0) ∪ EBB, a p.1 * a p.2 := Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ p ∈ (E00 ∪ E0B) ∪ EB0, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2 :=
          sum_union_le_nat _ _ _
      _ ≤ (∑ p ∈ E00 ∪ E0B, a p.1 * a p.2) + (∑ p ∈ EB0, a p.1 * a p.2) +
            ∑ p ∈ EBB, a p.1 * a p.2 :=
          Nat.add_le_add_right (sum_union_le_nat _ _ _) _
      _ ≤ (∑ p ∈ E00, a p.1 * a p.2) + (∑ p ∈ E0B, a p.1 * a p.2) +
            (∑ p ∈ EB0, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2 :=
          Nat.add_le_add_right (Nat.add_le_add_right (sum_union_le_nat _ _ _) _) _
      _ = (∑ p ∈ E00, a p.1 * a p.2) + 2 * (∑ p ∈ E0B, a p.1 * a p.2) +
            ∑ p ∈ EBB, a p.1 * a p.2 := by rw [hsym_0B]; ring
  have hPartB : ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) ≤
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ)) := by
    have h1 : ∑ p ∈ E00, a p.1 * a p.2 ≤ C_big ^ 2 * E00.card := by
      calc
        ∑ p ∈ E00, a p.1 * a p.2 ≤ ∑ _p ∈ E00, C_big ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
          have h1 := (Finset.mem_filter.mp hmem.1).2.2
          have h2 := (Finset.mem_filter.mp hmem.2.1).2.2
          rw [sq]
          exact Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h2)
        _ = E00.card * C_big ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = C_big ^ 2 * E00.card := mul_comm _ _
    rcases exists_bipartition_edges_ge H D0 with ⟨Y1, Y2, hdisj12, hunion12, hcut⟩
    have hYsum : Y1.card + Y2.card = D0.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
    have hYle : Y1.card + Y2.card ≤ Msum := by omega
    have hY1_le : (Y1.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast (by omega : Y1.card ≤ Δ0 * t)
    have hY2_le : (Y2.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by exact_mod_cast (by omega : Y2.card ≤ Δ0 * t)
    have hYsum_le : (Y1.card : ℝ) + (Y2.card : ℝ) ≤ (Δ0 : ℝ) * (t : ℝ) := by
      exact_mod_cast (by omega : Y1.card + Y2.card ≤ Δ0 * t)
    have hcut_real : (E00.card : ℝ) ≤ 4 * (bipEdges M Y1 Y2 : ℝ) := by
      change (E00.card : ℝ) ≤ 4 * (((Y1.product Y2).filter (fun e => H.Adj e.1 e.2)).card : ℝ)
      exact_mod_cast hcut
    have hP3_12 := hP3 Y1 Y2 hdisj12 hYle
    have hE00 : (E00.card : ℝ) ≤
        4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ) := by
      have hmul : (Y1.card : ℝ) * (Y2.card : ℝ) ≤ ((Δ0 : ℝ) * (t : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul hY1_le hY2_le (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have h1r : ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) ≤ (C_big : ℝ) ^ 2 * (E00.card : ℝ) := by
      exact_mod_cast h1
    exact h1r.trans (mul_le_mul_of_nonneg_left hE00 (sq_nonneg _))
  have hPartC := closedOffDiag_partC_le hYmax hδ hK1 M a D0 Dbig Dx
    (fun i hi => (Finset.mem_filter.mp hi).2.2)
    (fun x i hi =>
      let h := (Finset.mem_filter.mp hi).2
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.1⟩, h.2.1, h.2.2⟩)
    hDbig_eq hdisj_D0_Dx hD0_card hDx_card h2Δ hP2 hsum_dyadic hsum_pow2 hP3 hP4
  have hPartD := closedOffDiag_partD_le (Mmax := Mmax) (C_big := C_big) hδ hK1 M a Dbig Dx
    (fun x i hi => (Finset.mem_filter.mp hi).2.2.2)
    hDbig_eq hdisj_Dx hDx_card h2Δ hsum_dyadic hsum_pow2 hP3
  have hmain : ((closedOffDiag (boolSets M) T).card : ℝ) ≤
      ((∑ i : Fin m, a i * (a i - 1) : ℕ) : ℝ) +
      ((∑ p ∈ E00, a p.1 * a p.2 : ℕ) : ℝ) +
      2 * ((∑ p ∈ E0B, a p.1 * a p.2 : ℕ) : ℝ) +
      ((∑ p ∈ EBB, a p.1 * a p.2 : ℕ) : ℝ) := by
    have hnat1 : (closedOffDiag (boolSets M) T).card ≤
        (∑ i : Fin m, a i * (a i - 1)) + ∑ p ∈ Eall, a p.1 * a p.2 := by
      have h := card_closedOffDiag_le (boolSets M) T
      dsimp only at h
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp [Eall, H]
    have hnat : (closedOffDiag (boolSets M) T).card ≤
        (∑ i : Fin m, a i * (a i - 1)) +
        ((∑ p ∈ E00, a p.1 * a p.2) + 2 * (∑ p ∈ E0B, a p.1 * a p.2) + ∑ p ∈ EBB, a p.1 * a p.2) :=
      hnat1.trans (Nat.add_le_add_left hsplit_offDiag _)
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
    linarith
  linarith
private lemma colorAt_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) (x : Fin n) :
    colorAt φB φA cB cA α x = colorAt φA φB cA cB α.swap x := by
  cases α <;> rfl
private lemma vset_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) :
    vset φB φA cB cA α = vset φA φB cA cB α.swap := by
  ext x
  simp only [vset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [colorAt_swap]
private lemma jAdj_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (α : Fin m ⊕ Fin m) (x y : Fin n) :
    jAdj φB φA cB cA α x y ↔ jAdj φA φB cA cB α.swap x y := by
  unfold jAdj
  rw [colorAt_swap φA φB cA cB α x, colorAt_swap φA φB cA cB α y]
private lemma Gstar_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gstar φB φA cB cA = Gstar φA φB cA cB := by
  ext x y
  simp only [Gstar_adj]
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α.swap, (jAdj_swap φA φB cA cB α x y).mp h⟩
  · rintro ⟨α, h⟩
    exact ⟨α.swap, (jAdj_swap φA φB cA cB α.swap x y).mpr (by simpa [Sum.swap_swap] using h)⟩
private lemma inD1_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) :
    inD1 φB φA cB cA x y ↔ inD1 φA φB cA cB x y := by
  unfold inD1
  constructor
  · rintro ⟨α, β, hne, h1, h2, h3, h4⟩
    rw [vset_swap φA φB cA cB α] at h1 h2
    rw [vset_swap φA φB cA cB β] at h3 h4
    exact ⟨α.swap, β.swap, fun h => hne (by simpa [Sum.swap_swap] using congrArg Sum.swap h),
      h1, h2, h3, h4⟩
  · rintro ⟨α, β, hne, h1, h2, h3, h4⟩
    refine ⟨α.swap, β.swap, fun h => hne (by simpa [Sum.swap_swap] using congrArg Sum.swap h), ?_⟩
    rw [vset_swap φA φB cA cB α.swap, vset_swap φA φB cA cB β.swap,
      Sum.swap_swap, Sum.swap_swap]
    exact ⟨h1, h2, h3, h4⟩
private lemma Gprime_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gprime φB φA cB cA = Gprime φA φB cA cB := by
  ext x y
  simp [Gprime_adj, Gstar_swap, inD1_swap]
private lemma BadTri_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) :
    BadTri φB φA cB cA T ↔ BadTri φA φB cA cB T := by
  unfold BadTri
  rw [Gprime_swap]
  constructor
  · rintro ⟨hcli, hno⟩
    refine ⟨hcli, fun α hsub => hno α.swap ?_⟩
    rwa [vset_swap, Sum.swap_swap]
  · rintro ⟨hcli, hno⟩
    refine ⟨hcli, fun α hsub => hno α.swap ?_⟩
    rwa [vset_swap] at hsub
private lemma isAEdge_swap_iff_isBEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) :
    isAEdge φB φA cB cA x y ↔ isBEdge φA φB cA cB x y := by
  unfold isAEdge isBEdge
  constructor
  · rintro ⟨j, hx, hy⟩
    rw [vset_swap φA φB cA cB (Sum.inl j), Sum.swap_inl] at hx hy
    exact ⟨j, hx, hy⟩
  · rintro ⟨j, hx, hy⟩
    refine ⟨j, ?_, ?_⟩ <;> rwa [vset_swap φA φB cA cB (Sum.inl j), Sum.swap_inl]
private lemma chosenEdge_swap_of_BadTri {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) {T : Finset (Fin n)}
    (hBad : BadTri φA φB cA cB T) :
    chosenEdge φB φA cB cA T = chosenEdge φA φB cA cB T := by
  classical
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hBad.1.2
  have hac : a < c := lt_trans hab hbc
  have hadj_ab : (Gprime φA φB cA cB).Adj a b :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hab)
  have hadj_ac : (Gprime φA φB cA cB).Adj a c :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hac)
  have hadj_bc : (Gprime φA φB cA cB).Adj b c :=
    hBad.1.1 (by simp [hT]) (by simp [hT]) (ne_of_lt hbc)
  have h1 : isAEdge φB φA cB cA a b ↔ ¬ isAEdge φA φB cA cB a b :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB a b).trans (isBEdge_iff_not_isAEdge hadj_ab)
  have h2 : isAEdge φB φA cB cA a c ↔ ¬ isAEdge φA φB cA cB a c :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB a c).trans (isBEdge_iff_not_isAEdge hadj_ac)
  have h3 : isAEdge φB φA cB cA b c ↔ ¬ isAEdge φA φB cA cB b c :=
    (isAEdge_swap_iff_isBEdge φA φB cA cB b c).trans (isBEdge_iff_not_isAEdge hadj_bc)
  have hnot_beq : ∀ x y : Bool, ((!x) == (!y)) = (x == y) := by
    intro x y; cases x <;> cases y <;> rfl
  unfold chosenEdge
  rw [hsort]
  dsimp only
  have hb1 : decide (isAEdge φB φA cB cA a b) = !decide (isAEdge φA φB cA cB a b) := by
    by_cases h : isAEdge φA φB cA cB a b <;> simp [h1, h]
  have hb2 : decide (isAEdge φB φA cB cA a c) = !decide (isAEdge φA φB cA cB a c) := by
    by_cases h : isAEdge φA φB cA cB a c <;> simp [h2, h]
  have hb3 : decide (isAEdge φB φA cB cA b c) = !decide (isAEdge φA φB cA cB b c) := by
    by_cases h : isAEdge φA φB cA cB b c <;> simp [h3, h]
  rw [hb1, hb2, hb3, hnot_beq, hnot_beq]
theorem msvGraph_swap {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    msvGraph φB φA cB cA = msvGraph φA φB cA cB := by
  ext x y
  simp only [msvGraph_adj, Gprime_swap]
  refine and_congr_right fun _ => not_congr ?_
  unfold inD2
  constructor
  · rintro ⟨T, hBad, hch⟩
    have hBad' : BadTri φA φB cA cB T := (BadTri_swap φA φB cA cB T).mp hBad
    rw [chosenEdge_swap_of_BadTri φA φB cA cB hBad'] at hch
    exact ⟨T, hBad', hch⟩
  · rintro ⟨T, hBad, hch⟩
    refine ⟨T, (BadTri_swap φA φB cA cB T).mpr hBad, ?_⟩
    rwa [chosenEdge_swap_of_BadTri φA φB cA cB hBad]
def toBool {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) : Fin m → Fin N → Bool :=
  fun i u => (c i u).isSome
theorem activeSets_eq_boolSets_toBool {m N : ℕ} (c : Fin m → Fin N → Option (Fin 3)) :
    activeSets c = boolSets (toBool c) := by
  funext i
  ext u
  rw [activeSets, boolSets, Finset.mem_filter, Finset.mem_filter]
  simp [toBool]
private lemma sum_optWeight_fiber (p : ℝ) (b : Bool) :
    ∑ o : Option (Fin 3), (if o.isSome = b then optWeight p o else 0) = if b then p else 1 - p := by
  cases b
  · rw [Fintype.sum_option, Fin.sum_univ_three]
    simp [optWeight]
  · rw [Fintype.sum_option, Fin.sum_univ_three]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, optWeight]
    ring
private lemma sum_rowWeight_fiber {N : ℕ} (p : ℝ) (row : Fin N → Bool) :
    ∑ r : Fin N → Option (Fin 3),
      (if (fun u => (r u).isSome) = row then rowWeight p r else 0) =
    ∏ u : Fin N, if row u then p else 1 - p := by
  have hfactor : ∀ r : Fin N → Option (Fin 3),
      (if (fun u => (r u).isSome) = row then rowWeight p r else 0) =
      ∏ u : Fin N, (if (r u).isSome = row u then optWeight p (r u) else 0) := by
    intro r
    split_ifs with h
    · unfold rowWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      have hu : (r u).isSome = row u := congrFun h u
      simp [hu]
    · have hex : ∃ u : Fin N, (r u).isSome ≠ row u := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨u, hu⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      simp [hu]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun u o => if o.isSome = row u then optWeight p o else 0)]
  refine Finset.prod_congr rfl fun u _ => sum_optWeight_fiber p (row u)
private lemma sum_matWeight_fiber {m N : ℕ} (p : ℝ) (M : Fin m → Fin N → Bool) :
    ∑ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then matWeight p c else 0) = boolMatWeight p M := by
  have hfactor : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then matWeight p c else 0) =
      ∏ i : Fin m, (if (fun u => (c i u).isSome) = M i then rowWeight p (c i) else 0) := by
    intro c
    split_ifs with h
    · unfold matWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (fun u => (c i u).isSome) = M i := congrFun h i
      simp [hi]
    · have hex : ∃ i : Fin m, (fun u => (c i u).isSome) ≠ M i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i r => if (fun u => (r u).isSome) = M i then rowWeight p r else 0)]
  unfold boolMatWeight
  refine Finset.prod_congr rfl fun i _ => sum_rowWeight_fiber p (M i)
theorem sum_matWeight_comp_toBool {m N : ℕ} (p : ℝ) (f : (Fin m → Fin N → Bool) → ℝ) :
    ∑ c : Fin m → Fin N → Option (Fin 3), f (toBool c) * matWeight p c =
    ∑ M : Fin m → Fin N → Bool, f M * boolMatWeight p M := by
  have hpart : ∀ c : Fin m → Fin N → Option (Fin 3),
      f (toBool c) * matWeight p c =
      ∑ M : Fin m → Fin N → Bool, if toBool c = M then f M * matWeight p c else 0 := by
    intro c
    symm
    rw [Finset.sum_eq_single (toBool c)]
    · simp
    · intro M _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hmul : ∀ c : Fin m → Fin N → Option (Fin 3),
      (if toBool c = M then f M * matWeight p c else 0) =
      f M * (if toBool c = M then matWeight p c else 0) := by
    intro c; split_ifs <;> ring
  simp_rw [hmul, ← Finset.mul_sum, sum_matWeight_fiber]
theorem sum_matWeight_ite_toBool {m N : ℕ} (p : ℝ)
    (P : (Fin m → Fin N → Bool) → Prop) [DecidablePred P] :
    ∑ c : Fin m → Fin N → Option (Fin 3), (if P (toBool c) then matWeight p c else 0) =
    ∑ M : Fin m → Fin N → Bool, (if P M then boolMatWeight p M else 0) := by
  have h := sum_matWeight_comp_toBool (m := m) (N := N) p (fun M => if P M then (1 : ℝ) else 0)
  simpa using h
theorem card_closedOffDiag_pullback_le_of_uniform_bound
    {n N m r k tmin tmax : ℕ} {c5 : ℝ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hc5 : 0 ≤ c5)
    (htmin : 2 * (tmin : ℝ) ≤ (k : ℝ) / (6 * (r : ℝ)))
    (htmax : 3 * ((k : ℝ) / (6 * (r : ℝ))) / 2 ≤ (tmax : ℝ))
    (φ : Fin n → Fin N) (sets : Fin m → Finset (Fin N))
    (hfib : ∀ u : Fin N, (Finset.univ.filter (fun x => φ x = u)).card ≤ 6 * r)
    (hgood : ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
      ((closedOffDiag sets T).card : ℝ) ≤ c5 * (T.card : ℝ) ^ 2)
    (I₀ : Finset (Fin n)) (hI₀ : I₀.card = k) :
    ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
      (6 * (r : ℝ)) * (k : ℝ) +
      c5 * (k : ℝ) ^ 2 +
      (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
  classical
  let f : Fin N → ℕ := fun u => (I₀.filter (fun x => φ x = u)).card
  have hf_le : ∀ u : Fin N, f u ≤ 6 * r := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I₀))) (hfib u)
  have hf_sum : ∑ u : Fin N, f u = k := by
    rw [← hI₀, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (Finset.univ : Finset (Fin N)))
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_eq_sum_ones]
  have hrpos : (0 : ℝ) < 6 * (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  let q : Fin N → ℝ := fun u => (f u : ℝ) / (6 * (r : ℝ))
  have hq : ∀ u : Fin N, 0 ≤ q u ∧ q u ≤ 1 := by
    intro u
    refine ⟨div_nonneg (Nat.cast_nonneg _) hrpos.le, ?_⟩
    rw [div_le_one hrpos]
    have hle : ((f u : ℕ) : ℝ) ≤ ((6 * r : ℕ) : ℝ) := Nat.cast_le.mpr (hf_le u)
    push_cast at hle
    exact hle
  set μ : ℝ := ∑ u : Fin N, q u
  have hμ_eq : μ = (k : ℝ) / (6 * (r : ℝ)) := by
    dsimp only [μ, q]
    rw [← Finset.sum_div]
    have hcast : (∑ u : Fin N, (f u : ℝ)) = (k : ℝ) := by exact_mod_cast hf_sum
    rw [hcast]
  have hμ_nonneg : 0 ≤ μ := by
    rw [hμ_eq]
    exact div_nonneg (Nat.cast_nonneg _) hrpos.le
  have hterm1 :
      ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) ≤ (6 * (r : ℝ)) * (k : ℝ) := by
    have hnat : ∑ u : Fin N, f u * (f u - 1) ≤ (6 * r) * k := by
      calc
        ∑ u : Fin N, f u * (f u - 1)
          ≤ ∑ u : Fin N, f u * (6 * r) :=
            Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (hf_le u))
        _ = (∑ u : Fin N, f u) * (6 * r) := (Finset.sum_mul _ _ _).symm
        _ = (6 * r) * k := by rw [hf_sum, mul_comm]
    have hr' : ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) ≤ (((6 * r) * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hr'
  have hcross_eq :
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) =
      (6 * (r : ℝ)) ^ 2 *
        ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ) := by
    have h1 : ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) =
        (6 * (r : ℝ)) ^ 2 * ∑ p ∈ closedOffDiag sets Finset.univ, q p.1 * q p.2 := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [q]
      field_simp [hrpos.ne']
    rw [h1]
    congr 1
    have hpair : ∀ p ∈ closedOffDiag sets Finset.univ,
        q p.1 * q p.2 = ∑ T : Finset (Fin N), (if p.1 ∈ T ∧ p.2 ∈ T then bernWeight q T else 0) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (mem_closedOffDiag.mp hp).2.2.1
      exact (sum_bernWeight_mem_pair q p.1 p.2 hne).symm
    rw [Finset.sum_congr rfl hpair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hfilt : (closedOffDiag sets Finset.univ).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) =
        closedOffDiag sets T := by
      ext p
      simp only [Finset.mem_filter, mem_closedOffDiag, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpt : ∀ T : Finset (Fin N),
      ((closedOffDiag sets T).card : ℝ) ≤
        c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2 := by
    intro T
    by_cases hmid : tmin ≤ T.card ∧ T.card ≤ tmax
    · have h1 := hgood T hmid.1 hmid.2
      have h2 : 0 ≤ 10 * ((T.card : ℝ) - μ) ^ 2 := by positivity
      linarith
    · have hdev : μ ^ 2 ≤ 4 * ((T.card : ℝ) - μ) ^ 2 := by
        rw [not_and_or, not_le, not_le] at hmid
        rcases hmid with hlt | hgt
        · have hle : (T.card : ℝ) ≤ (tmin : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hlt)
          have hgap : μ / 2 ≤ μ - (T.card : ℝ) := by linarith [htmin, hμ_eq]
          nlinarith
        · have hge : (tmax : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hgt)
          have hgap : μ / 2 ≤ (T.card : ℝ) - μ := by linarith [htmax, hμ_eq]
          nlinarith
      have hcard_le : ((closedOffDiag sets T).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        have hsub : closedOffDiag sets T ⊆ T ×ˢ T := by
          intro p hp
          rw [mem_closedOffDiag] at hp
          exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
        have hnat : (closedOffDiag sets T).card ≤ T.card * T.card := by
          simpa [Finset.card_product] using Finset.card_le_card hsub
        have hr' : ((closedOffDiag sets T).card : ℝ) ≤ ((T.card * T.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [sq] using hr'
      have hTsq : (T.card : ℝ) ^ 2 ≤ 2 * μ ^ 2 + 2 * ((T.card : ℝ) - μ) ^ 2 := by
        nlinarith [sq_nonneg ((T.card : ℝ) - 2 * μ)]
      have hc5_nn : 0 ≤ c5 * (T.card : ℝ) ^ 2 := by positivity
      linarith
  have hvar_le :
      ∑ T : Finset (Fin N), bernWeight q T * ((T.card : ℝ) - μ) ^ 2 ≤ μ := by
    rw [sum_bernWeight_card_sub_sq q]
    refine Finset.sum_le_sum fun u _ => ?_
    have hqu := hq u
    nlinarith
  have hsq_le :
      ∑ T : Finset (Fin N), bernWeight q T * (T.card : ℝ) ^ 2 ≤ μ + μ ^ 2 := by
    have hid : ∀ T : Finset (Fin N),
        bernWeight q T * (T.card : ℝ) ^ 2 =
        bernWeight q T * ((T.card : ℝ) - μ) ^ 2 +
        2 * μ * (bernWeight q T * (T.card : ℝ)) -
        μ ^ 2 * bernWeight q T := fun T => by ring
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_bernWeight_card q, sum_bernWeight q]
    linarith
  have hexp_le :
      ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ) ≤
      c5 * μ ^ 2 + (c5 + 10) * μ := by
    calc
      ∑ T : Finset (Fin N), bernWeight q T * ((closedOffDiag sets T).card : ℝ)
        ≤ ∑ T : Finset (Fin N),
            bernWeight q T * (c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (bernWeight_nonneg hq T)
      _ = c5 * (∑ T : Finset (Fin N), bernWeight q T * (T.card : ℝ) ^ 2) +
          10 * (∑ T : Finset (Fin N), bernWeight q T * ((T.card : ℝ) - μ) ^ 2) := by
          have hrew : ∀ T : Finset (Fin N),
              bernWeight q T * (c5 * (T.card : ℝ) ^ 2 + 10 * ((T.card : ℝ) - μ) ^ 2) =
              c5 * (bernWeight q T * (T.card : ℝ) ^ 2) +
              10 * (bernWeight q T * ((T.card : ℝ) - μ) ^ 2) := fun T => by ring
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ c5 * (μ + μ ^ 2) + 10 * μ := by nlinarith
      _ = c5 * μ ^ 2 + (c5 + 10) * μ := by ring
  have hterm2 :
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) ≤
      c5 * (k : ℝ) ^ 2 + (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
    rw [hcross_eq]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (6 * (r : ℝ)))
    have hcalc : (6 * (r : ℝ)) ^ 2 * (c5 * μ ^ 2 + (c5 + 10) * μ) =
        c5 * (k : ℝ) ^ 2 + (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ) := by
      rw [hμ_eq]
      field_simp [hrpos.ne']
    linarith
  have hpull : ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
      ((∑ u : Fin N, f u * (f u - 1) : ℕ) : ℝ) +
      ((∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) := by
    have hnat := card_closedOffDiag_pullback_le φ sets I₀
    have hr' : ((closedOffDiag (pullSets φ sets) I₀).card : ℝ) ≤
        (((∑ u : Fin N, f u * (f u - 1)) +
          ∑ p ∈ closedOffDiag sets Finset.univ, f p.1 * f p.2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_add] using hr'
  have _ := hk
  linarith
def GoodSec5 {m N : ℕ} (tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum : ℕ)
    (δ K1 : ℝ) (M : Fin m → Fin N → Bool) : Prop :=
  (∀ i : Fin m, (boolSets M i).card ≤ Mmax) ∧
  (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
  (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
    (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
  (∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
      (boolSets M i ∩ T).card ≤ C_big * T.card) ∧
  (∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
    (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ))) ∧
  (∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
    Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
    (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ))
theorem prob_not_GoodSec5_le
    {m N tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum Kint : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (htmin1 : 1 ≤ tmin) (hΔ : 1 ≤ Δ0) (hCbig : 1 ≤ C_big)
    (hKint : 1 ≤ Kint)
    {p δ K1 η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hK1 : 0 ≤ K1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hS_c1a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_c1b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hS_c2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hA_c1a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c1b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hA_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hA_c2a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c2b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2) :
    open scoped Classical in
    ∑ M : Fin m → Fin N → Bool,
      (if ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
        then boolMatWeight p M else 0) ≤
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax +
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 +
      (∑ h ∈ Finset.Icc 8 Ymax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1)) +
      (∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t)) +
      16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 +
      8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 := by
  classical
  let E0 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ i : Fin m, Mmax ≤ (Finset.univ.filter (fun u : Fin N => M i u = true)).card
  let E1 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ u : Fin N, Δ0 ≤ (Finset.univ.filter (fun i : Fin m => M i u = true)).card
  let E2 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ Hset : Finset (Fin m), Hset.card ≤ Ymax ∧
      Hset.card < (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card
  let E3 (M : Fin m → Fin N → Bool) : Prop :=
    ∃ t ∈ Finset.Icc tmin tmax,
      ∃ T : Finset (Fin N), T.card = t ∧
        C_big * t < ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          C_big ≤ (T.filter (fun u => M i u = true)).card),
          (T.filter (fun u => M i u = true)).card
  let E4 (M : Fin m → Fin N → Bool) : Prop :=
    (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
    ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ Y.card + Z.card ≤ Msum ∧
      δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) < (bipEdges M Y Z : ℝ)
  let E5 (M : Fin m → Fin N → Bool) : Prop :=
    (∀ u : Fin N, degIn M Finset.univ u ≤ Δ0) ∧
    (∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
      (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card) ∧
    ∃ Y Z : Finset (Fin m), Disjoint Y Z ∧ 1 ≤ Y.card ∧ Y.card ≤ Ymax ∧
      Zmin_mult * Y.card ≤ Z.card ∧ Z.card ≤ Msum ∧
      C_asym * Z.card < bipEdges M Y Z
  have hcov : ∀ M : Fin m → Fin N → Bool,
      ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M →
      E0 M ∨ E1 M ∨ E2 M ∨ E3 M ∨ E4 M ∨ E5 M := by
    intro M hnot
    by_cases h0 : E0 M
    · exact Or.inl h0
    by_cases h1 : E1 M
    · exact Or.inr (Or.inl h1)
    by_cases h2 : E2 M
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : E3 M
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    have hP0 : ∀ i : Fin m, (boolSets M i).card ≤ Mmax := by
      intro i
      by_contra hgt
      exact h0 ⟨i, by unfold boolSets at hgt; omega⟩
    have hP1 : ∀ u : Fin N, degIn M Finset.univ u ≤ Δ0 := by
      intro u
      by_contra hgt
      exact h1 ⟨u, by unfold degIn at hgt; omega⟩
    have hP2 : ∀ Hset : Finset (Fin m), Hset.card ≤ Ymax →
        (Finset.univ.filter (fun u : Fin N => 8 ≤ degIn M Hset u)).card ≤ Hset.card := by
      intro Hset hH
      by_contra hgt
      exact h2 ⟨Hset, hH, by omega⟩
    have hP3 : ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => C_big ≤ (boolSets M i ∩ T).card),
          (boolSets M i ∩ T).card ≤ C_big * T.card := by
      intro T hlo hhi
      by_contra hgt
      have hfilt_eq : ∀ i : Fin m, boolSets M i ∩ T = T.filter (fun u => M i u = true) := by
        intro i; ext u; simp [boolSets, and_comm]
      simp_rw [hfilt_eq] at hgt
      exact h3 ⟨T.card, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, T, rfl, by omega⟩
    by_cases h4 : E4 M
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    have hP4 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → Y.card + Z.card ≤ Msum →
        (bipEdges M Y Z : ℝ) ≤ δ * (Y.card : ℝ) * (Z.card : ℝ) + K1 * ((Y.card : ℝ) + (Z.card : ℝ)) := by
      intro Y Z hdisj hsum
      by_contra hgt
      exact h4 ⟨hP1, Y, Z, hdisj, hsum, lt_of_not_ge hgt⟩
    by_cases h5 : E5 M
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    have hP5 : ∀ Y Z : Finset (Fin m), Disjoint Y Z → 1 ≤ Y.card → Y.card ≤ Ymax →
        Zmin_mult * Y.card ≤ Z.card → Z.card ≤ Msum →
        (bipEdges M Y Z : ℝ) ≤ (C_asym : ℝ) * (Z.card : ℝ) := by
      intro Y Z hdisj hy1 hyM hZmin hZmax
      by_contra hgt
      have hlt_nat : C_asym * Z.card < bipEdges M Y Z := by
        have hlt_r : ((C_asym * Z.card : ℕ) : ℝ) < (bipEdges M Y Z : ℝ) := by
          push_cast; exact lt_of_not_ge hgt
        exact_mod_cast hlt_r
      exact h5 ⟨hP1, hP2, Y, Z, hdisj, hy1, hyM, hZmin, hZmax, hlt_nat⟩
    exact False.elim (hnot ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩)
  have hsplit :
      ∑ M : Fin m → Fin N → Bool,
        (if ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
          then boolMatWeight p M else 0) ≤
      (∑ M, if E0 M then boolMatWeight p M else 0) +
      (∑ M, if E1 M then boolMatWeight p M else 0) +
      (∑ M, if E2 M then boolMatWeight p M else 0) +
      (∑ M, if E3 M then boolMatWeight p M else 0) +
      (∑ M, if E4 M then boolMatWeight p M else 0) +
      (∑ M, if E5 M then boolMatWeight p M else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun M _ => ?_
    have hw : 0 ≤ boolMatWeight p M := boolMatWeight_nonneg hp0 hp1 M
    have h0 : 0 ≤ (if E0 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h1 : 0 ≤ (if E1 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if E2 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if E3 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if E4 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    have h5 : 0 ≤ (if E5 M then boolMatWeight p M else 0) := by split_ifs <;> linarith
    by_cases hbad : ¬ GoodSec5 tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1 M
    · rw [if_pos hbad]
      rcases hcov M hbad with h | h | h | h | h | h
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
    · rw [if_neg hbad]
      linarith
  have hB0 := prob_max_set_size_bad_le (m := m) (N := N) hp0 hp1 Mmax
  have hB1 := prob_max_deg_bad_le (m := m) (N := N) hp0 hp1 Δ0
  have hB2 := prob_few_high_deg_bad_le (m := m) (N := N) hp0 hp1 Ymax
  have hB3 :
      ∑ M : Fin m → Fin N → Bool, (if E3 M then boolMatWeight p M else 0) ≤
      ∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t) := by
    calc
      ∑ M : Fin m → Fin N → Bool, (if E3 M then boolMatWeight p M else 0)
        ≤ ∑ t ∈ Finset.Icc tmin tmax,
            ∑ M : Fin m → Fin N → Bool,
              (if ∃ T : Finset (Fin N), T.card = t ∧
                  C_big * t <
                    ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
                      C_big ≤ (T.filter (fun u => M i u = true)).card),
                      (T.filter (fun u => M i u = true)).card
                then boolMatWeight p M else 0) :=
          sum_boolMatWeight_le_sum_of_exists hp0 hp1 (Finset.Icc tmin tmax) E3 _ (fun _ h => h)
      _ ≤ ∑ t ∈ Finset.Icc tmin tmax,
            (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
              (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
                (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : 1 ≤ t := le_trans htmin1 (Finset.mem_Icc.mp ht).1
          exact prob_few_big_intersections_bad_le (m := m) (N := N) hp0 hp1 hCbig ht1
  have hB4 := prob_sparse_inter_bad_le (m := m) (N := N) (Δ0 := Δ0) (Msum := Msum) (Kint := Kint)
    hm hN hΔ hKint hp0 hp1 hδ hK1 hη0 hη1 hK1_ge hS_c1a hS_c1b hS_base hS_c2 hgeom hgeom2
  have hB5 := prob_asym_inter_bad_le (m := m) (N := N) (Δ0 := Δ0) (Ymax := Ymax)
    (Zmin_mult := Zmin_mult) (Zmax := Msum) (C_asym := C_asym) (Kint := Kint)
    hm hN hΔ hKint hp0 hp1 hη0 hη1 hZmin1 hZmin2 hCasym hA_c1a hA_c1b hA_base hA_c2a hA_c2b
    hgeom hgeom2
  linarith
private lemma exists_injOn_subset_of_le_card_image {n N k : ℕ}
    (φ : Fin n → Fin N) {S : Finset (Fin n)} (himg : k ≤ (S.image φ).card) :
    ∃ I₀ : Finset (Fin n), I₀ ⊆ S ∧ I₀.card = k ∧ Set.InjOn φ (I₀ : Set (Fin n)) := by
  classical
  rcases Finset.exists_subset_card_eq himg with ⟨U, hUsub, hUcard⟩
  let g : {u : Fin N // u ∈ U} → Fin n := fun u =>
    Classical.choose (Finset.mem_image.mp (hUsub u.2))
  have hg_mem : ∀ u : {u : Fin N // u ∈ U}, g u ∈ S := fun u =>
    (Classical.choose_spec (Finset.mem_image.mp (hUsub u.2))).1
  have hg_eq : ∀ u : {u : Fin N // u ∈ U}, φ (g u) = u.1 := fun u =>
    (Classical.choose_spec (Finset.mem_image.mp (hUsub u.2))).2
  have hg_inj : Function.Injective g := by
    intro u1 u2 hEq
    exact Subtype.ext ((hg_eq u1).symm.trans ((congrArg φ hEq).trans (hg_eq u2)))
  refine ⟨U.attach.image g, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hg_mem u
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hUcard]
  · intro x hx y hy hφ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u2, _, rfl⟩
    have hu : u1 = u2 := Subtype.ext ((hg_eq u1).symm.trans (hφ.trans (hg_eq u2)))
    rw [hu]
theorem exists_msvGraph_small_triFree
    {n N m r k tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum Kint : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N) (hm12 : 12 ≤ m)
    (htmin1 : 1 ≤ tmin) (hMmax : 1 ≤ Mmax) (hΔ : 1 ≤ Δ0) (hCbig : 1 ≤ C_big)
    (hYmax : 1 ≤ Ymax) (hKint : 1 ≤ Kint)
    {p q β c5 δ K1 η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hβ : 0 ≤ β) (hc5 : 0 ≤ c5) (hδ : 0 < δ) (hK1 : 0 ≤ K1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hn_map : Real.exp 1 * n ≤ 3 * r * N)
    (hbucket : (N : ℝ) * (1 / 2 : ℝ) ^ (6 * r) < 1 / 4)
    (hproj : (n.choose (4 * k) : ℝ) * ((N.choose k : ℝ) * ((k : ℝ) / N) ^ (4 * k)) ^ 2 < 1 / 2)
    (htmin : 2 * (tmin : ℝ) ≤ (k : ℝ) / (6 * (r : ℝ)))
    (htmax : 3 * ((k : ℝ) / (6 * (r : ℝ))) / 2 ≤ (tmax : ℝ))
    (hMsum_ge : 2 * Δ0 * tmax ≤ Msum)
    (hL51_le : ∀ t : ℕ, tmin ≤ t → t ≤ tmax →
      (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) + (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) +
      (C_big : ℝ) ^ 2 * (4 * δ * ((Δ0 : ℝ) * (t : ℝ)) ^ 2 + 4 * K1 * (Δ0 : ℝ) * (t : ℝ)) +
      2 * (C_big : ℝ) * (4 * (Mmax : ℝ) * ((C_asym : ℝ) * (Δ0 : ℝ) * (t : ℝ) + (Zmin_mult : ℝ) * (Ymax : ℝ) ^ 2) +
        δ * ((Δ0 : ℝ) * (t : ℝ)) * (2 * (C_big : ℝ) * (t : ℝ)) +
        K1 * (4 * (C_big : ℝ) * (Δ0 : ℝ) * (t : ℝ) ^ 2 / (Ymax : ℝ) + 2 * (C_big : ℝ) * (t : ℝ))) +
      16 * δ * (C_big : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1 * (C_big : ℝ) * (Mmax : ℝ) * (t : ℝ) ≤ c5 * (t : ℝ) ^ 2)
    (hL35_le : 2 * ((6 * (r : ℝ)) * (k : ℝ) + c5 * (k : ℝ) ^ 2 +
      (c5 + 10) * (6 * (r : ℝ)) * (k : ℝ)) ≤ β * (k : ℝ) ^ 2)
    (hK1_ge : (Kint : ℝ) * (Δ0 : ℝ) ≤ K1)
    (hS_c1a : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_c1b : (N : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hS_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)))
    (hS_c2 : (m : ℝ) ^ ((1 : ℝ) / (Kint : ℝ)) *
        Real.sqrt (Real.exp 1 * (N : ℝ) * ((Δ0 : ℝ) * (Kint : ℝ) / δ)) * p ≤ η)
    (hZmin1 : Δ0 * Δ0 ≤ Zmin_mult)
    (hZmin2 : 2 * Kint * Δ0 ≤ Zmin_mult)
    (hCasym : 1 + 14 * Kint ≤ C_asym)
    (hA_c1a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c1b : ((m : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * (Msum : ℝ) * p ≤ η)
    (hA_base : (Msum : ℝ) ≤ Real.sqrt (Real.exp 1 * (N : ℝ)))
    (hA_c2a : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * (Ymax : ℝ) * p ≤ η)
    (hA_c2b : (m : ℝ) ^ ((1 : ℝ) / (2 * Kint : ℝ)) * Real.sqrt (Real.exp 1 * (N : ℝ)) * p ≤ η)
    (hgeom : (Δ0 : ℝ) ^ 2 * η ≤ 1 / 2)
    (hgeom2 : η ^ Kint ≤ 1 / 2)
    (hSec5_lt :
      (m : ℝ) * (N.choose Mmax : ℝ) * p ^ Mmax +
      (N : ℝ) * (m.choose Δ0 : ℝ) * p ^ Δ0 +
      (∑ h ∈ Finset.Icc 8 Ymax,
        (m.choose h : ℝ) * (N.choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * p ^ 8) ^ (h + 1)) +
      (∑ t ∈ Finset.Icc tmin tmax,
        (N.choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          (m.choose d : ℝ) * ((C_big * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * p / (C_big : ℝ)) ^ (C_big * t)) +
      16 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 +
      8 * (Δ0 : ℝ) ^ 2 * η * (η ^ Kint) ^ 2 < 1 / 4)
    (hmiss : 3 * (1 - p / 3) ^ k ≤ q)
    (hq_exp : 4 * q ≤ Real.exp (-2))
    (hInd_lt :
      2 * (n.choose k : ℝ) *
        (Real.exp (-(m : ℝ)) +
          12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)) < 1 / 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → S.card < 4 * k := by
  classical
  obtain ⟨φA, φB, hfibA, hfibB, hprojAB⟩ :=
    exists_good_maps hr hN hkN hn_map hbucket hproj
  let CMat := Fin m → Fin N → Option (Fin 3)
  let Ω := CMat × CMat
  let w : Ω → ℝ := fun ω => matWeight p ω.1 * matWeight p ω.2
  have hsumC : ∑ c : CMat, matWeight p c = 1 := sum_matWeight p m N
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (matWeight_nonneg hp0 hp1 ω.1) (matWeight_nonneg hp0 hp1 ω.2)
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [w]
    simp_rw [← Finset.mul_sum, hsumC, mul_one]
    exact hsumC
  let GS := GoodSec5 (m := m) (N := N) tmin tmax Mmax Δ0 C_big Ymax Zmin_mult C_asym Msum δ K1
  have hGS_unif : ∀ c : CMat, GS (toBool c) →
      ∀ T : Finset (Fin N), tmin ≤ T.card → T.card ≤ tmax →
        ((closedOffDiag (activeSets c) T).card : ℝ) ≤ c5 * (T.card : ℝ) ^ 2 := by
    intro c hG T hlo hhi
    rw [activeSets_eq_boolSets_toBool]
    have hMsum_T : 2 * Δ0 * T.card ≤ Msum :=
      le_trans (Nat.mul_le_mul_left (2 * Δ0) hhi) hMsum_ge
    have h51 := card_closedOffDiag_le_of_good hMmax hCbig hYmax hδ.le hK1
      (toBool c) T hG.1 hG.2.1 (hG.2.2.2.1 T hlo hhi) hG.2.2.2.2.1 hG.2.2.2.2.2 hMsum_T
    exact h51.trans (hL51_le T.card hlo hhi)
  have hGS_closed : ∀ (cA cB : CMat), GS (toBool cA) → GS (toBool cB) →
      ∀ I₀ : Finset (Fin n), I₀.card = k →
        ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
          closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2 := by
    intro cA cB hGA hGB I₀ hI₀
    have hk1 : 1 ≤ k := by omega
    have hA := card_closedOffDiag_pullback_le_of_uniform_bound hr hk1 hc5 htmin htmax
      φA (activeSets cA) hfibA (hGS_unif cA hGA) I₀ hI₀
    have hB := card_closedOffDiag_pullback_le_of_uniform_bound hr hk1 hc5 htmin htmax
      φB (activeSets cB) hfibB (hGS_unif cB hGB) I₀ hI₀
    have hun : ((closedOffDiag (pullSets φA (activeSets cA)) I₀ ∪
        closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) ≤
        ((closedOffDiag (pullSets φA (activeSets cA)) I₀).card : ℝ) +
        ((closedOffDiag (pullSets φB (activeSets cB)) I₀).card : ℝ) := by
      have hnat := card_closedOffDiag_union_le
        (pullSets φA (activeSets cA)) (pullSets φB (activeSets cB)) I₀
      exact_mod_cast hnat
    linarith
  let P : Ω → Prop := fun ω =>
    ∀ S : Finset (Fin n), (msvGraph φA φB ω.1 ω.2).CliqueFreeOn (S : Set (Fin n)) 3 → S.card < 4 * k
  let BadA (I₀ : Finset (Fin n)) (ω : Ω) : Prop :=
    (msvGraph φA φB ω.1 ω.2).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φA (activeSets ω.1)) I₀ ∪
      closedOffDiag (pullSets φB (activeSets ω.2)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
  let BadB (I₀ : Finset (Fin n)) (ω : Ω) : Prop :=
    (msvGraph φB φA ω.2 ω.1).CliqueFreeOn (I₀ : Set (Fin n)) 3 ∧
    ((closedOffDiag (pullSets φB (activeSets ω.2)) I₀ ∪
      closedOffDiag (pullSets φA (activeSets ω.1)) I₀).card : ℝ) ≤ β * (k : ℝ) ^ 2
  let IA : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I₀ => Set.InjOn φA (I₀ : Set (Fin n)))
  let IB : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun I₀ => Set.InjOn φB (I₀ : Set (Fin n)))
  have hcov : ∀ ω : Ω, ¬ P ω →
      ¬ GS (toBool ω.1) ∨ ¬ GS (toBool ω.2) ∨
      (∃ I₀ ∈ IA, BadA I₀ ω) ∨ (∃ I₀ ∈ IB, BadB I₀ ω) := by
    intro ω hnot
    by_cases hGA : GS (toBool ω.1)
    · by_cases hGB : GS (toBool ω.2)
      · unfold P at hnot
        push Not at hnot
        rcases hnot with ⟨S, hScf, hScard⟩
        rcases hprojAB S hScard with himgA | himgB
        · rcases exists_injOn_subset_of_le_card_image φA himgA with ⟨I₀, hI₀S, hI₀c, hI₀inj⟩
          refine Or.inr (Or.inr (Or.inl ⟨I₀, ?_, ?_, hGS_closed ω.1 ω.2 hGA hGB I₀ hI₀c⟩))
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀c⟩, hI₀inj⟩
          · intro T hTI₀
            exact hScf (hTI₀.trans (Finset.coe_subset.mpr hI₀S))
        · rcases exists_injOn_subset_of_le_card_image φB himgB with ⟨I₀, hI₀S, hI₀c, hI₀inj⟩
          refine Or.inr (Or.inr (Or.inr ⟨I₀, ?_, ?_, ?_⟩))
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀c⟩, hI₀inj⟩
          · rw [msvGraph_swap]
            intro T hTI₀
            exact hScf (hTI₀.trans (Finset.coe_subset.mpr hI₀S))
          · rw [Finset.union_comm]
            exact hGS_closed ω.1 ω.2 hGA hGB I₀ hI₀c
      · exact Or.inr (Or.inl hGB)
    · exact Or.inl hGA
  have hm1 : 1 ≤ m := by omega
  have hSec5_prob :
      ∑ c : CMat, (if ¬ GS (toBool c) then matWeight p c else 0) < 1 / 4 := by
    have hpush :
        (∑ c : CMat, (if ¬ GS (toBool c) then matWeight p c else 0)) =
        ∑ M : Fin m → Fin N → Bool, (if ¬ GS M then boolMatWeight p M else 0) :=
      sum_matWeight_ite_toBool p (fun M => ¬ GS M)
    rw [hpush]
    exact lt_of_le_of_lt
      (prob_not_GoodSec5_le hm1 hN htmin1 hΔ hCbig hKint hp0 hp1 hδ hK1 hη0 hη1
        hK1_ge hS_c1a hS_c1b hS_base hS_c2 hZmin1 hZmin2 hCasym
        hA_c1a hA_c1b hA_base hA_c2a hA_c2b hgeom hgeom2)
      hSec5_lt
  have hBadGS_A :
      ∑ ω : Ω, (if ¬ GS (toBool ω.1) then w ω else 0) < 1 / 4 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ cA : CMat,
        ∑ cB : CMat, (if ¬ GS (toBool cA) then matWeight p cA * matWeight p cB else 0) =
        (if ¬ GS (toBool cA) then matWeight p cA else 0) := by
      intro cA
      by_cases h : ¬ GS (toBool cA)
      · simp_rw [if_pos h]
        rw [← Finset.mul_sum, hsumC, mul_one]
      · simp [h]
    dsimp only [w]
    simp_rw [hinner]
    exact hSec5_prob
  have hBadGS_B :
      ∑ ω : Ω, (if ¬ GS (toBool ω.2) then w ω else 0) < 1 / 4 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ cB : CMat,
        ∑ cA : CMat, (if ¬ GS (toBool cB) then matWeight p cA * matWeight p cB else 0) =
        (if ¬ GS (toBool cB) then matWeight p cB else 0) := by
      intro cB
      by_cases h : ¬ GS (toBool cB)
      · simp_rw [if_pos h]
        rw [← Finset.sum_mul, hsumC, one_mul]
      · simp [h]
    dsimp only [w]
    simp_rw [hinner]
    exact hSec5_prob
  set B_ind : ℝ := Real.exp (-(m : ℝ)) +
    12 * (Real.exp 1 * (m : ℝ) / ((m / 12 : ℕ) : ℝ) * (6 * β)) ^ (m / 12)
  have hB_ind_nn : 0 ≤ B_ind :=
    add_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num)
        (pow_nonneg
          (mul_nonneg
            (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) hβ))
          _))
  have hBadA_le :
      ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) ≤ (n.choose k : ℝ) * B_ind := by
    have h1 :
        ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) ≤
        ∑ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ I₀ ∈ IA, BadA I₀ ω
      · rw [if_pos h]
        rcases h with ⟨I₀, hI₀, hBad⟩
        calc
          w ω = (if BadA I₀ ω then w ω else 0) := (if_pos hBad).symm
          _ ≤ ∑ J ∈ IA, (if BadA J ω then w ω else 0) :=
            Finset.single_le_sum (f := fun J => if BadA J ω then w ω else 0)
              (fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl) hI₀
      · rw [if_neg h]
        exact Finset.sum_nonneg fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl
    have h2 : ∀ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) ≤ B_ind := by
      intro I₀ hI₀
      have hI₀c : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
      have hI₀inj : Set.InjOn φA (I₀ : Set (Fin n)) := (Finset.mem_filter.mp hI₀).2
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ cB : CMat, ∑ cA : CMat, (if BadA I₀ (cA, cB) then matWeight p cA * matWeight p cB else 0)
          = ∑ cB : CMat, (∑ cA : CMat, (if BadA I₀ (cA, cB) then matWeight p cA else 0)) *
              matWeight p cB := by
            refine Finset.sum_congr rfl fun cB _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun cA _ => by split_ifs <;> ring
        _ ≤ ∑ cB : CMat, B_ind * matWeight p cB := by
            refine Finset.sum_le_sum fun cB _ => mul_le_mul_of_nonneg_right ?_
              (matWeight_nonneg hp0 hp1 cB)
            exact prob_closed_and_triangleFree_le hk2 hm12 hp0 hp1 hq0 hq1 hβ
              φA φB cB I₀ hI₀c hI₀inj hmiss hq_exp
        _ = B_ind := by rw [← Finset.mul_sum, hsumC, mul_one]
    have hcardIA : (IA.card : ℝ) ≤ (n.choose k : ℝ) := by
      have hnat : IA.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    calc
      ∑ ω : Ω, (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0)
        ≤ ∑ I₀ ∈ IA, ∑ ω : Ω, (if BadA I₀ ω then w ω else 0) := h1
      _ ≤ ∑ _I₀ ∈ IA, B_ind := Finset.sum_le_sum h2
      _ = (IA.card : ℝ) * B_ind := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * B_ind := mul_le_mul_of_nonneg_right hcardIA hB_ind_nn
  have hBadB_le :
      ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) ≤ (n.choose k : ℝ) * B_ind := by
    have h1 :
        ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) ≤
        ∑ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ∃ I₀ ∈ IB, BadB I₀ ω
      · rw [if_pos h]
        rcases h with ⟨I₀, hI₀, hBad⟩
        calc
          w ω = (if BadB I₀ ω then w ω else 0) := (if_pos hBad).symm
          _ ≤ ∑ J ∈ IB, (if BadB J ω then w ω else 0) :=
            Finset.single_le_sum (f := fun J => if BadB J ω then w ω else 0)
              (fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl) hI₀
      · rw [if_neg h]
        exact Finset.sum_nonneg fun J _ => by split_ifs; exact hw_nn ω; exact le_rfl
    have h2 : ∀ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) ≤ B_ind := by
      intro I₀ hI₀
      have hI₀c : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
      have hI₀inj : Set.InjOn φB (I₀ : Set (Fin n)) := (Finset.mem_filter.mp hI₀).2
      rw [Fintype.sum_prod_type]
      calc
        ∑ cA : CMat, ∑ cB : CMat, (if BadB I₀ (cA, cB) then matWeight p cA * matWeight p cB else 0)
          = ∑ cA : CMat, matWeight p cA *
              (∑ cB : CMat, (if BadB I₀ (cA, cB) then matWeight p cB else 0)) := by
            refine Finset.sum_congr rfl fun cA _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun cB _ => by split_ifs <;> ring
        _ ≤ ∑ cA : CMat, matWeight p cA * B_ind := by
            refine Finset.sum_le_sum fun cA _ => mul_le_mul_of_nonneg_left ?_
              (matWeight_nonneg hp0 hp1 cA)
            exact prob_closed_and_triangleFree_le hk2 hm12 hp0 hp1 hq0 hq1 hβ
              φB φA cA I₀ hI₀c hI₀inj hmiss hq_exp
        _ = B_ind := by rw [← Finset.sum_mul, hsumC, one_mul]
    have hcardIB : (IB.card : ℝ) ≤ (n.choose k : ℝ) := by
      have hnat : IB.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    calc
      ∑ ω : Ω, (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0)
        ≤ ∑ I₀ ∈ IB, ∑ ω : Ω, (if BadB I₀ ω then w ω else 0) := h1
      _ ≤ ∑ _I₀ ∈ IB, B_ind := Finset.sum_le_sum h2
      _ = (IB.card : ℝ) * B_ind := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.choose k : ℝ) * B_ind := mul_le_mul_of_nonneg_right hcardIB hB_ind_nn
  have hlt : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ P ω), w ω < 1 := by
    rw [Finset.sum_filter]
    have hpt :
        ∑ ω : Ω, (if ¬ P ω then w ω else 0) ≤
        (∑ ω : Ω, if ¬ GS (toBool ω.1) then w ω else 0) +
        (∑ ω : Ω, if ¬ GS (toBool ω.2) then w ω else 0) +
        (∑ ω : Ω, if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) +
        (∑ ω : Ω, if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := hw_nn ω
      have h0 : 0 ≤ (if ¬ GS (toBool ω.1) then w ω else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if ¬ GS (toBool ω.2) then w ω else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ∃ I₀ ∈ IA, BadA I₀ ω then w ω else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if ∃ I₀ ∈ IB, BadB I₀ ω then w ω else 0) := by split_ifs <;> linarith
      by_cases hnot : ¬ P ω
      · rw [if_pos hnot]
        rcases hcov ω hnot with h | h | h | h
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
      · rw [if_neg hnot]
        linarith
    linarith
  obtain ⟨⟨cA, cB⟩, hGood⟩ := exists_of_weighted_prob_lt_one w hw_nn hw_sum P hlt
  exact ⟨msvGraph φA φB cA cB, msvGraph_cliqueFree_four φA φB cA cB, hGood⟩
private lemma ev_log_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ ε := by
    have ho := (isLittleO_log_rpow_atTop hε).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hrpow0 : 0 ≤ x ^ ε := Real.rpow_nonneg (by linarith) ε
    rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hrpow0, one_mul] at hx
    exact hx
  exact tendsto_natCast_atTop_atTop.eventually h1
private lemma ev_const_le_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ ε :=
  tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop C)
private lemma ev_const_le_log (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ Real.log (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop C)
private lemma half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have he4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) hle2
private lemma pow_half_le_inv_sq_of_four_log_le {x : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hk : 4 * Real.log x ≤ (k : ℝ)) :
    (1 / 2 : ℝ) ^ k ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  calc
    (1 / 2 : ℝ) ^ k ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k :=
      pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half k
    _ = Real.exp (-(k : ℝ) / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(Real.log x * (2 : ℕ))) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = 1 / x ^ 2 := by
      rw [Real.exp_neg, Real.exp_mul, Real.exp_log hx0, Real.rpow_natCast, one_div]
private lemma choose_le_two_pow_real (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have hnat : n.choose k ≤ 2 ^ n := by
    calc
      n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
        by_cases hkn : k ≤ n
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast hnat
private lemma choose_le_pow_nat_real (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n.choose k ≤ n ^ k := by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) h1
  exact_mod_cast hnat
private lemma rpow_le_of_le_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab
private noncomputable def CpV : ℝ := (2 : ℝ) ^ (-40 : ℤ)
private noncomputable def CkV : ℝ := (2 : ℝ) ^ (45 : ℕ)
private noncomputable def CmV : ℝ := (2 : ℝ) ^ (51 : ℕ)
private noncomputable def βV : ℝ := (2 : ℝ) ^ (-14 : ℤ)
private noncomputable def c5V : ℝ := βV / 4
private noncomputable def qV : ℝ := Real.exp (-2) / 4
private def CbigV : ℕ := 1024
private def KintV : ℕ := 128
private def CasymV : ℕ := 1 + 14 * KintV
private noncomputable def rV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 8))
private noncomputable def NV (n : ℕ) : ℕ := n / rV n
private noncomputable def kV (n : ℕ) : ℕ :=
  Nat.floor (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
private noncomputable def mV (n : ℕ) : ℕ :=
  Nat.floor (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2))
private noncomputable def pV (n : ℕ) : ℝ := CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
private noncomputable def tminV (n : ℕ) : ℕ := Nat.floor ((kV n : ℝ) / (12 * (rV n : ℝ)))
private noncomputable def tmaxV (n : ℕ) : ℕ := Nat.ceil ((kV n : ℝ) / (3 * (rV n : ℝ)))
private noncomputable def MmaxV (n : ℕ) : ℕ := Nat.ceil (6 * (NV n : ℝ) * pV n)
private noncomputable def Δ0V (n : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ))
private noncomputable def K1V (n : ℕ) : ℝ := (KintV : ℝ) * (Δ0V n : ℝ)
private noncomputable def δV (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 64)
private noncomputable def YmaxV (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 64))
private noncomputable def ZminV (n : ℕ) : ℕ := Δ0V n * Δ0V n + 2 * KintV * Δ0V n
private noncomputable def MsumV (n : ℕ) : ℕ := 2 * Δ0V n * tmaxV n
private structure AsympBase (n : ℕ) : Prop where
  hn2 : (2 : ℝ) ≤ (n : ℝ)
  hlog_ge : (2 : ℝ) ^ (80 : ℕ) ≤ Real.log (n : ℝ)
  hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048)
  hC_le : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048)
private structure CoreBounds1 (n : ℕ) : Prop where
  hx1 : (1 : ℝ) ≤ (n : ℝ)
  hxpos : (0 : ℝ) < (n : ℝ)
  hL1 : (1 : ℝ) ≤ Real.log (n : ℝ)
  hLpos : (0 : ℝ) < Real.log (n : ℝ)
  hsqrt_xL : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
    (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  hLhalf_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  hLhalf_le : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4096)
  hL32_le : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048)
  hsmall_inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (2 : ℝ) ^ (-80 : ℤ)
  hr_le : (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)
  hr_ge : (n : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (rV n : ℝ)
  hr1 : 1 ≤ rV n
  hrpos : (0 : ℝ) < (rV n : ℝ)
  hrN_ge : (n : ℝ) - (rV n : ℝ) ≤ (rV n : ℝ) * (NV n : ℝ)
  hN_le_div : (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ)
  hN_le : (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8)
  hN_le_rpow : (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048)
  hN_ge : (n : ℝ) ^ ((7 : ℝ) / 8) / 2 ≤ (NV n : ℝ)
  hN_ge_rpow : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ (NV n : ℝ)
  hN1 : 1 ≤ NV n
  hN_le_x : (NV n : ℝ) ≤ (n : ℝ)
  hk_le : (kV n : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  hk_ge_31 : (31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ)
  hk_ge_half : (1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ)
  hk2 : 2 ≤ kV n
  hk_le_rpow : (kV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048)
  hkN : kV n ≤ NV n
  hm_le : (mV n : ℝ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)
  hm_ge : (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (mV n : ℝ)
  hm24 : 24 ≤ mV n
  hm12 : 12 ≤ mV n
  hm_le_rpow : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)
  hm_le_x : (mV n : ℝ) ≤ (n : ℝ)
  hm_ge_32kL : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤ (mV n : ℝ)
  hp0 : 0 ≤ pV n
  hp1 : pV n ≤ 1
  hp_le_rpow : pV n ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)
  hpk_ge : 30 ≤ pV n * (kV n : ℝ)
  hmp_le : (mV n : ℝ) * pV n ≤ 2048 * Real.log (n : ℝ)
private structure CoreBounds2 (n : ℕ) : Prop where
  hNp_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (NV n : ℝ) * pV n
  hNp_ge1 : (1 : ℝ) ≤ (NV n : ℝ) * pV n
  hMmax_ge : 6 * (NV n : ℝ) * pV n ≤ (MmaxV n : ℝ)
  hMmax_le : (MmaxV n : ℝ) ≤ 7 * (NV n : ℝ) * pV n
  hMmax1 : 1 ≤ MmaxV n
  hMmax_le_x38 : (MmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8)
  hΔ0_ge : (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) ≤ (Δ0V n : ℝ)
  hΔ0_le : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)
  hΔ0_1 : 1 ≤ Δ0V n
  hΔ0_rpow : (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048)
  hK1_nn : 0 ≤ K1V n
  hK1_rpow : K1V n ≤ (n : ℝ) ^ ((3 : ℝ) / 2048)
  hYmax_le : (YmaxV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64)
  hYmax_ge : (n : ℝ) ^ ((1 : ℝ) / 64) / 2 ≤ (YmaxV n : ℝ)
  hYmax1 : 1 ≤ YmaxV n
  hZmin_rpow : (ZminV n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048)
  htmin_cond : 2 * (tminV n : ℝ) ≤ (kV n : ℝ) / (6 * (rV n : ℝ))
  htmax_cond : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 ≤ (tmaxV n : ℝ)
  htmin_ge_kr : (kV n : ℝ) / (24 * (rV n : ℝ)) ≤ (tminV n : ℝ)
  htmin_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (tminV n : ℝ)
  htmin1 : 1 ≤ tminV n
  htmax_le_rpow : (tmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048)
  hMsum_rpow : (MsumV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048)
private lemma msv_core_bounds_1 {n : ℕ} (hb : AsympBase n) : CoreBounds1 n := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [hb.hn2]
  have hxpos : (0 : ℝ) < (n : ℝ) := by linarith [hb.hn2]
  have hL1 : (1 : ℝ) ≤ Real.log (n : ℝ) := le_trans (by norm_num) hb.hlog_ge
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hsqrt_xL : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
      (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hLhalf_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow hL1 (by norm_num)
  have hLhalf_le : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 4096) := by
    calc
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2048)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hLpos.le hb.hlog_le (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 4096) := by rw [← Real.rpow_mul hxpos.le]; norm_num
  have hL32_le : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := by
    calc
      (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((n : ℝ) ^ ((1 : ℝ) / 2048)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hLpos.le hb.hlog_le (by norm_num)
      _ = (n : ℝ) ^ ((3 : ℝ) / 4096) := by rw [← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
  have hsmall_inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    rw [show -(1 : ℝ) / 2048 = -((1 : ℝ) / 2048) by ring, Real.rpow_neg hxpos.le]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (80 : ℕ)) hb.hC_le
    have heq : ((2 : ℝ) ^ (80 : ℕ))⁻¹ = (2 : ℝ) ^ (-80 : ℤ) := by norm_num
    linarith
  have hx18_ge : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
    le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num))
  have hr_le : (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hr_ge : (n : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (rV n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 8) < (rV n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hr1 : 1 ≤ rV n := by
    have : (1 : ℝ) ≤ (rV n : ℝ) := by linarith
    exact_mod_cast this
  have hrpos : (0 : ℝ) < (rV n : ℝ) := by exact_mod_cast (by omega : 0 < rV n)
  have hrN_le : (rV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) := by
    have hnat : rV n * NV n ≤ n := Nat.mul_div_le n (rV n)
    exact_mod_cast hnat
  have hrN_ge : (n : ℝ) - (rV n : ℝ) ≤ (rV n : ℝ) * (NV n : ℝ) := by
    have hnat : n < rV n * (NV n + 1) := by
      have hdiv := Nat.div_add_mod n (rV n)
      have hmod := Nat.mod_lt n (by omega : 0 < rV n)
      change n < rV n * (n / rV n + 1)
      nlinarith
    have hr' : (n : ℝ) < (rV n : ℝ) * ((NV n : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hN_le_div : (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ) := (le_div_iff₀ hrpos).mpr (by linarith)
  have hN_le : (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
    calc
      (NV n : ℝ) ≤ (n : ℝ) / (rV n : ℝ) := hN_le_div
      _ ≤ (n : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
        div_le_div_of_nonneg_left hxpos.le (by positivity) hr_ge
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8)) := by rw [Real.rpow_one]; ring
      _ = 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_sub hxpos]; norm_num
  have hN_le_rpow : (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) := by
    calc
      (NV n : ℝ) ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := hN_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
      _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hN_ge : (n : ℝ) ^ ((7 : ℝ) / 8) / 2 ≤ (NV n : ℝ) := by
    have h1 : (n : ℝ) / (rV n : ℝ) - 1 ≤ (NV n : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hrpos]; linarith
    have h2 : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (n : ℝ) / (rV n : ℝ) := by
      calc
        (n : ℝ) ^ ((7 : ℝ) / 8) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        _ = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
        _ ≤ (n : ℝ) / (rV n : ℝ) := div_le_div_of_nonneg_left hxpos.le hrpos hr_le
    have hx78 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    linarith
  have hN_ge_rpow : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ (NV n : ℝ) := by
    have h2inv : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ 1 / 2 :=
      hsmall_inv.trans (by norm_num)
    calc
      (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) = (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 2048) := by
        rw [← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8) * (1 / 2) :=
        mul_le_mul_of_nonneg_left h2inv (Real.rpow_nonneg hxpos.le _)
      _ ≤ (NV n : ℝ) := by linarith
  have hN1 : 1 ≤ NV n := by
    have hx78 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    have : (1 : ℝ) ≤ (NV n : ℝ) := by linarith
    exact_mod_cast this
  have hN_le_x : (NV n : ℝ) ≤ (n : ℝ) := by
    have hnat : NV n ≤ n := Nat.div_le_self n (rV n)
    exact_mod_cast hnat
  have hCk_sqrt_ge : (2 : ℝ) ^ (45 : ℕ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [hsqrt_xL]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by norm_num)) hLhalf_ge1
    have hCk0 : (0 : ℝ) ≤ CkV := by unfold CkV; positivity
    have hCkeq : CkV = (2 : ℝ) ^ (45 : ℕ) := rfl
    nlinarith
  have hk_le : (kV n : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    Nat.floor_le (by unfold CkV; positivity)
  have hk_ge_31 : (31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ) := by
    have hlt : CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < (kV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbig : (32 : ℝ) ≤ CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      le_trans (by norm_num) hCk_sqrt_ge
    linarith
  have hk_ge_half : (1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤ (kV n : ℝ) := by
    linarith
  have hk2 : 2 ≤ kV n := by
    have : (2 : ℝ) ≤ (kV n : ℝ) := by linarith
    exact_mod_cast this
  have hk_le_rpow : (kV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) := by
    calc
      (kV n : ℝ) ≤ CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rwa [← hsqrt_xL]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096)) := by
        refine mul_le_mul (le_trans (by unfold CkV; norm_num) hb.hC_le)
          (mul_le_mul_of_nonneg_left hLhalf_le (Real.rpow_nonneg hxpos.le _))
          (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 2048 + 1 / 4096) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
  have hkN : kV n ≤ NV n := by
    have h1 : (kV n : ℝ) ≤ (NV n : ℝ) :=
      hk_le_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num)).trans hN_ge_rpow)
    exact_mod_cast h1
  have hCm_ge : (2 : ℝ) ^ (51 : ℕ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.one_le_rpow hx1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hL1 (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    have hCm0 : (0 : ℝ) ≤ CmV := by unfold CmV; positivity
    have hCmeq : CmV = (2 : ℝ) ^ (51 : ℕ) := rfl
    nlinarith
  have hm_le : (mV n : ℝ) ≤ CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
    Nat.floor_le (by unfold CmV; positivity)
  have hm_ge : (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤ (mV n : ℝ) := by
    have hlt : CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) < (mV n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hm24 : 24 ≤ mV n := by
    have : (24 : ℝ) ≤ (mV n : ℝ) := by linarith
    exact_mod_cast this
  have hm12 : 12 ≤ mV n := by omega
  have hm_le_rpow : (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := by
    calc
      (mV n : ℝ) ≤ CmV * (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
        rwa [Real.sqrt_eq_rpow] at hm_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((2 : ℝ) / 2048) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (le_trans (by unfold CmV; norm_num) hb.hC_le)
            (Real.rpow_nonneg hxpos.le _))
          hL32_le (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
  have hm_le_x : (mV n : ℝ) ≤ (n : ℝ) := by
    calc
      (mV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) := hm_le_rpow
      _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hm_ge_32kL : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤ (mV n : ℝ) := by
    have hL32 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) =
        (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      calc
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)
          = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add hLpos]; norm_num
    have h1 : 32 * (kV n : ℝ) * Real.log (n : ℝ) ≤
        32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      have : (0 : ℝ) ≤ 32 * Real.log (n : ℝ) := by positivity
      nlinarith
    have h2 : 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) * Real.log (n : ℝ) =
        (1 / 2 : ℝ) * (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
      have hCm_eq : CmV = 64 * CkV := by unfold CmV CkV; norm_num
      rw [hCm_eq]
      calc
        32 * (CkV * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) * Real.log (n : ℝ)
          = 32 * CkV * Real.sqrt (n : ℝ) *
              ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)) := by ring
        _ = 32 * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by rw [hL32]
        _ = (1 / 2 : ℝ) * (64 * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by ring
    linarith
  have hp0 : 0 ≤ pV n := by unfold pV CpV; positivity
  have hp_le_rpow : pV n ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    unfold pV
    rw [hsqrt_xL, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hxpos.le, ← one_div]
    have hCp1 : CpV ≤ 1 := by unfold CpV; norm_num
    have hden : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) hLhalf_ge1
    calc
      CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))
        ≤ 1 / ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hCp1 (by positivity)
      _ ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 2) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hxpos _) hden
  have hp1 : pV n ≤ 1 :=
    hp_le_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num : -(1 : ℝ) / 2 ≤ 0)).trans (by simp))
  have hpk_ge : 30 ≤ pV n * (kV n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hxpos hLpos)
    have h1 : pV n * ((31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) ≤
        pV n * (kV n : ℝ) := mul_le_mul_of_nonneg_left hk_ge_31 hp0
    have h2 : pV n * ((31 : ℝ) / 32 * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) = 31 := by
      unfold pV CpV CkV
      field_simp [hsq_pos.ne']
      norm_num
    linarith
  have hmp_le : (mV n : ℝ) * pV n ≤ 2048 * Real.log (n : ℝ) := by
    have h1 : (mV n : ℝ) * pV n ≤
        (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) * pV n :=
      mul_le_mul_of_nonneg_right hm_le hp0
    have hLdiv : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) =
        Real.log (n : ℝ) := by
      rw [← Real.rpow_sub hLpos]; norm_num
    have h2 : (CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) * pV n =
        2048 * Real.log (n : ℝ) := by
      unfold pV
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
      have hsqx : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
      have hLh : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      have hCmCp : CmV * CpV = 2048 := by unfold CmV CpV; norm_num
      calc
        CmV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) *
            (CpV / (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)))
          = (CmV * CpV) * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) *
              ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by ring
        _ = 2048 * 1 * Real.log (n : ℝ) := by rw [hCmCp, div_self hsqx, hLdiv]
        _ = 2048 * Real.log (n : ℝ) := by ring
    linarith
  exact ⟨hx1, hxpos, hL1, hLpos, hsqrt_xL, hLhalf_ge1, hLhalf_le, hL32_le, hsmall_inv,
    hr_le, hr_ge, hr1, hrpos, hrN_ge, hN_le_div, hN_le, hN_le_rpow, hN_ge, hN_ge_rpow, hN1,
    hN_le_x, hk_le, hk_ge_31, hk_ge_half, hk2, hk_le_rpow, hkN, hm_le, hm_ge, hm24, hm12,
    hm_le_rpow, hm_le_x, hm_ge_32kL, hp0, hp1, hp_le_rpow, hpk_ge, hmp_le⟩
private lemma msv_core_bounds_2 {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    CoreBounds2 n := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hLpos := c1.hLpos
  have hNp_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (NV n : ℝ) * pV n := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
        (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) ≤ (NV n : ℝ) * pV n := by
      refine mul_le_mul c1.hN_ge_rpow ?_ (by unfold CpV; positivity) (Nat.cast_nonneg _)
      unfold pV
      rw [c1.hsqrt_xL]
      exact div_le_div_of_nonneg_left (by unfold CpV; positivity) (by positivity)
        (mul_le_mul_of_nonneg_left c1.hLhalf_le (Real.rpow_nonneg hxpos.le _))
    have hCp_ge : (n : ℝ) ^ (-(1 : ℝ) / 2048) ≤ CpV := by
      have h : (2 : ℝ) ^ (-80 : ℤ) ≤ CpV := by unfold CpV; norm_num
      exact c1.hsmall_inv.trans h
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤
        (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
          (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) := by
      calc
        (n : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048 - 1 / 2048 - 1 / 2 - 1 / 4096) :=
            rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
              ((n : ℝ) ^ (-(1 : ℝ) / 2048) /
                ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) *
              (CpV / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4096))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hCp_ge (by positivity))
              (Real.rpow_nonneg hxpos.le _)
    linarith
  have hNp_ge1 : (1 : ℝ) ≤ (NV n : ℝ) * pV n :=
    le_trans (Real.one_le_rpow hx1 (by norm_num)) hNp_ge
  have hMmax_ge : 6 * (NV n : ℝ) * pV n ≤ (MmaxV n : ℝ) := Nat.le_ceil _
  have hMmax_le : (MmaxV n : ℝ) ≤ 7 * (NV n : ℝ) * pV n := by
    have hlt : (MmaxV n : ℝ) < 6 * (NV n : ℝ) * pV n + 1 :=
      Nat.ceil_lt_add_one (by have := c1.hp0; positivity)
    linarith
  have hMmax1 : 1 ≤ MmaxV n := by
    have : (1 : ℝ) ≤ (MmaxV n : ℝ) := by linarith
    exact_mod_cast this
  have hMmax_le_x38 : (MmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := by
    have hNp_le : (NV n : ℝ) * pV n ≤ 2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (NV n : ℝ) * pV n ≤
          (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        refine mul_le_mul c1.hN_le ?_ c1.hp0 (by positivity)
        unfold pV; rw [c1.hsqrt_xL]
        exact div_le_div_of_nonneg_left (by unfold CpV; positivity) (Real.rpow_pos_of_pos hxpos _)
          (le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) c1.hLhalf_ge1)
      have h2 : (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2)) =
          2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by
        have hsub : (n : ℝ) ^ ((7 : ℝ) / 8) / (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        calc
          (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) * (CpV / (n : ℝ) ^ ((1 : ℝ) / 2))
            = 2 * CpV * ((n : ℝ) ^ ((7 : ℝ) / 8) / (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 2 * CpV * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [hsub]
      linarith
    have h14Cp : 14 * CpV ≤ 1 := by unfold CpV; norm_num
    have hx38_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hΔ0_ge : (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) ≤ (Δ0V n : ℝ) := Nat.le_ceil _
  have hΔ0_le : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ) := by
    have hlt : (Δ0V n : ℝ) < (2 : ℝ) ^ (14 : ℕ) * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by have := c1.hLpos; positivity)
    linarith [c1.hL1]
  have hΔ0_1 : 1 ≤ Δ0V n := by
    have : (1 : ℝ) ≤ (Δ0V n : ℝ) := by linarith [c1.hL1]
    exact_mod_cast this
  have hΔ0_rpow : (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := by
    calc
      (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ) := hΔ0_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
        mul_le_mul (le_trans (by norm_num) hb.hC_le) hb.hlog_le c1.hLpos.le (by positivity)
      _ = (n : ℝ) ^ ((2 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hK1_nn : 0 ≤ K1V n := by unfold K1V; positivity
  have hK1_rpow : K1V n ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) := by
    unfold K1V
    calc
      (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
        mul_le_mul (le_trans (by unfold KintV; norm_num) hb.hC_le) hΔ0_rpow
          (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hYmax_le : (YmaxV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hYmax_ge : (n : ℝ) ^ ((1 : ℝ) / 64) / 2 ≤ (YmaxV n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 64) < (YmaxV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hx164 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    linarith
  have hYmax1 : 1 ≤ YmaxV n := by
    have hx164 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 64) :=
      le_trans (by norm_num) (le_trans hb.hC_le (rpow_le_of_le_exp hx1 (by norm_num)))
    have : (1 : ℝ) ≤ (YmaxV n : ℝ) := by linarith
    exact_mod_cast this
  have hZmin_rpow : (ZminV n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
    have hZcast : (ZminV n : ℝ) = (Δ0V n : ℝ) * (Δ0V n : ℝ) + 2 * (KintV : ℝ) * (Δ0V n : ℝ) := by
      unfold ZminV; push_cast; ring
    rw [hZcast]
    have h1 : (Δ0V n : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 2048) := by
      calc
        (Δ0V n : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul hΔ0_rpow hΔ0_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((4 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h2 : 2 * (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) := by
      calc
        2 * (KintV : ℝ) * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul (le_trans (by unfold KintV; norm_num) hb.hC_le) hΔ0_rpow
            (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have h3 : (n : ℝ) ^ ((4 : ℝ) / 2048) + (n : ℝ) ^ ((3 : ℝ) / 2048) ≤
        2 * (n : ℝ) ^ ((4 : ℝ) / 2048) := by
      linarith [rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 2048 ≤ 4 / 2048)]
    have h4 : 2 * (n : ℝ) ^ ((4 : ℝ) / 2048) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
      calc
        2 * (n : ℝ) ^ ((4 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((4 : ℝ) / 2048) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    linarith
  have htmin_le : (tminV n : ℝ) ≤ (kV n : ℝ) / (12 * (rV n : ℝ)) := Nat.floor_le (by positivity)
  have htmin_cond : 2 * (tminV n : ℝ) ≤ (kV n : ℝ) / (6 * (rV n : ℝ)) := by
    have : 2 * ((kV n : ℝ) / (12 * (rV n : ℝ))) = (kV n : ℝ) / (6 * (rV n : ℝ)) := by ring
    linarith
  have htmax_ge : (kV n : ℝ) / (3 * (rV n : ℝ)) ≤ (tmaxV n : ℝ) := Nat.le_ceil _
  have htmax_cond : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 ≤ (tmaxV n : ℝ) := by
    have hnn : 0 ≤ (kV n : ℝ) / (rV n : ℝ) := by positivity
    have h1 : 3 * ((kV n : ℝ) / (6 * (rV n : ℝ))) / 2 = (1 / 4 : ℝ) * ((kV n : ℝ) / (rV n : ℝ)) := by
      ring
    have h2 : (kV n : ℝ) / (3 * (rV n : ℝ)) = (1 / 3 : ℝ) * ((kV n : ℝ) / (rV n : ℝ)) := by ring
    linarith
  have hkr_ge : (1 / 2 : ℝ) * CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (rV n : ℝ) ≤
      (kV n : ℝ) / (rV n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [c1.hk_ge_half]) c1.hrpos.le
  have hkr_ge_x38 : 24 * (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (kV n : ℝ) / (rV n : ℝ) := by
    have h1 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
      calc
        (n : ℝ) ^ ((3 : ℝ) / 8) = (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_sub hxpos]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) c1.hrpos c1.hr_le
    have h2 : 24 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) ≤
        (1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by
      have hnum : 24 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤
          (1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        have h1' : (24 : ℝ) ≤ (1 / 2 : ℝ) * CkV := by unfold CkV; norm_num
        have h2' : (n : ℝ) ^ ((1 : ℝ) / 2) ≤
            (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _) c1.hLhalf_ge1
        nlinarith [Real.rpow_nonneg hxpos.le ((1 : ℝ) / 2)]
      calc
        24 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) = (24 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by ring
        _ ≤ ((1 / 2 : ℝ) * CkV * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) / (rV n : ℝ) :=
          div_le_div_of_nonneg_right hnum c1.hrpos.le
    rw [← c1.hsqrt_xL] at h2
    linarith
  have htmin_ge_kr : (kV n : ℝ) / (24 * (rV n : ℝ)) ≤ (tminV n : ℝ) := by
    have hlt : (kV n : ℝ) / (12 * (rV n : ℝ)) < (tminV n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge2 : (2 : ℝ) ≤ (kV n : ℝ) / (12 * (rV n : ℝ)) := by
      have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
      have : (kV n : ℝ) / (12 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 12 := by ring
      linarith
    have : ((kV n : ℝ) / (12 * (rV n : ℝ))) / 2 = (kV n : ℝ) / (24 * (rV n : ℝ)) := by ring
    linarith
  have htmin_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (tminV n : ℝ) := by
    have : (kV n : ℝ) / (24 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 24 := by ring
    linarith
  have htmin1 : 1 ≤ tminV n := by
    have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
    have : (1 : ℝ) ≤ (tminV n : ℝ) := by linarith
    exact_mod_cast this
  have htmax_le_rpow : (tmaxV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by
    have hlt : (tmaxV n : ℝ) < (kV n : ℝ) / (3 * (rV n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hkr_le : (kV n : ℝ) / (rV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by
      calc
        (kV n : ℝ) / (rV n : ℝ)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) / ((n : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
            div_le_div₀ (by positivity) c1.hk_le_rpow (by positivity) c1.hr_ge
        _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048) / (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
        _ = 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by rw [← Real.rpow_sub hxpos]; ring_nf
    have h1 : (tmaxV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := by
      have hx38_1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := Real.one_le_rpow hx1 (by norm_num)
      have : (kV n : ℝ) / (3 * (rV n : ℝ)) = ((kV n : ℝ) / (rV n : ℝ)) / 3 := by ring
      linarith
    calc
      (tmaxV n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) := h1
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 2 / 2048) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
      _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hMsum_rpow : (MsumV n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) := by
    have hcast : (MsumV n : ℝ) = 2 * (Δ0V n : ℝ) * (tmaxV n : ℝ) := by
      unfold MsumV; push_cast; ring
    rw [hcast]
    calc
      2 * (Δ0V n : ℝ) * (tmaxV n : ℝ)
        ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) *
            (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) := by
          refine mul_le_mul
            (mul_le_mul (le_trans (by norm_num) hb.hC_le) hΔ0_rpow (Nat.cast_nonneg _) (by positivity))
            htmax_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
  exact ⟨hNp_ge, hNp_ge1, hMmax_ge, hMmax_le, hMmax1, hMmax_le_x38, hΔ0_ge, hΔ0_le, hΔ0_1,
    hΔ0_rpow, hK1_nn, hK1_rpow, hYmax_le, hYmax_ge, hYmax1, hZmin_rpow, htmin_cond, htmax_cond,
    htmin_ge_kr, htmin_ge_x38, htmin1, htmax_le_rpow, hMsum_rpow⟩
private lemma msv_good_maps_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    Real.exp 1 * (n : ℝ) ≤ 3 * (rV n : ℝ) * (NV n : ℝ) ∧
    (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) < 1 / 4 ∧
    (n.choose (4 * kV n) : ℝ) *
      ((NV n |>.choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2 < 1 / 2 := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn_map : Real.exp 1 * (n : ℝ) ≤ 3 * (rV n : ℝ) * (NV n : ℝ) := by
    have hr_le_x : 3 * (rV n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have h2 : 12 * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) := by
        calc
          12 * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
          _ = (n : ℝ) ^ ((1 : ℝ) / 8 + 1 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      linarith [c1.hr_le]
    have he_275 : Real.exp 1 ≤ (11 : ℝ) / 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have hmul : Real.exp 1 * (n : ℝ) ≤ (11 : ℝ) / 4 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right he_275 hxpos.le
    linarith [c1.hrN_ge]
  have hbucket : (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) < 1 / 4 := by
    have h4L : 4 * Real.log (n : ℝ) ≤ ((6 * rV n : ℕ) : ℝ) := by
      push_cast
      have h1 : 4 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) := by linarith [hb.hlog_le]
      have h2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        have h3 : (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤
            (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (Real.rpow_nonneg hxpos.le _)
        have h4 : (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_add hxpos]; exact rpow_le_of_le_exp hx1 (by norm_num)
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hxpos.le _
        linarith
      linarith [c1.hr_ge]
    have hpow := pow_half_le_inv_sq_of_four_log_le hx1 h4L
    have hx_big : (8 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) := le_trans hb.hC_le (by
        calc (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _)
      linarith
    calc
      (NV n : ℝ) * (1 / 2 : ℝ) ^ (6 * rV n) ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul c1.hN_le_x hpow (by positivity) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hproj :
      (n.choose (4 * kV n) : ℝ) *
        (((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2 < 1 / 2 := by
    have hN1 := c1.hN1
    have hk2 := c1.hk2
    have hNpos : (0 : ℝ) < (NV n : ℝ) := by exact_mod_cast (by omega : 0 < NV n)
    have hkpos : (0 : ℝ) < (kV n : ℝ) := by exact_mod_cast (by omega : 0 < kV n)
    have h1 : (n.choose (4 * kV n) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) := by
      refine (choose_le_mul_div_pow n (4 * kV n) (by omega)).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ (4 * kV n)
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) hkpos (by linarith)
    have h2 : ((NV n).choose (kV n) : ℝ) ≤ (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n :=
      choose_le_mul_div_pow (NV n) (kV n) (by omega)
    have h3 : ((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n) ≤
        (Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n := by
      calc
        ((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)
          ≤ (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n *
              ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ)) ^ kV n *
              (((kV n : ℝ) / (NV n : ℝ)) ^ 4) ^ kV n := by
            rw [← pow_mul, mul_comm 4 (kV n)]
        _ = (Real.exp 1 * (NV n : ℝ) / (kV n : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ 4) ^ kV n :=
            (mul_pow _ _ (kV n)).symm
        _ = (Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n := by
            congr 1; field_simp [hNpos.ne', hkpos.ne']
    have hbase : (Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6 ≤ 1 / 2 := by
      have he6 : (Real.exp 1) ^ 6 ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
        le_trans (by
          have : (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt3.le 6
          linarith) hb.hC_le
      have hk2_rpow : (kV n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) := by
        calc
          (kV n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 2 / 2048)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hk_le_rpow 2
          _ = (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hN6_ge : (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) ≤ (NV n : ℝ) ^ 6 := by
        calc
          (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) = ((n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048)) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (NV n : ℝ) ^ 6 := pow_le_pow_left₀ (Real.rpow_nonneg hxpos.le _) c1.hN_ge_rpow 6
      calc
        (Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) + 4 / 2048) /
              (n : ℝ) ^ ((21 : ℝ) / 4 - 6 / 2048) := by
            refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hxpos _) hN6_ge
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_right he6 (by positivity)) hk2_rpow
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4 + 11 / 2048) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ 1 / 2 := c1.hsmall_inv.trans (by norm_num)
    calc
      (n.choose (4 * kV n) : ℝ) *
          (((NV n).choose (kV n) : ℝ) * ((kV n : ℝ) / (NV n : ℝ)) ^ (4 * kV n)) ^ 2
        ≤ (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) *
            ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n) ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h3 2) (by positivity) (by positivity)
      _ = ((Real.exp 1) ^ 6 * (n : ℝ) ^ 4 * (kV n : ℝ) ^ 2 / (NV n : ℝ) ^ 6) ^ kV n := by
          have hA : (Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ (4 * kV n) =
              ((Real.exp 1 * (n : ℝ) / (kV n : ℝ)) ^ 4) ^ kV n := by
            rw [← pow_mul]
          have hB : ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ kV n) ^ 2 =
              ((Real.exp 1 * ((kV n : ℝ) / (NV n : ℝ)) ^ 3) ^ 2) ^ kV n := by
            rw [← pow_mul, mul_comm (kV n) 2, pow_mul]
          rw [hA, hB, ← mul_pow]
          congr 1
          field_simp [hNpos.ne', hkpos.ne']
      _ ≤ (1 / 2 : ℝ) ^ kV n := pow_le_pow_left₀ (by positivity) hbase (kV n)
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
      _ < 1 / 2 := by norm_num
  exact ⟨hn_map, hbucket, hproj⟩
private lemma msv_lemma51_35_bounds {n : ℕ} (c1 : CoreBounds1 n) (c2 : CoreBounds2 n) :
    (∀ t : ℕ, tminV n ≤ t → t ≤ tmaxV n →
      (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) + (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
      (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) +
      2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) +
      16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ c5V * (t : ℝ) ^ 2) ∧
    (2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
      (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ)) ≤ βV * (kV n : ℝ) ^ 2) := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hLpos := c1.hLpos
  have hp0 := c1.hp0
  have hMmaxΔ_over_tmin : (MmaxV n : ℝ) * (Δ0V n : ℝ) / (tminV n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) := by
    have htmin1 := c2.htmin1
    have htmin_pos : (0 : ℝ) < (tminV n : ℝ) := by exact_mod_cast (by omega : 0 < tminV n)
    have hNp_sharp : (NV n : ℝ) * pV n ≤
        CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
      have h1 : (NV n : ℝ) * pV n ≤
          ((n : ℝ) / (rV n : ℝ)) * (CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right c1.hN_le_div c1.hp0
      have h2 : ((n : ℝ) / (rV n : ℝ)) * (CpV / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) := by
        rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hxpos.le
        have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
        have hLhne : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        field_simp [c1.hrpos.ne', hsqne, hLhne]
        rw [sq, hsq]; ring
      linarith
    have htmin_sharp :
        (1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) ≤
        (tminV n : ℝ) := by
      have h1 : ((1 / 2 : ℝ) * (CkV * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) / (24 * (rV n : ℝ)) ≤
          (kV n : ℝ) / (24 * (rV n : ℝ)) :=
        div_le_div_of_nonneg_right c1.hk_ge_half (by positivity)
      rw [Real.sqrt_mul hxpos.le, Real.sqrt_eq_rpow (Real.log (n : ℝ))] at h1
      have h2 : (1 / 2 : ℝ) * (CkV * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) /
          (24 * (rV n : ℝ)) =
          (1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
        ring
      linarith [c2.htmin_ge_kr]
    have hnum_le : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤
        7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
      have hLmul : Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) =
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
        calc
          Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
            = (Real.log (n : ℝ)) ^ (1 : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one]
          _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_sub hLpos]; norm_num
      calc
        (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (7 * ((NV n : ℝ) * pV n)) * ((2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)) :=
          mul_le_mul (by linarith [c2.hMmax_le]) c2.hΔ0_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ (7 * (CpV * Real.sqrt (n : ℝ) / ((rV n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)))) *
              ((2 : ℝ) ^ (15 : ℕ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNp_sharp (by norm_num)) (by positivity)
        _ = 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
              (Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) / (rV n : ℝ) := by ring
        _ = 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
              (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by rw [hLmul]
    rw [div_le_iff₀ htmin_pos]
    have hcoeff : 7 * (2 : ℝ) ^ (15 : ℕ) * CpV ≤ (2 : ℝ) ^ (-60 : ℤ) * ((1 / 48 : ℝ) * CkV) := by
      unfold CpV CkV; norm_num
    calc
      (MmaxV n : ℝ) * (Δ0V n : ℝ)
        ≤ 7 * (2 : ℝ) ^ (15 : ℕ) * CpV * Real.sqrt (n : ℝ) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := hnum_le
      _ ≤ ((2 : ℝ) ^ (-60 : ℤ) * ((1 / 48 : ℝ) * CkV)) * Real.sqrt (n : ℝ) *
            (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
          have hnn : 0 ≤ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ) := by
            positivity
          have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
          simpa [mul_assoc, mul_div_assoc] using hmul
      _ = (2 : ℝ) ^ (-60 : ℤ) *
            ((1 / 48 : ℝ) * CkV * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) / (rV n : ℝ)) := by
          ring
      _ ≤ (2 : ℝ) ^ (-60 : ℤ) * (tminV n : ℝ) :=
          mul_le_mul_of_nonneg_left htmin_sharp (by positivity)
  have hL51_le : ∀ t : ℕ, tminV n ≤ t → t ≤ tmaxV n →
      (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) + (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
      (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) +
      2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) +
      16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 +
      64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ c5V * (t : ℝ) ^ 2 := by
    intro t htlo _
    have ht_ge_tmin : (tminV n : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr htlo
    have ht_ge_x38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (t : ℝ) := le_trans c2.htmin_ge_x38 ht_ge_tmin
    have hMΔ_t : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) := by
      have htmin1 := c2.htmin1
      have h1 : (MmaxV n : ℝ) * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (tminV n : ℝ) :=
        (div_le_iff₀ (by exact_mod_cast (by omega : 0 < tminV n))).mp hMmaxΔ_over_tmin
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) by positivity]
    have hΔ0_ge1 : (1 : ℝ) ≤ (Δ0V n : ℝ) := by exact_mod_cast c2.hΔ0_1
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ht2_nn : 0 ≤ (t : ℝ) ^ 2 := sq_nonneg (t : ℝ)
    have hCbig_nn : (0 : ℝ) ≤ (CbigV : ℝ) := Nat.cast_nonneg _
    have hp1 : (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤ (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 := by
      have hM : (MmaxV n : ℝ) ≤ (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) := by
        have : (MmaxV n : ℝ) ≤ (MmaxV n : ℝ) * (Δ0V n : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hΔ0_ge1
        linarith
      have hCb : (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) ≤ (2 : ℝ) ^ (-49 : ℤ) := by unfold CbigV; norm_num
      calc
        (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ)
          ≤ (CbigV : ℝ) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hCbig_nn) ht_nn
        _ = ((CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hCb ht2_nn
    have hΔ_over_t : (Δ0V n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      calc
        (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 2048) := c2.hΔ0_rpow
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_x38 (by positivity)
    have hK1Δ_over_t : K1V n * (Δ0V n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := by
      calc
        K1V n * (Δ0V n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048) :=
          mul_le_mul c2.hK1_rpow c2.hΔ0_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((5 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := rpow_le_of_le_exp hx1 (by norm_num)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge_x38 (by positivity)
    have hxm14 : (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 : ℝ) ^ (-80 : ℤ) :=
      (rpow_le_of_le_exp hx1 (by norm_num)).trans c1.hsmall_inv
    have hδΔ2 : δV n * (Δ0V n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      unfold δV
      calc
        (n : ℝ) ^ (-(1 : ℝ) / 64) * (Δ0V n : ℝ) ^ 2
          ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) * ((n : ℝ) ^ ((2 : ℝ) / 2048)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hΔ0_rpow 2) (by positivity)
        _ = (n : ℝ) ^ (-(1 : ℝ) / 64 + 4 / 2048) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
    have hδΔ : δV n * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      have hδ0 : 0 ≤ δV n := by unfold δV; positivity
      have hΔle : (Δ0V n : ℝ) ≤ (Δ0V n : ℝ) ^ 2 := by nlinarith [hΔ0_ge1]
      exact (mul_le_mul_of_nonneg_left hΔle hδ0).trans hδΔ2
    have hδ_le : δV n ≤ (2 : ℝ) ^ (-80 : ℤ) := by
      unfold δV
      exact (rpow_le_of_le_exp hx1 (by norm_num)).trans c1.hsmall_inv
    have hK1Δ_Y : K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ) ≤ (2 : ℝ) ^ (-79 : ℤ) := by
      calc
        K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ)
          ≤ ((n : ℝ) ^ ((3 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 2048)) /
              ((n : ℝ) ^ ((1 : ℝ) / 64) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul c2.hK1_rpow c2.hΔ0_rpow (Nat.cast_nonneg _) (by positivity))
              (by positivity) c2.hYmax_ge
        _ = 2 * (n : ℝ) ^ ((5 : ℝ) / 2048 - 1 / 64) := by
            rw [← Real.rpow_add hxpos, div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc,
              ← Real.rpow_sub hxpos]; ring_nf
        _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_left (rpow_le_of_le_exp hx1 (by norm_num)) (by norm_num)
        _ ≤ 2 * (2 : ℝ) ^ (-80 : ℤ) := by linarith [c1.hsmall_inv]
        _ = (2 : ℝ) ^ (-79 : ℤ) := by norm_num
    have hMZY : (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      have hY2 : (YmaxV n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) / 64) := by
        calc
          (YmaxV n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 64)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hYmax_le 2
          _ = (n : ℝ) ^ ((2 : ℝ) / 64) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have ht2 : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (t : ℝ) ^ 2 := by
        calc
          (n : ℝ) ^ ((3 : ℝ) / 4) = ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge_x38 2
      calc
        (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2)
          ≤ (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((2 : ℝ) / 64)) :=
            mul_le_mul c2.hMmax_le_x38
              (mul_le_mul c2.hZmin_rpow hY2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 5 / 2048 + 2 / 64) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hxpos]; exact rpow_le_of_le_exp hx1 (by norm_num)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul c1.hsmall_inv ht2 (by positivity) (by positivity)
    have hK1Δ_t : K1V n * (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      hK1Δ_over_t.trans (mul_le_mul_of_nonneg_right hxm14 ht_nn)
    have hΔ_t : (Δ0V n : ℝ) ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      hΔ_over_t.trans (mul_le_mul_of_nonneg_right hxm14 ht_nn)
    have hK1_le_t : K1V n ≤ (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) :=
      (le_mul_of_one_le_right c2.hK1_nn hΔ0_ge1).trans hK1Δ_t
    have h4a : (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)) ≤
        (CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ))
          = (CasymV : ℝ) * ((MmaxV n : ℝ) * (Δ0V n : ℝ)) * (t : ℝ) := by ring
        _ ≤ (CasymV : ℝ) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMΔ_t (Nat.cast_nonneg _)) ht_nn
        _ = (CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h6 : 64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ) ≤
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        64 * K1V n * (CbigV : ℝ) * (MmaxV n : ℝ) * (t : ℝ)
          = (64 * (KintV : ℝ) * (CbigV : ℝ)) * ((MmaxV n : ℝ) * (Δ0V n : ℝ)) * (t : ℝ) := by
            unfold K1V; ring
        _ ≤ (64 * (KintV : ℝ) * (CbigV : ℝ)) * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMΔ_t (by positivity)) ht_nn
        _ = 64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h4d : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ)) ≤
        4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ))
          = (4 * (CbigV : ℝ)) * (K1V n * (Δ0V n : ℝ) / (YmaxV n : ℝ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (4 * (CbigV : ℝ)) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK1Δ_Y (by positivity)) ht2_nn
    have h3a : 4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2
          = 4 * (δV n * (Δ0V n : ℝ) ^ 2) * (t : ℝ) ^ 2 := by ring
        _ ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδΔ2 (by norm_num)) ht2_nn
    have h3b : 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ) ≤ 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)
          = 4 * (K1V n * (Δ0V n : ℝ)) * (t : ℝ) := by ring
        _ ≤ 4 * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1Δ_t (by norm_num)) ht_nn
        _ = 4 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h4c : δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) ≤
        2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ))
          = (2 * (CbigV : ℝ)) * (δV n * (Δ0V n : ℝ)) * (t : ℝ) ^ 2 := by ring
        _ ≤ (2 * (CbigV : ℝ)) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδΔ (by positivity)) ht2_nn
    have h4e : K1V n * (2 * (CbigV : ℝ) * (t : ℝ)) ≤
        2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        K1V n * (2 * (CbigV : ℝ) * (t : ℝ))
          = (2 * (CbigV : ℝ)) * K1V n * (t : ℝ) := by ring
        _ ≤ (2 * (CbigV : ℝ)) * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1_le_t (by positivity)) ht_nn
        _ = 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have h5 : 16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        16 * δV n * (CbigV : ℝ) ^ 2 * (t : ℝ) ^ 2
          = (16 * (CbigV : ℝ) ^ 2) * δV n * (t : ℝ) ^ 2 := by ring
        _ ≤ (16 * (CbigV : ℝ) ^ 2) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le (by positivity)) ht2_nn
    have hp2 : (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ≤
        (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by
      calc
        (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)
          ≤ (CbigV : ℝ) * ((2 : ℝ) ^ (-80 : ℤ) * (t : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_t hCbig_nn) ht_nn
        _ = (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
    have hnum_sum :
        (2 : ℝ) ^ (-49 : ℤ) + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) ≤ c5V := by
      unfold CbigV CasymV KintV c5V βV; norm_num
    have h3_comb : (CbigV : ℝ) ^ 2 * (4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 +
        4 * K1V n * (Δ0V n : ℝ) * (t : ℝ)) ≤
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by
      have hadd : 4 * δV n * ((Δ0V n : ℝ) * (t : ℝ)) ^ 2 + 4 * K1V n * (Δ0V n : ℝ) * (t : ℝ) ≤
          (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by linarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hadd (sq_nonneg (CbigV : ℝ))
    have h4_in : 4 * (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
          (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ)) ≤
        (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 := by
      have h4ab : 4 * (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
          (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) ≤
          4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 := by
        have hlin : (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) +
            (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) =
            (MmaxV n : ℝ) * ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ)) +
            (MmaxV n : ℝ) * ((ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) := by ring
        have hrhs : 4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 =
            4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 +
              (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2) := by ring
        linarith
      have h4de : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ)) ≤
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) *
            (t : ℝ) ^ 2 := by
        have hlin : K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
            2 * (CbigV : ℝ) * (t : ℝ)) =
            K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ)) +
            K1V n * (2 * (CbigV : ℝ) * (t : ℝ)) := by ring
        have hrhs : (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) +
            2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 =
            4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) * (t : ℝ) ^ 2 +
            2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 := by ring
        rw [hlin, hrhs]
        exact add_le_add h4d h4e
      have hrhs : (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 =
          4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ)) *
            (t : ℝ) ^ 2 := by ring
      rw [hrhs]
      exact add_le_add (add_le_add h4ab h4c) h4de
    have h4_comb : 2 * (CbigV : ℝ) * (4 * (MmaxV n : ℝ) *
          ((CasymV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) + (ZminV n : ℝ) * (YmaxV n : ℝ) ^ 2) +
        δV n * ((Δ0V n : ℝ) * (t : ℝ)) * (2 * (CbigV : ℝ) * (t : ℝ)) +
        K1V n * (4 * (CbigV : ℝ) * (Δ0V n : ℝ) * (t : ℝ) ^ 2 / (YmaxV n : ℝ) +
          2 * (CbigV : ℝ) * (t : ℝ))) ≤
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h4_in (by positivity : 0 ≤ 2 * (CbigV : ℝ))
    have hcomb := mul_le_mul_of_nonneg_right hnum_sum ht2_nn
    have hcomb_eq :
        ((2 : ℝ) ^ (-49 : ℤ) + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ)) * (t : ℝ) ^ 2 =
        (2 : ℝ) ^ (-49 : ℤ) * (t : ℝ) ^ 2 + (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
        (CbigV : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (-80 : ℤ) + 4 * (2 : ℝ) ^ (-80 : ℤ)) * (t : ℝ) ^ 2 +
        2 * (CbigV : ℝ) * (4 * ((CasymV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-80 : ℤ)) +
          2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ) +
          (4 * (CbigV : ℝ) * (2 : ℝ) ^ (-79 : ℤ) + 2 * (CbigV : ℝ) * (2 : ℝ) ^ (-80 : ℤ))) *
          (t : ℝ) ^ 2 +
        16 * (CbigV : ℝ) ^ 2 * (2 : ℝ) ^ (-80 : ℤ) * (t : ℝ) ^ 2 +
        64 * (KintV : ℝ) * (CbigV : ℝ) * (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 2 := by ring
    rw [hcomb_eq] at hcomb
    exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp1 hp2) h3_comb) h4_comb) h5) h6).trans hcomb
  have hL35_le : 2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
      (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ)) ≤ βV * (kV n : ℝ) ^ 2 := by
    have hrk : (rV n : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) := by
      have hk_ge_x12 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (kV n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * CkV := by unfold CkV; norm_num
        have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [c1.hsqrt_xL]; exact le_mul_of_one_le_right (by positivity) c1.hLhalf_ge1
        nlinarith [c1.hk_ge_half]
      calc
        (rV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := c1.hr_le
        _ = (n : ℝ) ^ (-(3 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hxpos]; ring_nf
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) * (kV n : ℝ) :=
            mul_le_mul (rpow_le_of_le_exp hx1 (by norm_num)) hk_ge_x12 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (-80 : ℤ) * (kV n : ℝ) := mul_le_mul_of_nonneg_right c1.hsmall_inv (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have hcoeff : 2 * (6 * (c5V + 11) * (2 : ℝ) ^ (-40 : ℤ) + c5V) ≤ βV := by
      unfold c5V βV; norm_num
    have hc5_11_nn : 0 ≤ 12 * (c5V + 11) := by unfold c5V βV; norm_num
    have hrk_k : (rV n : ℝ) * (kV n : ℝ) ≤ (2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hrk (Nat.cast_nonneg (α := ℝ) (kV n))
      simpa [sq, mul_assoc] using this
    calc
      2 * ((6 * (rV n : ℝ)) * (kV n : ℝ) + c5V * (kV n : ℝ) ^ 2 +
          (c5V + 10) * (6 * (rV n : ℝ)) * (kV n : ℝ))
        = (12 * (c5V + 11)) * ((rV n : ℝ) * (kV n : ℝ)) + 2 * c5V * (kV n : ℝ) ^ 2 := by ring
      _ ≤ (12 * (c5V + 11)) * ((2 : ℝ) ^ (-40 : ℤ) * (kV n : ℝ) ^ 2) +
            2 * c5V * (kV n : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hrk_k hc5_11_nn) le_rfl
      _ = (2 * (6 * (c5V + 11) * (2 : ℝ) ^ (-40 : ℤ) + c5V)) * (kV n : ℝ) ^ 2 := by ring
      _ ≤ βV * (kV n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  exact ⟨hL51_le, hL35_le⟩
private structure SparseAsymHyp (n : ℕ) : Prop where
  hδ0 : 0 < δV n
  hη1 : δV n < 1
  hS_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hS_c1b : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hS_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n))
  hS_c2 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) * pV n ≤ δV n
  hA_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n
  hA_c1b : ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n
  hA_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ))
  hA_c2a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n
  hA_c2b : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤ δV n
  hgeom : (Δ0V n : ℝ) ^ 2 * δV n ≤ 1 / 2
  hηKint : (δV n) ^ KintV ≤ (2 : ℝ) ^ (-80 : ℤ)
  hgeom2 : (δV n) ^ KintV ≤ 1 / 2
private lemma msv_sparse_asym_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n)
    (c2 : CoreBounds2 n) : SparseAsymHyp n := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hδ0 : 0 < δV n := by unfold δV; exact Real.rpow_pos_of_pos hxpos _
  have hη1 : δV n < 1 := by
    unfold δV
    calc
      (n : ℝ) ^ (-(1 : ℝ) / 64) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
      _ < 1 := by norm_num
  have hm_1_128 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) := by
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)) ^ ((1 : ℝ) / (KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hm_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + 3 / 2048) * ((1 : ℝ) / (KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hm_1_256 : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := by
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hm_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((1 : ℝ) / 2 + 3 / 2048) * ((1 : ℝ) / (2 * KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hN_1_128 : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) := by
    calc
      (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ))
        ≤ ((n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048)) ^ ((1 : ℝ) / (KintV : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) c1.hN_le_rpow (by positivity)
      _ = (n : ℝ) ^ (((7 : ℝ) / 8 + 1 / 2048) * ((1 : ℝ) / (KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hmN_1_256 : ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) := by
    have hmN_le : (mV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048) := by
      calc
        (mV n : ℝ) * (NV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) :=
          mul_le_mul c1.hm_le_rpow c1.hN_le_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    calc
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ))
        ≤ ((n : ℝ) ^ ((11 : ℝ) / 8 + 4 / 2048)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hmN_le (by positivity)
      _ = (n : ℝ) ^ (((11 : ℝ) / 8 + 4 / 2048) * ((1 : ℝ) / (2 * KintV : ℝ))) :=
          (Real.rpow_mul hxpos.le _ _).symm
      _ ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by unfold KintV; norm_num)
  have hS_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_128 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hS_c1b : (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (NV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((15 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hN_1_128 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((15 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hsqrt_eN_ge : (n : ℝ) ^ ((7 : ℝ) / 16 - 1 / 4096) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) := by
    have h1 : (n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048) ≤ Real.exp 1 * (NV n : ℝ) :=
      c1.hN_ge_rpow.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
    calc
      (n : ℝ) ^ ((7 : ℝ) / 16 - 1 / 4096) = Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 - 1 / 2048)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) := Real.sqrt_le_sqrt h1
  have h_eN_le : Real.exp 1 * (NV n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) := by
    calc
      Real.exp 1 * (NV n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) :=
        mul_le_mul (le_trans he_lt3.le (le_trans (by norm_num) hb.hC_le)) c1.hN_le_rpow
          (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hsqrt_eN_le : Real.sqrt (Real.exp 1 * (NV n : ℝ)) ≤ (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) := by
    calc
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) ≤ Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048)) :=
        Real.sqrt_le_sqrt h_eN_le
      _ = (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; norm_num
  have hA_base : (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ)) :=
    c2.hMsum_rpow.trans ((rpow_le_of_le_exp hx1 (by norm_num)).trans hsqrt_eN_ge)
  have hS_base :
      (MsumV n : ℝ) ≤ Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) := by
    have hfac : (1 : ℝ) ≤ (Δ0V n : ℝ) * (KintV : ℝ) / δV n := by
      rw [one_le_div hδ0]
      have h1 : (1 : ℝ) ≤ (Δ0V n : ℝ) * (KintV : ℝ) := by
        have hΔ1 : (1 : ℝ) ≤ (Δ0V n : ℝ) := by exact_mod_cast c2.hΔ0_1
        have hK1' : (1 : ℝ) ≤ (KintV : ℝ) := by unfold KintV; norm_num
        nlinarith
      linarith [hη1]
    exact hA_base.trans (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hfac))
  have hS_c2 : (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) * pV n ≤ δV n := by
    have hrad : Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n) ≤
        (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) := by
      have h2 : (Δ0V n : ℝ) * (KintV : ℝ) / δV n ≤ (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) := by
        have hδ_inv : (1 : ℝ) / δV n = (n : ℝ) ^ ((1 : ℝ) / 64) := by
          unfold δV
          rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hxpos.le, one_div, inv_inv]
        calc
          (Δ0V n : ℝ) * (KintV : ℝ) / δV n = ((Δ0V n : ℝ) * (KintV : ℝ)) * (1 / δV n) := by ring
          _ ≤ ((n : ℝ) ^ ((2 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048)) * (n : ℝ) ^ ((1 : ℝ) / 64) := by
            rw [hδ_inv]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul c2.hΔ0_rpow (le_trans (by unfold KintV; norm_num) hb.hC_le)
                (by positivity) (by positivity))
              (by positivity)
          _ = (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; ring_nf
      calc
        Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)
          ≤ (n : ℝ) ^ ((7 : ℝ) / 8 + 2 / 2048) * (n : ℝ) ^ ((1 : ℝ) / 64 + 3 / 2048) :=
            mul_le_mul h_eN_le h2 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hsq : Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n)) ≤
        (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) := by
      calc
        Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / δV n))
          ≤ Real.sqrt ((n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 64 + 5 / 2048)) := Real.sqrt_le_sqrt hrad
        _ = (n : ℝ) ^ (((7 : ℝ) / 8 + 1 / 64 + 5 / 2048) * ((1 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ) * ((Δ0V n : ℝ) * (KintV : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / 64))) *
          pV n
        ≤ (n : ℝ) ^ ((9 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) *
            (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_128 hsq (Real.sqrt_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((9 : ℝ) / 2048 + ((7 : ℝ) / 16 + 1 / 128 + 3 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c1a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (YmaxV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hm_1_256 c2.hYmax_le (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2048 + 1 / 64 + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c1b :
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      ((mV n : ℝ) * (NV n : ℝ)) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * (MsumV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((12 : ℝ) / 2048) * (n : ℝ) ^ ((3 : ℝ) / 8 + 6 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hmN_1_256 c2.hMsum_rpow (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((12 : ℝ) / 2048 + ((3 : ℝ) / 8 + 6 / 2048) + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c2a : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n ≤ δV n := by
    unfold δV
    calc
      (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n
        ≤ (n : ℝ) ^ ((5 : ℝ) / 2048) * (n : ℝ) ^ ((7 : ℝ) / 16 + 1 / 2048) *
            (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul hm_1_256 hsqrt_eN_le (Real.sqrt_nonneg _) (by positivity))
              c2.hYmax_le (Nat.cast_nonneg _) (by positivity))
            c1.hp_le_rpow c1.hp0 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2048 + ((7 : ℝ) / 16 + 1 / 2048) + 1 / 64 + (-(1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 64) := rpow_le_of_le_exp hx1 (by norm_num)
  have hA_c2b : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
      Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤ δV n := by
    have hY1 : (1 : ℝ) ≤ (YmaxV n : ℝ) := by exact_mod_cast c2.hYmax1
    have hle : (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) * Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n ≤
        (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * (YmaxV n : ℝ) * pV n := by
      have hnn : 0 ≤ (mV n : ℝ) ^ ((1 : ℝ) / (2 * KintV : ℝ)) *
          Real.sqrt (Real.exp 1 * (NV n : ℝ)) * pV n := by
        have := c1.hp0; positivity
      nlinarith
    exact hle.trans hA_c2a
  have hgeom : (Δ0V n : ℝ) ^ 2 * δV n ≤ 1 / 2 := by
    unfold δV
    calc
      (Δ0V n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 64)
        ≤ ((n : ℝ) ^ ((2 : ℝ) / 2048)) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hΔ0_rpow 2) (by positivity)
      _ = (n : ℝ) ^ ((4 : ℝ) / 2048 - 1 / 64) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; ring_nf
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
      _ ≤ 1 / 2 := by norm_num
  have hηKint : (δV n) ^ KintV ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    calc
      (δV n) ^ KintV = (n : ℝ) ^ (-(2 : ℝ)) := by
        unfold δV KintV; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2048) := rpow_le_of_le_exp hx1 (by norm_num)
      _ ≤ (2 : ℝ) ^ (-80 : ℤ) := c1.hsmall_inv
  have hgeom2 : (δV n) ^ KintV ≤ 1 / 2 := hηKint.trans (by norm_num)
  exact ⟨hδ0, hη1, hS_c1a, hS_c1b, hS_base, hS_c2, hA_c1a, hA_c1b, hA_base, hA_c2a, hA_c2b,
    hgeom, hηKint, hgeom2⟩
private lemma msv_sec5_prob_lt {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n)
    (c2 : CoreBounds2 n) (sa : SparseAsymHyp n) :
    (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n +
    (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n +
    (∑ h ∈ Finset.Icc 8 (YmaxV n),
      ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)) +
    (∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
      ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
        ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
          (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)) +
    16 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 +
    8 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 < 1 / 4 := by
  have hx1 := c1.hx1
  have hxpos := c1.hxpos
  have hp0 := c1.hp0
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hx_ge_2_80 : (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) := by
    calc
      (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) := hb.hC_le
      _ ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_of_le_exp hx1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hT0 : (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n < 1 / 24 := by
    have hch := choose_le_mul_div_pow (NV n) (MmaxV n) c2.hMmax1
    have hbase : Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ) * pV n ≤ 1 / 2 := by
      have hM1 := c2.hMmax1
      have hMpos : (0 : ℝ) < (MmaxV n : ℝ) := by exact_mod_cast (by omega : 0 < MmaxV n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
      nlinarith [c2.hMmax_ge, he_lt3, c2.hNp_ge1]
    have h4L : 4 * Real.log (n : ℝ) ≤ (MmaxV n : ℝ) := by
      have h1 : 4 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) := by linarith [hb.hlog_le]
      have h2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        calc
          4 * (n : ℝ) ^ ((1 : ℝ) / 2048) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) * (n : ℝ) ^ ((1 : ℝ) / 2048) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb.hC_le) (by positivity)
          _ = (n : ℝ) ^ ((2 : ℝ) / 2048) := by rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := rpow_le_of_le_exp hx1 (by norm_num)
      linarith [c2.hMmax_ge, c2.hNp_ge]
    calc
      (mV n : ℝ) * ((NV n).choose (MmaxV n) : ℝ) * (pV n) ^ MmaxV n
        ≤ (mV n : ℝ) * ((Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ)) ^ MmaxV n * (pV n) ^ MmaxV n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (pow_nonneg c1.hp0 _)) (Nat.cast_nonneg _)
      _ = (mV n : ℝ) * (Real.exp 1 * (NV n : ℝ) / (MmaxV n : ℝ) * pV n) ^ MmaxV n := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ MmaxV n :=
          mul_le_mul c1.hm_le_x (pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase _)
            (by positivity) hxpos.le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_half_le_inv_sq_of_four_log_le hx1 h4L) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT1 : (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n < 1 / 24 := by
    have hch := choose_le_mul_div_pow (mV n) (Δ0V n) c2.hΔ0_1
    have hbase : Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ) * pV n ≤ 1 / 2 := by
      have hΔ1 := c2.hΔ0_1
      have hΔpos : (0 : ℝ) < (Δ0V n : ℝ) := by exact_mod_cast (by omega : 0 < Δ0V n)
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔpos]
      have h1 : Real.exp 1 * ((mV n : ℝ) * pV n) ≤ 3 * (2048 * Real.log (n : ℝ)) :=
        mul_le_mul he_lt3.le c1.hmp_le (by have := c1.hp0; positivity) (by norm_num)
      have h2 : Real.exp 1 * (mV n : ℝ) * pV n = Real.exp 1 * ((mV n : ℝ) * pV n) := by ring
      linarith [c2.hΔ0_ge]
    have h4L : 4 * Real.log (n : ℝ) ≤ (Δ0V n : ℝ) := by linarith [c2.hΔ0_ge]
    calc
      (NV n : ℝ) * ((mV n).choose (Δ0V n) : ℝ) * (pV n) ^ Δ0V n
        ≤ (NV n : ℝ) * ((Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ)) ^ Δ0V n * (pV n) ^ Δ0V n) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (pow_nonneg c1.hp0 _)) (Nat.cast_nonneg _)
      _ = (NV n : ℝ) * (Real.exp 1 * (mV n : ℝ) / (Δ0V n : ℝ) * pV n) ^ Δ0V n := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ Δ0V n :=
          mul_le_mul c1.hN_le_x (pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase _)
            (by positivity) hxpos.le
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_half_le_inv_sq_of_four_log_le hx1 h4L) hxpos.le
      _ = 1 / (n : ℝ) := by field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT2 :
      (∑ h ∈ Finset.Icc 8 (YmaxV n),
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
          ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)) < 1 / 24 := by
    have hbase : (mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8 ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      have hY8 : (YmaxV n : ℝ) ^ 8 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
        calc
          (YmaxV n : ℝ) ^ 8 ≤ ((n : ℝ) ^ ((1 : ℝ) / 64)) ^ 8 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) c2.hYmax_le 8
          _ = (n : ℝ) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hp8 : (pV n) ^ 8 ≤ (n : ℝ) ^ (-(4 : ℝ)) := by
        calc
          (pV n) ^ 8 ≤ ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 8 := pow_le_pow_left₀ c1.hp0 c1.hp_le_rpow 8
          _ = (n : ℝ) ^ (-(4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      calc
        (mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048) * (n : ℝ) ^ ((7 : ℝ) / 8 + 1 / 2048) *
              (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(4 : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul c1.hm_le_rpow c1.hN_le_rpow (Nat.cast_nonneg _) (by positivity))
                hY8 (by positivity) (by positivity))
              hp8 (by have := c1.hp0; positivity) (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2 + 3 / 2048 + ((7 : ℝ) / 8 + 1 / 2048) + 1 / 8 + (-(4 : ℝ))) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := rpow_le_of_le_exp hx1 (by norm_num)
    have hterm : ∀ h ∈ Finset.Icc 8 (YmaxV n),
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
          ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
      intro h hh
      have hhY : h ≤ YmaxV n := (Finset.mem_Icc.mp hh).2
      have hm12 := c1.hm12
      have hm1_r : (1 : ℝ) ≤ (mV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ mV n)
      have h1 : ((mV n).choose h : ℝ) ≤ (mV n : ℝ) ^ (h + 1) :=
        (choose_le_pow_nat_real (mV n) h).trans (pow_le_pow_right₀ hm1_r (Nat.le_succ h))
      have h2 : ((NV n).choose (h + 1) : ℝ) ≤ (NV n : ℝ) ^ (h + 1) :=
        choose_le_pow_nat_real (NV n) (h + 1)
      have h3 : (h.choose 8 : ℝ) ≤ (YmaxV n : ℝ) ^ 8 :=
        (choose_le_pow_nat_real h 8).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hhY) 8)
      calc
        ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) * ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)
          ≤ (mV n : ℝ) ^ (h + 1) * (NV n : ℝ) ^ (h + 1) * ((YmaxV n : ℝ) ^ 8 * (pV n) ^ 8) ^ (h + 1) :=
            mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity))
              (pow_le_pow_left₀ (by have := c1.hp0; positivity)
                (mul_le_mul_of_nonneg_right h3 (pow_nonneg c1.hp0 _)) (h + 1))
              (by have := c1.hp0; positivity) (by positivity)
        _ = ((mV n : ℝ) * (NV n : ℝ) * (YmaxV n : ℝ) ^ 8 * (pV n) ^ 8) ^ (h + 1) := by
            simp only [mul_pow]; ring
        _ ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ (h + 1) :=
            pow_le_pow_left₀ (by have := c1.hp0; positivity) hbase (h + 1)
        _ ≤ ((n : ℝ) ^ (-(2 : ℝ))) ^ 1 :=
            pow_le_pow_of_le_one (by positivity)
              ((rpow_le_of_le_exp hx1 (by norm_num : -(2 : ℝ) ≤ 0)).trans (by simp)) (by omega)
        _ = (n : ℝ) ^ (-(2 : ℝ)) := pow_one _
    have hcard : ((Finset.Icc 8 (YmaxV n)).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc 8 (YmaxV n)).card ≤ YmaxV n := by simp
      exact (Nat.cast_le.mpr hnat).trans
        (c2.hYmax_le.trans
          ((rpow_le_of_le_exp hx1 (by norm_num : (1 : ℝ) / 64 ≤ 1)).trans (by rw [Real.rpow_one])))
    calc
      ∑ h ∈ Finset.Icc 8 (YmaxV n),
          ((mV n).choose h : ℝ) * ((NV n).choose (h + 1) : ℝ) *
            ((h.choose 8 : ℝ) * (pV n) ^ 8) ^ (h + 1)
        ≤ ∑ _h ∈ Finset.Icc 8 (YmaxV n), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 8 (YmaxV n)).card : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
          field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT3 :
      (∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)) < 1 / 24 := by
    have hbase_t : ∀ t ∈ Finset.Icc (tminV n) (tmaxV n),
        2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := by
      intro t ht
      have htle : (t : ℝ) ≤ (tmaxV n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2
      have hc : 2 * Real.exp 1 / (CbigV : ℝ) ≤ 1 := by
        have : (CbigV : ℝ) = 1024 := by unfold CbigV; norm_num
        rw [this]; linarith [he_lt3]
      calc
        2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ))
          = (2 * Real.exp 1 / (CbigV : ℝ)) * ((t : ℝ) * pV n) := by ring
        _ ≤ 1 * ((tmaxV n : ℝ) * pV n) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_right htle c1.hp0)
              (by have := c1.hp0; positivity) (by norm_num)
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [one_mul]; exact mul_le_mul c2.htmax_le_rpow c1.hp_le_rpow c1.hp0 (by positivity)
        _ = (n : ℝ) ^ ((3 : ℝ) / 8 + 3 / 2048 + (-(1 : ℝ) / 2)) := (Real.rpow_add hxpos _ _).symm
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := rpow_le_of_le_exp hx1 (by norm_num)
    have hterm_t : ∀ t ∈ Finset.Icc (tminV n) (tmaxV n),
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
        (n : ℝ) ^ (-(2 : ℝ)) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans c2.htmin1 (Finset.mem_Icc.mp ht).1
      have htle_x : (t : ℝ) ≤ (n : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2).trans
          (c2.htmax_le_rpow.trans
            ((rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 8 + 3 / 2048 ≤ 1)).trans
              (by rw [Real.rpow_one])))
      have hm12 := c1.hm12
      have hm1_r : (1 : ℝ) ≤ (mV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ mV n)
      have hinner : ∀ d ∈ Finset.Icc 1 t,
          ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
            (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
          (n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
        intro d hd
        have hdt : d ≤ t := (Finset.mem_Icc.mp hd).2
        have h1 : ((mV n).choose d : ℝ) ≤ (n : ℝ) ^ t :=
          (choose_le_pow_nat_real (mV n) d).trans
            ((pow_le_pow_right₀ hm1_r hdt).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hm_le_x t))
        have h2 : ((CbigV * t).choose d : ℝ) ≤ (2 : ℝ) ^ (CbigV * t) :=
          choose_le_two_pow_real (CbigV * t) d
        have h3 : (2 : ℝ) ^ (CbigV * t) * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t) ≤
            ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
          rw [← mul_pow]
          calc
            (2 * (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ))) ^ (CbigV * t)
              ≤ ((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ (CbigV * t) :=
                pow_le_pow_left₀ (by have := c1.hp0; positivity) (hbase_t t ht) (CbigV * t)
            _ = (((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ CbigV) ^ t := pow_mul _ CbigV t
            _ = ((n : ℝ) ^ (-(64 : ℝ))) ^ t := by
                congr 1; unfold CbigV; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
        rw [mul_assoc]
        exact mul_le_mul h1
          ((mul_le_mul_of_nonneg_right h2 (by have := c1.hp0; positivity)).trans h3)
          (by have := c1.hp0; positivity) (by positivity)
      have hNch : ((NV n).choose t : ℝ) ≤ (n : ℝ) ^ t :=
        (choose_le_pow_nat_real (NV n) t).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) c1.hN_le_x t)
      have hcard_d : ((Finset.Icc 1 t).card : ℝ) ≤ (n : ℝ) := by
        have hnat : (Finset.Icc 1 t).card = t := by simp
        rw [hnat]; exact htle_x
      calc
        ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
            ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)
          ≤ (n : ℝ) ^ t * ∑ _d ∈ Finset.Icc 1 t, ((n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t) :=
            mul_le_mul hNch (Finset.sum_le_sum hinner)
              (Finset.sum_nonneg fun _ _ => by have := c1.hp0; positivity) (by positivity)
        _ = ((Finset.Icc 1 t).card : ℝ) * ((n : ℝ) ^ t * (n : ℝ) ^ t * ((n : ℝ) ^ (-(64 : ℝ))) ^ t) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ = ((Finset.Icc 1 t).card : ℝ) * ((n : ℝ) ^ (-(62 : ℝ))) ^ t := by
            congr 1
            rw [← mul_pow, ← mul_pow]
            congr 1
            calc
              (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(64 : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(64 : ℝ)) := by
                  rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(62 : ℝ)) := by
                  rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
        _ ≤ (n : ℝ) * ((n : ℝ) ^ (-(62 : ℝ))) ^ 1 :=
            mul_le_mul hcard_d
              (pow_le_pow_of_le_one (by positivity)
                ((rpow_le_of_le_exp hx1 (by norm_num : -(62 : ℝ) ≤ 0)).trans (by simp)) ht1)
              (by positivity) hxpos.le
        _ = (n : ℝ) ^ (-(61 : ℝ)) := by
            rw [pow_one]
            calc
              (n : ℝ) * (n : ℝ) ^ (-(62 : ℝ)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(62 : ℝ)) := by
                rw [Real.rpow_one]
              _ = (n : ℝ) ^ (-(61 : ℝ)) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := rpow_le_of_le_exp hx1 (by norm_num)
    have hcard_t : ((Finset.Icc (tminV n) (tmaxV n)).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc (tminV n) (tmaxV n)).card ≤ tmaxV n := by
        have := c2.htmin1; simp; omega
      exact (Nat.cast_le.mpr hnat).trans
        (c2.htmax_le_rpow.trans
          ((rpow_le_of_le_exp hx1 (by norm_num : (3 : ℝ) / 8 + 3 / 2048 ≤ 1)).trans
            (by rw [Real.rpow_one])))
    calc
      ∑ t ∈ Finset.Icc (tminV n) (tmaxV n),
          ((NV n).choose t : ℝ) * ∑ d ∈ Finset.Icc 1 t,
            ((mV n).choose d : ℝ) * ((CbigV * t).choose d : ℝ) *
              (Real.exp 1 * (t : ℝ) * pV n / (CbigV : ℝ)) ^ (CbigV * t)
        ≤ ∑ _t ∈ Finset.Icc (tminV n) (tmaxV n), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm_t
      _ = ((Finset.Icc (tminV n) (tmaxV n)).card : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hcard_t (by positivity)
      _ = 1 / (n : ℝ) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast]
          field_simp [hxpos.ne']
      _ < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hT45 :
      16 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 +
      8 * (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 < 1 / 12 := by
    have h1 : (Δ0V n : ℝ) ^ 2 * δV n * ((δV n) ^ KintV) ^ 2 ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-80 : ℤ)) ^ 2 :=
      mul_le_mul sa.hgeom (pow_le_pow_left₀ (pow_nonneg sa.hδ0.le _) sa.hηKint 2)
        (by positivity) (by norm_num)
    have h2 : 24 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-80 : ℤ)) ^ 2) < 1 / 12 := by norm_num
    linarith
  linarith
private lemma msv_ind_bounds {n : ℕ} (hb : AsympBase n) (c1 : CoreBounds1 n) :
    3 * (1 - pV n / 3) ^ kV n ≤ qV ∧
    4 * qV ≤ Real.exp (-2) ∧
    2 * (n.choose (kV n) : ℝ) *
      (Real.exp (-(mV n : ℝ)) +
        12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 2 := by
  have hxpos := c1.hxpos
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hmiss : 3 * (1 - pV n / 3) ^ kV n ≤ qV := by
    have h1 : (1 - pV n / 3) ^ kV n ≤ Real.exp (-(pV n * (kV n : ℝ) / 3)) := by
      calc
        (1 - pV n / 3) ^ kV n ≤ (Real.exp (-(pV n / 3))) ^ kV n :=
          pow_le_pow_left₀ (by linarith [c1.hp1]) (one_sub_le_exp_neg (pV n / 3)) (kV n)
        _ = Real.exp (-(pV n * (kV n : ℝ) / 3)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-(pV n * (kV n : ℝ) / 3)) ≤ Real.exp (-10) :=
      Real.exp_le_exp.mpr (by linarith [c1.hpk_ge])
    have h3 : 3 * Real.exp (-10) ≤ Real.exp (-2) / 4 := by
      have he8 : (12 : ℝ) ≤ Real.exp 8 := by
        calc
          (12 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he_gt2.le 8
          _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      have hmul : Real.exp (-10) * Real.exp 8 = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      have hexp_pos : 0 < Real.exp (-10) := Real.exp_pos _
      nlinarith
    unfold qV
    linarith
  have hq_exp : 4 * qV ≤ Real.exp (-2) := by unfold qV; linarith
  have hInd_lt :
      2 * (n.choose (kV n) : ℝ) *
        (Real.exp (-(mV n : ℝ)) +
          12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 2 := by
    have hnk : (n.choose (kV n) : ℝ) ≤ Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) := by
      calc
        (n.choose (kV n) : ℝ) ≤ (n : ℝ) ^ kV n := choose_le_pow_nat_real n (kV n)
        _ = Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hxpos, Real.rpow_natCast]
    have hk2 := c1.hk2
    have hkL : (2 : ℝ) ^ (80 : ℕ) ≤ (kV n : ℝ) * Real.log (n : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (kV n : ℝ) := by exact_mod_cast (by omega : 1 ≤ kV n)
      nlinarith [hb.hlog_ge]
    have hpart1 : 2 * (n.choose (kV n) : ℝ) * Real.exp (-(mV n : ℝ)) < 1 / 4 := by
      calc
        2 * (n.choose (kV n) : ℝ) * Real.exp (-(mV n : ℝ))
          ≤ 2 * Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) * Real.exp (-(mV n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk (by norm_num)) (Real.exp_pos _).le
        _ = 2 * Real.exp ((kV n : ℝ) * Real.log (n : ℝ) - (mV n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ 2 * Real.exp (-3) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [c1.hm_ge_32kL])) (by norm_num)
        _ < 1 / 4 := by
            have he3 : (8 : ℝ) < Real.exp 3 := by
              calc
                (8 : ℝ) = 2 ^ 3 := by norm_num
                _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [Real.exp_neg]
            have : (Real.exp 3)⁻¹ < 1 / 8 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) he3
            linarith
    have hpart2 :
        2 * (n.choose (kV n) : ℝ) *
          (12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)) < 1 / 4 := by
      have hm24 := c1.hm24
      have hm12_ge : (mV n : ℝ) / 24 ≤ ((mV n / 12 : ℕ) : ℝ) := by
        have hnat : mV n ≤ 24 * (mV n / 12) := by omega
        have hr' : (mV n : ℝ) ≤ 24 * ((mV n / 12 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hm12_pos : (0 : ℝ) < ((mV n / 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mV n / 12)
      have hm_div : (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) ≤ 24 :=
        (div_le_iff₀ hm12_pos).mpr (by linarith)
      have hbase_nn : 0 ≤ Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) :=
        mul_nonneg
          (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (by unfold βV; norm_num)
      have hbase_le :
          Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) ≤ Real.exp (-3) := by
        have h1 : Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV) ≤ 3 * 24 * (6 * βV) := by
          have : Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) =
              Real.exp 1 * ((mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ)) := by ring
          rw [this]
          have h2 : Real.exp 1 * ((mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ)) ≤ 3 * 24 :=
            mul_le_mul he_lt3.le hm_div (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (by norm_num)
          have hβ0 : 0 ≤ 6 * βV := by unfold βV; norm_num
          nlinarith
        have h3 : 3 * 24 * (6 * βV) ≤ Real.exp (-3) := by
          have he3 : Real.exp 3 ≤ 27 := by
            calc
              Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he_lt3.le 3
              _ = 27 := by norm_num
          rw [Real.exp_neg]
          have hinv : (27 : ℝ)⁻¹ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) he3
          have hnum : 3 * 24 * (6 * βV) ≤ (27 : ℝ)⁻¹ := by unfold βV; norm_num
          linarith
        linarith
      have hpow_le : (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12) ≤
          Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ))) := by
        calc
          (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12)
            ≤ (Real.exp (-3)) ^ (mV n / 12) :=
              pow_le_pow_left₀ hbase_nn hbase_le (mV n / 12)
          _ = Real.exp (-(3 * ((mV n / 12 : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith [hm12_ge, c1.hm_ge_32kL])
      calc
        2 * (n.choose (kV n) : ℝ) *
            (12 * (Real.exp 1 * (mV n : ℝ) / ((mV n / 12 : ℕ) : ℝ) * (6 * βV)) ^ (mV n / 12))
          ≤ 24 * (Real.exp ((kV n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(4 * (kV n : ℝ) * Real.log (n : ℝ)))) := by
            have hmul := mul_le_mul hnk hpow_le (pow_nonneg hbase_nn _) (Real.exp_pos _).le
            linarith
        _ = 24 * Real.exp (-(3 * (kV n : ℝ) * Real.log (n : ℝ))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ 24 * Real.exp (-7) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ < 1 / 4 := by
            have he7 : (128 : ℝ) < Real.exp 7 := by
              calc
                (128 : ℝ) = 2 ^ 7 := by norm_num
                _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
                _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
            rw [Real.exp_neg]
            have : (Real.exp 7)⁻¹ < 1 / 128 := by
              rw [one_div]; exact inv_strictAnti₀ (by norm_num) he7
            linarith
    linarith
  exact ⟨hmiss, hq_exp, hInd_lt⟩
theorem erdos_620_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
        ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 →
          (S.card : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
  refine ⟨4 * CkV, by unfold CkV; positivity, ?_⟩
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (80 : ℕ) ≤ Real.log (n : ℝ) :=
    ev_const_le_log ((2 : ℝ) ^ (80 : ℕ))
  have hev3 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
    ev_log_le_rpow (by norm_num)
  have hev4 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (80 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2048) :=
    ev_const_le_rpow ((2 : ℝ) ^ (80 : ℕ)) (by norm_num)
  filter_upwards [hev1, hev2, hev3, hev4] with n hn2 hlog_ge hlog_le hC_le
  have hb : AsympBase n := ⟨hn2, hlog_ge, hlog_le, hC_le⟩
  have c1 := msv_core_bounds_1 hb
  have c2 := msv_core_bounds_2 hb c1
  have ⟨hn_map, hbucket, hproj⟩ := msv_good_maps_bounds hb c1
  have ⟨hL51_le, hL35_le⟩ := msv_lemma51_35_bounds c1 c2
  have sa := msv_sparse_asym_bounds hb c1 c2
  have hSec5_lt := msv_sec5_prob_lt hb c1 c2 sa
  have ⟨hmiss, hq_exp, hInd_lt⟩ := msv_ind_bounds hb c1
  have hq0 : 0 ≤ qV := by unfold qV; positivity
  have hq1 : qV ≤ 1 := by
    unfold qV
    have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  obtain ⟨G, hK4, hTri⟩ := exists_msvGraph_small_triFree
    c1.hr1 c1.hN1 c1.hk2 c1.hkN c1.hm12 c2.htmin1 c2.hMmax1 c2.hΔ0_1
    (by unfold CbigV; norm_num) c2.hYmax1 (by unfold KintV; norm_num)
    c1.hp0 c1.hp1 hq0 hq1 (by unfold βV; positivity) (by unfold c5V βV; positivity)
    sa.hδ0 c2.hK1_nn sa.hδ0 sa.hη1
    hn_map hbucket hproj
    c2.htmin_cond c2.htmax_cond le_rfl hL51_le hL35_le
    le_rfl sa.hS_c1a sa.hS_c1b sa.hS_base sa.hS_c2
    (by unfold ZminV; omega) (by unfold ZminV; omega)
    (by unfold CasymV; omega)
    sa.hA_c1a sa.hA_c1b sa.hA_base sa.hA_c2a sa.hA_c2b sa.hgeom sa.hgeom2 hSec5_lt
    hmiss hq_exp hInd_lt
  refine ⟨G, hK4, fun S hScf => ?_⟩
  have hSlt : S.card < 4 * kV n := hTri S hScf
  have hS_le : (S.card : ℝ) ≤ 4 * (kV n : ℝ) := by
    have : S.card ≤ 4 * kV n := Nat.le_of_lt hSlt
    exact_mod_cast this
  nlinarith [c1.hk_le]
end Erdos620.Upper

theorem OMA.solution : OMA.R_erdos_620_R1.H2 := by
  obtain ⟨C, hC, h⟩ := Erdos620.Upper.erdos_620_upper
  obtain ⟨N₀, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨C, hC, N₀, fun n hn => ?_⟩
  obtain ⟨G, hG, hS⟩ := hN n hn
  exact ⟨G, hG, fun s hs => hS s fun t ht hc => hs t (Finset.coe_subset.mp ht) hc⟩

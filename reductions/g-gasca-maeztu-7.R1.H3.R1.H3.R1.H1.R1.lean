import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1
import Mathlib

/-!
# Four lines in a GC₇ set without three disjoint seven-node traces

A trace is the set of nodes on a line. If four traces cover at least 26
nodes, two of them must be disjoint sevens. Otherwise, splitting the four
into pairs would give two disjoint unions of size 13, each containing a
seven, again giving disjoint sevens.

First ask whether a seven can have two distinct disjoint partners. If
partners are unique, any further seven has to meet both members of the
first pair. It can add at most five nodes. This forces the two remaining
traces to be sixes, disjoint from the pair and from each other.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- A seven-node trace has at most one disjoint seven-node partner. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    ∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → b = c

/-- With unique partners, exclude four disjoint traces of sizes 7, 7, 6, 6. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → b = c) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d → False

/-- If every pair covers at most thirteen, four cover at most twenty-five. -/
theorem four {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (size : D.card = 4) (cap : ∀ i ∈ D, i.card ≤ 7)
    (pair : ∀ i ∈ D, ∀ j ∈ D, (i ∪ j).card ≤ 13) : (D.biUnion id).card ≤ 25 := by
  have pick : ∀ a ∈ D, ∀ b ∈ D, (a ∪ b).card = 13 →
      ∃ r ∈ D, r ⊆ a ∪ b ∧ r.card = 7 := by
    intro a ha b hb h
    by_cases e : a.card = 7
    · exact ⟨a, ha, subset_union_left, e⟩
    exact ⟨b, hb, subset_union_right, by
      have := card_union_le a b
      have := cap a ha
      have := cap b hb
      omega⟩
  obtain ⟨i,j,k,l,_,_,_,_,_,_,e⟩ := card_eq_four.mp size
  have hi : i ∈ D := by simp [e]
  have hj : j ∈ D := by simp [e]
  have hk : k ∈ D := by simp [e]
  have hl : l ∈ D := by simp [e]
  have decomp : D.biUnion id = i ∪ j ∪ (k ∪ l) := by
    rw [e]
    simp [union_assoc]
  rw [decomp]
  by_contra! big
  have eq := card_union_add_card_inter (i ∪ j) (k ∪ l)
  have h := pair i hi j hj
  have g := pair k hk l hl
  obtain ⟨r, mr, hr, er⟩ := pick i hi j hj (by omega)
  obtain ⟨s, ms, hs, es⟩ := pick k hk l hl (by omega)
  have sub : r ∩ s ⊆ (i ∪ j) ∩ (k ∪ l) := inter_subset_inter hr hs
  have := card_le_card sub
  have := card_union_add_card_inter r s
  have := pair r mr s ms
  omega

/-- A trace adding at least six nodes to a disjoint pair must be a disjoint six. -/
theorem fresh {α : Type} [DecidableEq α] {a b c : Finset α}
    (ab : Disjoint a b) (cap : c.card ≤ 7)
    (left : c.card = 7 → Disjoint a c → b = c)
    (right : c.card = 7 → Disjoint b c → a = c)
    (h : 6 ≤ (c \ (a ∪ b)).card) : c.card = 6 ∧ Disjoint (a ∪ b) c := by
  have eq := card_sdiff_add_card_inter c (a ∪ b)
  have le : c.card ≤ 6 := by
    by_contra! large
    have seven : c.card = 7 := by omega
    have na : ¬ Disjoint a c := by
      intro d
      have sub : c ⊆ a ∪ b := by rw [← left seven d]; exact subset_union_right
      rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at h
      omega
    have nb : ¬ Disjoint b c := by
      intro d
      have sub : c ⊆ a ∪ b := by rw [← right seven d]; exact subset_union_left
      rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at h
      omega
    rw [inter_comm c, union_inter_distrib_right,
      card_union_of_disjoint (ab.mono inter_subset_left inter_subset_left)] at eq
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero] at na nb
    omega
  refine ⟨by omega, ?_⟩
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero, inter_comm]
  omega

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.H1 := by
  intro unique exclude X gc cap flat line D traces size
  have bound : ∀ l ∈ D, l.card ≤ 7 := by
    intro l hl
    obtain ⟨u,hu,rfl⟩ := traces l hl
    exact cap _ _ _ hu
  by_contra! big
  have exactSize : D.card = 4 := by
    have := card_biUnion_le_card_mul D id 7 bound
    omega
  by_cases pair : ∀ i ∈ D, ∀ j ∈ D, (i ∪ j).card ≤ 13
  · exact big.not_ge (four D exactSize bound pair)
  push Not at pair
  obtain ⟨a,ma,b,mb,pair⟩ := pair
  have ca := bound a ma
  have cb := bound b mb
  have eq := card_union_add_card_inter a b
  have ea : a.card = 7 := by omega
  have eb : b.card = 7 := by omega
  have ab : Disjoint a b := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  have ne : b ≠ a := by
    intro e
    rw [e, union_idempotent] at pair
    omega
  have mb' : b ∈ D.erase a := mem_erase.mpr ⟨ne,mb⟩
  have two : ((D.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem mb', card_erase_of_mem ma, exactSize]
  obtain ⟨c,d,_,rest⟩ := card_eq_two.mp two
  have mc : c ∈ D := mem_of_mem_erase (mem_of_mem_erase (by rw [rest]; simp :
    c ∈ (D.erase a).erase b))
  have md : d ∈ D := mem_of_mem_erase (mem_of_mem_erase (by rw [rest]; simp :
    d ∈ (D.erase a).erase b))
  have cover : D.biUnion id = (a ∪ b) ∪ (c ∪ d) := by
    have decomp : D = insert a (insert b ({c,d} : Finset (Finset (ℝ × ℝ)))) := by
      rw [← rest, insert_erase mb', insert_erase ma]
    rw [decomp]
    simp [union_assoc]
  let U := a ∪ b
  have room : 12 ≤ (c \ U ∪ d \ U).card := by
    rw [cover] at big
    have le := card_union_le U ((c ∪ d) \ U)
    rw [union_sdiff_self_eq_union, union_sdiff_distrib] at le
    unfold U at *
    omega
  have partner := unique X gc cap flat
  have enough : ∀ l ∈ D, 6 ≤ (l \ U).card → l.card = 6 ∧ Disjoint U l := by
    intro l ml h
    exact fresh ab (bound l ml)
      (fun e => partner a b l (traces a ma) (traces b mb) (traces l ml) ea eb e ab)
      (fun e => partner b a l (traces b mb) (traces a ma) (traces l ml) eb ea e ab.symm) h
  have atMost : ∀ l ∈ D, (l \ U).card ≤ 6 := by
    intro l ml
    by_contra! h
    have := (enough l ml (by omega)).1
    have := card_le_card (show l \ U ⊆ l from sdiff_subset)
    omega
  have uc := atMost c mc
  have ud := atMost d md
  have sum := card_union_le (c \ U) (d \ U)
  obtain ⟨ec, ac⟩ := enough c mc (by omega)
  obtain ⟨ed, ad⟩ := enough d md (by omega)
  have cd : Disjoint c d := by
    have le := card_le_card (show c \ U ∪ d \ U ⊆ c ∪ d from
      union_subset_union sdiff_subset sdiff_subset)
    have := card_union_add_card_inter c d
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  exact exclude X gc cap flat partner a b c d (traces a ma) (traces b mb)
    (traces c mc) (traces d md) ea eb ec ed ab (disjoint_union_right.mpr ⟨ac,ad⟩) cd

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1

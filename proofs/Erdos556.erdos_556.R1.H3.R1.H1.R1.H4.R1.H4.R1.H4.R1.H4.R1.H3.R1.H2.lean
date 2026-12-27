import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` (`Top1PeelAndKonig`)

Self-contained kernel-verified Lean 4 proofs of:
1. `Top1CoreNonStrict` (`F1-Exact`): non-strict Top-1 core (`phi1 <= D * e`) yielding a
   2-connected bipartite core `K` (`|K| >= 3`) with strict minimum degree `u_min < D * deg_K(v)`.
2. `ExactFloorPeeling` (`F14-Exact`): integer-floor peeling preserving `T0 <= e + w + p * peeled`.
3. `BipKonig`: bipartite Konig Matching / Vertex-Cover Theorem via Mathlib Hall's Marriage Theorem.
4. `BipDegPeel`: iterative degree peeling for Case-I layers.
-/

namespace Erdos556EvenH4R1H3R1H2

open SimpleGraph Finset
open scoped Classical

private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

/- ### Part 1: Basic `bipEdgesIn` and `phi1` Helpers -/

private lemma bipEdgesIn_erase {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin a ⊕ Fin b)) (v : Fin a ⊕ Fin b) (hv : v ∈ S) :
    bipEdgesIn G S = bipEdgesIn G (S.erase v) + (S.filter (G.Adj v)).card := by
  unfold bipEdgesIn
  let E := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E0 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S.erase v ∧ Sum.inr p.2 ∈ S.erase v ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
    (Sum.inl p.1 = v ∨ Sum.inr p.2 = v) ∧
      Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hpart : E = E0 ∪ E1 := by
    ext p
    simp only [E, E0, E1, mem_union, mem_filter, mem_univ, true_and, mem_erase]
    tauto
  have hdisj : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro p h0 h1
    simp only [E0, E1, mem_filter, mem_univ, true_and, mem_erase] at h0 h1
    rcases h1.1 with rfl | rfl
    · exact h0.1.1 rfl
    · exact h0.2.1.1 rfl
  have hcardE : E.card = E0.card + E1.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  suffices hE1 : E1.card = (S.filter (G.Adj v)).card by
    change E.card = E0.card + (S.filter (G.Adj v)).card
    omega
  cases v with
  | inl x =>
    refine Finset.card_bij (fun p _ => Sum.inr p.2) ?_ ?_ ?_
    · intro p hp
      simp only [E1, mem_filter, mem_univ, true_and] at hp
      rcases hp.1 with hx | hno
      · cases hx
        exact mem_filter.mpr ⟨hp.2.2.1, hp.2.2.2⟩
      · cases hno
    · intro p1 hp1 p2 hp2 heq
      simp only [E1, mem_filter, mem_univ, true_and] at hp1 hp2
      rcases hp1.1 with hx1 | hno1
      · rcases hp2.1 with hx2 | hno2
        · exact Prod.ext (Sum.inl.inj (hx1.trans hx2.symm)) (Sum.inr.inj heq)
        · cases hno2
      · cases hno1
    · intro w hw
      rw [mem_filter] at hw
      cases w with
      | inl x' =>
        rcases hbip _ _ hw.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
      | inr y =>
        refine ⟨(x, y), ?_, rfl⟩
        simp only [E1, mem_filter, mem_univ, true_and]
        exact ⟨Or.inl trivial, hv, hw.1, hw.2⟩
  | inr y =>
    refine Finset.card_bij (fun p _ => Sum.inl p.1) ?_ ?_ ?_
    · intro p hp
      simp only [E1, mem_filter, mem_univ, true_and] at hp
      rcases hp.1 with hno | hy
      · cases hno
      · cases hy
        exact mem_filter.mpr ⟨hp.2.1, hp.2.2.2.symm⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [E1, mem_filter, mem_univ, true_and] at hp1 hp2
      rcases hp1.1 with hno1 | hy1
      · cases hno1
      · rcases hp2.1 with hno2 | hy2
        · cases hno2
        · exact Prod.ext (Sum.inl.inj heq) (Sum.inr.inj (hy1.trans hy2.symm))
    · intro w hw
      rw [mem_filter] at hw
      cases w with
      | inr y' =>
        rcases hbip _ _ hw.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
      | inl x =>
        refine ⟨(x, y), ?_, rfl⟩
        simp only [E1, mem_filter, mem_univ, true_and]
        exact ⟨Or.inr trivial, hw.1, hv, hw.2.symm⟩

private lemma bipEdgesIn_le_one_of_card_two {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) (hS : S.card = 2) :
    bipEdgesIn G S ≤ 1 := by
  rcases Finset.card_eq_two.mp hS with ⟨u, v, huv, rfl⟩
  unfold bipEdgesIn
  cases u with
  | inl x1 =>
    cases v with
    | inl x2 =>
      have : (Finset.univ.filter fun p : Fin a × Fin b =>
          Sum.inl p.1 ∈ ({Sum.inl x1, Sum.inl x2} : Finset (Fin a ⊕ Fin b)) ∧
          Sum.inr p.2 ∈ ({Sum.inl x1, Sum.inl x2} : Finset (Fin a ⊕ Fin b)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)) = ∅ := by
        ext p; simp
      rw [this]; simp
    | inr y2 =>
      have hsub : (Finset.univ.filter fun p : Fin a × Fin b =>
          Sum.inl p.1 ∈ ({Sum.inl x1, Sum.inr y2} : Finset (Fin a ⊕ Fin b)) ∧
          Sum.inr p.2 ∈ ({Sum.inl x1, Sum.inr y2} : Finset (Fin a ⊕ Fin b)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ {(x1, y2)} := by
        intro p hp
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hp
        rw [mem_singleton]; exact Prod.ext hp.1 hp.2.1
      exact (Finset.card_le_card hsub).trans (by simp)
  | inr y1 =>
    cases v with
    | inl x2 =>
      have hsub : (Finset.univ.filter fun p : Fin a × Fin b =>
          Sum.inl p.1 ∈ ({Sum.inr y1, Sum.inl x2} : Finset (Fin a ⊕ Fin b)) ∧
          Sum.inr p.2 ∈ ({Sum.inr y1, Sum.inl x2} : Finset (Fin a ⊕ Fin b)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ {(x2, y1)} := by
        intro p hp
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hp
        rw [mem_singleton]; exact Prod.ext hp.1 hp.2.1
      exact (Finset.card_le_card hsub).trans (by simp)
    | inr y2 =>
      have : (Finset.univ.filter fun p : Fin a × Fin b =>
          Sum.inl p.1 ∈ ({Sum.inr y1, Sum.inr y2} : Finset (Fin a ⊕ Fin b)) ∧
          Sum.inr p.2 ∈ ({Sum.inr y1, Sum.inr y2} : Finset (Fin a ⊕ Fin b)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)) = ∅ := by
        ext p; simp
      rw [this]; simp

private lemma bipEdgesIn_union_no_cross {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (K1 K2 : Finset (Fin a ⊕ Fin b))
    (hinter : ∀ x ∈ K1, ∀ y ∈ K2, G.Adj x y → x ∈ K1 ∩ K2 ∨ y ∈ K1 ∩ K2)
    (hno_in_inter : ∀ x ∈ K1 ∩ K2, ∀ y ∈ K1 ∩ K2, ¬ G.Adj x y) :
    bipEdgesIn G (K1 ∪ K2) = bipEdgesIn G K1 + bipEdgesIn G K2 := by
  unfold bipEdgesIn
  let E := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K1 ∪ K2 ∧ Sum.inr p.2 ∈ K1 ∪ K2 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K1 ∧ Sum.inr p.2 ∈ K1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hpart : E = E1 ∪ E2 := by
    ext p
    simp only [E, E1, E2, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hL, hR, hadj⟩
      rcases hL with hL1 | hL2 <;> rcases hR with hR1 | hR2
      · exact Or.inl ⟨hL1, hR1, hadj⟩
      · rcases hinter _ hL1 _ hR2 hadj with h | h
        · exact Or.inr ⟨(mem_inter.mp h).2, hR2, hadj⟩
        · exact Or.inl ⟨hL1, (mem_inter.mp h).1, hadj⟩
      · rcases hinter _ hR1 _ hL2 hadj.symm with h | h
        · exact Or.inr ⟨hL2, (mem_inter.mp h).2, hadj⟩
        · exact Or.inl ⟨(mem_inter.mp h).1, hR1, hadj⟩
      · exact Or.inr ⟨hL2, hR2, hadj⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl h1, Or.inl h2, h3⟩
      · exact ⟨Or.inr h1, Or.inr h2, h3⟩
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at h1 h2
    exact hno_in_inter _ (mem_inter.mpr ⟨h1.1, h2.1⟩) _ (mem_inter.mpr ⟨h1.2.1, h2.2.1⟩) h1.2.2
  change E.card = E1.card + E2.card
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma max_getD_eq_max' {α : Type*} (S : Finset α) (hS : S.Nonempty) (u : α → ℕ) :
    (S.image u).max.getD 0 = (S.image u).max' (hS.image u) := by
  have hne := hS.image u
  have hEq : (S.image u).max = some ((S.image u).max' hne) :=
    le_antisymm
      (Finset.max_le fun a ha => WithBot.coe_le_coe.mpr (Finset.le_max' _ a ha))
      (Finset.le_max (Finset.max'_mem _ hne))
  rw [hEq]
  rfl

private lemma le_max_getD {α : Type*} (S : Finset α) (u : α → ℕ) {v : α} (hv : v ∈ S) :
    u v ≤ (S.image u).max.getD 0 := by
  rw [max_getD_eq_max' S ⟨v, hv⟩ u]
  exact Finset.le_max' _ _ (mem_image_of_mem u hv)

private lemma max_getD_le_sum {α : Type*} (S : Finset α) (u : α → ℕ) :
    (S.image u).max.getD 0 ≤ ∑ v ∈ S, u v := by
  by_cases hS : S.Nonempty
  · rw [max_getD_eq_max' S hS u]
    obtain ⟨v, hv, heq⟩ := mem_image.mp (Finset.max'_mem (S.image u) (hS.image u))
    rw [← heq]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    rfl

private lemma max_getD_exists_mem {α : Type*} (S : Finset α) (hS : S.Nonempty) (u : α → ℕ) :
    ∃ v ∈ S, u v = (S.image u).max.getD 0 := by
  rw [max_getD_eq_max' S hS u]
  exact mem_image.mp (Finset.max'_mem (S.image u) (hS.image u))

private lemma phi1_erase_add_le {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (u : Fin a ⊕ Fin b → ℕ) (u_min : ℕ) (hu : ∀ v, u_min ≤ u v)
    (v : Fin a ⊕ Fin b) (hv : v ∈ S) (hcard : 2 ≤ S.card) :
    phi1 (S.erase v) u + u_min ≤ phi1 S u := by
  have hne' : (S.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
  have hne : S.Nonempty := ⟨v, hv⟩
  obtain ⟨w, hw, hweq⟩ := max_getD_exists_mem S hne u
  obtain ⟨z, hz, hzeq⟩ := max_getD_exists_mem (S.erase v) hne' u
  have hsum : ∑ x ∈ S, u x = ∑ x ∈ S.erase v, u x + u v := by
    rw [← Finset.sum_erase_add S u hv]
  have hle_sum' : (S.erase v |>.image u).max.getD 0 ≤ ∑ x ∈ S.erase v, u x :=
    max_getD_le_sum (S.erase v) u
  have hmax_sum : (S.image u).max.getD 0 + u_min ≤ u v + ((S.erase v).image u).max.getD 0 := by
    by_cases hwv : w = v
    · subst hwv
      rw [← hweq, ← hzeq]
      have := hu z; omega
    · have hw' : w ∈ S.erase v := mem_erase.mpr ⟨hwv, hw⟩
      have hle : u w ≤ ((S.erase v).image u).max.getD 0 := le_max_getD (S.erase v) u hw'
      have := hu v
      omega
  unfold phi1
  omega

private lemma phi1_card_two_ge {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (u : Fin a ⊕ Fin b → ℕ) (u_min : ℕ) (hu : ∀ v, u_min ≤ u v) (hcard : S.card = 2) :
    u_min ≤ phi1 S u := by
  rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
  unfold phi1
  have hsum : ∑ v ∈ ({x, y} : Finset (Fin a ⊕ Fin b)), u v = u x + u y := by
    rw [Finset.sum_pair hxy]
  obtain ⟨w, hw, hweq⟩ := max_getD_exists_mem ({x, y} : Finset (Fin a ⊕ Fin b)) ⟨x, mem_insert_self _ _⟩ u
  rw [mem_insert, mem_singleton] at hw
  have hx := hu x; have hy := hu y
  rcases hw with rfl | rfl <;> omega

private lemma phi1_disjoint_union_ge {a b : ℕ} (K1 K2 : Finset (Fin a ⊕ Fin b))
    (hdisj : Disjoint K1 K2) (u : Fin a ⊕ Fin b → ℕ) :
    phi1 K1 u + phi1 K2 u ≤ phi1 (K1 ∪ K2) u := by
  by_cases h1 : K1.Nonempty
  · by_cases h2 : K2.Nonempty
    · have h12 : (K1 ∪ K2).Nonempty := h1.mono subset_union_left
      obtain ⟨w, hw, hweq⟩ := max_getD_exists_mem (K1 ∪ K2) h12 u
      have hmax : ((K1 ∪ K2).image u).max.getD 0 ≤
          (K1.image u).max.getD 0 + (K2.image u).max.getD 0 := by
        rw [mem_union] at hw
        rcases hw with hw1 | hw2
        · have := le_max_getD K1 u hw1; omega
        · have := le_max_getD K2 u hw2; omega
      have hsum := Finset.sum_union hdisj (f := u)
      have hle1 := max_getD_le_sum K1 u
      have hle2 := max_getD_le_sum K2 u
      unfold phi1
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h2]; simp [phi1]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h1]; simp [phi1]

private lemma phi1_one_vertex_overlap_ge {a b : ℕ} (K1 K2 : Finset (Fin a ⊕ Fin b))
    (x : Fin a ⊕ Fin b) (hinter : K1 ∩ K2 = {x}) (u : Fin a ⊕ Fin b → ℕ) :
    phi1 K1 u + phi1 K2 u ≤ phi1 (K1 ∪ K2) u := by
  have hx1 : x ∈ K1 := (mem_inter.mp (hinter ▸ mem_singleton_self x)).1
  have hx2 : x ∈ K2 := (mem_inter.mp (hinter ▸ mem_singleton_self x)).2
  have h12 : (K1 ∪ K2).Nonempty := ⟨x, mem_union_left _ hx1⟩
  obtain ⟨w, hw, hweq⟩ := max_getD_exists_mem (K1 ∪ K2) h12 u
  have hmax : ((K1 ∪ K2).image u).max.getD 0 + u x ≤
      (K1.image u).max.getD 0 + (K2.image u).max.getD 0 := by
    rw [mem_union] at hw
    rcases hw with hw1 | hw2
    · have h1 := le_max_getD K1 u hw1
      have h2 := le_max_getD K2 u hx2
      omega
    · have h1 := le_max_getD K1 u hx1
      have h2 := le_max_getD K2 u hw2
      omega
  have hsum : ∑ v ∈ K1, u v + ∑ v ∈ K2, u v = ∑ v ∈ K1 ∪ K2, u v + u x := by
    have := Finset.sum_union_inter (s₁ := K1) (s₂ := K2) (f := u)
    rw [hinter, Finset.sum_singleton] at this
    omega
  have hle1 := max_getD_le_sum K1 u
  have hle2 := max_getD_le_sum K2 u
  unfold phi1
  omega

/- ### Part 2: Engine 1 — Exact Non-Strict Top-1 Core (`F1-Exact`) -/

private lemma not_connected_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hS : S.Nonempty)
    (hnc : ¬ (G.induce (S : Set V)).Connected) :
    ∃ (K1 K2 : Finset V), K1.Nonempty ∧ K2.Nonempty ∧ Disjoint K1 K2 ∧
      K1 ∪ K2 = S ∧ ∀ u ∈ K1, ∀ v ∈ K2, ¬ G.Adj u v := by
  obtain ⟨v0, hv0⟩ := hS
  have : Nonempty (S : Set V) := ⟨⟨v0, hv0⟩⟩
  let H := G.induce (S : Set V)
  let K1 : Finset V := S.filter fun w => ∃ hw : w ∈ S, H.Reachable ⟨v0, hv0⟩ ⟨w, hw⟩
  let K2 : Finset V := S \ K1
  have hK1_sub : K1 ⊆ S := filter_subset _ _
  have hK1_ne : K1.Nonempty := ⟨v0, mem_filter.mpr ⟨hv0, hv0, SimpleGraph.Reachable.refl _⟩⟩
  have hK2_ne : K2.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnc
    refine ⟨fun a b => ?_⟩
    have ha : a.val ∈ K1 := by
      by_contra ha'
      have : a.val ∈ K2 := mem_sdiff.mpr ⟨a.property, ha'⟩
      rw [h] at this; exact Finset.notMem_empty _ this
    have hb : b.val ∈ K1 := by
      by_contra hb'
      have : b.val ∈ K2 := mem_sdiff.mpr ⟨b.property, hb'⟩
      rw [h] at this; exact Finset.notMem_empty _ this
    obtain ⟨_, hra⟩ := (mem_filter.mp ha).2
    obtain ⟨_, hrb⟩ := (mem_filter.mp hb).2
    exact hra.symm.trans hrb
  refine ⟨K1, K2, hK1_ne, hK2_ne, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hK1_sub, ?_⟩
  intro u hu v hv hadj
  have hvS : v ∈ S := (mem_sdiff.mp hv).1
  have hvNot : v ∉ K1 := (mem_sdiff.mp hv).2
  obtain ⟨huS, hru⟩ := (mem_filter.mp hu).2
  apply hvNot
  refine mem_filter.mpr ⟨hvS, hvS, hru.trans (SimpleGraph.Adj.reachable ?_)⟩
  exact hadj

theorem engine_top1_core_nonstrict :
    ∀ (D a b u_min : ℕ), 1 ≤ D → D < u_min → 2 ≤ a + b →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
        phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u ≤ D * bipEdgesIn G Finset.univ →
        ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
          (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
          (∀ x : (K : Set (Fin a ⊕ Fin b)),
            ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
          phi1 K u ≤ D * bipEdgesIn G K ∧
          ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
  intro D a b u_min hD hDu hab G hbip u hu hphi0
  let P : Finset (Fin a ⊕ Fin b) → Prop := fun S => 2 ≤ S.card ∧ phi1 S u ≤ D * bipEdgesIn G S
  let Cands := Finset.univ.powerset.filter P
  have huniv_mem : (Finset.univ : Finset (Fin a ⊕ Fin b)) ∈ Cands := by
    rw [mem_filter, mem_powerset]
    refine ⟨subset_refl _, ?_, hphi0⟩
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    exact hab
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image Cands Finset.card ⟨Finset.univ, huniv_mem⟩
  have hKP : P K := (mem_filter.mp hKmem).2
  have hK2 : 2 ≤ K.card := hKP.1
  have hKphi : phi1 K u ≤ D * bipEdgesIn G K := hKP.2
  have hstrict_lt : ∀ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card → S.card < K.card →
      D * bipEdgesIn G S < phi1 S u := by
    intro S hS2 hSlt
    by_contra hle
    have hSmem : S ∈ Cands := by
      rw [mem_filter, mem_powerset]
      exact ⟨subset_univ _, hS2, Nat.le_of_not_lt hle⟩
    have := hKmin S hSmem
    omega
  have hK3 : 3 ≤ K.card := by
    by_contra hlt
    have hcard2 : K.card = 2 := by omega
    have he1 : bipEdgesIn G K ≤ 1 := bipEdgesIn_le_one_of_card_two G K hcard2
    have hge : u_min ≤ phi1 K u := phi1_card_two_ge K u u_min hu hcard2
    have : D * bipEdgesIn G K ≤ D := by
      calc D * bipEdgesIn G K ≤ D * 1 := Nat.mul_le_mul_left D he1
        _ = D := Nat.mul_one D
    omega
  have hdeg : ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
    intro v hv
    have hcard' : (K.erase v).card = K.card - 1 := Finset.card_erase_of_mem hv
    have hlt := hstrict_lt (K.erase v) (by omega) (by omega)
    have hphi_er := phi1_erase_add_le K u u_min hu v hv hK2
    have he_er := bipEdgesIn_erase G hbip K v hv
    rw [he_er, Nat.mul_add] at hKphi
    omega
  have hconn : (G.induce (K : Set (Fin a ⊕ Fin b))).Connected := by
    by_contra hnc
    obtain ⟨K1, K2, hK1ne, hK2ne, hdisj, hunion, hnoedge⟩ :=
      not_connected_partition G K (Finset.card_pos.mp (by omega)) hnc
    have hcard_sum : K1.card + K2.card = K.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hK1_ge2 : 2 ≤ K1.card := by
      by_contra h1
      have hc1 : K1.card = 1 := by
        have := Finset.card_pos.mpr hK1ne; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hvK : v ∈ K := hunion ▸ mem_union_left K2 (mem_singleton_self v)
      have hzero : (K.filter (G.Adj v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hadj
        rw [← hunion, mem_union] at hw
        rcases hw with hw1 | hw2
        · rw [mem_singleton.mp hw1] at hadj; exact G.ne_of_adj hadj rfl
        · exact hnoedge v (mem_singleton_self v) w hw2 hadj
      have := hdeg v hvK
      rw [hzero, Nat.mul_zero] at this
      omega
    have hK2_ge2 : 2 ≤ K2.card := by
      by_contra h2
      have hc2 : K2.card = 1 := by
        have := Finset.card_pos.mpr hK2ne; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc2
      have hvK : v ∈ K := hunion ▸ mem_union_right K1 (mem_singleton_self v)
      have hzero : (K.filter (G.Adj v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hadj
        rw [← hunion, mem_union] at hw
        rcases hw with hw1 | hw2
        · exact hnoedge w hw1 v (mem_singleton_self v) hadj.symm
        · rw [mem_singleton.mp hw2] at hadj; exact G.ne_of_adj hadj rfl
      have := hdeg v hvK
      rw [hzero, Nat.mul_zero] at this
      omega
    have h1lt := hstrict_lt K1 hK1_ge2 (by omega)
    have h2lt := hstrict_lt K2 hK2_ge2 (by omega)
    have hphi_u := phi1_disjoint_union_ge K1 K2 hdisj u
    rw [hunion] at hphi_u
    have he_u : bipEdgesIn G K = bipEdgesIn G K1 + bipEdgesIn G K2 := by
      rw [← hunion]
      refine bipEdgesIn_union_no_cross G K1 K2 ?_ ?_
      · intro x hx y hy hadj; exact (hnoedge x hx y hy hadj).elim
      · intro x hx; rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hx; exact (Finset.notMem_empty _ hx).elim
    rw [he_u, Nat.mul_add] at hKphi
    omega
  have h2conn : ∀ x : (K : Set (Fin a ⊕ Fin b)),
      ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected := by
    intro x
    by_contra hnc
    have hnc' : ¬ (G.induce ((K.erase x.val : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))).Connected := by
      intro hc
      apply hnc
      have hne : Nonempty {z : (K : Set (Fin a ⊕ Fin b)) | z ≠ x} := by
        have hpos : 0 < (K.erase x.val).card := by rw [Finset.card_erase_of_mem x.property]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨⟨w, (mem_erase.mp hw).2⟩, fun h => (mem_erase.mp hw).1 (congrArg Subtype.val h)⟩⟩
      refine ⟨fun p q => ?_⟩
      have hp : p.val.val ∈ K.erase x.val := mem_erase.mpr ⟨fun h => p.property (Subtype.ext h), p.val.property⟩
      have hq : q.val.val ∈ K.erase x.val := mem_erase.mpr ⟨fun h => q.property (Subtype.ext h), q.val.property⟩
      obtain ⟨W⟩ := hc.preconnected ⟨p.val.val, hp⟩ ⟨q.val.val, hq⟩
      let f : G.induce ((K.erase x.val : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) →g
          (G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x} :=
        { toFun := fun z => ⟨⟨z.val, (mem_erase.mp z.property).2⟩,
            fun h => (mem_erase.mp z.property).1 (congrArg Subtype.val h)⟩
          map_rel' := fun h => h }
      exact ⟨W.map f⟩
    have hne_er : (K.erase x.val).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem x.property]; omega
    obtain ⟨A, B, hAne, hBne, hABdisj, hABu, hABno⟩ :=
      not_connected_partition G (K.erase x.val) hne_er hnc'
    have hxA : x.val ∉ A := fun h => (mem_erase.mp (hABu ▸ mem_union_left B h)).1 rfl
    have hxB : x.val ∉ B := fun h => (mem_erase.mp (hABu ▸ mem_union_right A h)).1 rfl
    let K1 := insert x.val A
    let K2 := insert x.val B
    have hK1u2 : K1 ∪ K2 = K := by
      ext v
      simp only [K1, K2, mem_union, mem_insert]
      constructor
      · rintro ((rfl | h) | (rfl | h))
        · exact x.property
        · exact (mem_erase.mp (hABu ▸ mem_union_left B h)).2
        · exact x.property
        · exact (mem_erase.mp (hABu ▸ mem_union_right A h)).2
      · intro hv
        by_cases hvx : v = x.val
        · exact Or.inl (Or.inl hvx)
        · have : v ∈ A ∪ B := hABu.symm ▸ mem_erase.mpr ⟨hvx, hv⟩
          rcases mem_union.mp this with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
    have hK1i2 : K1 ∩ K2 = {x.val} := by
      ext v
      simp only [K1, K2, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with rfl | hA
        · rfl
        · rcases h2 with rfl | hB
          · rfl
          · exact (Finset.disjoint_left.mp hABdisj hA hB).elim
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hc1 : K1.card = A.card + 1 := Finset.card_insert_of_notMem hxA
    have hc2 : K2.card = B.card + 1 := Finset.card_insert_of_notMem hxB
    have hABc : A.card + B.card = K.card - 1 := by
      rw [← Finset.card_union_of_disjoint hABdisj, hABu, Finset.card_erase_of_mem x.property]
    have hAp : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hBp : 1 ≤ B.card := Finset.card_pos.mpr hBne
    have h1lt := hstrict_lt K1 (by omega) (by omega)
    have h2lt := hstrict_lt K2 (by omega) (by omega)
    have hphi_u := phi1_one_vertex_overlap_ge K1 K2 x.val hK1i2 u
    rw [hK1u2] at hphi_u
    have he_u : bipEdgesIn G K = bipEdgesIn G K1 + bipEdgesIn G K2 := by
      rw [← hK1u2]
      refine bipEdgesIn_union_no_cross G K1 K2 ?_ ?_
      · intro v1 hv1 v2 hv2 hadj
        rw [hK1i2]
        rcases mem_insert.mp hv1 with rfl | hA
        · exact Or.inl (mem_singleton_self _)
        · rcases mem_insert.mp hv2 with rfl | hB
          · exact Or.inr (mem_singleton_self _)
          · exact (hABno v1 hA v2 hB hadj).elim
      · intro v1 hv1 v2 hv2 hadj
        rw [hK1i2, mem_singleton] at hv1 hv2
        subst hv1; subst hv2
        exact G.ne_of_adj hadj rfl
    rw [he_u, Nat.mul_add] at hKphi
    omega
  exact ⟨K, hK3, hconn, h2conn, hKphi, hdeg⟩

/- ### Part 3: Engine 2 — Exact Integer-Floor Peeling (`F14-Exact`) -/

theorem engine_exact_floor_peeling :
    ∀ (a b W0 p T0 : ℕ), 2 ≤ a + b →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        ∀ w : Fin a ⊕ Fin b → ℕ, (∀ v, w v ≤ W0) →
        T0 ≤ bipEdgesIn G Finset.univ + ∑ v : Fin a ⊕ Fin b, w v →
        (a + b - 2) * p + min p (1 + W0) + W0 < T0 →
        ∃ S : Finset (Fin a ⊕ Fin b), 2 ≤ S.card ∧
          T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card) ∧
          ∀ v ∈ S, p + 1 ≤ (S.filter (G.Adj v)).card + w v := by
  intro a b W0 p T0 hab G hbip w hw hT0 hlow
  let Inv : Finset (Fin a ⊕ Fin b) → Prop := fun S =>
    2 ≤ S.card ∧ T0 ≤ bipEdgesIn G S + (∑ v ∈ S, w v) + p * (a + b - S.card)
  let Cands := Finset.univ.powerset.filter Inv
  have huniv_card : (Finset.univ : Finset (Fin a ⊕ Fin b)).card = a + b := by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  have huniv_mem : (Finset.univ : Finset (Fin a ⊕ Fin b)) ∈ Cands := by
    rw [mem_filter, mem_powerset]
    refine ⟨subset_refl _, ?_, ?_⟩
    · rw [huniv_card]; exact hab
    · rw [huniv_card, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; exact hT0
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image Cands Finset.card ⟨Finset.univ, huniv_mem⟩
  have hSInv : Inv S := (mem_filter.mp hSmem).2
  refine ⟨S, hSInv.1, hSInv.2, ?_⟩
  intro v hv
  by_contra hlt
  have hle : (S.filter (G.Adj v)).card + w v ≤ p := by omega
  have hScard_le : S.card ≤ a + b := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    exact this
  by_cases hS2 : S.card = 2
  · rcases Finset.card_eq_two.mp hS2 with ⟨x, y, hxy, hSeq⟩
    have he1 : bipEdgesIn G S ≤ 1 := bipEdgesIn_le_one_of_card_two G S hS2
    have hdeg_eq : (S.filter (G.Adj v)).card = bipEdgesIn G S := by
      have her := bipEdgesIn_erase G hbip S v hv
      have hc1 : (S.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hS2]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
      have he0 : bipEdgesIn G (S.erase v) = 0 := by
        rw [hz]; unfold bipEdgesIn
        have : (Finset.univ.filter fun q : Fin a × Fin b =>
            Sum.inl q.1 ∈ ({z} : Finset (Fin a ⊕ Fin b)) ∧
            Sum.inr q.2 ∈ ({z} : Finset (Fin a ⊕ Fin b)) ∧
            G.Adj (Sum.inl q.1) (Sum.inr q.2)) = ∅ := by
          ext q; simp only [mem_filter, mem_univ, true_and, mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2, _⟩; rw [← h1] at h2; cases h2
        rw [this]; simp
      omega
    have hsum_w : ∑ z ∈ S, w z = w x + w y := by rw [hSeq, Finset.sum_pair hxy]
    have hwx := hw x; have hwy := hw y
    have hvxy : v = x ∨ v = y := by
      rw [hSeq, mem_insert, mem_singleton] at hv; exact hv
    have hbound : bipEdgesIn G S + ∑ z ∈ S, w z ≤ min p (1 + W0) + W0 := by
      rcases hvxy with rfl | rfl <;> omega
    have h2 := hSInv.2
    rw [hS2] at h2
    have hmul : p * (a + b - 2) = (a + b - 2) * p := Nat.mul_comm _ _
    omega
  · have hS3 : 3 ≤ S.card := by omega
    have her_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
    have her_e := bipEdgesIn_erase G hbip S v hv
    have her_w : ∑ z ∈ S, w z = ∑ z ∈ S.erase v, w z + w v := by
      rw [← Finset.sum_erase_add S w hv]
    have hdiff : a + b - (S.erase v).card = (a + b - S.card) + 1 := by omega
    have hInv' : Inv (S.erase v) := by
      refine ⟨by omega, ?_⟩
      have h2 := hSInv.2
      rw [hdiff, Nat.mul_add, Nat.mul_one]
      omega
    have hmem' : S.erase v ∈ Cands := by
      rw [mem_filter, mem_powerset]
      exact ⟨subset_univ _, hInv'⟩
    have := hSmin (S.erase v) hmem'
    omega

/- ### Part 4: Engine 3 — Bipartite Konig Matching / Vertex-Cover Theorem -/

theorem engine_bip_konig :
    ∀ (a b : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∃ (CA : Finset (Fin a)) (CY : Finset (Fin b)) (M : Finset (Fin a × Fin b)),
        (∀ e ∈ M, G.Adj (Sum.inl e.1) (Sum.inr e.2)) ∧
        (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
        (∀ x : Fin a, ∀ y : Fin b, G.Adj (Sum.inl x) (Sum.inr y) → x ∈ CA ∨ y ∈ CY) ∧
        CA.card + CY.card = M.card := by
  intro a b G _hbip
  let IsCover : Finset (Fin a) × Finset (Fin b) → Prop := fun p =>
    ∀ (x : Fin a) (y : Fin b), G.Adj (Sum.inl x) (Sum.inr y) → x ∈ p.1 ∨ y ∈ p.2
  let Covers := (Finset.univ : Finset (Finset (Fin a) × Finset (Fin b))).filter IsCover
  have hne : Covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), mem_filter.mpr ⟨mem_univ _, fun x _ _ => Or.inl (mem_univ x)⟩⟩
  obtain ⟨⟨CA, CY⟩, hcov_mem, hcov_min⟩ :=
    Finset.exists_min_image Covers (fun p => p.1.card + p.2.card) hne
  have hcov : IsCover (CA, CY) := (mem_filter.mp hcov_mem).2
  -- Hall matching from `CA` into `univ \ CY`
  let t1 : CA → Finset (Fin b) := fun x =>
    (Finset.univ \ CY).filter fun y => G.Adj (Sum.inl x.val) (Sum.inr y)
  have hHall1 : ∀ s : Finset CA, s.card ≤ (s.biUnion t1).card := by
    intro s
    let sA : Finset (Fin a) := s.image Subtype.val
    let N : Finset (Fin b) := s.biUnion t1
    have hsA_sub : sA ⊆ CA := by
      intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact z.property
    have hN_disj : Disjoint CY N := by
      rw [Finset.disjoint_left]
      intro y hy hN
      obtain ⟨z, _, hyz⟩ := mem_biUnion.mp hN
      exact (mem_sdiff.mp (mem_filter.mp hyz).1).2 hy
    have hcov' : IsCover (CA \ sA, CY ∪ N) := by
      intro x y hadj
      rcases hcov x y hadj with hx | hy
      · by_cases hxs : x ∈ sA
        · right
          by_cases hyC : y ∈ CY
          · exact mem_union_left N hyC
          · apply mem_union_right CY
            obtain ⟨z, hz, rfl⟩ := mem_image.mp hxs
            exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hyC⟩, hadj⟩⟩
        · exact Or.inl (mem_sdiff.mpr ⟨hx, hxs⟩)
      · exact Or.inr (mem_union_left N hy)
    have hmem' : (CA \ sA, CY ∪ N) ∈ Covers := mem_filter.mpr ⟨mem_univ _, hcov'⟩
    have hle := hcov_min (CA \ sA, CY ∪ N) hmem'
    dsimp only at hle
    rw [Finset.card_sdiff_of_subset hsA_sub, Finset.card_union_of_disjoint hN_disj] at hle
    have hs_card : sA.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hsA_le : sA.card ≤ CA.card := Finset.card_le_card hsA_sub
    change s.card ≤ N.card
    omega
  obtain ⟨f1, hf1_inj, hf1_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t1).mp hHall1
  -- Hall matching from `CY` into `univ \ CA`
  let t2 : CY → Finset (Fin a) := fun y =>
    (Finset.univ \ CA).filter fun x => G.Adj (Sum.inl x) (Sum.inr y.val)
  have hHall2 : ∀ s : Finset CY, s.card ≤ (s.biUnion t2).card := by
    intro s
    let sY : Finset (Fin b) := s.image Subtype.val
    let N : Finset (Fin a) := s.biUnion t2
    have hsY_sub : sY ⊆ CY := by
      intro y hy; obtain ⟨z, _, rfl⟩ := mem_image.mp hy; exact z.property
    have hN_disj : Disjoint CA N := by
      rw [Finset.disjoint_left]
      intro x hx hN
      obtain ⟨z, _, hxz⟩ := mem_biUnion.mp hN
      exact (mem_sdiff.mp (mem_filter.mp hxz).1).2 hx
    have hcov' : IsCover (CA ∪ N, CY \ sY) := by
      intro x y hadj
      rcases hcov x y hadj with hx | hy
      · exact Or.inl (mem_union_left N hx)
      · by_cases hys : y ∈ sY
        · left
          by_cases hxC : x ∈ CA
          · exact mem_union_left N hxC
          · apply mem_union_right CA
            obtain ⟨z, hz, rfl⟩ := mem_image.mp hys
            exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxC⟩, hadj⟩⟩
        · exact Or.inr (mem_sdiff.mpr ⟨hy, hys⟩)
    have hmem' : (CA ∪ N, CY \ sY) ∈ Covers := mem_filter.mpr ⟨mem_univ _, hcov'⟩
    have hle := hcov_min (CA ∪ N, CY \ sY) hmem'
    dsimp only at hle
    rw [Finset.card_union_of_disjoint hN_disj, Finset.card_sdiff_of_subset hsY_sub] at hle
    have hs_card : sY.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hsY_le : sY.card ≤ CY.card := Finset.card_le_card hsY_sub
    change s.card ≤ N.card
    omega
  obtain ⟨f2, hf2_inj, hf2_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t2).mp hHall2
  -- Combine the two vertex-disjoint matchings
  let M1 : Finset (Fin a × Fin b) := Finset.univ.image fun x : CA => (x.val, f1 x)
  let M2 : Finset (Fin a × Fin b) := Finset.univ.image fun y : CY => (f2 y, y.val)
  have hM12_disj : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨x, _, rfl⟩ := mem_image.mp he1
    obtain ⟨y, _, heq⟩ := mem_image.mp he2
    have hx_not : f2 y ∉ CA := (mem_sdiff.mp (mem_filter.mp (hf2_mem y)).1).2
    have hf : f2 y = x.val := congrArg Prod.fst heq
    exact hx_not (hf ▸ x.property)
  refine ⟨CA, CY, M1 ∪ M2, ?_, ?_, hcov, ?_⟩
  · intro e he
    rcases mem_union.mp he with he1 | he2
    · obtain ⟨x, _, rfl⟩ := mem_image.mp he1
      exact (mem_filter.mp (hf1_mem x)).2
    · obtain ⟨y, _, rfl⟩ := mem_image.mp he2
      exact (mem_filter.mp (hf2_mem y)).2
  · intro e1 he1 e2 he2 hne12
    rcases mem_union.mp he1 with h1 | h1 <;> rcases mem_union.mp he2 with h2 | h2
    · obtain ⟨x1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
      have hne_x : x1 ≠ x2 := fun h => hne12 (by rw [h])
      exact ⟨fun h => hne_x (Subtype.ext h), fun h => hne_x (hf1_inj h)⟩
    · obtain ⟨x1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨y2, _, rfl⟩ := mem_image.mp h2
      have hx_not : f2 y2 ∉ CA := (mem_sdiff.mp (mem_filter.mp (hf2_mem y2)).1).2
      have hy_not : f1 x1 ∉ CY := (mem_sdiff.mp (mem_filter.mp (hf1_mem x1)).1).2
      exact ⟨fun h => hx_not (by dsimp only at h; exact h ▸ x1.property),
             fun h => hy_not (by dsimp only at h; exact h ▸ y2.property)⟩
    · obtain ⟨y1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
      have hx_not : f2 y1 ∉ CA := (mem_sdiff.mp (mem_filter.mp (hf2_mem y1)).1).2
      have hy_not : f1 x2 ∉ CY := (mem_sdiff.mp (mem_filter.mp (hf1_mem x2)).1).2
      exact ⟨fun h => hx_not (by dsimp only at h; exact h ▸ x2.property),
             fun h => hy_not (by dsimp only at h; exact h ▸ y1.property)⟩
    · obtain ⟨y1, _, rfl⟩ := mem_image.mp h1
      obtain ⟨y2, _, rfl⟩ := mem_image.mp h2
      have hne_y : y1 ≠ y2 := fun h => hne12 (by rw [h])
      exact ⟨fun h => hne_y (hf2_inj h), fun h => hne_y (Subtype.ext h)⟩
  · rw [Finset.card_union_of_disjoint hM12_disj]
    have hc1 : M1.card = CA.card := by
      rw [Finset.card_image_of_injective _ (fun x1 x2 h => Subtype.ext (congrArg Prod.fst h))]
      simp
    have hc2 : M2.card = CY.card := by
      rw [Finset.card_image_of_injective _ (fun y1 y2 h => Subtype.ext (congrArg Prod.snd h))]
      simp
    omega

/- ### Part 5: Engine 4 — Iterative Degree Peeling for Case-I Layers -/

theorem engine_bip_deg_peel :
    ∀ (a b t : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      1 ≤ t →
      ∃ S : Finset (Fin a ⊕ Fin b),
        (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) ∧
        bipEdgesIn G Finset.univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card) := by
  intro a b t G hbip ht
  let Inv : Finset (Fin a ⊕ Fin b) → Prop := fun S =>
    bipEdgesIn G Finset.univ ≤ bipEdgesIn G S + (t - 1) * (a + b - S.card)
  let Cands := Finset.univ.powerset.filter Inv
  have huniv_card : (Finset.univ : Finset (Fin a ⊕ Fin b)).card = a + b := by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  have huniv_mem : (Finset.univ : Finset (Fin a ⊕ Fin b)) ∈ Cands := by
    rw [mem_filter, mem_powerset]
    refine ⟨subset_refl _, ?_⟩
    dsimp only [Inv]
    rw [huniv_card, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image Cands Finset.card ⟨Finset.univ, huniv_mem⟩
  have hSInv : Inv S := (mem_filter.mp hSmem).2
  refine ⟨S, ?_, hSInv⟩
  intro v hv
  by_contra hlt
  have hle : (S.filter (G.Adj v)).card ≤ t - 1 := by omega
  have hScard_le : S.card ≤ a + b := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    exact this
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
  have her_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have her_e := bipEdgesIn_erase G hbip S v hv
  have hdiff : a + b - (S.erase v).card = (a + b - S.card) + 1 := by omega
  have hInv' : Inv (S.erase v) := by
    dsimp only [Inv] at hSInv ⊢
    rw [hdiff, Nat.mul_add, Nat.mul_one]
    omega
  have hmem' : S.erase v ∈ Cands := by
    rw [mem_filter, mem_powerset]
    exact ⟨subset_univ _, hInv'⟩
  have := hSmin (S.erase v) hmem'
  omega

end Erdos556EvenH4R1H3R1H2

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2
  exact ⟨Erdos556EvenH4R1H3R1H2.engine_top1_core_nonstrict,
   Erdos556EvenH4R1H3R1H2.engine_exact_floor_peeling,
   Erdos556EvenH4R1H3R1H2.engine_bip_konig,
   Erdos556EvenH4R1H3R1H2.engine_bip_deg_peel⟩

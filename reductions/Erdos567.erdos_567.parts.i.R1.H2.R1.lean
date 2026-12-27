import OMAReductions.R_Erdos567_erdos_567_parts_i_R1

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R1

/-- Endpoint counting for an isolate-free graph. -/
def H1 : Prop :=
  let edges {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
    (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v, ∃ w, H.Adj v w) → n ≤ 2 * edges H

/-- Extract a large induced set with controlled maximum red degree. -/
def H2 : Prop :=
  let cube {N : ℕ} (C : SimpleGraph (Fin N)) : Prop :=
    ∃ v : Bool → Bool → Bool → Fin N,
      Function.Injective (fun t : Bool × Bool × Bool => v t.1 t.2.1 t.2.2) ∧
      ∀ a b c : Bool,
        C.Adj (v a b c) (v (!a) b c) ∧
        C.Adj (v a b c) (v a (!b) c) ∧
        C.Adj (v a b c) (v a b (!c))
  let cutoff (m : ℕ) : ℕ := m.sqrt.sqrt
  let sparse {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N)) (m : ℕ) : Prop :=
    4 * m ≤ S.card ∧ ∀ x ∈ S, cutoff m * (S.filter (C.Adj x)).card ≤ m
  ∀ L : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ (m : ℕ) (C : SimpleGraph (Fin (k * m))),
    ¬ cube C → ∃ S, sparse C S m ∧ L * m ≤ S.card

/-- Only the vertices of degree above the fourth root of the edge count
need simultaneous placement. Values outside that set are unrestricted. -/
def H3 : Prop :=
  let edges {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
    (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  let cube {N : ℕ} (C : SimpleGraph (Fin N)) : Prop :=
    ∃ v : Bool → Bool → Bool → Fin N,
      Function.Injective (fun t : Bool × Bool × Bool => v t.1 t.2.1 t.2.2) ∧
      ∀ a b c : Bool,
        C.Adj (v a b c) (v (!a) b c) ∧
        C.Adj (v a b c) (v a (!b) c) ∧
        C.Adj (v a b c) (v a b (!c))
  let cutoff (m : ℕ) : ℕ := m.sqrt.sqrt
  let sparse {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N)) (m : ℕ) : Prop :=
    4 * m ≤ S.card ∧ ∀ x ∈ S, cutoff m * (S.filter (C.Adj x)).card ≤ m
  let fits {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
      (S : Finset (Fin N)) (T : Finset (Fin n)) (g : Fin n → Fin N) : Prop :=
    (∀ u ∈ T, g u ∈ S) ∧ Set.InjOn g ↑T ∧
    ∀ u ∈ T, ∀ v ∈ T, H.Adj u v → ¬ C.Adj (g u) (g v)
  ∃ L : ℕ, ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)), (∀ v, ∃ w, H.Adj v w) → ¬ cube C →
    sparse C S (edges H) → L * edges H ≤ S.card →
    ∃ g, fits H C S (univ.filter fun v => cutoff (edges H) < (univ.filter (H.Adj v)).card) g

theorem main : H1 → H2 → H3 → OMA.R_Erdos567_erdos_567_parts_i_R1.H2 := by
  let edges {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
    (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  let cube {N : ℕ} (C : SimpleGraph (Fin N)) : Prop :=
    ∃ v : Bool → Bool → Bool → Fin N,
      Function.Injective (fun t : Bool × Bool × Bool => v t.1 t.2.1 t.2.2) ∧
      ∀ a b c : Bool,
        C.Adj (v a b c) (v (!a) b c) ∧
        C.Adj (v a b c) (v a (!b) c) ∧
        C.Adj (v a b c) (v a b (!c))
  let cutoff (m : ℕ) : ℕ := m.sqrt.sqrt
  let sparse {N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N)) (m : ℕ) : Prop :=
    4 * m ≤ S.card ∧ ∀ x ∈ S, cutoff m * (S.filter (C.Adj x)).card ≤ m
  let fits {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
      (S : Finset (Fin N)) (T : Finset (Fin n)) (g : Fin n → Fin N) : Prop :=
    (∀ u ∈ T, g u ∈ S) ∧ Set.InjOn g ↑T ∧
    ∀ u ∈ T, ∀ v ∈ T, H.Adj u v → ¬ C.Adj (g u) (g v)
  intro count extract place
  obtain ⟨L, hplace⟩ := place
  obtain ⟨k, hk, he⟩ := extract L
  refine ⟨k, hk, ?_⟩
  intro n H hi C
  by_cases hc : cube C
  · exact Or.inl hc
  right
  let m := edges H
  obtain ⟨S, hs, hsize⟩ := he m C hc
  let D := univ.filter fun v => cutoff m < (univ.filter (H.Adj v)).card
  obtain ⟨g₀, hg₀⟩ := hplace n _ H C S hi hc hs hsize
  let P := univ.filter fun T : Finset (Fin n) => D ⊆ T ∧ ∃ g, fits H C S T g
  have hp : D ∈ P := mem_filter.mpr ⟨mem_univ _, Subset.rfl, g₀, hg₀⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image P Finset.card ⟨D, hp⟩
  obtain ⟨hd, g, hr, hj, ha⟩ := (mem_filter.mp ht).2
  have hall : ∀ x, x ∈ T := by
    intro x
    by_contra hx
    have hl : (univ.filter (H.Adj x)).card ≤ cutoff m := by
      exact le_of_not_gt fun h => hx (hd (mem_filter.mpr ⟨mem_univ _, h⟩))
    let A := T.filter (H.Adj x)
    let B := fun u => S.filter (C.Adj (g u))
    have hb : (A.biUnion B).card ≤ m := by
      have hA : A.card ≤ cutoff m :=
        le_trans (card_le_card (filter_subset_filter _ (subset_univ T))) hl
      by_cases hz : cutoff m = 0
      · have hem : A = ∅ := card_eq_zero.mp (by omega)
        simp [hem]
      apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
      calc
        _ ≤ cutoff m * ∑ u ∈ A, (B u).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ u ∈ A, cutoff m * (B u).card := mul_sum ..
        _ ≤ ∑ _u ∈ A, m := sum_le_sum fun u hu => hs.2 _ (hr u (mem_filter.mp hu).1)
        _ = A.card * m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hA
    have htcard : T.card < n := by
      simpa using card_lt_card (ssubset_univ_iff.mpr (show T ≠ univ from fun e => hx (e ▸ mem_univ x)))
    have hsmall : (T.image g ∪ A.biUnion B).card < S.card := by
      have h₁ : n ≤ 2 * m := count n H hi
      have h₂ : 4 * m ≤ S.card := hs.1
      exact lt_of_le_of_lt (card_union_le _ _) (by have := card_image_le (s := T) (f := g); omega)
    obtain ⟨y, hy, hbad⟩ := exists_mem_notMem_of_card_lt_card hsmall
    simp only [mem_union, not_or] at hbad
    have hne : ∀ u ∈ T, y ≠ g u := fun u hu e => hbad.1 (mem_image.mpr ⟨u, hu, e.symm⟩)
    have hblue : ∀ u ∈ T, H.Adj x u → ¬ C.Adj y (g u) := by
      intro u hu h e
      exact hbad.2 (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hu, h⟩, mem_filter.mpr ⟨hy, e.symm⟩⟩)
    let f := fun u => if u = x then y else g u
    have hf : ∀ u ∈ T, f u = g u := fun u hu => if_neg (by rintro rfl; contradiction)
    have fx : f x = y := if_pos rfl
    have hfit : fits H C S (insert x T) f := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | h
        · rwa [fx]
        · rw [hf u h]
          exact hr u h
      · intro u hu v hv e
        rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | h'
        · rfl
        · rw [fx, hf _ h'] at e
          exact (hne _ h' e).elim
        · rw [fx, hf _ h] at e
          exact (hne _ h e.symm).elim
        · rw [hf _ h, hf _ h'] at e
          exact hj h h' e
      · intro u hu v hv e
        rcases mem_insert.mp hu with rfl | h <;> rcases mem_insert.mp hv with rfl | h'
        · exact (e.ne rfl).elim
        · rw [fx, hf _ h']
          exact hblue _ h' e
        · rw [fx, hf _ h]
          exact fun a => hblue _ h e.symm a.symm
        · rw [hf _ h, hf _ h']
          exact ha _ h _ h' e
    have hm := hmax (insert x T) (mem_filter.mpr
      ⟨mem_univ _, hd.trans (subset_insert _ _), f, hfit⟩)
    rw [card_insert_of_notMem hx] at hm
    omega
  exact ⟨g, fun {u v} => hj (hall u) (hall v), fun u v => ha u (hall u) v (hall v)⟩

end OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R1

import OMAReductions.R_Erdos567_erdos_567_parts_ii_R2

/-!
Peel vertices of low residual degree and insert them back in reverse order.
H1 is a Kővári–Sós–Turán estimate with trimming. Counting triples of neighbors
bounds the average degree by O(N^(2/3)), so at least half the vertices have
degree at most twice this bound. Taking d to be the ceiling of the cube root
of the edge budget m works for N/m sufficiently large.

H2 concerns only subgraphs with minimum degree greater than d. By summing
degrees these have at most 2m/(d+1) vertices, hence at most 2m^(2/3).
The ambient graph H supplies the edge budget. No connectedness is needed.
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos567_erdos_567_parts_ii_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ m N : ℕ, 0 < m → A * m ≤ N → ∀ C : SimpleGraph (Fin N), ¬ (∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
    ∃ (U : Finset (Fin N)) (d D : ℕ), N ≤ 2 * U.card ∧ m ≤ d ^ 3 ∧
      4 * (d * D) ≤ N ∧ ∀ x ∈ U, (U.filter (C.Adj x)).card ≤ D

def H2 : Prop :=
  ∃ B : ℕ, ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N)),
    0 < H.edgeSet.ncard → B * H.edgeSet.ncard ≤ N → ¬ (∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
    ∀ (U : Finset (Fin N)), N ≤ 2 * U.card →
    ∀ S : Finset (Fin n), (∀ x ∈ S, H.edgeSet.ncard < (S.filter (H.Adj x)).card ^ 3) →
      (∃ f : Fin n → Fin N, (∀ x ∈ S, f x ∈ U) ∧ Set.InjOn f ↑S ∧
    ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ C.Adj (f x) (f y))

lemma extend {n N d D : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (space : n + d * D < U.card)
    (bound : ∀ x ∈ U, (U.filter (C.Adj x)).card ≤ D)
    (core : ∀ S : Finset (Fin n), (∀ x ∈ S, d < (S.filter (H.Adj x)).card) →
      (∃ f : Fin n → Fin N, (∀ x ∈ S, f x ∈ U) ∧ Set.InjOn f ↑S ∧
    ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ C.Adj (f x) (f y))) (S : Finset (Fin n)) : (∃ f : Fin n → Fin N, (∀ x ∈ S, f x ∈ U) ∧ Set.InjOn f ↑S ∧
    ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ C.Adj (f x) (f y)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, d < (S.filter (H.Adj x)).card
    · exact core S h
    push Not at h
    obtain ⟨v, hv, low⟩ := h
    let T := S.erase v
    obtain ⟨f, into, inj, blue⟩ := ih T (Finset.erase_ssubset hv)
    let L := S.filter (H.Adj v)
    let bad := fun x => U.filter (C.Adj (f x))
    have sub : L ⊆ T := by
      intro x hx
      obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨ha.ne.symm, hx⟩
    have count : (L.biUnion bad).card ≤ d * D :=
      (Finset.card_biUnion_le_card_mul L bad D
        (fun x hx => bound _ (into x (sub hx)))).trans (Nat.mul_le_mul_right D low)
    have used : (T.image f).card ≤ n :=
      Finset.card_image_le.trans (by simpa using Finset.card_le_univ T)
    obtain ⟨z, hz, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_union_le (T.image f) (L.biUnion bad)).trans_lt
        ((Nat.add_le_add used count).trans_lt space))
    rw [Finset.mem_union, not_or] at fresh
    have diff : ∀ x ∈ T, f x ≠ z := fun x hx e =>
      fresh.1 (Finset.mem_image.mpr ⟨x, hx, e⟩)
    have good : ∀ x ∈ S, H.Adj v x → ¬ C.Adj (f x) z := fun x hx ha e =>
      fresh.2 (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩, Finset.mem_filter.mpr ⟨hz, e⟩⟩)
    refine ⟨fun x => if x = v then z else f x, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · exact hz
      · exact into x (Finset.mem_erase.mpr ⟨by assumption, hx⟩)
    · intro x hx y hy e
      dsimp only at e
      split_ifs at e with a b b
      · exact a.trans b.symm
      · exact (diff y (Finset.mem_erase.mpr ⟨b, hy⟩) e.symm).elim
      · exact (diff x (Finset.mem_erase.mpr ⟨a, hx⟩) e).elim
      · exact inj (Finset.mem_erase.mpr ⟨a, hx⟩) (Finset.mem_erase.mpr ⟨b, hy⟩) e
    · intro x hx y hy ha e
      dsimp only at e
      split_ifs at e with a b b
      · exact ha.ne (a.trans b.symm)
      · subst x
        exact good y hy ha e.symm
      · subst y
        exact good x hx ha.symm e
      · exact blue x (Finset.mem_erase.mpr ⟨a, hx⟩) y
          (Finset.mem_erase.mpr ⟨b, hy⟩) ha e

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_ii_R2.H2 := by
  rintro ⟨A, trim⟩ ⟨B, dense⟩
  let K := max 12 (max A B)
  refine ⟨K, by unfold K; omega, ?_⟩
  intro n hn H hi _ C
  let m := H.edgeSet.ncard
  have size : n ≤ 2 * m := by
    have hs : (∑ _x : Fin n, (1 : ℕ)) ≤ ∑ x : Fin n, H.degree x :=
      Finset.sum_le_sum fun x _ => (H.degree_pos_iff_exists_adj x).mpr (hi x)
    rw [H.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset] at hs
    simpa [m] using hs
  have hm : 0 < m := by omega
  have scale : 12 * m ≤ K * m := Nat.mul_le_mul_right m (by unfold K; omega)
  by_cases red : (∃ a b : Fin 3 → Fin (K * m), Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j))
  · exact Or.inl red
  obtain ⟨U, d, D, half, cube, cap, bound⟩ := trim m (K * m) hm
    (Nat.mul_le_mul_right m (by unfold K; omega)) C red
  have seed := dense n (K * m) H C hm (Nat.mul_le_mul_right m (by unfold K; omega)) red U half
  have core : ∀ S : Finset (Fin n), (∀ x ∈ S, d < (S.filter (H.Adj x)).card) →
      (∃ f : Fin n → Fin (K * m), (∀ x ∈ S, f x ∈ U) ∧ Set.InjOn f ↑S ∧
    ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ C.Adj (f x) (f y)) := by
    intro S h
    exact seed S fun x hx => cube.trans_lt (Nat.pow_lt_pow_left (h x hx) (by decide))
  obtain ⟨f, _, hf, hb⟩ := extend H C U (d := d) (D := D) (by omega) bound core Finset.univ
  exact Or.inr ⟨f, fun {x y} e => hf (Finset.mem_univ x) (Finset.mem_univ y) e,
    fun x y => hb x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

end OMA.R_Erdos567_erdos_567_parts_ii_R2_H2_R1

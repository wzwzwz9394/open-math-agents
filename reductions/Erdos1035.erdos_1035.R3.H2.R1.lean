import OMAReductions.R_Erdos1035_erdos_1035_R3

/-!
Fix the images of the even vertices. Index the unused host vertices by the odd
vertices in arbitrary order. A candidate for an odd vertex must see every
already placed neighbor. Only expansion up to half (rounded up) needs checking
in either direction. The matching lemma below proves this cutoff suffices.
-/
namespace OMA.R_Erdos1035_erdos_1035_R3_H2_R1

open scoped Classical
open Finset

def H1 : Prop :=
  ∀ (A : Type) [Fintype A] (R : A → A → Prop),
    let expands := fun S : A → A → Prop =>
      ∀ s : Finset A, 2 * s.card ≤ Fintype.card A + 1 →
        s.card ≤ (univ.filter fun y => ∃ x ∈ s, S x y).card
    expands R → expands (flip R) →
    ∃ f : A → A, Function.Injective f ∧ ∀ x, R x (f x)

theorem matching : H1 := by
  intro A _ R expands hl hr
  let neighbors := fun (S : A → A → Prop) (s : Finset A) => univ.filter fun y => ∃ x ∈ s, S x y
  let t := fun x => univ.filter (R x)
  have eq : ∀ s : Finset A, s.biUnion t = neighbors R s := by
    intro s
    ext y
    simp [t, neighbors]
  suffices h : ∀ s : Finset A, s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
    exact ⟨f, hf, fun x => (mem_filter.mp (hm x)).2⟩
  intro s
  rw [eq]
  by_cases hs : 2 * s.card ≤ Fintype.card A + 1
  · exact hl s hs
  by_contra! h
  have cs := card_add_card_compl s
  have cn := card_add_card_compl (neighbors R s)
  obtain ⟨u, hu, cu⟩ := exists_subset_card_eq
    (s := (neighbors R s)ᶜ) (n := sᶜ.card + 1) (by omega)
  have sub : neighbors (flip R) u ⊆ sᶜ := by
    intro x hx
    obtain ⟨_, y, hy, hxy⟩ := mem_filter.mp hx
    exact mem_compl.mpr fun hxs => mem_compl.mp (hu hy)
      (mem_filter.mpr ⟨mem_univ _, x, hxs, hxy⟩)
  have := (hr u (by omega)).trans (card_le_card sub)
  omega

theorem opposite {n : ℕ} {x y : (Fin n → Bool)} (h : (SimpleGraph.hypercube n).Adj x y) :
    let parity := fun x : Fin n → Bool => ∑ i, if x i then (1 : ZMod 2) else 0
    parity x ≠ parity y := by
  dsimp only
  have hc : (univ.filter (fun j : Fin n => x j ≠ y j)).card = 1 := by
    simpa [Fintype.card_subtype] using h
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  have diff : x i ≠ y i := (mem_filter.mp (hi.symm ▸ mem_singleton_self i :
      i ∈ univ.filter (fun j => x j ≠ y j))).2
  have same : ∀ j ∈ univ.erase i, x j = y j := by
    intro j hj
    by_contra hj'
    have hm : j ∈ univ.filter (fun k => x k ≠ y k) := mem_filter.mpr ⟨mem_univ _, hj'⟩
    rw [hi] at hm
    exact (mem_erase.mp hj).1 (mem_singleton.mp hm)
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ
    (fun j => if y j then (1 : ZMod 2) else 0) (mem_univ i)]
  rw [sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i) rfl
    (f := fun j => if x j then (1 : ZMod 2) else 0)
    (g := fun j => if y j then (1 : ZMod 2) else 0) (fun j hj => by rw [same j hj])]
  intro he
  have hh := add_right_cancel he
  cases hx : x i <;> cases hy : y i <;> simp_all

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
    (¬ ∃ e : (Fin n → ZMod 2) ≃ Fin (2 ^ n),
        ∀ u v w : Fin n → ZMod 2,
          G.Adj (e u) (e v) ↔ G.Adj (e (u + w)) (e (v + w))) →
    (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
    let parity := fun x : Fin n → Bool => ∑ i, if x i then (1 : ZMod 2) else 0
    let A := {x : Fin n → Bool // parity x ≠ 0}
    let expands := fun S : A → A → Prop =>
      ∀ s : Finset A, 2 * s.card ≤ Fintype.card A + 1 →
        s.card ≤ (univ.filter fun y => ∃ x ∈ s, S x y).card
    ∃ e : (Fin n → Bool) ≃ Fin (2 ^ n),
      let R := fun x y : A => ∀ z : Fin n → Bool,
        (SimpleGraph.hypercube n).Adj x.val z → G.Adj (e y.val) (e z)
      expands R ∧ expands (flip R)

theorem main : H1 → H2 → OMA.R_Erdos1035_erdos_1035_R3.H2 := by
  rintro hall ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro n G _ hn hd
  obtain ⟨e, hl, hr⟩ := h n G hn hd
  obtain ⟨f, hf, hm⟩ := hall _ _ hl hr
  let parity := fun x : Fin n → Bool => ∑ i, if x i then (1 : ZMod 2) else 0
  let p : (Fin n → Bool) → (Fin n → Bool) := fun x => if hx : parity x ≠ 0 then (f ⟨x, hx⟩).val else x
  have inj : Function.Injective p := by
    intro x y he
    unfold p at he
    split at he <;> split at he
    · exact congrArg Subtype.val (hf (Subtype.ext he))
    · rename_i hx hy
      exact False.elim ((f ⟨x, hx⟩).property (by rw [he]; exact not_not.mp hy))
    · rename_i hx hy
      exact False.elim ((f ⟨y, hy⟩).property (by rw [← he]; exact not_not.mp hx))
    · exact he
  have edge : ∀ x y : (Fin n → Bool), (SimpleGraph.hypercube n).Adj x y →
      parity x ≠ 0 → parity y = 0 → G.Adj (e (p x)) (e (p y)) := by
    intro x y hxy hx hy
    simpa [p, hx, hy] using hm ⟨x, hx⟩ y hxy
  refine ⟨⟨⟨fun x => e (p x), ?_⟩, e.injective.comp inj⟩⟩
  intro x y hxy
  have hne : parity x ≠ parity y := opposite hxy
  by_cases hx : parity x = 0
  · exact (edge y x hxy.symm (by rw [hx] at hne; exact Ne.symm hne) hx).symm
  have hz : ∀ a b : ZMod 2, a ≠ b → a ≠ 0 → b = 0 := by decide
  exact edge x y hxy hx (hz _ _ hne hx)

end OMA.R_Erdos1035_erdos_1035_R3_H2_R1

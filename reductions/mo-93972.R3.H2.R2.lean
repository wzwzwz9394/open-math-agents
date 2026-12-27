import OMAReductions.R_mo_93972_R3

-- Reduction mo-93972.R3.H2.R2 of step mo-93972.R3.H2
-- Credit: @minimumnz

/-!
Reserve four cells per block. Ask for two marks per eight-row and three per
nine-row, all distinct from each other and from the reserves. One request
in the whole family may go unfilled. A single extra neighbour implements
this exception in Hall's theorem.

H1 is the marked case. Pair each marked cell to a distinct reserve in its
block and pair off the rest. Every subfamily then meets at least its total
demand minus one pairs, so Wu and Yang, arXiv:2612.29378v2, Proposition 1.4
applies to the row sums with forbidden sets {0} and {-1,1}, respectively.
This last signed avoidance argument is still to be formalized.

H2 is the dense case. A failed matching gives rows J, blocks D and the
cells E touched by J outside D. Even after counting each of those cells at
full capacity, the total capacity falls short by at least two. Double
counting also forces at least thirteen rows, three nine-rows and two
blocks, with a lower bound on the incidence density in D.
-/

namespace OMA.R_mo_93972_R3_H2_R2
open Finset

private theorem incidence_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (J : Finset α) (S : α → Finset β) (U : Finset β)
    (deg : ∀ x, (J.filter (fun i => x ∈ S i)).card ≤ 2) :
    ∑ i ∈ J, ((S i) ∩ U).card ≤ 2 * U.card := by
  have eq (i : α) : ((S i) ∩ U).card = ∑ x ∈ U, if x ∈ S i then 1 else 0 := by
    rw [sum_boole, inter_comm]
    congr 1
  simp only [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ U, (2 : ℕ) := by
      apply sum_le_sum
      intro x _
      rw [sum_boole]
      exact deg x
    _ = _ := by simp [mul_comm]

/-- A deficient cut has many rows, with a high density of incidences in D. -/
theorem dense_cut {ℓ : ℕ} {α : Type} [DecidableEq α]
    (S : α → Finset (Fin ℓ × Fin 8)) (J : Finset α) (D : Finset (Fin ℓ))
    (E : Finset (Fin ℓ × Fin 8))
    (size : ∀ i ∈ J, 8 ≤ (S i).card ∧ (S i).card ≤ 9)
    (tr : ∀ i ∈ J, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y)
    (deg : ∀ x, (J.filter (fun i => x ∈ S i)).card ≤ 2)
    (cover : ∀ i ∈ J, ∀ x ∈ S i, x.1 ∈ D ∨ x ∈ E)
    (deficit : 4 * D.card + E.card + 2 ≤
      2 * J.card + (J.filter (fun i => (S i).card = 9)).card) :
    13 ≤ J.card ∧ 3 ≤ (J.filter (fun i => (S i).card = 9)).card ∧
    2 ≤ D.card ∧ 12 * D.card + E.card + 6 ≤
      ∑ i ∈ J, (S i ∩ (D ×ˢ (univ : Finset (Fin 8)))).card := by
  let B := D ×ˢ (univ : Finset (Fin 8))
  have count : (∑ i ∈ J, (S i).card) =
      8 * J.card + (J.filter (fun i => (S i).card = 9)).card := by
    calc
      _ = ∑ i ∈ J, (8 + if (S i).card = 9 then 1 else 0) := by
        apply sum_congr rfl
        intro i hi
        have h := size i hi
        split <;> omega
      _ = _ := by rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_comm, Nat.cast_id]
  have coverSum : (∑ i ∈ J, (S i).card) ≤
      (∑ i ∈ J, (S i ∩ B).card) + ∑ i ∈ J, (S i ∩ E).card := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    refine (card_le_card ?_).trans (card_union_le (S i ∩ B) (S i ∩ E))
    intro x hx
    rcases cover i hi x hx with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_product.mpr ⟨h, mem_univ _⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have block := incidence_bound J S B deg
  have outside := incidence_bound J S E deg
  have cap : B.card = D.card * 8 := by simp [B]
  have unique : (∑ i ∈ J, (S i ∩ B).card) ≤ J.card * D.card := by
    calc
      _ ≤ ∑ _i ∈ J, D.card := by
        apply sum_le_sum
        intro i hi
        apply card_le_card_of_injOn Prod.fst
        · exact fun _ hx => (mem_product.mp (mem_inter.mp hx).2).1
        · intro x hx y hy h
          exact tr i hi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 h
      _ = _ := by simp
  have nine := card_filter_le J (fun i => (S i).card = 9)
  have lower : 12 * D.card + E.card + 6 ≤ ∑ i ∈ J, (S i ∩ B).card := by omega
  refine ⟨?_, by omega, by omega, lower⟩
  by_contra! h
  have := Nat.mul_le_mul_right D.card (show J.card ≤ 12 by omega)
  omega

private theorem match_or_cut {ℓ : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (S : α → Finset (Fin ℓ × Fin 8)) :
    (∃ f : ((Σ i : α, Fin (2 + if (S i).card = 9 then 1 else 0)) ⊕
        (Fin ℓ × Fin 4)) → Option (Fin ℓ × Fin 8),
      Function.Injective f ∧
      (∀ i k, f (.inl ⟨i,k⟩) = none ∨ ∃ x ∈ S i, f (.inl ⟨i,k⟩) = some x) ∧
      ∀ b k, ∃ y, f (.inr (b,k)) = some (b,y)) ∨
    ∃ (J : Finset α) (D : Finset (Fin ℓ)),
      4 * D.card + ((J.biUnion S) \ (D ×ˢ (univ : Finset (Fin 8)))).card + 2 ≤
        2 * J.card + (J.filter (fun i => (S i).card = 9)).card := by
  let d (i : α) := 2 + if (S i).card = 9 then 1 else 0
  let N : ((Σ i : α, Fin (d i)) ⊕ (Fin ℓ × Fin 4)) → Finset (Option (Fin ℓ × Fin 8))
    | .inl t => insert none ((S t.1).image some)
    | .inr t => (({t.1} : Finset (Fin ℓ)) ×ˢ (univ : Finset (Fin 8))).image some
  by_cases h : ∀ T : Finset ((Σ i : α, Fin (d i)) ⊕ (Fin ℓ × Fin 4)), T.card ≤ (T.biUnion N).card
  · left
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp h
    refine ⟨f, inj, ?_, ?_⟩
    · intro i k
      simpa [N, eq_comm] using hf (.inl ⟨i,k⟩)
    · intro b k
      have hbk := hf (.inr (b,k))
      simp [N] at hbk
      simpa [eq_comm] using hbk
  right
  push Not at h
  obtain ⟨T, bad⟩ := h
  let J := T.toLeft.image Sigma.fst
  let D := T.toRight.image Prod.fst
  let B := D ×ˢ (univ : Finset (Fin 8))
  have rows : T.toLeft.card ≤ 2 * J.card + (J.filter (fun i => (S i).card = 9)).card := by
    have sub : T.toLeft ⊆ J.sigma (fun i => (univ : Finset (Fin (d i)))) :=
      fun t ht => mem_sigma.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩
    refine (card_le_card sub).trans_eq ?_
    rw [card_sigma]
    simp only [card_univ, Fintype.card_fin, d, sum_add_distrib, sum_const,
      smul_eq_mul, sum_boole, Nat.cast_id, mul_comm J.card]
  have blocks : T.toRight.card ≤ D.card * 4 := by
    have sub : T.toRight ⊆ D ×ˢ (univ : Finset (Fin 4)) :=
      fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩
    exact (card_le_card sub).trans_eq (by simp)
  have total := @card_toLeft_add_card_toRight _ _ T
  have sub : ((J.biUnion S) ∪ B).image some ⊆ T.biUnion N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,hi,hm⟩ := mem_biUnion.mp h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨.inl t, mem_toLeft.mp ht,
        mem_insert_of_mem (mem_image_of_mem _ hm)⟩
    · obtain ⟨t,ht,he⟩ := mem_image.mp (mem_product.mp h).1
      refine mem_biUnion.mpr ⟨.inr t, mem_toRight.mp ht, ?_⟩
      exact mem_image_of_mem _ (mem_product.mpr ⟨mem_singleton.mpr he.symm, mem_univ _⟩)
  have img : ((J.biUnion S ∪ B).image some).card = (J.biUnion S ∪ B).card :=
    card_image_of_injective _ (fun _ _ he => Option.some.inj he)
  have full : B.card = D.card * 8 := by simp [B]
  have eq := card_sdiff_add_card (J.biUnion S) B
  rcases J.eq_empty_or_nonempty with hj | ⟨i,hi⟩
  · have z : J.card = 0 := by simp [hj]
    have := card_filter_le J (fun i => (S i).card = 9)
    have := card_le_card sub
    omega
  · have extra : none ∈ T.biUnion N := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨.inl t, mem_toLeft.mp ht, mem_insert_self _ _⟩
    have bigger : (((J.biUnion S) ∪ B).image some).card < (T.biUnion N).card := by
      apply card_lt_card
      exact ⟨sub, fun h => (show none ∉ ((J.biUnion S) ∪ B).image some by simp) (h extra)⟩
    refine ⟨J,D,?_⟩
    change 4 * D.card + ((J.biUnion S) \ B).card + 2 ≤ _
    omega

/-- Signed avoidance with distinct marked cells. No degree bound is
needed for this part. The right summand consists of the four reserves. -/
def H1 : Prop :=
  ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r)),
    (∀ i ∈ I, 8 ≤ (S i).card ∧ (S i).card ≤ 9) →
    (∀ i ∈ I, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∃ f : ((Σ i : I, Fin (2 + if (S i).card = 9 then 1 else 0)) ⊕
        (Fin ℓ × Fin 4)) → Option (Fin ℓ × Fin 8),
      Function.Injective f ∧
      (∀ i k, f (.inl ⟨i,k⟩) = none ∨ ∃ x ∈ S i, f (.inl ⟨i,k⟩) = some x) ∧
      ∀ b k, ∃ y, f (.inr (b,k)) = some (b,y)) →
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i ∈ I, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3

/-- Color the entire instance when it contains a dense obstruction.
All rows in I still have to be satisfied, including those outside J. -/
def H2 : Prop :=
  ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r)),
    (∀ i ∈ I, 8 ≤ (S i).card ∧ (S i).card ≤ 9) →
    (∀ i ∈ I, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∀ v, (I.filter (fun i => v ∈ S i)).card ≤ 2) →
    (∃ j : Fin ℓ, 4 < (univ.filter (fun k : Fin 8 =>
      ∃ i ∈ I, (j,k) ∈ S i)).card) →
    (∃ (J : Finset I) (D : Finset (Fin ℓ)),
      let B := D ×ˢ (univ : Finset (Fin 8))
      let E := (J.biUnion (fun i : I => S i.val)) \ B
      let n := (J.filter (fun i : I => (S i.val).card = 9)).card
      13 ≤ J.card ∧ 3 ≤ n ∧ 2 ≤ D.card ∧
      4 * D.card + E.card + 2 ≤ 2 * J.card + n ∧
      12 * D.card + E.card + 6 ≤ ∑ i ∈ J, (S i.val ∩ B).card) →
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i ∈ I, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3

theorem main : H1 → H2 → OMA.R_mo_93972_R3.H2 := by
  intro marked dense ℓ r S I size tr deg used
  let T (i : I) := S i
  rcases match_or_cut T with h | ⟨J,D,bad⟩
  · exact marked ℓ r S I size tr h
  apply dense ℓ r S I size tr deg used
  let E := (J.biUnion T) \ (D ×ˢ (univ : Finset (Fin 8)))
  have degJ (x) : (J.filter (fun i => x ∈ T i)).card ≤ 2 := by
    refine (card_le_card_of_injOn (fun i : I => i.val) ?_ ?_).trans (deg x)
    · exact fun i hi => mem_filter.mpr ⟨i.property, (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have cover (i) (hi : i ∈ J) (x) (hx : x ∈ T i) : x.1 ∈ D ∨ x ∈ E := by
    by_cases h : x.1 ∈ D
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,
        fun hm => h (mem_product.mp hm).1⟩)
  obtain ⟨rows,nines,blocks,load⟩ := dense_cut T J D E
    (fun i _ => size i i.property) (fun i _ => tr i i.property) degJ cover bad
  exact ⟨J,D,rows,nines,blocks,bad,load⟩

end OMA.R_mo_93972_R3_H2_R2

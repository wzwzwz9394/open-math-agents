import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H4.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H4
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

/- Given two disjoint independent nine-sets, every one of the
   five remaining vertices hits each set at least four times.
   A third row rules out an edge between two remaining vertices.
   The two sides have between five and eight active vertices (H1).

   Without disjoint nine-sets, every independent nine-set avoids
   all degree-nine vertices. We prove intersection inequalities
   for families of maximum independent sets, a Hall inequality for
   exclusive neighbors, and a restriction on four degree-eight
   vertices with identical neighborhoods using weighted cut gains.

   Choose two degree-nine vertices with maximum separation k,
   measured by the number of exclusive neighbors on one side.
   For k positive, H2 handles k at most two and part of k = 3.
   H3 handles the rest up to k = 8. For k zero, all degree-nine
   vertices have the same neighbors. There are at most three such
   vertices and we derive gain bounds on the remaining graph (H4). -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (X Y R : Finset (Fin 23)),
    let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let touch (A : Finset (Fin 23)) := A.filter fun x => 0 < s x
    F.CliqueFree 3 → 88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 99 →
    (∀ x, F.degree x ≤ 9) → (∀ I, ind I → I.card ≤ 9) →
    Disjoint X Y → R = (X ∪ Y)ᶜ → X.card = 9 → Y.card = 9 → R.card = 5 →
    ind X → ind Y → ind R →
    (∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ X).card) →
    (∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ Y).card) →
    (5 ≤ (touch X).card ∧ (touch X).card ≤ 8) →
    (5 ≤ (touch Y).card ∧ (touch Y).card ≤ 8) →
    (∀ U ⊆ X, ∀ T ⊆ Y,
      20 ≤ (∑ z ∈ U, (F.neighborFinset z ∩ T).card) +
        (∑ z ∈ X \ U, (F.neighborFinset z ∩ (Y \ T)).card) +
        (∑ z ∈ X \ U, s z) + (∑ z ∈ Y \ T, s z)) →
    False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (H : Finset (Fin 23)) (u v : Fin 23),
    let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
    let excl (a b : Fin 23) := F.neighborFinset a \ F.neighborFinset b
    let k := (excl u v).card
    F.CliqueFree 3 → 88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 96 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I, ind I → I.card ≤ 9) →
    (∀ I J, ind I → ind J → I.card = 9 → J.card = 9 → ¬ Disjoint I J) →
    (∀ x, x ∈ H ↔ F.degree x = 9) → ind H → (∀ x ∈ Hᶜ, F.degree x ≤ 8) →
    9 * H.card + 20 ≤ F.edgeFinset.card → 2 * F.edgeFinset.card ≤ 184 + H.card →
    (∀ I, ind I → I.card = 9 → I ⊆ Hᶜ) →
    (∀ I, ind I → I.card = 9 → ∀ B ⊆ I, B.Nonempty → (∀ x ∈ B, F.degree x = 8) →
      16 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
        (Iᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card) →
    (∀ T ⊆ Hᶜ, ind T → ∀ K ⊆ H, K.Nonempty → (∀ x ∈ T, ∀ v ∈ K, ¬ F.Adj x v) →
      T.card + K.card ≤ 8) →
    ((F.edgeFinset.card ≤ 91 ∨ H.card ≤ 2) → ∀ J I : Finset (Fin 23), J.card = 4 → I.card = 8 →
      (∀ x ∈ J, F.neighborFinset x = I) → False) →
    H.card ≤ 8 → u ∈ H → v ∈ H → u ≠ v →
    (∀ a ∈ H, ∀ b ∈ H, (excl a b).card ≤ k) →
    (∀ B ⊆ H, B.Nonempty →
      18 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
        (Hᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card) →
    (∀ a ∈ H, ∀ b ∈ H,
      8 * (excl a b).card + F.edgeFinset.card ≤
        92 + H.card + 2 * ∑ x ∈ excl a b, (F.neighborFinset x ∩ excl b a).card) →
    (∀ a ∈ H, ∀ b ∈ H, ∀ T ⊆ excl a b,
      T.card ≤ (excl b a ∩ T.biUnion (fun x => F.neighborFinset x)).card) →
    1 ≤ k → (k ≤ 2 ∨ (k = 3 ∧ (5 ≤ H.card ∨ 91 ≤ F.edgeFinset.card))) →
    False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (H : Finset (Fin 23)) (u v : Fin 23),
    let ind (A : Finset (Fin 23)) := ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y
    let excl (a b : Fin 23) := F.neighborFinset a \ F.neighborFinset b
    let k := (excl u v).card
    F.CliqueFree 3 → 88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 96 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I, ind I → I.card ≤ 9) →
    (∀ I J, ind I → ind J → I.card = 9 → J.card = 9 → ¬ Disjoint I J) →
    (∀ x, x ∈ H ↔ F.degree x = 9) → ind H → (∀ x ∈ Hᶜ, F.degree x ≤ 8) →
    9 * H.card + 20 ≤ F.edgeFinset.card → 2 * F.edgeFinset.card ≤ 184 + H.card →
    (∀ I, ind I → I.card = 9 → I ⊆ Hᶜ) →
    (∀ I, ind I → I.card = 9 → ∀ B ⊆ I, B.Nonempty → (∀ x ∈ B, F.degree x = 8) →
      16 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
        (Iᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card) →
    (∀ T ⊆ Hᶜ, ind T → ∀ K ⊆ H, K.Nonempty → (∀ x ∈ T, ∀ v ∈ K, ¬ F.Adj x v) →
      T.card + K.card ≤ 8) →
    ((F.edgeFinset.card ≤ 91 ∨ H.card ≤ 2) → ∀ J I : Finset (Fin 23), J.card = 4 → I.card = 8 →
      (∀ x ∈ J, F.neighborFinset x = I) → False) →
    H.card ≤ 8 → u ∈ H → v ∈ H → u ≠ v →
    (∀ a ∈ H, ∀ b ∈ H, (excl a b).card ≤ k) →
    (∀ B ⊆ H, B.Nonempty →
      18 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
        (Hᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card) →
    (∀ a ∈ H, ∀ b ∈ H,
      8 * (excl a b).card + F.edgeFinset.card ≤
        92 + H.card + 2 * ∑ x ∈ excl a b, (F.neighborFinset x ∩ excl b a).card) →
    (∀ a ∈ H, ∀ b ∈ H, ∀ T ⊆ excl a b,
      T.card ≤ (excl b a ∩ T.biUnion (fun x => F.neighborFinset x)).card) →
    3 ≤ k → k ≤ 8 → (k = 3 → H.card ≤ 4 ∧ F.edgeFinset.card ≤ 90) →
    False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (H A R : Finset (Fin 23)),
    let ind (B : Finset (Fin 23)) := ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y
    let t (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let g := F.edgeFinset.card - ((∑ x ∈ A, F.degree x) + 20)
    F.CliqueFree 3 → 88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 96 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I, ind I → I.card ≤ 9) →
    (∀ I J, ind I → ind J → I.card = 9 → J.card = 9 → ¬ Disjoint I J) →
    (∀ x, x ∈ H ↔ F.degree x = 9) → ind H → (∀ x ∈ Hᶜ, F.degree x ≤ 8) →
    9 * H.card + 20 ≤ F.edgeFinset.card → 2 * F.edgeFinset.card ≤ 184 + H.card →
    (∀ I, ind I → I.card = 9 → I ⊆ Hᶜ) →
    (∀ I, ind I → I.card = 9 → ∀ B ⊆ I, B.Nonempty → (∀ x ∈ B, F.degree x = 8) →
      16 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
        (Iᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card) →
    (∀ T ⊆ Hᶜ, ind T → ∀ K ⊆ H, K.Nonempty → (∀ x ∈ T, ∀ v ∈ K, ¬ F.Adj x v) →
      T.card + K.card ≤ 8) →
    ((F.edgeFinset.card ≤ 91 ∨ H.card ≤ 2) → ∀ J I : Finset (Fin 23), J.card = 4 → I.card = 8 →
      (∀ x ∈ J, F.neighborFinset x = I) → False) →
    1 ≤ H.card → H.card ≤ 3 → F.edgeFinset.card ≤ 93 →
    (∀ x ∈ H, F.neighborFinset x = A) →
    ind A → A.card = 9 → R = (A ∪ H)ᶜ → R.card + H.card = 14 →
    (∀ x ∈ R, 1 ≤ (F.neighborFinset x ∩ A).card ∧ 1 ≤ t x) →
    (∀ x, t x + H.card ≤ 8) →
    (∑ x ∈ A, F.degree x) + 20 + g = F.edgeFinset.card →
    (∑ x ∈ R, t x) = 40 + 2 * g →
    (∑ x ∈ R, F.degree x) + 9 * H.card = F.edgeFinset.card + 20 + g →
    (∀ T ⊆ R, ind T → (∑ x ∈ T, (2 * t x - F.degree x)) ≤ g) →
    (∑ x ∈ R, t x * (2 * t x - F.degree x)) ≤ R.card * g →
    False

lemma four_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (X Y : Finset (Fin 23)) (d : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (sz : X.card + Y.card = 18)
    (r : Fin 23) (hr : r ∈ (X ∪ Y)ᶜ) : 4 ≤ (F.neighborFinset r ∩ X).card := by
  have nr := mem_compl.mp hr
  have rX : Disjoint {r} X := disjoint_singleton_left.mpr fun h => nr (mem_union_left _ h)
  have rY : Disjoint {r} Y := disjoint_singleton_left.mpr fun h => nr (mem_union_right _ h)
  have dy := disjoint_union_left.mpr ⟨rY,d⟩
  have win := pinned F bad _ _ dy
  have ri : ∀ i ∈ ({r} : Finset (Fin 23)), ∀ j ∈ ({r} : Finset (Fin 23)), ¬ F.Adj i j := by
    simp
  rw [inside_join F _ _ rX, inside_zero F _ ri, inside_zero F X xi, inside_zero F Y yi,
    sum_singleton] at win
  have bound : (∑ z ∈ (({r} ∪ X) ∪ Y)ᶜ, F.degree z / 2) ≤
      ∑ _z ∈ (({r} ∪ X) ∪ Y)ᶜ, 4 := by
    refine sum_le_sum fun z _ => ?_
    have := top z
    omega
  rw [sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    card_union_of_disjoint dy, card_union_of_disjoint rX, card_singleton] at bound
  omega

lemma three_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (z : Fin 23) :
    (F.neighborFinset z ∩ X).card + (F.neighborFinset z ∩ Y).card +
      (F.neighborFinset z ∩ R).card = F.degree z := by
  have split := card_inter_add_card_sdiff (F.neighborFinset z) (X ∪ Y)
  rw [sdiff_eq_inter_compl,← r,card_neighborFinset_eq_degree,inter_union_distrib_left,
    card_union_of_disjoint (d.mono inter_subset_right inter_subset_right)] at split
  exact split

lemma sum_two_parts (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) :
    let E := ∑ x ∈ X, (F.neighborFinset x ∩ Y).card
    2 * F.edgeFinset.card + (∑ z ∈ R, (F.neighborFinset z ∩ R).card) =
      2 * E + 2 * (∑ z ∈ R, F.degree z) := by
  let S := X ∪ Y
  have budget := sum_add_sum_compl (X ∪ Y) (fun x => F.degree x)
  rw [← r,F.sum_degrees_eq_twice_card_edges] at budget
  have split (A : Finset (Fin 23)) :
      (∑ z ∈ A, (F.neighborFinset z ∩ S).card) +
        (∑ z ∈ A, (F.neighborFinset z ∩ R).card) = ∑ z ∈ A, F.degree z := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [S]
    rw [r,← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  have sides := split S
  have rest := split R
  rw [sum_flip F S R] at sides
  dsimp only [S] at sides rest
  rw [inside_join F X Y d,inside_zero F X xi,inside_zero F Y yi] at sides
  dsimp only
  omega

/- In the presence of two adjacent exterior vertices a and b,
   each forbids a four by four rectangle of edges between the sides.
   A third exterior vertex z rules out additional pairs. -/
lemma missing_block (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (X Y : Finset (Fin 23)) (ys : Y.card = 9)
    (a b z : Fin 23) (ab : F.Adj a b)
    (ax : (F.neighborFinset a ∩ X).card = 4)
    (ay : (F.neighborFinset a ∩ Y).card = 4) :
    let A := F.neighborFinset a ∩ X
    (∑ x ∈ A, (F.neighborFinset x ∩ Y).card) +
      (F.neighborFinset z ∩ A).card *
      (F.neighborFinset z ∩ (F.neighborFinset b ∩ Y)).card ≤ 20 := by
  intro A
  let T := F.neighborFinset z ∩ (F.neighborFinset b ∩ Y)
  let hit (x : Fin 23) := if x ∈ F.neighborFinset z then T.card else 0
  have bound : (∑ x ∈ A, ((F.neighborFinset x ∩ Y).card + hit x)) ≤ ∑ _x ∈ A, 5 := by
    refine sum_le_sum fun x hx => ?_
    have e := (F.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    have d := disj_edge F tf e
    dsimp only [hit]
    split
    · rename_i h
      have zx := (F.mem_neighborFinset _ _).mp h
      have u : Disjoint (F.neighborFinset a ∩ Y) T :=
        (disj_edge F tf ab).mono inter_subset_left fun _ m => (mem_inter.mp (mem_inter.mp m).2).1
      have p : Disjoint (F.neighborFinset x ∩ Y) ((F.neighborFinset a ∩ Y) ∪ T) :=
        disjoint_union_right.mpr ⟨d.symm.mono inter_subset_left inter_subset_left,
          (disj_edge F tf zx).symm.mono inter_subset_left inter_subset_left⟩
      have t : T ⊆ Y := fun _ m => (mem_inter.mp (mem_inter.mp m).2).2
      have sub : (F.neighborFinset x ∩ Y) ∪ ((F.neighborFinset a ∩ Y) ∪ T) ⊆ Y :=
        union_subset inter_subset_right (union_subset inter_subset_right t)
      have c := card_le_card sub
      rw [card_union_of_disjoint p,card_union_of_disjoint u] at c
      omega
    · have := meet_bound F tf Y e
      omega
  have same : (∑ x ∈ A, hit x) = (F.neighborFinset z ∩ A).card * T.card := by
    dsimp only [hit]
    have eq : (A.filter fun x => x ∈ F.neighborFinset z) = F.neighborFinset z ∩ A := by
      ext x
      simp only [mem_filter,mem_inter]
      exact and_comm
    rw [← sum_filter,sum_const,smul_eq_mul,eq]
  change A.card = 4 at ax
  rw [sum_add_distrib,same,sum_const,smul_eq_mul,ax] at bound
  exact bound

lemma missed_edges (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (X Y : Finset (Fin 23)) (xs : X.card = 9) (ys : Y.card = 9)
    (a b z : Fin 23) (ab : F.Adj a b)
    (ax : (F.neighborFinset a ∩ X).card = 4)
    (ay : (F.neighborFinset a ∩ Y).card = 4)
    (bx : (F.neighborFinset b ∩ X).card = 4)
    (by' : (F.neighborFinset b ∩ Y).card = 4) :
    let f (u : Fin 23) (S : Finset (Fin 23)) :=
      (F.neighborFinset z ∩ (F.neighborFinset u ∩ S)).card
    (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) +
        f a X * f b Y + f b X * f a Y ≤ 49 := by
  let A := F.neighborFinset a ∩ X
  let B := F.neighborFinset b ∩ X
  have dis : Disjoint A B := (disj_edge F tf ab).mono inter_subset_left inter_subset_left
  have sub : A ∪ B ⊆ X := union_subset inter_subset_right inter_subset_right
  have one := missing_block F tf X Y ys a b z ab ax ay
  have two := missing_block F tf X Y ys b a z ab.symm bx by'
  have spare : (∑ x ∈ X \ (A ∪ B), (F.neighborFinset x ∩ Y).card) ≤
      ∑ _x ∈ X \ (A ∪ B), 9 := by
    refine sum_le_sum fun x _ => ?_
    exact (card_le_card inter_subset_right).trans_eq ys
  have sum := sum_sdiff sub (f := fun x => (F.neighborFinset x ∩ Y).card)
  rw [sum_union dis] at sum
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_union_of_disjoint dis] at spare
  dsimp only [A,B] at sum spare
  dsimp only
  omega

lemma eight_extra (i j k l : ℕ)
    (one : 4 ≤ i+j) (two : 4 ≤ k+l)
    (left : 3 ≤ i+k) (right : 3 ≤ j+l) : 8 ≤ i*l+k*j := by
  have small (a b c d : ℕ) (ab : 4 ≤ a+b) (cd : 4 ≤ c+d) (ac : 3 ≤ a+c)
      (w : a ≤ 1) : 8 ≤ a*d+c*b := by
    by_cases h : 3 ≤ c
    · have lo : 3*3 ≤ c*b := Nat.mul_le_mul h (by omega)
      omega
    have low : 1*2 ≤ a*d := Nat.mul_le_mul (by omega) (by omega)
    have mid : 2*3 ≤ c*b := Nat.mul_le_mul (by omega) (by omega)
    omega
  by_cases a : i ≤ 1
  · exact small i j k l one two left a
  by_cases b : j ≤ 1
  · have := small j i l k (by omega) (by omega) right b
    rwa [mul_comm j,mul_comm l,add_comm] at this
  have h : 4*2 ≤ i*l+k*j := calc
    _ ≤ (k+l)*2 := Nat.mul_le_mul_right _ two
    _ = 2*l+k*2 := by rw [add_mul,mul_comm l,add_comm]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  exact h

lemma shared_column (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (X : Finset (Fin 23)) (xs : X.card = 9)
    (a b z : Fin 23) (ab : F.Adj a b)
    (ax : (F.neighborFinset a ∩ X).card = 4)
    (bx : (F.neighborFinset b ∩ X).card = 4)
    (zx : 4 ≤ (F.neighborFinset z ∩ X).card) :
    3 ≤ (F.neighborFinset z ∩ (F.neighborFinset a ∩ X)).card +
      (F.neighborFinset z ∩ (F.neighborFinset b ∩ X)).card := by
  let A := F.neighborFinset a ∩ X
  let B := F.neighborFinset b ∩ X
  have dis : Disjoint A B := (disj_edge F tf ab).mono inter_subset_left inter_subset_left
  have sub : A ∪ B ⊆ X := union_subset inter_subset_right inter_subset_right
  have u := card_union_add_card_inter (F.neighborFinset z ∩ X) (A ∪ B)
  have size := card_le_card (union_subset (show F.neighborFinset z ∩ X ⊆ X from
    inter_subset_right) sub)
  have eq : (F.neighborFinset z ∩ X) ∩ (A ∪ B) = F.neighborFinset z ∩ (A ∪ B) := by
    rw [inter_assoc, inter_eq_right.mpr sub]
  have sep : Disjoint (F.neighborFinset z ∩ A) (F.neighborFinset z ∩ B) :=
    dis.mono inter_subset_right inter_subset_right
  rw [eq,inter_union_distrib_left,card_union_of_disjoint sep,card_union_of_disjoint dis] at u
  dsimp only [A,B] at u size
  omega

lemma degree_if_pair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ z, F.degree z ≤ 9)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (a b : Fin 23) (hb : b ∈ R) (ab : F.Adj a b)
    (ax : 4 ≤ (F.neighborFinset a ∩ X).card)
    (ay : 4 ≤ (F.neighborFinset a ∩ Y).card) :
    F.degree a = 9 ∧ (F.neighborFinset a ∩ X).card = 4 ∧
    (F.neighborFinset a ∩ Y).card = 4 ∧ (F.neighborFinset a ∩ R) = {b} := by
  have mem : b ∈ F.neighborFinset a ∩ R := mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr ab,hb⟩
  have ne := card_pos.mpr ⟨b,mem⟩
  have split := three_count F X Y R d r a
  have := top a
  refine ⟨by omega,by omega,by omega,?_⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr mem)
  rw [card_singleton]
  omega

lemma shared_row (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (a b z : Fin 23) (ar : F.neighborFinset a ∩ R = {b})
    (zb : ¬ F.Adj z b) (h : 4 ≤ (F.neighborFinset z ∩ F.neighborFinset a).card) :
    4 ≤ (F.neighborFinset z ∩ (F.neighborFinset a ∩ X)).card +
      (F.neighborFinset z ∩ (F.neighborFinset a ∩ Y)).card := by
  let W := F.neighborFinset z ∩ F.neighborFinset a
  have sub : W ⊆ X ∪ Y := by
    intro w hw
    by_contra no
    have hr : w ∈ R := by rw [r]; exact mem_compl.mpr no
    have e : w ∈ F.neighborFinset a ∩ R := mem_inter.mpr ⟨(mem_inter.mp hw).2,hr⟩
    rw [ar,mem_singleton] at e
    exact zb (e ▸ (F.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
  have card : W.card = (W ∩ X).card + (W ∩ Y).card := by
    have eq := inter_eq_left.mpr sub
    rw [inter_union_distrib_left] at eq
    exact (congrArg card eq).symm.trans (card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right))
  dsimp only [W] at card
  rw [inter_assoc,inter_assoc] at card
  exact h.trans_eq card

lemma five_independent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (xs : X.card = 9) (ys : Y.card = 9) :
    ∀ a ∈ R, ∀ b ∈ R, ¬ F.Adj a b := by
  intro a ha b hb ab
  have size : R.card = 5 := by rw [r,card_compl,Fintype.card_fin,card_union_of_disjoint d,xs,ys]
  have first (v) (hv : v ∈ R) : 4 ≤ (F.neighborFinset v ∩ X).card :=
    four_hits F bad top X Y d xi yi (by omega) v (r ▸ hv)
  have last (v) (hv : v ∈ R) : 4 ≤ (F.neighborFinset v ∩ Y).card :=
    four_hits F bad top Y X d.symm yi xi (by omega) v (by rw [union_comm,← r]; exact hv)
  obtain ⟨da,ax,ay,ar⟩ :=
    degree_if_pair F top X Y R d r a b hb ab (first a ha) (last a ha)
  obtain ⟨db,bx,by',br⟩ :=
    degree_if_pair F top X Y R d r b a ha ab.symm (first b hb) (last b hb)
  have nz : 0 < (R \ {a,b}).card := by
    have sub : ({a,b} : Finset (Fin 23)) ⊆ R :=
      insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
    rw [card_sdiff_of_subset sub,card_insert_of_notMem (by simpa using ab.ne),
      card_singleton,size]
    decide
  obtain ⟨z,hz⟩ := card_pos.mp nz
  obtain ⟨zr,ne⟩ := mem_sdiff.mp hz
  have miss (v w : Fin 23) (h : F.neighborFinset v ∩ R = {w}) (neq : z ≠ w) :
      ¬ F.Adj z v := by
    intro e
    have q : z ∈ F.neighborFinset v ∩ R :=
      mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e.symm,zr⟩
    rw [h,mem_singleton] at q
    exact neq q
  have za := miss a b ar (fun eq => ne (mem_insert_of_mem (mem_singleton.mpr eq)))
  have zb := miss b a br (fun eq => ne (mem_insert.mpr (.inl eq)))
  have hit (u v : Fin 23) (uv : F.Adj u v) (du : F.degree u = 9) (dv : F.degree v = 9)
      (zu : ¬ F.Adj z u) (zv : ¬ F.Adj z v) :
      4 ≤ (F.neighborFinset z ∩ F.neighborFinset u).card := by
    refine four_hits F bad top _ _ (disj_edge F tf uv) (independent_neighbors F tf u)
      (independent_neighbors F tf v) ?_ z ?_
    · rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,du,dv]
    exact mem_compl.mpr fun h => (mem_union.mp h).elim
      (fun h => zu ((F.mem_neighborFinset _ _).mp h).symm)
      (fun h => zv ((F.mem_neighborFinset _ _).mp h).symm)
  have rowA := shared_row F X Y R d r a b z ar zb (hit a b ab da db za zb)
  have rowB := shared_row F X Y R d r b a z br za (hit b a ab.symm db da zb za)
  have colX := shared_column F tf X xs a b z ab ax bx (first z zr)
  have colY := shared_column F tf Y ys a b z ab ay by' (last z zr)
  have diag := eight_extra _ _ _ _ rowA rowB colX colY
  have count := missed_edges F tf X Y xs ys a b z ab ax ay bx by'
  have all := sum_two_parts F X Y R d r xi yi
  have cap : (∑ z ∈ R, F.degree z) ≤ ∑ _x ∈ R, 9 := sum_le_sum fun x _ => top x
  rw [sum_const,smul_eq_mul,size] at cap
  dsimp only at count
  omega

lemma meet_many (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (Y : Finset (Fin 23)) (a b z : Fin 23) (za : F.Adj z a) (zb : F.Adj z b) :
    (F.neighborFinset z ∩ Y).card +
      ((F.neighborFinset a ∩ Y) ∪ (F.neighborFinset b ∩ Y)).card ≤ Y.card := by
  have dis : Disjoint (F.neighborFinset z ∩ Y)
      ((F.neighborFinset a ∩ Y) ∪ (F.neighborFinset b ∩ Y)) :=
    disjoint_union_right.mpr ⟨(disj_edge F tf za).mono inter_subset_left inter_subset_left,
      (disj_edge F tf zb).mono inter_subset_left inter_subset_left⟩
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_right
    (union_subset inter_subset_right inter_subset_right))

lemma charge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (X Y R : Finset (Fin 23))
    (xs : X.card = 9) (ys : Y.card = 9)
    (many : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ Y).card)
    (active : ∀ x ∈ X, 0 < (F.neighborFinset x ∩ R).card)
    (T : Finset (Fin 23)) (sub : T ⊆ X) (c : ℕ)
    (loss : ∀ x ∈ T, (F.neighborFinset x ∩ Y).card + c ≤ 5) :
    (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) + T.card * c ≤ 45 := by
  have cap (x) (hx : x ∈ X) : (F.neighborFinset x ∩ Y).card ≤ 5 := by
    obtain ⟨z,hz⟩ := card_pos.mp (active x hx)
    have h := meet_bound F tf Y ((F.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
    have := many z (mem_inter.mp hz).2
    omega
  have cost : (∑ x ∈ T, ((F.neighborFinset x ∩ Y).card + c)) ≤ ∑ _x ∈ T, 5 :=
    sum_le_sum loss
  have rem : (∑ x ∈ X \ T, (F.neighborFinset x ∩ Y).card) ≤ ∑ _x ∈ X \ T, 5 :=
    sum_le_sum fun x hx => cap x (mem_sdiff.mp hx).1
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at cost
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at rem
  have eq := sum_sdiff sub (f := fun x => (F.neighborFinset x ∩ Y).card)
  have := card_le_card sub
  omega

lemma all_touched_budget (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (xs : X.card = 9) (ys : Y.card = 9)
    (ri : ∀ a ∈ R, ∀ b ∈ R, ¬ F.Adj a b)
    (manyX : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ X).card)
    (many : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ Y).card)
    (active : ∀ x ∈ X, 0 < (F.neighborFinset x ∩ R).card) :
    let E := ∑ x ∈ X, (F.neighborFinset x ∩ Y).card
    43 ≤ E ∧ E ≤ 45 ∧ F.edgeFinset.card ≤ 90 ∧
    (∀ a ∈ R, (F.neighborFinset a ∩ Y).card = 4) ∧
    F.edgeFinset.card = E + 20 + ∑ a ∈ R, (F.neighborFinset a ∩ X).card ∧
    (∑ x ∈ X, F.degree x) + 20 = F.edgeFinset.card := by
  intro E
  have rs : R.card = 5 := by rw [r,card_compl,Fintype.card_fin,card_union_of_disjoint d,xs,ys]
  have budget := sum_two_parts F X Y R d r xi yi
  dsimp only at budget
  rw [inside_zero F R ri] at budget
  have cap : (∑ z ∈ R, F.degree z) ≤ ∑ _x ∈ R, 9 := sum_le_sum fun x _ => top x
  rw [sum_const,smul_eq_mul,rs] at cap
  have ub : E ≤ 45 := by
    have := charge F tf X Y R xs ys many active ∅ (empty_subset _) 0
      (fun x hx => False.elim (notMem_empty _ hx))
    simpa only [mul_zero,add_zero] using this
  have lb : 43 ≤ E := by omega
  have four (a) (ha : a ∈ R) : (F.neighborFinset a ∩ Y).card = 4 := by
    have lower := many a ha
    by_contra fail
    have c := charge F tf X Y R xs ys many active (F.neighborFinset a ∩ X)
      inter_subset_right 1 (by
        intro x hx
        have := meet_bound F tf Y ((F.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
        omega)
    have := manyX a ha
    omega
  have sx : (∑ x ∈ R, (F.neighborFinset x ∩ X).card) +
      (∑ x ∈ R, (F.neighborFinset x ∩ Y).card) +
      (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = ∑ x ∈ R, F.degree x := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => three_count F X Y R d r x
  have sy : (∑ x ∈ R, (F.neighborFinset x ∩ Y).card) = 20 := calc
    _ = ∑ _x ∈ R, 4 := sum_congr rfl four
    _ = _ := by rw [sum_const,smul_eq_mul,rs]
  rw [sy,inside_zero F R ri] at sx
  have wx : (∑ x ∈ X, (F.neighborFinset x ∩ X).card) + E +
      (∑ x ∈ X, (F.neighborFinset x ∩ R).card) = ∑ x ∈ X, F.degree x := by
    dsimp only [E]
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => three_count F X Y R d r x
  rw [inside_zero F X xi,sum_flip F X R] at wx
  exact ⟨lb,ub,by omega,four,by omega,by omega⟩

lemma heavy_pair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23))
    (xs : X.card = 9) (ys : Y.card = 9)
    (many : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ Y).card)
    (active : ∀ x ∈ X, 0 < (F.neighborFinset x ∩ R).card)
    (rs : R.card = 5)
    (five : ∀ a ∈ R, (F.neighborFinset a ∩ X).card ≤ 5)
    (m : F.edgeFinset.card = (∑ x ∈ X, (F.neighborFinset x ∩ Y).card) +
        20 + ∑ a ∈ R, (F.neighborFinset a ∩ X).card)
    (a b) (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b)
    (more : 5 ≤ ((F.neighborFinset a ∩ Y) ∪ (F.neighborFinset b ∩ Y)).card) :
    8 ≤ ((F.neighborFinset a ∩ X) ∪ (F.neighborFinset b ∩ X)).card := by
  let T := (F.neighborFinset a ∩ X) ∩ (F.neighborFinset b ∩ X)
  have st : T ⊆ X := fun _ h => (mem_inter.mp (mem_inter.mp h).1).2
  have loss := charge F tf X Y R xs ys many active T st 1 (by
    intro x hx
    have := meet_many F tf Y a b x
      ((F.mem_neighborFinset _ _).mp (mem_inter.mp (mem_inter.mp hx).1).1).symm
      ((F.mem_neighborFinset _ _).mp (mem_inter.mp (mem_inter.mp hx).2).1).symm
    omega)
  have sub : ({a,b} : Finset (Fin 23)) ⊆ R :=
    insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  have cap : (∑ x ∈ R \ {a,b}, (F.neighborFinset x ∩ X).card) ≤ ∑ _x ∈ R \ {a,b}, 5 :=
    sum_le_sum fun x hx => five x (mem_sdiff.mp hx).1
  have rest := sum_sdiff sub (f := fun x => (F.neighborFinset x ∩ X).card)
  have n : a ∉ ({b} : Finset (Fin 23)) := fun e => ne (mem_singleton.mp e)
  rw [sum_insert n,sum_singleton] at rest
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_insert_of_notMem n,
    card_singleton,rs] at cap
  have eq := card_union_add_card_inter (F.neighborFinset a ∩ X) (F.neighborFinset b ∩ X)
  dsimp only [T] at loss
  omega

lemma missing_from_some_row (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card) (hi : F.edgeFinset.card ≤ 99)
    (base : F.edgeFinset.card = 99 ∨
      (∀ a b, a ≠ b → ¬ F.Adj a b → ∃ z, F.Adj a z ∧ F.Adj b z))
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (xs : X.card = 9) (ys : Y.card = 9)
    (ri : ∀ a ∈ R, ∀ b ∈ R, ¬ F.Adj a b)
    (manyX : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ X).card)
    (many : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ Y).card) :
    ∃ x ∈ X, (F.neighborFinset x ∩ R).card = 0 := by
  by_contra! no
  have active (x) (hx : x ∈ X) : 0 < (F.neighborFinset x ∩ R).card :=
    Nat.pos_of_ne_zero (no x hx)
  obtain ⟨lb,_,small,four,m,tight⟩ :=
    all_touched_budget F tf lo top X Y R d r xi yi xs ys ri manyX many active
  have sat := base.resolve_left (by omega)
  have rs : R.card = 5 := by rw [r,card_compl,Fintype.card_fin,card_union_of_disjoint d,xs,ys]
  have five (a) (ha : a ∈ R) : (F.neighborFinset a ∩ X).card ≤ 5 := by
    have three := three_count F X Y R d r a
    have h := top a
    have := four a ha
    omega
  obtain ⟨x,hx,y,hy,xy,lx,ly⟩ := touched_edge F hi bad X Y R d r xi yi ri
  obtain ⟨a,ma⟩ := card_pos.mp lx
  obtain ⟨b,mb⟩ := card_pos.mp ly
  obtain ⟨xa,ha⟩ := mem_inter.mp ma
  obtain ⟨yb,hb⟩ := mem_inter.mp mb
  rw [mem_neighborFinset] at xa yb
  have ya : ¬ F.Adj y a := fun e => disjoint_left.mp (disj_edge F tf xy)
    ((F.mem_neighborFinset _ _).mpr xa) ((F.mem_neighborFinset _ _).mpr e)
  have ne : a ≠ b := by rintro rfl; exact ya yb
  have largeY : 5 ≤ ((F.neighborFinset a ∩ Y) ∪ (F.neighborFinset b ∩ Y)).card := by
    have sub : F.neighborFinset a ∩ Y ⊂ (F.neighborFinset a ∩ Y) ∪
        (F.neighborFinset b ∩ Y) := by
      refine ⟨subset_union_left,fun rev => ?_⟩
      have e := rev (mem_union_right _ (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr yb.symm,hy⟩))
      exact ya ((F.mem_neighborFinset _ _).mp (mem_inter.mp e).1).symm
    have := card_lt_card sub
    have c := four a ha
    omega
  have largeX := heavy_pair F tf lo X Y R xs ys many active rs five m a b ha hb ne largeY
  have sep : Disjoint (F.neighborFinset a ∩ Y) (F.neighborFinset b ∩ Y) := by
    refine disjoint_left.mpr fun w u v => ?_
    have wa := ((F.mem_neighborFinset _ _).mp (mem_inter.mp u).1).symm
    have wb := ((F.mem_neighborFinset _ _).mp (mem_inter.mp v).1).symm
    have cap := meet_many F tf X a b w wa wb
    have out : w ∈ Xᶜ := mem_compl.mpr fun e => disjoint_left.mp d e (mem_inter.mp u).2
    have profit := inside_one F bad X xi w out
    have split := card_inter_add_card_sdiff (F.neighborFinset w) X
    rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at split
    have two : ({a,b} : Finset (Fin 23)) ⊆ F.neighborFinset w ∩ Xᶜ := by
      have away : R ⊆ Xᶜ := by
        rw [r]
        exact fun _ h => mem_compl.mpr fun e => mem_compl.mp h (mem_union_left Y e)
      exact insert_subset_iff.mpr ⟨mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr wa,away ha⟩,
        singleton_subset_iff.mpr (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr wb,away hb⟩)⟩
    have c := card_le_card two
    rw [card_insert_of_notMem (by simpa using ne),card_singleton] at c
    omega
  obtain ⟨z,az,bz⟩ := sat a b ne (ri a ha b hb)
  have zy : z ∉ Y := fun hz => disjoint_left.mp sep
    (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr az,hz⟩)
    (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr bz,hz⟩)
  have zx : z ∈ X := by
    by_contra h
    refine ri a ha z ?_ az
    rw [r]
    exact mem_compl.mpr fun e => (mem_union.mp e).elim h zy
  have thin := meet_many F tf Y a b z az.symm bz.symm
  rw [card_union_of_disjoint sep,four a ha,four b hb] at thin
  have bill := charge F tf X Y R xs ys many active {z} (singleton_subset_iff.mpr zx) 4 (by
    intro w hw
    rw [mem_singleton] at hw
    subst w
    omega)
  rw [card_singleton] at bill
  omega

lemma touched_four (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (R Y : Finset (Fin 23))
    (many : ∀ r ∈ R, 4 ≤ (F.neighborFinset r ∩ Y).card)
    (z : Fin 23) (live : 0 < (F.neighborFinset z ∩ R).card) :
    let T := Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card
    (F.neighborFinset z ∩ T).card + 4 ≤ T.card := by
  intro T
  obtain ⟨r, hr⟩ := card_pos.mp live
  obtain ⟨zr,rr⟩ := mem_inter.mp hr
  have sub : F.neighborFinset r ∩ Y ⊆ F.neighborFinset r ∩ T := by
    intro w hw
    obtain ⟨rw',wy⟩ := mem_inter.mp hw
    refine mem_inter.mpr ⟨rw',mem_filter.mpr ⟨wy,card_pos.mpr ⟨r,mem_inter.mpr ⟨?_,rr⟩⟩⟩⟩
    exact (F.mem_neighborFinset w r).mpr ((F.mem_neighborFinset r w).mp rw').symm
  exact (Nat.add_le_add_left ((many r rr).trans (card_le_card sub)) _).trans
    (meet_bound F tf T ((F.mem_neighborFinset z r).mp zr))

lemma touched_range (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card) (hi : F.edgeFinset.card ≤ 99)
    (base : F.edgeFinset.card = 99 ∨
      (∀ a b, a ≠ b → ¬ F.Adj a b → ∃ z, F.Adj a z ∧ F.Adj b z))
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (xs : X.card = 9) (ys : Y.card = 9)
    (ri : ∀ a ∈ R, ∀ b ∈ R, ¬ F.Adj a b)
    (manyX : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ X).card)
    (many : ∀ a ∈ R, 4 ≤ (F.neighborFinset a ∩ Y).card) :
    let S := X.filter fun x => 0 < (F.neighborFinset x ∩ R).card
    5 ≤ S.card ∧ S.card ≤ 8 := by
  intro S
  obtain ⟨z,hz,zero⟩ :=
    missing_from_some_row F tf lo hi base bad top X Y R d r xi yi xs ys ri manyX many
  have ps : S ⊂ X := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    have := (mem_filter.mp (h hz)).2
    omega
  obtain ⟨x,hx,y,_,xy,lx,ly⟩ := touched_edge F hi bad X Y R d r xi yi ri
  have bound := touched_four F tf R X manyX y ly
  have point : 0 < (F.neighborFinset y ∩ S).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr xy.symm,
      mem_filter.mpr ⟨hx,lx⟩⟩⟩
  have := card_lt_card ps
  change (F.neighborFinset y ∩ S).card + 4 ≤ S.card at bound
  omega

lemma no_disjoint_nines (h : H1) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card) (hi : F.edgeFinset.card ≤ 99)
    (base : F.edgeFinset.card = 99 ∨
      (∀ a b, a ≠ b → ¬ F.Adj a b → ∃ z, F.Adj a z ∧ F.Adj b z))
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9) :
    ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y := by
  intro X Y xi yi xs ys d
  let R := (X ∪ Y)ᶜ
  have rs : R.card = 5 := by
    dsimp only [R]
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint d,xs,ys]
  have rev : R = (Y ∪ X)ᶜ := by rw [union_comm]
  have ri := five_independent F tf lo bad top X Y R d rfl xi yi xs ys
  have mx := four_hits F bad top X Y d xi yi (by omega)
  have my (a) (ha : a ∈ R) : 4 ≤ (F.neighborFinset a ∩ Y).card :=
    four_hits F bad top Y X d.symm yi xi (by omega) a (rev ▸ ha)
  exact h F X Y R tf lo hi top wide d rfl xs ys rs xi yi ri mx my
    (touched_range F tf lo hi base bad top X Y R d rfl xi yi xs ys ri mx my)
    (touched_range F tf lo hi base bad top Y X R d.symm rev yi xi ys xs ri my mx)
    (fun U hu T ht => parts_bound F bad X Y R d rfl xi yi ri U T hu ht)

/- The union and the common core of a nonempty family of maximum
   independent sets have combined size at least twice the maximum.
   We need this both globally and inside the complement of a nine-set. -/
lemma cover_intersection (F : SimpleGraph (Fin 23))
    (C : Finset (Fin 23)) (k : ℕ)
    (wide : ∀ I ⊆ C, (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ k)
    (A : Fin 23 → Finset (Fin 23)) (B : Finset (Fin 23)) (ne : B.Nonempty)
    (sub : ∀ i ∈ B, A i ⊆ C) (size : ∀ i ∈ B, (A i).card = k)
    (ai : ∀ i ∈ B, ∀ x ∈ A i, ∀ y ∈ A i, ¬ F.Adj x y) :
    2*k ≤ (B.biUnion A).card + (C.filter fun x => ∀ i ∈ B, x ∈ A i).card := by
  classical
  induction B using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty ne)
  | @insert i B _absent ih =>
    have here : i ∈ insert i B := mem_insert_self _ _
    have rest (j) (hj : j ∈ B) : j ∈ insert i B := mem_insert_of_mem hj
    have cap := size i here
    by_cases h : B.Nonempty
    · have before := ih h (fun j hj => sub j (rest j hj))
        (fun j hj => size j (rest j hj)) (fun j hj => ai j (rest j hj))
      let P := B.biUnion A
      let Q := C.filter fun x => ∀ j ∈ B, x ∈ A j
      let L := Q \ A i
      let J := A i ∩ P
      have dis : Disjoint L J := disjoint_left.mpr fun _ l j =>
        (mem_sdiff.mp l).2 (mem_inter.mp j).1
      have small : L ∪ J ⊆ C :=
        union_subset (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1)
          (fun _ hx => sub i here (mem_inter.mp hx).1)
      have attend (x) (hx : x ∈ L) (j) (hj : j ∈ B) : x ∈ A j :=
        (mem_filter.mp (mem_sdiff.mp hx).1).2 j hj
      have cross (x) (hx : x ∈ L) (y) (hy : y ∈ J) : ¬ F.Adj x y := by
        obtain ⟨j,hj,yj⟩ := mem_biUnion.mp (mem_inter.mp hy).2
        exact ai j (rest j hj) x (attend x hx j hj) y yj
      obtain ⟨j,hj⟩ := h
      have bound := wide (L ∪ J) small (by
        intro x hx y hy
        rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
        · exact ai j (rest j hj) x (attend x a j hj) y (attend y b j hj)
        · exact cross x a y b
        · exact fun e => cross y b x a e.symm
        exact ai i here x (mem_inter.mp a).1 y (mem_inter.mp b).1)
      rw [card_union_of_disjoint dis] at bound
      have gain := card_union_add_card_inter (A i) P
      have loss := card_inter_add_card_sdiff Q (A i)
      have eq : (C.filter fun x => ∀ j ∈ insert i B, x ∈ A j) = Q ∩ A i := by
        ext x
        simp only [Q,mem_filter,mem_inter,forall_mem_insert]
        tauto
      rw [eq,biUnion_insert]
      dsimp only [L,J] at bound
      change 2*k ≤ P.card + Q.card at before
      change 2*k ≤ (A i ∪ P).card + (Q ∩ A i).card
      omega
    · have e := not_nonempty_iff_eq_empty.mp h
      subst B
      have inc := sub i here
      have eq : (C.filter fun x => x ∈ A i) = A i := by
        ext x
        simp only [mem_filter]
        exact ⟨And.right,fun p => ⟨inc p,p⟩⟩
      simp only [insert_empty_eq,singleton_biUnion,mem_singleton,forall_eq,eq,cap]
      omega

lemma high_independent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9) :
    ∀ x ∈ H, ∀ y ∈ H, ¬ F.Adj x y := by
  intro x hx y hy xy
  refine avoid _ _ (independent_neighbors F tf x) (independent_neighbors F tf y)
    ?_ ?_ (disj_edge F tf xy)
  · rw [card_neighborFinset_eq_degree,(high x).mp hx]
  rw [card_neighborFinset_eq_degree,(high y).mp hy]

lemma order_bounds (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (upper : F.edgeFinset.card ≤ 99)
    (top : ∀ z, F.degree z ≤ 9)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ F.Adj x y) :
    H.card ≤ 8 ∧ F.edgeFinset.card ≤ 96 ∧
    9 * H.card + 20 ≤ F.edgeFinset.card ∧
    2 * F.edgeFinset.card ≤ 184 + H.card ∧
    (∀ x ∈ Hᶜ, F.degree x ≤ 8) := by
  have cap (x) (hx : x ∈ Hᶜ) : F.degree x ≤ 8 := by
    have := mt (high x).mpr (mem_compl.mp hx)
    have h := top x
    omega
  have highsum : (∑ x ∈ H, F.degree x) = H.card * 9 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => (high x).mp hx
  have lowsum : (∑ x ∈ Hᶜ, F.degree x) ≤ ∑ _x ∈ Hᶜ, 8 := sum_le_sum cap
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at lowsum
  have win := independent_cap F bad H hi
  have all := sum_add_sum_compl H (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at all
  exact ⟨by omega,by omega,by omega,by omega,cap⟩

lemma nine_low (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y)
    (s : I.card = 9) : I ⊆ Hᶜ := by
  intro x hx
  refine mem_compl.mpr fun h => ?_
  refine avoid I _ ii (independent_neighbors F tf x) s ?_ ?_
  · rw [card_neighborFinset_eq_degree,(high x).mp h]
  exact disjoint_left.mpr fun y hy e => ii x hx y hy ((F.mem_neighborFinset _ _).mp e)

lemma outside_width (F : SimpleGraph (Fin 23))
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (s : A.card = 9)
    (I : Finset (Fin 23)) (sub : I ⊆ Aᶜ) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) :
    I.card ≤ 8 := by
  have ca := wide I ii
  by_contra! h
  exact avoid A I ai ii s (by omega) (disjoint_left.mpr fun _ a b => mem_compl.mp (sub b) a)

lemma common_nines (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ F.Adj x y)
    (B : Finset (Fin 23)) (sub : B ⊆ H) (ne : B.Nonempty) :
    18 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
      (Hᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card := by
  refine cover_intersection F Hᶜ 9 (fun I _ ii => wide I ii) _ B ne
    (fun i h => all_outside F H hi i (sub h)) ?_ (fun i _ => independent_neighbors F tf i)
  intro x hx
  rw [card_neighborFinset_eq_degree,(high x).mp (sub hx)]

lemma common_eights (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (s : A.card = 9)
    (B : Finset (Fin 23)) (sub : B ⊆ A) (ne : B.Nonempty)
    (deg : ∀ x ∈ B, F.degree x = 8) :
    16 ≤ (B.biUnion (fun x => F.neighborFinset x)).card +
      (Aᶜ.filter fun z => ∀ x ∈ B, z ∈ F.neighborFinset x).card := by
  refine cover_intersection F Aᶜ 8 (outside_width F wide avoid A ai s) _ B ne
    (fun i h => all_outside F A ai i (sub h)) ?_ (fun i _ => independent_neighbors F tf i)
  intro x hx
  rw [card_neighborFinset_eq_degree,deg x hx]

lemma unite_high (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ F.Adj x y)
    (T : Finset (Fin 23)) (sub : T ⊆ Hᶜ)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y)
    (K : Finset (Fin 23)) (inc : K ⊆ H) (ne : K.Nonempty)
    (miss : ∀ x ∈ T, ∀ v ∈ K, ¬ F.Adj x v) :
    T.card + K.card ≤ 8 := by
  have dis : Disjoint T K := disjoint_left.mpr fun _ t h => mem_compl.mp (sub t) (inc h)
  have both : ∀ x ∈ T ∪ K, ∀ y ∈ T ∪ K, ¬ F.Adj x y := by
    intro x hx y hy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact ti x a y b
    · exact miss x a y b
    · exact fun e => miss y b x a e.symm
    exact hi x (inc a) y (inc b)
  rw [← card_union_of_disjoint dis]
  have lt := wide _ both
  by_contra! h
  obtain ⟨v,hv⟩ := ne
  exact mem_compl.mp (nine_low F tf avoid H high _ both (by omega) (mem_union_right T hv))
    (inc hv)

lemma deficit_cap (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (low : ∀ x ∈ Hᶜ, F.degree x ≤ 8) (S : Finset (Fin 23)) (sub : S ⊆ Hᶜ) :
    8 * S.card + 2 * F.edgeFinset.card ≤ (∑ x ∈ S, F.degree x) + 184 + H.card := by
  have highsum : (∑ x ∈ H, F.degree x) = H.card * 9 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => (high x).mp hx
  have upper : (∑ x ∈ Hᶜ \ S, F.degree x) ≤ ∑ _x ∈ Hᶜ \ S, 8 :=
    sum_le_sum fun x hx => low x (mem_sdiff.mp hx).1
  have c := card_le_card sub
  have d : H.card ≤ 23 := card_le_univ _
  rw [card_compl,Fintype.card_fin] at c
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_compl,Fintype.card_fin] at upper
  have total := sum_add_sum_compl H (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at total
  have eq := sum_sdiff sub (f := fun x => F.degree x)
  omega

lemma degree_cut (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (S : Finset (Fin 23)) :
    (∑ x ∈ S, F.degree x) + 20 ≤ F.edgeFinset.card + ∑ x ∈ S, (F.neighborFinset x ∩ S).card := by
  have add : (∑ x ∈ S, (F.neighborFinset x ∩ S).card) +
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) = ∑ x ∈ S, F.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  have := bad S
  omega

lemma exclusive_cut (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ F.Adj x y)
    (low : ∀ x ∈ Hᶜ, F.degree x ≤ 8)
    (u) (hu : u ∈ H) (v) (hv : v ∈ H) :
    let X := F.neighborFinset u \ F.neighborFinset v
    let Y := F.neighborFinset v \ F.neighborFinset u
    8 * X.card + F.edgeFinset.card ≤ 92 + H.card + 2 * ∑ x ∈ X, (F.neighborFinset x ∩ Y).card := by
  intro X Y
  let B := F.neighborFinset v
  have d : Disjoint X B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 b
  have bx : B.card = 9 := (card_neighborFinset_eq_degree _ _).trans ((high v).mp hv)
  have size := card_union_of_disjoint d
  have sub : X ∪ B ⊆ Hᶜ :=
    union_subset (Subset.trans sdiff_subset (all_outside F H hi u hu)) (all_outside F H hi v hv)
  have cap := deficit_cap F H high low (X ∪ B) sub
  have xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y := fun x hx y hy =>
    independent_neighbors F tf u x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have eq : (∑ x ∈ X, (F.neighborFinset x ∩ B).card) =
      ∑ x ∈ X, (F.neighborFinset x ∩ Y).card := by
    refine sum_congr rfl fun x hx => congrArg card ?_
    ext z
    constructor
    · intro h
      obtain ⟨xz,zb⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨xz,mem_sdiff.mpr ⟨zb,fun uz =>
        independent_neighbors F tf u x (mem_sdiff.mp hx).1 z uz ((F.mem_neighborFinset _ _).mp xz)⟩⟩
    exact fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
  have bound := degree_cut F bad (X ∪ B)
  rw [inside_join F X B d,inside_zero F X xi,inside_zero F B (independent_neighbors F tf v),eq] at bound
  omega

lemma exclusive_hall (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (u v : Fin 23) (dv : F.degree v = 9)
    (T : Finset (Fin 23)) (sub : T ⊆ F.neighborFinset u \ F.neighborFinset v) :
    T.card ≤ ((F.neighborFinset v \ F.neighborFinset u) ∩
      T.biUnion (fun x => F.neighborFinset x)).card := by
  let B := F.neighborFinset v
  let P := (F.neighborFinset v \ F.neighborFinset u) ∩ T.biUnion (fun x => F.neighborFinset x)
  have size : B.card = 9 := (card_neighborFinset_eq_degree _ _).trans dv
  have ps : P ⊆ B := fun _ h => (mem_sdiff.mp (mem_inter.mp h).1).1
  have dis : Disjoint T (B \ P) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sub a)).2 (mem_sdiff.mp b).1
  have miss (x) (hx : x ∈ T) (y) (hy : y ∈ B \ P) (e : F.Adj x y) : False := by
    refine (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,?_⟩,
      mem_biUnion.mpr ⟨x,hx,(F.mem_neighborFinset _ _).mpr e⟩⟩)
    exact fun h => independent_neighbors F tf u x (mem_sdiff.mp (sub hx)).1 y h e
  have cap := wide (T ∪ (B \ P)) (by
    intro x hx y hy xy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact independent_neighbors F tf u x (mem_sdiff.mp (sub a)).1 y (mem_sdiff.mp (sub b)).1 xy
    · exact miss x a y b xy
    · exact miss y b x a xy.symm
    exact independent_neighbors F tf v x (mem_sdiff.mp a).1 y (mem_sdiff.mp b).1 xy)
  rw [card_union_of_disjoint dis,card_sdiff_of_subset ps] at cap
  change T.card ≤ P.card
  omega

lemma maximum_separation (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (ne : H.Nonempty) :
    (∃ u ∈ H, ∀ v ∈ H, F.neighborFinset v = F.neighborFinset u) ∨
    (∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧
      1 ≤ (F.neighborFinset u \ F.neighborFinset v).card ∧
      (F.neighborFinset u \ F.neighborFinset v).card ≤ 8 ∧
      ∀ a ∈ H, ∀ b ∈ H, (F.neighborFinset a \ F.neighborFinset b).card ≤
        (F.neighborFinset u \ F.neighborFinset v).card) := by
  let δ (p : Fin 23 × Fin 23) := (F.neighborFinset p.1 \ F.neighborFinset p.2).card
  obtain ⟨⟨u,v⟩,mem,great⟩ := exists_max_image (H ×ˢ H) δ (ne.product ne)
  obtain ⟨hu,hv⟩ := mem_product.mp mem
  have best (a) (ha : a ∈ H) (b) (hb : b ∈ H) :
      (F.neighborFinset a \ F.neighborFinset b).card ≤ (F.neighborFinset u \ F.neighborFinset v).card :=
    great (a,b) (mem_product.mpr ⟨ha,hb⟩)
  have card (a) (ha : a ∈ H) : (F.neighborFinset a).card = 9 :=
    (card_neighborFinset_eq_degree _ _).trans ((high a).mp ha)
  by_cases e : (F.neighborFinset u \ F.neighborFinset v).card = 0
  · left
    refine ⟨u,hu,fun a ha => ?_⟩
    have le := best a ha u hu
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero (le.trans_eq e))
    exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp eq) (by rw [card a ha,card u hu])
  right
  refine ⟨u,hu,v,hv,?_,Nat.pos_of_ne_zero e,?_,best⟩
  · rintro rfl
    simp at e
  have share := avoid _ _ (independent_neighbors F tf u) (independent_neighbors F tf v)
    (card u hu) (card v hv)
  have gt : 0 < (F.neighborFinset u ∩ F.neighborFinset v).card := by
    by_contra! h
    exact share (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have split := card_inter_add_card_sdiff (F.neighborFinset u) (F.neighborFinset v)
  rw [card u hu] at split
  omega

lemma uniform_outside (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H : Finset (Fin 23))
    (A R : Finset (Fin 23)) (same : ∀ x ∈ H, F.neighborFinset x = A)
    (er : R = (A ∪ H)ᶜ) (x : Fin 23) (hx : x ∈ R) :
    x ∈ Aᶜ ∧ x ∈ Hᶜ ∧ (∀ v ∈ H, ¬ F.Adj x v) ∧
    F.neighborFinset x ∩ Aᶜ = F.neighborFinset x ∩ R := by
  have n : x ∉ A ∪ H := mem_compl.mp (er ▸ hx)
  have miss (v) (hv : v ∈ H) (e : F.Adj x v) : False := by
    have := (F.mem_neighborFinset _ _).mpr e.symm
    rw [same v hv] at this
    exact n (mem_union_left _ this)
  refine ⟨mem_compl.mpr (fun h => n (mem_union_left _ h)),
    mem_compl.mpr (fun h => n (mem_union_right _ h)),miss,?_⟩
  ext v
  constructor
  · intro h
    obtain ⟨xv,av⟩ := mem_inter.mp h
    refine mem_inter.mpr ⟨xv,?_⟩
    rw [er]
    exact mem_compl.mpr fun hv => (mem_union.mp hv).elim (mem_compl.mp av)
      fun vh => miss v vh ((F.mem_neighborFinset _ _).mp xv)
  intro h
  obtain ⟨xv,vr⟩ := mem_inter.mp h
  rw [er] at vr
  exact mem_inter.mpr ⟨xv,mem_compl.mpr fun va => mem_compl.mp vr (mem_union_left _ va)⟩

lemma uniform_cap (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (wide : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9)
    (avoid : ∀ X Y : Finset (Fin 23), (∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) →
      (∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y) → X.card = 9 → Y.card = 9 → ¬ Disjoint X Y)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ F.Adj x y) (ne : H.Nonempty)
    (A R : Finset (Fin 23)) (same : ∀ x ∈ H, F.neighborFinset x = A)
    (er : R = (A ∪ H)ᶜ) (x : Fin 23) :
    (F.neighborFinset x ∩ R).card + H.card ≤ 8 := by
  refine unite_high F tf wide avoid H high hi _ ?_ ?_ H (Subset.refl _) ne ?_
  · exact fun y hy => (uniform_outside F H A R same er y (mem_inter.mp hy).2).2.1
  · exact fun y hy z hz => independent_neighbors F tf x y (mem_inter.mp hy).1 z
      (mem_inter.mp hz).1
  exact fun y hy => (uniform_outside F H A R same er y (mem_inter.mp hy).2).2.2.1

lemma uniform_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sat : ∀ a b, a ≠ b → ¬ F.Adj a b → ∃ z, F.Adj a z ∧ F.Adj b z)
    (H : Finset (Fin 23))
    (low : ∀ x ∈ Hᶜ, F.degree x ≤ 8) (ne : H.Nonempty)
    (A R : Finset (Fin 23)) (same : ∀ x ∈ H, F.neighborFinset x = A)
    (er : R = (A ∪ H)ᶜ) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (s : A.card = 9) (x) (hx : x ∈ R) :
    1 ≤ (F.neighborFinset x ∩ A).card ∧ 1 ≤ (F.neighborFinset x ∩ R).card := by
  obtain ⟨xa,xh,miss,eq⟩ := uniform_outside F H A R same er x hx
  obtain ⟨u,hu⟩ := ne
  have xu : x ≠ u := fun h => mem_compl.mp xh (h.symm ▸ hu)
  obtain ⟨a,ax,au⟩ := sat x u xu (miss u hu)
  constructor
  · have := (F.mem_neighborFinset _ _).mpr au
    rw [same u hu] at this
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr ax,this⟩⟩
  have nsub : ¬ A ⊆ F.neighborFinset x := by
    intro h
    have le := card_le_card h
    rw [card_neighborFinset_eq_degree,s] at le
    have := low x xh
    omega
  obtain ⟨b,hb,nb⟩ := not_subset.mp nsub
  have xb : x ≠ b := fun h => mem_compl.mp xa (h.symm ▸ hb)
  obtain ⟨z,xz,bz⟩ := sat x b xb (fun e => nb ((F.mem_neighborFinset _ _).mpr e))
  rw [← eq]
  exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr xz,
    mem_compl.mpr fun hz => ai b hb z hz bz⟩⟩

lemma uniform_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : Finset (Fin 23))
    (A R : Finset (Fin 23)) (same : ∀ x ∈ H, F.neighborFinset x = A)
    (er : R = (A ∪ H)ᶜ) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (cnt : R.card + H.card = 14)
    (ins : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) + 2 * (∑ x ∈ A, F.degree x) =
      2 * F.edgeFinset.card)
    (all : (∑ x ∈ R, F.degree x) + (∑ x ∈ A, F.degree x) + 9 * H.card =
      2 * F.edgeFinset.card)
    (le : 2 * F.edgeFinset.card ≤ 184 + H.card)
    (cap : ∀ x, (F.neighborFinset x ∩ R).card + H.card ≤ 8) :
    H.card ≤ 3 := by
  by_contra! h
  have four : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) ≤ ∑ _x ∈ R, 4 :=
    sum_le_sum fun x _ => by
      have := cap x
      omega
  rw [sum_const,smul_eq_mul] at four
  have w := independent_cap F bad A ai
  have use : (∑ y ∈ A, F.degree y) + 20 = F.edgeFinset.card := by omega
  have gain : (∑ x ∈ R, 2 * (F.neighborFinset x ∩ R).card) ≤ ∑ x ∈ R, F.degree x := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨xa,_,_,eq⟩ := uniform_outside F H A R same er x hx
    have one := inside_one F bad A ai x xa
    rw [eq] at one
    omega
  rw [← mul_sum] at gain
  omega

lemma gain_set (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (I R : Finset (Fin 23))
    (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y)
    (sub : R ⊆ Iᶜ)
    (g : ℕ) (gap : (∑ x ∈ I, F.degree x) + 20 + g = F.edgeFinset.card)
    (T : Finset (Fin 23)) (inc : T ⊆ R)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    (∑ x ∈ T, (2 * (F.neighborFinset x ∩ R).card - F.degree x)) ≤ g := by
  let P := T.filter fun x => F.degree x ≤ 2 * (F.neighborFinset x ∩ R).card
  have ps : P ⊆ T := filter_subset _ _
  have pi : ∀ x ∈ P, ∀ y ∈ P, ¬ F.Adj x y :=
    fun x hx y hy => ti x (ps hx) y (ps hy)
  have dis : Disjoint I P :=
    disjoint_left.mpr fun _ a b => mem_compl.mp (sub (inc (ps b))) a
  have h := move_bound F I ii bad ∅ P (empty_subset _) dis
  simp only [inter_empty,card_empty,Nat.mul_zero,Nat.add_zero,sum_empty,
    sum_add_distrib,inside_zero F P pi,← mul_sum] at h
  have eq : (∑ x ∈ P, (2 * (F.neighborFinset x ∩ R).card - F.degree x)) =
      ∑ x ∈ T, (2 * (F.neighborFinset x ∩ R).card - F.degree x) := by
    refine sum_subset ps fun x hx hxp => ?_
    have := mt (fun v => mem_filter.mpr ⟨hx,v⟩ : _ → x ∈ P) hxp
    omega
  have low : (∑ x ∈ P, ((2 * (F.neighborFinset x ∩ R).card - F.degree x) +
      F.degree x + 2 * (F.neighborFinset x ∩ I).card)) ≤ ∑ x ∈ P, 2 * F.degree x := by
    refine sum_le_sum fun x hx => ?_
    have pos := (mem_filter.mp hx).2
    have le := card_le_card (inter_subset_inter (Subset.refl (F.neighborFinset x)) sub)
    rw [← sdiff_eq_inter_compl] at le
    have := card_inter_add_card_sdiff (F.neighborFinset x) I
    rw [card_neighborFinset_eq_degree] at this
    omega
  simp only [sum_add_distrib,← mul_sum] at low
  omega

lemma weighted_flip (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) (p : Fin 23 → ℕ) :
    (∑ x ∈ X, ∑ y ∈ F.neighborFinset x ∩ Y, p y) =
      ∑ y ∈ Y, (F.neighborFinset y ∩ X).card * p y := by
  have eq (y : Fin 23) : (F.neighborFinset y ∩ X).card * p y =
      ∑ _x ∈ F.neighborFinset y ∩ X, p y := by rw [sum_const,smul_eq_mul]
  simp_rw [eq,inter_comm (F.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [adj_comm]

lemma gain_rate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (I R : Finset (Fin 23))
    (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y)
    (sub : R ⊆ Iᶜ)
    (g : ℕ) (gap : (∑ x ∈ I, F.degree x) + 20 + g = F.edgeFinset.card) :
    let t (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let p (x : Fin 23) := 2 * t x - F.degree x
    (∑ x ∈ R, t x * p x) ≤ R.card * g ∧ (∀ x ∈ R, p x ≤ g) := by
  intro t p
  constructor
  · have le : (∑ x ∈ R, ∑ y ∈ F.neighborFinset x ∩ R, p y) ≤ ∑ _x ∈ R, g := by
      refine sum_le_sum fun x _ => gain_set F bad I R ii sub g gap _ inter_subset_right ?_
      exact fun a ha b hb => independent_neighbors F tf x a (mem_inter.mp ha).1 b
        (mem_inter.mp hb).1
    rw [weighted_flip,sum_const,smul_eq_mul] at le
    exact le
  intro x hx
  simpa only [sum_singleton] using gain_set F bad I R ii sub g gap {x}
    (singleton_subset_iff.mpr hx) (by simp)

lemma gain_bounds (t d p : ℕ) (le : t ≤ d) (profit : p = 2 * t - d) :
    25 * p ≤ 5 * (t * p) + 6 * (8 - d) ∧ (p ≤ 1 → 9 * p ≤ 2 * (t * p) + (8 - d)) := by
  constructor
  · by_cases h : 5 ≤ t
    · have hp := Nat.mul_le_mul_right p h
      omega
    rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with h|h|h|h|h <;>
      rw [h] <;> omega
  intro sm
  rcases Nat.eq_zero_or_pos p with z|z
  · rw [z,mul_zero]
    omega
  rw [show p = 1 by omega,mul_one]
  omega

lemma total_deficit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ z, F.degree z ≤ 9)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (R : Finset (Fin 23)) :
    (∑ x ∈ R, (8 - F.degree x)) + 2 * F.edgeFinset.card ≤ 184 + H.card := by
  have eq : (∑ x : Fin 23, (8 - F.degree x)) + (∑ x : Fin 23, F.degree x) =
      ∑ x : Fin 23, (8 + if x ∈ H then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := top x
    by_cases hx : x ∈ H
    · rw [if_pos hx,(high x).mp hx]
    have ne := mt (high x).mpr hx
    rw [if_neg hx,Nat.sub_add_cancel (show F.degree x ≤ 8 by omega)]
  have card : (∑ x : Fin 23, if x ∈ H then 1 else 0 : ℕ) = H.card := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib,card,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    F.sum_degrees_eq_twice_card_edges] at eq
  have small : (∑ x ∈ R, (8 - F.degree x)) ≤ ∑ x : Fin 23, (8 - F.degree x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  omega

lemma twin_sums (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H : Finset (Fin 23))
    (A R : Finset (Fin 23)) (same : ∀ x ∈ H, F.neighborFinset x = A)
    (er : R = (A ∪ H)ᶜ) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (k : ℕ) (s : A.card = k) (sub : A ⊆ Hᶜ) :
    R.card + H.card = 23 - k ∧
    (∑ x ∈ R, (F.neighborFinset x ∩ R).card) + 2 * (∑ x ∈ A, F.degree x) =
      2 * F.edgeFinset.card ∧
    (∑ x ∈ R, F.degree x) + (∑ x ∈ A, F.degree x) + H.card * k =
      2 * F.edgeFinset.card := by
  have ah : H ⊆ Aᶜ :=
    fun x hx => mem_compl.mpr fun h => mem_compl.mp (sub h) hx
  have r : R = Aᶜ \ H := by
    ext x
    simp [er]
  have d : Disjoint R H := disjoint_left.mpr fun x hx => mem_compl.mp
    (uniform_outside F H A R same er x hx).2.1
  have j : R ∪ H = Aᶜ := r ▸ sdiff_union_of_subset ah
  have size := card_union_of_disjoint d
  rw [j,card_compl,Fintype.card_fin,s] at size
  have ins := inside_count F A ai
  have mix : (∑ x ∈ R, (F.neighborFinset x ∩ Aᶜ).card) =
      ∑ x ∈ R, (F.neighborFinset x ∩ R).card :=
    sum_congr rfl fun x hx => congrArg card (uniform_outside F H A R same er x hx).2.2.2
  have vanish : (∑ x ∈ H, (F.neighborFinset x ∩ Aᶜ).card) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    simp [same x hx]
  have split := sum_union d (f := fun x => (F.neighborFinset x ∩ Aᶜ).card)
  rw [j,mix,vanish] at split
  have deg : (∑ x ∈ H, F.degree x) = H.card * k := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_neighborFinset_eq_degree,same x hx,s]
  have all := sum_add_sum_compl A (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges,← j,sum_union d,deg] at all
  exact ⟨size.symm,by omega,by omega⟩

lemma twin_obstruction (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (H R : Finset (Fin 23))
    (rs : R.card = 11)
    (lo : 88 ≤ F.edgeFinset.card)
    (limit : F.edgeFinset.card ≤ 91 ∨ H.card ≤ 2)
    (cost : 9 * H.card + 20 ≤ F.edgeFinset.card)
    (g : ℕ) (slack : F.edgeFinset.card ≤ 84 + H.card + g)
    (debt : (∑ x ∈ R, (8 - F.degree x)) + 2 * F.edgeFinset.card ≤ 184 + H.card)
    (cs : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 40 + 2 * g)
    (ds : (∑ x ∈ R, F.degree x) + 12 = F.edgeFinset.card + g)
    (rate : let t (x : Fin 23) := (F.neighborFinset x ∩ R).card
            let p (x : Fin 23) := 2 * t x - F.degree x
            (∑ x ∈ R, t x * p x) ≤ R.card * g ∧ (∀ x ∈ R, p x ≤ g)) : False := by
  let t (x : Fin 23) := (F.neighborFinset x ∩ R).card
  let p (x : Fin 23) := 2 * t x - F.degree x
  have large : 92 + 3 * g ≤ (∑ x ∈ R, p x) + F.edgeFinset.card := by
    have le : (∑ x ∈ R, 2 * (F.neighborFinset x ∩ R).card) ≤
        ∑ x ∈ R, (p x + F.degree x) := by
      refine sum_le_sum fun x _ => ?_
      dsimp only [p,t]
      omega
    rw [← mul_sum,sum_add_distrib] at le
    omega
  have bound (x) : t x ≤ F.degree x := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have tax : (∑ x ∈ R, t x * p x) ≤ 11 * g := rs ▸ rate.1
  have each : ∀ x ∈ R, p x ≤ g := rate.2
  by_cases one : g ≤ 1
  · have tot : (∑ x ∈ R, p x) ≤ ∑ _x ∈ R, g := sum_le_sum each
    rw [sum_const,smul_eq_mul,rs] at tot
    have le : (∑ x ∈ R, 9 * p x) ≤ ∑ x ∈ R, (2 * (t x * p x) + (8 - F.degree x)) :=
      sum_le_sum fun x hx => (gain_bounds _ _ (p x) (bound x) rfl).2 ((each x hx).trans one)
    simp only [sum_add_distrib,← mul_sum] at le
    omega
  have le : (∑ x ∈ R, 25 * p x) ≤ ∑ x ∈ R, (5 * (t x * p x) + 6 * (8 - F.degree x)) :=
    sum_le_sum fun x _ => (gain_bounds _ _ (p x) (bound x) rfl).1
  simp only [sum_add_distrib,← mul_sum] at le
  omega

lemma no_four_twins (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 9)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 9)
    (low : ∀ x ∈ Hᶜ, F.degree x ≤ 8)
    (cost : 9 * H.card + 20 ≤ F.edgeFinset.card)
    (limit : F.edgeFinset.card ≤ 91 ∨ H.card ≤ 2)
    (J I : Finset (Fin 23)) (four : J.card = 4) (eight : I.card = 8)
    (same : ∀ x ∈ J, F.neighborFinset x = I) : False := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < J.card by omega)
  have ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y := by
    rw [← same z hz]
    exact independent_neighbors F tf z
  have sub : I ⊆ Jᶜ := by
    intro x hx
    refine mem_compl.mpr fun hj => ?_
    rw [← same x hj] at hx
    exact F.loopless.irrefl x ((F.mem_neighborFinset _ _).mp hx)
  let R := (I ∪ J)ᶜ
  obtain ⟨cnt,ins,all⟩ := twin_sums F J I R same rfl ii 8 eight sub
  have rs : R.card = 11 := by omega
  have w := independent_cap F bad I ii
  let g := F.edgeFinset.card - ((∑ x ∈ I, F.degree x) + 20)
  have gap : (∑ x ∈ I, F.degree x) + 20 + g = F.edgeFinset.card := by
    dsimp only [g]
    omega
  have cheap : (∑ x ∈ I, F.degree x) ≤ 64 + H.card := by
    have a : (∑ x ∈ I ∩ H, F.degree x) ≤ ∑ _x ∈ I ∩ H, 9 :=
      sum_le_sum fun x _ => top x
    have b : (∑ x ∈ I \ H, F.degree x) ≤ ∑ _x ∈ I \ H, 8 :=
      sum_le_sum fun x hx => low x (mem_compl.mpr (mem_sdiff.mp hx).2)
    have h := add_le_add a b
    rw [sum_inter_add_sum_sdiff,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
    have inc : (I ∩ H).card ≤ H.card := card_le_card inter_subset_right
    have := card_inter_add_card_sdiff I H
    omega
  have ir : R ⊆ Iᶜ := fun x hx => (uniform_outside F J I R same rfl x hx).1
  exact twin_obstruction F H R rs lo limit cost g (by omega)
    (total_deficit F top H high R) (by omega) (by omega)
    (gain_rate F tf bad I R ii ir g gap)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 F _ tf lo upper base top _ alpha bad _ z dz
  have wide (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) :=
    (alpha I ii).1
  have avoid := no_disjoint_nines h1 F tf lo upper (base.imp_right And.left) bad top wide
  let H := univ.filter fun x => F.degree x = 9
  have high (x : Fin 23) : x ∈ H ↔ F.degree x = 9 := by simp [H]
  have ne : H.Nonempty := ⟨z,(high z).mpr dz⟩
  have hi := high_independent F tf avoid H high
  obtain ⟨hc,cap,cost,le,low⟩ := order_bounds F upper top bad H high hi
  obtain ⟨sat,floor⟩ := base.resolve_left (by omega)
  have noHigh := nine_low F tf avoid H high
  have eight := common_eights F tf wide avoid
  have enlarge := unite_high F tf wide avoid H high hi
  have twins := no_four_twins F tf lo top bad H high low cost
  rcases maximum_separation F tf avoid H high ne with ⟨u,hu,same⟩|⟨u,hu,v,hv,uv,one,up,best⟩
  · let A := F.neighborFinset u
    let R := (A ∪ H)ᶜ
    have ai := independent_neighbors F tf u
    have s : A.card = 9 := (card_neighborFinset_eq_degree _ _).trans ((high u).mp hu)
    obtain ⟨cnt,ins,all⟩ := twin_sums F H A R same rfl ai 9 s (noHigh A ai s)
    have cnt' : R.card + H.card = 14 := cnt
    have col := uniform_cap F tf wide avoid H high hi ne A R same rfl
    have small := uniform_bound F bad H A R same rfl ai cnt' ins (by omega) le col
    have both := uniform_hits F sat H low ne A R same rfl ai s
    let g := F.edgeFinset.card - ((∑ x ∈ A, F.degree x) + 20)
    have gap : (∑ x ∈ A, F.degree x) + 20 + g = F.edgeFinset.card := by
      have := independent_cap F bad A ai
      dsimp only [g]
      omega
    have sub : R ⊆ Aᶜ := fun x hx => (uniform_outside F H A R same rfl x hx).1
    exact h4 F H A R tf lo cap sat floor bad wide avoid high hi low cost le noHigh eight
      enlarge twins (card_pos.mpr ne) small (by omega) same ai s rfl cnt' both col
      gap (by
        change (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 40 + 2 * g
        omega)
      (by
        change (∑ x ∈ R, F.degree x) + 9 * H.card = F.edgeFinset.card + 20 + g
        omega)
      (gain_set F bad A R ai sub g gap) (gain_rate F tf bad A R ai sub g gap).1
  have shared := common_nines F tf wide H high hi
  have costPair := exclusive_cut F tf bad H high hi low
  have hall (a) (_ha : a ∈ H) (b) (hb : b ∈ H) :=
    exclusive_hall F tf wide a b ((high b).mp hb)
  by_cases small : (F.neighborFinset u \ F.neighborFinset v).card ≤ 2 ∨
      ((F.neighborFinset u \ F.neighborFinset v).card = 3 ∧
        (5 ≤ H.card ∨ 91 ≤ F.edgeFinset.card))
  · exact h2 F H u v tf lo cap sat floor bad wide avoid high hi low cost le noHigh eight
      enlarge twins hc hu hv uv best shared costPair hall one small
  exact h3 F H u v tf lo cap sat floor bad wide avoid high hi low cost le noHigh eight
    enlarge twins hc hu hv uv best shared costPair hall (by dsimp only; omega) up
    (by dsimp only; omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1

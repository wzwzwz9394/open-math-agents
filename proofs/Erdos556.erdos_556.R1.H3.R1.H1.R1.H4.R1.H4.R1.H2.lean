import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2` (`KneserBounds`)

Self-contained Lean 4 formalization of:
1. **Kneser's Addition Theorem** for finite abelian groups (`|A + B| + |H| >= |A + H| + |B + H|`
   where `H = stab(A + B)`), via DeVos's convergent proof with the 6-line coset-pair lemma.
2. **Three Kneser `S != T` jump bounds** on `ZMod L` (`L >= 10`, distance-2-free `S, T`):
   - `|S|, |T| > L/3 => |S - T| >= 3L/5`
   - `|S|, |T| > 2L/5 => |S - T| >= 5L/7`
   - `|S|, |T| > 3L/7 => |S - T| >= 3L/4`
3. **3-Line Kneser-Doubling Difference-Set Bound**:
   If `S - T` misses an interval of length `k >= 3`, then `2|S| + |T| <= L - k + 2 + L / (k - 1)`.
-/

namespace Erdos556EvenH4H4H2

open Finset
open scoped Pointwise Classical

/-! ### Stabilizer and Periodicity API -/

/-- The stabilizer subgroup `{g : G | g +ᵥ C = C}` of a finset `C` in an `AddCommGroup`. -/
private def stab {G : Type*} [AddCommGroup G] [DecidableEq G] (C : Finset G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ C = C}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ C = C
    rw [add_vadd, hb, ha]
  neg_mem' {a} ha := by
    change (-a) +ᵥ C = C
    calc (-a) +ᵥ C = (-a) +ᵥ (a +ᵥ C) := by rw [ha]
      _ = (-a + a) +ᵥ C := (add_vadd _ _ _).symm
      _ = C := by simp

private lemma mem_stab_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G} {g : G} :
    g ∈ stab C ↔ g +ᵥ C = C := Iff.rfl

private lemma mem_stab_iff_forall {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G} {g : G} :
    g ∈ stab C ↔ ∀ x ∈ C, g + x ∈ C := by
  constructor
  · intro hg x hx
    have hmem : g + x ∈ g +ᵥ C := Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩
    rwa [hg] at hmem
  · intro h
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_vadd_finset])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_vadd_finset.mp hy
    exact h x hx

private lemma stab_vadd {G : Type*} [AddCommGroup G] [DecidableEq G] (g : G) (C : Finset G) :
    stab (g +ᵥ C) = stab C := by
  ext x; simp only [mem_stab_iff]
  constructor
  · intro hx
    calc x +ᵥ C = (-g) +ᵥ (g +ᵥ (x +ᵥ C)) := by rw [← add_vadd, neg_add_cancel, zero_vadd]
      _ = (-g) +ᵥ (x +ᵥ (g +ᵥ C)) := by rw [vadd_comm g x]
      _ = (-g) +ᵥ (g +ᵥ C) := by rw [hx]
      _ = C := by rw [← add_vadd, neg_add_cancel, zero_vadd]
  · intro hx
    rw [vadd_comm x g, hx]

private lemma stab_union_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G} :
    stab A ⊓ stab B ≤ stab (A ∪ B) := by
  intro g ⟨hA, hB⟩
  rw [mem_stab_iff, Finset.vadd_finset_union, hA, hB]

private noncomputable def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) : Finset G :=
  Finset.univ.filter (fun x => x ∈ H)

private lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (x : G) : x ∈ subgroupFinset H ↔ x ∈ H := by
  simp [subgroupFinset]

private lemma card_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    (subgroupFinset H).card = Fintype.card H := by
  unfold subgroupFinset
  rw [← Fintype.card_subtype]

private lemma card_pos_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    0 < (subgroupFinset H).card :=
  Finset.card_pos.mpr ⟨0, (mem_subgroupFinset H 0).mpr H.zero_mem⟩

private lemma vadd_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) (h : G) (hh : h ∈ H) :
    h +ᵥ (A + subgroupFinset H) = A + subgroupFinset H := by
  change h ∈ stab (A + subgroupFinset H)
  rw [mem_stab_iff_forall]
  intro x hx
  obtain ⟨a, ha, k, hk, rfl⟩ := Finset.mem_add.mp hx
  rw [mem_subgroupFinset] at hk
  refine Finset.mem_add.mpr ⟨a, ha, h + k, (mem_subgroupFinset H _).mpr (H.add_mem hh hk), ?_⟩
  abel

private lemma subset_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : A ⊆ A + subgroupFinset H := by
  intro a ha
  exact Finset.mem_add.mpr ⟨a, ha, 0, (mem_subgroupFinset H 0).mpr H.zero_mem, add_zero a⟩

private lemma add_subgroupFinset_eq_of_le_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} {H : AddSubgroup G} (hH : H ≤ stab C) :
    C + subgroupFinset H = C := by
  refine Finset.Subset.antisymm ?_ (subset_add_subgroupFinset C H)
  intro y hy
  obtain ⟨c, hc, k, hk, rfl⟩ := Finset.mem_add.mp hy
  rw [mem_subgroupFinset] at hk
  rw [add_comm]
  exact (mem_stab_iff_forall.mp (hH hk)) c hc

private lemma image_quot_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (A + subgroupFinset H).image (QuotientAddGroup.mk' H) = A.image (QuotientAddGroup.mk' H) := by
  ext q; simp only [Finset.mem_image, Finset.mem_add, mem_subgroupFinset]
  constructor
  · rintro ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hk0 : (QuotientAddGroup.mk' H) k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
    rw [map_add, hk0, add_zero]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a, ha, 0, H.zero_mem, add_zero a⟩, rfl⟩

private lemma card_add_subgroupFinset_eq_quot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (A + subgroupFinset H).card =
      (A.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  let π := QuotientAddGroup.mk' H
  let S := A + subgroupFinset H
  have hpart : S = (A.image π).biUnion (fun q => Finset.univ.filter (fun x : G => π x = q)) := by
    ext x; simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_add, mem_subgroupFinset]
    constructor
    · rintro ⟨a, ha, k, hk, rfl⟩
      refine ⟨π a, ⟨a, ha, rfl⟩, ?_⟩
      have hk0 : π k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
      rw [map_add, hk0, add_zero]
    · rintro ⟨q, ⟨a, ha, rfl⟩, hxa⟩
      have hsub : x - a ∈ H := by
        have h0 : QuotientAddGroup.mk (x - a) = (0 : G ⧸ H) := by
          change π (x - a) = 0; rw [map_sub, hxa, sub_self]
        exact (QuotientAddGroup.eq_zero_iff _).mp h0
      exact ⟨a, ha, x - a, hsub, add_sub_cancel a x⟩
  have hdisj : Set.PairwiseDisjoint (A.image π : Set (G ⧸ H))
      (fun q => Finset.univ.filter (fun x : G => π x = q)) := by
    intro q1 _ q2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)
  have hfiber : ∀ q ∈ A.image π,
      (Finset.univ.filter (fun x : G => π x = q)).card = (subgroupFinset H).card := by
    intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    have heq : Finset.univ.filter (fun x : G => π x = π a) = a +ᵥ subgroupFinset H := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
        mem_subgroupFinset]
      constructor
      · intro hx
        have hmem : x - a ∈ H := by
          have h0 : QuotientAddGroup.mk (x - a) = (0 : G ⧸ H) := by
            change π (x - a) = 0; rw [map_sub, hx, sub_self]
          exact (QuotientAddGroup.eq_zero_iff _).mp h0
        exact ⟨x - a, hmem, add_sub_cancel a x⟩
      · rintro ⟨k, hk, rfl⟩
        change π (a + k) = π a
        have hk0 : π k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
        rw [map_add, hk0, add_zero]
    rw [heq, Finset.card_vadd_finset]
  change S.card = _
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma card_eq_quot_of_le_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} {H : AddSubgroup G} (hH : H ≤ stab C) :
    C.card = (C.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  have h := card_add_subgroupFinset_eq_quot C H
  rwa [add_subgroupFinset_eq_of_le_stab hH] at h

private lemma stab_image_quot_trivial {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (C : Finset G) :
    stab (C.image (QuotientAddGroup.mk' (stab C))) = ⊥ := by
  let H := stab C
  let π := QuotientAddGroup.mk' H
  ext q; rw [AddSubgroup.mem_bot, mem_stab_iff_forall]
  constructor
  · intro hq
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    change QuotientAddGroup.mk g = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change g ∈ stab C
    rw [mem_stab_iff_forall]
    intro x hx
    have hmem : π g + π x ∈ C.image π := hq (π x) (Finset.mem_image_of_mem π hx)
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
    have hq' : π (g + x) = π y := by rw [map_add]; exact hy_eq.symm
    have hdiff : (g + x) - y ∈ H := by
      have h0 : QuotientAddGroup.mk ((g + x) - y) = (0 : G ⧸ H) := by
        change π ((g + x) - y) = 0
        rw [map_sub, hq', sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    have := (mem_stab_iff_forall.mp hdiff) y hy
    simpa [sub_add_cancel] using this
  · intro hq; subst hq; intro x hx; simpa using hx

private lemma image_quot_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) (A B : Finset G) :
    (A + B).image (QuotientAddGroup.mk' H) =
      A.image (QuotientAddGroup.mk' H) + B.image (QuotientAddGroup.mk' H) := by
  let π := QuotientAddGroup.mk' H
  ext q; simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_add π a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add π a b⟩

private lemma card_sdiff_add_subgroupFinset_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U : Finset G) {L K : AddSubgroup G} (hLK : L ≤ K) :
    (U + subgroupFinset L).card ≤ (U + subgroupFinset K).card := by
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨u, hu, l, (mem_subgroupFinset K l).mpr (hLK ((mem_subgroupFinset L l).mp hl)), rfl⟩

/-! ### The 6-Line Coset-Pair Lemma for DeVos's Proof -/

/-- If `D = (A1 + B2) ∪ (A2 + B1)` is a nonempty proper subset of a finite abelian group `G'`
with `stab D = ⊥`, and Kneser's theorem holds for `(A1, B2)` and `(A2, B1)`, then
`|(A1 ∪ B1)| + |(A2 ∪ B2)| <= |G'| + |D| + 1`. -/
private lemma coset_pair_bound {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (A1 B1 A2 B2 : Finset G') (hA1 : A1.Nonempty) (hB2 : B2.Nonempty)
    (hD_ne_univ : (A1 + B2) ∪ (A2 + B1) ≠ Finset.univ)
    (hstabD : stab ((A1 + B2) ∪ (A2 + B1)) = ⊥)
    (hK1 : A1.card + B2.card ≤ (A1 + B2).card + (subgroupFinset (stab (A1 + B2))).card)
    (hK2 : A2.Nonempty → B1.Nonempty →
      A2.card + B1.card ≤ (A2 + B1).card + (subgroupFinset (stab (A2 + B1))).card) :
    (A1 ∪ B1).card + (A2 ∪ B2).card ≤ Fintype.card G' + ((A1 + B2) ∪ (A2 + B1)).card + 1 := by
  let D1 := A1 + B2
  let D2 := A2 + B1
  let D := D1 ∪ D2
  by_cases hB1 : B1 = ∅
  · subst hB1
    obtain ⟨b0, hb0⟩ := hB2
    have hA1_le : A1.card ≤ D.card := by
      calc A1.card = (b0 +ᵥ A1).card := (Finset.card_vadd_finset b0 A1).symm
        _ ≤ D.card := Finset.card_le_card fun x hx => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hx
            exact Finset.mem_union_left _ (Finset.mem_add.mpr ⟨a, ha, b0, hb0, add_comm a b0⟩)
    have h2_le : (A2 ∪ B2).card ≤ Fintype.card G' := Finset.card_le_univ _
    dsimp only [D, D1, D2] at hA1_le
    simp only [Finset.union_empty]; omega
  · by_cases hA2 : A2 = ∅
    · subst hA2
      obtain ⟨a0, ha0⟩ := hA1
      have hB2_le : B2.card ≤ D.card := by
        calc B2.card = (a0 +ᵥ B2).card := (Finset.card_vadd_finset a0 B2).symm
          _ ≤ D.card := Finset.card_le_card fun x hx => by
              obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
              exact Finset.mem_union_left _ (Finset.mem_add.mpr ⟨a0, ha0, b, hb, rfl⟩)
      have h1_le : (A1 ∪ B1).card ≤ Fintype.card G' := Finset.card_le_univ _
      dsimp only [D, D1, D2] at hB2_le
      simp only [Finset.empty_union]; omega
    · have hB1ne : B1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB1
      have hA2ne : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA2
      have hK2' := hK2 hA2ne hB1ne
      let L1 := subgroupFinset (stab D1)
      let L2 := subgroupFinset (stab D2)
      -- Pick `z ∉ D`
      have hex_z : ∃ z : G', z ∉ D := by
        by_contra hall; push Not at hall
        exact hD_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨z, hz⟩ := hex_z
      have hz1 : z ∉ D1 := fun h => hz (Finset.mem_union_left _ h)
      have hz2 : z ∉ D2 := fun h => hz (Finset.mem_union_right _ h)
      -- `(z +ᵥ L1) ∪ (z +ᵥ L2)` is disjoint from `D1 ∩ D2`
      have hdisj : Disjoint (D1 ∩ D2) ((z +ᵥ L1) ∪ (z +ᵥ L2)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_inter] at hx1
        rw [Finset.mem_union] at hx2
        rcases hx2 with h1 | h2
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_vadd_finset.mp h1
          have hlS : l ∈ stab D1 := (mem_subgroupFinset _ _).mp hl
          have hneg := (mem_stab_iff_forall.mp ((stab D1).neg_mem hlS)) (z + l) hx1.1
          have heq : -l + (z + l) = z := by abel
          exact hz1 (heq ▸ hneg)
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_vadd_finset.mp h2
          have hlS : l ∈ stab D2 := (mem_subgroupFinset _ _).mp hl
          have hneg := (mem_stab_iff_forall.mp ((stab D2).neg_mem hlS)) (z + l) hx1.2
          have heq : -l + (z + l) = z := by abel
          exact hz2 (heq ▸ hneg)
      -- `(z +ᵥ L1) ∩ (z +ᵥ L2) = {z}` because `stab D1 ⊓ stab D2 ≤ stab D = ⊥`
      have hinter : (z +ᵥ L1) ∩ (z +ᵥ L2) = {z} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_vadd_finset, Finset.mem_singleton,
          L1, L2, mem_subgroupFinset]
        constructor
        · rintro ⟨⟨l1, hl1, rfl⟩, ⟨l2, hl2, h12⟩⟩
          have hl1eq : l2 = l1 := add_left_cancel h12
          subst hl1eq
          have hbot : l2 ∈ stab D := stab_union_ge ⟨hl1, hl2⟩
          rw [hstabD, AddSubgroup.mem_bot] at hbot
          simp [hbot]
        · rintro rfl
          exact ⟨⟨0, (stab D1).zero_mem, add_zero x⟩, ⟨0, (stab D2).zero_mem, add_zero x⟩⟩
      have hun_card : ((z +ᵥ L1) ∪ (z +ᵥ L2)).card + 1 = L1.card + L2.card := by
        have h := Finset.card_union_add_card_inter (z +ᵥ L1) (z +ᵥ L2)
        rw [hinter, Finset.card_singleton, Finset.card_vadd_finset, Finset.card_vadd_finset] at h
        exact h
      have htot : (D1 ∩ D2).card + ((z +ᵥ L1) ∪ (z +ᵥ L2)).card ≤ Fintype.card G' := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hD_card : D.card + (D1 ∩ D2).card = D1.card + D2.card :=
        Finset.card_union_add_card_inter D1 D2
      have hU1 : (A1 ∪ B1).card ≤ A1.card + B1.card := Finset.card_union_le A1 B1
      have hU2 : (A2 ∪ B2).card ≤ A2.card + B2.card := Finset.card_union_le A2 B2
      dsimp only [D, D1, D2, L1, L2] at *
      omega

/-! ### Kneser's Addition Theorem -/

/-- **Kneser's Addition Theorem** for all finite abelian groups:
for nonempty `A, B : Finset G` with `H = stab (A + B)`,
`|A + H| + |B + H| <= |A + B| + |H|`. -/
private theorem kneser_strong :
    ∀ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), (A + B).card + A.card ≤ N → A.Nonempty → B.Nonempty →
      (A + subgroupFinset (stab (A + B))).card + (B + subgroupFinset (stab (A + B))).card ≤
        (A + B).card + (subgroupFinset (stab (A + B))).card := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro G _ _ _ A B hN hAne hBne
    let H := stab (A + B)
    -- Case 1: `|A| = 1`
    by_cases hA1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have hAB : ({a} + B : Finset G) = a +ᵥ B := by
        ext x; simp [Finset.mem_add, Finset.mem_vadd_finset]
      have hH_eq : H = stab B := by dsimp [H]; rw [hAB, stab_vadd]
      have hAH : ({a} + subgroupFinset H).card = (subgroupFinset H).card := by
        have : ({a} + subgroupFinset H : Finset G) = a +ᵥ subgroupFinset H := by
          ext x; simp [Finset.mem_add, Finset.mem_vadd_finset]
        rw [this, Finset.card_vadd_finset]
      have hBH : B + subgroupFinset H = B :=
        add_subgroupFinset_eq_of_le_stab (le_of_eq hH_eq)
      change ({a} + subgroupFinset H).card + (B + subgroupFinset H).card ≤
        ({a} + B).card + (subgroupFinset H).card
      rw [hAH, hBH, hAB, Finset.card_vadd_finset]; omega
    -- Case 2: `H ≠ ⊥` -> quotient by `H`!
    by_cases hHbot : H ≠ ⊥
    · have hHge2 : 2 ≤ (subgroupFinset H).card := by
        by_contra hlt2
        have hpos := card_pos_subgroupFinset H
        have h1 : (subgroupFinset H).card = 1 := by omega
        apply hHbot; ext x; rw [AddSubgroup.mem_bot]
        constructor
        · intro hx
          have := Finset.card_le_one.mp (by omega : (subgroupFinset H).card ≤ 1)
            x ((mem_subgroupFinset H x).mpr hx) 0 ((mem_subgroupFinset H 0).mpr H.zero_mem)
          exact this
        · rintro rfl; exact H.zero_mem
      let π := QuotientAddGroup.mk' H
      let Aq := A.image π
      let Bq := B.image π
      have hAqne : Aq.Nonempty := hAne.image π
      have hBqne : Bq.Nonempty := hBne.image π
      have hAqBq : Aq + Bq = (A + B).image π := (image_quot_add H A B).symm
      have hAB_pos : 0 < (Aq + Bq).card := (hAqne.add hBqne).card_pos
      have hAB_eq : (A + B).card = (Aq + Bq).card * (subgroupFinset H).card := by
        rw [hAqBq]; exact card_eq_quot_of_le_stab (le_refl H)
      have hAq_le : Aq.card ≤ A.card := Finset.card_image_le
      have hltN : (Aq + Bq).card + Aq.card < N := by
        have h1 : (Aq + Bq).card * 2 ≤ (Aq + Bq).card * (subgroupFinset H).card :=
          Nat.mul_le_mul_left _ hHge2
        omega
      have hstab_q : stab (Aq + Bq) = ⊥ := by
        rw [hAqBq]; exact stab_image_quot_trivial (A + B)
      have hIH := ih ((Aq + Bq).card + Aq.card) hltN (G ⧸ H) Aq Bq (le_refl _) hAqne hBqne
      rw [hstab_q] at hIH
      have hbot_eq : subgroupFinset (⊥ : AddSubgroup (G ⧸ H)) = {0} := by
        ext x; simp [mem_subgroupFinset]
      rw [hbot_eq] at hIH
      have hadd0 : ∀ X : Finset (G ⧸ H), X + ({0} : Finset (G ⧸ H)) = X := fun X => by
        ext x; simp [Finset.mem_add]
      rw [hadd0 Aq, hadd0 Bq, Finset.card_singleton] at hIH
      have hAH_eq : (A + subgroupFinset H).card = Aq.card * (subgroupFinset H).card :=
        card_add_subgroupFinset_eq_quot A H
      have hBH_eq : (B + subgroupFinset H).card = Bq.card * (subgroupFinset H).card :=
        card_add_subgroupFinset_eq_quot B H
      rw [hAH_eq, hBH_eq, hAB_eq, ← Nat.add_mul]
      change (Aq.card + Bq.card) * (subgroupFinset H).card ≤
        (Aq + Bq).card * (subgroupFinset H).card + (subgroupFinset H).card
      calc (Aq.card + Bq.card) * (subgroupFinset H).card
          ≤ ((Aq + Bq).card + 1) * (subgroupFinset H).card := Nat.mul_le_mul_right _ hIH
        _ = (Aq + Bq).card * (subgroupFinset H).card + (subgroupFinset H).card := by ring
    -- Case 3: `H = ⊥` and `|A| >= 2`
    push Not at hHbot
    have hbot_eq : subgroupFinset H = {0} := by
      rw [hHbot]; ext x; simp [mem_subgroupFinset]
    have hadd0 : ∀ X : Finset G, X + ({0} : Finset G) = X := fun X => by
      ext x; simp [Finset.mem_add]
    rw [hbot_eq, hadd0 A, hadd0 B, Finset.card_singleton]
    -- Translate `B` so `0 < |A ∩ B'| < |A|`
    have hA2 : 2 ≤ A.card := by have := hAne.card_pos; omega
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hnot_stabB : a2 - a1 ∉ stab B := by
      intro hmem
      have hABmem : a2 - a1 ∈ H := by
        rw [mem_stab_iff_forall]
        intro x hx; obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
        refine Finset.mem_add.mpr ⟨a, ha, (a2 - a1) + b, mem_stab_iff_forall.mp hmem b hb, ?_⟩
        abel
      rw [hHbot, AddSubgroup.mem_bot] at hABmem
      exact ha12 (sub_eq_zero.mp hABmem).symm
    have hex_b : ∃ b ∈ B, (a2 - a1) + b ∉ B := by
      by_contra hall; push Not at hall
      exact hnot_stabB (mem_stab_iff_forall.mpr hall)
    obtain ⟨b0, hb0, hb0_not⟩ := hex_b
    let gshift := a1 - b0
    let B' := gshift +ᵥ B
    have hB'card : B'.card = B.card := Finset.card_vadd_finset gshift B
    have hAB'eq : A + B' = gshift +ᵥ (A + B) := by
      ext x; simp only [B', Finset.mem_add, Finset.mem_vadd_finset]
      constructor
      · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by change gshift + (a + b) = a + (gshift + b); abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a, ha, gshift + b, ⟨b, hb, rfl⟩, by change a + (gshift + b) = gshift + (a + b); abel⟩
    have hAB'card : (A + B').card = (A + B).card := by rw [hAB'eq, Finset.card_vadd_finset]
    have hstabAB' : stab (A + B') = ⊥ := by rw [hAB'eq, stab_vadd]; exact hHbot
    have hAB'_ne : (A ∩ B').Nonempty :=
      ⟨a1, Finset.mem_inter.mpr ⟨ha1, Finset.mem_vadd_finset.mpr ⟨b0, hb0, by simp [gshift]⟩⟩⟩
    have ha2_notB' : a2 ∉ B' := by
      intro hm; obtain ⟨b, hb, hbeq⟩ := Finset.mem_vadd_finset.mp hm
      have hbe : b = (a2 - a1) + b0 := by
        have : gshift + b = a2 := hbeq
        dsimp [gshift] at this
        calc b = (a2 - a1) + b0 + (a1 - b0 + b - a2) := by abel
          _ = (a2 - a1) + b0 := by rw [this, sub_self, add_zero]
      exact hb0_not (hbe ▸ hb)
    have hAB'_ltA : (A ∩ B').card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun heq => ha2_notB' (Finset.mem_inter.mp (heq ▸ ha2)).2⟩)
    -- Suffices to show `A.card + B'.card <= (A + B').card + 1`
    rw [← hB'card, ← hAB'card]
    -- Define DeVos convergents for `(A, B')`
    let isConv : Finset G → Prop := fun C =>
      C.Nonempty ∧ C ⊆ A + B' ∧
      (A ∩ B').card + ((A ∪ B') + subgroupFinset (stab C)).card ≤
        C.card + (subgroupFinset (stab C)).card
    -- `C0 = (A ∩ B') + (A ∪ B')` is a convergent!
    have hC0_conv : isConv ((A ∩ B') + (A ∪ B')) := by
      let C0 := (A ∩ B') + (A ∪ B')
      have hC0sub : C0 ⊆ A + B' := by
        intro x hx; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
        rw [Finset.mem_inter] at hu; rw [Finset.mem_union] at hv
        rcases hv with hvA | hvB'
        · exact Finset.mem_add.mpr ⟨v, hvA, u, hu.2, add_comm v u⟩
        · exact Finset.mem_add.mpr ⟨u, hu.1, v, hvB', rfl⟩
      have hC0ne : C0.Nonempty := hAB'_ne.add (hAne.mono Finset.subset_union_left)
      have hlt0 : C0.card + (A ∩ B').card < N := by
        have : C0.card ≤ (A + B').card := Finset.card_le_card hC0sub
        omega
      have hIH0 := ih (C0.card + (A ∩ B').card) hlt0 G (A ∩ B') (A ∪ B') (le_refl _)
        hAB'_ne (hAne.mono Finset.subset_union_left)
      have hle_inter : (A ∩ B').card ≤ ((A ∩ B') + subgroupFinset (stab C0)).card :=
        Finset.card_le_card (subset_add_subgroupFinset _ _)
      exact ⟨hC0ne, hC0sub, le_trans (Nat.add_le_add_right hle_inter _) hIH0⟩
    -- Choose a convergent `C` with minimal `|(stab C)|`
    let P : ℕ → Prop := fun k => ∃ C : Finset G, isConv C ∧ (subgroupFinset (stab C)).card = k
    have hexP : ∃ k, P k := ⟨_, _, hC0_conv, rfl⟩
    obtain ⟨C, hCconv, hKcard_min⟩ := Nat.find_spec hexP
    have hmin_conv : ∀ C' : Finset G, isConv C' →
        (subgroupFinset (stab C)).card ≤ (subgroupFinset (stab C')).card := fun C' hC' => by
      rw [hKcard_min]; exact Nat.find_min' hexP ⟨C', hC', rfl⟩
    let K := stab C
    -- If `K = ⊥`, we are IMMEDIATELY done!
    by_cases hKbot : K = ⊥
    · have hK1 : subgroupFinset K = {0} := by rw [hKbot]; ext x; simp [mem_subgroupFinset]
      have hC_bound := hCconv.2.2
      change (A ∩ B').card + ((A ∪ B') + subgroupFinset K).card ≤ C.card + (subgroupFinset K).card at hC_bound
      rw [hK1, hadd0 (A ∪ B'), Finset.card_singleton] at hC_bound
      have hC_le : C.card ≤ (A + B').card := Finset.card_le_card hCconv.2.1
      have hiu : (A ∪ B').card + (A ∩ B').card = A.card + B'.card :=
        Finset.card_union_add_card_inter A B'
      omega
    -- Otherwise `K ≠ ⊥`: derive contradiction by building a convergent `C' = C ∪ D` with `stab C' = L < K`!
    · exfalso
      have hK_not_stab : ¬ (K ≤ stab (A + B')) := by
        rw [hstabAB']; intro hle; apply hKbot; exact le_antisymm hle bot_le
      -- Pick `a ∈ A, b ∈ B'` such that `(a + b) +ᵥ K ⊈ A + B'`
      have hex_ab : ∃ a ∈ A, ∃ b ∈ B', ∃ k ∈ K, k + (a + b) ∉ A + B' := by
        by_contra hall; push Not at hall
        apply hK_not_stab; intro k hk
        rw [mem_stab_iff_forall]
        intro x hx; obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
        exact hall a ha b hb k hk
      obtain ⟨a, ha, b, hb, k0, hk0, hnotAB⟩ := hex_ab
      let Kf := subgroupFinset K
      let cosA := a +ᵥ Kf
      let cosB := b +ᵥ Kf
      let cosAB := (a + b) +ᵥ Kf
      let Aa := A ∩ cosA
      let Ba := B' ∩ cosA
      let Ab := A ∩ cosB
      let Bb := B' ∩ cosB
      have hAa_ne : Aa.Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_vadd_finset.mpr ⟨0, (mem_subgroupFinset K 0).mpr K.zero_mem, add_zero a⟩⟩⟩
      have hBb_ne : Bb.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_vadd_finset.mpr ⟨0, (mem_subgroupFinset K 0).mpr K.zero_mem, add_zero b⟩⟩⟩
      let D := (Aa + Bb) ∪ (Ab + Ba)
      have hD_ne : D.Nonempty := (hAa_ne.add hBb_ne).mono Finset.subset_union_left
      have hD_sub_AB : D ⊆ A + B' := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h1
          exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h2
          exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩
      have hD_sub_cosAB : D ⊆ cosAB := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h1
          obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
          obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
          refine Finset.mem_vadd_finset.mpr ⟨ku + kv, (mem_subgroupFinset K _).mpr
            (K.add_mem ((mem_subgroupFinset K _).mp hku) ((mem_subgroupFinset K _).mp hkv)),
            by change (a + b) + (ku + kv) = (a + ku) + (b + kv); abel⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h2
          obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
          obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
          refine Finset.mem_vadd_finset.mpr ⟨ku + kv, (mem_subgroupFinset K _).mpr
            (K.add_mem ((mem_subgroupFinset K _).mp hku) ((mem_subgroupFinset K _).mp hkv)),
            by change (a + b) + (ku + kv) = (b + ku) + (a + kv); abel⟩
      have hcosAB_not_sub : k0 + (a + b) ∈ cosAB ∧ k0 + (a + b) ∉ D :=
        ⟨Finset.mem_vadd_finset.mpr ⟨k0, (mem_subgroupFinset K _).mpr hk0, add_comm _ _⟩,
         fun hm => hnotAB (hD_sub_AB hm)⟩
      have hD_lt_K : D.card < Kf.card := by
        have hss : D ⊂ cosAB := Finset.ssubset_iff_subset_ne.mpr
          ⟨hD_sub_cosAB, fun heq => hcosAB_not_sub.2 (heq ▸ hcosAB_not_sub.1)⟩
        have hlt := Finset.card_lt_card hss
        rwa [Finset.card_vadd_finset] at hlt
      -- `C` is disjoint from `cosAB` (hence disjoint from `D`!)
      have hC_disj_cosAB : Disjoint C cosAB := by
        rw [Finset.disjoint_left]; intro x hxC hxcos
        obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hxcos
        have hkK : k ∈ K := (mem_subgroupFinset K k).mp hk
        have hdiff : k0 - k ∈ K := K.sub_mem hk0 hkK
        have hinC : (k0 - k) + (a + b + k) ∈ C := (mem_stab_iff_forall.mp hdiff) (a + b + k) hxC
        have heq : (k0 - k) + (a + b + k) = k0 + (a + b) := by abel
        exact hnotAB (hCconv.2.1 (heq ▸ hinC))
      have hC_disj_D : Disjoint C D := Finset.disjoint_of_subset_right hD_sub_cosAB hC_disj_cosAB
      let C' := C ∪ D
      let L := stab D
      have hL_le_K : L ≤ K := by
        intro g hg
        obtain ⟨d, hd⟩ := hD_ne
        have hd_cos : d ∈ cosAB := hD_sub_cosAB hd
        have hgd_cos : g + d ∈ cosAB := hD_sub_cosAB (mem_stab_iff_forall.mp hg d hd)
        obtain ⟨k1, hk1, h1⟩ := Finset.mem_vadd_finset.mp hd_cos
        obtain ⟨k2, hk2, h2⟩ := Finset.mem_vadd_finset.mp hgd_cos
        have hg_eq : g = k2 - k1 := by
          have h1' : a + b + k1 = d := h1
          have h2' : a + b + k2 = g + d := h2
          have : g + (a + b + k1) = a + b + k2 := by rw [h1', h2']
          calc g = k2 - k1 + (g + (a + b + k1) - (a + b + k2)) := by abel
            _ = k2 - k1 := by rw [this, sub_self, add_zero]
        rw [hg_eq]
        exact K.sub_mem ((mem_subgroupFinset K _).mp hk2) ((mem_subgroupFinset K _).mp hk1)
      have hL_lt_K : (subgroupFinset L).card < Kf.card := by
        obtain ⟨d, hd⟩ := hD_ne
        have hsub : d +ᵥ subgroupFinset L ⊆ D := by
          intro x hx; obtain ⟨l, hl, rfl⟩ := Finset.mem_vadd_finset.mp hx
          change d + l ∈ D
          rw [add_comm]; exact (mem_stab_iff_forall.mp ((mem_subgroupFinset L l).mp hl)) d hd
        have hle := Finset.card_le_card hsub
        rw [Finset.card_vadd_finset] at hle; omega
      -- Prove `stab C' = L`!
      have hstabC' : stab C' = L := by
        apply le_antisymm
        · intro g hg
          -- Show `g ∈ K` because `cosAB` is the unique `K`-coset with `0 < |C' ∩ cos| < |K|`!
          have hgK : g ∈ K := by
            by_contra hgNotK
            have hdisj_cos : Disjoint cosAB (g +ᵥ cosAB) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              obtain ⟨k1, hk1, rfl⟩ := Finset.mem_vadd_finset.mp hx1
              obtain ⟨y, hy, hyx⟩ := Finset.mem_vadd_finset.mp hx2
              obtain ⟨k2, hk2, rfl⟩ := Finset.mem_vadd_finset.mp hy
              have hgeq : g = k1 - k2 := by
                have : g + (a + b + k2) = a + b + k1 := hyx
                calc g = k1 - k2 + (g + (a + b + k2) - (a + b + k1)) := by abel
                  _ = k1 - k2 := by rw [this, sub_self, add_zero]
              exact hgNotK (hgeq ▸ K.sub_mem ((mem_subgroupFinset K _).mp hk1) ((mem_subgroupFinset K _).mp hk2))
            -- `g +ᵥ D ⊆ C' ∩ (g +ᵥ cosAB) = C ∩ (g +ᵥ cosAB)`
            have hsubC : g +ᵥ D ⊆ C := by
              intro x hx
              have hxC' : x ∈ C' := by
                have : x ∈ g +ᵥ C' := Finset.vadd_finset_subset_vadd_finset Finset.subset_union_right hx
                rwa [mem_stab_iff.mp hg] at this
              have hxNotD : x ∉ D := fun hxD =>
                Finset.disjoint_left.mp hdisj_cos (hD_sub_cosAB hxD)
                  (Finset.vadd_finset_subset_vadd_finset hD_sub_cosAB hx)
              rcases Finset.mem_union.mp hxC' with hc | hd
              · exact hc
              · exact absurd hd hxNotD
            obtain ⟨d, hd⟩ := hD_ne
            have hgdC : g + d ∈ C := hsubC (Finset.mem_vadd_finset.mpr ⟨d, hd, rfl⟩)
            -- Since `C` is `K`-periodic, ALL of `g +ᵥ cosAB` lies in `C ⊆ C'`!
            have hall_cos : g +ᵥ cosAB ⊆ C := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx
              obtain ⟨ky, hky, rfl⟩ := Finset.mem_vadd_finset.mp hy
              obtain ⟨kd, hkd, hdeq⟩ := Finset.mem_vadd_finset.mp (hD_sub_cosAB hd)
              have hdiff : ky - kd ∈ K :=
                K.sub_mem ((mem_subgroupFinset K _).mp hky) ((mem_subgroupFinset K _).mp hkd)
              have hmem := (mem_stab_iff_forall.mp hdiff) (g + d) hgdC
              have hdeq' : a + b + kd = d := hdeq
              have heq : (ky - kd) + (g + d) = g + (a + b + ky) := by rw [← hdeq']; abel
              change g + (a + b + ky) ∈ C; exact heq ▸ hmem
            -- Then `cosAB = (-g) +ᵥ (g +ᵥ cosAB) ⊆ (-g) +ᵥ C' = C'`, so `cosAB ⊆ D`!
            have hcos_sub_C' : cosAB ⊆ C' := by
              intro x hx
              have hgx : g + x ∈ C' := Finset.mem_union_left _ (hall_cos (Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩))
              have hneg := (mem_stab_iff_forall.mp ((stab C').neg_mem hg)) (g + x) hgx
              simpa using hneg
            have hcos_sub_D : cosAB ⊆ D := fun x hx =>
              (Finset.mem_union.mp (hcos_sub_C' hx)).resolve_left
                (fun hxC => Finset.disjoint_left.mp hC_disj_cosAB hxC hx)
            exact hcosAB_not_sub.2 (hcos_sub_D hcosAB_not_sub.1)
          -- Now `g ∈ K`, so `g` stabilizes `C`, hence `g` stabilizes `D = C' \ C`!
          rw [mem_stab_iff_forall]; intro d hd
          have hgdC' : g + d ∈ C' := (mem_stab_iff_forall.mp hg) d (Finset.mem_union_right _ hd)
          have hgdNotC : g + d ∉ C := fun hm =>
            Finset.disjoint_left.mp hC_disj_D
              (by simpa using (mem_stab_iff_forall.mp (K.neg_mem hgK)) (g + d) hm) hd
          exact (Finset.mem_union.mp hgdC').resolve_left hgdNotC
        · intro g hg
          exact stab_union_ge ⟨hL_le_K hg, hg⟩
      -- Now prove `C'` is a convergent!
      -- We need `((A ∪ B') + Lf).card + Kf.card <= ((A ∪ B') + Kf).card + D.card + Lf.card`!
      let Lf := subgroupFinset L
      let U := A ∪ B'
      have hcosA_sub_UK : cosA ⊆ U + Kf := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hx
        exact Finset.mem_add.mpr ⟨a, Finset.mem_union_left _ ha, k, hk, rfl⟩
      have hcosB_sub_UK : cosB ⊆ U + Kf := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hx
        exact Finset.mem_add.mpr ⟨b, Finset.mem_union_right _ hb, k, hk, rfl⟩
      have hUL_sub_UK : U + Lf ⊆ U + Kf := by
        intro x hx; obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
        exact Finset.mem_add.mpr ⟨u, hu, l, (mem_subgroupFinset K _).mpr (hL_le_K ((mem_subgroupFinset L _).mp hl)), rfl⟩
      have hUL_inter_cos : ∀ (c : G), (U + Lf) ∩ (c +ᵥ Kf) = (U ∩ (c +ᵥ Kf)) + Lf := by
        intro c; ext x; simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_vadd_finset,
          Kf, Lf, mem_subgroupFinset]
        constructor
        · rintro ⟨⟨u, hu, l, hl, rfl⟩, ⟨k, hk, hceq⟩⟩
          have hceq' : c + k = u + l := hceq
          refine ⟨u, ⟨hu, k - l, K.sub_mem hk (hL_le_K hl), ?_⟩, l, hl, rfl⟩
          change c + (k - l) = u
          calc c + (k - l) = (c + k) - l := by abel
            _ = (u + l) - l := by rw [hceq']
            _ = u := add_sub_cancel_right u l
        · rintro ⟨u, ⟨hu, k, hk, rfl⟩, l, hl, rfl⟩
          exact ⟨⟨c +ᵥ k, hu, l, hl, rfl⟩, ⟨k + l, K.add_mem hk (hL_le_K hl),
            by change c + (k + l) = (c + k) + l; abel⟩⟩
      have hmain_gap : (U + Lf).card + Kf.card ≤ (U + Kf).card + D.card + Lf.card := by
        by_cases hsame : cosA = cosB
        · -- Subcase A: `cosA = cosB`, so `Aa = Ab`, `Ba = Bb`, `D = Aa + Bb`!
          have hD_eq : D = Aa + Bb := by
            have h1 : Ab = Aa := by dsimp [Ab, Aa]; rw [← hsame]
            have h2 : Ba = Bb := by dsimp [Ba, Bb]; rw [← hsame]
            dsimp [D]; rw [h1, h2, Finset.union_idempotent]
          have hlt_D : (Aa + Bb).card + Aa.card < N := by
            have h1 : (Aa + Bb).card ≤ D.card := Finset.card_le_card Finset.subset_union_left
            have hCpos := hCconv.1.card_pos
            have hCD : C.card + D.card ≤ (A + B').card := by
              rw [← Finset.card_union_of_disjoint hC_disj_D]
              exact Finset.card_le_card (Finset.union_subset hCconv.2.1 hD_sub_AB)
            have hAa_le : Aa.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
            omega
          have hIH_D := ih ((Aa + Bb).card + Aa.card) hlt_D G Aa Bb (le_refl _) hAa_ne hBb_ne
          rw [← hD_eq] at hIH_D
          have hUcos : (U ∩ cosA) + Lf = (Aa + Lf) ∪ (Bb + Lf) := by
            have h1 : U ∩ cosA = Aa ∪ Bb := by
              dsimp [U, Aa, Bb]; rw [← hsame, Finset.union_inter_distrib_right]
            rw [h1, Finset.union_add]
          have hsplit_UK : (U + Kf).card = ((U + Kf) \ cosA).card + Kf.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card hcosA_sub_UK
            rw [Finset.card_vadd_finset] at h1; exact h1.symm
          have hsplit_UL : (U + Lf).card = ((U + Lf) \ cosA).card + ((U + Lf) ∩ cosA).card :=
            (Finset.card_sdiff_add_card_inter _ _).symm
          have hrest_le : ((U + Lf) \ cosA).card ≤ ((U + Kf) \ cosA).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff hUL_sub_UK (le_refl _))
          have hcos_le : ((U + Lf) ∩ cosA).card ≤ (Aa + Lf).card + (Bb + Lf).card := by
            rw [hUL_inter_cos, hUcos]; exact Finset.card_union_le _ _
          change (Aa + Lf).card + (Bb + Lf).card ≤ D.card + Lf.card at hIH_D
          omega
        · -- Subcase B: `cosA ≠ cosB` -> `cosA` and `cosB` are disjoint!
          have hdisjAB_cos : Disjoint cosA cosB := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            apply hsame
            obtain ⟨k1, hk1, h1⟩ := Finset.mem_vadd_finset.mp hx1
            obtain ⟨k2, hk2, h2⟩ := Finset.mem_vadd_finset.mp hx2
            have hab_K : a - b ∈ K := by
              have : a + k1 = b + k2 := h1.trans h2.symm
              have heq : a - b = k2 - k1 := by
                calc a - b = k2 - k1 + ((a + k1) - (b + k2)) := by abel
                  _ = k2 - k1 := by rw [this, sub_self, add_zero]
              rw [heq]; exact K.sub_mem ((mem_subgroupFinset K _).mp hk2) ((mem_subgroupFinset K _).mp hk1)
            ext y; simp only [cosA, cosB, Finset.mem_vadd_finset, Kf, mem_subgroupFinset]
            constructor
            · rintro ⟨k, hk, rfl⟩
              exact ⟨(a - b) + k, K.add_mem hab_K hk, by change b + ((a - b) + k) = a + k; abel⟩
            · rintro ⟨k, hk, rfl⟩
              exact ⟨k - (a - b), K.sub_mem hk hab_K, by change a + (k - (a - b)) = b + k; abel⟩
          -- Split `U + Kf` and `U + Lf` along `cosA ∪ cosB`!
          have hcosAB_sub_UK : cosA ∪ cosB ⊆ U + Kf := Finset.union_subset hcosA_sub_UK hcosB_sub_UK
          have hsplit_UK : (U + Kf).card = ((U + Kf) \ (cosA ∪ cosB)).card + 2 * Kf.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card hcosAB_sub_UK
            rw [Finset.card_union_of_disjoint hdisjAB_cos, Finset.card_vadd_finset,
              Finset.card_vadd_finset, ← two_mul] at h1
            exact h1.symm
          have hsplit_UL : (U + Lf).card =
              ((U + Lf) \ (cosA ∪ cosB)).card + ((U + Lf) ∩ cosA).card + ((U + Lf) ∩ cosB).card := by
            have h1 := Finset.card_sdiff_add_card_inter (U + Lf) (cosA ∪ cosB)
            rw [Finset.inter_union_distrib_left,
              Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
                (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjAB_cos))] at h1
            omega
          have hrest_le : ((U + Lf) \ (cosA ∪ cosB)).card ≤ ((U + Kf) \ (cosA ∪ cosB)).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff hUL_sub_UK (le_refl _))
          -- Apply `coset_pair_bound` on the quotient group `K ⧸ L_in_K`!
          let L_in_K : AddSubgroup K := L.comap K.subtype
          let qK := QuotientAddGroup.mk' L_in_K
          -- Shift `Aa, Ba` into `K` via `-a`, `Ab, Bb` into `K` via `-b`, `D` into `K` via `-(a+b)`!
          let liftK : ∀ (c : G) (X : Finset G), X ⊆ c +ᵥ Kf → Finset K := fun c X hX =>
            Finset.univ.filter (fun k : K => c + k.val ∈ X)
          have hlift_card : ∀ (c : G) (X : Finset G) (hX : X ⊆ c +ᵥ Kf),
              (liftK c X hX).card = X.card := by
            intro c X hX
            refine Finset.card_bij (fun k _ => c + k.val) ?_ ?_ ?_
            · intro k hk; exact (Finset.mem_filter.mp hk).2
            · intro k1 _ k2 _ heq; exact Subtype.ext (add_left_cancel heq)
            · intro x hx
              obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp (hX hx)
              exact ⟨⟨k, (mem_subgroupFinset K k).mp hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          have hlift_mem : ∀ (c : G) (X : Finset G) (hX : X ⊆ c +ᵥ Kf) (k : K),
              k ∈ liftK c X hX ↔ c + k.val ∈ X := fun c X hX k => by
            simp [liftK]
          let AaK := liftK a Aa Finset.inter_subset_right
          let BaK := liftK a Ba Finset.inter_subset_right
          let AbK := liftK b Ab Finset.inter_subset_right
          let BbK := liftK b Bb Finset.inter_subset_right
          let DK := liftK (a + b) D hD_sub_cosAB
          have hDK_eq : DK = (AaK + BbK) ∪ (AbK + BaK) := by
            ext k; dsimp only [DK, AaK, BaK, AbK, BbK]
            simp only [Finset.mem_union, Finset.mem_add, hlift_mem, D]
            constructor
            · rintro (h1 | h2)
              · left
                obtain ⟨u, hu, v, hv, huv⟩ := h1
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
                obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, hu,
                  ⟨kv, (mem_subgroupFinset K _).mp hkv⟩, hv, Subtype.ext ?_⟩
                change ku + kv = k.val
                have : a + ku + (b + kv) = a + b + k.val := huv
                calc ku + kv = k.val + ((a + ku + (b + kv)) - (a + b + k.val)) := by abel
                  _ = k.val := by rw [this, sub_self, add_zero]
              · right
                obtain ⟨u, hu, v, hv, huv⟩ := h2
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
                obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, hu,
                  ⟨kv, (mem_subgroupFinset K _).mp hkv⟩, hv, Subtype.ext ?_⟩
                change ku + kv = k.val
                have : b + ku + (a + kv) = a + b + k.val := huv
                calc ku + kv = k.val + ((b + ku + (a + kv)) - (a + b + k.val)) := by abel
                  _ = k.val := by rw [this, sub_self, add_zero]
            · rintro (⟨k1, hk1, k2, hk2, rfl⟩ | ⟨k1, hk1, k2, hk2, rfl⟩)
              · left; exact ⟨a + k1.val, hk1, b + k2.val, hk2, by change _ = a + b + (k1.val + k2.val); abel⟩
              · right; exact ⟨b + k1.val, hk1, a + k2.val, hk2, by change _ = a + b + (k1.val + k2.val); abel⟩
          have hstabDK : stab DK = L_in_K := by
            ext k; dsimp only [DK]
            simp only [L_in_K, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
              mem_stab_iff_forall, hlift_mem, L]
            constructor
            · intro hk x hx
              obtain ⟨kx, hkx, rfl⟩ := Finset.mem_vadd_finset.mp (hD_sub_cosAB hx)
              have h1 := hk ⟨kx, (mem_subgroupFinset K _).mp hkx⟩ hx
              change a + b + (k.val + kx) ∈ D at h1
              have heq : k.val + (a + b + kx) = a + b + (k.val + kx) := by abel
              exact heq ▸ h1
            · intro hk x hx
              have h1 := hk (a + b + x.val) hx
              have heq : k.val + (a + b + x.val) = a + b + (k + x).val := by
                change k.val + (a + b + x.val) = a + b + (k.val + x.val); abel
              exact heq ▸ h1
          have hLf_eq_LinK : (subgroupFinset L_in_K).card = Lf.card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact (mem_subgroupFinset L k.val).mpr ((mem_subgroupFinset L_in_K k).mp hk)
            · intro k1 _ k2 _ h; exact Subtype.ext h
            · intro l hl
              have hlL : l ∈ L := (mem_subgroupFinset L l).mp hl
              exact ⟨⟨l, hL_le_K hlL⟩, (mem_subgroupFinset L_in_K _).mpr hlL, rfl⟩
          -- Project into `G' := K ⧸ L_in_K`!
          let A1q := AaK.image qK
          let B1q := BaK.image qK
          let A2q := AbK.image qK
          let B2q := BbK.image qK
          have hA1q_ne : A1q.Nonempty := by
            have hpos : 0 < AaK.card := by rw [hlift_card a Aa Finset.inter_subset_right]; exact hAa_ne.card_pos
            exact (Finset.card_pos.mp hpos).image qK
          have hB2q_ne : B2q.Nonempty := by
            have hpos : 0 < BbK.card := by rw [hlift_card b Bb Finset.inter_subset_right]; exact hBb_ne.card_pos
            exact (Finset.card_pos.mp hpos).image qK
          have hDq_eq : (A1q + B2q) ∪ (A2q + B1q) = DK.image qK := by
            rw [hDK_eq, Finset.image_union, image_quot_add, image_quot_add]
          have hDq_ne_univ : (A1q + B2q) ∪ (A2q + B1q) ≠ Finset.univ := by
            rw [hDq_eq]; intro heq
            have h1 := card_eq_quot_of_le_stab (C := DK) (H := L_in_K) (le_of_eq hstabDK.symm)
            rw [heq, Finset.card_univ, card_subgroupFinset, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card,
              ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L_in_K,
              Nat.card_eq_fintype_card, ← card_subgroupFinset K,
              hlift_card (a + b) D hD_sub_cosAB] at h1
            change D.card = Kf.card at h1; omega
          have hstabDq : stab ((A1q + B2q) ∪ (A2q + B1q)) = ⊥ := by
            rw [hDq_eq]
            ext q
            obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L_in_K q
            rw [AddSubgroup.mem_bot, mem_stab_iff_forall]
            constructor
            · intro hx
              have hx' : x ∈ stab DK := by
                rw [mem_stab_iff_forall]; intro y hy
                have hmem : qK x + qK y ∈ DK.image qK := hx (qK y) (Finset.mem_image_of_mem qK hy)
                obtain ⟨z, hz, hqz⟩ := Finset.mem_image.mp hmem
                have hdiff : x + y - z ∈ L_in_K := by
                  have hq' : qK (x + y) = qK z := by rw [map_add]; exact hqz.symm
                  have h1 : -z + (x + y) ∈ L_in_K := (QuotientAddGroup.eq).mp hq'.symm
                  convert h1 using 1; abel
                have hstab_in : x + y - z ∈ stab DK := hstabDK.symm ▸ hdiff
                have := (mem_stab_iff_forall (C := DK)).mp hstab_in z hz
                convert this using 1; abel
              have : x ∈ L_in_K := hstabDK ▸ hx'
              exact (QuotientAddGroup.eq_zero_iff x).mpr this
            · intro hx y hy
              rw [hx, zero_add]; exact hy
          have hDq_lt_AB : (DK.image qK).card < (A + B').card := by
            have h1 : (DK.image qK).card ≤ DK.card := Finset.card_image_le
            rw [hlift_card (a + b) D hD_sub_cosAB] at h1
            have hCpos := hCconv.1.card_pos
            have hCD : C.card + D.card ≤ (A + B').card := by
              rw [← Finset.card_union_of_disjoint hC_disj_D]
              exact Finset.card_le_card (Finset.union_subset hCconv.2.1 hD_sub_AB)
            omega
          have hK1q : A1q.card + B2q.card ≤ (A1q + B2q).card + (subgroupFinset (stab (A1q + B2q))).card := by
            have hlt1 : (A1q + B2q).card + A1q.card < N := by
              have h1 : (A1q + B2q).card ≤ (DK.image qK).card := by
                rw [← hDq_eq]; exact Finset.card_le_card Finset.subset_union_left
              have h2 : A1q.card ≤ A.card := by
                calc A1q.card ≤ AaK.card := Finset.card_image_le
                  _ = Aa.card := hlift_card a Aa Finset.inter_subset_right
                  _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            have hIH1 := ih ((A1q + B2q).card + A1q.card) hlt1 (K ⧸ L_in_K) A1q B2q (le_refl _) hA1q_ne hB2q_ne
            have hle1 : A1q.card ≤ (A1q + subgroupFinset (stab (A1q + B2q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            have hle2 : B2q.card ≤ (B2q + subgroupFinset (stab (A1q + B2q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            omega
          have hK2q : A2q.Nonempty → B1q.Nonempty →
              A2q.card + B1q.card ≤ (A2q + B1q).card + (subgroupFinset (stab (A2q + B1q))).card := by
            intro hA2qne hB1qne
            have hlt2 : (A2q + B1q).card + A2q.card < N := by
              have h1 : (A2q + B1q).card ≤ (DK.image qK).card := by
                rw [← hDq_eq]; exact Finset.card_le_card Finset.subset_union_right
              have h2 : A2q.card ≤ A.card := by
                calc A2q.card ≤ AbK.card := Finset.card_image_le
                  _ = Ab.card := hlift_card b Ab Finset.inter_subset_right
                  _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            have hIH2 := ih ((A2q + B1q).card + A2q.card) hlt2 (K ⧸ L_in_K) A2q B1q (le_refl _) hA2qne hB1qne
            have hle1 : A2q.card ≤ (A2q + subgroupFinset (stab (A2q + B1q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            have hle2 : B1q.card ≤ (B1q + subgroupFinset (stab (A2q + B1q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            omega
          have hpair := coset_pair_bound A1q B1q A2q B2q hA1q_ne hB2q_ne hDq_ne_univ hstabDq hK1q hK2q
          rw [hDq_eq] at hpair
          -- Multiply `hpair` by `|L|` and connect to `((U + Lf) ∩ cosA).card` and `((U + Lf) ∩ cosB).card`!
          have hcard_K_mul : Fintype.card (K ⧸ L_in_K) * Lf.card = Kf.card := by
            rw [← hLf_eq_LinK, card_subgroupFinset, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card,
              ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L_in_K,
              Nat.card_eq_fintype_card, ← card_subgroupFinset K]
          have hcard_D_mul : (DK.image qK).card * Lf.card = D.card := by
            rw [← hLf_eq_LinK, ← card_eq_quot_of_le_stab (le_of_eq hstabDK.symm),
              hlift_card (a + b) D hD_sub_cosAB]
          have hcard_Ua_mul : ((U + Lf) ∩ cosA).card = (A1q ∪ B1q).card * Lf.card := by
            rw [hUL_inter_cos, ← hLf_eq_LinK]
            have hsubA : (U ∩ cosA) + Lf ⊆ cosA := by
              intro x hx; obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
              obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
              exact Finset.mem_vadd_finset.mpr ⟨ku + l, (mem_subgroupFinset K _).mpr
                (K.add_mem ((mem_subgroupFinset K _).mp hku) (hL_le_K ((mem_subgroupFinset L _).mp hl))),
                by change a + (ku + l) = (a + ku) + l; abel⟩
            rw [← hlift_card a ((U ∩ cosA) + Lf) hsubA]
            have hlift_eq : liftK a ((U ∩ cosA) + Lf) hsubA = (AaK ∪ BaK) + subgroupFinset L_in_K := by
              ext k; dsimp only [AaK, BaK]
              simp only [hlift_mem, Finset.mem_add, Finset.mem_union, mem_subgroupFinset,
                L_in_K, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Lf, U, Aa, Ba, Finset.mem_inter]
              constructor
              · rintro ⟨u, ⟨huAB, huCos⟩, l, hlL, hul⟩
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp huCos
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, ?_, ⟨l, hL_le_K hlL⟩, hlL, Subtype.ext ?_⟩
                · rcases huAB with huA | huB
                  · left; exact ⟨huA, huCos⟩
                  · right; exact ⟨huB, huCos⟩
                · change ku + l = k.val
                  have : a + ku + l = a + k.val := hul
                  calc ku + l = k.val + ((a + ku + l) - (a + k.val)) := by abel
                    _ = k.val := by rw [this, sub_self, add_zero]
              · rintro ⟨k1, hk1, k2, hk2, rfl⟩
                refine ⟨a + k1.val, ?_, k2.val, hk2, by change _ = a + (k1.val + k2.val); abel⟩
                rcases hk1 with h1 | h1
                · exact ⟨Or.inl h1.1, h1.2⟩
                · exact ⟨Or.inr h1.1, h1.2⟩
            rw [hlift_eq, card_add_subgroupFinset_eq_quot, Finset.image_union]
          have hcard_Ub_mul : ((U + Lf) ∩ cosB).card = (A2q ∪ B2q).card * Lf.card := by
            rw [hUL_inter_cos, ← hLf_eq_LinK]
            have hsubB : (U ∩ cosB) + Lf ⊆ cosB := by
              intro x hx; obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
              obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
              exact Finset.mem_vadd_finset.mpr ⟨ku + l, (mem_subgroupFinset K _).mpr
                (K.add_mem ((mem_subgroupFinset K _).mp hku) (hL_le_K ((mem_subgroupFinset L _).mp hl))),
                by change b + (ku + l) = (b + ku) + l; abel⟩
            rw [← hlift_card b ((U ∩ cosB) + Lf) hsubB]
            have hlift_eq : liftK b ((U ∩ cosB) + Lf) hsubB = (AbK ∪ BbK) + subgroupFinset L_in_K := by
              ext k; dsimp only [AbK, BbK]
              simp only [hlift_mem, Finset.mem_add, Finset.mem_union, mem_subgroupFinset,
                L_in_K, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Lf, U, Ab, Bb, Finset.mem_inter]
              constructor
              · rintro ⟨u, ⟨huAB, huCos⟩, l, hlL, hul⟩
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp huCos
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, ?_, ⟨l, hL_le_K hlL⟩, hlL, Subtype.ext ?_⟩
                · rcases huAB with huA | huB
                  · left; exact ⟨huA, huCos⟩
                  · right; exact ⟨huB, huCos⟩
                · change ku + l = k.val
                  have : b + ku + l = b + k.val := hul
                  calc ku + l = k.val + ((b + ku + l) - (b + k.val)) := by abel
                    _ = k.val := by rw [this, sub_self, add_zero]
              · rintro ⟨k1, hk1, k2, hk2, rfl⟩
                refine ⟨b + k1.val, ?_, k2.val, hk2, by change _ = b + (k1.val + k2.val); abel⟩
                rcases hk1 with h1 | h1
                · exact ⟨Or.inl h1.1, h1.2⟩
                · exact ⟨Or.inr h1.1, h1.2⟩
            rw [hlift_eq, card_add_subgroupFinset_eq_quot, Finset.image_union]
          have hmul_pair : ((U + Lf) ∩ cosA).card + ((U + Lf) ∩ cosB).card ≤
              Kf.card + D.card + Lf.card := by
            rw [hcard_Ua_mul, hcard_Ub_mul, ← Nat.add_mul]
            calc ((A1q ∪ B1q).card + (A2q ∪ B2q).card) * Lf.card
                ≤ (Fintype.card (K ⧸ L_in_K) + (DK.image qK).card + 1) * Lf.card :=
                  Nat.mul_le_mul_right _ hpair
              _ = Fintype.card (K ⧸ L_in_K) * Lf.card + (DK.image qK).card * Lf.card + Lf.card := by ring
              _ = Kf.card + D.card + Lf.card := by rw [hcard_K_mul, hcard_D_mul]
          omega
      have hC'conv : isConv C' := by
        refine ⟨hCconv.1.mono Finset.subset_union_left, Finset.union_subset hCconv.2.1 hD_sub_AB, ?_⟩
        rw [hstabC', Finset.card_union_of_disjoint hC_disj_D]
        have hC_bound := hCconv.2.2
        change (A ∩ B').card + (U + Kf).card ≤ C.card + Kf.card at hC_bound
        change (A ∩ B').card + (U + Lf).card ≤ C.card + D.card + Lf.card
        omega
      have hge := hmin_conv C' hC'conv
      rw [hstabC'] at hge
      exact absurd hge (not_le_of_gt hL_lt_K)

private lemma kneser_diff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Finset G) (hS : S.Nonempty) (hT : T.Nonempty) :
    let D := (S ×ˢ T).image (fun p : G × G => p.1 - p.2)
    let H := stab D
    (S + subgroupFinset H).card + (T + subgroupFinset H).card ≤ D.card + (subgroupFinset H).card := by
  intro D H
  let negT := T.image (fun y => -y)
  have hnegT_ne : negT.Nonempty := hT.image _
  have hD_eq : D = S + negT := by
    ext x; simp only [D, negT, Finset.mem_image, Finset.mem_product, Finset.mem_add]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, -b, ⟨b, hb, rfl⟩, (sub_eq_add_neg a b).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨(a, b), ⟨ha, hb⟩, sub_eq_add_neg a b⟩
  have hK := kneser_strong ((S + negT).card + S.card) G S negT (le_refl _) hS hnegT_ne
  rw [← hD_eq] at hK
  have hnegT_H : (negT + subgroupFinset H).card = (T + subgroupFinset H).card := by
    have heq : negT + subgroupFinset H = (T + subgroupFinset H).image (fun y => -y) := by
      ext x; simp only [negT, Finset.mem_add, Finset.mem_image, mem_subgroupFinset]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, k, hk, rfl⟩
        exact ⟨b - k, ⟨b, hb, -k, H.neg_mem hk, (sub_eq_add_neg b k).symm⟩, by abel⟩
      · rintro ⟨_, ⟨b, hb, k, hk, rfl⟩, rfl⟩
        exact ⟨-b, ⟨b, hb, rfl⟩, -k, H.neg_mem hk, by abel⟩
    rw [heq, Finset.card_image_of_injective _ neg_injective]
  rwa [hnegT_H] at hK

/-! ### Cyclic Subgroup Generator in `ZMod L` -/

/-- Every subgroup `H <= ZMod L` of order `h` (with `q = L / h`) satisfies `(q : ZMod L) ∈ H`. -/
private lemma zmod_subgroup_index_mem {L : ℕ} [NeZero L] (H : AddSubgroup (ZMod L)) :
    let h := (subgroupFinset H).card
    let q := L / h
    q * h = L ∧ ((q : ℕ) : ZMod L) ∈ H := by
  intro h q
  have hL_pos : 0 < L := NeZero.pos L
  have h_pos : 0 < h := card_pos_subgroupFinset H
  have hdvd : h ∣ L := by
    have h1 := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, ← card_subgroupFinset H] at h1
  have hqh : q * h = L := Nat.div_mul_cancel hdvd
  refine ⟨hqh, ?_⟩
  -- Every `x ∈ H` satisfies `h • x = 0`, hence `q ∣ x.val`!
  let Sq : Finset (ZMod L) := (Finset.range h).image (fun j => ((j * q : ℕ) : ZMod L))
  have hsub : subgroupFinset H ⊆ Sq := by
    intro x hx
    have hxH : x ∈ H := (mem_subgroupFinset H x).mp hx
    have hnsmul : h • (⟨x, hxH⟩ : H) = 0 := by
      have : Fintype.card H • (⟨x, hxH⟩ : H) = 0 := card_nsmul_eq_zero
      rwa [← card_subgroupFinset H] at this
    have hx0 : h • x = 0 := congrArg Subtype.val hnsmul
    have hcast : ((h * x.val : ℕ) : ZMod L) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hx0
    have hdvdL : L ∣ h * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hq_dvd : q ∣ x.val := by
      obtain ⟨t, ht⟩ := hdvdL
      have ht' : h * x.val = h * (q * t) := by
        calc h * x.val = L * t := ht
        _ = (q * h) * t := by rw [hqh]
        _ = h * (q * t) := by ring
      exact ⟨t, Nat.eq_of_mul_eq_mul_left h_pos ht'⟩
    obtain ⟨j, hj⟩ := hq_dvd
    have hj_lt : j < h := by
      have hxlt : x.val < L := ZMod.val_lt x
      have : q * j < q * h := by omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le q)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
  have hSq_le : Sq.card ≤ h := le_trans Finset.card_image_le (by simp)
  have hHeq : subgroupFinset H = Sq := Finset.eq_of_subset_of_card_le hsub hSq_le
  by_cases hh1 : h = 1
  · have hqL : q = L := by rw [hh1, mul_one] at hqh; exact hqh
    rw [hqL, ZMod.natCast_self]; exact H.zero_mem
  · have h1lt : 1 < h := by omega
    have hmemSq : ((q : ℕ) : ZMod L) ∈ Sq :=
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr h1lt, by simp⟩
    exact (mem_subgroupFinset H _).mp (hHeq ▸ hmemSq)

/-! ### Main Theorem: Kneser `S != T` Jumps + 3-Line Kneser-Doubling Bound -/

theorem kneser_bounds (L : ℕ) [NeZero L] (hL10 : 10 ≤ L)
    (S T : Finset (ZMod L)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hS2 : ∀ x ∈ S, x + 2 ∉ S) (hT2 : ∀ y ∈ T, y + 2 ∉ T) :
    let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
    (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
    (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
    (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
    (∀ k : ℕ, 3 ≤ k →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
      2 * S.card + T.card ≤ L - k + 2 + L / (k - 1)) := by
  intro D
  let H := stab D
  let h := (subgroupFinset H).card
  let q := L / h
  have h_pos : 0 < h := card_pos_subgroupFinset H
  obtain ⟨hqh, hqH⟩ := zmod_subgroup_index_mem H
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    change q * h = L at hqh; rw [hq0, zero_mul] at hqh; omega
  let rS := (S.image (QuotientAddGroup.mk' H)).card
  let rT := (T.image (QuotientAddGroup.mk' H)).card
  let rD := (D.image (QuotientAddGroup.mk' H)).card
  have hSH_card : (S + subgroupFinset H).card = rS * h := card_add_subgroupFinset_eq_quot S H
  have hTH_card : (T + subgroupFinset H).card = rT * h := card_add_subgroupFinset_eq_quot T H
  have hD_card : D.card = rD * h := card_eq_quot_of_le_stab (le_refl H)
  have hS_le : S.card ≤ rS * h := by
    rw [← hSH_card]; exact Finset.card_le_card (subset_add_subgroupFinset S H)
  have hT_le : T.card ≤ rT * h := by
    rw [← hTH_card]; exact Finset.card_le_card (subset_add_subgroupFinset T H)
  have hrD_pos : 0 < rD := by
    obtain ⟨x, hx⟩ := hS; obtain ⟨y, hy⟩ := hT
    have hDne : D.Nonempty := ⟨x - y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
    exact (hDne.image _).card_pos
  have hrD_le_q : rD ≤ q := by
    have h1 : D.card ≤ L := by
      calc D.card ≤ Fintype.card (ZMod L) := Finset.card_le_univ D
        _ = L := ZMod.card L
    rw [hD_card, ← hqh] at h1
    exact Nat.le_of_mul_le_mul_right h1 h_pos
  have hkneser := kneser_diff S T hS hT
  change (S + subgroupFinset H).card + (T + subgroupFinset H).card ≤ D.card + h at hkneser
  rw [hSH_card, hTH_card, hD_card] at hkneser
  have hr_sum : rS + rT ≤ rD + 1 := by
    have : (rS + rT) * h ≤ (rD + 1) * h := by
      rw [Nat.add_mul, Nat.add_mul, one_mul]; exact hkneser
    exact Nat.le_of_mul_le_mul_right this h_pos
  -- Exclude `q = 2` whenever `L < 3 * S.card` and `L < 3 * T.card`!
  have hq_ne_two : L < 3 * S.card → L < 3 * T.card → q ≠ 2 := by
    intro hS3 hT3 hq2
    have h2H : (2 : ZMod L) ∈ H := by
      have : ((2 : ℕ) : ZMod L) ∈ H := hq2 ▸ hqH
      simpa using this
    have hrS2 : 2 ≤ rS := by
      by_contra hlt2
      have hrS1 : rS = 1 := by have : 0 < rS := (hS.image _).card_pos; omega
      have h2S_sub : (2 : ZMod L) +ᵥ S ⊆ S + subgroupFinset H := by
        intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.mp hx
        exact Finset.mem_add.mpr ⟨s, hs, 2, (mem_subgroupFinset H 2).mpr h2H, add_comm s 2⟩
      have hdisj : Disjoint S ((2 : ZMod L) +ᵥ S) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.mp hx2
        exact hS2 s hs (by change (2 : ZMod L) + s ∈ S at hx1; rwa [add_comm] at hx1)
      have h2le : 2 * S.card ≤ h := by
        calc 2 * S.card = S.card + ((2 : ZMod L) +ᵥ S).card := by rw [Finset.card_vadd_finset, two_mul]
          _ = (S ∪ ((2 : ZMod L) +ᵥ S)).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (S + subgroupFinset H).card := Finset.card_le_card (Finset.union_subset (subset_add_subgroupFinset S H) h2S_sub)
          _ = h := by rw [hSH_card, hrS1, one_mul]
      change q * h = L at hqh; rw [hq2] at hqh; omega
    have hrT2 : 2 ≤ rT := by
      by_contra hlt2
      have hrT1 : rT = 1 := by have : 0 < rT := (hT.image _).card_pos; omega
      have h2T_sub : (2 : ZMod L) +ᵥ T ⊆ T + subgroupFinset H := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_vadd_finset.mp hx
        exact Finset.mem_add.mpr ⟨t, ht, 2, (mem_subgroupFinset H 2).mpr h2H, add_comm t 2⟩
      have hdisj : Disjoint T ((2 : ZMod L) +ᵥ T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨t, ht, rfl⟩ := Finset.mem_vadd_finset.mp hx2
        exact hT2 t ht (by change (2 : ZMod L) + t ∈ T at hx1; rwa [add_comm] at hx1)
      have h2le : 2 * T.card ≤ h := by
        calc 2 * T.card = T.card + ((2 : ZMod L) +ᵥ T).card := by rw [Finset.card_vadd_finset, two_mul]
          _ = (T ∪ ((2 : ZMod L) +ᵥ T)).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (T + subgroupFinset H).card := Finset.card_le_card (Finset.union_subset (subset_add_subgroupFinset T H) h2T_sub)
          _ = h := by rw [hTH_card, hrT1, one_mul]
      change q * h = L at hqh; rw [hq2] at hqh; omega
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Jump 1: `L < 3|S|, L < 3|T| => 3L <= 5|D|`
    intro hS3 hT3
    have hqne2 := hq_ne_two hS3 hT3
    rw [hD_card]
    by_cases hq1 : q = 1
    · have : rD = 1 := by omega
      calc 3 * L = 3 * (q * h) := by rw [hqh]
        _ ≤ 5 * (rD * h) := by rw [hq1, this]; omega
    · have hq3 : 3 ≤ q := by omega
      have hrS_gt : q < 3 * rS := by
        have : q * h < (3 * rS) * h := by rw [hqh, mul_assoc]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      have hrT_gt : q < 3 * rT := by
        have : q * h < (3 * rT) * h := by rw [hqh, mul_assoc]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      have hr_ineq : 3 * q ≤ 5 * rD := by omega
      calc 3 * L = 3 * (q * h) := by rw [hqh]
        _ = (3 * q) * h := by ring
        _ ≤ (5 * rD) * h := Nat.mul_le_mul_right h hr_ineq
        _ = 5 * (rD * h) := by ring
  · -- Jump 2: `2L < 5|S|, 2L < 5|T| => 5L <= 7|D|`
    intro hS5 hT5
    have hqne2 := hq_ne_two (by omega) (by omega)
    rw [hD_card]
    by_cases hq1 : q = 1
    · have : rD = 1 := by omega
      calc 5 * L = 5 * (q * h) := by rw [hqh]
        _ ≤ 7 * (rD * h) := by rw [hq1, this]; omega
    · have hq3 : 3 ≤ q := by omega
      have hrS_gt : 2 * q < 5 * rS := by
        have : (2 * q) * h < (5 * rS) * h := by
          calc (2 * q) * h = 2 * L := by rw [mul_assoc, hqh]
            _ < 5 * S.card := hS5
            _ ≤ 5 * (rS * h) := Nat.mul_le_mul_left 5 hS_le
            _ = (5 * rS) * h := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hrT_gt : 2 * q < 5 * rT := by
        have : (2 * q) * h < (5 * rT) * h := by
          calc (2 * q) * h = 2 * L := by rw [mul_assoc, hqh]
            _ < 5 * T.card := hT5
            _ ≤ 5 * (rT * h) := Nat.mul_le_mul_left 5 hT_le
            _ = (5 * rT) * h := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hr_ineq : 5 * q ≤ 7 * rD := by
        by_cases hq7 : 7 ≤ q
        · omega
        · have : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
          rcases this with h | h | h | h <;> rw [h] at hrS_gt hrT_gt ⊢ <;> omega
      calc 5 * L = 5 * (q * h) := by rw [hqh]
        _ = (5 * q) * h := by ring
        _ ≤ (7 * rD) * h := Nat.mul_le_mul_right h hr_ineq
        _ = 7 * (rD * h) := by ring
  · -- Jump 3: `3L < 7|S|, 3L < 7|T| => 3L <= 4|D|`
    intro hS7 hT7
    have hqne2 := hq_ne_two (by omega) (by omega)
    rw [hD_card]
    by_cases hq1 : q = 1
    · have : rD = 1 := by omega
      calc 3 * L = 3 * (q * h) := by rw [hqh]
        _ ≤ 4 * (rD * h) := by rw [hq1, this]; omega
    · have hq3 : 3 ≤ q := by omega
      have hrS_gt : 3 * q < 7 * rS := by
        have : (3 * q) * h < (7 * rS) * h := by
          calc (3 * q) * h = 3 * L := by rw [mul_assoc, hqh]
            _ < 7 * S.card := hS7
            _ ≤ 7 * (rS * h) := Nat.mul_le_mul_left 7 hS_le
            _ = (7 * rS) * h := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hrT_gt : 3 * q < 7 * rT := by
        have : (3 * q) * h < (7 * rT) * h := by
          calc (3 * q) * h = 3 * L := by rw [mul_assoc, hqh]
            _ < 7 * T.card := hT7
            _ ≤ 7 * (rT * h) := Nat.mul_le_mul_left 7 hT_le
            _ = (7 * rT) * h := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hr_ineq : 3 * q ≤ 4 * rD := by
        by_cases hq7 : 7 ≤ q
        · omega
        · have : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
          rcases this with h | h | h | h <;> rw [h] at hrS_gt hrT_gt ⊢ <;> omega
      calc 3 * L = 3 * (q * h) := by rw [hqh]
        _ = (3 * q) * h := by ring
        _ ≤ (4 * rD) * h := Nat.mul_le_mul_right h hr_ineq
        _ = 4 * (rD * h) := by ring
  · -- 3-Line Kneser-Doubling Bound!
    intro k hk3 ⟨a, ha_miss⟩
    -- If `k > L`, then `S - T` misses all of `ZMod L`, impossible since `S, T` nonempty!
    have hk_le_L : k ≤ L := by
      by_contra hgt
      obtain ⟨x, hx⟩ := hS; obtain ⟨y, hy⟩ := hT
      have hmem : x - y ∈ D := Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
      let t := ((x - y) - a).val
      have ht_lt : t < k := lt_trans (ZMod.val_lt _) (by omega)
      have heq : a + (t : ZMod L) = x - y := by
        dsimp [t]; rw [ZMod.natCast_zmod_val]; abel
      exact ha_miss t ht_lt (heq ▸ hmem)
    -- Define `A = S ∪ (2 +ᵥ S)` (disjoint union, so `|A| = 2|S|`)
    let A : Finset (ZMod L) := S ∪ ((2 : ZMod L) +ᵥ S)
    have hdisjA : Disjoint S ((2 : ZMod L) +ᵥ S) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.mp hx2
      exact hS2 s hs (by change (2 : ZMod L) + s ∈ S at hx1; rwa [add_comm] at hx1)
    have hA_card : A.card = 2 * S.card := by
      rw [Finset.card_union_of_disjoint hdisjA, Finset.card_vadd_finset, two_mul]
    have hA_ne : A.Nonempty := hS.mono Finset.subset_union_left
    let D' := (A ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
    have hD'_eq : D' = D ∪ ((2 : ZMod L) +ᵥ D) := by
      ext x; simp only [D', D, A, Finset.mem_image, Finset.mem_product, Finset.mem_union,
        Finset.mem_vadd_finset]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨huS | ⟨s, hs, rfl⟩, hvT⟩, rfl⟩
        · left; exact ⟨(u, v), ⟨huS, hvT⟩, rfl⟩
        · right; exact ⟨s - v, ⟨(s, v), ⟨hs, hvT⟩, rfl⟩, by change (2 : ZMod L) + (s - v) = (2 + s) - v; abel⟩
      · rintro (⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ | ⟨_, ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩, rfl⟩)
        · exact ⟨(s, v), ⟨Or.inl hs, hv⟩, rfl⟩
        · exact ⟨(2 + s, v), ⟨Or.inr ⟨s, hs, rfl⟩, hv⟩, by change (2 + s) - v = (2 : ZMod L) + (s - v); abel⟩
    -- `D'` misses `I := {a + 2 + j | j < k - 2}` of cardinality `k - 2 >= 1`!
    let I : Finset (ZMod L) := (Finset.range (k - 2)).image (fun j : ℕ => a + ((j + 2 : ℕ) : ZMod L))
    have hI_card : I.card = k - 2 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
        have h1 := add_left_cancel heq
        have hv1 : ((j1 + 2 : ℕ) : ZMod L).val = j1 + 2 := ZMod.val_natCast_of_lt (by omega)
        have hv2 : ((j2 + 2 : ℕ) : ZMod L).val = j2 + 2 := ZMod.val_natCast_of_lt (by omega)
        have := congrArg ZMod.val h1; omega
    have hD'_disj_I : Disjoint D' I := by
      rw [Finset.disjoint_left]; intro x hxD' hxI
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxI
      rw [Finset.mem_range] at hj
      rw [hD'_eq, Finset.mem_union] at hxD'
      rcases hxD' with h1 | h2
      · exact ha_miss (j + 2) (by omega) h1
      · obtain ⟨d, hd, hdeq⟩ := Finset.mem_vadd_finset.mp h2
        have hde : d = a + (j : ZMod L) := by
          have : (2 : ZMod L) + d = a + ((j + 2 : ℕ) : ZMod L) := hdeq
          push_cast at this
          calc d = a + (j : ZMod L) + (((2 : ZMod L) + d) - (a + ((j : ZMod L) + 2))) := by abel
            _ = a + (j : ZMod L) := by rw [this, sub_self, add_zero]
        exact ha_miss j (by omega) (hde ▸ hd)
    have hD'_card_le : D'.card ≤ L - k + 2 := by
      have h1 : D'.card + I.card ≤ L := by
        calc D'.card + I.card = (D' ∪ I).card := (Finset.card_union_of_disjoint hD'_disj_I).symm
          _ ≤ Fintype.card (ZMod L) := Finset.card_le_univ _
          _ = L := ZMod.card L
      omega
    -- Apply Kneser to `(A, T)` with `H' = stab D'`, `h' = |H'|`, `q' = L / h'`!
    let H' := stab D'
    let h' := (subgroupFinset H').card
    let q' := L / h'
    have hh'_pos : 0 < h' := card_pos_subgroupFinset H'
    obtain ⟨hq'h', hq'H'⟩ := zmod_subgroup_index_mem H'
    have hK' := kneser_diff A T hA_ne hT
    have hA_le : A.card ≤ (A + subgroupFinset H').card :=
      Finset.card_le_card (subset_add_subgroupFinset A H')
    have hT_le' : T.card ≤ (T + subgroupFinset H').card :=
      Finset.card_le_card (subset_add_subgroupFinset T H')
    -- Prove `k - 1 <= q'` because `D'` is nonempty, `q' ∈ H'`, and `D'` misses `k - 2` consecutive elements!
    have hq'_ge : k - 1 ≤ q' := by
      by_contra hlt
      have hq'_le : q' ≤ k - 2 := by omega
      have hq'_pos : 0 < q' := by
        by_contra h0; have hq0 : q' = 0 := Nat.eq_zero_of_not_pos h0
        change q' * h' = L at hq'h'; rw [hq0, zero_mul] at hq'h'; omega
      obtain ⟨x0, hx0⟩ := hA_ne; obtain ⟨y0, hy0⟩ := hT
      have hd0 : x0 - y0 ∈ D' := Finset.mem_image.mpr ⟨(x0, y0), Finset.mem_product.mpr ⟨hx0, hy0⟩, rfl⟩
      -- Let `z = (x0 - y0) - (a + 2)` in `ZMod L`, take `r = z.val % q' < q' <= k - 2`!
      let z : ZMod L := (x0 - y0) - (a + (2 : ZMod L))
      let r : ℕ := z.val % q'
      let s : ℕ := z.val / q'
      have hr_lt : r < q' := Nat.mod_lt _ hq'_pos
      have hz_eq : z.val = s * q' + r := by
        dsimp only [s, r]; rw [mul_comm]; exact (Nat.div_add_mod z.val q').symm
      have hsq'_mem : ((s * q' : ℕ) : ZMod L) ∈ H' := by
        rw [Nat.cast_mul, ← nsmul_eq_mul]
        exact H'.nsmul_mem hq'H' s
      have hneg_mem : -((s * q' : ℕ) : ZMod L) ∈ H' := H'.neg_mem hsq'_mem
      have hshifted : -((s * q' : ℕ) : ZMod L) + (x0 - y0) ∈ D' :=
        (mem_stab_iff_forall.mp hneg_mem) (x0 - y0) hd0
      have hval_eq : -((s * q' : ℕ) : ZMod L) + (x0 - y0) = a + ((r + 2 : ℕ) : ZMod L) := by
        have hzc : (z.val : ZMod L) = (x0 - y0) - (a + 2) := ZMod.natCast_zmod_val z
        rw [hz_eq] at hzc
        push_cast at hzc ⊢
        calc -((s : ZMod L) * (q' : ZMod L)) + (x0 - y0)
            = a + ((r : ZMod L) + 2) + (((x0 - y0) - (a + 2)) - ((s : ZMod L) * (q' : ZMod L) + (r : ZMod L))) := by abel
          _ = a + ((r : ZMod L) + 2) := by rw [← hzc, sub_self, add_zero]
      have hinI : a + ((r + 2 : ℕ) : ZMod L) ∈ I :=
        Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
      exact Finset.disjoint_left.mp hD'_disj_I (hval_eq ▸ hshifted) hinI
    -- Hence `h' = L / q' <= L / (k - 1)`!
    have hh'_le : h' ≤ L / (k - 1) := by
      have h1 : (k - 1) * h' ≤ L := by
        rw [← hq'h']; exact Nat.mul_le_mul_right h' hq'_ge
      exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr (by rw [mul_comm]; exact h1)
    change (A + subgroupFinset H').card + (T + subgroupFinset H').card ≤ D'.card + h' at hK'
    omega

end Erdos556EvenH4H4H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 :=
  fun L _ hL10 S T hS hT hS2 hT2 =>
    Erdos556EvenH4H4H2.kneser_bounds L hL10 S T hS hT hS2 hT2

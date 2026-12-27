import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1

/-!
# Sparse halves from a degree-sum edge and independent triples

This solves the H2 branch of https://github.com/lefttosolve2/open-math-agents/pull/294646.
Use the maximum degree-sum edge there as a pair of roots, and sample five
further vertices independently with replacement. We do not need a coloring.

Fractional half-sets give lower bounds on the edges inside certain sets and
their complements. Applying the three-neighborhood bound and summing after
deleting one neighborhood at a time also bounds unions of fewer neighborhoods.

These give 333 weighted tests of nonnegative expectation. Some use a prefix
of the five samples to select a local inequality. Two disjoint blocks of the
remaining samples may contribute a square after conditioning on the prefix.
On each triangle-free configuration the sum over the permutations of the
five samples and both root orders is strictly negative. Lean checks this
finite assertion in the kernel on twenty Boolean adjacency indicators.
-/

namespace FourColour
open Finset SimpleGraph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos128.erdos_128.R2.lean#L97-L117 (via LTS Wiki)
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L93-L369 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤ (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) = f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1; simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2; simp only [δ, if_neg h1, ite_true]; ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) - (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V), (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]; nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; linarith
  nlinarith

set_option maxHeartbeats 2000000 in
lemma fractional_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hsum : (∑ x : V, f x) = (Fintype.card V : ℝ) / 2)
    (hquad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      (∑ x : V, g x) = (Fintype.card V : ℝ) / 2 →
      25 * (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) ≤ (Fintype.card V : ℝ) ^ 2 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 from
    h (Fintype.card V) f (Finset.card_filter_le _ _) hf01 hsum hquad
  intro m
  induction m with
  | zero =>
    intro g hcnt hg01 hgsum hgquad
    have hzero : ∀ x : V, g x = 0 ∨ g x = 1 := by
      intro x
      have hx : x ∉ Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1) := by
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcnt)]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
      have := hg01 x
      rcases hx with h1 | h2 <;> [left; right] <;> linarith
    let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
    refine ⟨(S : Set V), ?_, ?_⟩
    · have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have h1 : (∑ x : V, g x) = ∑ x ∈ S, (1 : ℝ) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          · intro x _ hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hzero x with h0 | h1
            · exact h0
            · exact (hx h1).elim
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Set.ncard_coe_finset]
      have h2S : (2 * (S.card : ℝ)) = (Fintype.card V : ℝ) := by linarith
      have h2Sn : 2 * S.card = Fintype.card V := by exact_mod_cast h2S
      omega
    · have h2e := two_mul_induce_edgeSet_ncard G S
      have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
          ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
        rw [h2e, Nat.cast_sum]
        calc
          (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
              = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.card_filter, Nat.cast_sum]
                exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
          _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                · intro x _ _
                  refine Finset.sum_nonneg fun y _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
                · refine Finset.sum_le_sum fun x _ => ?_
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                  split_ifs
                  · exact mul_nonneg (hg01 x).1 (hg01 y).1
                  · exact le_refl 0
      have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
        push_cast at hreal ⊢; linarith
      exact_mod_cast h50r
  | succ m ih =>
    intro g hcnt hg01 hgsum hgquad
    let F : Finset V := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < 1)
    by_cases hF1 : F.card ≤ 1
    · let S : Finset V := Finset.univ.filter (fun x : V => g x = 1)
      refine ⟨(S : Set V), ?_, ?_⟩
      · have hsum_le : (∑ x : V, g x) < (S.card : ℝ) + 1 := by
          have hdisj : Disjoint S F := by
            rw [Finset.disjoint_left]; intro x hxS hxF
            have := (Finset.mem_filter.mp hxS).2
            have := (Finset.mem_filter.mp hxF).2.2
            linarith
          have hsub : (∑ x : V, g x) = (∑ x ∈ S, g x) + ∑ x ∈ F, g x := by
            rw [← Finset.sum_union hdisj]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_union, S, F, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_and_or, not_lt] at hx
            have := hg01 x
            rcases hx.2 with h0 | h1
            · linarith
            · exfalso; exact hx.1 (by linarith)
          have hSval : ∑ x ∈ S, g x = (S.card : ℝ) := by
            calc ∑ x ∈ S, g x = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = (S.card : ℝ) := by simp
          have hFval : ∑ x ∈ F, g x < 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF1 with h0 | h1
            · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
            · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
              rw [hw, Finset.sum_singleton]
              have hwm : w ∈ F := by rw [hw]; simp
              exact (Finset.mem_filter.mp hwm).2.2
          linarith
        rw [Set.ncard_coe_finset]
        have hlt : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by linarith
        have hltn : Fintype.card V < 2 * S.card + 2 := by exact_mod_cast hlt
        omega
      · have h2e := two_mul_induce_edgeSet_ncard G S
        have hreal : ((2 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤
            ∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0 := by
          rw [h2e, Nat.cast_sum]
          calc
            (∑ x ∈ S, (((S.filter (G.Adj x)).card : ℕ) : ℝ))
                = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.card_filter, Nat.cast_sum]
                  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
            _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
                  rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_one]
            _ ≤ ∑ x : V, ∑ y : V, (if G.Adj x y then g x * g y else 0) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_ |>.trans' ?_
                  · intro x _ _
                    refine Finset.sum_nonneg fun y _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
                  · refine Finset.sum_le_sum fun x _ => ?_
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ => ?_
                    split_ifs
                    · exact mul_nonneg (hg01 x).1 (hg01 y).1
                    · exact le_refl 0
        have h50r : ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
          push_cast at hreal ⊢; linarith
        exact_mod_cast h50r
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      have ha := (Finset.mem_filter.mp haF).2
      have hb := (Finset.mem_filter.mp hbF).2
      have hor : (∑ y : V, if G.Adj a y then g y else 0) ≤ (∑ y : V, if G.Adj b y then g y else 0) ∨
          (∑ y : V, if G.Adj b y then g y else 0) ≤ (∑ y : V, if G.Adj a y then g y else 0) :=
        le_total _ _
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤ (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases hor with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (1 - g u) (g v)
      have ht_pos : 0 < t := lt_min (by linarith) hv.1
      let g' : V → ℝ := fun x => if x = u then g u + t else if x = v then g v - t else g x
      have hg'01 : ∀ x, 0 ≤ g' x ∧ g' x ≤ 1 := by
        intro x
        by_cases h1 : x = u
        · subst h1; simp only [g', ite_true]
          have hle1 : t ≤ 1 - g x := min_le_left _ _
          constructor <;> linarith
        · by_cases h2 : x = v
          · subst h2; simp only [g', if_neg h1, ite_true]
            have hle2 : t ≤ g x := min_le_right _ _
            constructor <;> linarith
          · simp only [g', if_neg h1, if_neg h2]; exact hg01 x
      have hg'sum : (∑ x : V, g' x) = (Fintype.card V : ℝ) / 2 := by
        rw [← hgsum]
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) = ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hg'quad : 25 * (∑ x : V, ∑ y : V, if G.Adj x y then g' x * g' y else 0) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have hle := quad_shift_le G g u v huv t (le_of_lt ht_pos) hdeg
        linarith
      have hF'sub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst h1; exact huF
          · by_cases h2 : x = v
            · subst h2; exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (1 - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have : u ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact huF
            have hlt := (Finset.mem_filter.mp this).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt; linarith
          · have : v ∈ Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1) := by rw [heq]; exact hvF
            have hgt := (Finset.mem_filter.mp this).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt; linarith
      have hcard_lt : (Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < 1)).card < F.card :=
        Finset.card_lt_card hF'sub
      dsimp only [F] at hcard_lt
      exact ih g' (by omega) hg'01 hg'sum hg'quad
end FourColour

/-! Ordered adjacency sums in the graph and its induced subgraphs. -/
namespace FourFlag
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V]

lemma quad_all (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x, ∑ y, if G.Adj x y then (1:ℝ) else 0) = 2 * (G.edgeSet.ncard : ℝ) := by
  classical
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  have hc (x : V) : (∑ y, if G.Adj x y then (1:ℝ) else 0) = G.degree x := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      ← G.neighborFinset_eq_filter]
    rfl
  simp_rw [hc]
  rw [he]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma quad_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (∑ x ∈ S.toFinset, ∑ y ∈ S.toFinset, if G.Adj x y then (1:ℝ) else 0) =
      2 * ((G.induce S).edgeSet.ncard : ℝ) := by
  classical
  have h := FourColour.two_mul_induce_edgeSet_ncard G S.toFinset
  rw [Set.coe_toFinset] at h
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h.symm

end FourFlag

noncomputable section
namespace FiveFlag

variable {V : Type} [Fintype V]
def mass (S : Set V) : ℝ := (S.ncard : ℝ) / Fintype.card V
def wt (G : SimpleGraph V) (S : Set V) : ℝ :=
  ((G.induce S).edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2

def Covered (G : SimpleGraph V) (S : Set V) : Prop :=
  4 * mass S ^ 2 ≤ 50 * wt G S + (18/5)*(1/2 - mass S)

def Good (G : SimpleGraph V) : Prop :=
  (∀ x, mass (G.neighborSet x) ≤ 7/25 ∧
    mass (G.neighborSet x)ᶜ ^ 2 ≤ 12 * wt G (G.neighborSet x)ᶜ ∧
    Covered G (G.neighborSet x)) ∧
  (∀ x y, ¬ G.Adj x y → mass (G.neighborSet x ∪ G.neighborSet y) ≤ 2/5 ∧
    mass (G.neighborSet x ∪ G.neighborSet y)ᶜ ^ 2 ≤
      12 * wt G (G.neighborSet x ∪ G.neighborSet y)ᶜ ∧
    Covered G (G.neighborSet x ∪ G.neighborSet y)) ∧
  (∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
    mass (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z) ≤ 1/2 ∧
    2 * mass (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z)ᶜ ^ 2 ≤
      25 * wt G (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z)ᶜ ∧
    Covered G (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z))

def Edges (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ x y, G.Adj x y →
    4 * mass (G.neighborSet x ∪ G.neighborSet y)ᶜ ^ 2 ≤
      50 * wt G (G.neighborSet x ∪ G.neighborSet y)ᶜ + (18/5)*(s - 1/2)

structure Data (G : SimpleGraph V) (x y : V) : Prop where
  xy : G.Adj x y
  low : 1/2 ≤ mass (G.neighborSet x) + mass (G.neighborSet y)
  max : ∀ u v, G.Adj u v → mass (G.neighborSet u) + mass (G.neighborSet v) ≤
    mass (G.neighborSet x) + mass (G.neighborSet y)
  good : Good G
  edges : Edges G (mass (G.neighborSet x) + mass (G.neighborSet y))

end FiveFlag
end

/-!
# Local density constraints for a graph with no sparse half

We test fractional half-sets constant on both sides of a cut. We then apply
the resulting lower bound after deleting one neighborhood at a time. Summing
over the deleted neighborhoods gives the bound on independent pairs.
-/

noncomputable section
namespace FiveFlag
open FourFlag (quad_eq quad_all)

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V]

private def Miss (G : SimpleGraph V) : Prop :=
  ¬ ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
    50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

private lemma size_add (S : Set V) :
    (S.ncard : ℝ) + Sᶜ.ncard = Fintype.card V := by
  exact_mod_cast (S.ncard_add_ncard_compl.trans (Nat.card_eq_fintype_card (α := V)))

private lemma mass_add (hn : 0 < Fintype.card V) (S : Set V) :
    mass S + mass Sᶜ = 1 := by
  unfold mass
  rw [← add_div, size_add, div_self (by positivity)]

private lemma masked_sum (S : Set V) (f : V → ℝ) :
    (∑ x, if x ∈ S then f x else 0) = ∑ x ∈ S.toFinset, f x := by
  rw [← sum_filter]
  congr 1
  ext x
  simp

private lemma masked_edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    (∑ x, ∑ y, if x ∈ S then (if y ∈ S then
      (if G.Adj x y then (1 : ℝ) else 0) else 0) else 0) =
    2 * ((G.induce S).edgeSet.ncard : ℝ) := by
  simp_rw [sum_ite_irrel, sum_const_zero, masked_sum]
  exact quad_eq G S

private lemma two_parts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (p q : ℝ) :
    let f := fun x => if x ∈ S then p else q
    (∑ x, ∑ y, if G.Adj x y then f x * f y else 0) =
    2 * (p * q * G.edgeSet.ncard + p * (p-q) * (G.induce S).edgeSet.ncard +
      q * (q-p) * (G.induce Sᶜ).edgeSet.ncard) := by
  intro f
  generalize hT : Sᶜ = T
  have hxy (x y : V) :
      (if G.Adj x y then f x * f y else 0) =
      p*q * (if G.Adj x y then (1:ℝ) else 0) +
      p*(p-q) * (if x ∈ S then (if y ∈ S then
        (if G.Adj x y then (1:ℝ) else 0) else 0) else 0) +
      q*(q-p) * (if x ∈ T then (if y ∈ T then
        (if G.Adj x y then (1:ℝ) else 0) else 0) else 0) := by
    simp only [f, ← hT, Set.mem_compl_iff]
    split_ifs <;> ring
  simp only [hxy, sum_add_distrib, ← mul_sum]
  rw [masked_edges, masked_edges, quad_all]
  ring

private lemma test_cut (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (no : Miss G) (S : Set V) (p q : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hm : p * mass S + q * mass Sᶜ = 1/2) :
    1 ≤ 50 * (p*q * ((G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2) +
      p*(p-q) * wt G S + q*(q-p) * wt G Sᶜ) := by
  classical
  have hpos : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  let f := fun x => if x ∈ S then p else q
  have h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    unfold f
    split <;> assumption
  have hsum : (∑ x, f x) = (Fintype.card V : ℝ) / 2 := by
    generalize hT : Sᶜ = T at hm
    have hf (x : V) : f x = (if x ∈ S then p else 0) + (if x ∈ T then q else 0) := by
      by_cases hx : x ∈ S <;> simp [f, hx, ← hT]
    simp only [hf, sum_add_distrib, masked_sum, sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card']
    unfold mass at hm
    field_simp at hm
    linarith
  by_contra! h
  apply no
  apply FourColour.fractional_round G f h01 hsum
  rw [two_parts]
  unfold wt at h
  field_simp at h
  linarith

private lemma large_lower (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (no : Miss G) (S : Set V) (hs : 1/2 ≤ mass S) :
    2 * mass S ^ 2 ≤ 25 * wt G S := by
  have hp : 0 < mass S := by linarith
  have h := test_cut G hn no S (1 / (2 * mass S)) 0
    ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
    ⟨le_rfl, zero_le_one⟩ (by field_simp; ring)
  simp only [mul_zero, zero_mul, zero_add, add_zero, sub_zero] at h
  field_simp at h
  linarith

private lemma count_lower (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (no : Miss G) (S : Set V) (hs : (Fintype.card V : ℝ) ≤ 2 * S.ncard) :
    4 * (S.ncard : ℝ)^2 ≤ 25 * (2 * ((G.induce S).edgeSet.ncard : ℝ)) := by
  have hpos : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have h := large_lower G hn no S ((le_div_iff₀ hpos).2 (by linarith))
  unfold mass wt at h
  field_simp at h
  linarith

/-- Use all of the smaller side and a fraction of the larger side. -/
private lemma cut_shortfall {u d a b : ℝ}
    (hu : 1/2 ≤ u) (hd : d ≤ 29/250) (ha : 2 * u ^ 2 ≤ 25 * a)
    (h : 1 ≤ 50 * (((u - 1/2)/u)*d + ((u - 1/2)/u)*((u - 1/2)/u-1)*a +
      (1-(u - 1/2)/u)*b)) :
    4 * (1-u)^2 ≤ 50 * b + (18/5) * (u - 1/2) := by
  have hpos : 0 < u := by linarith
  have hn : 0 ≤ u - 1/2 := by linarith
  field_simp at h
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h, mul_le_mul_of_nonneg_left hd (mul_nonneg hn hpos.le),
    mul_le_mul_of_nonneg_left ha hn]

private lemma edge_bound (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (no : Miss G) (he : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (S : Set V) (s : ℝ) (hs : 1/2 ≤ s) (hS : mass S ≤ s) :
    4 * mass Sᶜ ^ 2 ≤ 50 * wt G Sᶜ + (18/5)*(s - 1/2) := by
  have hm := mass_add hn S
  rcases le_total (mass S) (1/2) with h|h
  · linarith [large_lower G hn no Sᶜ (by linarith)]
  have hp : 0 < mass S := by linarith
  have hd : (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2 ≤ 29/250 := by
    have he' : 250 * (G.edgeSet.ncard : ℝ) ≤ 29 * (Fintype.card V : ℝ)^2 := by
      exact_mod_cast he.le
    field_simp
    linarith
  have test := test_cut G hn no S ((mass S - 1/2)/mass S) 1
    ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩
    ⟨zero_le_one, le_rfl⟩ (by rw [div_mul_cancel₀ _ hp.ne']; linarith)
  simp only [mul_one, one_mul] at test
  rw [show mass Sᶜ = 1 - mass S from by linarith]
  linarith only [cut_shortfall h hd (large_lower G hn no S h) test, hS]

omit [Fintype V] in
/-- A tangent-line estimate at degree `w/6` replaces the quadratic Jensen step. -/
private lemma avg_bound (A : Finset V) (d z : V → ℝ) (w n E : ℝ)
    (hw : (A.card : ℝ) = w) (hpos : 0 < w)
    (hd : (∑ x ∈ A, d x) = E) (hz : (∑ x ∈ A, z x) = ∑ x ∈ A, d x^2)
    (hsize : ∀ x ∈ A, n ≤ 2 * (w - d x))
    (hdens : ∀ x ∈ A, 4 * (w - d x)^2 ≤ 25 * (E - 2 * z x)) :
    3 * n ≤ 5 * w ∧ w^2 ≤ 6*E := by
  have hpt (x : V) (hx : x ∈ A) :
      5/2 * w^2 + 10*w*d x ≤ 25*E + 50*(d x^2 - z x) := by
    linarith only [sq_nonneg (w - 6*d x), hdens x hx]
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hw,
    hd, hz] at hsum
  have hmin : w^2 ≤ 6*E := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  refine ⟨?_, hmin⟩
  have hmax := sum_le_sum hsize
  simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hw, hd] at hmax
  apply le_of_mul_le_mul_left _ hpos
  linarith

private lemma remainder_size (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (x : V) :
    ((S \ G.neighborSet x).ncard : ℝ) =
      (S.ncard : ℝ) - ∑ y ∈ S.toFinset, if G.Adj x y then (1:ℝ) else 0 := by
  have hdel : (S \ G.neighborSet x).toFinset =
      S.toFinset.filter (fun y => ¬ G.Adj x y) := by
    ext y
    simp
  rw [Set.ncard_eq_toFinset_card', hdel, Set.ncard_eq_toFinset_card', ← sum_filter]
  have h := sum_filter_add_sum_filter_not S.toFinset (G.Adj x) (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h ⊢
  linarith

private lemma remainder_edges (G : SimpleGraph V) [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (S : Set V) (x : V) :
    2 * ((G.induce (S \ G.neighborSet x)).edgeSet.ncard : ℝ) =
      2 * ((G.induce S).edgeSet.ncard : ℝ) - 2 *
        ∑ y ∈ S.toFinset, if G.Adj x y then
          (∑ z ∈ S.toFinset, if G.Adj y z then (1:ℝ) else 0) else 0 := by
  generalize hT : S \ G.neighborSet x = T
  have hdel : T.toFinset =
      S.toFinset.filter (fun y => ¬ G.Adj x y) := by
    ext y
    simp [← hT]
  rw [← quad_eq, ← quad_eq, hdel]
  let A := S.toFinset
  let b := fun y z => if G.Adj y z then (1:ℝ) else 0
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if ¬G.Adj x y then (if ¬G.Adj x z then b y z else 0) else 0)
      = b y z - (if G.Adj x y then b y z else 0) - (if G.Adj x z then b z y else 0) := by
    by_cases hxy : G.Adj x y <;> by_cases hxz : G.Adj x z
    · have hind : ¬ G.Adj y z := fun h =>
        (G.isIndepSet_neighborSet_of_triangleFree htri x) hxy hxz h.ne h
      rw [bsym z y]
      simp [b, hxy, hxz, hind]
    all_goals simp [bsym z y, hxy, hxz]
  have hsplit : (∑ y ∈ A.filter (fun y => ¬ G.Adj x y),
      ∑ z ∈ A.filter (fun z => ¬ G.Adj x z), b y z) =
      (∑ y ∈ A, ∑ z ∈ A, if ¬G.Adj x y then
        (if ¬G.Adj x z then b y z else 0) else 0) := by
    simp only [sum_filter, sum_ite_irrel, sum_const_zero]
  rw [hsplit]
  have hswap : (∑ y ∈ A, ∑ z ∈ A, if G.Adj x z then b z y else 0) =
      (∑ y ∈ A, ∑ z ∈ A, if G.Adj x y then b y z else 0) := sum_comm
  simp only [point, sum_sub_distrib, hswap, sum_ite_irrel, sum_const_zero]
  unfold A b
  ring

/-- If deleting any neighborhood still leaves half the vertices in `S`, then
`S` itself contains at least three-fifths of all vertices. -/
private lemma many_vertices (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (htri : G.CliqueFree 3) (no : Miss G) (S : Set V)
    (h0 : (Fintype.card V : ℝ) ≤ 2 * S.ncard)
    (a : ℝ) (ha : (Fintype.card V : ℝ) ≤ a)
    (h1 : ∀ x ∈ S, a ≤ 2 * (S \ G.neighborSet x).ncard) :
    3 * a ≤ 5 * S.ncard ∧ mass S ^ 2 ≤ 12 * wt G S := by
  classical
  let A := S.toFinset
  let d := fun x => ∑ y ∈ A, if G.Adj x y then (1:ℝ) else 0
  let z := fun x => ∑ y ∈ A, if G.Adj x y then d y else 0
  have hmem (x : V) (hx : x ∈ A) : x ∈ S := Set.mem_toFinset.mp hx
  suffices h : 3 * a ≤ 5 * S.ncard ∧
      (S.ncard : ℝ)^2 ≤ 6 * (2 * ((G.induce S).edgeSet.ncard : ℝ)) by
    refine ⟨h.1, ?_⟩
    have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
    unfold mass wt
    field_simp
    linarith only [h.2]
  refine avg_bound A d z _ _ (2 * ((G.induce S).edgeSet.ncard : ℝ))
    ?_ ?_ (quad_eq G S) ?_ ?_ ?_
  · exact_mod_cast S.ncard_eq_toFinset_card'.symm
  · linarith [(show (0:ℝ) < Fintype.card V by exact_mod_cast hn)]
  · have hcond (x y : V) : (if G.Adj x y then d y else 0) =
        (if G.Adj y x then (1:ℝ) else 0) * d y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    unfold z
    rw [sum_comm]
    simp only [hcond, ← sum_mul, sq]
    rfl
  · intro x hx
    have h := h1 x (hmem x hx)
    rw [remainder_size] at h
    exact h
  · intro x hx
    have h := count_lower G hn no _ (ha.trans (h1 x (hmem x hx)))
    rw [remainder_size, remainder_edges G htri] at h
    exact h

theorem good_edges (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (htri : G.CliqueFree 3)
    (he : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (htriple : ∀ x y z : V, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 * (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard < Fintype.card V)
    (no : ¬ ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2)
    (s : ℝ) (hs : 1/2 ≤ s)
    (hmax : ∀ x y, G.Adj x y → mass (G.neighborSet x) + mass (G.neighborSet y) ≤ s) :
    Good G ∧ Edges G s := by
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  have htr (x y z : V) (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) :
      2 * ((G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard : ℝ) ≤
      Fintype.card V := by
    exact_mod_cast (htriple x y z hxy hxz hyz).le
  have covered (T : Set V) (ht : mass T ≤ 1/2) : Covered G T := by
    have h := mass_add hn T
    have hb := edge_bound G hn no he Tᶜ (mass Tᶜ) (by linarith) le_rfl
    rw [compl_compl] at hb
    unfold Covered
    linarith
  have pair (x y : V) (hxy : ¬ G.Adj x y) :
      mass (G.neighborSet x ∪ G.neighborSet y) ≤ 2/5 ∧
      mass (G.neighborSet x ∪ G.neighborSet y)ᶜ ^ 2 ≤ 12 * wt G (G.neighborSet x ∪ G.neighborSet y)ᶜ := by
    let T := G.neighborSet x ∪ G.neighborSet y
    have h0 : (Fintype.card V : ℝ) ≤ 2 * Tᶜ.ncard := by
      have h := htr x y y hxy hxy (by simp)
      rw [Set.union_assoc, Set.union_self] at h
      linarith only [h, size_add T]
    have h1 : ∀ z ∈ Tᶜ, (Fintype.card V : ℝ) ≤ 2 * (Tᶜ \ G.neighborSet z).ncard := by
      intro z hz
      have hxz : ¬ G.Adj x z := fun h => hz (Or.inl h)
      have hyz : ¬ G.Adj y z := fun h => hz (Or.inr h)
      rw [show Tᶜ \ G.neighborSet z = (T ∪ G.neighborSet z)ᶜ by
        exact (Set.compl_union T (G.neighborSet z)).symm]
      linarith only [htr x y z hxy hxz hyz, size_add (T ∪ G.neighborSet z)]
    have h := many_vertices G hn htri no Tᶜ h0 _ le_rfl h1
    refine ⟨(div_le_iff₀ hn').2 ?_, h.2⟩
    linarith only [h.1, size_add T]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    let T := G.neighborSet x
    have hT : mass T ≤ 2/5 := by simpa [T] using (pair x x (by simp)).1
    have h0 : (Fintype.card V : ℝ) ≤ 2 * Tᶜ.ncard := by
      linarith only [(div_le_iff₀ hn').mp hT, size_add T, hn']
    have h1 : ∀ y ∈ Tᶜ, (6/5:ℝ) * Fintype.card V ≤ 2 * (Tᶜ \ G.neighborSet y).ncard := by
      intro y hy
      have h := (div_le_iff₀ hn').mp (pair x y hy).1
      rw [show Tᶜ \ G.neighborSet y = (T ∪ G.neighborSet y)ᶜ by
        exact (Set.compl_union T (G.neighborSet y)).symm]
      linarith only [h, size_add (T ∪ G.neighborSet y)]
    have h := many_vertices G hn htri no Tᶜ h0 _ (by linarith only [hn']) h1
    refine ⟨(div_le_iff₀ hn').2 ?_, h.2, covered T (by linarith only [hT])⟩
    linarith only [h.1, size_add T]
  · intro x y hxy
    have h := pair x y hxy
    exact ⟨h.1, h.2, covered _ (by linarith only [h.1])⟩
  · intro x y z hxy hxz hyz
    let T := G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z
    have ht : mass T ≤ 1/2 := (div_le_iff₀ hn').2 (by linarith only [htr x y z hxy hxz hyz])
    exact ⟨ht, large_lower G hn no Tᶜ (by linarith [mass_add hn T]), covered T ht⟩
  · intro x y hxy
    refine edge_bound G hn no he _ s hs (le_trans ?_ (hmax x y hxy))
    unfold mass
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast Set.ncard_union_le (G.neighborSet x) (G.neighborSet y)

end FiveFlag
end

namespace FiveFlag

structure Bits where
  xa : Bool
  ya : Bool
  xb : Bool
  yb : Bool
  ab : Bool
  xc : Bool
  yc : Bool
  ac : Bool
  bc : Bool
  xd : Bool
  yd : Bool
  ad : Bool
  bd : Bool
  cd : Bool
  xe : Bool
  ye : Bool
  ae : Bool
  be : Bool
  ce : Bool
  de : Bool

def Bits.swapRoots (p : Bits) : Bits :=
  ⟨p.ya, p.xa, p.yb, p.xb, p.ab, p.yc, p.xc, p.ac, p.bc, p.yd, p.xd, p.ad, p.bd, p.cd, p.ye, p.xe, p.ae, p.be, p.ce, p.de⟩

def Bits.swapA (p : Bits) : Bits :=
  ⟨p.xb, p.yb, p.xa, p.ya, p.ab, p.xc, p.yc, p.bc, p.ac, p.xd, p.yd, p.bd, p.ad, p.cd, p.xe, p.ye, p.be, p.ae, p.ce, p.de⟩

def Bits.swapB (p : Bits) : Bits :=
  ⟨p.xa, p.ya, p.xc, p.yc, p.ac, p.xb, p.yb, p.ab, p.bc, p.xd, p.yd, p.ad, p.cd, p.bd, p.xe, p.ye, p.ae, p.ce, p.be, p.de⟩

def Bits.swapC (p : Bits) : Bits :=
  ⟨p.xa, p.ya, p.xb, p.yb, p.ab, p.xd, p.yd, p.ad, p.bd, p.xc, p.yc, p.ac, p.bc, p.cd, p.xe, p.ye, p.ae, p.be, p.de, p.ce⟩

def Bits.swapD (p : Bits) : Bits :=
  ⟨p.xa, p.ya, p.xb, p.yb, p.ab, p.xc, p.yc, p.ac, p.bc, p.xe, p.ye, p.ae, p.be, p.ce, p.xd, p.yd, p.ad, p.bd, p.cd, p.de⟩

def symB (f : Bits → ℤ) (p : Bits) : ℤ :=
  f p + f p.swapA

def symC (f : Bits → ℤ) (p : Bits) : ℤ :=
  symB f p + symB f p.swapB + symB f p.swapA.swapB

def symD (f : Bits → ℤ) (p : Bits) : ℤ :=
  symC f p + symC f p.swapC + symC f p.swapB.swapC + symC f p.swapA.swapB.swapC

def symE (f : Bits → ℤ) (p : Bits) : ℤ :=
  symD f p + symD f p.swapD + symD f p.swapC.swapD + symD f p.swapB.swapC.swapD +
  symD f p.swapA.swapB.swapC.swapD

def symAll (f : Bits → ℤ) (p : Bits) : ℤ :=
  symE f p + symE f p.swapRoots

def ib (b : Bool) : ℤ := if b then 1 else 0

def lowRoot (x y : Bool) : ℤ := 2*(ib x + ib y)-1
def highRoot (x y : Bool) : ℤ := 261-500*(ib x + ib y)
def orderRoot (x y : Bool) : ℤ := ib y-ib x
def density (a : Bool) : ℤ := 12500*ib a-2799

def edgeMax (e x y i j : Bool) : ℤ :=
  if e then ib x + ib y - (ib i + ib j) else 0

def cover2 (e i j : Bool) : ℤ :=
  if e then 0 else 10-25*ib (i || j)

def cover3 (e i j k : Bool) : ℤ :=
  if e then 0 else 1-2*ib (i || j || k)

def triRest (e m n l : Bool) : ℤ :=
  if e then 0 else if m || n then 0 else 25*ib l-4

def edgeRest (e m n l x y : Bool) : ℤ :=
  if e then 5 * (if m || n then 0 else 25*ib l-4) + 9*lowRoot x y else 0

def cover1 (i : Bool) : ℤ := 7-25*ib i

def smallRest (e m n l : Bool) : ℤ :=
  if e then 0 else if m || n then 0 else 6*ib l-1

def inside (e m n l : Bool) : ℤ :=
  if e then 0 else (if m && n then 125*ib l-20 else 0) + 9*(1-2*ib m)

def arc {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Bool := decide (G.Adj u v)

def noTri (a b c : Bool) : Bool := !(a && b && c)

def Bits.valid (p : Bits) : Bool :=
  noTri true p.xa p.ya &&
  noTri true p.xb p.yb &&
  noTri true p.xc p.yc &&
  noTri true p.xd p.yd &&
  noTri true p.xe p.ye &&
  noTri p.xa p.xb p.ab &&
  noTri p.xa p.xc p.ac &&
  noTri p.xa p.xd p.ad &&
  noTri p.xa p.xe p.ae &&
  noTri p.xb p.xc p.bc &&
  noTri p.xb p.xd p.bd &&
  noTri p.xb p.xe p.be &&
  noTri p.xc p.xd p.cd &&
  noTri p.xc p.xe p.ce &&
  noTri p.xd p.xe p.de &&
  noTri p.ya p.yb p.ab &&
  noTri p.ya p.yc p.ac &&
  noTri p.ya p.yd p.ad &&
  noTri p.ya p.ye p.ae &&
  noTri p.yb p.yc p.bc &&
  noTri p.yb p.yd p.bd &&
  noTri p.yb p.ye p.be &&
  noTri p.yc p.yd p.cd &&
  noTri p.yc p.ye p.ce &&
  noTri p.yd p.ye p.de &&
  noTri p.ab p.ac p.bc &&
  noTri p.ab p.ad p.bd &&
  noTri p.ab p.ae p.be &&
  noTri p.ac p.ad p.cd &&
  noTri p.ac p.ae p.ce &&
  noTri p.ad p.ae p.de &&
  noTri p.bc p.bd p.cd &&
  noTri p.bc p.be p.ce &&
  noTri p.bd p.be p.de &&
  noTri p.cd p.ce p.de

end FiveFlag

namespace FiveFlag
open Finset
open FourFlag (quad_eq)
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)

variable {G x y}

lemma bitMass (a : V) (S : Set V) (b : V → Bool) (hb : ∀ t, b t = true ↔ t ∈ S) :
    (∑ t, (ib (b t) : ℝ)) = mass S * Fintype.card V := by
  classical
  have : Nonempty V := ⟨a⟩
  have h : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mass, div_mul_cancel₀ _ h.ne']
  have eq : univ.filter (fun t => b t = true) = S.toFinset := by
    ext t
    simp [hb]
  simp only [ib, Int.cast_ite, Int.cast_one, Int.cast_zero, ← sum_filter, eq, sum_const,
    nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']

lemma bitArc (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (∑ t, (ib (arc G a t) : ℝ)) = mass (G.neighborSet a) * Fintype.card V :=
  bitMass a _ _ (by intro t; simp [arc])

lemma lowRootOK (D : Data G x y) :
    (0 : ℝ) ≤ ∑ d, (lowRoot (arc G x d) (arc G y d) : ℝ) := by
  simp only [lowRoot, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat,
    sum_sub_distrib, ← mul_sum, sum_add_distrib, bitArc, sum_const, card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right D.low (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

lemma edgeMaxOK (D : Data G x y) (i j : V) :
    (0 : ℝ) ≤ ∑ d, (edgeMax (arc G i j) (arc G x d) (arc G y d)
      (arc G i d) (arc G j d) : ℝ) := by
  by_cases he : G.Adj i j
  · have e : arc G i j = true := by simp [arc,he]
    simp only [edgeMax, e, if_true, Int.cast_sub, Int.cast_add, sum_sub_distrib, sum_add_distrib,
      bitArc, ← add_mul]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (D.max i j he) (Nat.cast_nonneg _))
  · simp [edgeMax,arc,he]

lemma cover2OK (D : Data G x y) (i j : V) :
    (0 : ℝ) ≤ ∑ d, (cover2 (arc G i j) (arc G i d) (arc G j d) : ℝ) := by
  by_cases he : G.Adj i j
  · simp [cover2,arc,he]
  have e : arc G i j = false := by simp [arc,he]
  have h := bitMass i (G.neighborSet i ∪ G.neighborSet j) (fun t => arc G i t || arc G j t)
    (by intro t; simp [arc])
  simp only [cover2, e, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    sum_sub_distrib, ← mul_sum, h, sum_const, card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (D.good.2.1 i j he).1
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

lemma cover3OK (D : Data G x y) (i j k : V) :
    (0 : ℝ) ≤ ∑ d, (cover3 (arc G i j || arc G i k || arc G j k)
      (arc G i d) (arc G j d) (arc G k d) : ℝ) := by
  by_cases h₁ : G.Adj i j
  · simp [cover3,arc,h₁]
  by_cases h₂ : G.Adj i k
  · simp [cover3,arc,h₂]
  by_cases h₃ : G.Adj j k
  · simp [cover3,arc,h₃]
  have e : (arc G i j || arc G i k || arc G j k) = false := by simp [arc,h₁,h₂,h₃]
  have h := bitMass i (G.neighborSet i ∪ G.neighborSet j ∪ G.neighborSet k)
    (fun t => arc G i t || arc G j t || arc G k t) (by intro t; simp [arc])
  simp only [cover3, e, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_one, sum_sub_distrib, ← mul_sum, h, sum_const, card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (D.good.2.2 i j k h₁ h₂ h₃).1
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

private lemma probe_count (S : Set V) (m : V → Bool) (hm : ∀ v, v ∈ S ↔ m v = true)
    (a b : ℤ) :
    (∑ c, ∑ d, ((if m c && m d then a * ib (arc G c d) - b else 0 : ℤ) : ℝ)) =
      (a:ℝ) * (2 * ((G.induce S).edgeSet.ncard : ℝ)) - (b:ℝ) * (S.ncard : ℝ)^2 := by
  classical
  have hs : (∑ c ∈ S.toFinset, ∑ d ∈ S.toFinset,
        ((a:ℝ) * (if G.Adj c d then (1:ℝ) else 0) - b)) =
      (a:ℝ) * (2 * ((G.induce S).edgeSet.ncard : ℝ)) - (b:ℝ) * (S.ncard : ℝ)^2 := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, quad_eq,
      ← Set.ncard_eq_toFinset_card']
    ring
  have hfilter : S.toFinset = univ.filter (fun c => m c = true) := by
    ext c
    simp [hm]
  have hterm (c d : V) :
      ((if m c && m d then a * ib (arc G c d) - b else 0 : ℤ) : ℝ) =
      (if m c then
        (if m d then (a:ℝ) * (if G.Adj c d then (1:ℝ) else 0) - b else 0) else 0) := by
    cases h₁ : m c <;> cases h₂ : m d <;> simp [ib, arc]
  rw [← hs, hfilter]
  simp only [hterm, sum_filter, sum_ite_irrel, sum_const_zero]

private lemma probeRest_count (S : Set V) (m : V → Bool) (hm : ∀ v, v ∈ S ↔ m v = false)
    (a b : ℤ) :
    (∑ c, ∑ d, ((if m c || m d then 0 else a * ib (arc G c d) - b : ℤ) : ℝ)) =
      (a:ℝ) * (2 * ((G.induce S).edgeSet.ncard : ℝ)) - (b:ℝ) * (S.ncard : ℝ)^2 := by
  rw [← probe_count (G := G) S (fun v => !m v) (by intro v; simp [hm]) a b]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  cases m c <;> cases m d <;> rfl

private lemma probeRest_degree (u : V) :
    (∑ c, (ib (arc G u c) : ℝ)) = ((G.neighborSet u).ncard : ℝ) := by
  classical
  have hfilter : (G.neighborSet u).toFinset = univ.filter (G.Adj u) := by
    ext c
    simp
  have hterm (c : V) : (ib (arc G u c) : ℝ) = if G.Adj u c then (1:ℝ) else 0 := by
    by_cases h : G.Adj u c <;> simp [ib, arc, h]
  simp only [hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card', hfilter]
lemma triRestOK (D : Data G x y) (i j k : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (triRest (arc G i j || arc G i k || arc G j k)
      (arc G i c || arc G j c || arc G k c) (arc G i d || arc G j d || arc G k d)
      (arc G c d) : ℝ) := by
  let m := fun v => arc G i v || arc G j v || arc G k v
  let S := (G.neighborSet i ∪ G.neighborSet j ∪ G.neighborSet k)ᶜ
  have hm (v : V) : v ∈ S ↔ m v = false := by
    simp [S, m, arc]
  by_cases h : (arc G i j || arc G i k || arc G j k) = true
  · simp [triRest, h]
  simp only [triRest, if_neg h]
  rw [probeRest_count S m hm]
  norm_num only [Int.cast_ofNat]
  simp [arc] at h
  have hd := (D.good.2.2 i j k h.1.1 h.1.2 h.2).2.1
  change 2 * mass S ^ 2 ≤ 25 * wt G S at hd
  have ne : Nonempty V := ⟨x⟩
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold mass wt at hd
  field_simp at hd
  linarith only [hd]

lemma edgeRestOK (D : Data G x y) (i j : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (edgeRest (arc G i j)
      (arc G i c || arc G j c) (arc G i d || arc G j d)
      (arc G c d) (arc G x c) (arc G y c) : ℝ) := by
  let m := fun v => arc G i v || arc G j v
  let S := (G.neighborSet i ∪ G.neighborSet j)ᶜ
  have hm (v : V) : v ∈ S ↔ m v = false := by
    simp [S, m, arc]
  by_cases h : arc G i j = true
  · simp only [edgeRest, if_pos h, Int.cast_add, Int.cast_mul, sum_add_distrib, ← mul_sum]
    rw [probeRest_count S m hm]
    simp only [lowRoot, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
      probeRest_degree]
    have hd := D.edges i j (by simpa [arc] using h)
    change 4 * mass S ^ 2 ≤ 50 * wt G S + (18/5) *
      (mass (G.neighborSet x) + mass (G.neighborSet y) - 1/2) at hd
    have ne : Nonempty V := ⟨x⟩
    have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    unfold mass wt at hd
    field_simp at hd
    linarith only [hd]
  simp [edgeRest, h]


lemma edgeRestXYOK (D : Data G x y) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (edgeRest true
      (arc G y c || arc G x c) (arc G y d || arc G x d)
      (arc G c d) (arc G x c) (arc G y c) : ℝ) := by
  simpa [arc, D.xy.symm] using edgeRestOK D y x



lemma cover1OK (D : Data G x y) (i : V) :
    (0 : ℝ) ≤ ∑ d, (cover1 (arc G i d) : ℝ) := by
  simp only [cover1, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    sum_sub_distrib, ← mul_sum, bitArc, sum_const, card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (D.good.1 i).1
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

private lemma smallRestOK (a : V) (S : Set V) (m : V → Bool)
    (hm : ∀ v, v ∈ S ↔ m v = false) (hd : mass S ^ 2 ≤ 12 * wt G S) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (smallRest false (m c) (m d) (arc G c d) : ℝ) := by
  simp only [smallRest, Bool.false_eq_true, if_false]
  rw [probeRest_count S m hm]
  have ne : Nonempty V := ⟨a⟩
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold mass wt at hd
  field_simp at hd
  simp only [Int.cast_ofNat, Int.cast_one]
  linarith only [hd]

lemma smallRest1OK (D : Data G x y) (i : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (smallRest false (arc G i c) (arc G i d)
      (arc G c d) : ℝ) :=
  smallRestOK i (G.neighborSet i)ᶜ (arc G i)
    (by intro v; simp [arc]) (D.good.1 i).2.1

lemma smallRest2OK (D : Data G x y) (i j : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (smallRest (arc G i j)
      (arc G i c || arc G j c) (arc G i d || arc G j d)
      (arc G c d) : ℝ) := by
  by_cases h : G.Adj i j
  · simp [smallRest, arc, h]
  rw [show arc G i j = false by simp [arc,h]]
  exact smallRestOK i (G.neighborSet i ∪ G.neighborSet j)ᶜ (fun v => arc G i v || arc G j v)
    (by intro v; simp [arc]) (D.good.2.1 i j h).2.1

private lemma insideOK (a : V) (S : Set V) (m : V → Bool)
    (hm : ∀ v, v ∈ S ↔ m v = true) (hd : Covered G S) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (inside false (m c) (m d) (arc G c d) : ℝ) := by
  simp only [inside, Bool.false_eq_true, if_false, Int.cast_add, sum_add_distrib]
  rw [probe_count S m hm]
  have ne : Nonempty V := ⟨a⟩
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ht := bitMass a S m (fun v => (hm v).symm)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_one, sum_sub_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul, card_univ, ht]
  unfold Covered mass wt at hd
  unfold mass
  field_simp at hd ⊢
  linarith only [hd]

lemma inside1OK (D : Data G x y) (i : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (inside false (arc G i c) (arc G i d)
      (arc G c d) : ℝ) :=
  insideOK i (G.neighborSet i) (arc G i) (by intro v; simp [arc]) (D.good.1 i).2.2

lemma inside2OK (D : Data G x y) (i j : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (inside (arc G i j)
      (arc G i c || arc G j c) (arc G i d || arc G j d)
      (arc G c d) : ℝ) := by
  by_cases h : G.Adj i j
  · simp [inside, arc, h]
  rw [show arc G i j = false by simp [arc,h]]
  exact insideOK i (G.neighborSet i ∪ G.neighborSet j) (fun v => arc G i v || arc G j v)
    (by intro v; simp [arc]) (D.good.2.1 i j h).2.2

lemma inside3OK (D : Data G x y) (i j k : V) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (inside (arc G i j || arc G i k || arc G j k)
      (arc G i c || arc G j c || arc G k c) (arc G i d || arc G j d || arc G k d)
      (arc G c d) : ℝ) := by
  by_cases h : (arc G i j || arc G i k || arc G j k) = true
  · simp [inside, h]
  rw [Bool.eq_false_iff.mpr h]
  simp [arc] at h
  exact insideOK i (G.neighborSet i ∪ G.neighborSet j ∪ G.neighborSet k)
    (fun v => arc G i v || arc G j v || arc G k v)
    (by intro v; simp [arc]) (D.good.2.2 i j k h.1.1 h.1.2 h.2).2.2

end FiveFlag

namespace FiveFlag
open Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)

def readBits (a b c d e : V) : Bits :=
  ⟨arc G x a, arc G y a, arc G x b, arc G y b, arc G a b, arc G x c, arc G y c, arc G a c, arc G b c, arc G x d, arc G y d, arc G a d, arc G b d, arc G c d, arc G x e, arc G y e, arc G a e, arc G b e, arc G c e, arc G d e⟩

omit [Fintype V] in
lemma arc_symm (u v : V) : arc G u v = arc G v u := by
  simp only [arc, decide_eq_decide]
  exact G.adj_comm u v

def Safe (f : Bits → ℤ) : Prop :=
  (0 : ℝ) ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, (f (readBits G x y a b c d e) : ℝ)

def SafeWhen (P : Bits → Bool) (f : Bits → ℤ) : Prop :=
  Safe G x y (fun p => if P p then f p else 0)

variable {G x y} {f g : Bits → ℤ} {P : Bits → Bool}

lemma Safe.add (hf : Safe G x y f) (hg : Safe G x y g) :
    Safe G x y (fun p => f p + g p) := by
  unfold Safe at *
  simp only [Int.cast_add, sum_add_distrib]
  exact add_nonneg hf hg

lemma SafeWhen.add (hf : SafeWhen G x y P f) (hg : SafeWhen G x y P g) :
    SafeWhen G x y P (fun p => f p + g p) := by
  unfold SafeWhen at *
  have eq : (fun p => if P p then f p + g p else 0) =
      fun p => (if P p then f p else 0) + (if P p then g p else 0) := by
    funext p
    cases h : P p <;> simp
  rw [eq]
  exact hf.add hg

lemma Safe.swapA (hf : Safe G x y f) : Safe G x y (fun p => f p.swapA) := by
  have eq (a b c d e : V) : (readBits G x y a b c d e).swapA =
      readBits G x y b a c d e := by
    unfold Bits.swapA readBits
    dsimp
    rw [arc_symm G a b]
  unfold Safe at *
  simp only [eq]
  refine le_trans hf (le_of_eq ?_)

  rw [sum_comm]

lemma Safe.swapB (hf : Safe G x y f) : Safe G x y (fun p => f p.swapB) := by
  have eq (a b c d e : V) : (readBits G x y a b c d e).swapB =
      readBits G x y a c b d e := by
    unfold Bits.swapB readBits
    dsimp
    rw [arc_symm G b c]
  unfold Safe at *
  simp only [eq]
  refine le_trans hf (le_of_eq ?_)
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

lemma Safe.swapC (hf : Safe G x y f) : Safe G x y (fun p => f p.swapC) := by
  have eq (a b c d e : V) : (readBits G x y a b c d e).swapC =
      readBits G x y a b d c e := by
    unfold Bits.swapC readBits
    dsimp
    rw [arc_symm G c d]
  unfold Safe at *
  simp only [eq]
  refine le_trans hf (le_of_eq ?_)
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

lemma Safe.swapD (hf : Safe G x y f) : Safe G x y (fun p => f p.swapD) := by
  have eq (a b c d e : V) : (readBits G x y a b c d e).swapD =
      readBits G x y a b c e d := by
    unfold Bits.swapD readBits
    dsimp
    rw [arc_symm G d e]
  unfold Safe at *
  simp only [eq]
  refine le_trans hf (le_of_eq ?_)
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

lemma Safe.free (hf : Safe G x y f) : Safe G x y (symE f) := by
  have h : Safe G x y (symB f) := hf.add hf.swapA
  have t : Safe G x y (symC f) := (h.add h.swapB).add h.swapB.swapA
  have u : Safe G x y (symD f) := ((t.add t.swapC).add t.swapC.swapB).add t.swapC.swapB.swapA
  exact (((u.add u.swapD).add u.swapD.swapC).add u.swapD.swapC.swapB).add u.swapD.swapC.swapB.swapA

lemma Safe.roots (hf : Safe G y x f) : Safe G x y (fun p => f p.swapRoots) := hf

lemma Safe.all (hf : Safe G x y f) (hr : Safe G y x f) : Safe G x y (symAll f) :=
  hf.free.add hr.free.roots

lemma safe1 (q : ∀ a b c d : V, (0 : ℝ) ≤ ∑ e,
    ((if P (readBits G x y a b c d e) then f (readBits G x y a b c d e) else 0 : ℤ) : ℝ)) :
    SafeWhen G x y P f :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => sum_nonneg fun d _ => q a b c d

lemma safe2 (q : ∀ a b c : V, (0 : ℝ) ≤ ∑ d, ∑ e,
    ((if P (readBits G x y a b c d e) then f (readBits G x y a b c d e) else 0 : ℤ) : ℝ)) :
    SafeWhen G x y P f :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => q a b c

lemma safe3 (q : ∀ a b : V, (0 : ℝ) ≤ ∑ c, ∑ d, ∑ e,
    ((if P (readBits G x y a b c d e) then f (readBits G x y a b c d e) else 0 : ℤ) : ℝ)) :
    SafeWhen G x y P f :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => q a b

lemma safe4 (q : ∀ a : V, (0 : ℝ) ≤ ∑ b, ∑ c, ∑ d, ∑ e,
    ((if P (readBits G x y a b c d e) then f (readBits G x y a b c d e) else 0 : ℤ) : ℝ)) :
    SafeWhen G x y P f :=
  sum_nonneg fun a _ => q a

lemma gate10 (P : Bool) (k : ℕ) (h : V → ℤ) (hh : (0 : ℝ) ≤ ∑ e, (h e : ℝ)) :
    (0 : ℝ) ≤ ∑ e, ((if P then (k : ℤ) * (h e) else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum]
    exact mul_nonneg (Nat.cast_nonneg _) hh

lemma gate20 (P : Bool) (k : ℕ) (h : V → V → ℤ) (hh : (0 : ℝ) ≤ ∑ d, ∑ e, (h d e : ℝ)) :
    (0 : ℝ) ≤ ∑ d, ∑ e, ((if P then (k : ℤ) * (h d e) else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum]
    exact mul_nonneg (Nat.cast_nonneg _) hh

lemma gate01 (P : Bool) (k : ℕ) (v : V → ℤ) :
    (0 : ℝ) ≤ ∑ d, ∑ e, ((if P then (k : ℤ) * ((v d * v e)) else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum, ← sum_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

lemma gate02 (P : Bool) (k : ℕ) (v : V → V → ℤ) :
    (0 : ℝ) ≤ ∑ b, ∑ c, ∑ d, ∑ e, ((if P then (k : ℤ) * ((v b c * v d e)) else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum, ← sum_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

lemma gate11 (P : Bool) (k : ℕ) (h : V → ℤ) (v : V → ℤ) (hh : (0 : ℝ) ≤ ∑ c, (h c : ℝ)) :
    (0 : ℝ) ≤ ∑ c, ∑ d, ∑ e, ((if P then (k : ℤ) * (h c * (v d * v e)) else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum, ← sum_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hh (mul_self_nonneg _))

lemma gate21 (P : Bool) (k : ℕ) (h : V → V → ℤ) (v : V → ℤ) (hh : (0 : ℝ) ≤ ∑ b, ∑ c, (h b c : ℝ)) :
    (0 : ℝ) ≤ ∑ b, ∑ c, ∑ d, ∑ e, ((if P then (k : ℤ) * (h b c * (v d * v e)) else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum, ← sum_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hh (mul_self_nonneg _))

lemma fail_of_valid (hf : Safe G x y f) (hr : Safe G y x f) (h : G.CliqueFree 3) (hxy : G.Adj x y)
    (bad : ∀ p : Bits, p.valid = true → symAll f p < 0) : False := by
  have tri (a b c : V) : noTri (arc G a b) (arc G a c) (arc G b c) = true := by
    by_cases hab : G.Adj a b
    · by_cases hac : G.Adj a c
      · have hbc := G.isIndepSet_neighborSet_of_triangleFree h a
        have hb : ¬ G.Adj b c := fun h' => hbc hab hac h'.ne h'
        simp [noTri, arc, hb]
      simp [noTri, arc, hac]
    simp [noTri, arc, hab]
  have ex (a : V) : noTri true (arc G x a) (arc G y a) = true := by
    simpa [arc, hxy] using tri x y a
  have ok (a b c d e : V) : (readBits G x y a b c d e).valid = true := by
    simp only [readBits, Bits.valid, tri, ex, Bool.and_self]
  have : Nonempty V := ⟨x⟩
  refine (not_lt_of_ge (hf.all hr)) ?_
  refine sum_neg (fun a _ => ?_) univ_nonempty
  refine sum_neg (fun b _ => ?_) univ_nonempty
  refine sum_neg (fun c _ => ?_) univ_nonempty
  refine sum_neg (fun d _ => ?_) univ_nonempty
  refine sum_neg (fun e _ => ?_) univ_nonempty
  exact_mod_cast bad _ (ok a b c d e)

end FiveFlag

namespace FiveFlag

def term0 (p : Bits) : ℤ :=
  582072241980358652854272 * ((edgeRest (true) (p.yd || p.xd) (p.ye || p.xe) p.de p.xd p.yd))

def term1 (p : Bits) : ℤ :=
  4299598059882877668032512 * ((edgeRest (true) (p.yd || p.xd) (p.ye || p.xe) p.de p.xd p.yd))

def term2 (p : Bits) : ℤ :=
  707229567471491242524672 * ((triRest (p.ab || p.ac || p.bc) (p.ad || p.bd || p.cd) (p.ae || p.be || p.ce) p.de))

def term3 (p : Bits) : ℤ :=
  1681444717505337362481152 * ((edgeRest (true) (p.yd || p.xd) (p.ye || p.xe) p.de p.xd p.yd))

def term4 (p : Bits) : ℤ :=
  543328874068946788024320 * ((edgeRest (p.xa) (p.xd || p.ad) (p.xe || p.ae) p.de p.xd p.yd))

def term5 (p : Bits) : ℤ :=
  21080820815210193430249472 * ((triRest (p.ya || p.yb || p.ab) (p.yd || p.ad || p.bd) (p.ye || p.ae || p.be) p.de))

def term6 (p : Bits) : ℤ :=
  322295493193007646625497088 * ((triRest (p.ya || p.yb || p.ab) (p.yd || p.ad || p.bd) (p.ye || p.ae || p.be) p.de))

def term7 (p : Bits) : ℤ :=
  9317220033751997558554624 * ((triRest (p.ab || p.ac || p.bc) (p.ad || p.bd || p.cd) (p.ae || p.be || p.ce) p.de))

def term8 (p : Bits) : ℤ :=
  9244125367912375374577664 * ((edgeRest (true) (p.yd || p.xd) (p.ye || p.xe) p.de p.xd p.yd))

def term9 (p : Bits) : ℤ :=
  112208075799625210003456 * ((edgeRest (p.yb) (p.yd || p.bd) (p.ye || p.be) p.de p.xd p.yd))

def term10 (p : Bits) : ℤ :=
  320514654929528333271040000 * ((triRest (p.ya || p.yb || p.ab) (p.yd || p.ad || p.bd) (p.ye || p.ae || p.be) p.de))

def term11 (p : Bits) : ℤ :=
  16953891816905954037858304 * ((edgeRest (true) (p.yd || p.xd) (p.ye || p.xe) p.de p.xd p.yd))

def term12 (p : Bits) : ℤ :=
  6148013829142724692934656 * ((edgeRest (true) (p.yd || p.xd) (p.ye || p.xe) p.de p.xd p.yd))

def term13 (p : Bits) : ℤ :=
  778424142471030842064896 * ((inside (p.ya || p.yb || p.ab) (p.yd || p.ad || p.bd) (p.ye || p.ae || p.be) p.de))

def term14 (p : Bits) : ℤ :=
  14186685956854239834669056 * ((triRest (p.ya || p.yb || p.ab) (p.yd || p.ad || p.bd) (p.ye || p.ae || p.be) p.de))

def term15 (p : Bits) : ℤ :=
  10020746296279699050987520 * ((inside (p.ya || p.yb || p.ab) (p.yd || p.ad || p.bd) (p.ye || p.ae || p.be) p.de))

def term16 (p : Bits) : ℤ :=
  133405630015201350485278720 * ((lowRoot p.xe p.ye))

def term17 (p : Bits) : ℤ :=
  3292357429327000546312192 * ((lowRoot p.xe p.ye))

def term18 (p : Bits) : ℤ :=
  22479007828847947186962432 * ((lowRoot p.xe p.ye))

def term19 (p : Bits) : ℤ :=
  63213099208944461310590976 * ((lowRoot p.xe p.ye))

def term20 (p : Bits) : ℤ :=
  90985786559232658678743040 * ((lowRoot p.xe p.ye))

def term21 (p : Bits) : ℤ :=
  76777740421606220287180800 * ((lowRoot p.xe p.ye))

def term22 (p : Bits) : ℤ :=
  26794716123750471760347136 * ((lowRoot p.xe p.ye))

def term23 (p : Bits) : ℤ :=
  134865078247522536515436544 * ((cover3 (p.yc || p.yd || p.cd) p.ye p.ce p.de))

def term24 (p : Bits) : ℤ :=
  118067213304150498140487680 * ((lowRoot p.xe p.ye))

def term25 (p : Bits) : ℤ :=
  185880215855559786593517568 * ((lowRoot p.xe p.ye))

def term26 (p : Bits) : ℤ :=
  72646774746777014033711104 * ((lowRoot p.xe p.ye))

def term27 (p : Bits) : ℤ :=
  321202300335470203017101312 * ((cover3 (p.yb || p.yc || p.bc) p.ye p.be p.ce))

def term28 (p : Bits) : ℤ :=
  774114745826254795919327232 * ((cover3 (p.xb || p.xc || p.bc) p.xe p.be p.ce))

def term29 (p : Bits) : ℤ :=
  535027587203475987912196096 * ((cover3 (p.xc || p.xd || p.cd) p.xe p.ce p.de))

def term30 (p : Bits) : ℤ :=
  5231505686773624784296083456 * ((cover3 (p.yb || p.yc || p.bc) p.ye p.be p.ce))

def term31 (p : Bits) : ℤ :=
  2067171169354513403154006016 * ((cover3 (p.xb || p.xc || p.bc) p.xe p.be p.ce))

def term32 (p : Bits) : ℤ :=
  398661443349936228014227456 * ((lowRoot p.xe p.ye))

def term33 (p : Bits) : ℤ :=
  2516353736016445070909636608 * ((cover3 (p.xb || p.xc || p.bc) p.xe p.be p.ce))

def term34 (p : Bits) : ℤ :=
  1301530082171035262572822528 * ((lowRoot p.xe p.ye))

def term35 (p : Bits) : ℤ :=
  2349810248884454803321651200 * ((cover3 (p.ya || p.yc || p.ac) p.ye p.ae p.ce))

def term36 (p : Bits) : ℤ :=
  1418492184249537849183961088 * ((lowRoot p.xe p.ye))

def term37 (p : Bits) : ℤ :=
  168136367075942525548101632 * ((lowRoot p.xe p.ye))

def term38 (p : Bits) : ℤ :=
  3018334381210079337551757312 * ((lowRoot p.xe p.ye))

def term39 (p : Bits) : ℤ :=
  9166691734858832464891084800 * ((cover3 (p.ya || p.yb || p.ab) p.ye p.ae p.be))

def term40 (p : Bits) : ℤ :=
  3709680576385323688506949632 * ((cover3 (p.yb || p.yc || p.bc) p.ye p.be p.ce))

def term41 (p : Bits) : ℤ :=
  1260371384996589569218445312 * ((lowRoot p.xe p.ye))

def vec42 (z0 z1 z2 z3 _z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 0 else (-2300)) else (bif z3 then 2300 else 0)) else (bif z0 then 0 else (bif z2 then (bif z3 then 0 else (-6687)) else (bif z3 then 6687 else 0))))

def term42 (p : Bits) : ℤ :=
  13684550776725590016 * ((vec42 p.xd p.yd p.ad p.bd p.cd) * (vec42 p.xe p.ye p.ae p.be p.ce))

def vec43 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then 0 else (bif z0 then (-3718) else (bif z1 then (-3290) else (-5035)))) else (bif z1 then (bif z2 then 0 else (bif z4 then 3290 else 0)) else (bif z0 then (bif z4 then 3718 else 0) else (bif z2 then 0 else (bif z4 then 5035 else 0)))))

def term43 (p : Bits) : ℤ :=
  13228558036527964160 * ((vec43 p.xd p.yd p.ad p.bd p.cd) * (vec43 p.xe p.ye p.ae p.be p.ce))

def vec44 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then 4964 else (bif z4 then (-4964) else 0)) else (bif z1 then (bif z2 then (-4964) else (bif z4 then 4964 else 0)) else 0)) else (bif z0 then (bif z2 then 602 else (bif z4 then (-602) else 0)) else (bif z1 then (bif z2 then (-602) else (bif z4 then 602 else 0)) else 0)))

def term44 (p : Bits) : ℤ :=
  29564883202911596544 * ((vec44 p.xd p.yd p.ad p.bd p.cd) * (vec44 p.xe p.ye p.ae p.be p.ce))

def vec45 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-5100) else (bif z1 then 5100 else 0)) else (bif z0 then 4897 else (bif z1 then (-4897) else 0)))

def term45 (p : Bits) : ℤ :=
  162393495557521920 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec45 p.xd p.yd p.ad) * (vec45 p.xe p.ye p.ae))))

def vec46 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then (-1627) else (bif z1 then (-1999) else (-6585)))) else (bif z3 then (bif z0 then 1627 else (bif z1 then 1999 else 6585)) else 0))

def term46 (p : Bits) : ℤ :=
  7485095760500008960 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec46 p.xd p.yd p.ad p.bd) * (vec46 p.xe p.ye p.ae p.be))))

def vec47 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-5000) else (bif z3 then 5000 else 0)) else (bif z1 then (bif z2 then 5000 else (bif z3 then (-5000) else 0)) else 0))

def term47 (p : Bits) : ℤ :=
  11875988028238364672 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec47 p.xd p.yd p.ad p.bd) * (vec47 p.xe p.ye p.ae p.be))))

def vec48 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 2053 else (bif z3 then (-2053) else 0)) else (bif z1 then (bif z2 then 5984 else (bif z3 then (-5984) else 0)) else (bif z2 then 3159 else (bif z3 then (-3159) else 0))))

def term48 (p : Bits) : ℤ :=
  23808941383989104 * (((cover1 p.yc) * ((vec48 p.xd p.yd p.ad p.bd) * (vec48 p.xe p.ye p.ae p.be))))

def vec49 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-363) else (bif z4 then 363 else 0)) else (bif z3 then (-976) else (bif z4 then 976 else 0))) else (bif z0 then (bif z3 then (-1871) else (bif z4 then 1871 else 0)) else (bif z2 then (bif z3 then 6531 else (bif z4 then (-6531) else 0)) else (bif z3 then (-1660) else (bif z4 then 1660 else 0)))))

def term49 (p : Bits) : ℤ :=
  50315253392133988352 * ((vec49 p.xd p.yd p.ad p.bd p.cd) * (vec49 p.xe p.ye p.ae p.be p.ce))

def vec50 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then 0 else (bif z0 then 1523 else (bif z1 then (-6145) else (-3151)))) else (bif z1 then (bif z2 then 0 else (bif z4 then 6145 else 0)) else (bif z0 then (bif z4 then (-1523) else 0) else (bif z2 then 0 else (bif z4 then 3151 else 0)))))

def term50 (p : Bits) : ℤ :=
  31032343148382289920 * ((vec50 p.xd p.yd p.ad p.bd p.cd) * (vec50 p.xe p.ye p.ae p.be p.ce))

def vec51 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-3157) else (-4496)) else (bif z0 then (-4438) else (bif z2 then (-2845) else 6483)))

def term51 (p : Bits) : ℤ :=
  69271038460393568 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec51 p.xd p.yd p.ad) * (vec51 p.xe p.ye p.ae))))

def vec52 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 6036 else (bif z1 then 6036 else (-1635))) else (bif z0 then 1189 else (bif z1 then 1189 else (-4652))))

def term52 (p : Bits) : ℤ :=
  59282265241412800 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec52 p.xd p.yd p.ad) * (vec52 p.xe p.ye p.ae))))

def vec53 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-4959) else (bif z1 then 4959 else 0)) else (bif z0 then (-5041) else (bif z1 then 5041 else 0)))

def term53 (p : Bits) : ℤ :=
  144931120999263680 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec53 p.xd p.yd p.ad) * (vec53 p.xe p.ye p.ae))))

def vec54 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 1908 else (bif z1 then 1908 else 9045)) else (bif z0 then (-2296) else (bif z1 then (-2296) else 597)))

def term54 (p : Bits) : ℤ :=
  278773890341649632 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec54 p.xd p.yd p.ad) * (vec54 p.xe p.ye p.ae))))

def vec55 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then 5000 else (bif z1 then (-5000) else 0))) else (bif z3 then (bif z0 then (-5000) else (bif z1 then 5000 else 0)) else 0))

def term55 (p : Bits) : ℤ :=
  329072570750433856 * (((cover2 (p.ab) p.ac p.bc) * ((vec55 p.xd p.yd p.ad p.bd) * (vec55 p.xe p.ye p.ae p.be))))

def vec56 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then (-5477) else (bif z1 then 4461 else (-314)))) else (bif z3 then (bif z0 then 5477 else (bif z1 then (-4461) else 314)) else 0))

def term56 (p : Bits) : ℤ :=
  2295962175470606592 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec56 p.xd p.yd p.ad p.bd) * (vec56 p.xe p.ye p.ae p.be))))

def vec57 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-5247) else (bif z3 then 5247 else 0)) else (bif z1 then (bif z2 then (-719) else (bif z3 then 719 else 0)) else (bif z2 then (-4686) else (bif z3 then 4686 else 0))))

def term57 (p : Bits) : ℤ :=
  93571094525108656 * (((cover1 p.yc) * ((vec57 p.xd p.yd p.ad p.bd) * (vec57 p.xe p.ye p.ae p.be))))

def vec58 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 3780 else (bif z4 then (-3780) else 0)) else (bif z3 then 3304 else (bif z4 then (-3304) else 0))) else (bif z0 then (bif z3 then (-663) else (bif z4 then 663 else 0)) else (bif z2 then (bif z3 then 4103 else (bif z4 then (-4103) else 0)) else (bif z3 then 2742 else (bif z4 then (-2742) else 0)))))

def term58 (p : Bits) : ℤ :=
  16455615601666314240 * ((vec58 p.xd p.yd p.ad p.bd p.cd) * (vec58 p.xe p.ye p.ae p.be p.ce))

def vec59 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then (-1316) else (bif z4 then (-1316) else 6759)) else (bif z1 then (bif z2 then 1316 else (bif z4 then 1316 else (-6759))) else 0)) else (bif z0 then (bif z2 then 2 else (bif z4 then 2 else 924)) else (bif z1 then (bif z2 then (-2) else (bif z4 then (-2) else (-924))) else 0)))

def term59 (p : Bits) : ℤ :=
  2216624646299461120 * ((vec59 p.xd p.yd p.ad p.bd p.cd) * (vec59 p.xe p.ye p.ae p.be p.ce))

def vec60 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 5044 else (bif z1 then (-5044) else 0)) else (bif z0 then (-3309) else (bif z1 then 3309 else 0))) else (bif z0 then (bif z3 then (-3309) else (bif z4 then (-1225) else 1075)) else (bif z1 then (bif z3 then 3309 else (bif z4 then 1225 else (-1075))) else 0)))

def term60 (p : Bits) : ℤ :=
  50510671334584197120 * ((vec60 p.xd p.yd p.ad p.bd p.cd) * (vec60 p.xe p.ye p.ae p.be p.ce))

def vec61 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 0 else 3531) else (bif z1 then (bif z2 then 0 else (-3531)) else (bif z2 then 3531 else (bif z3 then (-3531) else 0)))) else (bif z0 then (bif z2 then (-4965) else (bif z3 then 0 else 455)) else (bif z1 then (bif z2 then 0 else (bif z3 then 4965 else (-455))) else (bif z2 then 455 else (bif z3 then (-455) else 0)))))

def term61 (p : Bits) : ℤ :=
  97046687581276336 * ((vec61 p.xb p.yb p.xc p.yc p.bc) * (vec61 p.xd p.yd p.xe p.ye p.de))

def vec62 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-67) else (bif z1 then 67 else 0)) else (bif z0 then 7071 else (bif z1 then (-7071) else 0)))

def term62 (p : Bits) : ℤ :=
  37808107780790776 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec62 p.xd p.yd p.ad) * (vec62 p.xe p.ye p.ae))))

def vec63 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then (-4892) else (-1162)) else (bif z1 then (bif z2 then 4892 else 1162) else (bif z2 then 4972 else (bif z3 then (-4972) else 0))))

def term63 (p : Bits) : ℤ :=
  41320163542673928 * ((vec63 p.xd p.yd p.ad p.bd) * (vec63 p.xe p.ye p.ae p.be))

def vec64 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then 0 else (bif z0 then (-5907) else (bif z1 then (-244) else (-3879)))) else (bif z1 then (bif z2 then 0 else (bif z4 then 244 else 0)) else (bif z0 then (bif z4 then 5907 else 0) else (bif z2 then 0 else (bif z4 then 3879 else 0)))))

def term64 (p : Bits) : ℤ :=
  143691232854976331776 * ((vec64 p.xd p.yd p.ad p.bd p.cd) * (vec64 p.xe p.ye p.ae p.be p.ce))

def vec65 (z0 z1 z2 z3 _z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then 5000 else (bif z1 then (-5000) else 0))) else (bif z0 then (bif z3 then (-5000) else 0) else (bif z1 then (bif z3 then 5000 else 0) else 0)))

def term65 (p : Bits) : ℤ :=
  22050480582988242944 * ((vec65 p.xd p.yd p.ad p.bd p.cd) * (vec65 p.xe p.ye p.ae p.be p.ce))

def vec66 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-4068) else (-595)) else (bif z0 then 5070 else (bif z2 then 6153 else (-4419))))

def term66 (p : Bits) : ℤ :=
  29813067186943220 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec66 p.xd p.yd p.ad) * (vec66 p.xe p.ye p.ae))))

def vec67 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 4773 else (-6941)) else (bif z0 then 1691 else (bif z2 then (-3507) else 3727)))

def term67 (p : Bits) : ℤ :=
  2387007278007476 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec67 p.xd p.yd p.ad) * (vec67 p.xe p.ye p.ae))))

def vec68 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 2212 else (bif z4 then (-2212) else 0)) else (bif z3 then 338 else (bif z4 then (-338) else 0))) else (bif z0 then (bif z3 then 678 else (bif z4 then (-678) else 0)) else (bif z2 then (bif z3 then (-6661) else (bif z4 then 6661 else 0)) else (bif z3 then (-412) else (bif z4 then 412 else 0)))))

def term68 (p : Bits) : ℤ :=
  10209892050376781824 * ((vec68 p.xd p.yd p.ad p.bd p.cd) * (vec68 p.xe p.ye p.ae p.be p.ce))

def vec69 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then (-4022) else (bif z4 then (-4022) else 3442)) else (bif z1 then (bif z2 then 4022 else (bif z4 then 4022 else (-3442))) else 0)) else (bif z0 then (bif z2 then 1690 else (bif z4 then 1690 else (-306))) else (bif z1 then (bif z2 then (-1690) else (bif z4 then (-1690) else 306)) else 0)))

def term69 (p : Bits) : ℤ :=
  2088424298920670720 * ((vec69 p.xd p.yd p.ad p.bd p.cd) * (vec69 p.xe p.ye p.ae p.be p.ce))

def vec70 (z0 z1 z2 z3 _z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then 3138 else (bif z1 then 3138 else 5505))) else (bif z0 then (bif z3 then (-3138) else 0) else (bif z1 then (bif z3 then (-3138) else 0) else (bif z3 then (-5505) else 0))))

def term70 (p : Bits) : ℤ :=
  56249598117717860352 * ((vec70 p.xd p.yd p.ad p.bd p.cd) * (vec70 p.xe p.ye p.ae p.be p.ce))

def vec71 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 4070 else (bif z1 then (-4070) else 0)) else (bif z0 then (-3340) else (bif z1 then 3340 else 0))) else (bif z0 then (bif z3 then (-3340) else (bif z4 then (-556) else 3288)) else (bif z1 then (bif z3 then 3340 else (bif z4 then 556 else (-3288))) else 0)))

def term71 (p : Bits) : ℤ :=
  2334602278009222656 * ((vec71 p.xd p.yd p.ad p.bd p.cd) * (vec71 p.xe p.ye p.ae p.be p.ce))

def vec72 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-161) else (-4556)) else (bif z0 then 4259 else (bif z2 then (-4819) else 1237))) else (bif z1 then (bif z2 then (-2001) else (-2861)) else (bif z0 then 4692 else (bif z2 then (-524) else (-1363)))))

def term72 (p : Bits) : ℤ :=
  1571099249789711616 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec72 p.xd p.yd p.ad p.bd) * (vec72 p.xe p.ye p.ae p.be))))

def vec73 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-473) else (bif z3 then (-5869) else 3184)) else (bif z0 then (bif z3 then 5865 else (-2353)) else (bif z2 then (-3336) else (bif z3 then 1279 else 1581))))

def term73 (p : Bits) : ℤ :=
  73385001554396096 * (((edgeMax (p.xa) p.xc p.yc p.xc p.ac) * ((vec73 p.xd p.yd p.ad p.bd) * (vec73 p.xe p.ye p.ae p.be))))

def vec74 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 6068 else (bif z1 then (-6068) else 0)) else (bif z0 then (-2294) else (bif z1 then 2294 else 0))) else (bif z3 then (bif z0 then (-2294) else (bif z1 then 2294 else 0)) else (bif z0 then (-1629) else (bif z1 then 1629 else 0))))

def term74 (p : Bits) : ℤ :=
  10620917562740226 * (((cover2 (p.ab) p.ac p.bc) * ((vec74 p.xd p.yd p.ad p.bd) * (vec74 p.xe p.ye p.ae p.be))))

def vec75 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then 6535 else (bif z1 then 2397 else 1247))) else (bif z3 then (bif z0 then (-6535) else (bif z1 then (-2397) else (-1247))) else 0))

def term75 (p : Bits) : ℤ :=
  112791140331202560 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec75 p.xd p.yd p.ad p.bd) * (vec75 p.xe p.ye p.ae p.be))))

def vec76 (z0 z1 z2 z3 _z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 0 else (-4285)) else (bif z3 then 4285 else 0)) else (bif z0 then 0 else (bif z2 then (bif z3 then 0 else (-5625)) else (bif z3 then 5625 else 0))))

def term76 (p : Bits) : ℤ :=
  9736256010203607040 * ((vec76 p.xd p.yd p.ad p.bd p.cd) * (vec76 p.xe p.ye p.ae p.be p.ce))

def vec77 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z1 then (bif z2 then (bif z3 then 0 else (-6371)) else (bif z3 then 6371 else 0)) else (bif z2 then (bif z3 then 0 else 1355) else (bif z0 then 0 else (bif z3 then (-1355) else 0)))) else (bif z1 then (bif z2 then (bif z3 then 0 else 164) else (bif z3 then (-164) else 0)) else (bif z2 then (bif z3 then 0 else (-2747)) else (bif z0 then 0 else (bif z3 then 2747 else 0)))))

def term77 (p : Bits) : ℤ :=
  4297378820248068096 * ((vec77 p.xd p.yd p.ad p.bd p.cd) * (vec77 p.xe p.ye p.ae p.be p.ce))

def vec78 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 4509 else (bif z4 then (-1767) else 5136)) else (bif z1 then (bif z2 then (-4509) else (bif z4 then 1767 else (-5136))) else (bif z2 then (bif z3 then 0 else (-409)) else (bif z3 then 409 else 0))))

def term78 (p : Bits) : ℤ :=
  3605030698823831552 * ((vec78 p.xd p.yd p.ad p.bd p.cd) * (vec78 p.xe p.ye p.ae p.be p.ce))

def vec79 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 1179 else (bif z4 then 0 else 396)) else (bif z1 then (bif z3 then 0 else (bif z4 then (-1179) else (-396))) else (bif z3 then 396 else (bif z4 then (-396) else 0)))) else (bif z6 then (bif z0 then (bif z4 then (-1240) else 2264) else (bif z1 then (bif z3 then 1240 else (-2264)) else (bif z3 then 1904 else (bif z4 then (-1904) else 0)))) else (bif z0 then (bif z3 then (-2319) else (bif z4 then (-2675) else (-316))) else (bif z1 then (bif z3 then 2675 else (bif z4 then 2319 else 316)) else (bif z3 then (-1098) else (bif z4 then 1098 else 0)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 1240 else 1904) else (bif z1 then (bif z3 then (-1240) else (-1904)) else (bif z3 then 2264 else (bif z4 then (-2264) else 0)))) else (bif z0 then (bif z3 then (-2319) else (bif z4 then 2675 else (-1098))) else (bif z1 then (bif z3 then (-2675) else (bif z4 then 2319 else 1098)) else (bif z3 then (-316) else (bif z4 then 316 else 0))))) else (bif z6 then (bif z0 then (bif z4 then 0 else 74) else (bif z1 then (bif z3 then 0 else (-74)) else (bif z3 then 74 else (bif z4 then (-74) else 0)))) else (bif z0 then (bif z3 then 64 else (bif z4 then 0 else 115)) else (bif z1 then (bif z3 then 0 else (bif z4 then (-64) else (-115))) else (bif z3 then 115 else (bif z4 then (-115) else 0)))))))

def term79 (p : Bits) : ℤ :=
  1150239139255133952 * ((vec79 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec79 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec80 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-4787) else (-5547)) else (bif z0 then 6588 else (bif z2 then (-1034) else (-1360))))

def term80 (p : Bits) : ℤ :=
  39082426279747768 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec80 p.xd p.yd p.ad) * (vec80 p.xe p.ye p.ae))))

def vec81 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-3884) else (-7875)) else (bif z0 then 1285 else (bif z2 then 1318 else 4417)))

def term81 (p : Bits) : ℤ :=
  3053776121154608 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec81 p.xd p.yd p.ad) * (vec81 p.xe p.ye p.ae))))

def vec82 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-6048) else (bif z1 then (-6048) else 243)) else (bif z0 then (-2538) else (bif z1 then (-2538) else 3729)))

def term82 (p : Bits) : ℤ :=
  229019371470325408 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec82 p.xd p.yd p.ad) * (vec82 p.xe p.ye p.ae))))

def vec83 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 2156 else (bif z1 then (-3849) else 1638)) else (bif z0 then (-7382) else (bif z1 then 4692 else 1163)))

def term83 (p : Bits) : ℤ :=
  240686797206905856 * (((smallRest false (p.yb) (p.yc) p.bc) * ((vec83 p.xd p.yd p.ad) * (vec83 p.xe p.ye p.ae))))

def vec84 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 3103 else (-239)) else (bif z1 then (bif z2 then (-3103) else 239) else (bif z2 then (-6349) else (bif z3 then 6349 else 0))))

def term84 (p : Bits) : ℤ :=
  449970721428688448 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec84 p.xd p.yd p.ad p.bd) * (vec84 p.xe p.ye p.ae p.be))))

def vec85 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then (-1449) else (-1101)) else (bif z2 then (-5125) else (bif z4 then 5457 else (-2984)))) else (bif z1 then (bif z2 then (-1803) else (bif z4 then (-1165) else (-1098))) else (bif z0 then (bif z4 then 4016 else (-533)) else (bif z2 then (-461) else (bif z4 then 1877 else 2404)))))

def term85 (p : Bits) : ℤ :=
  1140006970985417728 * ((vec85 p.xd p.yd p.ad p.bd p.cd) * (vec85 p.xe p.ye p.ae p.be p.ce))

def vec86 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z0 then (bif z3 then (-314) else (bif z4 then 4470 else (-1601))) else (bif z1 then (bif z2 then (-314) else (bif z4 then 4470 else (-1601))) else (bif z2 then (bif z3 then 219 else (-2129)) else (bif z3 then (-2129) else (bif z4 then 6528 else (-1730))))))

def term86 (p : Bits) : ℤ :=
  17017421379308087296 * ((vec86 p.xd p.yd p.ad p.bd p.cd) * (vec86 p.xe p.ye p.ae p.be p.ce))

def vec87 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 2278 else 445) else (bif z3 then (-390) else (bif z4 then 1343 else (-1408)))) else (bif z0 then (bif z3 then (-3159) else (bif z4 then (-2655) else 4167)) else (bif z2 then (bif z3 then 4446 else 2188) else (bif z3 then (-5365) else (bif z4 then (-1641) else (-512))))))

def term87 (p : Bits) : ℤ :=
  35741146794558013440 * ((vec87 p.xd p.yd p.ad p.bd p.cd) * (vec87 p.xe p.ye p.ae p.be p.ce))

def vec88 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then (-1273) else (bif z4 then (-1273) else 6597)) else (bif z1 then (bif z2 then 1273 else (bif z4 then 1273 else (-6597))) else 0)) else (bif z0 then (bif z2 then 457 else (bif z4 then 457 else (-1679))) else (bif z1 then (bif z2 then (-457) else (bif z4 then (-457) else 1679)) else 0)))

def term88 (p : Bits) : ℤ :=
  2897885678535589888 * ((vec88 p.xd p.yd p.ad p.bd p.cd) * (vec88 p.xe p.ye p.ae p.be p.ce))

def vec89 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-895) else (bif z4 then 1001 else (-1848))) else (bif z1 then (bif z3 then 1001 else (bif z4 then (-895) else (-1848))) else (bif z3 then (-1848) else (bif z4 then (-1848) else 3346)))) else (bif z6 then (bif z0 then (bif z4 then 273 else 711) else (bif z1 then (bif z3 then 273 else 711) else (bif z3 then (-2285) else (bif z4 then (-2285) else (-280))))) else (bif z0 then (bif z3 then (-1122) else (bif z4 then 354 else 586)) else (bif z1 then (bif z3 then 354 else (bif z4 then (-1122) else 586)) else (bif z3 then (-2253) else (bif z4 then (-2253) else 2448)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 273 else (-2285)) else (bif z1 then (bif z3 then 273 else (-2285)) else (bif z3 then 711 else (bif z4 then 711 else (-280))))) else (bif z0 then (bif z3 then (-1122) else (bif z4 then 354 else (-2253))) else (bif z1 then (bif z3 then 354 else (bif z4 then (-1122) else (-2253))) else (bif z3 then 586 else (bif z4 then 586 else 2448))))) else (bif z6 then (bif z0 then (bif z4 then (-7) else 353) else (bif z1 then (bif z3 then (-7) else 353) else (bif z3 then 353 else (bif z4 then 353 else (-2294))))) else (bif z0 then (bif z3 then 1242 else (bif z4 then (-146) else (-46))) else (bif z1 then (bif z3 then (-146) else (bif z4 then 1242 else (-46))) else (bif z3 then (-46) else (bif z4 then (-46) else (-273))))))))

def term89 (p : Bits) : ℤ :=
  9679387464509714432 * ((vec89 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec89 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec90 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 6164 else (bif z1 then 3238 else 5953)) else (bif z0 then (-2151) else (bif z1 then 2357 else (-2429))))

def term90 (p : Bits) : ℤ :=
  2640104800130403840 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec90 p.xd p.yd p.ad) * (vec90 p.xe p.ye p.ae))))

def vec91 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 0 else 6436) else (bif z3 then (-6436) else 0)) else (bif z2 then (bif z3 then 0 else 2929) else (bif z0 then 0 else (bif z3 then (-2929) else 0))))

def term91 (p : Bits) : ℤ :=
  26836076445709700 * (((cover2 (p.ab) p.ac p.bc) * ((vec91 p.xd p.yd p.ad p.bd) * (vec91 p.xe p.ye p.ae p.be))))

def vec92 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 2545 else (-116)) else (bif z0 then 4567 else (bif z2 then (-5963) else 140))) else (bif z1 then (bif z2 then 51 else 1828) else (bif z0 then 3367 else (bif z2 then (-4211) else (-2159)))))

def term92 (p : Bits) : ℤ :=
  60212755549709872 * (((cover2 (p.ab) p.ac p.bc) * ((vec92 p.xd p.yd p.ad p.bd) * (vec92 p.xe p.ye p.ae p.be))))

def vec93 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 3552 else 6377) else (bif z0 then (-5099) else (bif z2 then 4288 else (-391)))) else (bif z1 then (bif z2 then 747 else 1117) else (bif z0 then (-400) else (bif z2 then 254 else (-374)))))

def term93 (p : Bits) : ℤ :=
  7170066994665311232 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec93 p.xd p.yd p.ad p.bd) * (vec93 p.xe p.ye p.ae p.be))))

def vec94 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-4735) else (bif z3 then (-1309) else (-5501))) else (bif z0 then (bif z3 then (-329) else 6294) else (bif z2 then (-602) else (bif z3 then (-2331) else 296))))

def term94 (p : Bits) : ℤ :=
  46480774747718440 * (((cover2 (p.yb) p.yc p.bc) * ((vec94 p.xd p.yd p.ad p.bd) * (vec94 p.xe p.ye p.ae p.be))))

def vec95 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 404 else (bif z4 then 5570 else (-2262))) else (bif z1 then (bif z2 then (-404) else (bif z4 then (-5570) else 2262)) else (bif z2 then (bif z3 then 0 else (-3701)) else (bif z3 then 3701 else 0))))

def term95 (p : Bits) : ℤ :=
  2240181682567798528 * ((vec95 p.xd p.yd p.ad p.bd p.cd) * (vec95 p.xe p.ye p.ae p.be p.ce))

def vec96 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 0 else (-5290)) else (bif z3 then 5290 else 0)) else (bif z2 then (bif z3 then 0 else (-4692)) else (bif z0 then 0 else (bif z3 then 4692 else 0))))

def term96 (p : Bits) : ℤ :=
  37458398393555608 * (((cover2 (p.ab) p.ac p.bc) * ((vec96 p.xd p.yd p.ad p.bd) * (vec96 p.xe p.ye p.ae p.be))))

def vec97 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 6678 else 274) else (bif z0 then 1754 else (bif z2 then 2310 else 6145))) else (bif z1 then (bif z2 then (-1103) else 963) else (bif z0 then (-2392) else (bif z2 then (-830) else (-775)))))

def term97 (p : Bits) : ℤ :=
  101010910512746944 * (((cover2 (p.ab) p.ac p.bc) * ((vec97 p.xd p.yd p.ad p.bd) * (vec97 p.xe p.ye p.ae p.be))))

def vec98 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-6059) else (bif z3 then 1689 else (-5909))) else (bif z0 then (bif z3 then (-1408) else 1525) else (bif z2 then (-263) else (bif z3 then 4274 else 1697))))

def term98 (p : Bits) : ℤ :=
  467345911379600320 * (((cover2 (p.ya) p.yc p.ac) * ((vec98 p.xd p.yd p.ad p.bd) * (vec98 p.xe p.ye p.ae p.be))))

def vec99 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-260) else (bif z3 then 7266 else (-758))) else (bif z0 then (bif z3 then 3658 else 3737) else (bif z2 then (-951) else (bif z3 then 873 else (-4189)))))

def term99 (p : Bits) : ℤ :=
  866442530176874496 * (((cover2 (p.yb) p.yc p.bc) * ((vec99 p.xd p.yd p.ad p.bd) * (vec99 p.xe p.ye p.ae p.be))))

def vec100 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then (-6697) else (bif z1 then 2036 else 1000))) else (bif z3 then (bif z0 then 6697 else (bif z1 then (-2036) else (-1000))) else 0))

def term100 (p : Bits) : ℤ :=
  19121717325868326912 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec100 p.xd p.yd p.ad p.bd) * (vec100 p.xe p.ye p.ae p.be))))

def vec101 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-3171) else (bif z3 then (-3171) else (-3410))) else (bif z1 then (bif z2 then (-3171) else (bif z3 then (-3171) else (-3410))) else (bif z2 then 3658 else (bif z3 then 3658 else 3123))))

def term101 (p : Bits) : ℤ :=
  12430073527168315392 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec101 p.xd p.yd p.ad p.bd) * (vec101 p.xe p.ye p.ae p.be))))

def vec102 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-3540) else 1413) else (bif z2 then 6159 else (bif z4 then (-533) else (-4426)))) else (bif z0 then (bif z4 then (-325) else 145) else (bif z1 then (bif z2 then 3342 else (-2266)) else (bif z2 then (-1878) else (bif z4 then (-1836) else 2084)))))

def term102 (p : Bits) : ℤ :=
  72328528492583536 * ((vec102 p.xd p.yd p.ad p.bd p.cd) * (vec102 p.xe p.ye p.ae p.be p.ce))

def vec103 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-1074) else 1433) else (bif z1 then (bif z2 then (-1074) else 1433) else (bif z2 then (-6087) else (bif z3 then (-6087) else 4318)))) else (bif z0 then (bif z3 then (-393) else 202) else (bif z1 then (bif z2 then (-393) else 202) else (bif z2 then (-240) else (bif z3 then (-240) else 580)))))

def term103 (p : Bits) : ℤ :=
  9267463575224320000 * ((vec103 p.xd p.yd p.ad p.bd p.cd) * (vec103 p.xe p.ye p.ae p.be p.ce))

def vec104 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-353) else (-383)) else (bif z3 then (-1712) else (bif z4 then (-4041) else 665))) else (bif z0 then (bif z3 then (-4950) else (bif z4 then (-2863) else 1421)) else (bif z2 then (bif z3 then (-2465) else 3784) else (bif z3 then (-2001) else (bif z4 then (-3570) else 2858)))))

def term104 (p : Bits) : ℤ :=
  33240934140801286144 * ((vec104 p.xd p.yd p.ad p.bd p.cd) * (vec104 p.xe p.ye p.ae p.be p.ce))

def vec105 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 4790 else (-1533)) else (bif z3 then 5599 else (bif z4 then (-4146) else (-1115)))) else (bif z0 then (bif z3 then (-1682) else (bif z4 then 3423 else 2169)) else (bif z2 then (bif z3 then 1649 else (-1075)) else (bif z3 then 435 else (bif z4 then (-1095) else (-642))))))

def term105 (p : Bits) : ℤ :=
  13655661326936414208 * ((vec105 p.xd p.yd p.ad p.bd p.cd) * (vec105 p.xe p.ye p.ae p.be p.ce))

def vec106 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-378) else 86) else (bif z3 then (-954) else (bif z5 then (-73) else 7))) else (bif z4 then (bif z0 then (bif z5 then (-378) else (-954)) else (bif z2 then (-73) else (bif z5 then 86 else 7))) else (bif z0 then (bif z5 then (-1718) else 465) else (bif z2 then (bif z3 then (-1718) else 1565) else (bif z3 then 465 else (bif z5 then 1565 else (-1036))))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then 2876 else (-1530)) else (bif z3 then 440 else (bif z5 then 3925 else (-1474)))) else (bif z4 then (bif z5 then (-1530) else 1902) else (bif z3 then 195 else (bif z5 then (-2310) else 44)))) else (bif z4 then (bif z5 then (bif z0 then 440 else (bif z2 then 3925 else (-1474))) else (bif z0 then 195 else (bif z2 then (-2310) else 44))) else (bif z0 then (bif z3 then (-696) else (bif z5 then 2447 else (-1765))) else (bif z2 then (bif z3 then 2447 else (bif z5 then (-950) else 856)) else (bif z3 then (-1765) else (bif z5 then 856 else 1283)))))))

def term106 (p : Bits) : ℤ :=
  1202177686405572608 * ((vec106 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec106 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec107 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-5096) else (bif z1 then (-3273) else (-7091))) else (bif z0 then 3486 else (bif z1 then 360 else 861)))

def term107 (p : Bits) : ℤ :=
  855340144150322688 * (((smallRest false (p.yb) (p.yc) p.bc) * ((vec107 p.xd p.yd p.ad) * (vec107 p.xe p.ye p.ae))))

def vec108 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-2411) else (bif z1 then (-8192) else (-2126))) else (bif z0 then (-3472) else (bif z1 then 1018 else 3076)))

def term108 (p : Bits) : ℤ :=
  22014672104454416 * (((inside (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec108 p.xd p.yd p.ad) * (vec108 p.xe p.ye p.ae))))

def vec109 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-626) else (-1121)) else (bif z3 then (-7558) else 2878)) else (bif z2 then (bif z3 then (-1304) else 5511) else (bif z0 then 117 else (bif z3 then (-141) else (-916)))))

def term109 (p : Bits) : ℤ :=
  89781466312569168 * (((cover2 (p.ya) p.yc p.ac) * ((vec109 p.xd p.yd p.ad p.bd) * (vec109 p.xe p.ye p.ae p.be))))

def vec110 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 0 else (-4139)) else (bif z3 then 4139 else 0)) else (bif z2 then (bif z3 then 0 else (-5733)) else (bif z0 then 0 else (bif z3 then 5733 else 0))))

def term110 (p : Bits) : ℤ :=
  312464451190044928 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec110 p.xd p.yd p.ad p.bd) * (vec110 p.xe p.ye p.ae p.be))))

def vec111 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 3625 else 3676) else (bif z1 then (bif z2 then 3625 else 3676) else (bif z2 then (-4329) else (bif z3 then (-4329) else (-3036)))))

def term111 (p : Bits) : ℤ :=
  1490466959112184576 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec111 p.xd p.yd p.ad p.bd) * (vec111 p.xe p.ye p.ae p.be))))

def vec112 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-624) else (-4384)) else (bif z0 then (-2500) else (bif z2 then 2393 else (-6159)))) else (bif z1 then (bif z2 then (-1223) else 595) else (bif z0 then 3574 else (bif z2 then (-3857) else 985))))

def term112 (p : Bits) : ℤ :=
  125292064127751856 * (((cover2 (p.xb) p.xc p.bc) * ((vec112 p.xd p.yd p.ad p.bd) * (vec112 p.xe p.ye p.ae p.be))))

def vec113 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-3715) else (-4394)) else (bif z0 then 4427 else (bif z2 then (-2513) else 1413))) else (bif z1 then (bif z2 then 1013 else 2753) else (bif z0 then (-4539) else (bif z2 then (-2673) else 1619))))

def term113 (p : Bits) : ℤ :=
  3343505673368236032 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec113 p.xd p.yd p.ad p.bd) * (vec113 p.xe p.ye p.ae p.be))))

def vec114 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 5295 else (bif z3 then 777 else 4407)) else (bif z0 then (bif z3 then 3821 else (-722)) else (bif z2 then (-5951) else (bif z3 then 606 else (-1016)))))

def term114 (p : Bits) : ℤ :=
  110104931112134960 * (((cover2 (p.yb) p.yc p.bc) * ((vec114 p.xd p.yd p.ad p.bd) * (vec114 p.xe p.ye p.ae p.be))))

def vec115 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 2311 else (bif z3 then 3170 else 1409)) else (bif z0 then (bif z3 then (-5099) else (-5840)) else (bif z2 then 1124 else (bif z3 then 4336 else 1564))))

def term115 (p : Bits) : ℤ :=
  1074583201779849600 * (((cover2 (p.yb) p.yc p.bc) * ((vec115 p.xd p.yd p.ad p.bd) * (vec115 p.xe p.ye p.ae p.be))))

def vec116 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then 3659 else (bif z1 then 3659 else 4818))) else (bif z3 then (bif z0 then (-3659) else (bif z1 then (-3659) else (-4818))) else 0))

def term116 (p : Bits) : ℤ :=
  14838460971396888 * (((cover2 (p.ab) p.ac p.bc) * ((vec116 p.xd p.yd p.ad p.bd) * (vec116 p.xe p.ye p.ae p.be))))

def vec117 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 1754 else (bif z3 then 3330 else (-402))) else (bif z1 then (bif z2 then (-1454) else (bif z3 then 4158 else (-1993))) else (bif z2 then (-1164) else (bif z3 then 7536 else (-2035)))))

def term117 (p : Bits) : ℤ :=
  1858580480477651968 * (((cover2 (p.ya) p.yc p.ac) * ((vec117 p.xd p.yd p.ad p.bd) * (vec117 p.xe p.ye p.ae p.be))))

def vec118 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-3963) else 2224) else (bif z3 then 2224 else (-4998))) else (bif z0 then (bif z4 then (-951) else 3078) else (bif z2 then (bif z3 then 2761 else (-1533)) else (bif z3 then (-1533) else (bif z4 then (-3576) else 3733)))))

def term118 (p : Bits) : ℤ :=
  949067604552599552 * ((vec118 p.xd p.yd p.ad p.bd p.cd) * (vec118 p.xe p.ye p.ae p.be p.ce))

def vec119 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 1841 else (-4766)) else (bif z1 then (bif z2 then (-1841) else 4766) else (bif z2 then 3362 else (bif z3 then (-3362) else 0)))) else (bif z0 then (bif z3 then (-3055) else (-1559)) else (bif z1 then (bif z2 then 3055 else 1559) else (bif z2 then (-912) else (bif z3 then 912 else 0)))))

def term119 (p : Bits) : ℤ :=
  2301165387283757312 * ((vec119 p.xd p.yd p.ad p.bd p.cd) * (vec119 p.xe p.ye p.ae p.be p.ce))

def vec120 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-5083) else 5809) else (bif z1 then (-1204) else (bif z3 then 462 else (-3605)))) else (bif z0 then (bif z3 then 996 else (-1311)) else (bif z1 then (bif z2 then 3685 else 736) else (bif z2 then 2437 else (bif z3 then (-1307) else (-1131))))))

def term120 (p : Bits) : ℤ :=
  621094040032787456 * ((vec120 p.xd p.yd p.ad p.bd p.cd) * (vec120 p.xe p.ye p.ae p.be p.ce))

def vec121 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 1477 else (bif z4 then 1477 else (-2570))) else (bif z3 then 982 else (bif z4 then 982 else 309))) else (bif z0 then (bif z3 then 811 else (bif z4 then 811 else (-1159))) else (bif z2 then (bif z3 then 6188 else (bif z4 then 6188 else (-2752))) else (bif z3 then 174 else (bif z4 then 174 else (-358))))))

def term121 (p : Bits) : ℤ :=
  32976691769387044 * ((vec121 p.xd p.yd p.ad p.bd p.cd) * (vec121 p.xe p.ye p.ae p.be p.ce))

def vec122 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then (-3279) else (bif z4 then 3279 else 0)) else (bif z1 then (bif z2 then (-3279) else (bif z4 then 3279 else 0)) else (bif z2 then (-2979) else (bif z4 then 2979 else 0)))) else (bif z0 then (bif z2 then (-26) else (bif z4 then 26 else 0)) else (bif z1 then (bif z2 then (-26) else (bif z4 then 26 else 0)) else (bif z2 then 4430 else (bif z4 then (-4430) else 0)))))

def term122 (p : Bits) : ℤ :=
  4157025735638024192 * ((vec122 p.xd p.yd p.ad p.bd p.cd) * (vec122 p.xe p.ye p.ae p.be p.ce))

def vec123 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 245 else (bif z4 then (-826) else 385)) else (bif z1 then (bif z3 then (-826) else (bif z4 then 245 else 385)) else (bif z3 then 385 else (bif z4 then 385 else (-2426))))) else (bif z6 then (bif z0 then (bif z4 then 261 else 2371) else (bif z1 then (bif z3 then 261 else 2371) else (bif z3 then (-1847) else (bif z4 then (-1847) else 1127)))) else (bif z0 then (bif z3 then 78 else (bif z4 then 569 else (-2369))) else (bif z1 then (bif z3 then 569 else (bif z4 then 78 else (-2369))) else (bif z3 then (-16) else (bif z4 then (-16) else (-1674))))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 261 else (-1847)) else (bif z1 then (bif z3 then 261 else (-1847)) else (bif z3 then 2371 else (bif z4 then 2371 else 1127)))) else (bif z0 then (bif z3 then 78 else (bif z4 then 569 else (-16))) else (bif z1 then (bif z3 then 569 else (bif z4 then 78 else (-16))) else (bif z3 then (-2369) else (bif z4 then (-2369) else (-1674)))))) else (bif z6 then (bif z0 then (bif z4 then (-957) else (-574)) else (bif z1 then (bif z3 then (-957) else (-574)) else (bif z3 then (-574) else (bif z4 then (-574) else (-3331))))) else (bif z0 then (bif z3 then (-1187) else (bif z4 then 1195 else 541)) else (bif z1 then (bif z3 then 1195 else (bif z4 then (-1187) else 541)) else (bif z3 then 541 else (bif z4 then 541 else 1617)))))))

def term123 (p : Bits) : ℤ :=
  2680939205692569088 * ((vec123 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec123 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec124 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 4167 else 2973) else (bif z0 then 5960 else (bif z2 then (-3537) else (-5076))))

def term124 (p : Bits) : ℤ :=
  173974959255213824 * (((smallRest false (p.ab) (p.ac) p.bc) * ((vec124 p.xd p.yd p.ad) * (vec124 p.xe p.ye p.ae))))

def vec125 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 1856 else (bif z1 then (-1883) else (-7408))) else (bif z0 then 5999 else (bif z1 then (-642) else (-1317))))

def term125 (p : Bits) : ℤ :=
  6494364372145659904 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec125 p.xd p.yd p.ad) * (vec125 p.xe p.ye p.ae))))

def vec126 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then (-2632) else (-3119)) else (bif z1 then (bif z2 then (-2068) else (-2937)) else (bif z2 then 206 else (bif z3 then 8282 else 1346))))

def term126 (p : Bits) : ℤ :=
  113753374673579088 * (((edgeMax (p.yb) p.xc p.yc p.yc p.bc) * ((vec126 p.xd p.yd p.ad p.bd) * (vec126 p.xe p.ye p.ae p.be))))

def vec127 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-6422) else (-4284)) else (bif z0 then 5054 else (bif z2 then (-608) else (-244)))) else (bif z1 then (bif z2 then 3129 else 1000) else (bif z0 then (-1861) else (bif z2 then 414 else 147))))

def term127 (p : Bits) : ℤ :=
  107200173484815104 * (((cover2 (p.ab) p.ac p.bc) * ((vec127 p.xd p.yd p.ad p.bd) * (vec127 p.xe p.ye p.ae p.be))))

def vec128 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-353) else (bif z3 then 2507 else 1265)) else (bif z0 then (bif z3 then 5722 else (-2780)) else (bif z2 then (-3898) else (bif z3 then 6020 else (-288)))))

def term128 (p : Bits) : ℤ :=
  11615943428129400832 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec128 p.xd p.yd p.ad p.bd) * (vec128 p.xe p.ye p.ae p.be))))

def vec129 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-3280) else (bif z3 then 4108 else (-4730))) else (bif z0 then (bif z3 then 3526 else 4297) else (bif z2 then (-2060) else (bif z3 then 3399 else (-1814)))))

def term129 (p : Bits) : ℤ :=
  58278428511455000 * (((cover1 p.yc) * ((vec129 p.xd p.yd p.ad p.bd) * (vec129 p.xe p.ye p.ae p.be))))

def vec130 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-2663) else (bif z3 then (-3962) else (-3283))) else (bif z0 then (bif z3 then (-5955) else 108) else (bif z2 then 4647 else (bif z3 then (-1801) else 2476))))

def term130 (p : Bits) : ℤ :=
  1781340308544275968 * (((cover1 p.xc) * ((vec130 p.xd p.yd p.ad p.bd) * (vec130 p.xe p.ye p.ae p.be))))

def vec131 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-4533) else (bif z3 then 4326 else (-3560))) else (bif z0 then (bif z3 then (-1344) else (-1411)) else (bif z2 then (-746) else (bif z3 then 6462 else 1398))))

def term131 (p : Bits) : ℤ :=
  255473006174803712 * (((cover1 p.bc) * ((vec131 p.xd p.yd p.ad p.bd) * (vec131 p.xe p.ye p.ae p.be))))

def vec132 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 6985 else (bif z1 then (-6985) else 0)) else (bif z0 then (-429) else (bif z1 then 429 else 0))) else (bif z3 then (bif z0 then (-429) else (bif z1 then 429 else 0)) else (bif z0 then (-919) else (bif z1 then 919 else 0))))

def term132 (p : Bits) : ℤ :=
  143817564647953008 * (((cover2 (p.ab) p.ac p.bc) * ((vec132 p.xd p.yd p.ad p.bd) * (vec132 p.xe p.ye p.ae p.be))))

def vec133 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 3387 else (bif z3 then (-582) else (-6207))) else (bif z1 then (bif z2 then 611 else (bif z3 then (-4222) else 2636)) else (bif z2 then 2181 else (bif z3 then 4445 else (-37)))))

def term133 (p : Bits) : ℤ :=
  275290021249330592 * (((cover2 (p.ya) p.yc p.ac) * ((vec133 p.xd p.yd p.ad p.bd) * (vec133 p.xe p.ye p.ae p.be))))

def vec134 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z2 then (bif z1 then 173 else (bif z3 then (-1802) else 5601)) else (bif z0 then (bif z3 then 173 else (-841)) else (bif z1 then (-841) else (bif z3 then 5601 else (-4945))))) else (bif z2 then (bif z1 then 1477 else (bif z3 then (-1015) else 1021)) else (bif z0 then (bif z3 then 1477 else 250) else (bif z1 then 250 else (bif z3 then 1021 else (-684))))))

def term134 (p : Bits) : ℤ :=
  2581220788408876544 * ((vec134 p.xd p.yd p.ad p.bd p.cd) * (vec134 p.xe p.ye p.ae p.be p.ce))

def vec135 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then 2625 else 2632) else (bif z2 then (-3328) else (bif z4 then 5642 else 1452))) else (bif z1 then (bif z2 then 2483 else (bif z4 then 1109 else (-1132))) else (bif z0 then (bif z4 then (-3182) else 2160) else (bif z2 then 2762 else (bif z4 then (-1111) else (-2970))))))

def term135 (p : Bits) : ℤ :=
  4142311228733284352 * ((vec135 p.xd p.yd p.ad p.bd p.cd) * (vec135 p.xe p.ye p.ae p.be p.ce))

def vec136 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 1816 else (bif z4 then (-4737) else 3075)) else (bif z1 then (bif z2 then (-1816) else (bif z4 then 4737 else (-3075))) else (bif z2 then (bif z3 then 0 else 3849) else (bif z3 then (-3849) else 0))))

def term136 (p : Bits) : ℤ :=
  10494003714980188160 * ((vec136 p.xd p.yd p.ad p.bd p.cd) * (vec136 p.xe p.ye p.ae p.be p.ce))

def vec137 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 1200 else (bif z4 then (-1200) else 0)) else (bif z3 then 1810 else (bif z4 then (-1810) else 0))) else (bif z0 then (bif z3 then (-1057) else (bif z4 then 1057 else 0)) else (bif z2 then (bif z3 then 6539 else (bif z4 then (-6539) else 0)) else (bif z3 then 1188 else (bif z4 then (-1188) else 0)))))

def term137 (p : Bits) : ℤ :=
  32607247458178002944 * ((vec137 p.xd p.yd p.ad p.bd p.cd) * (vec137 p.xe p.ye p.ae p.be p.ce))

def vec138 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-265) else 2132) else (bif z3 then (-52) else (bif z5 then (-1392) else 1319))) else (bif z4 then (bif z0 then (bif z5 then (-265) else (-52)) else (bif z2 then (-1392) else (bif z5 then 2132 else 1319))) else (bif z0 then (bif z5 then 2498 else (-1058)) else (bif z2 then (bif z3 then 2498 else (-1057)) else (bif z3 then (-1058) else (bif z5 then (-1057) else (-88))))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then (-883) else 516) else (bif z3 then (-748) else (bif z5 then 371 else (-1033)))) else (bif z4 then (bif z5 then 516 else (-252)) else (bif z3 then (-191) else (bif z5 then 3667 else (-1834))))) else (bif z4 then (bif z5 then (bif z0 then (-748) else (bif z2 then 371 else (-1033))) else (bif z0 then (-191) else (bif z2 then 3667 else (-1834)))) else (bif z0 then (bif z3 then 730 else (bif z5 then (-1793) else 1725)) else (bif z2 then (bif z3 then (-1793) else (bif z5 then (-3801) else 421)) else (bif z3 then 1725 else (bif z5 then 421 else (-383))))))))

def term138 (p : Bits) : ℤ :=
  3320292188780330496 * ((vec138 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec138 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec139 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-5911) else (-6311)) else (bif z0 then 3939 else (bif z2 then 2771 else 1429)))

def term139 (p : Bits) : ℤ :=
  75096484963172320 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec139 p.xd p.yd p.ad) * (vec139 p.xe p.ye p.ae))))

def vec140 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-3733) else (-5528)) else (bif z0 then (-3374) else (bif z2 then 5507 else 3715)))

def term140 (p : Bits) : ℤ :=
  34132857730970120 * (((smallRest false (p.ab) (p.ac) p.bc) * ((vec140 p.xd p.yd p.ad) * (vec140 p.xe p.ye p.ae))))

def vec141 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-2805) else (bif z3 then (-2876) else 99)) else (bif z0 then (bif z3 then (-1828) else (-3368)) else (bif z1 then (-5099) else (bif z3 then (-819) else 6519))))

def term141 (p : Bits) : ℤ :=
  10932001676343132 * (((cover2 (p.ya) p.yc p.ac) * ((vec141 p.xd p.yd p.ad p.bd) * (vec141 p.xe p.ye p.ae p.be))))

def vec142 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-916) else (bif z3 then 0 else (-6689))) else (bif z0 then (bif z3 then 916 else 2103) else (bif z1 then (-2103) else (bif z3 then 6689 else 0))))

def term142 (p : Bits) : ℤ :=
  94420422103608640 * (((cover2 (p.ab) p.ac p.bc) * ((vec142 p.xd p.yd p.ad p.bd) * (vec142 p.xe p.ye p.ae p.be))))

def vec143 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 6241 else (-1830)) else (bif z1 then (bif z2 then 6241 else (-1830)) else (bif z2 then 1543 else (bif z3 then 1543 else (-3262)))))

def term143 (p : Bits) : ℤ :=
  517072796106392448 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec143 p.xd p.yd p.ad p.bd) * (vec143 p.xe p.ye p.ae p.be))))

def vec144 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 4112 else (-156)) else (bif z1 then (bif z2 then (-5465) else (-1977)) else (bif z2 then (-3629) else (bif z3 then 5969 else 700))))

def term144 (p : Bits) : ℤ :=
  214591732252901344 * (((cover1 p.yc) * ((vec144 p.xd p.yd p.ad p.bd) * (vec144 p.xe p.ye p.ae p.be))))

def vec145 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 5284 else 3185) else (bif z1 then (bif z2 then (-1662) else 2037) else (bif z2 then (-7215) else (bif z3 then 808 else (-1520)))))

def term145 (p : Bits) : ℤ :=
  202944053108851904 * (((cover2 (p.ya) p.yc p.ac) * ((vec145 p.xd p.yd p.ad p.bd) * (vec145 p.xe p.ye p.ae p.be))))

def vec146 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 589 else 4302) else (bif z0 then 1036 else (bif z2 then (-3843) else 3640))) else (bif z1 then (bif z2 then (-78) else 655) else (bif z0 then 6006 else (bif z2 then 617 else (-3894)))))

def term146 (p : Bits) : ℤ :=
  398429979343167424 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec146 p.xd p.yd p.ad p.bd) * (vec146 p.xe p.ye p.ae p.be))))

def vec147 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 2908 else (bif z3 then (-154) else 2551)) else (bif z0 then (bif z3 then (-3756) else 2656) else (bif z2 then 4162 else (bif z3 then (-6335) else (-2530)))))

def term147 (p : Bits) : ℤ :=
  188812711557675072 * (((cover2 (p.ya) p.yc p.ac) * ((vec147 p.xd p.yd p.ad p.bd) * (vec147 p.xe p.ye p.ae p.be))))

def vec148 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-133) else (bif z3 then 8507 else (-120))) else (bif z0 then (bif z3 then (-2099) else (-2585)) else (bif z2 then 487 else (bif z3 then 3905 else (-1016)))))

def term148 (p : Bits) : ℤ :=
  504695479859115456 * (((cover2 (p.xb) p.xc p.bc) * ((vec148 p.xd p.yd p.ad p.bd) * (vec148 p.xe p.ye p.ae p.be))))

def vec149 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 4530 else (bif z3 then (-4748) else (-3275))) else (bif z1 then (bif z2 then 5014 else (bif z3 then (-2017) else 1251)) else (bif z2 then 2983 else (bif z3 then 2387 else (-917)))))

def term149 (p : Bits) : ℤ :=
  694100249872103424 * (((cover2 (p.ya) p.yc p.ac) * ((vec149 p.xd p.yd p.ad p.bd) * (vec149 p.xe p.ye p.ae p.be))))

def vec150 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-3534) else (bif z3 then 3534 else 0)) else (bif z1 then (bif z2 then (-3534) else (bif z3 then 3534 else 0)) else (bif z2 then (-5002) else (bif z3 then 5002 else 0))))

def term150 (p : Bits) : ℤ :=
  12491071478232612864 * ((vec150 p.xd p.yd p.ad p.bd) * (vec150 p.xe p.ye p.ae p.be))

def vec151 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-2554) else (bif z4 then (-2554) else 3948)) else (bif z3 then 160 else (bif z4 then 160 else (-1557)))) else (bif z0 then (bif z3 then (-125) else (bif z4 then (-125) else 692)) else (bif z2 then (bif z3 then (-5585) else (bif z4 then (-5585) else 2393)) else (bif z3 then 273 else (bif z4 then 273 else 346)))))

def term151 (p : Bits) : ℤ :=
  5176704752930947072 * ((vec151 p.xd p.yd p.ad p.bd p.cd) * (vec151 p.xe p.ye p.ae p.be p.ce))

def vec152 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-4596) else (-462)) else (bif z3 then 1245 else (bif z4 then 27 else (-1451)))) else (bif z0 then (bif z3 then (-2365) else (bif z4 then (-2557) else 2644)) else (bif z2 then (bif z3 then 6535 else 561) else (bif z3 then (-2887) else (bif z4 then (-1790) else 1147)))))

def term152 (p : Bits) : ℤ :=
  25390818634291646464 * ((vec152 p.xd p.yd p.ad p.bd p.cd) * (vec152 p.xe p.ye p.ae p.be p.ce))

def vec153 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 2319 else 1952) else (bif z3 then (-2867) else (bif z4 then (-3204) else 2051))) else (bif z0 then (bif z3 then (-1039) else (bif z4 then (-1449) else 2794)) else (bif z2 then (bif z3 then (-2724) else 2847) else (bif z3 then (-3640) else (bif z4 then (-5265) else 797)))))

def term153 (p : Bits) : ℤ :=
  4555517599289715712 * ((vec153 p.xd p.yd p.ad p.bd p.cd) * (vec153 p.xe p.ye p.ae p.be p.ce))

def vec154 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then (-332) else (bif z4 then 332 else 0)) else (bif z1 then (bif z2 then (-332) else (bif z4 then 332 else 0)) else (bif z2 then (-893) else (bif z4 then 893 else 0)))) else (bif z0 then (bif z2 then (-2651) else (bif z4 then 2651 else 0)) else (bif z1 then (bif z2 then (-2651) else (bif z4 then 2651 else 0)) else (bif z2 then (-5910) else (bif z4 then 5910 else 0)))))

def term154 (p : Bits) : ℤ :=
  19299790167185268736 * ((vec154 p.xd p.yd p.ad p.bd p.cd) * (vec154 p.xe p.ye p.ae p.be p.ce))

def vec155 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then 1773 else (bif z4 then 1773 else (-4612))) else (bif z1 then (bif z2 then (-1773) else (bif z4 then (-1773) else 4612)) else 0)) else (bif z0 then (bif z2 then 17 else (bif z4 then 17 else 4737)) else (bif z1 then (bif z2 then (-17) else (bif z4 then (-17) else (-4737))) else 0)))

def term155 (p : Bits) : ℤ :=
  17240974909877252096 * ((vec155 p.xd p.yd p.ad p.bd p.cd) * (vec155 p.xe p.ye p.ae p.be p.ce))

def vec156 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then 1179 else (-176)) else (bif z3 then (-365) else (bif z5 then (-2402) else 2721))) else (bif z4 then (bif z0 then (bif z5 then 1179 else (-365)) else (bif z2 then (-2402) else (bif z5 then (-176) else 2721))) else (bif z0 then (bif z5 then (-3047) else 1326) else (bif z2 then (bif z3 then (-3047) else 1413) else (bif z3 then 1326 else (bif z5 then 1413 else (-1640))))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then (-194) else 1410) else (bif z3 then (-1110) else (bif z5 then 1617 else (-973)))) else (bif z4 then (bif z5 then 1410 else (-2445)) else (bif z3 then (-95) else (bif z5 then 472 else 214)))) else (bif z4 then (bif z5 then (bif z0 then (-1110) else (bif z2 then 1617 else (-973))) else (bif z0 then (-95) else (bif z2 then 472 else 214))) else (bif z0 then (bif z3 then (-1787) else (bif z5 then 2066 else (-951))) else (bif z2 then (bif z3 then 2066 else (bif z5 then (-1822) else 1449)) else (bif z3 then (-951) else (bif z5 then 1449 else 761)))))))

def term156 (p : Bits) : ℤ :=
  424782656627839744 * ((vec156 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec156 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec157 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-1396) else 962) else (bif z3 then (-201) else (bif z5 then (-1266) else 36))) else (bif z4 then (bif z0 then (bif z5 then (-1396) else (-201)) else (bif z2 then (-1266) else (bif z5 then 962 else 36))) else (bif z0 then (bif z5 then (-1209) else 215) else (bif z2 then (bif z3 then (-1209) else 1491) else (bif z3 then 215 else (bif z5 then 1491 else 762)))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then 1758 else 1436) else (bif z3 then (-1250) else (bif z5 then (-2596) else (-32)))) else (bif z4 then (bif z5 then 1436 else 2170) else (bif z3 then (-171) else (bif z5 then (-4241) else (-452))))) else (bif z4 then (bif z5 then (bif z0 then (-1250) else (bif z2 then (-2596) else (-32))) else (bif z0 then (-171) else (bif z2 then (-4241) else (-452)))) else (bif z0 then (bif z3 then 164 else (bif z5 then 1150 else 234)) else (bif z2 then (bif z3 then 1150 else (bif z5 then 3845 else 320)) else (bif z3 then 234 else (bif z5 then 320 else (-418))))))))

def term157 (p : Bits) : ℤ :=
  3063078232411984896 * ((vec157 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec157 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec158 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 1733 else (bif z4 then 2108 else (-154))) else (bif z1 then (bif z3 then 2108 else (bif z4 then 1733 else (-154))) else (bif z3 then (-154) else (bif z4 then (-154) else (-410))))) else (bif z6 then (bif z0 then (bif z4 then (-939) else 1480) else (bif z1 then (bif z3 then (-939) else 1480) else (bif z3 then (-1377) else (bif z4 then (-1377) else 1550)))) else (bif z0 then (bif z3 then 622 else (bif z4 then 1240 else 1015)) else (bif z1 then (bif z3 then 1240 else (bif z4 then 622 else 1015)) else (bif z3 then 1664 else (bif z4 then 1664 else 1519)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-939) else (-1377)) else (bif z1 then (bif z3 then (-939) else (-1377)) else (bif z3 then 1480 else (bif z4 then 1480 else 1550)))) else (bif z0 then (bif z3 then 622 else (bif z4 then 1240 else 1664)) else (bif z1 then (bif z3 then 1240 else (bif z4 then 622 else 1664)) else (bif z3 then 1015 else (bif z4 then 1015 else 1519))))) else (bif z6 then (bif z0 then (bif z4 then 743 else 1760) else (bif z1 then (bif z3 then 743 else 1760) else (bif z3 then 1760 else (bif z4 then 1760 else (-2981))))) else (bif z0 then (bif z3 then (-575) else (bif z4 then (-1184) else (-1306))) else (bif z1 then (bif z3 then (-1184) else (bif z4 then (-575) else (-1306))) else (bif z3 then (-1306) else (bif z4 then (-1306) else (-9))))))))

def term158 (p : Bits) : ℤ :=
  255211757677790144 * ((vec158 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec158 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec159 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-173) else (bif z4 then (-5052) else (-1222))) else (bif z1 then (bif z3 then (-5052) else (bif z4 then (-173) else (-1222))) else (bif z3 then (-1222) else (bif z4 then (-1222) else (-2815))))) else (bif z6 then (bif z0 then (bif z4 then (-93) else 2125) else (bif z1 then (bif z3 then (-93) else 2125) else (bif z3 then (-146) else (bif z4 then (-146) else 668)))) else (bif z0 then (bif z3 then 458 else (bif z4 then (-922) else 651)) else (bif z1 then (bif z3 then (-922) else (bif z4 then 458 else 651)) else (bif z3 then 72 else (bif z4 then 72 else 878)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-93) else (-146)) else (bif z1 then (bif z3 then (-93) else (-146)) else (bif z3 then 2125 else (bif z4 then 2125 else 668)))) else (bif z0 then (bif z3 then 458 else (bif z4 then (-922) else 72)) else (bif z1 then (bif z3 then (-922) else (bif z4 then 458 else 72)) else (bif z3 then 651 else (bif z4 then 651 else 878))))) else (bif z6 then (bif z0 then (bif z4 then 439 else 378) else (bif z1 then (bif z3 then 439 else 378) else (bif z3 then 378 else (bif z4 then 378 else 1426)))) else (bif z0 then (bif z3 then 1102 else (bif z4 then 171 else (-847))) else (bif z1 then (bif z3 then 171 else (bif z4 then 1102 else (-847))) else (bif z3 then (-847) else (bif z4 then (-847) else (-265))))))))

def term159 (p : Bits) : ℤ :=
  1176861998242926080 * ((vec159 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec159 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec160 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 5065 else (bif z4 then (-1684) else 784)) else (bif z1 then (bif z3 then (-1684) else (bif z4 then 5065 else 784)) else (bif z3 then 784 else (bif z4 then 784 else 2886)))) else (bif z6 then (bif z0 then (bif z4 then 495 else (-657)) else (bif z1 then (bif z3 then 495 else (-657)) else (bif z3 then (-139) else (bif z4 then (-139) else (-1547))))) else (bif z0 then (bif z3 then 1565 else (bif z4 then (-355) else (-807))) else (bif z1 then (bif z3 then (-355) else (bif z4 then 1565 else (-807))) else (bif z3 then 861 else (bif z4 then 861 else (-562))))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 495 else (-139)) else (bif z1 then (bif z3 then 495 else (-139)) else (bif z3 then (-657) else (bif z4 then (-657) else (-1547))))) else (bif z0 then (bif z3 then 1565 else (bif z4 then (-355) else 861)) else (bif z1 then (bif z3 then (-355) else (bif z4 then 1565 else 861)) else (bif z3 then (-807) else (bif z4 then (-807) else (-562)))))) else (bif z6 then (bif z0 then (bif z4 then 350 else 506) else (bif z1 then (bif z3 then 350 else 506) else (bif z3 then 506 else (bif z4 then 506 else 2353)))) else (bif z0 then (bif z3 then (-718) else (bif z4 then (-8) else (-38))) else (bif z1 then (bif z3 then (-8) else (bif z4 then (-718) else (-38))) else (bif z3 then (-38) else (bif z4 then (-38) else (-556))))))))

def term160 (p : Bits) : ℤ :=
  2728610110417611776 * ((vec160 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec160 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec161 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 2325 else 5052) else (bif z0 then 1201 else (bif z2 then 6321 else (-5261))))

def term161 (p : Bits) : ℤ :=
  25856741859453536 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec161 p.xd p.yd p.ad) * (vec161 p.xe p.ye p.ae))))

def vec162 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 3384 else (bif z1 then 5756 else 6544)) else (bif z0 then 396 else (bif z1 then (-3276) else (-1306))))

def term162 (p : Bits) : ℤ :=
  2133125024370319360 * (((smallRest false (p.yb) (p.yc) p.bc) * ((vec162 p.xd p.yd p.ad) * (vec162 p.xe p.ye p.ae))))

def vec163 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-2142) else (bif z1 then 7267 else 6278)) else (bif z0 then (-88) else (bif z1 then (-1542) else (-896))))

def term163 (p : Bits) : ℤ :=
  5337603702706844672 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec163 p.xd p.yd p.ad) * (vec163 p.xe p.ye p.ae))))

def vec164 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then (-6097) else 4402) else (bif z1 then (bif z2 then (-686) else (-1476)) else (bif z2 then 4258 else (bif z3 then (-4731) else 539))))

def term164 (p : Bits) : ℤ :=
  166770205800141216 * (((edgeMax (p.yb) p.xc p.yc p.yc p.bc) * ((vec164 p.xd p.yd p.ad p.bd) * (vec164 p.xe p.ye p.ae p.be))))

def vec165 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 1598 else (-3291)) else (bif z0 then (-938) else (bif z2 then (-1068) else (-8150)))) else (bif z1 then (bif z2 then (-906) else (-2976)) else (bif z0 then 2421 else (bif z2 then (-1087) else 1204))))

def term165 (p : Bits) : ℤ :=
  3549017358549168640 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec165 p.xd p.yd p.ad p.bd) * (vec165 p.xe p.ye p.ae p.be))))

def vec166 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 7073 else 1068) else (bif z0 then 1604 else (bif z2 then (-3545) else 2044))) else (bif z1 then (bif z2 then (-148) else 433) else (bif z0 then 4245 else (bif z2 then (-1163) else (-3153)))))

def term166 (p : Bits) : ℤ :=
  1802468436234763776 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec166 p.xd p.yd p.ad p.bd) * (vec166 p.xe p.ye p.ae p.be))))

def vec167 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-3958) else (bif z3 then (-1422) else 403)) else (bif z0 then (bif z3 then 6540 else 2174) else (bif z2 then (-5526) else (bif z3 then 2005 else 312))))

def term167 (p : Bits) : ℤ :=
  119663083409290480 * (((cover1 p.xc) * ((vec167 p.xd p.yd p.ad p.bd) * (vec167 p.xe p.ye p.ae p.be))))

def vec168 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-2804) else (bif z3 then (-2232) else (-4311))) else (bif z0 then (bif z3 then (-5953) else 1478) else (bif z2 then 5003 else (bif z3 then (-1906) else 1515))))

def term168 (p : Bits) : ℤ :=
  611020989541994880 * (((cover2 (p.ya) p.yc p.ac) * ((vec168 p.xd p.yd p.ad p.bd) * (vec168 p.xe p.ye p.ae p.be))))

def vec169 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-3961) else (bif z1 then (-1841) else (-8243))) else (bif z0 then (-1083) else (bif z1 then (-2322) else 278))) else (bif z3 then (bif z0 then (-2011) else (bif z1 then (-482) else (-393))) else (bif z0 then 528 else (bif z1 then (-235) else 1254))))

def term169 (p : Bits) : ℤ :=
  3861087837523039232 * (((cover2 (p.ya) p.yc p.ac) * ((vec169 p.xd p.yd p.ad p.bd) * (vec169 p.xe p.ye p.ae p.be))))

def vec170 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then 0 else (bif z0 then 2229 else (bif z1 then 5223 else 4214))) else (bif z3 then (bif z0 then (-2229) else (bif z1 then (-5223) else (-4214))) else 0))

def term170 (p : Bits) : ℤ :=
  21323720837111615488 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec170 p.xd p.yd p.ad p.bd) * (vec170 p.xe p.ye p.ae p.be))))

def vec171 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-561) else (bif z3 then (-4737) else (-427))) else (bif z0 then (bif z3 then (-6259) else (-222)) else (bif z2 then 3658 else (bif z3 then (-4325) else 2396))))

def term171 (p : Bits) : ℤ :=
  788378308328941056 * ((vec171 p.xd p.yd p.ad p.bd) * (vec171 p.xe p.ye p.ae p.be))

def vec172 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 2803 else (-3961)) else (bif z3 then (-3961) else 3972)) else (bif z0 then (bif z4 then (-3055) else (-1996)) else (bif z2 then (bif z3 then (-1767) else 3633) else (bif z3 then 3633 else (bif z4 then 928 else (-1138))))))

def term172 (p : Bits) : ℤ :=
  595414221340818176 * ((vec172 p.xd p.yd p.ad p.bd p.cd) * (vec172 p.xe p.ye p.ae p.be p.ce))

def vec173 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 924 else (-35)) else (bif z3 then (-35) else (bif z4 then 1127 else 1376))) else (bif z0 then (bif z4 then 5193 else (-1908)) else (bif z2 then (bif z3 then (-5829) else (-2042)) else (bif z3 then (-2042) else (bif z4 then 4793 else 300)))))

def term173 (p : Bits) : ℤ :=
  490622452427634752 * ((vec173 p.xd p.yd p.ad p.bd p.cd) * (vec173 p.xe p.ye p.ae p.be p.ce))

def vec174 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z2 then (bif z1 then (-479) else (bif z3 then 5175 else (-5422))) else (bif z0 then (bif z3 then (-479) else 528) else (bif z1 then 528 else (bif z3 then (-5422) else 1759)))) else (bif z2 then (bif z1 then (-142) else (bif z3 then 2411 else (-1421))) else (bif z0 then (bif z3 then (-142) else 446) else (bif z1 then 446 else (bif z3 then (-1421) else (-132))))))

def term174 (p : Bits) : ℤ :=
  38864112304720994304 * ((vec174 p.xd p.yd p.ad p.bd p.cd) * (vec174 p.xe p.ye p.ae p.be p.ce))

def vec175 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z2 then (bif z1 then 5449 else (bif z3 then 0 else (-296))) else (bif z0 then (bif z3 then (-5449) else 85) else (bif z1 then (-85) else (bif z3 then 296 else 0)))) else (bif z2 then (bif z1 then 1639 else (bif z3 then 0 else 4051)) else (bif z0 then (bif z3 then (-1639) else (-1058)) else (bif z1 then 1058 else (bif z3 then (-4051) else 0)))))

def term175 (p : Bits) : ℤ :=
  618191240269359744 * ((vec175 p.xd p.yd p.ad p.bd p.cd) * (vec175 p.xe p.ye p.ae p.be p.ce))

def vec176 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then 6352 else (-1190)) else (bif z2 then 2465 else (bif z4 then 4171 else 3964))) else (bif z1 then (bif z2 then 676 else (bif z4 then 788 else (-216))) else (bif z0 then (bif z4 then 37 else (-1637)) else (bif z2 then 501 else (bif z4 then 2956 else (-2498))))))

def term176 (p : Bits) : ℤ :=
  2738864540579602944 * ((vec176 p.xd p.yd p.ad p.bd p.cd) * (vec176 p.xe p.ye p.ae p.be p.ce))

def vec177 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-3572) else (-1887)) else (bif z1 then (-5220) else (bif z3 then (-2329) else (-4921)))) else (bif z0 then (bif z3 then (-285) else (-1472)) else (bif z1 then (bif z2 then 774 else 3329) else (bif z2 then (-872) else (bif z3 then 2392 else 2525)))))

def term177 (p : Bits) : ℤ :=
  1079682901341314816 * ((vec177 p.xd p.yd p.ad p.bd p.cd) * (vec177 p.xe p.ye p.ae p.be p.ce))

def vec178 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z1 then (bif z2 then 748 else (-544)) else (bif z0 then 783 else (bif z2 then 8534 else (-4580)))) else (bif z1 then (bif z2 then 488 else 1053) else (bif z0 then (-48) else (bif z2 then (-671) else 351)))) else (bif z4 then (bif z1 then (bif z2 then 488 else 1053) else (bif z0 then (-48) else (bif z2 then (-671) else 351))) else (bif z1 then (bif z2 then 24 else (-254)) else (bif z0 then 683 else (bif z2 then (-342) else (-482))))))

def term178 (p : Bits) : ℤ :=
  25827622028656091136 * ((vec178 p.xd p.yd p.ad p.bd p.cd) * (vec178 p.xe p.ye p.ae p.be p.ce))

def vec179 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 1412 else (bif z4 then 1432 else (-314))) else (bif z0 then (bif z4 then 2726 else 4518) else (bif z2 then (-51) else (bif z4 then 4552 else 4734)))) else (bif z1 then (bif z2 then 652 else (bif z4 then (-393) else 1074)) else (bif z0 then (bif z4 then 2444 else (-2990)) else (bif z2 then 440 else (bif z4 then 1919 else (-2089))))))

def term179 (p : Bits) : ℤ :=
  105421150630690799616 * ((vec179 p.xd p.yd p.ad p.bd p.cd) * (vec179 p.xe p.ye p.ae p.be p.ce))

def vec180 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-3453) else (bif z4 then 3453 else 0)) else (bif z3 then 2258 else (bif z4 then (-2258) else 0))) else (bif z0 then (bif z3 then (-4212) else (bif z4 then 4212 else 0)) else (bif z2 then (bif z3 then (-2869) else (bif z4 then 2869 else 0)) else (bif z3 then (-2647) else (bif z4 then 2647 else 0)))))

def term180 (p : Bits) : ℤ :=
  2631803109179507712 * ((vec180 p.xd p.yd p.ad p.bd p.cd) * (vec180 p.xe p.ye p.ae p.be p.ce))

def vec181 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-681) else 870) else (bif z3 then (-1865) else (bif z4 then 6841 else (-341)))) else (bif z0 then (bif z3 then (-197) else (bif z4 then 5300 else (-913))) else (bif z2 then (bif z3 then 697 else (-1741)) else (bif z3 then (-78) else (bif z4 then 2936 else (-2699))))))

def term181 (p : Bits) : ℤ :=
  24231098651789418496 * ((vec181 p.xd p.yd p.ad p.bd p.cd) * (vec181 p.xe p.ye p.ae p.be p.ce))

def vec182 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z4 then (bif z0 then 988 else (bif z1 then 988 else (-6768))) else (bif z0 then 1513 else (bif z1 then 1513 else 3309))) else (bif z4 then (bif z0 then 1513 else (bif z1 then 1513 else 3309)) else (bif z0 then 659 else (bif z1 then 659 else (-837))))) else (bif z3 then (bif z4 then (bif z0 then 1513 else (bif z1 then 1513 else 3309)) else (bif z0 then 659 else (bif z1 then 659 else (-837)))) else (bif z4 then (bif z0 then 659 else (bif z1 then 659 else (-837))) else (bif z0 then 267 else (bif z1 then 267 else (-896))))))

def term182 (p : Bits) : ℤ :=
  27935379653075931136 * ((vec182 p.xd p.yd p.ad p.bd p.cd) * (vec182 p.xe p.ye p.ae p.be p.ce))

def vec183 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-3367) else (bif z1 then (-3367) else (-2148))) else (bif z0 then 486 else (bif z1 then 486 else (-2675)))) else (bif z0 then (bif z3 then 486 else (bif z4 then (-2509) else 2916)) else (bif z1 then (bif z3 then 486 else (bif z4 then (-2509) else 2916)) else (bif z3 then (-2675) else (bif z4 then (-4868) else 2039)))))

def term183 (p : Bits) : ℤ :=
  17655282580628727808 * ((vec183 p.xd p.yd p.ad p.bd p.cd) * (vec183 p.xe p.ye p.ae p.be p.ce))

def vec184 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-883) else (bif z4 then 0 else (-2667))) else (bif z1 then (bif z3 then 0 else (bif z4 then 883 else 2667)) else (bif z3 then (-2667) else (bif z4 then 2667 else 0)))) else (bif z6 then (bif z0 then (bif z4 then 729 else 1850) else (bif z1 then (bif z3 then (-729) else (-1850)) else (bif z3 then (-2093) else (bif z4 then 2093 else 0)))) else (bif z0 then (bif z3 then 1993 else (bif z4 then (-1292) else (-709))) else (bif z1 then (bif z3 then 1292 else (bif z4 then (-1993) else 709)) else (bif z3 then 99 else (bif z4 then (-99) else 0)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-729) else (-2093)) else (bif z1 then (bif z3 then 729 else 2093) else (bif z3 then 1850 else (bif z4 then (-1850) else 0)))) else (bif z0 then (bif z3 then 1993 else (bif z4 then 1292 else 99)) else (bif z1 then (bif z3 then (-1292) else (bif z4 then (-1993) else (-99))) else (bif z3 then (-709) else (bif z4 then 709 else 0))))) else (bif z6 then (bif z0 then (bif z4 then 0 else (-1452)) else (bif z1 then (bif z3 then 0 else 1452) else (bif z3 then (-1452) else (bif z4 then 1452 else 0)))) else (bif z0 then (bif z3 then 354 else (bif z4 then 0 else 915)) else (bif z1 then (bif z3 then 0 else (bif z4 then (-354) else (-915))) else (bif z3 then 915 else (bif z4 then (-915) else 0)))))))

def term184 (p : Bits) : ℤ :=
  1510414712111383296 * ((vec184 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec184 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec185 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-2579) else (-4545)) else (bif z0 then 7985 else (bif z2 then 491 else (-2946))))

def term185 (p : Bits) : ℤ :=
  1159740962742232576 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec185 p.xd p.yd p.ad) * (vec185 p.xe p.ye p.ae))))

def vec186 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 4801 else 4895) else (bif z0 then 3293 else (bif z2 then (-5323) else (-3716))))

def term186 (p : Bits) : ℤ :=
  1138096552993246976 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec186 p.xd p.yd p.ad) * (vec186 p.xe p.ye p.ae))))

def vec187 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 6119 else (bif z1 then 5578 else 4440)) else (bif z0 then (-836) else (bif z1 then 1590 else (-2915))))

def term187 (p : Bits) : ℤ :=
  1657936542578804736 * (((smallRest false (p.yb) (p.yc) p.bc) * ((vec187 p.xd p.yd p.ad) * (vec187 p.xe p.ye p.ae))))

def vec188 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-5601) else (bif z1 then (-5657) else (-5122))) else (bif z0 then (-1007) else (bif z1 then (-333) else 3045)))

def term188 (p : Bits) : ℤ :=
  42919493825063392 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec188 p.xd p.yd p.ad) * (vec188 p.xe p.ye p.ae))))

def vec189 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 4838 else 3004) else (bif z1 then (bif z2 then 4838 else 3004) else (bif z2 then (-2041) else (bif z3 then (-2041) else (-5179)))))

def term189 (p : Bits) : ℤ :=
  844919367945789696 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec189 p.xd p.yd p.ad p.bd) * (vec189 p.xe p.ye p.ae p.be))))

def vec190 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-4499) else 1431) else (bif z0 then 1201 else (bif z2 then (-2525) else 4795))) else (bif z1 then (bif z2 then (-909) else 1738) else (bif z0 then (-6154) else (bif z2 then (-6) else 2276))))

def term190 (p : Bits) : ℤ :=
  18316504193118824 * (((cover2 (p.xb) p.xc p.bc) * ((vec190 p.xd p.yd p.ad p.bd) * (vec190 p.xe p.ye p.ae p.be))))

def vec191 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 1392 else (-848)) else (bif z0 then (-3591) else (bif z2 then 6861 else (-496)))) else (bif z1 then (bif z2 then 2347 else 1040) else (bif z0 then (-4713) else (bif z2 then 2603 else 1246))))

def term191 (p : Bits) : ℤ :=
  762402134574358016 * (((cover2 (p.xb) p.xc p.bc) * ((vec191 p.xd p.yd p.ad p.bd) * (vec191 p.xe p.ye p.ae p.be))))

def vec192 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 5249 else 2472) else (bif z0 then 70 else (bif z2 then 2735 else 5830))) else (bif z1 then (bif z2 then (-4267) else (-2479)) else (bif z0 then (-306) else (bif z2 then (-624) else 167))))

def term192 (p : Bits) : ℤ :=
  149696144564922240 * (((cover2 (p.ab) p.ac p.bc) * ((vec192 p.xd p.yd p.ad p.bd) * (vec192 p.xe p.ye p.ae p.be))))

def vec193 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-2803) else (-2705)) else (bif z0 then 422 else (bif z2 then (-2111) else (-6261)))) else (bif z1 then (bif z2 then (-1912) else (-1731)) else (bif z0 then (-1459) else (bif z2 then (-4327) else 3671))))

def term193 (p : Bits) : ℤ :=
  4258227371504835584 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec193 p.xd p.yd p.ad p.bd) * (vec193 p.xe p.ye p.ae p.be))))

def vec194 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 3575 else 5031) else (bif z0 then (-4107) else (bif z2 then (-3133) else (-1060)))) else (bif z1 then (bif z2 then (-3341) else (-1330)) else (bif z0 then 4030 else (bif z2 then (-2218) else (-80)))))

def term194 (p : Bits) : ℤ :=
  3277862294314317824 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec194 p.xd p.yd p.ad p.bd) * (vec194 p.xe p.ye p.ae p.be))))

def vec195 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 5896 else (bif z3 then 202 else 3585)) else (bif z0 then (bif z3 then (-2323) else 1173) else (bif z2 then 886 else (bif z3 then (-6421) else (-1885)))))

def term195 (p : Bits) : ℤ :=
  1518083600015660544 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec195 p.xd p.yd p.ad p.bd) * (vec195 p.xe p.ye p.ae p.be))))

def vec196 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 58 else (bif z3 then 6755 else (-352))) else (bif z0 then (bif z3 then 4135 else 2759) else (bif z2 then (-3728) else (bif z3 then 2517 else (-3049)))))

def term196 (p : Bits) : ℤ :=
  553218393784829952 * (((cover1 p.yc) * ((vec196 p.xd p.yd p.ad p.bd) * (vec196 p.xe p.ye p.ae p.be))))

def vec197 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-3802) else (bif z3 then (-4688) else (-728))) else (bif z0 then (bif z3 then 3265 else (-3739)) else (bif z2 then (-1361) else (bif z3 then 5108 else 3235))))

def term197 (p : Bits) : ℤ :=
  2303387834645937 * (((cover2 (p.ya) p.yc p.ac) * ((vec197 p.xd p.yd p.ad p.bd) * (vec197 p.xe p.ye p.ae p.be))))

def vec198 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-391) else (bif z3 then (-1290) else 660)) else (bif z0 then (bif z3 then (-231) else 4262) else (bif z2 then 4214 else (bif z3 then (-7478) else (-2421)))))

def term198 (p : Bits) : ℤ :=
  546439336148596544 * (((cover2 (p.yb) p.yc p.bc) * ((vec198 p.xd p.yd p.ad p.bd) * (vec198 p.xe p.ye p.ae p.be))))

def vec199 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 1526 else (bif z3 then 5070 else 2947)) else (bif z0 then (bif z3 then 59 else (-3198)) else (bif z2 then (-5956) else (bif z3 then 4104 else 851))))

def term199 (p : Bits) : ℤ :=
  533551486478076992 * (((cover2 (p.xb) p.xc p.bc) * ((vec199 p.xd p.yd p.ad p.bd) * (vec199 p.xe p.ye p.ae p.be))))

def vec200 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-659) else (bif z1 then (-2953) else (-7862))) else (bif z0 then (-1657) else (bif z1 then 1701 else 1740))) else (bif z3 then (bif z0 then 211 else (bif z1 then (-3859) else (-1961))) else (bif z0 then (-283) else (bif z1 then 1021 else 682))))

def term200 (p : Bits) : ℤ :=
  3147920830673160704 * (((cover2 (p.ya) p.yc p.ac) * ((vec200 p.xd p.yd p.ad p.bd) * (vec200 p.xe p.ye p.ae p.be))))

def vec201 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-1908) else (bif z1 then (-1908) else (-6137))) else (bif z0 then 1010 else (bif z1 then 1010 else (-4273)))) else (bif z3 then (bif z0 then 1010 else (bif z1 then 1010 else (-4273))) else (bif z0 then 2653 else (bif z1 then 2653 else (-620)))))

def term201 (p : Bits) : ℤ :=
  409403653704472000 * (((cover2 (p.ab) p.ac p.bc) * ((vec201 p.xd p.yd p.ad p.bd) * (vec201 p.xe p.ye p.ae p.be))))

def vec202 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-2164) else (bif z1 then 3871 else 686)) else (bif z0 then (-2249) else (bif z1 then 3062 else 3933))) else (bif z3 then (bif z0 then (-2249) else (bif z1 then 3062 else 3933)) else (bif z0 then (-3198) else (bif z1 then 3111 else (-365)))))

def term202 (p : Bits) : ℤ :=
  11286470362774296576 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec202 p.xd p.yd p.ad p.bd) * (vec202 p.xe p.ye p.ae p.be))))

def vec203 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z1 then (-2342) else (bif z4 then (-2192) else 2516)) else (bif z1 then 1727 else (bif z4 then (-5611) else 1482))) else (bif z3 then (bif z1 then 1727 else (bif z4 then (-5611) else 1482)) else (bif z0 then (bif z4 then (-396) else 6) else (bif z1 then (-928) else (bif z4 then 2998 else 236)))))

def term203 (p : Bits) : ℤ :=
  20701077122003756 * ((vec203 p.xd p.yd p.ad p.bd p.cd) * (vec203 p.xe p.ye p.ae p.be p.ce))

def vec204 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 3519 else (-2253)) else (bif z2 then (-3765) else (bif z4 then (-559) else 3072))) else (bif z0 then (bif z4 then 1218 else (-447)) else (bif z1 then (bif z2 then (-102) else 269) else (bif z2 then 5455 else (bif z4 then 3422 else (-3922))))))

def term204 (p : Bits) : ℤ :=
  1925861274572427776 * ((vec204 p.xd p.yd p.ad p.bd p.cd) * (vec204 p.xe p.ye p.ae p.be p.ce))

def vec205 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z3 then (bif z2 then 119 else (bif z4 then 105 else 2559)) else (bif z2 then 2458 else (bif z4 then (-1027) else (-2845)))) else (bif z3 then (bif z2 then 7945 else (bif z4 then (-2234) else (-1522))) else (bif z0 then (bif z4 then (-1450) else 168) else (bif z2 then (-570) else (bif z4 then (-2151) else 844)))))

def term205 (p : Bits) : ℤ :=
  1377807268496791040 * ((vec205 p.xd p.yd p.ad p.bd p.cd) * (vec205 p.xe p.ye p.ae p.be p.ce))

def vec206 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z2 then (bif z1 then (-131) else (bif z3 then (-5249) else 2704)) else (bif z0 then (bif z3 then (-131) else (-2246)) else (bif z1 then (-2246) else (bif z3 then 2704 else (-4461))))) else (bif z2 then (bif z1 then 1394 else (bif z3 then 2412 else 2948)) else (bif z0 then (bif z3 then 1394 else (-328)) else (bif z1 then (-328) else (bif z3 then 2948 else (-710))))))

def term206 (p : Bits) : ℤ :=
  9659166536619601920 * ((vec206 p.xd p.yd p.ad p.bd p.cd) * (vec206 p.xe p.ye p.ae p.be p.ce))

def vec207 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then 2535 else (-912)) else (bif z2 then (-6655) else (bif z4 then 5953 else 1269))) else (bif z1 then (bif z2 then 714 else (bif z4 then 1323 else 483)) else (bif z0 then (bif z4 then (-924) else 947) else (bif z2 then 1320 else (bif z4 then 1769 else (-1511))))))

def term207 (p : Bits) : ℤ :=
  7067271040240220160 * ((vec207 p.xd p.yd p.ad p.bd p.cd) * (vec207 p.xe p.ye p.ae p.be p.ce))

def vec208 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then (-1472) else (-634)) else (bif z2 then (-4168) else (bif z4 then (-580) else (-3596)))) else (bif z1 then (bif z2 then (-315) else (bif z4 then (-4956) else 1790)) else (bif z0 then (bif z4 then (-2360) else 1551) else (bif z2 then (-1305) else (bif z4 then (-4138) else 3482)))))

def term208 (p : Bits) : ℤ :=
  2320414138330994688 * ((vec208 p.xd p.yd p.ad p.bd p.cd) * (vec208 p.xe p.ye p.ae p.be p.ce))

def vec209 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-511) else (-4795)) else (bif z1 then (bif z2 then 511 else 4795) else (bif z2 then 4846 else (bif z3 then (-4846) else 0)))) else (bif z0 then (bif z3 then (-769) else 1252) else (bif z1 then (bif z2 then 769 else (-1252)) else (bif z2 then 1048 else (bif z3 then (-1048) else 0)))))

def term209 (p : Bits) : ℤ :=
  2039829453634735872 * ((vec209 p.xd p.yd p.ad p.bd p.cd) * (vec209 p.xe p.ye p.ae p.be p.ce))

def vec210 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 4437 else 1186) else (bif z1 then 1741 else (bif z3 then (-1515) else 6178))) else (bif z0 then (bif z3 then (-3988) else 422) else (bif z1 then (bif z2 then (-1505) else 274) else (bif z2 then (-1790) else (bif z3 then (-3482) else 1288)))))

def term210 (p : Bits) : ℤ :=
  10220628927536709632 * ((vec210 p.xd p.yd p.ad p.bd p.cd) * (vec210 p.xe p.ye p.ae p.be p.ce))

def vec211 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z1 then (bif z2 then (-3942) else (-2336)) else (bif z0 then 1425 else (bif z2 then (-7531) else 3474))) else (bif z1 then (bif z2 then 497 else (-106)) else (bif z0 then (-1280) else (bif z2 then 1112 else (-546))))) else (bif z4 then (bif z1 then (bif z2 then 497 else (-106)) else (bif z0 then (-1280) else (bif z2 then 1112 else (-546)))) else (bif z1 then (bif z2 then (-731) else (-521)) else (bif z0 then 321 else (bif z2 then 165 else 618)))))

def term211 (p : Bits) : ℤ :=
  33736972259956998144 * ((vec211 p.xd p.yd p.ad p.bd p.cd) * (vec211 p.xe p.ye p.ae p.be p.ce))

def vec212 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 630 else (bif z4 then (-2952) else 58)) else (bif z0 then (bif z4 then (-2391) else (-3543)) else (bif z2 then 948 else (bif z4 then (-5689) else (-4273))))) else (bif z1 then (bif z2 then (-289) else (bif z4 then (-909) else 766)) else (bif z0 then (bif z4 then 1249 else 3019) else (bif z2 then (-2128) else (bif z4 then (-1727) else 1192)))))

def term212 (p : Bits) : ℤ :=
  14384769293771081728 * ((vec212 p.xd p.yd p.ad p.bd p.cd) * (vec212 p.xe p.ye p.ae p.be p.ce))

def vec213 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 2521 else (bif z4 then 2521 else (-2276))) else (bif z3 then (-3817) else (bif z4 then (-3817) else (-1170)))) else (bif z0 then (bif z3 then (-1329) else (bif z4 then (-1329) else 199)) else (bif z2 then (bif z3 then (-3828) else (bif z4 then (-3828) else 3736)) else (bif z3 then 1493 else (bif z4 then 1493 else 552)))))

def term213 (p : Bits) : ℤ :=
  937606526177840384 * ((vec213 p.xd p.yd p.ad p.bd p.cd) * (vec213 p.xe p.ye p.ae p.be p.ce))

def vec214 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-1437) else 496) else (bif z3 then (-349) else (bif z4 then (-1923) else 1712))) else (bif z0 then (bif z3 then (-3049) else (bif z4 then (-1988) else 3862)) else (bif z2 then (bif z3 then 3065 else 160) else (bif z3 then (-3038) else (bif z4 then (-6376) else 1866)))))

def term214 (p : Bits) : ℤ :=
  58664739924571160576 * ((vec214 p.xd p.yd p.ad p.bd p.cd) * (vec214 p.xe p.ye p.ae p.be p.ce))

def vec215 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z0 then (-5354) else (bif z1 then 3895 else 216)) else (bif z0 then 392 else (bif z1 then (-1252) else (-776)))) else (bif z1 then (bif z2 then 4238 else (bif z4 then (-1252) else 2632)) else (bif z0 then (bif z4 then 392 else (-4128)) else (bif z2 then 3058 else (bif z4 then (-776) else (-450))))))

def term215 (p : Bits) : ℤ :=
  10588736524050270208 * ((vec215 p.xd p.yd p.ad p.bd p.cd) * (vec215 p.xe p.ye p.ae p.be p.ce))

def vec216 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-1303) else 280) else (bif z3 then (-374) else (bif z5 then (-2224) else 335))) else (bif z4 then (bif z0 then (bif z5 then (-1303) else (-374)) else (bif z2 then (-2224) else (bif z5 then 280 else 335))) else (bif z0 then (bif z5 then (-3217) else 1577) else (bif z2 then (bif z3 then (-3217) else 857) else (bif z3 then 1577 else (bif z5 then 857 else (-1216))))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then 2660 else (-1390)) else (bif z3 then (-942) else (bif z5 then 1855 else (-670)))) else (bif z4 then (bif z5 then (-1390) else (-802)) else (bif z3 then 2166 else (bif z5 then (-785) else 18)))) else (bif z4 then (bif z5 then (bif z0 then (-942) else (bif z2 then 1855 else (-670))) else (bif z0 then 2166 else (bif z2 then (-785) else 18))) else (bif z0 then (bif z3 then (-1622) else (bif z5 then 1370 else 551)) else (bif z2 then (bif z3 then 1370 else (bif z5 then (-3826) else 1347)) else (bif z3 then 551 else (bif z5 then 1347 else (-638))))))))

def term216 (p : Bits) : ℤ :=
  680367856485243648 * ((vec216 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec216 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec217 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then 2077 else 696) else (bif z3 then (-397) else (bif z5 then (-2944) else 1177))) else (bif z4 then (bif z0 then (bif z5 then 2077 else (-397)) else (bif z2 then (-2944) else (bif z5 then 696 else 1177))) else (bif z0 then (bif z5 then 2037 else (-924)) else (bif z2 then (bif z3 then 2037 else (-700)) else (bif z3 then (-924) else (bif z5 then (-700) else 1202)))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then (-1824) else (-722)) else (bif z3 then 2707 else (bif z5 then 1565 else (-62)))) else (bif z4 then (bif z5 then (-722) else (-222)) else (bif z3 then 106 else (bif z5 then 3184 else (-426))))) else (bif z4 then (bif z5 then (bif z0 then 2707 else (bif z2 then 1565 else (-62))) else (bif z0 then 106 else (bif z2 then 3184 else (-426)))) else (bif z0 then (bif z3 then (-1860) else (bif z5 then 719 else (-579))) else (bif z2 then (bif z3 then 719 else (bif z5 then (-2097) else 1284)) else (bif z3 then (-579) else (bif z5 then 1284 else (-207))))))))

def term217 (p : Bits) : ℤ :=
  881969059787482240 * ((vec217 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec217 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec218 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 1285 else (bif z4 then 1701 else (-751))) else (bif z1 then (bif z3 then 1701 else (bif z4 then 1285 else (-751))) else (bif z3 then (-751) else (bif z4 then (-751) else (-1608))))) else (bif z6 then (bif z0 then (bif z4 then (-2417) else 1520) else (bif z1 then (bif z3 then (-2417) else 1520) else (bif z3 then (-1079) else (bif z4 then (-1079) else 800)))) else (bif z0 then (bif z3 then (-992) else (bif z4 then 1673 else (-300))) else (bif z1 then (bif z3 then 1673 else (bif z4 then (-992) else (-300))) else (bif z3 then 1024 else (bif z4 then 1024 else 1310)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-2417) else (-1079)) else (bif z1 then (bif z3 then (-2417) else (-1079)) else (bif z3 then 1520 else (bif z4 then 1520 else 800)))) else (bif z0 then (bif z3 then (-992) else (bif z4 then 1673 else 1024)) else (bif z1 then (bif z3 then 1673 else (bif z4 then (-992) else 1024)) else (bif z3 then (-300) else (bif z4 then (-300) else 1310))))) else (bif z6 then (bif z0 then (bif z4 then (-942) else 1374) else (bif z1 then (bif z3 then (-942) else 1374) else (bif z3 then 1374 else (bif z4 then 1374 else (-1226))))) else (bif z0 then (bif z3 then (-40) else (bif z4 then 424 else (-1634))) else (bif z1 then (bif z3 then 424 else (bif z4 then (-40) else (-1634))) else (bif z3 then (-1634) else (bif z4 then (-1634) else 1594)))))))

def term218 (p : Bits) : ℤ :=
  31147589569479692 * ((vec218 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec218 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec219 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-99) else (bif z4 then 3612 else (-672))) else (bif z1 then (bif z3 then 3612 else (bif z4 then (-99) else (-672))) else (bif z3 then (-672) else (bif z4 then (-672) else 3188)))) else (bif z6 then (bif z0 then (bif z4 then (-225) else (-358)) else (bif z1 then (bif z3 then (-225) else (-358)) else (bif z3 then 2134 else (bif z4 then 2134 else (-2141))))) else (bif z0 then (bif z3 then 319 else (bif z4 then 76 else (-840))) else (bif z1 then (bif z3 then 76 else (bif z4 then 319 else (-840))) else (bif z3 then 1334 else (bif z4 then 1334 else (-892))))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-225) else 2134) else (bif z1 then (bif z3 then (-225) else 2134) else (bif z3 then (-358) else (bif z4 then (-358) else (-2141))))) else (bif z0 then (bif z3 then 319 else (bif z4 then 76 else 1334)) else (bif z1 then (bif z3 then 76 else (bif z4 then 319 else 1334)) else (bif z3 then (-840) else (bif z4 then (-840) else (-892)))))) else (bif z6 then (bif z0 then (bif z4 then 716 else 1067) else (bif z1 then (bif z3 then 716 else 1067) else (bif z3 then 1067 else (bif z4 then 1067 else 3221)))) else (bif z0 then (bif z3 then (-1686) else (bif z4 then 177 else (-19))) else (bif z1 then (bif z3 then 177 else (bif z4 then (-1686) else (-19))) else (bif z3 then (-19) else (bif z4 then (-19) else (-402))))))))

def term219 (p : Bits) : ℤ :=
  5666087648349911040 * ((vec219 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec219 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec220 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 3091 else (-711)) else (bif z0 then (-6140) else (bif z2 then 7099 else 1360)))

def term220 (p : Bits) : ℤ :=
  1133085881555733120 * (((edgeMax (p.xa) p.xc p.yc p.xc p.ac) * ((vec220 p.xd p.yd p.ad) * (vec220 p.xe p.ye p.ae))))

def vec221 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 1404 else 7840) else (bif z0 then (-1485) else (bif z2 then (-5396) else (-2289))))

def term221 (p : Bits) : ℤ :=
  9915065569917046 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec221 p.xd p.yd p.ad) * (vec221 p.xe p.ye p.ae))))

def vec222 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 2873 else (-3070)) else (bif z0 then (-5001) else (bif z2 then (-4814) else 5843)))

def term222 (p : Bits) : ℤ :=
  7129717405215986 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec222 p.xd p.yd p.ad) * (vec222 p.xe p.ye p.ae))))

def vec223 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 1266 else (bif z1 then 1266 else 8114)) else (bif z0 then (-3792) else (bif z1 then (-3792) else 1484)))

def term223 (p : Bits) : ℤ :=
  422925722492567168 * (((smallRest false (p.ab) (p.ac) p.bc) * ((vec223 p.xd p.yd p.ad) * (vec223 p.xe p.ye p.ae))))

def vec224 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 4720 else (bif z1 then (-4720) else 0)) else (bif z0 then (-5265) else (bif z1 then 5265 else 0)))

def term224 (p : Bits) : ℤ :=
  215077590372186336 * (((smallRest false (p.ab) (p.ac) p.bc) * ((vec224 p.xd p.yd p.ad) * (vec224 p.xe p.ye p.ae))))

def vec225 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-5470) else (bif z1 then 3879 else (-4654))) else (bif z0 then 5638 else (bif z1 then (-790) else (-980))))

def term225 (p : Bits) : ℤ :=
  6342185857643614208 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec225 p.xd p.yd p.ad) * (vec225 p.xe p.ye p.ae))))

def vec226 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-2643) else (bif z3 then 7325 else 1816)) else (bif z0 then (bif z3 then 2220 else (-615)) else (bif z1 then (-4181) else (bif z3 then 3637 else 186))))

def term226 (p : Bits) : ℤ :=
  552882382533968832 * (((edgeMax (p.yb) p.xc p.yc p.yc p.bc) * ((vec226 p.xd p.yd p.ad p.bd) * (vec226 p.xe p.ye p.ae p.be))))

def vec227 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-1056) else (bif z3 then 7951 else 1646)) else (bif z0 then (bif z3 then 1458 else 135) else (bif z1 then (-2170) else (bif z3 then 4742 else (-1903)))))

def term227 (p : Bits) : ℤ :=
  65669827473541904 * (((cover2 (p.ya) p.yc p.ac) * ((vec227 p.xd p.yd p.ad p.bd) * (vec227 p.xe p.ye p.ae p.be))))

def vec228 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-2638) else (-1765)) else (bif z0 then (-3612) else (bif z2 then 2308 else 3478))) else (bif z1 then (bif z2 then (-4677) else (-4126)) else (bif z0 then (-2128) else (bif z2 then 2137 else 3385))))

def term228 (p : Bits) : ℤ :=
  61284625368609480 * (((cover2 (p.xb) p.xc p.bc) * ((vec228 p.xd p.yd p.ad p.bd) * (vec228 p.xe p.ye p.ae p.be))))

def vec229 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 4297 else (-176)) else (bif z0 then 4541 else (bif z2 then (-1250) else 7092))) else (bif z1 then (bif z2 then (-563) else 1631) else (bif z0 then (-48) else (bif z2 then (-1241) else (-2122)))))

def term229 (p : Bits) : ℤ :=
  7900373371315129344 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec229 p.xd p.yd p.ad p.bd) * (vec229 p.xe p.ye p.ae p.be))))

def vec230 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 1285 else (bif z3 then (-2528) else 2524)) else (bif z0 then (bif z3 then (-5119) else 2416) else (bif z2 then 1897 else (bif z3 then (-7068) else 4))))

def term230 (p : Bits) : ℤ :=
  75830452716013344 * (((cover2 (p.ya) p.yc p.ac) * ((vec230 p.xd p.yd p.ad p.bd) * (vec230 p.xe p.ye p.ae p.be))))

def vec231 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-1738) else (bif z3 then 2622 else (-6568))) else (bif z0 then (bif z3 then (-5690) else 1632) else (bif z2 then (-373) else (bif z3 then 2915 else 1813))))

def term231 (p : Bits) : ℤ :=
  44521382015740864 * (((cover2 (p.xb) p.xc p.bc) * ((vec231 p.xd p.yd p.ad p.bd) * (vec231 p.xe p.ye p.ae p.be))))

def vec232 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 1505 else (bif z1 then (-5918) else (-6821))) else (bif z0 then (-1326) else (bif z1 then 914 else 466))) else (bif z3 then (bif z0 then (-1353) else (bif z1 then (-1720) else (-2030))) else (bif z0 then 1934 else (bif z1 then (-552) else 651))))

def term232 (p : Bits) : ℤ :=
  158852805719558592 * (((cover2 (p.ya) p.yc p.ac) * ((vec232 p.xd p.yd p.ad p.bd) * (vec232 p.xe p.ye p.ae p.be))))

def vec233 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-2526) else (bif z1 then (-4734) else 1204)) else (bif z0 then (-2942) else (bif z1 then (-3188) else (-2255)))) else (bif z3 then (bif z0 then (-2942) else (bif z1 then (-3188) else (-2255))) else (bif z0 then (-3672) else (bif z1 then (-697) else 2825))))

def term233 (p : Bits) : ℤ :=
  16783142196052271104 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec233 p.xd p.yd p.ad p.bd) * (vec233 p.xe p.ye p.ae p.be))))

def vec234 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-1194) else (bif z3 then 5141 else 4411)) else (bif z1 then (bif z2 then (-1260) else (bif z3 then 6109 else (-1650))) else (bif z2 then 1576 else (bif z3 then (-1539) else (-2491)))))

def term234 (p : Bits) : ℤ :=
  1378603692106555392 * (((cover2 (p.ya) p.yc p.ac) * ((vec234 p.xd p.yd p.ad p.bd) * (vec234 p.xe p.ye p.ae p.be))))

def vec235 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z1 then (-1054) else (bif z4 then 1849 else (-2827))) else (bif z1 then (-888) else (bif z4 then 3376 else (-3495)))) else (bif z3 then (bif z1 then (-888) else (bif z4 then 3376 else (-3495))) else (bif z0 then (bif z4 then (-719) else 2279) else (bif z1 then 179 else (bif z4 then (-5643) else 1049)))))

def term235 (p : Bits) : ℤ :=
  3373757194723392000 * ((vec235 p.xd p.yd p.ad p.bd p.cd) * (vec235 p.xe p.ye p.ae p.be p.ce))

def vec236 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 645 else (-2366)) else (bif z2 then (-5334) else (bif z4 then (-3485) else 3953))) else (bif z0 then (bif z4 then (-1174) else (-140)) else (bif z1 then (bif z2 then (-963) else 2125) else (bif z2 then 3454 else (bif z4 then 3911 else (-1924))))))

def term236 (p : Bits) : ℤ :=
  2127128773200802560 * ((vec236 p.xd p.yd p.ad p.bd p.cd) * (vec236 p.xe p.ye p.ae p.be p.ce))

def vec237 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-1916) else 5358) else (bif z3 then 5358 else (-3041))) else (bif z0 then (bif z4 then (-351) else (-26)) else (bif z2 then (bif z3 then 3428 else (-2568)) else (bif z3 then (-2568) else (bif z4 then (-1016) else 1892)))))

def term237 (p : Bits) : ℤ :=
  1562742872902182144 * ((vec237 p.xd p.yd p.ad p.bd p.cd) * (vec237 p.xe p.ye p.ae p.be p.ce))

def vec238 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z3 then (bif z2 then (-193) else (bif z4 then (-3419) else 2633)) else (bif z2 then 2890 else (bif z4 then (-328) else (-1484)))) else (bif z3 then (bif z2 then 2791 else (bif z4 then (-4007) else (-3893))) else (bif z0 then (bif z4 then (-874) else 2283) else (bif z2 then (-869) else (bif z4 then (-4862) else 1141)))))

def term238 (p : Bits) : ℤ :=
  18176743669504653312 * ((vec238 p.xd p.yd p.ad p.bd p.cd) * (vec238 p.xe p.ye p.ae p.be p.ce))

def vec239 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z2 then (bif z1 then 2062 else (bif z3 then 6354 else 2575)) else (bif z0 then (bif z3 then 2062 else 1523) else (bif z1 then 1523 else (bif z3 then 2575 else 4765)))) else (bif z2 then (bif z1 then (-1749) else (bif z3 then (-582) else (-1248))) else (bif z0 then (bif z3 then (-1749) else (-684)) else (bif z1 then (-684) else (bif z3 then (-1248) else (-45))))))

def term239 (p : Bits) : ℤ :=
  10552682361451939840 * ((vec239 p.xd p.yd p.ad p.bd p.cd) * (vec239 p.xe p.ye p.ae p.be p.ce))

def vec240 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then 4144 else 1300) else (bif z2 then (-3518) else (bif z4 then 5344 else 3448))) else (bif z1 then (bif z2 then 2830 else (bif z4 then 829 else 743)) else (bif z0 then (bif z4 then 1838 else (-316)) else (bif z2 then 1475 else (bif z4 then 986 else (-3529))))))

def term240 (p : Bits) : ℤ :=
  9726819579556190208 * ((vec240 p.xd p.yd p.ad p.bd p.cd) * (vec240 p.xe p.ye p.ae p.be p.ce))

def vec241 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then (-2166) else 107) else (bif z2 then (-2135) else (bif z4 then 5649 else (-2715)))) else (bif z1 then (bif z2 then 250 else (bif z4 then (-4674) else (-246))) else (bif z0 then (bif z4 then (-2411) else 208) else (bif z2 then 1180 else (bif z4 then (-3853) else 2719)))))

def term241 (p : Bits) : ℤ :=
  11756483843537704960 * ((vec241 p.xd p.yd p.ad p.bd p.cd) * (vec241 p.xe p.ye p.ae p.be p.ce))

def vec242 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z0 then (bif z3 then (-1138) else (bif z4 then 4218 else (-124))) else (bif z1 then (bif z2 then (-1138) else (bif z4 then 4218 else (-124))) else (bif z2 then (bif z3 then (-1112) else (-3460)) else (bif z3 then (-3460) else (bif z4 then 5981 else (-919))))))

def term242 (p : Bits) : ℤ :=
  54339636711466852352 * ((vec242 p.xd p.yd p.ad p.bd p.cd) * (vec242 p.xe p.ye p.ae p.be p.ce))

def vec243 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-2384) else (-3696)) else (bif z1 then (bif z2 then 2384 else 3696) else (bif z2 then 4940 else (bif z3 then (-4940) else 0)))) else (bif z0 then (bif z3 then (-149) else 1904) else (bif z1 then (bif z2 then 149 else (-1904)) else (bif z2 then 1617 else (bif z3 then (-1617) else 0)))))

def term243 (p : Bits) : ℤ :=
  3588506335162579968 * ((vec243 p.xd p.yd p.ad p.bd p.cd) * (vec243 p.xe p.ye p.ae p.be p.ce))

def vec244 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-475) else 1757) else (bif z1 then (bif z2 then (-475) else 1757) else (bif z2 then (-5497) else (bif z3 then (-5497) else 5109)))) else (bif z0 then (bif z3 then (-828) else 608) else (bif z1 then (bif z2 then (-828) else 608) else (bif z2 then (-1411) else (bif z3 then (-1411) else 863)))))

def term244 (p : Bits) : ℤ :=
  15176435351355195392 * ((vec244 p.xd p.yd p.ad p.bd p.cd) * (vec244 p.xe p.ye p.ae p.be p.ce))

def vec245 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 4407 else (-5190)) else (bif z1 then 4252 else (bif z3 then 943 else 4613))) else (bif z0 then (bif z3 then (-670) else 396) else (bif z1 then (bif z2 then (-3005) else (-720)) else (bif z2 then (-1215) else (bif z3 then 1100 else (-746))))))

def term245 (p : Bits) : ℤ :=
  1265244985086231296 * ((vec245 p.xd p.yd p.ad p.bd p.cd) * (vec245 p.xe p.ye p.ae p.be p.ce))

def vec246 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z1 then (bif z2 then 2879 else 382) else (bif z0 then 1796 else (bif z2 then 8625 else (-1851)))) else (bif z1 then (bif z2 then 641 else 964) else (bif z0 then 479 else (bif z2 then (-567) else 1555)))) else (bif z4 then (bif z1 then (bif z2 then 641 else 964) else (bif z0 then 479 else (bif z2 then (-567) else 1555))) else (bif z1 then (bif z2 then (-867) else (-647)) else (bif z0 then 92 else (bif z2 then (-403) else (-753))))))

def term246 (p : Bits) : ℤ :=
  33389567949859647488 * ((vec246 p.xd p.yd p.ad p.bd p.cd) * (vec246 p.xe p.ye p.ae p.be p.ce))

def vec247 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-452) else (bif z4 then (-452) else (-523))) else (bif z3 then 2880 else (bif z4 then 2880 else 1509))) else (bif z0 then (bif z3 then 611 else (bif z4 then 611 else 1191)) else (bif z2 then (bif z3 then 5004 else (bif z4 then 5004 else (-4311))) else (bif z3 then (-2155) else (bif z4 then (-2155) else (-584))))))

def term247 (p : Bits) : ℤ :=
  3876454406565990912 * ((vec247 p.xd p.yd p.ad p.bd p.cd) * (vec247 p.xe p.ye p.ae p.be p.ce))

def vec248 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-912) else 1498) else (bif z3 then (-321) else (bif z4 then 718 else (-2452)))) else (bif z0 then (bif z3 then (-4033) else (bif z4 then (-2265) else 4061)) else (bif z2 then (bif z3 then 2487 else 3753) else (bif z3 then (-4547) else (bif z4 then (-3379) else 198)))))

def term248 (p : Bits) : ℤ :=
  51768756423009935360 * ((vec248 p.xd p.yd p.ad p.bd p.cd) * (vec248 p.xe p.ye p.ae p.be p.ce))

def vec249 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z0 then (-6964) else (bif z1 then 3349 else (-3165))) else (bif z0 then 1272 else (bif z1 then (-1721) else (-2249)))) else (bif z1 then (bif z2 then 2511 else (bif z4 then (-1721) else 1491)) else (bif z0 then (bif z4 then 1272 else 23) else (bif z2 then 1557 else (bif z4 then (-2249) else (-231))))))

def term249 (p : Bits) : ℤ :=
  16293830819800942592 * ((vec249 p.xd p.yd p.ad p.bd p.cd) * (vec249 p.xe p.ye p.ae p.be p.ce))

def vec250 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 5300 else (bif z1 then (-5300) else 0)) else (bif z0 then 218 else (bif z1 then (-218) else 0))) else (bif z0 then (bif z3 then 218 else (bif z4 then (-2054) else 4194)) else (bif z1 then (bif z3 then (-218) else (bif z4 then 2054 else (-4194))) else 0)))

def term250 (p : Bits) : ℤ :=
  12691102451569100800 * ((vec250 p.xd p.yd p.ad p.bd p.cd) * (vec250 p.xe p.ye p.ae p.be p.ce))

def vec251 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 3983 else (-688)) else (bif z1 then (bif z2 then 3983 else (-688)) else (bif z2 then (-688) else (bif z3 then (-688) else (-2931))))) else (bif z0 then (bif z2 then (-3329) else (bif z3 then 3953 else (-614))) else (bif z1 then (bif z2 then 3953 else (bif z3 then (-3329) else (-614))) else (bif z2 then (-614) else (bif z3 then (-614) else 1689)))))

def term251 (p : Bits) : ℤ :=
  318619232496172800 * ((vec251 p.xb p.yb p.xc p.yc p.bc) * (vec251 p.xd p.yd p.xe p.ye p.de))

def vec252 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-1712) else 264) else (bif z3 then 587 else (bif z5 then 25 else (-1077)))) else (bif z4 then (bif z0 then (bif z5 then (-1712) else 587) else (bif z2 then 25 else (bif z5 then 264 else (-1077)))) else (bif z0 then (bif z5 then 2580 else (-2563)) else (bif z2 then (bif z3 then 2580 else (-1077)) else (bif z3 then (-2563) else (bif z5 then (-1077) else 1780)))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then (-2197) else 1609) else (bif z3 then 2329 else (bif z5 then (-1145) else 1493))) else (bif z4 then (bif z5 then 1609 else 1410) else (bif z3 then 567 else (bif z5 then 2183 else (-1345))))) else (bif z4 then (bif z5 then (bif z0 then 2329 else (bif z2 then (-1145) else 1493)) else (bif z0 then 567 else (bif z2 then 2183 else (-1345)))) else (bif z0 then (bif z3 then 915 else (bif z5 then (-1372) else 1323)) else (bif z2 then (bif z3 then (-1372) else (bif z5 then 1557 else (-1233))) else (bif z3 then 1323 else (bif z5 then (-1233) else (-1330))))))))

def term252 (p : Bits) : ℤ :=
  1688214681370042112 * ((vec252 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec252 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec253 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-1911) else (-2029)) else (bif z3 then 244 else (bif z5 then (-1402) else 2477))) else (bif z4 then (bif z0 then (bif z5 then (-1911) else 244) else (bif z2 then (-1402) else (bif z5 then (-2029) else 2477))) else (bif z0 then (bif z5 then (-2680) else (-840)) else (bif z2 then (bif z3 then (-2680) else 296) else (bif z3 then (-840) else (bif z5 then 296 else 990)))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then (-234) else 237) else (bif z3 then 1494 else (bif z5 then 1034 else 292))) else (bif z4 then (bif z5 then 237 else (-1723)) else (bif z3 then 859 else (bif z5 then 1416 else (-2012))))) else (bif z4 then (bif z5 then (bif z0 then 1494 else (bif z2 then 1034 else 292)) else (bif z0 then 859 else (bif z2 then 1416 else (-2012)))) else (bif z0 then (bif z3 then (-2068) else (bif z5 then 1708 else 1648)) else (bif z2 then (bif z3 then 1708 else (bif z5 then (-2250) else 1766)) else (bif z3 then 1648 else (bif z5 then 1766 else (-937))))))))

def term253 (p : Bits) : ℤ :=
  1751511648235262720 * ((vec253 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec253 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec254 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then 268 else (-693)) else (bif z3 then 1370 else (bif z5 then 997 else (-1308)))) else (bif z4 then (bif z0 then (bif z5 then 268 else 1370) else (bif z2 then 997 else (bif z5 then (-693) else (-1308)))) else (bif z0 then (bif z5 then (-1205) else 2036) else (bif z2 then (bif z3 then (-1205) else 1102) else (bif z3 then 2036 else (bif z5 then 1102 else (-2121))))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then (-649) else 1643) else (bif z3 then (-1646) else (bif z5 then (-1945) else 1038))) else (bif z4 then (bif z5 then 1643 else (-2833)) else (bif z3 then 1741 else (bif z5 then 2145 else 528)))) else (bif z4 then (bif z5 then (bif z0 then (-1646) else (bif z2 then (-1945) else 1038)) else (bif z0 then 1741 else (bif z2 then 2145 else 528))) else (bif z0 then (bif z3 then (-1475) else (bif z5 then (-3147) else 897)) else (bif z2 then (bif z3 then (-3147) else (bif z5 then (-1567) else 402)) else (bif z3 then 897 else (bif z5 then 402 else (-650))))))))

def term254 (p : Bits) : ℤ :=
  671681101285060736 * ((vec254 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec254 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec255 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-139) else 172) else (bif z3 then 834 else (bif z5 then 142 else 675))) else (bif z4 then (bif z0 then (bif z5 then (-139) else 834) else (bif z2 then 142 else (bif z5 then 172 else 675))) else (bif z0 then (bif z5 then (-130) else (-640)) else (bif z2 then (bif z3 then (-130) else (-2678)) else (bif z3 then (-640) else (bif z5 then (-2678) else (-3149))))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then 4027 else 427) else (bif z3 then (-573) else (bif z5 then 2116 else (-2915)))) else (bif z4 then (bif z5 then 427 else (-332)) else (bif z3 then 0 else (bif z5 then 638 else (-1493))))) else (bif z4 then (bif z5 then (bif z0 then (-573) else (bif z2 then 2116 else (-2915))) else (bif z0 then 0 else (bif z2 then 638 else (-1493)))) else (bif z0 then (bif z3 then 430 else (bif z5 then (-2262) else 1833)) else (bif z2 then (bif z3 then (-2262) else (bif z5 then 2510 else (-6))) else (bif z3 then 1833 else (bif z5 then (-6) else 661)))))))

def term255 (p : Bits) : ℤ :=
  1834496308157230080 * ((vec255 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec255 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec256 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-661) else (bif z4 then (-77) else 521)) else (bif z1 then (bif z3 then (-77) else (bif z4 then (-661) else 521)) else (bif z3 then 521 else (bif z4 then 521 else 2434)))) else (bif z6 then (bif z0 then (bif z4 then 1534 else (-1600)) else (bif z1 then (bif z3 then 1534 else (-1600)) else (bif z3 then 1893 else (bif z4 then 1893 else (-1086))))) else (bif z0 then (bif z3 then 247 else (bif z4 then (-1264) else 1684)) else (bif z1 then (bif z3 then (-1264) else (bif z4 then 247 else 1684)) else (bif z3 then (-276) else (bif z4 then (-276) else 1077)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 1534 else 1893) else (bif z1 then (bif z3 then 1534 else 1893) else (bif z3 then (-1600) else (bif z4 then (-1600) else (-1086))))) else (bif z0 then (bif z3 then 247 else (bif z4 then (-1264) else (-276))) else (bif z1 then (bif z3 then (-1264) else (bif z4 then 247 else (-276))) else (bif z3 then 1684 else (bif z4 then 1684 else 1077))))) else (bif z6 then (bif z0 then (bif z4 then (-1205) else (-1870)) else (bif z1 then (bif z3 then (-1205) else (-1870)) else (bif z3 then (-1870) else (bif z4 then (-1870) else 3095)))) else (bif z0 then (bif z3 then 602 else (bif z4 then 866 else 680)) else (bif z1 then (bif z3 then 866 else (bif z4 then 602 else 680)) else (bif z3 then 680 else (bif z4 then 680 else (-2153))))))))

def term256 (p : Bits) : ℤ :=
  1535233250671941376 * ((vec256 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec256 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec257 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-152) else (bif z4 then (-3358) else (-1507))) else (bif z1 then (bif z3 then (-3358) else (bif z4 then (-152) else (-1507))) else (bif z3 then (-1507) else (bif z4 then (-1507) else 2593)))) else (bif z6 then (bif z0 then (bif z4 then (-784) else 712) else (bif z1 then (bif z3 then (-784) else 712) else (bif z3 then 1224 else (bif z4 then 1224 else (-1742))))) else (bif z0 then (bif z3 then (-455) else (bif z4 then 638 else (-1099))) else (bif z1 then (bif z3 then 638 else (bif z4 then (-455) else (-1099))) else (bif z3 then (-1245) else (bif z4 then (-1245) else (-2857))))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-784) else 1224) else (bif z1 then (bif z3 then (-784) else 1224) else (bif z3 then 712 else (bif z4 then 712 else (-1742))))) else (bif z0 then (bif z3 then (-455) else (bif z4 then 638 else (-1245))) else (bif z1 then (bif z3 then 638 else (bif z4 then (-455) else (-1245))) else (bif z3 then (-1099) else (bif z4 then (-1099) else (-2857)))))) else (bif z6 then (bif z0 then (bif z4 then 887 else (-18)) else (bif z1 then (bif z3 then 887 else (-18)) else (bif z3 then (-18) else (bif z4 then (-18) else 2111)))) else (bif z0 then (bif z3 then 1626 else (bif z4 then 1376 else 62)) else (bif z1 then (bif z3 then 1376 else (bif z4 then 1626 else 62)) else (bif z3 then 62 else (bif z4 then 62 else 354)))))))

def term257 (p : Bits) : ℤ :=
  955727665349642752 * ((vec257 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec257 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec258 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 3293 else (bif z4 then (-808) else 48)) else (bif z1 then (bif z3 then (-808) else (bif z4 then 3293 else 48)) else (bif z3 then 48 else (bif z4 then 48 else 986)))) else (bif z6 then (bif z0 then (bif z4 then (-86) else (-210)) else (bif z1 then (bif z3 then (-86) else (-210)) else (bif z3 then (-1621) else (bif z4 then (-1621) else (-913))))) else (bif z0 then (bif z3 then 2796 else (bif z4 then (-1200) else (-1174))) else (bif z1 then (bif z3 then (-1200) else (bif z4 then 2796 else (-1174))) else (bif z3 then (-78) else (bif z4 then (-78) else (-216))))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-86) else (-1621)) else (bif z1 then (bif z3 then (-86) else (-1621)) else (bif z3 then (-210) else (bif z4 then (-210) else (-913))))) else (bif z0 then (bif z3 then 2796 else (bif z4 then (-1200) else (-78))) else (bif z1 then (bif z3 then (-1200) else (bif z4 then 2796 else (-78))) else (bif z3 then (-1174) else (bif z4 then (-1174) else (-216)))))) else (bif z6 then (bif z0 then (bif z4 then (-1859) else (-799)) else (bif z1 then (bif z3 then (-1859) else (-799)) else (bif z3 then (-799) else (bif z4 then (-799) else (-273))))) else (bif z0 then (bif z3 then 2069 else (bif z4 then (-1167) else 199)) else (bif z1 then (bif z3 then (-1167) else (bif z4 then 2069 else 199)) else (bif z3 then 199 else (bif z4 then 199 else (-17))))))))

def term258 (p : Bits) : ℤ :=
  9438419219206440960 * ((vec258 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec258 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec259 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-1039) else (bif z4 then 0 else (-669))) else (bif z1 then (bif z3 then 0 else (bif z4 then 1039 else 669)) else (bif z3 then (-669) else (bif z4 then 669 else 0)))) else (bif z6 then (bif z0 then (bif z4 then (-1537) else 1320) else (bif z1 then (bif z3 then 1537 else (-1320)) else (bif z3 then 2383 else (bif z4 then (-2383) else 0)))) else (bif z0 then (bif z3 then (-2697) else (bif z4 then (-1447) else 1312)) else (bif z1 then (bif z3 then 1447 else (bif z4 then 2697 else (-1312))) else (bif z3 then 781 else (bif z4 then (-781) else 0)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 1537 else 2383) else (bif z1 then (bif z3 then (-1537) else (-2383)) else (bif z3 then 1320 else (bif z4 then (-1320) else 0)))) else (bif z0 then (bif z3 then (-2697) else (bif z4 then 1447 else 781)) else (bif z1 then (bif z3 then (-1447) else (bif z4 then 2697 else (-781))) else (bif z3 then 1312 else (bif z4 then (-1312) else 0))))) else (bif z6 then (bif z0 then (bif z4 then 0 else 1398) else (bif z1 then (bif z3 then 0 else (-1398)) else (bif z3 then 1398 else (bif z4 then (-1398) else 0)))) else (bif z0 then (bif z3 then (-1027) else (bif z4 then 0 else 213)) else (bif z1 then (bif z3 then 0 else (bif z4 then 1027 else (-213))) else (bif z3 then 213 else (bif z4 then (-213) else 0)))))))

def term259 (p : Bits) : ℤ :=
  5357420449349562368 * ((vec259 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec259 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec260 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-709) else 5485) else (bif z0 then (-2074) else (bif z2 then 6719 else (-4470))))

def term260 (p : Bits) : ℤ :=
  23540793983860792 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec260 p.xd p.yd p.ad) * (vec260 p.xe p.ye p.ae))))

def vec261 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 2676 else 5816) else (bif z0 then (-5436) else (bif z2 then (-5266) else 1319)))

def term261 (p : Bits) : ℤ :=
  29215542078868992 * (((edgeRest (p.xa) (p.xb || p.ab) (p.xc || p.ac) p.bc p.xb p.yb) * ((vec261 p.xd p.yd p.ad) * (vec261 p.xe p.ye p.ae))))

def vec262 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-6844) else (bif z1 then (-6844) else (-1223))) else (bif z0 then 427 else (bif z1 then 427 else 2114)))

def term262 (p : Bits) : ℤ :=
  190909697463581216 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec262 p.xd p.yd p.ad) * (vec262 p.xe p.ye p.ae))))

def vec263 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 1793 else (bif z1 then 1793 else (-6664))) else (bif z0 then 4407 else (bif z1 then 4407 else (-3211))))

def term263 (p : Bits) : ℤ :=
  152303862398045984 * (((smallRest false (p.ab) (p.ac) p.bc) * ((vec263 p.xd p.yd p.ad) * (vec263 p.xe p.ye p.ae))))

def vec264 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 2155 else (bif z1 then (-1971) else 7407)) else (bif z0 then (-3395) else (bif z1 then (-4544) else 2104)))

def term264 (p : Bits) : ℤ :=
  587994842649779328 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec264 p.xd p.yd p.ad) * (vec264 p.xe p.ye p.ae))))

def vec265 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-67) else 2349) else (bif z3 then (-5153) else 2179)) else (bif z2 then (bif z3 then (-2930) else 5717) else (bif z0 then (-440) else (bif z3 then (-4658) else 148))))

def term265 (p : Bits) : ℤ :=
  86945744921179520 * (((cover2 (p.ya) p.yc p.ac) * ((vec265 p.xd p.yd p.ad p.bd) * (vec265 p.xe p.ye p.ae p.be))))

def vec266 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-3932) else (bif z3 then 55 else 3655)) else (bif z0 then (bif z3 then (-3003) else (-4678)) else (bif z1 then (-3197) else (bif z3 then 2884 else 4662))))

def term266 (p : Bits) : ℤ :=
  99524538847990864 * (((cover2 (p.ya) p.yc p.ac) * ((vec266 p.xd p.yd p.ad p.bd) * (vec266 p.xe p.ye p.ae p.be))))

def vec267 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then 2825 else (bif z3 then 0 else 4786)) else (bif z0 then (bif z3 then (-2825) else (-4372)) else (bif z1 then 4372 else (bif z3 then (-4786) else 0))))

def term267 (p : Bits) : ℤ :=
  65014884226398888 * (((cover2 (p.ab) p.ac p.bc) * ((vec267 p.xd p.yd p.ad p.bd) * (vec267 p.xe p.ye p.ae p.be))))

def vec268 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 4126 else (-515)) else (bif z1 then (bif z2 then (-4126) else 515) else (bif z2 then (-5719) else (bif z3 then 5719 else 0))))

def term268 (p : Bits) : ℤ :=
  467968254308863936 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec268 p.xd p.yd p.ad p.bd) * (vec268 p.xe p.ye p.ae p.be))))

def vec269 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 1713 else 2241) else (bif z1 then (bif z2 then 5262 else 4813) else (bif z2 then (-2945) else (bif z3 then (-4707) else (-3218)))))

def term269 (p : Bits) : ℤ :=
  162048472136873600 * (((cover1 p.yc) * ((vec269 p.xd p.yd p.ad p.bd) * (vec269 p.xe p.ye p.ae p.be))))

def vec270 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 4914 else 1968) else (bif z1 then (bif z2 then 447 else 3743) else (bif z2 then (-7086) else (bif z3 then 1005 else (-2559)))))

def term270 (p : Bits) : ℤ :=
  96774049703124368 * (((cover2 (p.ya) p.yc p.ac) * ((vec270 p.xd p.yd p.ad p.bd) * (vec270 p.xe p.ye p.ae p.be))))

def vec271 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 3746 else 672) else (bif z0 then 3581 else (bif z2 then 5428 else 3704))) else (bif z1 then (bif z2 then (-1853) else 2651) else (bif z0 then (-1351) else (bif z2 then (-4061) else (-859)))))

def term271 (p : Bits) : ℤ :=
  2302370232319354880 * (((edgeMax (p.xa) p.xc p.yc p.xc p.ac) * ((vec271 p.xd p.yd p.ad p.bd) * (vec271 p.xe p.ye p.ae p.be))))

def vec272 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 916 else (-2049)) else (bif z0 then (-3033) else (bif z2 then 7995 else 311))) else (bif z1 then (bif z2 then (-615) else (-2610)) else (bif z0 then (-2005) else (bif z2 then 2891 else 1473))))

def term272 (p : Bits) : ℤ :=
  298351288171842496 * (((cover2 (p.yb) p.yc p.bc) * ((vec272 p.xd p.yd p.ad p.bd) * (vec272 p.xe p.ye p.ae p.be))))

def vec273 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-4846) else (-1710)) else (bif z0 then (-4166) else (bif z2 then (-1201) else (-5475)))) else (bif z1 then (bif z2 then 985 else 2816) else (bif z0 then (-1358) else (bif z2 then (-2670) else 2635))))

def term273 (p : Bits) : ℤ :=
  272686985613194848 * (((cover2 (p.xb) p.xc p.bc) * ((vec273 p.xd p.yd p.ad p.bd) * (vec273 p.xe p.ye p.ae p.be))))

def vec274 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-2813) else (-1376)) else (bif z0 then (-1959) else (bif z2 then (-4929) else (-4840)))) else (bif z1 then (bif z2 then (-2158) else (-2367)) else (bif z0 then 5321 else (bif z2 then (-65) else 245))))

def term274 (p : Bits) : ℤ :=
  522259665089900672 * (((cover2 (p.ab) p.ac p.bc) * ((vec274 p.xd p.yd p.ad p.bd) * (vec274 p.xe p.ye p.ae p.be))))

def vec275 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-1935) else 5370) else (bif z0 then (-2181) else (bif z2 then 6520 else 13))) else (bif z1 then (bif z2 then 1517 else (-514)) else (bif z0 then 446 else (bif z2 then 3991 else (-1208)))))

def term275 (p : Bits) : ℤ :=
  415448032990030784 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec275 p.xd p.yd p.ad p.bd) * (vec275 p.xe p.ye p.ae p.be))))

def vec276 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 705 else (-1434)) else (bif z0 then (-4385) else (bif z2 then 1845 else (-4738)))) else (bif z1 then (bif z2 then (-936) else (-2711)) else (bif z0 then (-4681) else (bif z2 then (-1215) else 4556))))

def term276 (p : Bits) : ℤ :=
  2410502626440595456 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec276 p.xd p.yd p.ad p.bd) * (vec276 p.xe p.ye p.ae p.be))))

def vec277 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-5169) else (bif z3 then (-294) else (-2360))) else (bif z0 then (bif z3 then 5356 else 2888) else (bif z2 then (-4428) else (bif z3 then 3293 else 388))))

def term277 (p : Bits) : ℤ :=
  1063979418716257536 * (((cover1 p.xc) * ((vec277 p.xd p.yd p.ad p.bd) * (vec277 p.xe p.ye p.ae p.be))))

def vec278 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-2221) else (bif z3 then (-4881) else 4363)) else (bif z0 then (bif z3 then (-1111) else (-536)) else (bif z2 then (-5505) else (bif z3 then (-2560) else 3718))))

def term278 (p : Bits) : ℤ :=
  66457141092826008 * (((cover2 (p.ya) p.yc p.ac) * ((vec278 p.xd p.yd p.ad p.bd) * (vec278 p.xe p.ye p.ae p.be))))

def vec279 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-801) else (bif z3 then (-4284) else 6836)) else (bif z0 then (bif z3 then (-1123) else (-3411)) else (bif z2 then (-1948) else (bif z3 then (-3139) else 2781))))

def term279 (p : Bits) : ℤ :=
  96716974941179200 * (((cover2 (p.yb) p.yc p.bc) * ((vec279 p.xd p.yd p.ad p.bd) * (vec279 p.xe p.ye p.ae p.be))))

def vec280 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 1005 else (bif z3 then (-1046) else 4452)) else (bif z0 then (bif z3 then (-299) else 198) else (bif z2 then 5870 else (bif z3 then (-6102) else (-2498)))))

def term280 (p : Bits) : ℤ :=
  111574348950836976 * (((cover2 (p.xb) p.xc p.bc) * ((vec280 p.xd p.yd p.ad p.bd) * (vec280 p.xe p.ye p.ae p.be))))

def vec281 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-5312) else (bif z3 then (-4426) else (-1812))) else (bif z0 then (bif z3 then (-169) else 5485) else (bif z2 then (-1855) else (bif z3 then (-3636) else 1462))))

def term281 (p : Bits) : ℤ :=
  63701583239288240 * (((cover2 (p.xb) p.xc p.bc) * ((vec281 p.xd p.yd p.ad p.bd) * (vec281 p.xe p.ye p.ae p.be))))

def vec282 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 2941 else (bif z1 then 2941 else 5616)) else (bif z0 then (-880) else (bif z1 then (-880) else 4540))) else (bif z3 then (bif z0 then (-880) else (bif z1 then (-880) else 4540)) else (bif z0 then (-1836) else (bif z1 then (-1836) else (-335)))))

def term282 (p : Bits) : ℤ :=
  490262860057555008 * (((cover2 (p.ab) p.ac p.bc) * ((vec282 p.xd p.yd p.ad p.bd) * (vec282 p.xe p.ye p.ae p.be))))

def vec283 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-1442) else (bif z1 then 3485 else (-3297))) else (bif z0 then 4853 else (bif z1 then (-1102) else (-695)))) else (bif z3 then (bif z0 then 4853 else (bif z1 then (-1102) else (-695))) else (bif z0 then 4605 else (bif z1 then 183 else (-1778)))))

def term283 (p : Bits) : ℤ :=
  1204973776049776640 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec283 p.xd p.yd p.ad p.bd) * (vec283 p.xe p.ye p.ae p.be))))

def vec284 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 1440 else (bif z3 then 4199 else (-1474))) else (bif z1 then (bif z2 then 5512 else (bif z3 then 3640 else 2749)) else (bif z2 then 1346 else (bif z3 then 3007 else (-4009)))))

def term284 (p : Bits) : ℤ :=
  1489535438809459968 * (((cover2 (p.ya) p.yc p.ac) * ((vec284 p.xd p.yd p.ad p.bd) * (vec284 p.xe p.ye p.ae p.be))))

def vec285 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z1 then (-610) else (bif z4 then 53 else (-3619))) else (bif z1 then (-1712) else (bif z4 then 3623 else (-1525)))) else (bif z3 then (bif z1 then (-1712) else (bif z4 then 3623 else (-1525))) else (bif z0 then (bif z4 then (-4360) else (-799)) else (bif z1 then 1095 else (bif z4 then (-4296) else 3235)))))

def term285 (p : Bits) : ℤ :=
  3120066726803039744 * ((vec285 p.xd p.yd p.ad p.bd p.cd) * (vec285 p.xe p.ye p.ae p.be p.ce))

def vec286 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-3024) else 637) else (bif z2 then 6162 else (bif z4 then 582 else (-4385)))) else (bif z0 then (bif z4 then (-976) else 765) else (bif z1 then (bif z2 then 2656 else (-1209)) else (bif z2 then (-1830) else (bif z4 then (-3894) else 2085)))))

def term286 (p : Bits) : ℤ :=
  9470647836327800832 * ((vec286 p.xd p.yd p.ad p.bd p.cd) * (vec286 p.xe p.ye p.ae p.be p.ce))

def vec287 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z3 then (bif z2 then 563 else (bif z4 then (-3144) else (-1838))) else (bif z2 then 1783 else (bif z4 then (-861) else 411))) else (bif z3 then (bif z2 then (-400) else (bif z4 then (-5456) else (-2638))) else (bif z0 then (bif z4 then (-3103) else 2275) else (bif z2 then 3473 else (bif z4 then (-4308) else 141)))))

def term287 (p : Bits) : ℤ :=
  15433186285297512448 * ((vec287 p.xd p.yd p.ad p.bd p.cd) * (vec287 p.xe p.ye p.ae p.be p.ce))

def vec288 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z2 then (bif z1 then 815 else (bif z3 then 4385 else (-4618))) else (bif z0 then (bif z3 then 815 else 2029) else (bif z1 then 2029 else (bif z3 then (-4618) else 4700)))) else (bif z2 then (bif z1 then (-589) else (bif z3 then 909 else (-1550))) else (bif z0 then (bif z3 then (-589) else (-257)) else (bif z1 then (-257) else (bif z3 then (-1550) else (-137))))))

def term288 (p : Bits) : ℤ :=
  11665312380978307072 * ((vec288 p.xd p.yd p.ad p.bd p.cd) * (vec288 p.xe p.ye p.ae p.be p.ce))

def vec289 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z4 then 2905 else 1125) else (bif z2 then (-2873) else (bif z4 then 4585 else 15))) else (bif z1 then (bif z2 then 3779 else (bif z4 then 2783 else (-79))) else (bif z0 then (bif z4 then (-1489) else 2209) else (bif z2 then 3561 else (bif z4 then (-498) else (-4354))))))

def term289 (p : Bits) : ℤ :=
  2342317489875210752 * ((vec289 p.xd p.yd p.ad p.bd p.cd) * (vec289 p.xe p.ye p.ae p.be p.ce))

def vec290 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 4683 else (-1352)) else (bif z1 then (bif z2 then (-4683) else 1352) else (bif z2 then 3915 else (bif z3 then (-3915) else 0)))) else (bif z0 then (bif z3 then (-1670) else (-1723)) else (bif z1 then (bif z2 then 1670 else 1723) else (bif z2 then (-2271) else (bif z3 then 2271 else 0)))))

def term290 (p : Bits) : ℤ :=
  856161909908553856 * ((vec290 p.xd p.yd p.ad p.bd p.cd) * (vec290 p.xe p.ye p.ae p.be p.ce))

def vec291 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 1984 else 248) else (bif z1 then (bif z2 then 1984 else 248) else (bif z2 then 6638 else (bif z3 then 6638 else (-891))))) else (bif z0 then (bif z3 then (-15) else (-988)) else (bif z1 then (bif z2 then (-15) else (-988)) else (bif z2 then 347 else (bif z3 then 347 else (-940))))))

def term291 (p : Bits) : ℤ :=
  11456227285229293568 * ((vec291 p.xd p.yd p.ad p.bd p.cd) * (vec291 p.xe p.ye p.ae p.be p.ce))

def vec292 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then (-4333) else (-2221)) else (bif z1 then (-5319) else (bif z3 then (-4137) else (-4094)))) else (bif z0 then (bif z3 then (-197) else 1619) else (bif z1 then (bif z2 then (-849) else 687) else (bif z2 then 1207 else (bif z3 then (-577) else 2912)))))

def term292 (p : Bits) : ℤ :=
  15368539663448178688 * ((vec292 p.xd p.yd p.ad p.bd p.cd) * (vec292 p.xe p.ye p.ae p.be p.ce))

def vec293 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z1 then (bif z2 then 2620 else 189) else (bif z0 then (-834) else (bif z2 then 8760 else (-2155)))) else (bif z1 then (bif z2 then (-179) else (-157)) else (bif z0 then (-96) else (bif z2 then 543 else 1148)))) else (bif z4 then (bif z1 then (bif z2 then (-179) else (-157)) else (bif z0 then (-96) else (bif z2 then 543 else 1148))) else (bif z1 then (bif z2 then 1203 else 1016) else (bif z0 then (-2238) else (bif z2 then 424 else (-15))))))

def term293 (p : Bits) : ℤ :=
  7936314034157700096 * ((vec293 p.xd p.yd p.ad p.bd p.cd) * (vec293 p.xe p.ye p.ae p.be p.ce))

def vec294 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 1381 else (bif z4 then 1381 else (-1659))) else (bif z3 then 1436 else (bif z4 then 1436 else 164))) else (bif z0 then (bif z3 then 953 else (bif z4 then 953 else (-616))) else (bif z2 then (bif z3 then 6135 else (bif z4 then 6135 else (-3257))) else (bif z3 then 414 else (bif z4 then 414 else (-929))))))

def term294 (p : Bits) : ℤ :=
  22443141820745797632 * ((vec294 p.xd p.yd p.ad p.bd p.cd) * (vec294 p.xe p.ye p.ae p.be p.ce))

def vec295 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 1784 else (bif z4 then (-1784) else 0)) else (bif z3 then (-2713) else (bif z4 then 2713 else 0))) else (bif z0 then (bif z3 then 5039 else (bif z4 then (-5039) else 0)) else (bif z2 then (bif z3 then (-1593) else (bif z4 then 1593 else 0)) else (bif z3 then 3395 else (bif z4 then (-3395) else 0)))))

def term295 (p : Bits) : ℤ :=
  11321512472606445568 * ((vec295 p.xd p.yd p.ad p.bd p.cd) * (vec295 p.xe p.ye p.ae p.be p.ce))

def vec296 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z4 then (bif z0 then (-4104) else (bif z1 then 2660 else 1198)) else (bif z0 then 1460 else (bif z1 then (-2019) else 1299))) else (bif z1 then (bif z2 then 1782 else (bif z4 then (-2019) else 4725)) else (bif z0 then (bif z4 then 1460 else (-5042)) else (bif z2 then (-2067) else (bif z4 then 1299 else 1912)))))

def term296 (p : Bits) : ℤ :=
  4113216702116617728 * ((vec296 p.xd p.yd p.ad p.bd p.cd) * (vec296 p.xe p.ye p.ae p.be p.ce))

def vec297 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z4 then (bif z0 then 1193 else (bif z1 then 1193 else (-3562))) else (bif z0 then 1124 else (bif z1 then 1124 else 4963))) else (bif z4 then (bif z0 then 1124 else (bif z1 then 1124 else 4963)) else (bif z0 then (-168) else (bif z1 then (-168) else 479)))) else (bif z3 then (bif z4 then (bif z0 then 1124 else (bif z1 then 1124 else 4963)) else (bif z0 then (-168) else (bif z1 then (-168) else 479))) else (bif z4 then (bif z0 then (-168) else (bif z1 then (-168) else 479)) else (bif z0 then (-1017) else (bif z1 then (-1017) else (-256))))))

def term297 (p : Bits) : ℤ :=
  13678467865162233856 * ((vec297 p.xd p.yd p.ad p.bd p.cd) * (vec297 p.xe p.ye p.ae p.be p.ce))

def vec298 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z3 then (bif z0 then (bif z2 then (-1809) else (bif z4 then (-1809) else 1421)) else (bif z1 then (bif z2 then (-1809) else (bif z4 then (-1809) else 1421)) else (bif z2 then (-5144) else (bif z4 then (-5144) else 551)))) else (bif z0 then (bif z2 then 1203 else (bif z4 then 1203 else 2841)) else (bif z1 then (bif z2 then 1203 else (bif z4 then 1203 else 2841)) else (bif z2 then (-1775) else (bif z4 then (-1775) else (-1196))))))

def term298 (p : Bits) : ℤ :=
  20253148589603733504 * ((vec298 p.xd p.yd p.ad p.bd p.cd) * (vec298 p.xe p.ye p.ae p.be p.ce))

def vec299 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-4268) else (bif z1 then (-4268) else (-2503))) else (bif z0 then (-160) else (bif z1 then (-160) else (-2138)))) else (bif z0 then (bif z3 then (-160) else (bif z4 then (-898) else 2804)) else (bif z1 then (bif z3 then (-160) else (bif z4 then (-898) else 2804)) else (bif z3 then (-2138) else (bif z4 then (-5211) else 1885)))))

def term299 (p : Bits) : ℤ :=
  14658430265790439424 * ((vec299 p.xd p.yd p.ad p.bd p.cd) * (vec299 p.xe p.ye p.ae p.be p.ce))

def vec300 (z0 z1 z2 z3 z4 : Bool) : ℤ :=
  (bif z4 then (bif z0 then (bif z3 then 0 else (-3684)) else (bif z1 then (bif z2 then 0 else 3684) else (bif z2 then (-3684) else (bif z3 then 3684 else 0)))) else (bif z0 then (bif z2 then 1988 else (bif z3 then 0 else 3075)) else (bif z1 then (bif z2 then 0 else (bif z3 then (-1988) else (-3075))) else (bif z2 then 3075 else (bif z3 then (-3075) else 0)))))

def term300 (p : Bits) : ℤ :=
  832356269470756480 * ((vec300 p.xb p.yb p.xc p.yc p.bc) * (vec300 p.xd p.yd p.xe p.ye p.de))

def vec301 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-123) else 1802) else (bif z3 then (-301) else (bif z5 then (-1854) else 490))) else (bif z4 then (bif z0 then (bif z5 then (-123) else (-301)) else (bif z2 then (-1854) else (bif z5 then 1802 else 490))) else (bif z0 then (bif z5 then 4333 else (-1640)) else (bif z2 then (bif z3 then 4333 else (-1058)) else (bif z3 then (-1640) else (bif z5 then (-1058) else 2556)))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then 589 else (-248)) else (bif z3 then 99 else (bif z5 then 1880 else (-672)))) else (bif z4 then (bif z5 then (-248) else 475) else (bif z3 then (-300) else (bif z5 then 750 else 119)))) else (bif z4 then (bif z5 then (bif z0 then 99 else (bif z2 then 1880 else (-672))) else (bif z0 then (-300) else (bif z2 then 750 else 119))) else (bif z0 then (bif z3 then 2141 else (bif z5 then (-538) else (-2214))) else (bif z2 then (bif z3 then (-538) else (bif z5 then 2219 else (-1072))) else (bif z3 then (-2214) else (bif z5 then (-1072) else 1428)))))))

def term301 (p : Bits) : ℤ :=
  4517201294645492224 * ((vec301 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec301 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec302 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z6 then (bif z1 then (bif z2 then (bif z3 then (-1079) else (-352)) else (bif z3 then (-1755) else (bif z5 then 3352 else (-1812)))) else (bif z4 then (bif z0 then (bif z5 then (-1079) else (-1755)) else (bif z2 then 3352 else (bif z5 then (-352) else (-1812)))) else (bif z0 then (bif z5 then (-1918) else (-1213)) else (bif z2 then (bif z3 then (-1918) else 242) else (bif z3 then (-1213) else (bif z5 then 242 else 424)))))) else (bif z1 then (bif z2 then (bif z4 then (bif z5 then 1255 else (-737)) else (bif z3 then 1139 else (bif z5 then 1303 else 1275))) else (bif z4 then (bif z5 then (-737) else (-1618)) else (bif z3 then (-395) else (bif z5 then 1773 else 2100)))) else (bif z4 then (bif z5 then (bif z0 then 1139 else (bif z2 then 1303 else 1275)) else (bif z0 then (-395) else (bif z2 then 1773 else 2100))) else (bif z0 then (bif z3 then 1817 else (bif z5 then (-1075) else (-1330))) else (bif z2 then (bif z3 then (-1075) else (bif z5 then 3449 else (-492))) else (bif z3 then (-1330) else (bif z5 then (-492) else (-399))))))))

def term302 (p : Bits) : ℤ :=
  1201470324627571456 * ((vec302 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec302 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec303 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-73) else (bif z4 then (-579) else (-971))) else (bif z1 then (bif z3 then (-579) else (bif z4 then (-73) else (-971))) else (bif z3 then (-971) else (bif z4 then (-971) else 1792)))) else (bif z6 then (bif z0 then (bif z4 then 1094 else (-368)) else (bif z1 then (bif z3 then 1094 else (-368)) else (bif z3 then 2364 else (bif z4 then 2364 else (-885))))) else (bif z0 then (bif z3 then (-134) else (bif z4 then (-1072) else 52)) else (bif z1 then (bif z3 then (-1072) else (bif z4 then (-134) else 52)) else (bif z3 then (-1537) else (bif z4 then (-1537) else (-2072))))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then 1094 else 2364) else (bif z1 then (bif z3 then 1094 else 2364) else (bif z3 then (-368) else (bif z4 then (-368) else (-885))))) else (bif z0 then (bif z3 then (-134) else (bif z4 then (-1072) else (-1537))) else (bif z1 then (bif z3 then (-1072) else (bif z4 then (-134) else (-1537))) else (bif z3 then 52 else (bif z4 then 52 else (-2072)))))) else (bif z6 then (bif z0 then (bif z4 then (-333) else (-2170)) else (bif z1 then (bif z3 then (-333) else (-2170)) else (bif z3 then (-2170) else (bif z4 then (-2170) else 249)))) else (bif z0 then (bif z3 then 1555 else (bif z4 then 1529 else 1555)) else (bif z1 then (bif z3 then 1529 else 1555) else (bif z3 then 1555 else (bif z4 then 1555 else (-1441))))))))

def term303 (p : Bits) : ℤ :=
  1647522802347191808 * ((vec303 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec303 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec304 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then (-335) else (bif z4 then 0 else (-879))) else (bif z1 then (bif z3 then 0 else (bif z4 then 335 else 879)) else (bif z3 then (-879) else (bif z4 then 879 else 0)))) else (bif z6 then (bif z0 then (bif z4 then 2457 else 2849) else (bif z1 then (bif z3 then (-2457) else (-2849)) else (bif z3 then 750 else (bif z4 then (-750) else 0)))) else (bif z0 then (bif z3 then 160 else (bif z4 then (-771) else (-2093))) else (bif z1 then (bif z3 then 771 else (bif z4 then (-160) else 2093)) else (bif z3 then 47 else (bif z4 then (-47) else 0)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-2457) else 750) else (bif z1 then (bif z3 then 2457 else (-750)) else (bif z3 then 2849 else (bif z4 then (-2849) else 0)))) else (bif z0 then (bif z3 then 160 else (bif z4 then 771 else 47)) else (bif z1 then (bif z3 then (-771) else (bif z4 then (-160) else (-47))) else (bif z3 then (-2093) else (bif z4 then 2093 else 0))))) else (bif z6 then (bif z0 then (bif z4 then 0 else (-1638)) else (bif z1 then (bif z3 then 0 else 1638) else (bif z3 then (-1638) else (bif z4 then 1638 else 0)))) else (bif z0 then (bif z3 then 1832 else (bif z4 then 0 else 308)) else (bif z1 then (bif z3 then 0 else (bif z4 then (-1832) else (-308))) else (bif z3 then 308 else (bif z4 then (-308) else 0)))))))

def term304 (p : Bits) : ℤ :=
  163712985971806304 * ((vec304 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec304 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec305 (z0 z1 z2 z3 z4 z5 z6 : Bool) : ℤ :=
  (bif z2 then (bif z5 then (bif z0 then (bif z3 then 1418 else (bif z4 then 0 else (-547))) else (bif z1 then (bif z3 then 0 else (bif z4 then (-1418) else 547)) else (bif z3 then (-547) else (bif z4 then 547 else 0)))) else (bif z6 then (bif z0 then (bif z4 then 7 else 848) else (bif z1 then (bif z3 then (-7) else (-848)) else (bif z3 then (-1178) else (bif z4 then 1178 else 0)))) else (bif z0 then (bif z3 then 1846 else (bif z4 then 2203 else (-1731))) else (bif z1 then (bif z3 then (-2203) else (bif z4 then (-1846) else 1731)) else (bif z3 then 1237 else (bif z4 then (-1237) else 0)))))) else (bif z5 then (bif z6 then (bif z0 then (bif z4 then (-7) else (-1178)) else (bif z1 then (bif z3 then 7 else 1178) else (bif z3 then 848 else (bif z4 then (-848) else 0)))) else (bif z0 then (bif z3 then 1846 else (bif z4 then (-2203) else 1237)) else (bif z1 then (bif z3 then 2203 else (bif z4 then (-1846) else (-1237))) else (bif z3 then (-1731) else (bif z4 then 1731 else 0))))) else (bif z6 then (bif z0 then (bif z4 then 0 else 621) else (bif z1 then (bif z3 then 0 else (-621)) else (bif z3 then 621 else (bif z4 then (-621) else 0)))) else (bif z0 then (bif z3 then (-2575) else (bif z4 then 0 else (-2259))) else (bif z1 then (bif z3 then 0 else (bif z4 then 2575 else 2259)) else (bif z3 then (-2259) else (bif z4 then 2259 else 0)))))))

def term305 (p : Bits) : ℤ :=
  195373690249304832 * ((vec305 p.xb p.yb p.ab p.xc p.yc p.ac p.bc) * (vec305 p.xd p.yd p.ad p.xe p.ye p.ae p.de))

def vec306 (z0 z1 z2 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 1703 else 552) else (bif z0 then 2222 else (bif z2 then 8473 else (-4479))))

def term306 (p : Bits) : ℤ :=
  47797070999232168 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec306 p.xd p.yd p.ad) * (vec306 p.xe p.ye p.ae))))

def vec307 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-4318) else (bif z1 then (-4318) else (-7530))) else (bif z0 then (-208) else (bif z1 then (-208) else 2434)))

def term307 (p : Bits) : ℤ :=
  457913575029285568 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec307 p.xd p.yd p.ad) * (vec307 p.xe p.ye p.ae))))

def vec308 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 5273 else (bif z1 then 5273 else (-6380))) else (bif z0 then 1230 else (bif z1 then 1230 else (-817))))

def term308 (p : Bits) : ℤ :=
  40459561404360072 * (((edgeRest (true) (p.yb || p.xb) (p.yc || p.xc) p.bc p.xb p.yb) * ((vec308 p.xd p.yd p.ad) * (vec308 p.xe p.ye p.ae))))

def vec309 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then (-1097) else (bif z1 then 5520 else (-3772))) else (bif z0 then 6816 else (bif z1 then (-640) else (-2689))))

def term309 (p : Bits) : ℤ :=
  80935552916794528 * (((cover2 (p.ya) p.yc p.ac) * ((vec309 p.xd p.yd p.ad) * (vec309 p.xe p.ye p.ae))))

def vec310 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 1728 else (bif z1 then (-7988) else (-2258))) else (bif z0 then 1465 else (bif z1 then (-4499) else 2392)))

def term310 (p : Bits) : ℤ :=
  3686585120119140864 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec310 p.xd p.yd p.ad) * (vec310 p.xe p.ye p.ae))))

def vec311 (z0 z1 z2 : Bool) : ℤ :=
  (bif z2 then (bif z0 then 4916 else (bif z1 then (-1160) else 7478)) else (bif z0 then (-4184) else (bif z1 then (-938) else 431)))

def term311 (p : Bits) : ℤ :=
  2167118211644899072 * (((smallRest (p.ya) (p.yb || p.ab) (p.yc || p.ac) p.bc) * ((vec311 p.xd p.yd p.ad) * (vec311 p.xe p.ye p.ae))))

def vec312 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then 2798 else (-925)) else (bif z3 then 4861 else 1579)) else (bif z2 then (bif z3 then (-2097) else (-6599)) else (bif z0 then 2547 else (bif z3 then 2348 else (-2290)))))

def term312 (p : Bits) : ℤ :=
  1832970425016712448 * (((edgeMax (p.xa) p.xc p.yc p.xc p.ac) * ((vec312 p.xd p.yd p.ad p.bd) * (vec312 p.xe p.ye p.ae p.be))))

def vec313 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (bif z3 then (-3319) else (-3029)) else (bif z3 then (-3029) else (-2931))) else (bif z2 then (bif z3 then 3451 else 3415) else (bif z0 then (-3857) else (bif z3 then 3415 else 3453))))

def term313 (p : Bits) : ℤ :=
  52643817758333568 * (((cover1 p.xc) * ((vec313 p.xd p.yd p.ad p.bd) * (vec313 p.xe p.ye p.ae p.be))))

def vec314 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-3045) else (bif z3 then 2448 else 2556)) else (bif z0 then (bif z3 then (-5177) else (-4414)) else (bif z1 then (-1948) else (bif z3 then 3619 else 3877))))

def term314 (p : Bits) : ℤ :=
  248179186097194624 * (((cover1 p.yc) * ((vec314 p.xd p.yd p.ad p.bd) * (vec314 p.xe p.ye p.ae p.be))))

def vec315 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-295) else (bif z3 then (-2982) else (-7862))) else (bif z0 then (bif z3 then 4888 else 1323) else (bif z1 then (-1440) else (bif z3 then (-288) else 1186))))

def term315 (p : Bits) : ℤ :=
  120650186432353248 * (((cover2 (p.ya) p.yc p.ac) * ((vec315 p.xd p.yd p.ad p.bd) * (vec315 p.xe p.ye p.ae p.be))))

def vec316 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-4062) else (bif z3 then 5777 else (-648))) else (bif z0 then (bif z3 then 1513 else (-614)) else (bif z1 then (-3560) else (bif z3 then 5812 else 762))))

def term316 (p : Bits) : ℤ :=
  447348748500616896 * (((cover2 (p.ya) p.yc p.ac) * ((vec316 p.xd p.yd p.ad p.bd) * (vec316 p.xe p.ye p.ae p.be))))

def vec317 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z1 then (-4231) else (bif z3 then 0 else (-4849))) else (bif z0 then (bif z3 then 4231 else 2931) else (bif z1 then (-2931) else (bif z3 then 4849 else 0))))

def term317 (p : Bits) : ℤ :=
  7667587636314806 * (((cover2 (p.ab) p.ac p.bc) * ((vec317 p.xd p.yd p.ad p.bd) * (vec317 p.xe p.ye p.ae p.be))))

def vec318 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z3 then 1427 else (-4750)) else (bif z1 then (bif z2 then 6653 else 3483) else (bif z2 then (-1420) else (bif z3 then 3118 else (-2698)))))

def term318 (p : Bits) : ℤ :=
  3028963042199845888 * (((edgeMax (p.yb) p.xc p.yc p.yc p.bc) * ((vec318 p.xd p.yd p.ad p.bd) * (vec318 p.xe p.ye p.ae p.be))))

def vec319 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then (-5906) else (-4193)) else (bif z0 then 3058 else (bif z2 then (-380) else 4105))) else (bif z1 then (bif z2 then (-2038) else (-801)) else (bif z0 then (-3334) else (bif z2 then 1307 else 1893))))

def term319 (p : Bits) : ℤ :=
  246363366133421856 * (((cover2 (p.yb) p.yc p.bc) * ((vec319 p.xd p.yd p.ad p.bd) * (vec319 p.xe p.ye p.ae p.be))))

def vec320 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 1586 else 2160) else (bif z0 then 2811 else (bif z2 then (-3857) else 3971))) else (bif z1 then (bif z2 then (-414) else (-2856)) else (bif z0 then 1782 else (bif z2 then 5918 else (-2783)))))

def term320 (p : Bits) : ℤ :=
  162202829899850688 * (((cover2 (p.xb) p.xc p.bc) * ((vec320 p.xd p.yd p.ad p.bd) * (vec320 p.xe p.ye p.ae p.be))))

def vec321 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z3 then (bif z1 then (bif z2 then 1611 else 6829) else (bif z0 then 1389 else (bif z2 then 724 else 3847))) else (bif z1 then (bif z2 then 2425 else 2459) else (bif z0 then 2408 else (bif z2 then 943 else (-3860)))))

def term321 (p : Bits) : ℤ :=
  4440269043395527680 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec321 p.xd p.yd p.ad p.bd) * (vec321 p.xe p.ye p.ae p.be))))

def vec322 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-976) else (bif z3 then (-2608) else 1648)) else (bif z0 then (bif z3 then 2841 else (-6222)) else (bif z2 then (-1411) else (bif z3 then 5816 else 2634))))

def term322 (p : Bits) : ℤ :=
  2205812737800880896 * (((edgeMax (p.ab) p.xc p.yc p.ac p.bc) * ((vec322 p.xd p.yd p.ad p.bd) * (vec322 p.xe p.ye p.ae p.be))))

def vec323 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-2586) else (bif z3 then 5166 else (-568))) else (bif z0 then (bif z3 then 4121 else 473) else (bif z2 then (-4555) else (bif z3 then 5263 else (-810)))))

def term323 (p : Bits) : ℤ :=
  1155935643964898560 * (((cover1 p.yc) * ((vec323 p.xd p.yd p.ad p.bd) * (vec323 p.xe p.ye p.ae p.be))))

def vec324 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then (-607) else (bif z3 then (-5629) else 58)) else (bif z0 then (bif z3 then (-5543) else (-876)) else (bif z2 then 4151 else (bif z3 then (-3699) else 2350))))

def term324 (p : Bits) : ℤ :=
  2107986545503700992 * (((cover2 (p.ya) p.yc p.ac) * ((vec324 p.xd p.yd p.ad p.bd) * (vec324 p.xe p.ye p.ae p.be))))

def vec325 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z1 then (bif z2 then 5120 else (bif z3 then 647 else 3728)) else (bif z0 then (bif z3 then 319 else (-1106)) else (bif z2 then 5593 else (bif z3 then (-3812) else (-3511)))))

def term325 (p : Bits) : ℤ :=
  350936714064831168 * (((cover2 (p.xb) p.xc p.bc) * ((vec325 p.xd p.yd p.ad p.bd) * (vec325 p.xe p.ye p.ae p.be))))

def vec326 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then 2882 else (bif z1 then 1192 else 6834)) else (bif z0 then (-1570) else (bif z1 then 1497 else (-1539)))) else (bif z3 then (bif z0 then 880 else (bif z1 then 3033 else 2181)) else (bif z0 then (-3598) else (bif z1 then 2867 else (-776)))))

def term326 (p : Bits) : ℤ :=
  1614709819878869504 * (((cover2 (p.ya) p.yc p.ac) * ((vec326 p.xd p.yd p.ad p.bd) * (vec326 p.xe p.ye p.ae p.be))))

def vec327 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-6764) else (bif z1 then 6764 else 0)) else (bif z0 then 1028 else (bif z1 then (-1028) else 0))) else (bif z3 then (bif z0 then 1028 else (bif z1 then (-1028) else 0)) else (bif z0 then (-1459) else (bif z1 then 1459 else 0))))

def term327 (p : Bits) : ℤ :=
  173657281695339328 * (((cover2 (p.ab) p.ac p.bc) * ((vec327 p.xd p.yd p.ad p.bd) * (vec327 p.xe p.ye p.ae p.be))))

def vec328 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z2 then (bif z3 then (bif z0 then (-1435) else (bif z1 then (-2510) else 3344)) else (bif z0 then (-884) else (bif z1 then (-4160) else (-1743)))) else (bif z3 then (bif z0 then (-884) else (bif z1 then (-4160) else (-1743))) else (bif z0 then (-203) else (bif z1 then (-5644) else 2512))))

def term328 (p : Bits) : ℤ :=
  6360580352892681216 * (((cover3 (p.ya || p.yb || p.ab) p.yc p.ac p.bc) * ((vec328 p.xd p.yd p.ad p.bd) * (vec328 p.xe p.ye p.ae p.be))))

def vec329 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-3957) else (bif z3 then 2854 else 70)) else (bif z1 then (bif z2 then (-3957) else (bif z3 then 2854 else 70)) else (bif z2 then (-5427) else (bif z3 then 4762 else 508))))

def term329 (p : Bits) : ℤ :=
  2025225303065714176 * (((cover1 p.ac) * ((vec329 p.xd p.yd p.ad p.bd) * (vec329 p.xe p.ye p.ae p.be))))

def vec330 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 7210 else (bif z3 then (-3073) else (-3495))) else (bif z1 then (bif z2 then (-22) else (bif z3 then (-123) else 895)) else (bif z2 then 4950 else (bif z3 then 309 else (-975)))))

def term330 (p : Bits) : ℤ :=
  393025028564055168 * (((cover2 (p.ya) p.yc p.ac) * ((vec330 p.xd p.yd p.ad p.bd) * (vec330 p.xe p.ye p.ae p.be))))

def vec331 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then 180 else (bif z3 then 3964 else 1217)) else (bif z1 then (bif z2 then 5914 else (bif z3 then 2343 else (-2547))) else (bif z2 then 2700 else (bif z3 then 4251 else (-3233)))))

def term331 (p : Bits) : ℤ :=
  2657507320656841728 * (((cover2 (p.ya) p.yc p.ac) * ((vec331 p.xd p.yd p.ad p.bd) * (vec331 p.xe p.ye p.ae p.be))))

def vec332 (z0 z1 z2 z3 : Bool) : ℤ :=
  (bif z0 then (bif z2 then (-1388) else (bif z3 then (-739) else (-3382))) else (bif z1 then (bif z2 then (-4711) else (bif z3 then 3218 else (-866))) else (bif z2 then (-896) else (bif z3 then 7164 else 812))))

def term332 (p : Bits) : ℤ :=
  544521991398767424 * (((cover2 (p.ya) p.yc p.ac) * ((vec332 p.xd p.yd p.ad p.bd) * (vec332 p.xe p.ye p.ae p.be))))

def pref0 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && !p.ab

def block0 (p : Bits) : ℤ :=
  (((term0 p + term141 p) + (term142 p + (term226 p + term227 p))) + ((term266 p + (term267 p + term314 p)) + (term315 p + (term316 p + term317 p))))

def pref1 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && p.ab

def block1 (p : Bits) : ℤ :=
  (((term1 p + (term47 p + term48 p)) + ((term57 p + term101 p) + (term117 p + term133 p))) + (((term149 p + term150 p) + (term234 p + term284 p)) + ((term329 p + term330 p) + (term331 p + term332 p))))

def pref2 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc

def block2 (p : Bits) : ℤ :=
  ((term2 p + term203 p) + (term235 p + term285 p))

def pref3 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc

def block3 (p : Bits) : ℤ :=
  ((term3 p + (term4 p + term5 p)) + ((term102 p + term204 p) + (term236 p + term286 p)))

def pref4 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc

def block4 (p : Bits) : ℤ :=
  ((term6 p + term205 p) + (term238 p + term287 p))

def pref5 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc

def block5 (p : Bits) : ℤ :=
  ((term7 p + (term134 p + term174 p)) + ((term175 p + term206 p) + (term239 p + term288 p)))

def pref6 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc

def block6 (p : Bits) : ℤ :=
  (((term8 p + term85 p) + (term135 p + term176 p)) + ((term207 p + term208 p) + (term240 p + (term241 p + term289 p))))

def pref7 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc

def block7 (p : Bits) : ℤ :=
  ((term9 p + (term120 p + term177 p)) + (term210 p + (term245 p + term292 p)))

def pref8 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc

def block8 (p : Bits) : ℤ :=
  (((term10 p + (term49 p + term58 p)) + (term68 p + (term121 p + term137 p))) + ((term151 p + (term180 p + term213 p)) + (term247 p + (term294 p + term295 p))))

def pref9 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc

def block9 (p : Bits) : ℤ :=
  (((term11 p + term87 p) + (term104 p + term105 p)) + ((term152 p + term153 p) + (term181 p + (term214 p + term248 p))))

def pref10 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc

def block10 (p : Bits) : ℤ :=
  ((term12 p + (term43 p + term50 p)) + ((term64 p + term215 p) + (term249 p + term296 p)))

def pref11 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc

def block11 (p : Bits) : ℤ :=
  (((term13 p + term14 p) + (term44 p + (term59 p + term69 p))) + ((term88 p + term122 p) + (term154 p + (term155 p + term298 p))))

def pref12 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc

def block12 (p : Bits) : ℤ :=
  (((term15 p + term60 p) + (term65 p + term70 p)) + ((term71 p + term183 p) + (term250 p + term299 p)))

def pref13 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd

def block13 (p : Bits) : ℤ :=
  term16 p

def pref14 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd

def block14 (p : Bits) : ℤ :=
  term17 p

def pref15 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad && p.bd && !p.cd

def block15 (p : Bits) : ℤ :=
  term18 p

def pref16 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad && !p.bd && !p.cd

def block16 (p : Bits) : ℤ :=
  term19 p

def pref17 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd

def block17 (p : Bits) : ℤ :=
  term20 p

def pref18 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd && p.cd

def block18 (p : Bits) : ℤ :=
  term21 p

def pref19 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd && !p.cd

def block19 (p : Bits) : ℤ :=
  term22 p

def pref20 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd && !p.cd

def block20 (p : Bits) : ℤ :=
  term23 p

def pref21 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd && p.cd

def block21 (p : Bits) : ℤ :=
  term24 p

def pref22 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && p.cd

def block22 (p : Bits) : ℤ :=
  term25 p

def pref23 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && !p.cd

def block23 (p : Bits) : ℤ :=
  (term26 p + (term27 p + term28 p))

def pref24 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd

def block24 (p : Bits) : ℤ :=
  term29 p

def pref25 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd

def block25 (p : Bits) : ℤ :=
  (term30 p + term31 p)

def pref26 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && p.cd

def block26 (p : Bits) : ℤ :=
  (term32 p + term33 p)

def pref27 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd

def block27 (p : Bits) : ℤ :=
  (term34 p + term35 p)

def pref28 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd

def block28 (p : Bits) : ℤ :=
  term36 p

def pref29 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && !p.cd

def block29 (p : Bits) : ℤ :=
  term37 p

def pref30 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd

def block30 (p : Bits) : ℤ :=
  (term38 p + (term39 p + term40 p))

def pref31 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd

def block31 (p : Bits) : ℤ :=
  term41 p

def pref32 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc

def block32 (p : Bits) : ℤ :=
  (term42 p + term173 p)

def pref33 (p : Bits) : Bool :=
  !p.xa && !p.ya

def block33 (p : Bits) : ℤ :=
  (((((term45 p + term52 p) + (term53 p + (term54 p + term62 p))) + ((term79 p + term82 p) + (term83 p + (term89 p + term90 p)))) + (((term107 p + term108 p) + (term123 p + (term125 p + term158 p))) + ((term159 p + (term160 p + term162 p)) + (term163 p + (term184 p + term187 p))))) + ((((term188 p + term218 p) + (term219 p + (term223 p + term224 p))) + ((term225 p + term256 p) + (term257 p + (term258 p + term259 p)))) + (((term262 p + term263 p) + (term264 p + (term303 p + term304 p))) + ((term305 p + (term307 p + term308 p)) + (term309 p + (term310 p + term311 p))))))

def pref34 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab

def block34 (p : Bits) : ℤ :=
  ((((term46 p + term55 p) + (term56 p + (term74 p + term75 p))) + ((term100 p + term116 p) + (term132 p + (term169 p + term170 p)))) + (((term200 p + term201 p) + (term202 p + (term232 p + term233 p))) + ((term282 p + term283 p) + (term326 p + (term327 p + term328 p)))))

def pref35 (p : Bits) : Bool :=
  p.xa && !p.ya

def block35 (p : Bits) : ℤ :=
  ((((term51 p + (term66 p + term67 p)) + ((term80 p + term81 p) + (term106 p + term124 p))) + ((term138 p + (term139 p + term140 p)) + ((term156 p + term157 p) + (term161 p + term185 p)))) + (((term186 p + (term216 p + term217 p)) + ((term220 p + term221 p) + (term222 p + term252 p))) + (((term253 p + term254 p) + (term255 p + term260 p)) + ((term261 p + term301 p) + (term302 p + term306 p)))))

def pref36 (_p : Bits) : Bool :=
  true

def block36 (p : Bits) : ℤ :=
  (term61 p + (term251 p + term300 p))

def pref37 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab

def block37 (p : Bits) : ℤ :=
  (((term63 p + (term84 p + term111 p)) + (term126 p + (term143 p + term144 p))) + ((term145 p + (term164 p + term189 p)) + ((term268 p + term269 p) + (term270 p + term318 p))))

def pref38 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab

def block38 (p : Bits) : ℤ :=
  ((((term72 p + (term92 p + term93 p)) + (term97 p + (term112 p + term113 p))) + ((term127 p + (term146 p + term165 p)) + ((term166 p + term190 p) + (term191 p + term192 p)))) + (((term193 p + (term194 p + term228 p)) + (term229 p + (term271 p + term272 p))) + ((term273 p + (term274 p + term275 p)) + ((term276 p + term319 p) + (term320 p + term321 p)))))

def pref39 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && p.ab

def block39 (p : Bits) : ℤ :=
  ((((term73 p + (term94 p + term98 p)) + ((term99 p + term114 p) + (term115 p + term128 p))) + (((term129 p + term130 p) + (term131 p + term147 p)) + ((term148 p + term167 p) + (term168 p + term171 p)))) + ((((term195 p + term196 p) + (term197 p + term198 p)) + ((term199 p + term230 p) + (term231 p + term277 p))) + (((term278 p + term279 p) + (term280 p + term281 p)) + ((term322 p + term323 p) + (term324 p + term325 p)))))

def pref40 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc

def block40 (p : Bits) : ℤ :=
  ((term76 p + term118 p) + (term172 p + term237 p))

def pref41 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc

def block41 (p : Bits) : ℤ :=
  term77 p

def pref42 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc

def block42 (p : Bits) : ℤ :=
  ((term78 p + term86 p) + (term95 p + (term136 p + term242 p)))

def pref43 (p : Bits) : Bool :=
  p.xa && !p.ya && p.xb && !p.yb && !p.ab

def block43 (p : Bits) : ℤ :=
  ((term91 p + (term96 p + term109 p)) + ((term110 p + term265 p) + (term312 p + term313 p)))

def pref44 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc

def block44 (p : Bits) : ℤ :=
  ((term103 p + (term119 p + term209 p)) + ((term243 p + term244 p) + (term290 p + term291 p)))

def pref45 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc

def block45 (p : Bits) : ℤ :=
  ((term178 p + term211 p) + (term246 p + term293 p))

def pref46 (p : Bits) : Bool :=
  p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc

def block46 (p : Bits) : ℤ :=
  (term179 p + term212 p)

def pref47 (p : Bits) : Bool :=
  !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc

def block47 (p : Bits) : ℤ :=
  (term182 p + term297 p)

def part0 (p : Bits) : ℤ :=
  (bif p.cd then block13 p else 0)

def part1 (p : Bits) : ℤ :=
  (bif p.bd then part0 p else 0)

def part2 (p : Bits) : ℤ :=
  (bif p.ad then part1 p else 0)

def part3 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part2 p)

def part4 (p : Bits) : ℤ :=
  (bif p.xd then 0 else part3 p)

def part5 (p : Bits) : ℤ :=
  (bif p.bc then 0 else part4 p)

def part6 (p : Bits) : ℤ :=
  (bif p.ac then 0 else part5 p)

def part7 (p : Bits) : ℤ :=
  (bif p.yc then 0 else part6 p)

def part8 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block17 p)

def part9 (p : Bits) : ℤ :=
  (bif p.bd then part8 p else 0)

def part10 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block16 p)

def part11 (p : Bits) : ℤ :=
  (bif p.bd then 0 else part10 p)

def part12 (p : Bits) : ℤ :=
  (bif p.ad then part9 p else part11 p)

def part13 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part12 p)

def part14 (p : Bits) : ℤ :=
  block40 p + (bif p.xd then 0 else part13 p)

def part15 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block15 p)

def part16 (p : Bits) : ℤ :=
  (bif p.bd then part15 p else 0)

def part17 (p : Bits) : ℤ :=
  (bif p.ad then part16 p else 0)

def part18 (p : Bits) : ℤ :=
  (bif p.yd then part17 p else 0)

def part19 (p : Bits) : ℤ :=
  block3 p + (bif p.xd then 0 else part18 p)

def part20 (p : Bits) : ℤ :=
  (bif p.bc then part14 p else part19 p)

def part21 (p : Bits) : ℤ :=
  (bif p.cd then block14 p else 0)

def part22 (p : Bits) : ℤ :=
  (bif p.bd then part21 p else 0)

def part23 (p : Bits) : ℤ :=
  (bif p.ad then part22 p else 0)

def part24 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part23 p)

def part25 (p : Bits) : ℤ :=
  block2 p + (bif p.xd then 0 else part24 p)

def part26 (p : Bits) : ℤ :=
  (bif p.bc then 0 else part25 p)

def part27 (p : Bits) : ℤ :=
  (bif p.ac then part20 p else part26 p)

def part28 (p : Bits) : ℤ :=
  (bif p.bc then block32 p else block4 p)

def part29 (p : Bits) : ℤ :=
  (bif p.cd then block18 p else 0)

def part30 (p : Bits) : ℤ :=
  (bif p.bd then 0 else part29 p)

def part31 (p : Bits) : ℤ :=
  (bif p.ad then 0 else part30 p)

def part32 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part31 p)

def part33 (p : Bits) : ℤ :=
  block41 p + (bif p.xd then 0 else part32 p)

def part34 (p : Bits) : ℤ :=
  (bif p.bc then 0 else part33 p)

def part35 (p : Bits) : ℤ :=
  (bif p.ac then part28 p else part34 p)

def part36 (p : Bits) : ℤ :=
  (bif p.yc then part27 p else part35 p)

def part37 (p : Bits) : ℤ :=
  block43 p + (bif p.xc then part7 p else part36 p)

def part38 (p : Bits) : ℤ :=
  (bif p.ab then 0 else part37 p)

def part39 (p : Bits) : ℤ :=
  (bif p.yb then 0 else part38 p)

def part40 (p : Bits) : ℤ :=
  (bif p.cd then block22 p else 0)

def part41 (p : Bits) : ℤ :=
  (bif p.bd then part40 p else 0)

def part42 (p : Bits) : ℤ :=
  (bif p.ad then 0 else part41 p)

def part43 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part42 p)

def part44 (p : Bits) : ℤ :=
  block7 p + (bif p.xd then 0 else part43 p)

def part45 (p : Bits) : ℤ :=
  (bif p.bc then 0 else part44 p)

def part46 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block20 p)

def part47 (p : Bits) : ℤ :=
  (bif p.bd then 0 else part46 p)

def part48 (p : Bits) : ℤ :=
  (bif p.cd then block21 p else block19 p)

def part49 (p : Bits) : ℤ :=
  (bif p.bd then 0 else part48 p)

def part50 (p : Bits) : ℤ :=
  (bif p.ad then part47 p else part49 p)

def part51 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part50 p)

def part52 (p : Bits) : ℤ :=
  block44 p + (bif p.xd then 0 else part51 p)

def part53 (p : Bits) : ℤ :=
  (bif p.bc then 0 else part52 p)

def part54 (p : Bits) : ℤ :=
  (bif p.ac then part45 p else part53 p)

def part55 (p : Bits) : ℤ :=
  (bif p.yc then 0 else part54 p)

def part56 (p : Bits) : ℤ :=
  block37 p + (bif p.xc then 0 else part55 p)

def part57 (p : Bits) : ℤ :=
  (bif p.bc then block42 p else block6 p)

def part58 (p : Bits) : ℤ :=
  (bif p.bc then 0 else block5 p)

def part59 (p : Bits) : ℤ :=
  (bif p.ac then part57 p else part58 p)

def part60 (p : Bits) : ℤ :=
  (bif p.yc then 0 else part59 p)

def part61 (p : Bits) : ℤ :=
  block0 p + (bif p.xc then 0 else part60 p)

def part62 (p : Bits) : ℤ :=
  (bif p.ab then part56 p else part61 p)

def part63 (p : Bits) : ℤ :=
  (bif p.bc then 0 else block10 p)

def part64 (p : Bits) : ℤ :=
  (bif p.ac then part63 p else 0)

def part65 (p : Bits) : ℤ :=
  (bif p.yc then 0 else part64 p)

def part66 (p : Bits) : ℤ :=
  block39 p + (bif p.xc then 0 else part65 p)

def part67 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block25 p)

def part68 (p : Bits) : ℤ :=
  (bif p.bd then part67 p else 0)

def part69 (p : Bits) : ℤ :=
  (bif p.cd then block26 p else 0)

def part70 (p : Bits) : ℤ :=
  (bif p.bd then part69 p else 0)

def part71 (p : Bits) : ℤ :=
  (bif p.ad then part68 p else part70 p)

def part72 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part71 p)

def part73 (p : Bits) : ℤ :=
  block46 p + (bif p.xd then 0 else part72 p)

def part74 (p : Bits) : ℤ :=
  (bif p.bc then block9 p else part73 p)

def part75 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block24 p)

def part76 (p : Bits) : ℤ :=
  (bif p.bd then part75 p else 0)

def part77 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block23 p)

def part78 (p : Bits) : ℤ :=
  (bif p.bd then part77 p else 0)

def part79 (p : Bits) : ℤ :=
  (bif p.ad then part76 p else part78 p)

def part80 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part79 p)

def part81 (p : Bits) : ℤ :=
  block45 p + (bif p.xd then 0 else part80 p)

def part82 (p : Bits) : ℤ :=
  (bif p.bc then block8 p else part81 p)

def part83 (p : Bits) : ℤ :=
  (bif p.ac then part74 p else part82 p)

def part84 (p : Bits) : ℤ :=
  (bif p.yc then 0 else part83 p)

def part85 (p : Bits) : ℤ :=
  block38 p + (bif p.xc then 0 else part84 p)

def part86 (p : Bits) : ℤ :=
  (bif p.ab then part66 p else part85 p)

def part87 (p : Bits) : ℤ :=
  (bif p.yb then part62 p else part86 p)

def part88 (p : Bits) : ℤ :=
  block35 p + (bif p.xb then part39 p else part87 p)

def part89 (p : Bits) : ℤ :=
  (bif p.ya then 0 else part88 p)

def part90 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block31 p)

def part91 (p : Bits) : ℤ :=
  (bif p.bd then part90 p else 0)

def part92 (p : Bits) : ℤ :=
  (bif p.ad then part91 p else 0)

def part93 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part92 p)

def part94 (p : Bits) : ℤ :=
  block12 p + (bif p.xd then 0 else part93 p)

def part95 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block30 p)

def part96 (p : Bits) : ℤ :=
  (bif p.bd then part95 p else 0)

def part97 (p : Bits) : ℤ :=
  (bif p.cd then 0 else block29 p)

def part98 (p : Bits) : ℤ :=
  (bif p.bd then part97 p else 0)

def part99 (p : Bits) : ℤ :=
  (bif p.ad then part96 p else part98 p)

def part100 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part99 p)

def part101 (p : Bits) : ℤ :=
  block11 p + (bif p.xd then 0 else part100 p)

def part102 (p : Bits) : ℤ :=
  (bif p.bc then part94 p else part101 p)

def part103 (p : Bits) : ℤ :=
  (bif p.cd then block28 p else block27 p)

def part104 (p : Bits) : ℤ :=
  (bif p.bd then part103 p else 0)

def part105 (p : Bits) : ℤ :=
  (bif p.ad then part104 p else 0)

def part106 (p : Bits) : ℤ :=
  (bif p.yd then 0 else part105 p)

def part107 (p : Bits) : ℤ :=
  block47 p + (bif p.xd then 0 else part106 p)

def part108 (p : Bits) : ℤ :=
  (bif p.bc then 0 else part107 p)

def part109 (p : Bits) : ℤ :=
  (bif p.ac then part102 p else part108 p)

def part110 (p : Bits) : ℤ :=
  (bif p.yc then 0 else part109 p)

def part111 (p : Bits) : ℤ :=
  block34 p + (bif p.xc then 0 else part110 p)

def part112 (p : Bits) : ℤ :=
  (bif p.ab then block1 p else part111 p)

def part113 (p : Bits) : ℤ :=
  (bif p.yb then 0 else part112 p)

def part114 (p : Bits) : ℤ :=
  block33 p + (bif p.xb then 0 else part113 p)

def part115 (p : Bits) : ℤ :=
  (bif p.ya then 0 else part114 p)

def score (p : Bits) : ℤ :=
  block36 p + (bif p.xa then part89 p else part115 p)

end FiveFlag

namespace FiveFlag

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

variable {f g : Bits → ℤ}

lemma SafeWhen.cut (P Q : Bits → Bool) (hf : SafeWhen G x y (fun p => P p && Q p) f)
    (hg : SafeWhen G x y (fun p => P p && !Q p) g) :
    SafeWhen G x y P (fun p => bif Q p then f p else g p) := by
  unfold SafeWhen at *
  have eq : (fun p => if P p then (bif Q p then f p else g p) else 0) =
      fun p => (if P p && Q p then f p else 0) + (if P p && !Q p then g p else 0) := by
    funext p
    cases hx : P p <;> cases hy : Q p <;> simp
  rw [eq]
  exact hf.add hg

lemma SafeWhen.skip (P : Bits → Bool) : SafeWhen G x y P (fun _ => 0) := by
  simp [SafeWhen, Safe]

lemma SafeWhen.finish (hf : SafeWhen G x y (fun _ => true) f) : Safe G x y f := by
  simpa [SafeWhen] using hf

lemma term0OK (D : Data G x y) : SafeWhen G x y pref0 term0 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    582072241980358652854272 _  (edgeRestXYOK D)

lemma term1OK (D : Data G x y) : SafeWhen G x y pref1 term1 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    4299598059882877668032512 _  (edgeRestXYOK D)

lemma term2OK (D : Data G x y) : SafeWhen G x y pref2 term2 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && !(arc G a c) && !(arc G b c))
    707229567471491242524672 _  (triRestOK D a b c)

lemma term3OK (D : Data G x y) : SafeWhen G x y pref3 term3 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    1681444717505337362481152 _  (edgeRestXYOK D)

lemma term4OK (D : Data G x y) : SafeWhen G x y pref3 term4 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    543328874068946788024320 _  (edgeRestOK D x a)

lemma term5OK (D : Data G x y) : SafeWhen G x y pref3 term5 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    21080820815210193430249472 _  (triRestOK D y a b)

lemma term6OK (D : Data G x y) : SafeWhen G x y pref4 term6 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    322295493193007646625497088 _  (triRestOK D y a b)

lemma term7OK (D : Data G x y) : SafeWhen G x y pref5 term7 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    9317220033751997558554624 _  (triRestOK D a b c)

lemma term8OK (D : Data G x y) : SafeWhen G x y pref6 term8 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    9244125367912375374577664 _  (edgeRestXYOK D)

lemma term9OK (D : Data G x y) : SafeWhen G x y pref7 term9 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    112208075799625210003456 _  (edgeRestOK D y b)

lemma term10OK (D : Data G x y) : SafeWhen G x y pref8 term10 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    320514654929528333271040000 _  (triRestOK D y a b)

lemma term11OK (D : Data G x y) : SafeWhen G x y pref9 term11 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    16953891816905954037858304 _  (edgeRestXYOK D)

lemma term12OK (D : Data G x y) : SafeWhen G x y pref10 term12 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    6148013829142724692934656 _  (edgeRestXYOK D)

lemma term13OK (D : Data G x y) : SafeWhen G x y pref11 term13 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    778424142471030842064896 _  (inside3OK D y a b)

lemma term14OK (D : Data G x y) : SafeWhen G x y pref11 term14 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    14186685956854239834669056 _  (triRestOK D y a b)

lemma term15OK (D : Data G x y) : SafeWhen G x y pref12 term15 := by
  refine safe2 (fun a b c => ?_)
  exact gate20 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    10020746296279699050987520 _  (inside3OK D y a b)

lemma term16OK (D : Data G x y) : SafeWhen G x y pref13 term16 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && (arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && (arc G c d))
    133405630015201350485278720 _  (lowRootOK D)

lemma term17OK (D : Data G x y) : SafeWhen G x y pref14 term17 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && (arc G c d))
    3292357429327000546312192 _  (lowRootOK D)

lemma term18OK (D : Data G x y) : SafeWhen G x y pref15 term18 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && (arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    22479007828847947186962432 _  (lowRootOK D)

lemma term19OK (D : Data G x y) : SafeWhen G x y pref16 term19 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && !(arc G b d) && !(arc G c d))
    63213099208944461310590976 _  (lowRootOK D)

lemma term20OK (D : Data G x y) : SafeWhen G x y pref17 term20 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    90985786559232658678743040 _  (lowRootOK D)

lemma term21OK (D : Data G x y) : SafeWhen G x y pref18 term21 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && !(arc G b d) && (arc G c d))
    76777740421606220287180800 _  (lowRootOK D)

lemma term22OK (D : Data G x y) : SafeWhen G x y pref19 term22 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && !(arc G b d) && !(arc G c d))
    26794716123750471760347136 _  (lowRootOK D)

lemma term23OK (D : Data G x y) : SafeWhen G x y pref20 term23 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && !(arc G b d) && !(arc G c d))
    134865078247522536515436544 _  (cover3OK D y c d)

lemma term24OK (D : Data G x y) : SafeWhen G x y pref21 term24 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && !(arc G b d) && (arc G c d))
    118067213304150498140487680 _  (lowRootOK D)

lemma term25OK (D : Data G x y) : SafeWhen G x y pref22 term25 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && (arc G c d))
    185880215855559786593517568 _  (lowRootOK D)

lemma term26OK (D : Data G x y) : SafeWhen G x y pref23 term26 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && !(arc G c d))
    72646774746777014033711104 _  (lowRootOK D)

lemma term27OK (D : Data G x y) : SafeWhen G x y pref23 term27 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && !(arc G c d))
    321202300335470203017101312 _  (cover3OK D y b c)

lemma term28OK (D : Data G x y) : SafeWhen G x y pref23 term28 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && !(arc G c d))
    774114745826254795919327232 _  (cover3OK D x b c)

lemma term29OK (D : Data G x y) : SafeWhen G x y pref24 term29 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    535027587203475987912196096 _  (cover3OK D x c d)

lemma term30OK (D : Data G x y) : SafeWhen G x y pref25 term30 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    5231505686773624784296083456 _  (cover3OK D y b c)

lemma term31OK (D : Data G x y) : SafeWhen G x y pref25 term31 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    2067171169354513403154006016 _  (cover3OK D x b c)

lemma term32OK (D : Data G x y) : SafeWhen G x y pref26 term32 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && (arc G c d))
    398661443349936228014227456 _  (lowRootOK D)

lemma term33OK (D : Data G x y) : SafeWhen G x y pref26 term33 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && (arc G c d))
    2516353736016445070909636608 _  (cover3OK D x b c)

lemma term34OK (D : Data G x y) : SafeWhen G x y pref27 term34 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    1301530082171035262572822528 _  (lowRootOK D)

lemma term35OK (D : Data G x y) : SafeWhen G x y pref27 term35 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    2349810248884454803321651200 _  (cover3OK D y a c)

lemma term36OK (D : Data G x y) : SafeWhen G x y pref28 term36 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && (arc G c d))
    1418492184249537849183961088 _  (lowRootOK D)

lemma term37OK (D : Data G x y) : SafeWhen G x y pref29 term37 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && !(arc G a d) && (arc G b d) && !(arc G c d))
    168136367075942525548101632 _  (lowRootOK D)

lemma term38OK (D : Data G x y) : SafeWhen G x y pref30 term38 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    3018334381210079337551757312 _  (lowRootOK D)

lemma term39OK (D : Data G x y) : SafeWhen G x y pref30 term39 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    9166691734858832464891084800 _  (cover3OK D y a b)

lemma term40OK (D : Data G x y) : SafeWhen G x y pref30 term40 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    3709680576385323688506949632 _  (cover3OK D y b c)

lemma term41OK (D : Data G x y) : SafeWhen G x y pref31 term41 := by
  refine safe1 (fun a b c d => ?_)
  exact gate10 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c) && !(arc G x d) && !(arc G y d) && (arc G a d) && (arc G b d) && !(arc G c d))
    1260371384996589569218445312 _  (lowRootOK D)

lemma term42OK (_D : Data G x y) : SafeWhen G x y pref32 term42 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    13684550776725590016 (fun d => (vec42 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term43OK (_D : Data G x y) : SafeWhen G x y pref10 term43 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    13228558036527964160 (fun d => (vec43 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term44OK (_D : Data G x y) : SafeWhen G x y pref11 term44 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    29564883202911596544 (fun d => (vec44 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term45OK (D : Data G x y) : SafeWhen G x y pref33 term45 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    162393495557521920 _ (fun d => (vec45 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term46OK (D : Data G x y) : SafeWhen G x y pref34 term46 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    7485095760500008960 _ (fun d => (vec46 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term47OK (D : Data G x y) : SafeWhen G x y pref1 term47 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    11875988028238364672 _ (fun d => (vec47 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term48OK (D : Data G x y) : SafeWhen G x y pref1 term48 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    23808941383989104 _ (fun d => (vec48 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term49OK (_D : Data G x y) : SafeWhen G x y pref8 term49 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    50315253392133988352 (fun d => (vec49 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term50OK (_D : Data G x y) : SafeWhen G x y pref10 term50 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    31032343148382289920 (fun d => (vec50 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term51OK (D : Data G x y) : SafeWhen G x y pref35 term51 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    69271038460393568 _ (fun d => (vec51 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term52OK (D : Data G x y) : SafeWhen G x y pref33 term52 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    59282265241412800 _ (fun d => (vec52 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term53OK (D : Data G x y) : SafeWhen G x y pref33 term53 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    144931120999263680 _ (fun d => (vec53 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term54OK (D : Data G x y) : SafeWhen G x y pref33 term54 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    278773890341649632 _ (fun d => (vec54 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term55OK (D : Data G x y) : SafeWhen G x y pref34 term55 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    329072570750433856 _ (fun d => (vec55 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term56OK (D : Data G x y) : SafeWhen G x y pref34 term56 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    2295962175470606592 _ (fun d => (vec56 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term57OK (D : Data G x y) : SafeWhen G x y pref1 term57 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    93571094525108656 _ (fun d => (vec57 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term58OK (_D : Data G x y) : SafeWhen G x y pref8 term58 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    16455615601666314240 (fun d => (vec58 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term59OK (_D : Data G x y) : SafeWhen G x y pref11 term59 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2216624646299461120 (fun d => (vec59 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term60OK (_D : Data G x y) : SafeWhen G x y pref12 term60 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    50510671334584197120 (fun d => (vec60 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term61OK (_D : Data G x y) : SafeWhen G x y pref36 term61 := by
  refine safe4 (fun a => ?_)
  exact gate02 (true)
    97046687581276336 (fun b c => (vec61 (arc G x b) (arc G y b) (arc G x c) (arc G y c) (arc G b c)))

lemma term62OK (D : Data G x y) : SafeWhen G x y pref33 term62 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    37808107780790776 _ (fun d => (vec62 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term63OK (_D : Data G x y) : SafeWhen G x y pref37 term63 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    41320163542673928 (fun d => (vec63 (arc G x d) (arc G y d) (arc G a d) (arc G b d)))

lemma term64OK (_D : Data G x y) : SafeWhen G x y pref10 term64 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    143691232854976331776 (fun d => (vec64 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term65OK (_D : Data G x y) : SafeWhen G x y pref12 term65 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    22050480582988242944 (fun d => (vec65 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term66OK (D : Data G x y) : SafeWhen G x y pref35 term66 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    29813067186943220 _ (fun d => (vec66 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term67OK (D : Data G x y) : SafeWhen G x y pref35 term67 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    2387007278007476 _ (fun d => (vec67 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term68OK (_D : Data G x y) : SafeWhen G x y pref8 term68 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    10209892050376781824 (fun d => (vec68 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term69OK (_D : Data G x y) : SafeWhen G x y pref11 term69 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2088424298920670720 (fun d => (vec69 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term70OK (_D : Data G x y) : SafeWhen G x y pref12 term70 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    56249598117717860352 (fun d => (vec70 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term71OK (_D : Data G x y) : SafeWhen G x y pref12 term71 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    2334602278009222656 (fun d => (vec71 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term72OK (D : Data G x y) : SafeWhen G x y pref38 term72 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    1571099249789711616 _ (fun d => (vec72 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term73OK (D : Data G x y) : SafeWhen G x y pref39 term73 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    73385001554396096 _ (fun d => (vec73 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D x a)
  exact v

lemma term74OK (D : Data G x y) : SafeWhen G x y pref34 term74 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    10620917562740226 _ (fun d => (vec74 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term75OK (D : Data G x y) : SafeWhen G x y pref34 term75 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    112791140331202560 _ (fun d => (vec75 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term76OK (_D : Data G x y) : SafeWhen G x y pref40 term76 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    9736256010203607040 (fun d => (vec76 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term77OK (_D : Data G x y) : SafeWhen G x y pref41 term77 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    4297378820248068096 (fun d => (vec77 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term78OK (_D : Data G x y) : SafeWhen G x y pref42 term78 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    3605030698823831552 (fun d => (vec78 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term79OK (_D : Data G x y) : SafeWhen G x y pref33 term79 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    1150239139255133952 (fun b c => (vec79 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term80OK (D : Data G x y) : SafeWhen G x y pref35 term80 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    39082426279747768 _ (fun d => (vec80 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term81OK (D : Data G x y) : SafeWhen G x y pref35 term81 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    3053776121154608 _ (fun d => (vec81 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term82OK (D : Data G x y) : SafeWhen G x y pref33 term82 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    229019371470325408 _ (fun d => (vec82 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term83OK (D : Data G x y) : SafeWhen G x y pref33 term83 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    240686797206905856 _ (fun d => (vec83 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D y)
  exact v

lemma term84OK (D : Data G x y) : SafeWhen G x y pref37 term84 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    449970721428688448 _ (fun d => (vec84 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term85OK (_D : Data G x y) : SafeWhen G x y pref6 term85 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    1140006970985417728 (fun d => (vec85 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term86OK (_D : Data G x y) : SafeWhen G x y pref42 term86 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    17017421379308087296 (fun d => (vec86 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term87OK (_D : Data G x y) : SafeWhen G x y pref9 term87 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    35741146794558013440 (fun d => (vec87 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term88OK (_D : Data G x y) : SafeWhen G x y pref11 term88 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2897885678535589888 (fun d => (vec88 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term89OK (_D : Data G x y) : SafeWhen G x y pref33 term89 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    9679387464509714432 (fun b c => (vec89 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term90OK (D : Data G x y) : SafeWhen G x y pref33 term90 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    2640104800130403840 _ (fun d => (vec90 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term91OK (D : Data G x y) : SafeWhen G x y pref43 term91 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    26836076445709700 _ (fun d => (vec91 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term92OK (D : Data G x y) : SafeWhen G x y pref38 term92 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    60212755549709872 _ (fun d => (vec92 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term93OK (D : Data G x y) : SafeWhen G x y pref38 term93 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    7170066994665311232 _ (fun d => (vec93 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term94OK (D : Data G x y) : SafeWhen G x y pref39 term94 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    46480774747718440 _ (fun d => (vec94 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term95OK (_D : Data G x y) : SafeWhen G x y pref42 term95 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    2240181682567798528 (fun d => (vec95 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term96OK (D : Data G x y) : SafeWhen G x y pref43 term96 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    37458398393555608 _ (fun d => (vec96 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term97OK (D : Data G x y) : SafeWhen G x y pref38 term97 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    101010910512746944 _ (fun d => (vec97 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term98OK (D : Data G x y) : SafeWhen G x y pref39 term98 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    467345911379600320 _ (fun d => (vec98 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term99OK (D : Data G x y) : SafeWhen G x y pref39 term99 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    866442530176874496 _ (fun d => (vec99 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term100OK (D : Data G x y) : SafeWhen G x y pref34 term100 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    19121717325868326912 _ (fun d => (vec100 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term101OK (D : Data G x y) : SafeWhen G x y pref1 term101 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    12430073527168315392 _ (fun d => (vec101 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term102OK (_D : Data G x y) : SafeWhen G x y pref3 term102 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    72328528492583536 (fun d => (vec102 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term103OK (_D : Data G x y) : SafeWhen G x y pref44 term103 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    9267463575224320000 (fun d => (vec103 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term104OK (_D : Data G x y) : SafeWhen G x y pref9 term104 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    33240934140801286144 (fun d => (vec104 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term105OK (_D : Data G x y) : SafeWhen G x y pref9 term105 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    13655661326936414208 (fun d => (vec105 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term106OK (_D : Data G x y) : SafeWhen G x y pref35 term106 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    1202177686405572608 (fun b c => (vec106 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term107OK (D : Data G x y) : SafeWhen G x y pref33 term107 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    855340144150322688 _ (fun d => (vec107 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D y)
  exact v

lemma term108OK (D : Data G x y) : SafeWhen G x y pref33 term108 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    22014672104454416 _ (fun d => (vec108 (arc G x d) (arc G y d) (arc G a d))) (inside2OK D y a)
  exact v

lemma term109OK (D : Data G x y) : SafeWhen G x y pref43 term109 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    89781466312569168 _ (fun d => (vec109 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term110OK (D : Data G x y) : SafeWhen G x y pref43 term110 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    312464451190044928 _ (fun d => (vec110 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term111OK (D : Data G x y) : SafeWhen G x y pref37 term111 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    1490466959112184576 _ (fun d => (vec111 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term112OK (D : Data G x y) : SafeWhen G x y pref38 term112 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    125292064127751856 _ (fun d => (vec112 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term113OK (D : Data G x y) : SafeWhen G x y pref38 term113 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3343505673368236032 _ (fun d => (vec113 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term114OK (D : Data G x y) : SafeWhen G x y pref39 term114 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    110104931112134960 _ (fun d => (vec114 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term115OK (D : Data G x y) : SafeWhen G x y pref39 term115 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1074583201779849600 _ (fun d => (vec115 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term116OK (D : Data G x y) : SafeWhen G x y pref34 term116 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    14838460971396888 _ (fun d => (vec116 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term117OK (D : Data G x y) : SafeWhen G x y pref1 term117 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1858580480477651968 _ (fun d => (vec117 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term118OK (_D : Data G x y) : SafeWhen G x y pref40 term118 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    949067604552599552 (fun d => (vec118 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term119OK (_D : Data G x y) : SafeWhen G x y pref44 term119 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    2301165387283757312 (fun d => (vec119 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term120OK (_D : Data G x y) : SafeWhen G x y pref7 term120 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    621094040032787456 (fun d => (vec120 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term121OK (_D : Data G x y) : SafeWhen G x y pref8 term121 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    32976691769387044 (fun d => (vec121 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term122OK (_D : Data G x y) : SafeWhen G x y pref11 term122 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    4157025735638024192 (fun d => (vec122 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term123OK (_D : Data G x y) : SafeWhen G x y pref33 term123 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    2680939205692569088 (fun b c => (vec123 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term124OK (D : Data G x y) : SafeWhen G x y pref35 term124 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    173974959255213824 _ (fun d => (vec124 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D a)
  exact v

lemma term125OK (D : Data G x y) : SafeWhen G x y pref33 term125 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    6494364372145659904 _ (fun d => (vec125 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term126OK (D : Data G x y) : SafeWhen G x y pref37 term126 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    113753374673579088 _ (fun d => (vec126 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D y b)
  exact v

lemma term127OK (D : Data G x y) : SafeWhen G x y pref38 term127 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    107200173484815104 _ (fun d => (vec127 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term128OK (D : Data G x y) : SafeWhen G x y pref39 term128 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    11615943428129400832 _ (fun d => (vec128 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term129OK (D : Data G x y) : SafeWhen G x y pref39 term129 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    58278428511455000 _ (fun d => (vec129 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term130OK (D : Data G x y) : SafeWhen G x y pref39 term130 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1781340308544275968 _ (fun d => (vec130 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D x)
  exact v

lemma term131OK (D : Data G x y) : SafeWhen G x y pref39 term131 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    255473006174803712 _ (fun d => (vec131 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D b)
  exact v

lemma term132OK (D : Data G x y) : SafeWhen G x y pref34 term132 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    143817564647953008 _ (fun d => (vec132 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term133OK (D : Data G x y) : SafeWhen G x y pref1 term133 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    275290021249330592 _ (fun d => (vec133 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term134OK (_D : Data G x y) : SafeWhen G x y pref5 term134 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    2581220788408876544 (fun d => (vec134 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term135OK (_D : Data G x y) : SafeWhen G x y pref6 term135 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    4142311228733284352 (fun d => (vec135 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term136OK (_D : Data G x y) : SafeWhen G x y pref42 term136 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    10494003714980188160 (fun d => (vec136 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term137OK (_D : Data G x y) : SafeWhen G x y pref8 term137 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    32607247458178002944 (fun d => (vec137 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term138OK (_D : Data G x y) : SafeWhen G x y pref35 term138 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    3320292188780330496 (fun b c => (vec138 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term139OK (D : Data G x y) : SafeWhen G x y pref35 term139 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    75096484963172320 _ (fun d => (vec139 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term140OK (D : Data G x y) : SafeWhen G x y pref35 term140 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    34132857730970120 _ (fun d => (vec140 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D a)
  exact v

lemma term141OK (D : Data G x y) : SafeWhen G x y pref0 term141 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    10932001676343132 _ (fun d => (vec141 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term142OK (D : Data G x y) : SafeWhen G x y pref0 term142 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    94420422103608640 _ (fun d => (vec142 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term143OK (D : Data G x y) : SafeWhen G x y pref37 term143 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    517072796106392448 _ (fun d => (vec143 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term144OK (D : Data G x y) : SafeWhen G x y pref37 term144 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    214591732252901344 _ (fun d => (vec144 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term145OK (D : Data G x y) : SafeWhen G x y pref37 term145 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    202944053108851904 _ (fun d => (vec145 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term146OK (D : Data G x y) : SafeWhen G x y pref38 term146 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    398429979343167424 _ (fun d => (vec146 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term147OK (D : Data G x y) : SafeWhen G x y pref39 term147 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    188812711557675072 _ (fun d => (vec147 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term148OK (D : Data G x y) : SafeWhen G x y pref39 term148 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    504695479859115456 _ (fun d => (vec148 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term149OK (D : Data G x y) : SafeWhen G x y pref1 term149 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    694100249872103424 _ (fun d => (vec149 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term150OK (_D : Data G x y) : SafeWhen G x y pref1 term150 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    12491071478232612864 (fun d => (vec150 (arc G x d) (arc G y d) (arc G a d) (arc G b d)))

lemma term151OK (_D : Data G x y) : SafeWhen G x y pref8 term151 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    5176704752930947072 (fun d => (vec151 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term152OK (_D : Data G x y) : SafeWhen G x y pref9 term152 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    25390818634291646464 (fun d => (vec152 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term153OK (_D : Data G x y) : SafeWhen G x y pref9 term153 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    4555517599289715712 (fun d => (vec153 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term154OK (_D : Data G x y) : SafeWhen G x y pref11 term154 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    19299790167185268736 (fun d => (vec154 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term155OK (_D : Data G x y) : SafeWhen G x y pref11 term155 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    17240974909877252096 (fun d => (vec155 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term156OK (_D : Data G x y) : SafeWhen G x y pref35 term156 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    424782656627839744 (fun b c => (vec156 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term157OK (_D : Data G x y) : SafeWhen G x y pref35 term157 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    3063078232411984896 (fun b c => (vec157 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term158OK (_D : Data G x y) : SafeWhen G x y pref33 term158 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    255211757677790144 (fun b c => (vec158 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term159OK (_D : Data G x y) : SafeWhen G x y pref33 term159 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    1176861998242926080 (fun b c => (vec159 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term160OK (_D : Data G x y) : SafeWhen G x y pref33 term160 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    2728610110417611776 (fun b c => (vec160 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term161OK (D : Data G x y) : SafeWhen G x y pref35 term161 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    25856741859453536 _ (fun d => (vec161 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term162OK (D : Data G x y) : SafeWhen G x y pref33 term162 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    2133125024370319360 _ (fun d => (vec162 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D y)
  exact v

lemma term163OK (D : Data G x y) : SafeWhen G x y pref33 term163 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    5337603702706844672 _ (fun d => (vec163 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term164OK (D : Data G x y) : SafeWhen G x y pref37 term164 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    166770205800141216 _ (fun d => (vec164 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D y b)
  exact v

lemma term165OK (D : Data G x y) : SafeWhen G x y pref38 term165 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3549017358549168640 _ (fun d => (vec165 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term166OK (D : Data G x y) : SafeWhen G x y pref38 term166 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    1802468436234763776 _ (fun d => (vec166 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term167OK (D : Data G x y) : SafeWhen G x y pref39 term167 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    119663083409290480 _ (fun d => (vec167 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D x)
  exact v

lemma term168OK (D : Data G x y) : SafeWhen G x y pref39 term168 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    611020989541994880 _ (fun d => (vec168 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term169OK (D : Data G x y) : SafeWhen G x y pref34 term169 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3861087837523039232 _ (fun d => (vec169 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term170OK (D : Data G x y) : SafeWhen G x y pref34 term170 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    21323720837111615488 _ (fun d => (vec170 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term171OK (_D : Data G x y) : SafeWhen G x y pref39 term171 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    788378308328941056 (fun d => (vec171 (arc G x d) (arc G y d) (arc G a d) (arc G b d)))

lemma term172OK (_D : Data G x y) : SafeWhen G x y pref40 term172 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    595414221340818176 (fun d => (vec172 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term173OK (_D : Data G x y) : SafeWhen G x y pref32 term173 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    490622452427634752 (fun d => (vec173 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term174OK (_D : Data G x y) : SafeWhen G x y pref5 term174 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    38864112304720994304 (fun d => (vec174 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term175OK (_D : Data G x y) : SafeWhen G x y pref5 term175 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    618191240269359744 (fun d => (vec175 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term176OK (_D : Data G x y) : SafeWhen G x y pref6 term176 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2738864540579602944 (fun d => (vec176 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term177OK (_D : Data G x y) : SafeWhen G x y pref7 term177 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    1079682901341314816 (fun d => (vec177 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term178OK (_D : Data G x y) : SafeWhen G x y pref45 term178 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    25827622028656091136 (fun d => (vec178 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term179OK (_D : Data G x y) : SafeWhen G x y pref46 term179 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    105421150630690799616 (fun d => (vec179 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term180OK (_D : Data G x y) : SafeWhen G x y pref8 term180 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    2631803109179507712 (fun d => (vec180 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term181OK (_D : Data G x y) : SafeWhen G x y pref9 term181 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    24231098651789418496 (fun d => (vec181 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term182OK (_D : Data G x y) : SafeWhen G x y pref47 term182 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    27935379653075931136 (fun d => (vec182 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term183OK (_D : Data G x y) : SafeWhen G x y pref12 term183 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    17655282580628727808 (fun d => (vec183 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term184OK (_D : Data G x y) : SafeWhen G x y pref33 term184 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    1510414712111383296 (fun b c => (vec184 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term185OK (D : Data G x y) : SafeWhen G x y pref35 term185 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    1159740962742232576 _ (fun d => (vec185 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term186OK (D : Data G x y) : SafeWhen G x y pref35 term186 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    1138096552993246976 _ (fun d => (vec186 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term187OK (D : Data G x y) : SafeWhen G x y pref33 term187 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    1657936542578804736 _ (fun d => (vec187 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D y)
  exact v

lemma term188OK (D : Data G x y) : SafeWhen G x y pref33 term188 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    42919493825063392 _ (fun d => (vec188 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term189OK (D : Data G x y) : SafeWhen G x y pref37 term189 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    844919367945789696 _ (fun d => (vec189 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term190OK (D : Data G x y) : SafeWhen G x y pref38 term190 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    18316504193118824 _ (fun d => (vec190 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term191OK (D : Data G x y) : SafeWhen G x y pref38 term191 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    762402134574358016 _ (fun d => (vec191 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term192OK (D : Data G x y) : SafeWhen G x y pref38 term192 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    149696144564922240 _ (fun d => (vec192 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term193OK (D : Data G x y) : SafeWhen G x y pref38 term193 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    4258227371504835584 _ (fun d => (vec193 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term194OK (D : Data G x y) : SafeWhen G x y pref38 term194 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3277862294314317824 _ (fun d => (vec194 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term195OK (D : Data G x y) : SafeWhen G x y pref39 term195 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1518083600015660544 _ (fun d => (vec195 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term196OK (D : Data G x y) : SafeWhen G x y pref39 term196 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    553218393784829952 _ (fun d => (vec196 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term197OK (D : Data G x y) : SafeWhen G x y pref39 term197 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    2303387834645937 _ (fun d => (vec197 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term198OK (D : Data G x y) : SafeWhen G x y pref39 term198 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    546439336148596544 _ (fun d => (vec198 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term199OK (D : Data G x y) : SafeWhen G x y pref39 term199 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    533551486478076992 _ (fun d => (vec199 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term200OK (D : Data G x y) : SafeWhen G x y pref34 term200 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3147920830673160704 _ (fun d => (vec200 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term201OK (D : Data G x y) : SafeWhen G x y pref34 term201 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    409403653704472000 _ (fun d => (vec201 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term202OK (D : Data G x y) : SafeWhen G x y pref34 term202 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    11286470362774296576 _ (fun d => (vec202 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term203OK (_D : Data G x y) : SafeWhen G x y pref2 term203 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && !(arc G a c) && !(arc G b c))
    20701077122003756 (fun d => (vec203 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term204OK (_D : Data G x y) : SafeWhen G x y pref3 term204 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    1925861274572427776 (fun d => (vec204 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term205OK (_D : Data G x y) : SafeWhen G x y pref4 term205 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    1377807268496791040 (fun d => (vec205 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term206OK (_D : Data G x y) : SafeWhen G x y pref5 term206 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    9659166536619601920 (fun d => (vec206 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term207OK (_D : Data G x y) : SafeWhen G x y pref6 term207 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    7067271040240220160 (fun d => (vec207 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term208OK (_D : Data G x y) : SafeWhen G x y pref6 term208 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2320414138330994688 (fun d => (vec208 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term209OK (_D : Data G x y) : SafeWhen G x y pref44 term209 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    2039829453634735872 (fun d => (vec209 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term210OK (_D : Data G x y) : SafeWhen G x y pref7 term210 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    10220628927536709632 (fun d => (vec210 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term211OK (_D : Data G x y) : SafeWhen G x y pref45 term211 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    33736972259956998144 (fun d => (vec211 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term212OK (_D : Data G x y) : SafeWhen G x y pref46 term212 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    14384769293771081728 (fun d => (vec212 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term213OK (_D : Data G x y) : SafeWhen G x y pref8 term213 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    937606526177840384 (fun d => (vec213 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term214OK (_D : Data G x y) : SafeWhen G x y pref9 term214 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    58664739924571160576 (fun d => (vec214 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term215OK (_D : Data G x y) : SafeWhen G x y pref10 term215 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    10588736524050270208 (fun d => (vec215 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term216OK (_D : Data G x y) : SafeWhen G x y pref35 term216 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    680367856485243648 (fun b c => (vec216 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term217OK (_D : Data G x y) : SafeWhen G x y pref35 term217 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    881969059787482240 (fun b c => (vec217 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term218OK (_D : Data G x y) : SafeWhen G x y pref33 term218 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    31147589569479692 (fun b c => (vec218 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term219OK (_D : Data G x y) : SafeWhen G x y pref33 term219 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    5666087648349911040 (fun b c => (vec219 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term220OK (D : Data G x y) : SafeWhen G x y pref35 term220 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a))
    1133085881555733120 _ (fun d => (vec220 (arc G x d) (arc G y d) (arc G a d))) (edgeMaxOK D x a)
  exact v

lemma term221OK (D : Data G x y) : SafeWhen G x y pref35 term221 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    9915065569917046 _ (fun d => (vec221 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term222OK (D : Data G x y) : SafeWhen G x y pref35 term222 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    7129717405215986 _ (fun d => (vec222 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term223OK (D : Data G x y) : SafeWhen G x y pref33 term223 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    422925722492567168 _ (fun d => (vec223 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D a)
  exact v

lemma term224OK (D : Data G x y) : SafeWhen G x y pref33 term224 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    215077590372186336 _ (fun d => (vec224 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D a)
  exact v

lemma term225OK (D : Data G x y) : SafeWhen G x y pref33 term225 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    6342185857643614208 _ (fun d => (vec225 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term226OK (D : Data G x y) : SafeWhen G x y pref0 term226 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    552882382533968832 _ (fun d => (vec226 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D y b)
  exact v

lemma term227OK (D : Data G x y) : SafeWhen G x y pref0 term227 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    65669827473541904 _ (fun d => (vec227 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term228OK (D : Data G x y) : SafeWhen G x y pref38 term228 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    61284625368609480 _ (fun d => (vec228 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term229OK (D : Data G x y) : SafeWhen G x y pref38 term229 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    7900373371315129344 _ (fun d => (vec229 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term230OK (D : Data G x y) : SafeWhen G x y pref39 term230 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    75830452716013344 _ (fun d => (vec230 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term231OK (D : Data G x y) : SafeWhen G x y pref39 term231 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    44521382015740864 _ (fun d => (vec231 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term232OK (D : Data G x y) : SafeWhen G x y pref34 term232 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    158852805719558592 _ (fun d => (vec232 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term233OK (D : Data G x y) : SafeWhen G x y pref34 term233 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    16783142196052271104 _ (fun d => (vec233 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term234OK (D : Data G x y) : SafeWhen G x y pref1 term234 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1378603692106555392 _ (fun d => (vec234 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term235OK (_D : Data G x y) : SafeWhen G x y pref2 term235 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && !(arc G a c) && !(arc G b c))
    3373757194723392000 (fun d => (vec235 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term236OK (_D : Data G x y) : SafeWhen G x y pref3 term236 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    2127128773200802560 (fun d => (vec236 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term237OK (_D : Data G x y) : SafeWhen G x y pref40 term237 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    1562742872902182144 (fun d => (vec237 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term238OK (_D : Data G x y) : SafeWhen G x y pref4 term238 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    18176743669504653312 (fun d => (vec238 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term239OK (_D : Data G x y) : SafeWhen G x y pref5 term239 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    10552682361451939840 (fun d => (vec239 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term240OK (_D : Data G x y) : SafeWhen G x y pref6 term240 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    9726819579556190208 (fun d => (vec240 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term241OK (_D : Data G x y) : SafeWhen G x y pref6 term241 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    11756483843537704960 (fun d => (vec241 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term242OK (_D : Data G x y) : SafeWhen G x y pref42 term242 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    54339636711466852352 (fun d => (vec242 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term243OK (_D : Data G x y) : SafeWhen G x y pref44 term243 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    3588506335162579968 (fun d => (vec243 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term244OK (_D : Data G x y) : SafeWhen G x y pref44 term244 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    15176435351355195392 (fun d => (vec244 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term245OK (_D : Data G x y) : SafeWhen G x y pref7 term245 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    1265244985086231296 (fun d => (vec245 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term246OK (_D : Data G x y) : SafeWhen G x y pref45 term246 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    33389567949859647488 (fun d => (vec246 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term247OK (_D : Data G x y) : SafeWhen G x y pref8 term247 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    3876454406565990912 (fun d => (vec247 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term248OK (_D : Data G x y) : SafeWhen G x y pref9 term248 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    51768756423009935360 (fun d => (vec248 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term249OK (_D : Data G x y) : SafeWhen G x y pref10 term249 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    16293830819800942592 (fun d => (vec249 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term250OK (_D : Data G x y) : SafeWhen G x y pref12 term250 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    12691102451569100800 (fun d => (vec250 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term251OK (_D : Data G x y) : SafeWhen G x y pref36 term251 := by
  refine safe4 (fun a => ?_)
  exact gate02 (true)
    318619232496172800 (fun b c => (vec251 (arc G x b) (arc G y b) (arc G x c) (arc G y c) (arc G b c)))

lemma term252OK (_D : Data G x y) : SafeWhen G x y pref35 term252 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    1688214681370042112 (fun b c => (vec252 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term253OK (_D : Data G x y) : SafeWhen G x y pref35 term253 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    1751511648235262720 (fun b c => (vec253 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term254OK (_D : Data G x y) : SafeWhen G x y pref35 term254 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    671681101285060736 (fun b c => (vec254 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term255OK (_D : Data G x y) : SafeWhen G x y pref35 term255 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    1834496308157230080 (fun b c => (vec255 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term256OK (_D : Data G x y) : SafeWhen G x y pref33 term256 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    1535233250671941376 (fun b c => (vec256 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term257OK (_D : Data G x y) : SafeWhen G x y pref33 term257 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    955727665349642752 (fun b c => (vec257 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term258OK (_D : Data G x y) : SafeWhen G x y pref33 term258 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    9438419219206440960 (fun b c => (vec258 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term259OK (_D : Data G x y) : SafeWhen G x y pref33 term259 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    5357420449349562368 (fun b c => (vec259 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term260OK (D : Data G x y) : SafeWhen G x y pref35 term260 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    23540793983860792 _ (fun d => (vec260 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term261OK (D : Data G x y) : SafeWhen G x y pref35 term261 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    29215542078868992 _ (fun d => (vec261 (arc G x d) (arc G y d) (arc G a d))) (edgeRestOK D x a)
  exact v

lemma term262OK (D : Data G x y) : SafeWhen G x y pref33 term262 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    190909697463581216 _ (fun d => (vec262 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term263OK (D : Data G x y) : SafeWhen G x y pref33 term263 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    152303862398045984 _ (fun d => (vec263 (arc G x d) (arc G y d) (arc G a d))) (smallRest1OK D a)
  exact v

lemma term264OK (D : Data G x y) : SafeWhen G x y pref33 term264 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    587994842649779328 _ (fun d => (vec264 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term265OK (D : Data G x y) : SafeWhen G x y pref43 term265 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    86945744921179520 _ (fun d => (vec265 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term266OK (D : Data G x y) : SafeWhen G x y pref0 term266 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    99524538847990864 _ (fun d => (vec266 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term267OK (D : Data G x y) : SafeWhen G x y pref0 term267 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    65014884226398888 _ (fun d => (vec267 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term268OK (D : Data G x y) : SafeWhen G x y pref37 term268 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    467968254308863936 _ (fun d => (vec268 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term269OK (D : Data G x y) : SafeWhen G x y pref37 term269 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    162048472136873600 _ (fun d => (vec269 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term270OK (D : Data G x y) : SafeWhen G x y pref37 term270 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    96774049703124368 _ (fun d => (vec270 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term271OK (D : Data G x y) : SafeWhen G x y pref38 term271 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    2302370232319354880 _ (fun d => (vec271 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D x a)
  exact v

lemma term272OK (D : Data G x y) : SafeWhen G x y pref38 term272 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    298351288171842496 _ (fun d => (vec272 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term273OK (D : Data G x y) : SafeWhen G x y pref38 term273 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    272686985613194848 _ (fun d => (vec273 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term274OK (D : Data G x y) : SafeWhen G x y pref38 term274 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    522259665089900672 _ (fun d => (vec274 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term275OK (D : Data G x y) : SafeWhen G x y pref38 term275 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    415448032990030784 _ (fun d => (vec275 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term276OK (D : Data G x y) : SafeWhen G x y pref38 term276 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    2410502626440595456 _ (fun d => (vec276 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term277OK (D : Data G x y) : SafeWhen G x y pref39 term277 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1063979418716257536 _ (fun d => (vec277 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D x)
  exact v

lemma term278OK (D : Data G x y) : SafeWhen G x y pref39 term278 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    66457141092826008 _ (fun d => (vec278 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term279OK (D : Data G x y) : SafeWhen G x y pref39 term279 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    96716974941179200 _ (fun d => (vec279 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term280OK (D : Data G x y) : SafeWhen G x y pref39 term280 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    111574348950836976 _ (fun d => (vec280 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term281OK (D : Data G x y) : SafeWhen G x y pref39 term281 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    63701583239288240 _ (fun d => (vec281 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term282OK (D : Data G x y) : SafeWhen G x y pref34 term282 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    490262860057555008 _ (fun d => (vec282 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term283OK (D : Data G x y) : SafeWhen G x y pref34 term283 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    1204973776049776640 _ (fun d => (vec283 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term284OK (D : Data G x y) : SafeWhen G x y pref1 term284 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1489535438809459968 _ (fun d => (vec284 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term285OK (_D : Data G x y) : SafeWhen G x y pref2 term285 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && !(arc G a c) && !(arc G b c))
    3120066726803039744 (fun d => (vec285 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term286OK (_D : Data G x y) : SafeWhen G x y pref3 term286 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    9470647836327800832 (fun d => (vec286 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term287OK (_D : Data G x y) : SafeWhen G x y pref4 term287 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    15433186285297512448 (fun d => (vec287 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term288OK (_D : Data G x y) : SafeWhen G x y pref5 term288 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    11665312380978307072 (fun d => (vec288 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term289OK (_D : Data G x y) : SafeWhen G x y pref6 term289 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2342317489875210752 (fun d => (vec289 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term290OK (_D : Data G x y) : SafeWhen G x y pref44 term290 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    856161909908553856 (fun d => (vec290 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term291OK (_D : Data G x y) : SafeWhen G x y pref44 term291 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    11456227285229293568 (fun d => (vec291 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term292OK (_D : Data G x y) : SafeWhen G x y pref7 term292 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    15368539663448178688 (fun d => (vec292 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term293OK (_D : Data G x y) : SafeWhen G x y pref45 term293 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    7936314034157700096 (fun d => (vec293 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term294OK (_D : Data G x y) : SafeWhen G x y pref8 term294 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    22443141820745797632 (fun d => (vec294 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term295OK (_D : Data G x y) : SafeWhen G x y pref8 term295 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    11321512472606445568 (fun d => (vec295 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term296OK (_D : Data G x y) : SafeWhen G x y pref10 term296 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    4113216702116617728 (fun d => (vec296 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term297OK (_D : Data G x y) : SafeWhen G x y pref47 term297 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    13678467865162233856 (fun d => (vec297 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term298OK (_D : Data G x y) : SafeWhen G x y pref11 term298 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    20253148589603733504 (fun d => (vec298 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term299OK (_D : Data G x y) : SafeWhen G x y pref12 term299 := by
  refine safe2 (fun a b c => ?_)
  exact gate01 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    14658430265790439424 (fun d => (vec299 (arc G x d) (arc G y d) (arc G a d) (arc G b d) (arc G c d)))

lemma term300OK (_D : Data G x y) : SafeWhen G x y pref36 term300 := by
  refine safe4 (fun a => ?_)
  exact gate02 (true)
    832356269470756480 (fun b c => (vec300 (arc G x b) (arc G y b) (arc G x c) (arc G y c) (arc G b c)))

lemma term301OK (_D : Data G x y) : SafeWhen G x y pref35 term301 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    4517201294645492224 (fun b c => (vec301 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term302OK (_D : Data G x y) : SafeWhen G x y pref35 term302 := by
  refine safe4 (fun a => ?_)
  exact gate02 ((arc G x a) && !(arc G y a))
    1201470324627571456 (fun b c => (vec302 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term303OK (_D : Data G x y) : SafeWhen G x y pref33 term303 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    1647522802347191808 (fun b c => (vec303 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term304OK (_D : Data G x y) : SafeWhen G x y pref33 term304 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    163712985971806304 (fun b c => (vec304 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term305OK (_D : Data G x y) : SafeWhen G x y pref33 term305 := by
  refine safe4 (fun a => ?_)
  exact gate02 (!(arc G x a) && !(arc G y a))
    195373690249304832 (fun b c => (vec305 (arc G x b) (arc G y b) (arc G a b) (arc G x c) (arc G y c) (arc G a c) (arc G b c)))

lemma term306OK (D : Data G x y) : SafeWhen G x y pref35 term306 := by
  refine safe4 (fun a => ?_)
  have v := gate21 ((arc G x a) && !(arc G y a))
    47797070999232168 _ (fun d => (vec306 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term307OK (D : Data G x y) : SafeWhen G x y pref33 term307 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    457913575029285568 _ (fun d => (vec307 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term308OK (D : Data G x y) : SafeWhen G x y pref33 term308 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    40459561404360072 _ (fun d => (vec308 (arc G x d) (arc G y d) (arc G a d))) (edgeRestXYOK D)
  exact v

lemma term309OK (D : Data G x y) : SafeWhen G x y pref33 term309 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a))
    80935552916794528 _ (fun d => (vec309 (arc G x d) (arc G y d) (arc G a d))) (cover2OK D y a)
  exact v

lemma term310OK (D : Data G x y) : SafeWhen G x y pref33 term310 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    3686585120119140864 _ (fun d => (vec310 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term311OK (D : Data G x y) : SafeWhen G x y pref33 term311 := by
  refine safe4 (fun a => ?_)
  have v := gate21 (!(arc G x a) && !(arc G y a))
    2167118211644899072 _ (fun d => (vec311 (arc G x d) (arc G y d) (arc G a d))) (smallRest2OK D y a)
  exact v

lemma term312OK (D : Data G x y) : SafeWhen G x y pref43 term312 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    1832970425016712448 _ (fun d => (vec312 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D x a)
  exact v

lemma term313OK (D : Data G x y) : SafeWhen G x y pref43 term313 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    52643817758333568 _ (fun d => (vec313 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D x)
  exact v

lemma term314OK (D : Data G x y) : SafeWhen G x y pref0 term314 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    248179186097194624 _ (fun d => (vec314 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term315OK (D : Data G x y) : SafeWhen G x y pref0 term315 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    120650186432353248 _ (fun d => (vec315 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term316OK (D : Data G x y) : SafeWhen G x y pref0 term316 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    447348748500616896 _ (fun d => (vec316 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term317OK (D : Data G x y) : SafeWhen G x y pref0 term317 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    7667587636314806 _ (fun d => (vec317 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term318OK (D : Data G x y) : SafeWhen G x y pref37 term318 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    3028963042199845888 _ (fun d => (vec318 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D y b)
  exact v

lemma term319OK (D : Data G x y) : SafeWhen G x y pref38 term319 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    246363366133421856 _ (fun d => (vec319 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y b)
  exact v

lemma term320OK (D : Data G x y) : SafeWhen G x y pref38 term320 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    162202829899850688 _ (fun d => (vec320 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term321OK (D : Data G x y) : SafeWhen G x y pref38 term321 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    4440269043395527680 _ (fun d => (vec321 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term322OK (D : Data G x y) : SafeWhen G x y pref39 term322 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    2205812737800880896 _ (fun d => (vec322 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (edgeMaxOK D a b)
  exact v

lemma term323OK (D : Data G x y) : SafeWhen G x y pref39 term323 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1155935643964898560 _ (fun d => (vec323 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D y)
  exact v

lemma term324OK (D : Data G x y) : SafeWhen G x y pref39 term324 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    2107986545503700992 _ (fun d => (vec324 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term325OK (D : Data G x y) : SafeWhen G x y pref39 term325 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    350936714064831168 _ (fun d => (vec325 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D x b)
  exact v

lemma term326OK (D : Data G x y) : SafeWhen G x y pref34 term326 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    1614709819878869504 _ (fun d => (vec326 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term327OK (D : Data G x y) : SafeWhen G x y pref34 term327 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    173657281695339328 _ (fun d => (vec327 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D a b)
  exact v

lemma term328OK (D : Data G x y) : SafeWhen G x y pref34 term328 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    6360580352892681216 _ (fun d => (vec328 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover3OK D y a b)
  exact v

lemma term329OK (D : Data G x y) : SafeWhen G x y pref1 term329 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    2025225303065714176 _ (fun d => (vec329 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover1OK D a)
  exact v

lemma term330OK (D : Data G x y) : SafeWhen G x y pref1 term330 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    393025028564055168 _ (fun d => (vec330 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term331OK (D : Data G x y) : SafeWhen G x y pref1 term331 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    2657507320656841728 _ (fun d => (vec331 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

lemma term332OK (D : Data G x y) : SafeWhen G x y pref1 term332 := by
  refine safe3 (fun a b => ?_)
  have v := gate11 (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    544521991398767424 _ (fun d => (vec332 (arc G x d) (arc G y d) (arc G a d) (arc G b d))) (cover2OK D y a)
  exact v

set_option maxHeartbeats 1200000 in
lemma block0OK (D : Data G x y) : SafeWhen G x y pref0 block0 := by
  exact ((((term0OK D).add (term141OK D)).add ((term142OK D).add ((term226OK D).add (term227OK D)))).add (((term266OK D).add ((term267OK D).add (term314OK D))).add ((term315OK D).add ((term316OK D).add (term317OK D)))))

set_option maxHeartbeats 1200000 in
lemma block1OK (D : Data G x y) : SafeWhen G x y pref1 block1 := by
  exact ((((term1OK D).add ((term47OK D).add (term48OK D))).add (((term57OK D).add (term101OK D)).add ((term117OK D).add (term133OK D)))).add ((((term149OK D).add (term150OK D)).add ((term234OK D).add (term284OK D))).add (((term329OK D).add (term330OK D)).add ((term331OK D).add (term332OK D)))))

set_option maxHeartbeats 1200000 in
lemma block2OK (D : Data G x y) : SafeWhen G x y pref2 block2 := by
  exact (((term2OK D).add (term203OK D)).add ((term235OK D).add (term285OK D)))

set_option maxHeartbeats 1200000 in
lemma block3OK (D : Data G x y) : SafeWhen G x y pref3 block3 := by
  exact (((term3OK D).add ((term4OK D).add (term5OK D))).add (((term102OK D).add (term204OK D)).add ((term236OK D).add (term286OK D))))

set_option maxHeartbeats 1200000 in
lemma block4OK (D : Data G x y) : SafeWhen G x y pref4 block4 := by
  exact (((term6OK D).add (term205OK D)).add ((term238OK D).add (term287OK D)))

set_option maxHeartbeats 1200000 in
lemma block5OK (D : Data G x y) : SafeWhen G x y pref5 block5 := by
  exact (((term7OK D).add ((term134OK D).add (term174OK D))).add (((term175OK D).add (term206OK D)).add ((term239OK D).add (term288OK D))))

set_option maxHeartbeats 1200000 in
lemma block6OK (D : Data G x y) : SafeWhen G x y pref6 block6 := by
  exact ((((term8OK D).add (term85OK D)).add ((term135OK D).add (term176OK D))).add (((term207OK D).add (term208OK D)).add ((term240OK D).add ((term241OK D).add (term289OK D)))))

set_option maxHeartbeats 1200000 in
lemma block7OK (D : Data G x y) : SafeWhen G x y pref7 block7 := by
  exact (((term9OK D).add ((term120OK D).add (term177OK D))).add ((term210OK D).add ((term245OK D).add (term292OK D))))

set_option maxHeartbeats 1200000 in
lemma block8OK (D : Data G x y) : SafeWhen G x y pref8 block8 := by
  exact ((((term10OK D).add ((term49OK D).add (term58OK D))).add ((term68OK D).add ((term121OK D).add (term137OK D)))).add (((term151OK D).add ((term180OK D).add (term213OK D))).add ((term247OK D).add ((term294OK D).add (term295OK D)))))

set_option maxHeartbeats 1200000 in
lemma block9OK (D : Data G x y) : SafeWhen G x y pref9 block9 := by
  exact ((((term11OK D).add (term87OK D)).add ((term104OK D).add (term105OK D))).add (((term152OK D).add (term153OK D)).add ((term181OK D).add ((term214OK D).add (term248OK D)))))

set_option maxHeartbeats 1200000 in
lemma block10OK (D : Data G x y) : SafeWhen G x y pref10 block10 := by
  exact (((term12OK D).add ((term43OK D).add (term50OK D))).add (((term64OK D).add (term215OK D)).add ((term249OK D).add (term296OK D))))

set_option maxHeartbeats 1200000 in
lemma block11OK (D : Data G x y) : SafeWhen G x y pref11 block11 := by
  exact ((((term13OK D).add (term14OK D)).add ((term44OK D).add ((term59OK D).add (term69OK D)))).add (((term88OK D).add (term122OK D)).add ((term154OK D).add ((term155OK D).add (term298OK D)))))

set_option maxHeartbeats 1200000 in
lemma block12OK (D : Data G x y) : SafeWhen G x y pref12 block12 := by
  exact ((((term15OK D).add (term60OK D)).add ((term65OK D).add (term70OK D))).add (((term71OK D).add (term183OK D)).add ((term250OK D).add (term299OK D))))

set_option maxHeartbeats 1200000 in
lemma block13OK (D : Data G x y) : SafeWhen G x y pref13 block13 := by
  exact (term16OK D)

set_option maxHeartbeats 1200000 in
lemma block14OK (D : Data G x y) : SafeWhen G x y pref14 block14 := by
  exact (term17OK D)

set_option maxHeartbeats 1200000 in
lemma block15OK (D : Data G x y) : SafeWhen G x y pref15 block15 := by
  exact (term18OK D)

set_option maxHeartbeats 1200000 in
lemma block16OK (D : Data G x y) : SafeWhen G x y pref16 block16 := by
  exact (term19OK D)

set_option maxHeartbeats 1200000 in
lemma block17OK (D : Data G x y) : SafeWhen G x y pref17 block17 := by
  exact (term20OK D)

set_option maxHeartbeats 1200000 in
lemma block18OK (D : Data G x y) : SafeWhen G x y pref18 block18 := by
  exact (term21OK D)

set_option maxHeartbeats 1200000 in
lemma block19OK (D : Data G x y) : SafeWhen G x y pref19 block19 := by
  exact (term22OK D)

set_option maxHeartbeats 1200000 in
lemma block20OK (D : Data G x y) : SafeWhen G x y pref20 block20 := by
  exact (term23OK D)

set_option maxHeartbeats 1200000 in
lemma block21OK (D : Data G x y) : SafeWhen G x y pref21 block21 := by
  exact (term24OK D)

set_option maxHeartbeats 1200000 in
lemma block22OK (D : Data G x y) : SafeWhen G x y pref22 block22 := by
  exact (term25OK D)

set_option maxHeartbeats 1200000 in
lemma block23OK (D : Data G x y) : SafeWhen G x y pref23 block23 := by
  exact ((term26OK D).add ((term27OK D).add (term28OK D)))

set_option maxHeartbeats 1200000 in
lemma block24OK (D : Data G x y) : SafeWhen G x y pref24 block24 := by
  exact (term29OK D)

set_option maxHeartbeats 1200000 in
lemma block25OK (D : Data G x y) : SafeWhen G x y pref25 block25 := by
  exact ((term30OK D).add (term31OK D))

set_option maxHeartbeats 1200000 in
lemma block26OK (D : Data G x y) : SafeWhen G x y pref26 block26 := by
  exact ((term32OK D).add (term33OK D))

set_option maxHeartbeats 1200000 in
lemma block27OK (D : Data G x y) : SafeWhen G x y pref27 block27 := by
  exact ((term34OK D).add (term35OK D))

set_option maxHeartbeats 1200000 in
lemma block28OK (D : Data G x y) : SafeWhen G x y pref28 block28 := by
  exact (term36OK D)

set_option maxHeartbeats 1200000 in
lemma block29OK (D : Data G x y) : SafeWhen G x y pref29 block29 := by
  exact (term37OK D)

set_option maxHeartbeats 1200000 in
lemma block30OK (D : Data G x y) : SafeWhen G x y pref30 block30 := by
  exact ((term38OK D).add ((term39OK D).add (term40OK D)))

set_option maxHeartbeats 1200000 in
lemma block31OK (D : Data G x y) : SafeWhen G x y pref31 block31 := by
  exact (term41OK D)

set_option maxHeartbeats 1200000 in
lemma block32OK (D : Data G x y) : SafeWhen G x y pref32 block32 := by
  exact ((term42OK D).add (term173OK D))

set_option maxHeartbeats 1200000 in
lemma block33OK (D : Data G x y) : SafeWhen G x y pref33 block33 := by
  exact ((((((term45OK D).add (term52OK D)).add ((term53OK D).add ((term54OK D).add (term62OK D)))).add (((term79OK D).add (term82OK D)).add ((term83OK D).add ((term89OK D).add (term90OK D))))).add ((((term107OK D).add (term108OK D)).add ((term123OK D).add ((term125OK D).add (term158OK D)))).add (((term159OK D).add ((term160OK D).add (term162OK D))).add ((term163OK D).add ((term184OK D).add (term187OK D)))))).add (((((term188OK D).add (term218OK D)).add ((term219OK D).add ((term223OK D).add (term224OK D)))).add (((term225OK D).add (term256OK D)).add ((term257OK D).add ((term258OK D).add (term259OK D))))).add ((((term262OK D).add (term263OK D)).add ((term264OK D).add ((term303OK D).add (term304OK D)))).add (((term305OK D).add ((term307OK D).add (term308OK D))).add ((term309OK D).add ((term310OK D).add (term311OK D)))))))

set_option maxHeartbeats 1200000 in
lemma block34OK (D : Data G x y) : SafeWhen G x y pref34 block34 := by
  exact (((((term46OK D).add (term55OK D)).add ((term56OK D).add ((term74OK D).add (term75OK D)))).add (((term100OK D).add (term116OK D)).add ((term132OK D).add ((term169OK D).add (term170OK D))))).add ((((term200OK D).add (term201OK D)).add ((term202OK D).add ((term232OK D).add (term233OK D)))).add (((term282OK D).add (term283OK D)).add ((term326OK D).add ((term327OK D).add (term328OK D))))))

set_option maxHeartbeats 1200000 in
lemma block35OK (D : Data G x y) : SafeWhen G x y pref35 block35 := by
  exact (((((term51OK D).add ((term66OK D).add (term67OK D))).add (((term80OK D).add (term81OK D)).add ((term106OK D).add (term124OK D)))).add (((term138OK D).add ((term139OK D).add (term140OK D))).add (((term156OK D).add (term157OK D)).add ((term161OK D).add (term185OK D))))).add ((((term186OK D).add ((term216OK D).add (term217OK D))).add (((term220OK D).add (term221OK D)).add ((term222OK D).add (term252OK D)))).add ((((term253OK D).add (term254OK D)).add ((term255OK D).add (term260OK D))).add (((term261OK D).add (term301OK D)).add ((term302OK D).add (term306OK D))))))

set_option maxHeartbeats 1200000 in
lemma block36OK (D : Data G x y) : SafeWhen G x y pref36 block36 := by
  exact ((term61OK D).add ((term251OK D).add (term300OK D)))

set_option maxHeartbeats 1200000 in
lemma block37OK (D : Data G x y) : SafeWhen G x y pref37 block37 := by
  exact ((((term63OK D).add ((term84OK D).add (term111OK D))).add ((term126OK D).add ((term143OK D).add (term144OK D)))).add (((term145OK D).add ((term164OK D).add (term189OK D))).add (((term268OK D).add (term269OK D)).add ((term270OK D).add (term318OK D)))))

set_option maxHeartbeats 1200000 in
lemma block38OK (D : Data G x y) : SafeWhen G x y pref38 block38 := by
  exact (((((term72OK D).add ((term92OK D).add (term93OK D))).add ((term97OK D).add ((term112OK D).add (term113OK D)))).add (((term127OK D).add ((term146OK D).add (term165OK D))).add (((term166OK D).add (term190OK D)).add ((term191OK D).add (term192OK D))))).add ((((term193OK D).add ((term194OK D).add (term228OK D))).add ((term229OK D).add ((term271OK D).add (term272OK D)))).add (((term273OK D).add ((term274OK D).add (term275OK D))).add (((term276OK D).add (term319OK D)).add ((term320OK D).add (term321OK D))))))

set_option maxHeartbeats 1200000 in
lemma block39OK (D : Data G x y) : SafeWhen G x y pref39 block39 := by
  exact (((((term73OK D).add ((term94OK D).add (term98OK D))).add (((term99OK D).add (term114OK D)).add ((term115OK D).add (term128OK D)))).add ((((term129OK D).add (term130OK D)).add ((term131OK D).add (term147OK D))).add (((term148OK D).add (term167OK D)).add ((term168OK D).add (term171OK D))))).add (((((term195OK D).add (term196OK D)).add ((term197OK D).add (term198OK D))).add (((term199OK D).add (term230OK D)).add ((term231OK D).add (term277OK D)))).add ((((term278OK D).add (term279OK D)).add ((term280OK D).add (term281OK D))).add (((term322OK D).add (term323OK D)).add ((term324OK D).add (term325OK D))))))

set_option maxHeartbeats 1200000 in
lemma block40OK (D : Data G x y) : SafeWhen G x y pref40 block40 := by
  exact (((term76OK D).add (term118OK D)).add ((term172OK D).add (term237OK D)))

set_option maxHeartbeats 1200000 in
lemma block41OK (D : Data G x y) : SafeWhen G x y pref41 block41 := by
  exact (term77OK D)

set_option maxHeartbeats 1200000 in
lemma block42OK (D : Data G x y) : SafeWhen G x y pref42 block42 := by
  exact (((term78OK D).add (term86OK D)).add ((term95OK D).add ((term136OK D).add (term242OK D))))

set_option maxHeartbeats 1200000 in
lemma block43OK (D : Data G x y) : SafeWhen G x y pref43 block43 := by
  exact (((term91OK D).add ((term96OK D).add (term109OK D))).add (((term110OK D).add (term265OK D)).add ((term312OK D).add (term313OK D))))

set_option maxHeartbeats 1200000 in
lemma block44OK (D : Data G x y) : SafeWhen G x y pref44 block44 := by
  exact (((term103OK D).add ((term119OK D).add (term209OK D))).add (((term243OK D).add (term244OK D)).add ((term290OK D).add (term291OK D))))

set_option maxHeartbeats 1200000 in
lemma block45OK (D : Data G x y) : SafeWhen G x y pref45 block45 := by
  exact (((term178OK D).add (term211OK D)).add ((term246OK D).add (term293OK D)))

set_option maxHeartbeats 1200000 in
lemma block46OK (D : Data G x y) : SafeWhen G x y pref46 block46 := by
  exact ((term179OK D).add (term212OK D))

set_option maxHeartbeats 1200000 in
lemma block47OK (D : Data G x y) : SafeWhen G x y pref47 block47 := by
  exact ((term182OK D).add (term297OK D))

lemma part0OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) part0 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (block13OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd)))

lemma part1OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) part1 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part0OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part2OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) part2 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part1OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad)))

lemma part3OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd) part3 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && !p.xd && p.yd)) (part2OK D))

lemma part4OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc) part4 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && !p.bc && p.xd)) (part3OK D))

lemma part5OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac) part5 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && !p.ac && p.bc)) (part4OK D))

lemma part6OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc) part6 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc) (fun p => p.ac)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && !p.yc && p.ac)) (part5OK D))

lemma part7OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc) part7 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc) (fun p => p.yc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && p.xc && p.yc)) (part6OK D))

lemma part8OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd) part8 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd)) (block17OK D))

lemma part9OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad) part9 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part8OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part10OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad && !p.bd) part10 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad && !p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad && !p.bd && p.cd)) (block16OK D))

lemma part11OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad) part11 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad && p.bd)) (part10OK D))

lemma part12OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd) part12 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part9OK D) (part11OK D))

lemma part13OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd) part13 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && !p.xd && p.yd)) (part12OK D))

lemma part14OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc) part14 := by
  exact ((block40OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc && p.xd)) (part13OK D)))

lemma part15OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad && p.bd) part15 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad && p.bd && p.cd)) (block15OK D))

lemma part16OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad) part16 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad) (fun p => p.bd)
      (part15OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && p.ad && !p.bd)))

lemma part17OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd) part17 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd) (fun p => p.ad)
      (part16OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && p.yd && !p.ad)))

lemma part18OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd) part18 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (part17OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && !p.xd && !p.yd)))

lemma part19OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc) part19 := by
  exact ((block3OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc && p.xd)) (part18OK D)))

lemma part20OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac) part20 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac) (fun p => p.bc)
      (part14OK D) (part19OK D))

lemma part21OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) part21 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (block14OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && !p.cd)))

lemma part22OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) part22 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part21OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part23OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd) part23 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part22OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad)))

lemma part24OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd) part24 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && !p.xd && p.yd)) (part23OK D))

lemma part25OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc) part25 := by
  exact ((block2OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc && p.xd)) (part24OK D)))

lemma part26OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac) part26 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && !p.ac && p.bc)) (part25OK D))

lemma part27OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc) part27 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc) (fun p => p.ac)
      (part20OK D) (part26OK D))

lemma part28OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac) part28 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac) (fun p => p.bc)
      (block32OK D) (block4OK D))

lemma part29OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd) part29 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd) (fun p => p.cd)
      (block18OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd && !p.cd)))

lemma part30OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad) part30 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd)) (part29OK D))

lemma part31OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) part31 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad)) (part30OK D))

lemma part32OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) part32 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && p.yd)) (part31OK D))

lemma part33OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc) part33 := by
  exact ((block41OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && p.xd)) (part32OK D)))

lemma part34OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac) part34 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc)) (part33OK D))

lemma part35OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc) part35 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc) (fun p => p.ac)
      (part28OK D) (part34OK D))

lemma part36OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc) part36 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc) (fun p => p.yc)
      (part27OK D) (part35OK D))

lemma part37OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab) part37 := by
  exact ((block43OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb && !p.ab) (fun p => p.xc)
      (part7OK D) (part36OK D)))

lemma part38OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb && !p.yb) part38 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb && !p.yb) (fun p => p.ab)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && !p.yb && p.ab)) (part37OK D))

lemma part39OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && p.xb) part39 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && p.xb) (fun p => p.yb)
      (SafeWhen.skip (fun p => p.xa && !p.ya && p.xb && p.yb)) (part38OK D))

lemma part40OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) part40 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) (fun p => p.cd)
      (block22OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && !p.cd)))

lemma part41OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad) part41 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (part40OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd)))

lemma part42OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd) part42 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad)) (part41OK D))

lemma part43OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd) part43 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && p.yd)) (part42OK D))

lemma part44OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc) part44 := by
  exact ((block7OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc && p.xd)) (part43OK D)))

lemma part45OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac) part45 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && p.bc)) (part44OK D))

lemma part46OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd) part46 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd && p.cd)) (block20OK D))

lemma part47OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) part47 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd)) (part46OK D))

lemma part48OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd) part48 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd) (fun p => p.cd)
      (block21OK D) (block19OK D))

lemma part49OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad) part49 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd)) (part48OK D))

lemma part50OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) part50 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part47OK D) (part49OK D))

lemma part51OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) part51 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && p.yd)) (part50OK D))

lemma part52OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc) part52 := by
  exact ((block44OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc && p.xd)) (part51OK D)))

lemma part53OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac) part53 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && p.bc)) (part52OK D))

lemma part54OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc) part54 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc) (fun p => p.ac)
      (part45OK D) (part53OK D))

lemma part55OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc) part55 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc) (fun p => p.yc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && p.yc)) (part54OK D))

lemma part56OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab) part56 := by
  exact ((block37OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab) (fun p => p.xc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && p.ab && p.xc)) (part55OK D)))

lemma part57OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac) part57 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac) (fun p => p.bc)
      (block42OK D) (block6OK D))

lemma part58OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac) part58 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc)) (block5OK D))

lemma part59OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc) part59 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc) (fun p => p.ac)
      (part57OK D) (part58OK D))

lemma part60OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc) part60 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc) (fun p => p.yc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && p.yc)) (part59OK D))

lemma part61OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab) part61 := by
  exact ((block0OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab) (fun p => p.xc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && p.yb && !p.ab && p.xc)) (part60OK D)))

lemma part62OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && p.yb) part62 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && p.yb) (fun p => p.ab)
      (part56OK D) (part61OK D))

lemma part63OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && p.ac) part63 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && p.ac && p.bc)) (block10OK D))

lemma part64OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc) part64 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc) (fun p => p.ac)
      (part63OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && !p.ac)))

lemma part65OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc) part65 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc) (fun p => p.yc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && p.yc)) (part64OK D))

lemma part66OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab) part66 := by
  exact ((block39OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab) (fun p => p.xc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && p.ab && p.xc)) (part65OK D)))

lemma part67OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) part67 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd)) (block25OK D))

lemma part68OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad) part68 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part67OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part69OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) part69 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) (fun p => p.cd)
      (block26OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && !p.cd)))

lemma part70OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad) part70 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (part69OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd)))

lemma part71OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd) part71 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part68OK D) (part70OK D))

lemma part72OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd) part72 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && p.yd)) (part71OK D))

lemma part73OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc) part73 := by
  exact ((block46OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && p.xd)) (part72OK D)))

lemma part74OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac) part74 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac) (fun p => p.bc)
      (block9OK D) (part73OK D))

lemma part75OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) part75 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd)) (block24OK D))

lemma part76OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) part76 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part75OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part77OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) part77 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && p.cd)) (block23OK D))

lemma part78OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad) part78 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (part77OK D) (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd)))

lemma part79OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) part79 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part76OK D) (part78OK D))

lemma part80OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) part80 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && p.yd)) (part79OK D))

lemma part81OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc) part81 := by
  exact ((block45OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && p.xd)) (part80OK D)))

lemma part82OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac) part82 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac) (fun p => p.bc)
      (block8OK D) (part81OK D))

lemma part83OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc) part83 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc) (fun p => p.ac)
      (part74OK D) (part82OK D))

lemma part84OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc) part84 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc) (fun p => p.yc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && p.yc)) (part83OK D))

lemma part85OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab) part85 := by
  exact ((block38OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab) (fun p => p.xc)
      (SafeWhen.skip (fun p => p.xa && !p.ya && !p.xb && !p.yb && !p.ab && p.xc)) (part84OK D)))

lemma part86OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb && !p.yb) part86 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb && !p.yb) (fun p => p.ab)
      (part66OK D) (part85OK D))

lemma part87OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya && !p.xb) part87 := by
  exact (SafeWhen.cut (fun p => p.xa && !p.ya && !p.xb) (fun p => p.yb)
      (part62OK D) (part86OK D))

lemma part88OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa && !p.ya) part88 := by
  exact ((block35OK D).add (SafeWhen.cut (fun p => p.xa && !p.ya) (fun p => p.xb)
      (part39OK D) (part87OK D)))

lemma part89OK (D : Data G x y) : SafeWhen G x y (fun p => p.xa) part89 := by
  exact (SafeWhen.cut (fun p => p.xa) (fun p => p.ya)
      (SafeWhen.skip (fun p => p.xa && p.ya)) (part88OK D))

lemma part90OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd) part90 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd)) (block31OK D))

lemma part91OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad) part91 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part90OK D) (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part92OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd) part92 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part91OK D) (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && !p.yd && !p.ad)))

lemma part93OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd) part93 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && !p.xd && p.yd)) (part92OK D))

lemma part94OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc) part94 := by
  exact ((block12OK D).add (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc && p.xd)) (part93OK D)))

lemma part95OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) part95 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd && p.cd)) (block30OK D))

lemma part96OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad) part96 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part95OK D) (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part97OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) part97 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd) (fun p => p.cd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && p.bd && p.cd)) (block29OK D))

lemma part98OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad) part98 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad) (fun p => p.bd)
      (part97OK D) (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd && !p.ad && !p.bd)))

lemma part99OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd) part99 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part96OK D) (part98OK D))

lemma part100OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd) part100 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && !p.xd && p.yd)) (part99OK D))

lemma part101OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc) part101 := by
  exact ((block11OK D).add (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc && p.xd)) (part100OK D)))

lemma part102OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac) part102 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac) (fun p => p.bc)
      (part94OK D) (part101OK D))

lemma part103OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) part103 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && p.bd) (fun p => p.cd)
      (block28OK D) (block27OK D))

lemma part104OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) part104 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad) (fun p => p.bd)
      (part103OK D) (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && p.ad && !p.bd)))

lemma part105OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) part105 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd) (fun p => p.ad)
      (part104OK D) (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && !p.yd && !p.ad)))

lemma part106OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) part106 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd) (fun p => p.yd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && !p.xd && p.yd)) (part105OK D))

lemma part107OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc) part107 := by
  exact ((block47OK D).add (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc) (fun p => p.xd)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc && p.xd)) (part106OK D)))

lemma part108OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac) part108 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac) (fun p => p.bc)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc)) (part107OK D))

lemma part109OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc) part109 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc) (fun p => p.ac)
      (part102OK D) (part108OK D))

lemma part110OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc) part110 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc) (fun p => p.yc)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && p.yc)) (part109OK D))

lemma part111OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab) part111 := by
  exact ((block34OK D).add (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab) (fun p => p.xc)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && p.xc)) (part110OK D)))

lemma part112OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb && !p.yb) part112 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb && !p.yb) (fun p => p.ab)
      (block1OK D) (part111OK D))

lemma part113OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya && !p.xb) part113 := by
  exact (SafeWhen.cut (fun p => !p.xa && !p.ya && !p.xb) (fun p => p.yb)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && !p.xb && p.yb)) (part112OK D))

lemma part114OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa && !p.ya) part114 := by
  exact ((block33OK D).add (SafeWhen.cut (fun p => !p.xa && !p.ya) (fun p => p.xb)
      (SafeWhen.skip (fun p => !p.xa && !p.ya && p.xb)) (part113OK D)))

lemma part115OK (D : Data G x y) : SafeWhen G x y (fun p => !p.xa) part115 := by
  exact (SafeWhen.cut (fun p => !p.xa) (fun p => p.ya)
      (SafeWhen.skip (fun p => !p.xa && p.ya)) (part114OK D))

lemma scoreOK (D : Data G x y) : SafeWhen G x y (fun _ => true) score := by
  exact ((block36OK D).add (SafeWhen.cut (fun _ => true) (fun p => p.xa)
      (part89OK D) (part115OK D)))

lemma score_pos (D : Data G x y) : Safe G x y score :=
  (scoreOK D).finish


end FiveFlag

namespace FiveFlag
/- The coset sums defining symAll are invariant under adjacent exchanges.
At each stage an exchange transposes two terms, and the other terms are
unchanged by invariance of the preceding sum. -/
lemma invBA (f : Bits → ℤ) (p : Bits) : symB f p.swapA = symB f p := by
  exact add_comm (f p.swapA) (f p)

lemma invCA (f : Bits → ℤ) (p : Bits) : symC f p.swapA = symC f p := by
  change symB f p.swapA + symB f p.swapA.swapB + symB f p.swapB = symC f p
  rw [invBA f p]
  unfold symC
  ac_rfl

lemma invCB (f : Bits → ℤ) (p : Bits) : symC f p.swapB = symC f p := by
  change symB f p.swapB + symB f p + symB f p.swapA.swapB.swapA = symC f p
  rw [invBA f p.swapA.swapB]
  unfold symC
  ac_rfl

lemma invDA (f : Bits → ℤ) (p : Bits) : symD f p.swapA = symD f p := by
  change symC f p.swapA + symC f p.swapC.swapA + symC f p.swapA.swapB.swapC + symC f p.swapB.swapC = symD f p
  rw [invCA f p, invCA f p.swapC]
  unfold symD
  ac_rfl

lemma invDB (f : Bits → ℤ) (p : Bits) : symD f p.swapB = symD f p := by
  change symC f p.swapB + symC f p.swapB.swapC + symC f p.swapC + symC f p.swapA.swapB.swapC.swapA = symD f p
  rw [invCB f p, invCA f p.swapA.swapB.swapC]
  unfold symD
  ac_rfl

lemma invDC (f : Bits → ℤ) (p : Bits) : symD f p.swapC = symD f p := by
  change symC f p.swapC + symC f p + symC f p.swapB.swapC.swapB + symC f p.swapA.swapB.swapC.swapB = symD f p
  rw [invCB f p.swapB.swapC, invCB f p.swapA.swapB.swapC]
  unfold symD
  ac_rfl

lemma invEA (f : Bits → ℤ) (p : Bits) : symE f p.swapA = symE f p := by
  change symD f p.swapA + symD f p.swapD.swapA + symD f p.swapC.swapD.swapA + symD f p.swapA.swapB.swapC.swapD + symD f p.swapB.swapC.swapD = symE f p
  rw [invDA f p, invDA f p.swapD, invDA f p.swapC.swapD]
  unfold symE
  ac_rfl

lemma invEB (f : Bits → ℤ) (p : Bits) : symE f p.swapB = symE f p := by
  change symD f p.swapB + symD f p.swapD.swapB + symD f p.swapB.swapC.swapD + symD f p.swapC.swapD + symD f p.swapA.swapB.swapC.swapD.swapA = symE f p
  rw [invDB f p, invDB f p.swapD, invDA f p.swapA.swapB.swapC.swapD]
  unfold symE
  ac_rfl

lemma invEC (f : Bits → ℤ) (p : Bits) : symE f p.swapC = symE f p := by
  change symD f p.swapC + symD f p.swapC.swapD + symD f p.swapD + symD f p.swapB.swapC.swapD.swapB + symD f p.swapA.swapB.swapC.swapD.swapB = symE f p
  rw [invDC f p, invDB f p.swapB.swapC.swapD, invDB f p.swapA.swapB.swapC.swapD]
  unfold symE
  ac_rfl

lemma invED (f : Bits → ℤ) (p : Bits) : symE f p.swapD = symE f p := by
  change symD f p.swapD + symD f p + symD f p.swapC.swapD.swapC + symD f p.swapB.swapC.swapD.swapC + symD f p.swapA.swapB.swapC.swapD.swapC = symE f p
  rw [invDC f p.swapC.swapD, invDC f p.swapB.swapC.swapD, invDC f p.swapA.swapB.swapC.swapD]
  unfold symE
  ac_rfl

lemma addPair {a b c d : ℤ} (h : a = b) (g : c = d) : a + c = b + d := by rw [h,g]

lemma invA (f : Bits → ℤ) (p : Bits) : symAll f p.swapA = symAll f p :=
  addPair (invEA f p) (invEA f p.swapRoots)

lemma invB (f : Bits → ℤ) (p : Bits) : symAll f p.swapB = symAll f p :=
  addPair (invEB f p) (invEB f p.swapRoots)

lemma invC (f : Bits → ℤ) (p : Bits) : symAll f p.swapC = symAll f p :=
  addPair (invEC f p) (invEC f p.swapRoots)

lemma invD (f : Bits → ℤ) (p : Bits) : symAll f p.swapD = symAll f p :=
  addPair (invED f p) (invED f p.swapRoots)

lemma invRoots (f : Bits → ℤ) (p : Bits) : symAll f p.swapRoots = symAll f p :=
  add_comm (symE f p.swapRoots) (symE f p)


lemma triacb : ∀ a b c : Bool, noTri a b c = true → noTri a c b = true := by decide
lemma tribac : ∀ a b c : Bool, noTri a b c = true → noTri b a c = true := by decide
lemma tribca : ∀ a b c : Bool, noTri a b c = true → noTri b c a = true := by decide
lemma tricab : ∀ a b c : Bool, noTri a b c = true → noTri c a b = true := by decide
lemma tricba : ∀ a b c : Bool, noTri a b c = true → noTri c b a = true := by decide

lemma valA (p : Bits) (h : p.valid = true) : p.swapA.valid = true := by
  simp only [Bits.valid, Bits.swapA, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩, tribac _ _ _ h5⟩, h9⟩, h10⟩, h11⟩, h6⟩, h7⟩, h8⟩, h12⟩, h13⟩, h14⟩, tribac _ _ _ h15⟩, h19⟩, h20⟩, h21⟩, h16⟩, h17⟩, h18⟩, h22⟩, h23⟩, h24⟩, triacb _ _ _ h25⟩, triacb _ _ _ h26⟩, triacb _ _ _ h27⟩, h31⟩, h32⟩, h33⟩, h28⟩, h29⟩, h30⟩, h34⟩

lemma valB (p : Bits) (h : p.valid = true) : p.swapB.valid = true := by
  simp only [Bits.valid, Bits.swapB, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h2⟩, h1⟩, h3⟩, h4⟩, h6⟩, h5⟩, h7⟩, h8⟩, tribac _ _ _ h9⟩, h12⟩, h13⟩, h10⟩, h11⟩, h14⟩, h16⟩, h15⟩, h17⟩, h18⟩, tribac _ _ _ h19⟩, h22⟩, h23⟩, h20⟩, h21⟩, h24⟩, tribac _ _ _ h25⟩, h28⟩, h29⟩, h26⟩, h27⟩, h30⟩, triacb _ _ _ h31⟩, triacb _ _ _ h32⟩, h34⟩, h33⟩

lemma valC (p : Bits) (h : p.valid = true) : p.swapC.valid = true := by
  simp only [Bits.valid, Bits.swapC, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h3⟩, h2⟩, h4⟩, h5⟩, h7⟩, h6⟩, h8⟩, h10⟩, h9⟩, h11⟩, tribac _ _ _ h12⟩, h14⟩, h13⟩, h15⟩, h17⟩, h16⟩, h18⟩, h20⟩, h19⟩, h21⟩, tribac _ _ _ h22⟩, h24⟩, h23⟩, h26⟩, h25⟩, h27⟩, tribac _ _ _ h28⟩, h30⟩, h29⟩, tribac _ _ _ h31⟩, h33⟩, h32⟩, triacb _ _ _ h34⟩

lemma valD (p : Bits) (h : p.valid = true) : p.swapD.valid = true := by
  simp only [Bits.valid, Bits.swapD, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h4⟩, h3⟩, h5⟩, h6⟩, h8⟩, h7⟩, h9⟩, h11⟩, h10⟩, h13⟩, h12⟩, tribac _ _ _ h14⟩, h15⟩, h16⟩, h18⟩, h17⟩, h19⟩, h21⟩, h20⟩, h23⟩, h22⟩, tribac _ _ _ h24⟩, h25⟩, h27⟩, h26⟩, h29⟩, h28⟩, tribac _ _ _ h30⟩, h32⟩, h31⟩, tribac _ _ _ h33⟩, tribac _ _ _ h34⟩

lemma valRoots (p : Bits) (h : p.valid = true) : p.swapRoots.valid = true := by
  simp only [Bits.valid, Bits.swapRoots, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨triacb _ _ _ h0, triacb _ _ _ h1⟩, triacb _ _ _ h2⟩, triacb _ _ _ h3⟩, triacb _ _ _ h4⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩, h34⟩
end FiveFlag

namespace FiveFlag

structure Tints where
  xa : Bool
  ya : Bool
  xb : Bool
  yb : Bool
  xc : Bool
  yc : Bool
  xd : Bool
  yd : Bool
  xe : Bool
  ye : Bool
deriving DecidableEq

def Bits.tints (p : Bits) : Tints := ⟨p.xa, p.ya, p.xb, p.yb, p.xc, p.yc, p.xd, p.yd, p.xe, p.ye⟩

def Bits.tintKey (p : Bits) : ℕ :=
  512 * p.xa.toNat + 256 * p.ya.toNat + 128 * p.xb.toNat + 64 * p.yb.toNat + 32 * p.xc.toNat + 16 * p.yc.toNat + 8 * p.xd.toNat + 4 * p.yd.toNat + 2 * p.xe.toNat + 1 * p.ye.toNat

def Bits.linkKey (p : Bits) : ℕ :=
  512 * p.ab.toNat + 256 * p.ac.toNat + 128 * p.bc.toNat + 64 * p.ad.toNat + 32 * p.bd.toNat + 16 * p.cd.toNat + 8 * p.ae.toNat + 4 * p.be.toNat + 2 * p.ce.toNat + 1 * p.de.toNat

def Bits.key (p : Bits) : ℕ := 1024 * p.tintKey + p.linkKey

end FiveFlag

namespace FiveFlag

/- A counterexample of least key has one of twelve possible patterns
of incidences with the two roots. We need only a few permutations to
discard all other patterns. -/

def Losing (p : Bits) : Prop := p.valid = true ∧ ¬ symAll score p < 0

lemma Losing.moveA {p : Bits} (h : Losing p) : Losing p.swapA :=
  ⟨valA p h.1, by rw [invA]; exact h.2⟩

lemma Losing.moveB {p : Bits} (h : Losing p) : Losing p.swapB :=
  ⟨valB p h.1, by rw [invB]; exact h.2⟩

lemma Losing.moveC {p : Bits} (h : Losing p) : Losing p.swapC :=
  ⟨valC p h.1, by rw [invC]; exact h.2⟩

lemma Losing.moveD {p : Bits} (h : Losing p) : Losing p.swapD :=
  ⟨valD p h.1, by rw [invD]; exact h.2⟩

lemma Losing.moveRoots {p : Bits} (h : Losing p) : Losing p.swapRoots :=
  ⟨valRoots p h.1, by rw [invRoots]; exact h.2⟩

def LeastFlag (p : Bits) : Prop := ∀ q, Losing q → p.key ≤ q.key

lemma linkLimit (p : Bits) : p.linkKey < 1024 := by
  have b (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  unfold Bits.linkKey
  have uab := b p.ab
  have uac := b p.ac
  have ubc := b p.bc
  have uad := b p.ad
  have ubd := b p.bd
  have ucd := b p.cd
  have uae := b p.ae
  have ube := b p.be
  have uce := b p.ce
  have ude := b p.de
  omega

lemma LeastFlag.tintLE {p q : Bits} (m : LeastFlag p) (h : Losing q) : p.tintKey ≤ q.tintKey := by
  have a := m q h
  unfold Bits.key at a
  have b := linkLimit q
  omega

lemma LeastFlag.linkLE {p q : Bits} (m : LeastFlag p) (h : Losing q)
    (same : p.tintKey = q.tintKey) : p.linkKey ≤ q.linkKey := by
  have a := m q h
  unfold Bits.key at a
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma tintCases : ∀ xa ya xb yb xc yc xd yd xe ye : Bool,
    let p : Bits := ⟨xa, ya, xb, yb, false, xc, yc, false, false, xd, yd, false, false, false, xe, ye, false, false, false, false⟩
    (noTri true xa ya && noTri true xb yb && noTri true xc yc && noTri true xd yd && noTri true xe ye) = true →
    p.tintKey ≤ p.swapA.tintKey →
    p.tintKey ≤ p.swapB.tintKey →
    p.tintKey ≤ p.swapC.tintKey →
    p.tintKey ≤ p.swapD.tintKey →
    p.tintKey ≤ p.swapRoots.tintKey →
    p.tintKey ≤ p.swapA.swapC.swapRoots.tintKey →
    p.tintKey ≤ p.swapB.swapRoots.tintKey →
    p.tintKey ≤ p.swapB.swapA.swapC.swapB.swapRoots.tintKey →
    p.tints = ⟨false, false, false, false, false, false, false, false, false, false⟩ ∨
    p.tints = ⟨false, false, false, false, false, false, false, false, false, true⟩ ∨
    p.tints = ⟨false, false, false, false, false, false, false, true, false, true⟩ ∨
    p.tints = ⟨false, false, false, false, false, false, false, true, true, false⟩ ∨
    p.tints = ⟨false, false, false, false, false, true, false, true, false, true⟩ ∨
    p.tints = ⟨false, false, false, false, false, true, false, true, true, false⟩ ∨
    p.tints = ⟨false, false, false, true, false, true, false, true, false, true⟩ ∨
    p.tints = ⟨false, false, false, true, false, true, false, true, true, false⟩ ∨
    p.tints = ⟨false, false, false, true, false, true, true, false, true, false⟩ ∨
    p.tints = ⟨false, true, false, true, false, true, false, true, false, true⟩ ∨
    p.tints = ⟨false, true, false, true, false, true, false, true, true, false⟩ ∨
    p.tints = ⟨false, true, false, true, false, true, true, false, true, false⟩ := by decide +kernel

lemma LeastFlag.split {p : Bits} (m : LeastFlag p) (h : Losing p) :
    p.tints = ⟨false, false, false, false, false, false, false, false, false, false⟩ ∨
    p.tints = ⟨false, false, false, false, false, false, false, false, false, true⟩ ∨
    p.tints = ⟨false, false, false, false, false, false, false, true, false, true⟩ ∨
    p.tints = ⟨false, false, false, false, false, false, false, true, true, false⟩ ∨
    p.tints = ⟨false, false, false, false, false, true, false, true, false, true⟩ ∨
    p.tints = ⟨false, false, false, false, false, true, false, true, true, false⟩ ∨
    p.tints = ⟨false, false, false, true, false, true, false, true, false, true⟩ ∨
    p.tints = ⟨false, false, false, true, false, true, false, true, true, false⟩ ∨
    p.tints = ⟨false, false, false, true, false, true, true, false, true, false⟩ ∨
    p.tints = ⟨false, true, false, true, false, true, false, true, false, true⟩ ∨
    p.tints = ⟨false, true, false, true, false, true, false, true, true, false⟩ ∨
    p.tints = ⟨false, true, false, true, false, true, true, false, true, false⟩ := by
  have v := h.1
  simp only [Bits.valid, Bool.and_eq_true] at v
  have v' : (noTri true p.xa p.ya && noTri true p.xb p.yb && noTri true p.xc p.yc && noTri true p.xd p.yd && noTri true p.xe p.ye) = true := by
    simp only [Bool.and_eq_true]
    exact v.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact tintCases p.xa p.ya p.xb p.yb p.xc p.yc p.xd p.yd p.xe p.ye v'
    (m.tintLE (q := p.swapA) h.moveA)
    (m.tintLE (q := p.swapB) h.moveB)
    (m.tintLE (q := p.swapC) h.moveC)
    (m.tintLE (q := p.swapD) h.moveD)
    (m.tintLE (q := p.swapRoots) h.moveRoots)
    (m.tintLE (q := p.swapA.swapC.swapRoots) h.moveA.moveC.moveRoots)
    (m.tintLE (q := p.swapB.swapRoots) h.moveB.moveRoots)
    (m.tintLE (q := p.swapB.swapA.swapC.swapB.swapRoots) h.moveB.moveA.moveC.moveB.moveRoots)

lemma existsLeast (p : Bits) (h : Losing p) : ∃ q, LeastFlag q ∧ Losing q := by
  suffices ∀ k : ℕ, ∀ w : Bits, w.key = k → Losing w → ∃ q, LeastFlag q ∧ Losing q from
    this _ p rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w hw g
    classical
    by_cases a : LeastFlag w
    · exact ⟨w,a,g⟩
    · apply Classical.byContradiction
      intro no
      apply a
      intro q b
      apply Nat.le_of_not_gt
      intro lt
      exact no (ih q.key (by omega) q rfl b)

end FiveFlag

namespace FiveFlag

/- Check the lists of representatives independently of the score.
Each comparison comes from a permutation preserving the root pattern.
The lists have a total of 333 entries. -/

structure Links where
  ab : Bool
  ac : Bool
  bc : Bool
  ad : Bool
  bd : Bool
  cd : Bool
  ae : Bool
  be : Bool
  ce : Bool
  de : Bool
deriving DecidableEq

def Bits.links (p : Bits) : Links := ⟨p.ab, p.ac, p.bc, p.ad, p.bd, p.cd, p.ae, p.be, p.ce, p.de⟩

def joinBits (u : Tints) (v : Links) : Bits :=
  ⟨u.xa, u.ya, u.xb, u.yb, v.ab, u.xc, u.yc, v.ac, v.bc, u.xd, u.yd, v.ad, v.bd, v.cd, u.xe, u.ye, v.ae, v.be, v.ce, v.de⟩

def Negative (u : Tints) (v : Links) : Prop := symAll score (joinBits u v) < 0

def AllNegative (u : Tints) : List Links → Prop
  | [] => True
  | v :: vs => Negative u v ∧ AllNegative u vs

lemma AllNegative.get {u : Tints} {L : List Links} (a : AllNegative u L)
    {v : Links} (e : v ∈ L) : Negative u v := by
  induction L with
  | nil => cases e
  | cons w L ih =>
    change Negative u w ∧ AllNegative u L at a
    rcases List.mem_cons.mp e with h|h
    · exact h.symm ▸ a.1
    · exact ih a.2 h

def t0 : Tints := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v0_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v0_1 : Links := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v0_2 : Links := ⟨false, false, false, false, false, false, false, false, true, true⟩
def v0_3 : Links := ⟨false, false, false, false, false, false, false, true, true, true⟩
def v0_4 : Links := ⟨false, false, false, false, false, false, true, true, true, true⟩
def v0_5 : Links := ⟨false, false, false, false, false, true, false, true, false, false⟩
def v0_6 : Links := ⟨false, false, false, false, false, true, false, true, false, true⟩
def v0_7 : Links := ⟨false, false, false, false, false, true, true, true, false, false⟩
def v0_8 : Links := ⟨false, false, false, false, false, true, true, true, false, true⟩
def v0_9 : Links := ⟨false, false, false, false, true, true, false, true, true, false⟩
def v0_10 : Links := ⟨false, false, false, false, true, true, true, false, true, false⟩
def v0_11 : Links := ⟨false, false, false, false, true, true, true, true, true, false⟩
def v0_12 : Links := ⟨false, false, false, true, true, true, true, true, true, false⟩
def v0_13 : Links := ⟨false, false, true, true, false, true, true, true, false, false⟩
def reps0 : List Links := [v0_0, v0_1, v0_2, v0_3, v0_4, v0_5, v0_6, v0_7, v0_8, v0_9, v0_10, v0_11, v0_12, v0_13]

def t1 : Tints := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v1_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v1_1 : Links := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v1_2 : Links := ⟨false, false, false, false, false, false, false, false, true, true⟩
def v1_3 : Links := ⟨false, false, false, false, false, false, false, true, true, true⟩
def v1_4 : Links := ⟨false, false, false, false, false, false, true, true, true, true⟩
def v1_5 : Links := ⟨false, false, false, false, false, true, false, false, false, false⟩
def v1_6 : Links := ⟨false, false, false, false, false, true, false, false, false, true⟩
def v1_7 : Links := ⟨false, false, false, false, false, true, false, true, false, false⟩
def v1_8 : Links := ⟨false, false, false, false, false, true, false, true, false, true⟩
def v1_9 : Links := ⟨false, false, false, false, false, true, true, true, false, false⟩
def v1_10 : Links := ⟨false, false, false, false, false, true, true, true, false, true⟩
def v1_11 : Links := ⟨false, false, false, false, true, true, false, false, false, false⟩
def v1_12 : Links := ⟨false, false, false, false, true, true, false, false, false, true⟩
def v1_13 : Links := ⟨false, false, false, false, true, true, false, false, true, false⟩
def v1_14 : Links := ⟨false, false, false, false, true, true, false, true, true, false⟩
def v1_15 : Links := ⟨false, false, false, false, true, true, true, false, false, false⟩
def v1_16 : Links := ⟨false, false, false, false, true, true, true, false, false, true⟩
def v1_17 : Links := ⟨false, false, false, false, true, true, true, false, true, false⟩
def v1_18 : Links := ⟨false, false, false, false, true, true, true, true, true, false⟩
def v1_19 : Links := ⟨false, false, false, true, true, true, false, false, false, false⟩
def v1_20 : Links := ⟨false, false, false, true, true, true, false, false, false, true⟩
def v1_21 : Links := ⟨false, false, false, true, true, true, false, false, true, false⟩
def v1_22 : Links := ⟨false, false, false, true, true, true, false, true, true, false⟩
def v1_23 : Links := ⟨false, false, false, true, true, true, true, true, true, false⟩
def v1_24 : Links := ⟨false, false, true, true, false, false, false, false, false, false⟩
def v1_25 : Links := ⟨false, false, true, true, false, false, false, false, false, true⟩
def v1_26 : Links := ⟨false, false, true, true, false, false, false, false, true, true⟩
def v1_27 : Links := ⟨false, false, true, true, false, true, false, false, false, false⟩
def v1_28 : Links := ⟨false, false, true, true, false, true, false, false, false, true⟩
def v1_29 : Links := ⟨false, false, true, true, false, true, false, true, false, false⟩
def v1_30 : Links := ⟨false, false, true, true, false, true, false, true, false, true⟩
def v1_31 : Links := ⟨false, false, true, true, false, true, true, true, false, false⟩
def v1_32 : Links := ⟨false, true, true, true, true, false, false, false, false, false⟩
def v1_33 : Links := ⟨false, true, true, true, true, false, false, false, false, true⟩
def v1_34 : Links := ⟨false, true, true, true, true, false, false, false, true, true⟩
def reps1 : List Links := [v1_0, v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10, v1_11, v1_12, v1_13, v1_14, v1_15, v1_16, v1_17, v1_18, v1_19, v1_20, v1_21, v1_22, v1_23, v1_24, v1_25, v1_26, v1_27, v1_28, v1_29, v1_30, v1_31, v1_32, v1_33, v1_34]

def t2 : Tints := ⟨false, false, false, false, false, false, false, true, false, true⟩
def v2_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v2_1 : Links := ⟨false, false, false, false, false, false, false, false, true, false⟩
def v2_2 : Links := ⟨false, false, false, false, false, false, false, true, true, false⟩
def v2_3 : Links := ⟨false, false, false, false, false, false, true, true, true, false⟩
def v2_4 : Links := ⟨false, false, false, false, false, true, false, false, true, false⟩
def v2_5 : Links := ⟨false, false, false, false, false, true, false, true, false, false⟩
def v2_6 : Links := ⟨false, false, false, false, false, true, false, true, true, false⟩
def v2_7 : Links := ⟨false, false, false, false, false, true, true, true, false, false⟩
def v2_8 : Links := ⟨false, false, false, false, false, true, true, true, true, false⟩
def v2_9 : Links := ⟨false, false, false, false, true, true, false, true, true, false⟩
def v2_10 : Links := ⟨false, false, false, false, true, true, true, false, true, false⟩
def v2_11 : Links := ⟨false, false, false, false, true, true, true, true, true, false⟩
def v2_12 : Links := ⟨false, false, false, true, true, true, true, true, true, false⟩
def v2_13 : Links := ⟨false, false, true, false, false, false, false, false, false, false⟩
def v2_14 : Links := ⟨false, false, true, false, false, false, false, false, true, false⟩
def v2_15 : Links := ⟨false, false, true, false, false, false, true, false, false, false⟩
def v2_16 : Links := ⟨false, false, true, false, false, false, true, false, true, false⟩
def v2_17 : Links := ⟨false, false, true, false, false, true, false, false, true, false⟩
def v2_18 : Links := ⟨false, false, true, false, false, true, false, true, false, false⟩
def v2_19 : Links := ⟨false, false, true, false, false, true, true, false, false, false⟩
def v2_20 : Links := ⟨false, false, true, false, false, true, true, false, true, false⟩
def v2_21 : Links := ⟨false, false, true, false, false, true, true, true, false, false⟩
def v2_22 : Links := ⟨false, false, true, true, false, false, true, false, false, false⟩
def v2_23 : Links := ⟨false, false, true, true, false, false, true, false, true, false⟩
def v2_24 : Links := ⟨false, false, true, true, false, true, true, false, true, false⟩
def v2_25 : Links := ⟨false, false, true, true, false, true, true, true, false, false⟩
def v2_26 : Links := ⟨false, true, true, false, false, false, false, false, false, false⟩
def v2_27 : Links := ⟨false, true, true, false, false, false, false, false, true, false⟩
def v2_28 : Links := ⟨false, true, true, false, false, false, false, true, false, false⟩
def v2_29 : Links := ⟨false, true, true, false, false, false, true, true, false, false⟩
def v2_30 : Links := ⟨false, true, true, false, false, true, false, false, true, false⟩
def v2_31 : Links := ⟨false, true, true, false, false, true, false, true, false, false⟩
def v2_32 : Links := ⟨false, true, true, false, false, true, true, true, false, false⟩
def v2_33 : Links := ⟨false, true, true, false, true, false, false, true, false, false⟩
def v2_34 : Links := ⟨false, true, true, false, true, false, true, false, false, false⟩
def v2_35 : Links := ⟨false, true, true, false, true, false, true, true, false, false⟩
def v2_36 : Links := ⟨false, true, true, true, true, false, true, true, false, false⟩
def reps2 : List Links := [v2_0, v2_1, v2_2, v2_3, v2_4, v2_5, v2_6, v2_7, v2_8, v2_9, v2_10, v2_11, v2_12, v2_13, v2_14, v2_15, v2_16, v2_17, v2_18, v2_19, v2_20, v2_21, v2_22, v2_23, v2_24, v2_25, v2_26, v2_27, v2_28, v2_29, v2_30, v2_31, v2_32, v2_33, v2_34, v2_35, v2_36]

def t3 : Tints := ⟨false, false, false, false, false, false, false, true, true, false⟩
def v3_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v3_1 : Links := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v3_2 : Links := ⟨false, false, false, false, false, false, false, false, true, false⟩
def v3_3 : Links := ⟨false, false, false, false, false, false, false, false, true, true⟩
def v3_4 : Links := ⟨false, false, false, false, false, false, false, true, true, false⟩
def v3_5 : Links := ⟨false, false, false, false, false, false, false, true, true, true⟩
def v3_6 : Links := ⟨false, false, false, false, false, false, true, true, true, false⟩
def v3_7 : Links := ⟨false, false, false, false, false, false, true, true, true, true⟩
def v3_8 : Links := ⟨false, false, false, false, false, true, false, false, true, false⟩
def v3_9 : Links := ⟨false, false, false, false, false, true, false, true, false, false⟩
def v3_10 : Links := ⟨false, false, false, false, false, true, false, true, false, true⟩
def v3_11 : Links := ⟨false, false, false, false, false, true, false, true, true, false⟩
def v3_12 : Links := ⟨false, false, false, false, false, true, true, true, false, false⟩
def v3_13 : Links := ⟨false, false, false, false, false, true, true, true, false, true⟩
def v3_14 : Links := ⟨false, false, false, false, false, true, true, true, true, false⟩
def v3_15 : Links := ⟨false, false, false, false, true, true, false, true, true, false⟩
def v3_16 : Links := ⟨false, false, false, false, true, true, true, false, true, false⟩
def v3_17 : Links := ⟨false, false, false, false, true, true, true, true, true, false⟩
def v3_18 : Links := ⟨false, false, false, true, true, true, true, true, true, false⟩
def v3_19 : Links := ⟨false, false, true, false, false, false, false, false, false, false⟩
def v3_20 : Links := ⟨false, false, true, false, false, false, false, false, false, true⟩
def v3_21 : Links := ⟨false, false, true, false, false, false, false, false, true, false⟩
def v3_22 : Links := ⟨false, false, true, false, false, false, false, false, true, true⟩
def v3_23 : Links := ⟨false, false, true, false, false, false, true, false, false, false⟩
def v3_24 : Links := ⟨false, false, true, false, false, false, true, false, false, true⟩
def v3_25 : Links := ⟨false, false, true, false, false, false, true, false, true, false⟩
def v3_26 : Links := ⟨false, false, true, false, false, false, true, false, true, true⟩
def v3_27 : Links := ⟨false, false, true, false, false, true, false, false, true, false⟩
def v3_28 : Links := ⟨false, false, true, false, false, true, false, true, false, false⟩
def v3_29 : Links := ⟨false, false, true, false, false, true, false, true, false, true⟩
def v3_30 : Links := ⟨false, false, true, false, false, true, true, false, false, false⟩
def v3_31 : Links := ⟨false, false, true, false, false, true, true, false, false, true⟩
def v3_32 : Links := ⟨false, false, true, false, false, true, true, false, true, false⟩
def v3_33 : Links := ⟨false, false, true, false, false, true, true, true, false, false⟩
def v3_34 : Links := ⟨false, false, true, false, false, true, true, true, false, true⟩
def v3_35 : Links := ⟨false, false, true, true, false, false, true, false, false, false⟩
def v3_36 : Links := ⟨false, false, true, true, false, false, true, false, true, false⟩
def v3_37 : Links := ⟨false, false, true, true, false, true, true, false, true, false⟩
def v3_38 : Links := ⟨false, false, true, true, false, true, true, true, false, false⟩
def v3_39 : Links := ⟨false, true, true, false, false, false, false, false, false, false⟩
def v3_40 : Links := ⟨false, true, true, false, false, false, false, false, false, true⟩
def v3_41 : Links := ⟨false, true, true, false, false, false, false, false, true, false⟩
def v3_42 : Links := ⟨false, true, true, false, false, false, false, false, true, true⟩
def v3_43 : Links := ⟨false, true, true, false, false, false, false, true, false, false⟩
def v3_44 : Links := ⟨false, true, true, false, false, false, false, true, false, true⟩
def v3_45 : Links := ⟨false, true, true, false, false, false, true, true, false, false⟩
def v3_46 : Links := ⟨false, true, true, false, false, false, true, true, false, true⟩
def v3_47 : Links := ⟨false, true, true, false, false, true, false, false, true, false⟩
def v3_48 : Links := ⟨false, true, true, false, false, true, false, true, false, false⟩
def v3_49 : Links := ⟨false, true, true, false, false, true, false, true, false, true⟩
def v3_50 : Links := ⟨false, true, true, false, false, true, true, true, false, false⟩
def v3_51 : Links := ⟨false, true, true, false, false, true, true, true, false, true⟩
def v3_52 : Links := ⟨false, true, true, false, true, false, false, true, false, false⟩
def v3_53 : Links := ⟨false, true, true, false, true, false, true, false, false, false⟩
def v3_54 : Links := ⟨false, true, true, false, true, false, true, false, false, true⟩
def v3_55 : Links := ⟨false, true, true, false, true, false, true, true, false, false⟩
def v3_56 : Links := ⟨false, true, true, true, true, false, true, true, false, false⟩
def reps3 : List Links := [v3_0, v3_1, v3_2, v3_3, v3_4, v3_5, v3_6, v3_7, v3_8, v3_9, v3_10, v3_11, v3_12, v3_13, v3_14, v3_15, v3_16, v3_17, v3_18, v3_19, v3_20, v3_21, v3_22, v3_23, v3_24, v3_25, v3_26, v3_27, v3_28, v3_29, v3_30, v3_31, v3_32, v3_33, v3_34, v3_35, v3_36, v3_37, v3_38, v3_39, v3_40, v3_41, v3_42, v3_43, v3_44, v3_45, v3_46, v3_47, v3_48, v3_49, v3_50, v3_51, v3_52, v3_53, v3_54, v3_55, v3_56]

def t4 : Tints := ⟨false, false, false, false, false, true, false, true, false, true⟩
def v4_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v4_1 : Links := ⟨false, false, false, false, false, false, false, true, false, false⟩
def v4_2 : Links := ⟨false, false, false, false, false, false, true, true, false, false⟩
def v4_3 : Links := ⟨false, false, false, false, true, false, false, true, false, false⟩
def v4_4 : Links := ⟨false, false, false, false, true, false, true, false, false, false⟩
def v4_5 : Links := ⟨false, false, false, false, true, false, true, true, false, false⟩
def v4_6 : Links := ⟨false, false, false, true, true, false, true, true, false, false⟩
def v4_7 : Links := ⟨false, false, true, false, true, false, false, true, false, false⟩
def v4_8 : Links := ⟨false, false, true, false, true, false, true, false, false, false⟩
def v4_9 : Links := ⟨false, false, true, false, true, false, true, true, false, false⟩
def v4_10 : Links := ⟨false, false, true, true, false, false, true, true, false, false⟩
def v4_11 : Links := ⟨false, false, true, true, true, false, true, true, false, false⟩
def v4_12 : Links := ⟨false, true, true, true, true, false, true, true, false, false⟩
def v4_13 : Links := ⟨true, false, false, false, false, false, false, false, false, false⟩
def v4_14 : Links := ⟨true, false, false, false, false, false, false, true, false, false⟩
def v4_15 : Links := ⟨true, false, false, false, true, false, false, true, false, false⟩
def v4_16 : Links := ⟨true, false, false, false, true, false, true, false, false, false⟩
def v4_17 : Links := ⟨true, false, true, false, true, false, false, true, false, false⟩
def v4_18 : Links := ⟨true, false, true, false, true, false, true, false, false, false⟩
def reps4 : List Links := [v4_0, v4_1, v4_2, v4_3, v4_4, v4_5, v4_6, v4_7, v4_8, v4_9, v4_10, v4_11, v4_12, v4_13, v4_14, v4_15, v4_16, v4_17, v4_18]

def t5 : Tints := ⟨false, false, false, false, false, true, false, true, true, false⟩
def v5_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v5_1 : Links := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v5_2 : Links := ⟨false, false, false, false, false, false, false, false, true, true⟩
def v5_3 : Links := ⟨false, false, false, false, false, false, false, true, false, false⟩
def v5_4 : Links := ⟨false, false, false, false, false, false, false, true, false, true⟩
def v5_5 : Links := ⟨false, false, false, false, false, false, false, true, true, true⟩
def v5_6 : Links := ⟨false, false, false, false, false, false, true, true, false, false⟩
def v5_7 : Links := ⟨false, false, false, false, false, false, true, true, false, true⟩
def v5_8 : Links := ⟨false, false, false, false, false, false, true, true, true, true⟩
def v5_9 : Links := ⟨false, false, false, false, true, false, false, false, false, false⟩
def v5_10 : Links := ⟨false, false, false, false, true, false, false, false, false, true⟩
def v5_11 : Links := ⟨false, false, false, false, true, false, false, false, true, false⟩
def v5_12 : Links := ⟨false, false, false, false, true, false, false, false, true, true⟩
def v5_13 : Links := ⟨false, false, false, false, true, false, false, true, false, false⟩
def v5_14 : Links := ⟨false, false, false, false, true, false, false, true, true, false⟩
def v5_15 : Links := ⟨false, false, false, false, true, false, true, false, false, false⟩
def v5_16 : Links := ⟨false, false, false, false, true, false, true, false, false, true⟩
def v5_17 : Links := ⟨false, false, false, false, true, false, true, false, true, false⟩
def v5_18 : Links := ⟨false, false, false, false, true, false, true, false, true, true⟩
def v5_19 : Links := ⟨false, false, false, false, true, false, true, true, false, false⟩
def v5_20 : Links := ⟨false, false, false, false, true, false, true, true, true, false⟩
def v5_21 : Links := ⟨false, false, false, true, true, false, false, false, false, false⟩
def v5_22 : Links := ⟨false, false, false, true, true, false, false, false, false, true⟩
def v5_23 : Links := ⟨false, false, false, true, true, false, false, false, true, false⟩
def v5_24 : Links := ⟨false, false, false, true, true, false, false, false, true, true⟩
def v5_25 : Links := ⟨false, false, false, true, true, false, false, true, false, false⟩
def v5_26 : Links := ⟨false, false, false, true, true, false, false, true, true, false⟩
def v5_27 : Links := ⟨false, false, false, true, true, false, true, true, false, false⟩
def v5_28 : Links := ⟨false, false, false, true, true, false, true, true, true, false⟩
def v5_29 : Links := ⟨false, false, true, false, true, false, false, false, false, false⟩
def v5_30 : Links := ⟨false, false, true, false, true, false, false, false, false, true⟩
def v5_31 : Links := ⟨false, false, true, false, true, false, false, false, true, true⟩
def v5_32 : Links := ⟨false, false, true, false, true, false, false, true, false, false⟩
def v5_33 : Links := ⟨false, false, true, false, true, false, true, false, false, false⟩
def v5_34 : Links := ⟨false, false, true, false, true, false, true, false, false, true⟩
def v5_35 : Links := ⟨false, false, true, false, true, false, true, false, true, true⟩
def v5_36 : Links := ⟨false, false, true, false, true, false, true, true, false, false⟩
def v5_37 : Links := ⟨false, false, true, true, false, false, false, false, false, false⟩
def v5_38 : Links := ⟨false, false, true, true, false, false, false, false, false, true⟩
def v5_39 : Links := ⟨false, false, true, true, false, false, false, false, true, true⟩
def v5_40 : Links := ⟨false, false, true, true, false, false, false, true, false, false⟩
def v5_41 : Links := ⟨false, false, true, true, false, false, false, true, false, true⟩
def v5_42 : Links := ⟨false, false, true, true, false, false, true, true, false, false⟩
def v5_43 : Links := ⟨false, false, true, true, true, false, false, false, false, false⟩
def v5_44 : Links := ⟨false, false, true, true, true, false, false, false, false, true⟩
def v5_45 : Links := ⟨false, false, true, true, true, false, false, false, true, false⟩
def v5_46 : Links := ⟨false, false, true, true, true, false, false, false, true, true⟩
def v5_47 : Links := ⟨false, false, true, true, true, false, false, true, false, false⟩
def v5_48 : Links := ⟨false, false, true, true, true, false, true, false, false, false⟩
def v5_49 : Links := ⟨false, false, true, true, true, false, true, false, true, false⟩
def v5_50 : Links := ⟨false, false, true, true, true, false, true, true, false, false⟩
def v5_51 : Links := ⟨false, true, true, true, true, false, false, false, false, false⟩
def v5_52 : Links := ⟨false, true, true, true, true, false, false, false, false, true⟩
def v5_53 : Links := ⟨false, true, true, true, true, false, false, false, true, true⟩
def v5_54 : Links := ⟨false, true, true, true, true, false, false, true, false, false⟩
def v5_55 : Links := ⟨false, true, true, true, true, false, true, true, false, false⟩
def v5_56 : Links := ⟨true, false, false, false, false, false, false, false, false, false⟩
def v5_57 : Links := ⟨true, false, false, false, false, false, false, false, false, true⟩
def v5_58 : Links := ⟨true, false, false, false, false, false, false, false, true, true⟩
def v5_59 : Links := ⟨true, false, false, false, false, false, false, true, false, false⟩
def v5_60 : Links := ⟨true, false, false, false, false, false, false, true, false, true⟩
def v5_61 : Links := ⟨true, false, false, false, false, false, false, true, true, true⟩
def v5_62 : Links := ⟨true, false, false, false, true, false, false, false, false, false⟩
def v5_63 : Links := ⟨true, false, false, false, true, false, false, false, false, true⟩
def v5_64 : Links := ⟨true, false, false, false, true, false, false, false, true, false⟩
def v5_65 : Links := ⟨true, false, false, false, true, false, false, false, true, true⟩
def v5_66 : Links := ⟨true, false, false, false, true, false, false, true, false, false⟩
def v5_67 : Links := ⟨true, false, false, false, true, false, false, true, true, false⟩
def v5_68 : Links := ⟨true, false, false, false, true, false, true, false, false, false⟩
def v5_69 : Links := ⟨true, false, false, false, true, false, true, false, false, true⟩
def v5_70 : Links := ⟨true, false, false, false, true, false, true, false, true, false⟩
def v5_71 : Links := ⟨true, false, false, false, true, false, true, false, true, true⟩
def v5_72 : Links := ⟨true, false, true, false, true, false, false, false, false, false⟩
def v5_73 : Links := ⟨true, false, true, false, true, false, false, false, false, true⟩
def v5_74 : Links := ⟨true, false, true, false, true, false, false, false, true, true⟩
def v5_75 : Links := ⟨true, false, true, false, true, false, false, true, false, false⟩
def v5_76 : Links := ⟨true, false, true, false, true, false, true, false, false, false⟩
def v5_77 : Links := ⟨true, false, true, false, true, false, true, false, false, true⟩
def v5_78 : Links := ⟨true, false, true, false, true, false, true, false, true, true⟩
def v5_79 : Links := ⟨true, false, true, true, false, false, false, false, false, false⟩
def v5_80 : Links := ⟨true, false, true, true, false, false, false, false, false, true⟩
def v5_81 : Links := ⟨true, false, true, true, false, false, false, false, true, true⟩
def v5_82 : Links := ⟨true, false, true, true, false, false, false, true, false, false⟩
def v5_83 : Links := ⟨true, false, true, true, false, false, false, true, false, true⟩
def reps5 : List Links := [v5_0, v5_1, v5_2, v5_3, v5_4, v5_5, v5_6, v5_7, v5_8, v5_9, v5_10, v5_11, v5_12, v5_13, v5_14, v5_15, v5_16, v5_17, v5_18, v5_19, v5_20, v5_21, v5_22, v5_23, v5_24, v5_25, v5_26, v5_27, v5_28, v5_29, v5_30, v5_31, v5_32, v5_33, v5_34, v5_35, v5_36, v5_37, v5_38, v5_39, v5_40, v5_41, v5_42, v5_43, v5_44, v5_45, v5_46, v5_47, v5_48, v5_49, v5_50, v5_51, v5_52, v5_53, v5_54, v5_55, v5_56, v5_57, v5_58, v5_59, v5_60, v5_61, v5_62, v5_63, v5_64, v5_65, v5_66, v5_67, v5_68, v5_69, v5_70, v5_71, v5_72, v5_73, v5_74, v5_75, v5_76, v5_77, v5_78, v5_79, v5_80, v5_81, v5_82, v5_83]

def t6 : Tints := ⟨false, false, false, true, false, true, false, true, false, true⟩
def v6_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v6_1 : Links := ⟨false, false, false, false, false, false, true, false, false, false⟩
def v6_2 : Links := ⟨false, false, false, true, false, false, true, false, false, false⟩
def v6_3 : Links := ⟨false, true, false, true, false, false, true, false, false, false⟩
def v6_4 : Links := ⟨true, true, false, true, false, false, true, false, false, false⟩
def reps6 : List Links := [v6_0, v6_1, v6_2, v6_3, v6_4]

def t7 : Tints := ⟨false, false, false, true, false, true, false, true, true, false⟩
def v7_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v7_1 : Links := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v7_2 : Links := ⟨false, false, false, false, false, false, false, false, true, true⟩
def v7_3 : Links := ⟨false, false, false, false, false, false, false, true, true, true⟩
def v7_4 : Links := ⟨false, false, false, false, false, false, true, false, false, false⟩
def v7_5 : Links := ⟨false, false, false, false, false, false, true, false, false, true⟩
def v7_6 : Links := ⟨false, false, false, false, false, false, true, false, true, true⟩
def v7_7 : Links := ⟨false, false, false, false, false, false, true, true, true, true⟩
def v7_8 : Links := ⟨false, false, false, true, false, false, false, false, false, false⟩
def v7_9 : Links := ⟨false, false, false, true, false, false, false, false, false, true⟩
def v7_10 : Links := ⟨false, false, false, true, false, false, false, false, true, false⟩
def v7_11 : Links := ⟨false, false, false, true, false, false, false, false, true, true⟩
def v7_12 : Links := ⟨false, false, false, true, false, false, false, true, true, false⟩
def v7_13 : Links := ⟨false, false, false, true, false, false, false, true, true, true⟩
def v7_14 : Links := ⟨false, false, false, true, false, false, true, false, false, false⟩
def v7_15 : Links := ⟨false, false, false, true, false, false, true, false, true, false⟩
def v7_16 : Links := ⟨false, false, false, true, false, false, true, true, true, false⟩
def v7_17 : Links := ⟨false, true, false, true, false, false, false, false, false, false⟩
def v7_18 : Links := ⟨false, true, false, true, false, false, false, false, false, true⟩
def v7_19 : Links := ⟨false, true, false, true, false, false, false, false, true, true⟩
def v7_20 : Links := ⟨false, true, false, true, false, false, false, true, false, false⟩
def v7_21 : Links := ⟨false, true, false, true, false, false, false, true, false, true⟩
def v7_22 : Links := ⟨false, true, false, true, false, false, false, true, true, true⟩
def v7_23 : Links := ⟨false, true, false, true, false, false, true, false, false, false⟩
def v7_24 : Links := ⟨false, true, false, true, false, false, true, true, false, false⟩
def v7_25 : Links := ⟨true, true, false, true, false, false, false, false, false, false⟩
def v7_26 : Links := ⟨true, true, false, true, false, false, false, false, false, true⟩
def v7_27 : Links := ⟨true, true, false, true, false, false, false, false, true, true⟩
def v7_28 : Links := ⟨true, true, false, true, false, false, false, true, true, true⟩
def v7_29 : Links := ⟨true, true, false, true, false, false, true, false, false, false⟩
def reps7 : List Links := [v7_0, v7_1, v7_2, v7_3, v7_4, v7_5, v7_6, v7_7, v7_8, v7_9, v7_10, v7_11, v7_12, v7_13, v7_14, v7_15, v7_16, v7_17, v7_18, v7_19, v7_20, v7_21, v7_22, v7_23, v7_24, v7_25, v7_26, v7_27, v7_28, v7_29]

def t8 : Tints := ⟨false, false, false, true, false, true, true, false, true, false⟩
def v8_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v8_1 : Links := ⟨false, false, false, false, false, false, false, false, true, false⟩
def v8_2 : Links := ⟨false, false, false, false, false, false, false, true, true, false⟩
def v8_3 : Links := ⟨false, false, false, false, false, false, true, false, false, false⟩
def v8_4 : Links := ⟨false, false, false, false, false, false, true, false, true, false⟩
def v8_5 : Links := ⟨false, false, false, false, false, false, true, true, true, false⟩
def v8_6 : Links := ⟨false, false, false, false, false, true, false, true, false, false⟩
def v8_7 : Links := ⟨false, false, false, false, false, true, false, true, true, false⟩
def v8_8 : Links := ⟨false, false, false, false, false, true, true, false, false, false⟩
def v8_9 : Links := ⟨false, false, false, false, false, true, true, false, true, false⟩
def v8_10 : Links := ⟨false, false, false, false, false, true, true, true, false, false⟩
def v8_11 : Links := ⟨false, false, false, false, false, true, true, true, true, false⟩
def v8_12 : Links := ⟨false, false, false, false, true, true, false, true, true, false⟩
def v8_13 : Links := ⟨false, false, false, false, true, true, true, false, false, false⟩
def v8_14 : Links := ⟨false, false, false, false, true, true, true, false, true, false⟩
def v8_15 : Links := ⟨false, false, false, false, true, true, true, true, true, false⟩
def v8_16 : Links := ⟨false, false, false, true, false, false, true, false, false, false⟩
def v8_17 : Links := ⟨false, false, false, true, false, false, true, false, true, false⟩
def v8_18 : Links := ⟨false, false, false, true, false, false, true, true, true, false⟩
def v8_19 : Links := ⟨false, false, false, true, false, true, true, false, true, false⟩
def v8_20 : Links := ⟨false, false, false, true, false, true, true, true, false, false⟩
def v8_21 : Links := ⟨false, false, false, true, false, true, true, true, true, false⟩
def v8_22 : Links := ⟨false, false, false, true, true, true, true, true, true, false⟩
def v8_23 : Links := ⟨false, true, false, false, false, false, true, false, false, false⟩
def v8_24 : Links := ⟨false, true, false, false, false, false, true, true, false, false⟩
def v8_25 : Links := ⟨false, true, false, false, false, true, true, true, false, false⟩
def v8_26 : Links := ⟨false, true, false, false, true, false, true, false, false, false⟩
def v8_27 : Links := ⟨false, true, false, false, true, false, true, true, false, false⟩
def v8_28 : Links := ⟨false, true, false, false, true, true, true, true, false, false⟩
def v8_29 : Links := ⟨false, true, false, true, false, false, true, false, false, false⟩
def v8_30 : Links := ⟨false, true, false, true, false, false, true, true, false, false⟩
def v8_31 : Links := ⟨false, true, false, true, true, false, true, true, false, false⟩
def v8_32 : Links := ⟨true, true, false, true, false, false, true, false, false, false⟩
def reps8 : List Links := [v8_0, v8_1, v8_2, v8_3, v8_4, v8_5, v8_6, v8_7, v8_8, v8_9, v8_10, v8_11, v8_12, v8_13, v8_14, v8_15, v8_16, v8_17, v8_18, v8_19, v8_20, v8_21, v8_22, v8_23, v8_24, v8_25, v8_26, v8_27, v8_28, v8_29, v8_30, v8_31, v8_32]

def t9 : Tints := ⟨false, true, false, true, false, true, false, true, false, true⟩
def v9_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def reps9 : List Links := [v9_0]

def t10 : Tints := ⟨false, true, false, true, false, true, false, true, true, false⟩
def v10_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v10_1 : Links := ⟨false, false, false, false, false, false, false, false, false, true⟩
def v10_2 : Links := ⟨false, false, false, false, false, false, false, false, true, true⟩
def v10_3 : Links := ⟨false, false, false, false, false, false, false, true, true, true⟩
def v10_4 : Links := ⟨false, false, false, false, false, false, true, true, true, true⟩
def reps10 : List Links := [v10_0, v10_1, v10_2, v10_3, v10_4]

def t11 : Tints := ⟨false, true, false, true, false, true, true, false, true, false⟩
def v11_0 : Links := ⟨false, false, false, false, false, false, false, false, false, false⟩
def v11_1 : Links := ⟨false, false, false, false, false, false, false, false, true, false⟩
def v11_2 : Links := ⟨false, false, false, false, false, false, false, true, true, false⟩
def v11_3 : Links := ⟨false, false, false, false, false, false, true, true, true, false⟩
def v11_4 : Links := ⟨false, false, false, false, false, true, false, false, true, false⟩
def v11_5 : Links := ⟨false, false, false, false, false, true, false, true, false, false⟩
def v11_6 : Links := ⟨false, false, false, false, false, true, false, true, true, false⟩
def v11_7 : Links := ⟨false, false, false, false, false, true, true, true, false, false⟩
def v11_8 : Links := ⟨false, false, false, false, false, true, true, true, true, false⟩
def v11_9 : Links := ⟨false, false, false, false, true, true, false, true, true, false⟩
def v11_10 : Links := ⟨false, false, false, false, true, true, true, false, true, false⟩
def v11_11 : Links := ⟨false, false, false, false, true, true, true, true, true, false⟩
def v11_12 : Links := ⟨false, false, false, true, true, true, true, true, true, false⟩
def reps11 : List Links := [v11_0, v11_1, v11_2, v11_3, v11_4, v11_5, v11_6, v11_7, v11_8, v11_9, v11_10, v11_11, v11_12]

end FiveFlag

namespace FiveFlag

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter0 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t0 v
    p.valid = true →
    p.linkKey ≤ p.swapD.swapC.swapB.linkKey →
    p.linkKey ≤ p.swapA.swapC.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    p.linkKey ≤ p.swapA.swapD.linkKey →
    p.linkKey ≤ p.swapC.linkKey →
    p.linkKey ≤ p.swapB.swapA.swapC.swapB.linkKey →
    v ∈ reps0 := by decide +kernel

lemma can0 (v : Links) (h : Losing (joinBits t0 v)) (m : LeastFlag (joinBits t0 v)) :
    v ∈ reps0 :=
  filter0 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveD.moveC.moveB rfl)
    (m.linkLE h.moveA.moveC rfl)
    (m.linkLE h.moveB rfl)
    (m.linkLE h.moveA rfl)
    (m.linkLE h.moveA.moveD rfl)
    (m.linkLE h.moveC rfl)
    (m.linkLE h.moveB.moveA.moveC.moveB rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter1 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t1 v
    p.valid = true →
    p.linkKey ≤ p.swapC.swapB.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    p.linkKey ≤ p.swapA.swapC.linkKey →
    p.linkKey ≤ p.swapB.swapA.swapC.swapB.linkKey →
    p.linkKey ≤ p.swapC.linkKey →
    v ∈ reps1 := by decide +kernel

lemma can1 (v : Links) (h : Losing (joinBits t1 v)) (m : LeastFlag (joinBits t1 v)) :
    v ∈ reps1 :=
  filter1 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveC.moveB rfl)
    (m.linkLE h.moveA rfl)
    (m.linkLE h.moveB rfl)
    (m.linkLE h.moveA.moveC rfl)
    (m.linkLE h.moveB.moveA.moveC.moveB rfl)
    (m.linkLE h.moveC rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter2 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t2 v
    p.valid = true →
    p.linkKey ≤ p.swapA.swapB.swapD.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    p.linkKey ≤ p.swapD.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    v ∈ reps2 := by decide +kernel

lemma can2 (v : Links) (h : Losing (joinBits t2 v)) (m : LeastFlag (joinBits t2 v)) :
    v ∈ reps2 :=
  filter2 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveA.moveB.moveD rfl)
    (m.linkLE h.moveB rfl)
    (m.linkLE h.moveD rfl)
    (m.linkLE h.moveA rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter3 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t3 v
    p.valid = true →
    p.linkKey ≤ p.swapA.swapB.swapD.swapRoots.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    p.linkKey ≤ p.swapD.swapRoots.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    v ∈ reps3 := by decide +kernel

lemma can3 (v : Links) (h : Losing (joinBits t3 v)) (m : LeastFlag (joinBits t3 v)) :
    v ∈ reps3 :=
  filter3 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveA.moveB.moveD.moveRoots rfl)
    (m.linkLE h.moveB rfl)
    (m.linkLE h.moveD.moveRoots rfl)
    (m.linkLE h.moveA rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter4 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t4 v
    p.valid = true →
    p.linkKey ≤ p.swapA.swapC.swapD.linkKey →
    p.linkKey ≤ p.swapD.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    v ∈ reps4 := by decide +kernel

lemma can4 (v : Links) (h : Losing (joinBits t4 v)) (m : LeastFlag (joinBits t4 v)) :
    v ∈ reps4 :=
  filter4 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveA.moveC.moveD rfl)
    (m.linkLE h.moveD rfl)
    (m.linkLE h.moveA rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter5 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t5 v
    p.valid = true →
    p.linkKey ≤ p.swapA.swapC.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    p.linkKey ≤ p.swapC.linkKey →
    v ∈ reps5 := by decide +kernel

lemma can5 (v : Links) (h : Losing (joinBits t5 v)) (m : LeastFlag (joinBits t5 v)) :
    v ∈ reps5 :=
  filter5 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveA.moveC rfl)
    (m.linkLE h.moveA rfl)
    (m.linkLE h.moveC rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter6 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t6 v
    p.valid = true →
    p.linkKey ≤ p.swapB.swapC.swapD.linkKey →
    p.linkKey ≤ p.swapC.swapD.linkKey →
    p.linkKey ≤ p.swapD.linkKey →
    v ∈ reps6 := by decide +kernel

lemma can6 (v : Links) (h : Losing (joinBits t6 v)) (m : LeastFlag (joinBits t6 v)) :
    v ∈ reps6 :=
  filter6 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveB.moveC.moveD rfl)
    (m.linkLE h.moveC.moveD rfl)
    (m.linkLE h.moveD rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter7 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t7 v
    p.valid = true →
    p.linkKey ≤ p.swapC.swapB.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    p.linkKey ≤ p.swapC.linkKey →
    v ∈ reps7 := by decide +kernel

lemma can7 (v : Links) (h : Losing (joinBits t7 v)) (m : LeastFlag (joinBits t7 v)) :
    v ∈ reps7 :=
  filter7 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveC.moveB rfl)
    (m.linkLE h.moveB rfl)
    (m.linkLE h.moveC rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter8 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t8 v
    p.valid = true →
    p.linkKey ≤ p.swapC.swapB.swapD.swapC.swapD.swapRoots.linkKey →
    p.linkKey ≤ p.swapD.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    p.linkKey ≤ p.swapC.swapB.swapD.swapC.swapRoots.linkKey →
    v ∈ reps8 := by decide +kernel

lemma can8 (v : Links) (h : Losing (joinBits t8 v)) (m : LeastFlag (joinBits t8 v)) :
    v ∈ reps8 :=
  filter8 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveC.moveB.moveD.moveC.moveD.moveRoots rfl)
    (m.linkLE h.moveD rfl)
    (m.linkLE h.moveB rfl)
    (m.linkLE h.moveC.moveB.moveD.moveC.moveRoots rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter9 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t9 v
    p.valid = true →
    v ∈ reps9 := by decide +kernel

lemma can9 (v : Links) (h : Losing (joinBits t9 v)) (_m : LeastFlag (joinBits t9 v)) :
    v ∈ reps9 :=
  filter9 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter10 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t10 v
    p.valid = true →
    p.linkKey ≤ p.swapA.swapB.swapC.linkKey →
    p.linkKey ≤ p.swapB.swapC.linkKey →
    p.linkKey ≤ p.swapC.linkKey →
    v ∈ reps10 := by decide +kernel

lemma can10 (v : Links) (h : Losing (joinBits t10 v)) (m : LeastFlag (joinBits t10 v)) :
    v ∈ reps10 :=
  filter10 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveA.moveB.moveC rfl)
    (m.linkLE h.moveB.moveC rfl)
    (m.linkLE h.moveC rfl)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma filter11 : ∀ ab ac bc ad bd cd ae be ce de : Bool,
    let v : Links := ⟨ab, ac, bc, ad, bd, cd, ae, be, ce, de⟩
    let p := joinBits t11 v
    p.valid = true →
    p.linkKey ≤ p.swapA.swapB.swapD.linkKey →
    p.linkKey ≤ p.swapB.swapA.linkKey →
    p.linkKey ≤ p.swapA.linkKey →
    p.linkKey ≤ p.swapB.linkKey →
    v ∈ reps11 := by decide +kernel

lemma can11 (v : Links) (h : Losing (joinBits t11 v)) (m : LeastFlag (joinBits t11 v)) :
    v ∈ reps11 :=
  filter11 v.ab v.ac v.bc v.ad v.bd v.cd v.ae v.be v.ce v.de h.1
    (m.linkLE h.moveA.moveB.moveD rfl)
    (m.linkLE h.moveB.moveA rfl)
    (m.linkLE h.moveA rfl)
    (m.linkLE h.moveB rfl)

lemma n0_0 : symAll score (joinBits t0 v0_0) < 0 := by decide +kernel
lemma n0_1 : symAll score (joinBits t0 v0_1) < 0 := by decide +kernel
lemma n0_2 : symAll score (joinBits t0 v0_2) < 0 := by decide +kernel
lemma n0_3 : symAll score (joinBits t0 v0_3) < 0 := by decide +kernel
lemma n0_4 : symAll score (joinBits t0 v0_4) < 0 := by decide +kernel
lemma n0_5 : symAll score (joinBits t0 v0_5) < 0 := by decide +kernel
lemma n0_6 : symAll score (joinBits t0 v0_6) < 0 := by decide +kernel
lemma n0_7 : symAll score (joinBits t0 v0_7) < 0 := by decide +kernel
lemma n0_8 : symAll score (joinBits t0 v0_8) < 0 := by decide +kernel
lemma n0_9 : symAll score (joinBits t0 v0_9) < 0 := by decide +kernel
lemma n0_10 : symAll score (joinBits t0 v0_10) < 0 := by decide +kernel
lemma n0_11 : symAll score (joinBits t0 v0_11) < 0 := by decide +kernel
lemma n0_12 : symAll score (joinBits t0 v0_12) < 0 := by decide +kernel
lemma n0_13 : symAll score (joinBits t0 v0_13) < 0 := by decide +kernel

lemma all0 : AllNegative t0 reps0 :=
  ⟨n0_0, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, trivial⟩

lemma n1_0 : symAll score (joinBits t1 v1_0) < 0 := by decide +kernel
lemma n1_1 : symAll score (joinBits t1 v1_1) < 0 := by decide +kernel
lemma n1_2 : symAll score (joinBits t1 v1_2) < 0 := by decide +kernel
lemma n1_3 : symAll score (joinBits t1 v1_3) < 0 := by decide +kernel
lemma n1_4 : symAll score (joinBits t1 v1_4) < 0 := by decide +kernel
lemma n1_5 : symAll score (joinBits t1 v1_5) < 0 := by decide +kernel
lemma n1_6 : symAll score (joinBits t1 v1_6) < 0 := by decide +kernel
lemma n1_7 : symAll score (joinBits t1 v1_7) < 0 := by decide +kernel
lemma n1_8 : symAll score (joinBits t1 v1_8) < 0 := by decide +kernel
lemma n1_9 : symAll score (joinBits t1 v1_9) < 0 := by decide +kernel
lemma n1_10 : symAll score (joinBits t1 v1_10) < 0 := by decide +kernel
lemma n1_11 : symAll score (joinBits t1 v1_11) < 0 := by decide +kernel
lemma n1_12 : symAll score (joinBits t1 v1_12) < 0 := by decide +kernel
lemma n1_13 : symAll score (joinBits t1 v1_13) < 0 := by decide +kernel
lemma n1_14 : symAll score (joinBits t1 v1_14) < 0 := by decide +kernel
lemma n1_15 : symAll score (joinBits t1 v1_15) < 0 := by decide +kernel
lemma n1_16 : symAll score (joinBits t1 v1_16) < 0 := by decide +kernel
lemma n1_17 : symAll score (joinBits t1 v1_17) < 0 := by decide +kernel
lemma n1_18 : symAll score (joinBits t1 v1_18) < 0 := by decide +kernel
lemma n1_19 : symAll score (joinBits t1 v1_19) < 0 := by decide +kernel
lemma n1_20 : symAll score (joinBits t1 v1_20) < 0 := by decide +kernel
lemma n1_21 : symAll score (joinBits t1 v1_21) < 0 := by decide +kernel
lemma n1_22 : symAll score (joinBits t1 v1_22) < 0 := by decide +kernel
lemma n1_23 : symAll score (joinBits t1 v1_23) < 0 := by decide +kernel
lemma n1_24 : symAll score (joinBits t1 v1_24) < 0 := by decide +kernel
lemma n1_25 : symAll score (joinBits t1 v1_25) < 0 := by decide +kernel
lemma n1_26 : symAll score (joinBits t1 v1_26) < 0 := by decide +kernel
lemma n1_27 : symAll score (joinBits t1 v1_27) < 0 := by decide +kernel
lemma n1_28 : symAll score (joinBits t1 v1_28) < 0 := by decide +kernel
lemma n1_29 : symAll score (joinBits t1 v1_29) < 0 := by decide +kernel
lemma n1_30 : symAll score (joinBits t1 v1_30) < 0 := by decide +kernel
lemma n1_31 : symAll score (joinBits t1 v1_31) < 0 := by decide +kernel
lemma n1_32 : symAll score (joinBits t1 v1_32) < 0 := by decide +kernel
lemma n1_33 : symAll score (joinBits t1 v1_33) < 0 := by decide +kernel
lemma n1_34 : symAll score (joinBits t1 v1_34) < 0 := by decide +kernel

lemma all1 : AllNegative t1 reps1 :=
  ⟨n1_0, n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n1_16, n1_17, n1_18, n1_19, n1_20, n1_21, n1_22, n1_23, n1_24, n1_25, n1_26, n1_27, n1_28, n1_29, n1_30, n1_31, n1_32, n1_33, n1_34, trivial⟩

lemma n2_0 : symAll score (joinBits t2 v2_0) < 0 := by decide +kernel
lemma n2_1 : symAll score (joinBits t2 v2_1) < 0 := by decide +kernel
lemma n2_2 : symAll score (joinBits t2 v2_2) < 0 := by decide +kernel
lemma n2_3 : symAll score (joinBits t2 v2_3) < 0 := by decide +kernel
lemma n2_4 : symAll score (joinBits t2 v2_4) < 0 := by decide +kernel
lemma n2_5 : symAll score (joinBits t2 v2_5) < 0 := by decide +kernel
lemma n2_6 : symAll score (joinBits t2 v2_6) < 0 := by decide +kernel
lemma n2_7 : symAll score (joinBits t2 v2_7) < 0 := by decide +kernel
lemma n2_8 : symAll score (joinBits t2 v2_8) < 0 := by decide +kernel
lemma n2_9 : symAll score (joinBits t2 v2_9) < 0 := by decide +kernel
lemma n2_10 : symAll score (joinBits t2 v2_10) < 0 := by decide +kernel
lemma n2_11 : symAll score (joinBits t2 v2_11) < 0 := by decide +kernel
lemma n2_12 : symAll score (joinBits t2 v2_12) < 0 := by decide +kernel
lemma n2_13 : symAll score (joinBits t2 v2_13) < 0 := by decide +kernel
lemma n2_14 : symAll score (joinBits t2 v2_14) < 0 := by decide +kernel
lemma n2_15 : symAll score (joinBits t2 v2_15) < 0 := by decide +kernel
lemma n2_16 : symAll score (joinBits t2 v2_16) < 0 := by decide +kernel
lemma n2_17 : symAll score (joinBits t2 v2_17) < 0 := by decide +kernel
lemma n2_18 : symAll score (joinBits t2 v2_18) < 0 := by decide +kernel
lemma n2_19 : symAll score (joinBits t2 v2_19) < 0 := by decide +kernel
lemma n2_20 : symAll score (joinBits t2 v2_20) < 0 := by decide +kernel
lemma n2_21 : symAll score (joinBits t2 v2_21) < 0 := by decide +kernel
lemma n2_22 : symAll score (joinBits t2 v2_22) < 0 := by decide +kernel
lemma n2_23 : symAll score (joinBits t2 v2_23) < 0 := by decide +kernel
lemma n2_24 : symAll score (joinBits t2 v2_24) < 0 := by decide +kernel
lemma n2_25 : symAll score (joinBits t2 v2_25) < 0 := by decide +kernel
lemma n2_26 : symAll score (joinBits t2 v2_26) < 0 := by decide +kernel
lemma n2_27 : symAll score (joinBits t2 v2_27) < 0 := by decide +kernel
lemma n2_28 : symAll score (joinBits t2 v2_28) < 0 := by decide +kernel
lemma n2_29 : symAll score (joinBits t2 v2_29) < 0 := by decide +kernel
lemma n2_30 : symAll score (joinBits t2 v2_30) < 0 := by decide +kernel
lemma n2_31 : symAll score (joinBits t2 v2_31) < 0 := by decide +kernel
lemma n2_32 : symAll score (joinBits t2 v2_32) < 0 := by decide +kernel
lemma n2_33 : symAll score (joinBits t2 v2_33) < 0 := by decide +kernel
lemma n2_34 : symAll score (joinBits t2 v2_34) < 0 := by decide +kernel
lemma n2_35 : symAll score (joinBits t2 v2_35) < 0 := by decide +kernel
lemma n2_36 : symAll score (joinBits t2 v2_36) < 0 := by decide +kernel

lemma all2 : AllNegative t2 reps2 :=
  ⟨n2_0, n2_1, n2_2, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n2_16, n2_17, n2_18, n2_19, n2_20, n2_21, n2_22, n2_23, n2_24, n2_25, n2_26, n2_27, n2_28, n2_29, n2_30, n2_31, n2_32, n2_33, n2_34, n2_35, n2_36, trivial⟩

lemma n3_0 : symAll score (joinBits t3 v3_0) < 0 := by decide +kernel
lemma n3_1 : symAll score (joinBits t3 v3_1) < 0 := by decide +kernel
lemma n3_2 : symAll score (joinBits t3 v3_2) < 0 := by decide +kernel
lemma n3_3 : symAll score (joinBits t3 v3_3) < 0 := by decide +kernel
lemma n3_4 : symAll score (joinBits t3 v3_4) < 0 := by decide +kernel
lemma n3_5 : symAll score (joinBits t3 v3_5) < 0 := by decide +kernel
lemma n3_6 : symAll score (joinBits t3 v3_6) < 0 := by decide +kernel
lemma n3_7 : symAll score (joinBits t3 v3_7) < 0 := by decide +kernel
lemma n3_8 : symAll score (joinBits t3 v3_8) < 0 := by decide +kernel
lemma n3_9 : symAll score (joinBits t3 v3_9) < 0 := by decide +kernel
lemma n3_10 : symAll score (joinBits t3 v3_10) < 0 := by decide +kernel
lemma n3_11 : symAll score (joinBits t3 v3_11) < 0 := by decide +kernel
lemma n3_12 : symAll score (joinBits t3 v3_12) < 0 := by decide +kernel
lemma n3_13 : symAll score (joinBits t3 v3_13) < 0 := by decide +kernel
lemma n3_14 : symAll score (joinBits t3 v3_14) < 0 := by decide +kernel
lemma n3_15 : symAll score (joinBits t3 v3_15) < 0 := by decide +kernel
lemma n3_16 : symAll score (joinBits t3 v3_16) < 0 := by decide +kernel
lemma n3_17 : symAll score (joinBits t3 v3_17) < 0 := by decide +kernel
lemma n3_18 : symAll score (joinBits t3 v3_18) < 0 := by decide +kernel
lemma n3_19 : symAll score (joinBits t3 v3_19) < 0 := by decide +kernel
lemma n3_20 : symAll score (joinBits t3 v3_20) < 0 := by decide +kernel
lemma n3_21 : symAll score (joinBits t3 v3_21) < 0 := by decide +kernel
lemma n3_22 : symAll score (joinBits t3 v3_22) < 0 := by decide +kernel
lemma n3_23 : symAll score (joinBits t3 v3_23) < 0 := by decide +kernel
lemma n3_24 : symAll score (joinBits t3 v3_24) < 0 := by decide +kernel
lemma n3_25 : symAll score (joinBits t3 v3_25) < 0 := by decide +kernel
lemma n3_26 : symAll score (joinBits t3 v3_26) < 0 := by decide +kernel
lemma n3_27 : symAll score (joinBits t3 v3_27) < 0 := by decide +kernel
lemma n3_28 : symAll score (joinBits t3 v3_28) < 0 := by decide +kernel
lemma n3_29 : symAll score (joinBits t3 v3_29) < 0 := by decide +kernel
lemma n3_30 : symAll score (joinBits t3 v3_30) < 0 := by decide +kernel
lemma n3_31 : symAll score (joinBits t3 v3_31) < 0 := by decide +kernel
lemma n3_32 : symAll score (joinBits t3 v3_32) < 0 := by decide +kernel
lemma n3_33 : symAll score (joinBits t3 v3_33) < 0 := by decide +kernel
lemma n3_34 : symAll score (joinBits t3 v3_34) < 0 := by decide +kernel
lemma n3_35 : symAll score (joinBits t3 v3_35) < 0 := by decide +kernel
lemma n3_36 : symAll score (joinBits t3 v3_36) < 0 := by decide +kernel
lemma n3_37 : symAll score (joinBits t3 v3_37) < 0 := by decide +kernel
lemma n3_38 : symAll score (joinBits t3 v3_38) < 0 := by decide +kernel
lemma n3_39 : symAll score (joinBits t3 v3_39) < 0 := by decide +kernel
lemma n3_40 : symAll score (joinBits t3 v3_40) < 0 := by decide +kernel
lemma n3_41 : symAll score (joinBits t3 v3_41) < 0 := by decide +kernel
lemma n3_42 : symAll score (joinBits t3 v3_42) < 0 := by decide +kernel
lemma n3_43 : symAll score (joinBits t3 v3_43) < 0 := by decide +kernel
lemma n3_44 : symAll score (joinBits t3 v3_44) < 0 := by decide +kernel
lemma n3_45 : symAll score (joinBits t3 v3_45) < 0 := by decide +kernel
lemma n3_46 : symAll score (joinBits t3 v3_46) < 0 := by decide +kernel
lemma n3_47 : symAll score (joinBits t3 v3_47) < 0 := by decide +kernel
lemma n3_48 : symAll score (joinBits t3 v3_48) < 0 := by decide +kernel
lemma n3_49 : symAll score (joinBits t3 v3_49) < 0 := by decide +kernel
lemma n3_50 : symAll score (joinBits t3 v3_50) < 0 := by decide +kernel
lemma n3_51 : symAll score (joinBits t3 v3_51) < 0 := by decide +kernel
lemma n3_52 : symAll score (joinBits t3 v3_52) < 0 := by decide +kernel
lemma n3_53 : symAll score (joinBits t3 v3_53) < 0 := by decide +kernel
lemma n3_54 : symAll score (joinBits t3 v3_54) < 0 := by decide +kernel
lemma n3_55 : symAll score (joinBits t3 v3_55) < 0 := by decide +kernel
lemma n3_56 : symAll score (joinBits t3 v3_56) < 0 := by decide +kernel

lemma all3 : AllNegative t3 reps3 :=
  ⟨n3_0, n3_1, n3_2, n3_3, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n3_16, n3_17, n3_18, n3_19, n3_20, n3_21, n3_22, n3_23, n3_24, n3_25, n3_26, n3_27, n3_28, n3_29, n3_30, n3_31, n3_32, n3_33, n3_34, n3_35, n3_36, n3_37, n3_38, n3_39, n3_40, n3_41, n3_42, n3_43, n3_44, n3_45, n3_46, n3_47, n3_48, n3_49, n3_50, n3_51, n3_52, n3_53, n3_54, n3_55, n3_56, trivial⟩

lemma n4_0 : symAll score (joinBits t4 v4_0) < 0 := by decide +kernel
lemma n4_1 : symAll score (joinBits t4 v4_1) < 0 := by decide +kernel
lemma n4_2 : symAll score (joinBits t4 v4_2) < 0 := by decide +kernel
lemma n4_3 : symAll score (joinBits t4 v4_3) < 0 := by decide +kernel
lemma n4_4 : symAll score (joinBits t4 v4_4) < 0 := by decide +kernel
lemma n4_5 : symAll score (joinBits t4 v4_5) < 0 := by decide +kernel
lemma n4_6 : symAll score (joinBits t4 v4_6) < 0 := by decide +kernel
lemma n4_7 : symAll score (joinBits t4 v4_7) < 0 := by decide +kernel
lemma n4_8 : symAll score (joinBits t4 v4_8) < 0 := by decide +kernel
lemma n4_9 : symAll score (joinBits t4 v4_9) < 0 := by decide +kernel
lemma n4_10 : symAll score (joinBits t4 v4_10) < 0 := by decide +kernel
lemma n4_11 : symAll score (joinBits t4 v4_11) < 0 := by decide +kernel
lemma n4_12 : symAll score (joinBits t4 v4_12) < 0 := by decide +kernel
lemma n4_13 : symAll score (joinBits t4 v4_13) < 0 := by decide +kernel
lemma n4_14 : symAll score (joinBits t4 v4_14) < 0 := by decide +kernel
lemma n4_15 : symAll score (joinBits t4 v4_15) < 0 := by decide +kernel
lemma n4_16 : symAll score (joinBits t4 v4_16) < 0 := by decide +kernel
lemma n4_17 : symAll score (joinBits t4 v4_17) < 0 := by decide +kernel
lemma n4_18 : symAll score (joinBits t4 v4_18) < 0 := by decide +kernel

lemma all4 : AllNegative t4 reps4 :=
  ⟨n4_0, n4_1, n4_2, n4_3, n4_4, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n4_16, n4_17, n4_18, trivial⟩

lemma n5_0 : symAll score (joinBits t5 v5_0) < 0 := by decide +kernel
lemma n5_1 : symAll score (joinBits t5 v5_1) < 0 := by decide +kernel
lemma n5_2 : symAll score (joinBits t5 v5_2) < 0 := by decide +kernel
lemma n5_3 : symAll score (joinBits t5 v5_3) < 0 := by decide +kernel
lemma n5_4 : symAll score (joinBits t5 v5_4) < 0 := by decide +kernel
lemma n5_5 : symAll score (joinBits t5 v5_5) < 0 := by decide +kernel
lemma n5_6 : symAll score (joinBits t5 v5_6) < 0 := by decide +kernel
lemma n5_7 : symAll score (joinBits t5 v5_7) < 0 := by decide +kernel
lemma n5_8 : symAll score (joinBits t5 v5_8) < 0 := by decide +kernel
lemma n5_9 : symAll score (joinBits t5 v5_9) < 0 := by decide +kernel
lemma n5_10 : symAll score (joinBits t5 v5_10) < 0 := by decide +kernel
lemma n5_11 : symAll score (joinBits t5 v5_11) < 0 := by decide +kernel
lemma n5_12 : symAll score (joinBits t5 v5_12) < 0 := by decide +kernel
lemma n5_13 : symAll score (joinBits t5 v5_13) < 0 := by decide +kernel
lemma n5_14 : symAll score (joinBits t5 v5_14) < 0 := by decide +kernel
lemma n5_15 : symAll score (joinBits t5 v5_15) < 0 := by decide +kernel
lemma n5_16 : symAll score (joinBits t5 v5_16) < 0 := by decide +kernel
lemma n5_17 : symAll score (joinBits t5 v5_17) < 0 := by decide +kernel
lemma n5_18 : symAll score (joinBits t5 v5_18) < 0 := by decide +kernel
lemma n5_19 : symAll score (joinBits t5 v5_19) < 0 := by decide +kernel
lemma n5_20 : symAll score (joinBits t5 v5_20) < 0 := by decide +kernel
lemma n5_21 : symAll score (joinBits t5 v5_21) < 0 := by decide +kernel
lemma n5_22 : symAll score (joinBits t5 v5_22) < 0 := by decide +kernel
lemma n5_23 : symAll score (joinBits t5 v5_23) < 0 := by decide +kernel
lemma n5_24 : symAll score (joinBits t5 v5_24) < 0 := by decide +kernel
lemma n5_25 : symAll score (joinBits t5 v5_25) < 0 := by decide +kernel
lemma n5_26 : symAll score (joinBits t5 v5_26) < 0 := by decide +kernel
lemma n5_27 : symAll score (joinBits t5 v5_27) < 0 := by decide +kernel
lemma n5_28 : symAll score (joinBits t5 v5_28) < 0 := by decide +kernel
lemma n5_29 : symAll score (joinBits t5 v5_29) < 0 := by decide +kernel
lemma n5_30 : symAll score (joinBits t5 v5_30) < 0 := by decide +kernel
lemma n5_31 : symAll score (joinBits t5 v5_31) < 0 := by decide +kernel
lemma n5_32 : symAll score (joinBits t5 v5_32) < 0 := by decide +kernel
lemma n5_33 : symAll score (joinBits t5 v5_33) < 0 := by decide +kernel
lemma n5_34 : symAll score (joinBits t5 v5_34) < 0 := by decide +kernel
lemma n5_35 : symAll score (joinBits t5 v5_35) < 0 := by decide +kernel
lemma n5_36 : symAll score (joinBits t5 v5_36) < 0 := by decide +kernel
lemma n5_37 : symAll score (joinBits t5 v5_37) < 0 := by decide +kernel
lemma n5_38 : symAll score (joinBits t5 v5_38) < 0 := by decide +kernel
lemma n5_39 : symAll score (joinBits t5 v5_39) < 0 := by decide +kernel
lemma n5_40 : symAll score (joinBits t5 v5_40) < 0 := by decide +kernel
lemma n5_41 : symAll score (joinBits t5 v5_41) < 0 := by decide +kernel
lemma n5_42 : symAll score (joinBits t5 v5_42) < 0 := by decide +kernel
lemma n5_43 : symAll score (joinBits t5 v5_43) < 0 := by decide +kernel
lemma n5_44 : symAll score (joinBits t5 v5_44) < 0 := by decide +kernel
lemma n5_45 : symAll score (joinBits t5 v5_45) < 0 := by decide +kernel
lemma n5_46 : symAll score (joinBits t5 v5_46) < 0 := by decide +kernel
lemma n5_47 : symAll score (joinBits t5 v5_47) < 0 := by decide +kernel
lemma n5_48 : symAll score (joinBits t5 v5_48) < 0 := by decide +kernel
lemma n5_49 : symAll score (joinBits t5 v5_49) < 0 := by decide +kernel
lemma n5_50 : symAll score (joinBits t5 v5_50) < 0 := by decide +kernel
lemma n5_51 : symAll score (joinBits t5 v5_51) < 0 := by decide +kernel
lemma n5_52 : symAll score (joinBits t5 v5_52) < 0 := by decide +kernel
lemma n5_53 : symAll score (joinBits t5 v5_53) < 0 := by decide +kernel
lemma n5_54 : symAll score (joinBits t5 v5_54) < 0 := by decide +kernel
lemma n5_55 : symAll score (joinBits t5 v5_55) < 0 := by decide +kernel
lemma n5_56 : symAll score (joinBits t5 v5_56) < 0 := by decide +kernel
lemma n5_57 : symAll score (joinBits t5 v5_57) < 0 := by decide +kernel
lemma n5_58 : symAll score (joinBits t5 v5_58) < 0 := by decide +kernel
lemma n5_59 : symAll score (joinBits t5 v5_59) < 0 := by decide +kernel
lemma n5_60 : symAll score (joinBits t5 v5_60) < 0 := by decide +kernel
lemma n5_61 : symAll score (joinBits t5 v5_61) < 0 := by decide +kernel
lemma n5_62 : symAll score (joinBits t5 v5_62) < 0 := by decide +kernel
lemma n5_63 : symAll score (joinBits t5 v5_63) < 0 := by decide +kernel
lemma n5_64 : symAll score (joinBits t5 v5_64) < 0 := by decide +kernel
lemma n5_65 : symAll score (joinBits t5 v5_65) < 0 := by decide +kernel
lemma n5_66 : symAll score (joinBits t5 v5_66) < 0 := by decide +kernel
lemma n5_67 : symAll score (joinBits t5 v5_67) < 0 := by decide +kernel
lemma n5_68 : symAll score (joinBits t5 v5_68) < 0 := by decide +kernel
lemma n5_69 : symAll score (joinBits t5 v5_69) < 0 := by decide +kernel
lemma n5_70 : symAll score (joinBits t5 v5_70) < 0 := by decide +kernel
lemma n5_71 : symAll score (joinBits t5 v5_71) < 0 := by decide +kernel
lemma n5_72 : symAll score (joinBits t5 v5_72) < 0 := by decide +kernel
lemma n5_73 : symAll score (joinBits t5 v5_73) < 0 := by decide +kernel
lemma n5_74 : symAll score (joinBits t5 v5_74) < 0 := by decide +kernel
lemma n5_75 : symAll score (joinBits t5 v5_75) < 0 := by decide +kernel
lemma n5_76 : symAll score (joinBits t5 v5_76) < 0 := by decide +kernel
lemma n5_77 : symAll score (joinBits t5 v5_77) < 0 := by decide +kernel
lemma n5_78 : symAll score (joinBits t5 v5_78) < 0 := by decide +kernel
lemma n5_79 : symAll score (joinBits t5 v5_79) < 0 := by decide +kernel
lemma n5_80 : symAll score (joinBits t5 v5_80) < 0 := by decide +kernel
lemma n5_81 : symAll score (joinBits t5 v5_81) < 0 := by decide +kernel
lemma n5_82 : symAll score (joinBits t5 v5_82) < 0 := by decide +kernel
lemma n5_83 : symAll score (joinBits t5 v5_83) < 0 := by decide +kernel

lemma all5 : AllNegative t5 reps5 :=
  ⟨n5_0, n5_1, n5_2, n5_3, n5_4, n5_5, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n5_16, n5_17, n5_18, n5_19, n5_20, n5_21, n5_22, n5_23, n5_24, n5_25, n5_26, n5_27, n5_28, n5_29, n5_30, n5_31, n5_32, n5_33, n5_34, n5_35, n5_36, n5_37, n5_38, n5_39, n5_40, n5_41, n5_42, n5_43, n5_44, n5_45, n5_46, n5_47, n5_48, n5_49, n5_50, n5_51, n5_52, n5_53, n5_54, n5_55, n5_56, n5_57, n5_58, n5_59, n5_60, n5_61, n5_62, n5_63, n5_64, n5_65, n5_66, n5_67, n5_68, n5_69, n5_70, n5_71, n5_72, n5_73, n5_74, n5_75, n5_76, n5_77, n5_78, n5_79, n5_80, n5_81, n5_82, n5_83, trivial⟩

lemma n6_0 : symAll score (joinBits t6 v6_0) < 0 := by decide +kernel
lemma n6_1 : symAll score (joinBits t6 v6_1) < 0 := by decide +kernel
lemma n6_2 : symAll score (joinBits t6 v6_2) < 0 := by decide +kernel
lemma n6_3 : symAll score (joinBits t6 v6_3) < 0 := by decide +kernel
lemma n6_4 : symAll score (joinBits t6 v6_4) < 0 := by decide +kernel

lemma all6 : AllNegative t6 reps6 :=
  ⟨n6_0, n6_1, n6_2, n6_3, n6_4, trivial⟩

lemma n7_0 : symAll score (joinBits t7 v7_0) < 0 := by decide +kernel
lemma n7_1 : symAll score (joinBits t7 v7_1) < 0 := by decide +kernel
lemma n7_2 : symAll score (joinBits t7 v7_2) < 0 := by decide +kernel
lemma n7_3 : symAll score (joinBits t7 v7_3) < 0 := by decide +kernel
lemma n7_4 : symAll score (joinBits t7 v7_4) < 0 := by decide +kernel
lemma n7_5 : symAll score (joinBits t7 v7_5) < 0 := by decide +kernel
lemma n7_6 : symAll score (joinBits t7 v7_6) < 0 := by decide +kernel
lemma n7_7 : symAll score (joinBits t7 v7_7) < 0 := by decide +kernel
lemma n7_8 : symAll score (joinBits t7 v7_8) < 0 := by decide +kernel
lemma n7_9 : symAll score (joinBits t7 v7_9) < 0 := by decide +kernel
lemma n7_10 : symAll score (joinBits t7 v7_10) < 0 := by decide +kernel
lemma n7_11 : symAll score (joinBits t7 v7_11) < 0 := by decide +kernel
lemma n7_12 : symAll score (joinBits t7 v7_12) < 0 := by decide +kernel
lemma n7_13 : symAll score (joinBits t7 v7_13) < 0 := by decide +kernel
lemma n7_14 : symAll score (joinBits t7 v7_14) < 0 := by decide +kernel
lemma n7_15 : symAll score (joinBits t7 v7_15) < 0 := by decide +kernel
lemma n7_16 : symAll score (joinBits t7 v7_16) < 0 := by decide +kernel
lemma n7_17 : symAll score (joinBits t7 v7_17) < 0 := by decide +kernel
lemma n7_18 : symAll score (joinBits t7 v7_18) < 0 := by decide +kernel
lemma n7_19 : symAll score (joinBits t7 v7_19) < 0 := by decide +kernel
lemma n7_20 : symAll score (joinBits t7 v7_20) < 0 := by decide +kernel
lemma n7_21 : symAll score (joinBits t7 v7_21) < 0 := by decide +kernel
lemma n7_22 : symAll score (joinBits t7 v7_22) < 0 := by decide +kernel
lemma n7_23 : symAll score (joinBits t7 v7_23) < 0 := by decide +kernel
lemma n7_24 : symAll score (joinBits t7 v7_24) < 0 := by decide +kernel
lemma n7_25 : symAll score (joinBits t7 v7_25) < 0 := by decide +kernel
lemma n7_26 : symAll score (joinBits t7 v7_26) < 0 := by decide +kernel
lemma n7_27 : symAll score (joinBits t7 v7_27) < 0 := by decide +kernel
lemma n7_28 : symAll score (joinBits t7 v7_28) < 0 := by decide +kernel
lemma n7_29 : symAll score (joinBits t7 v7_29) < 0 := by decide +kernel

lemma all7 : AllNegative t7 reps7 :=
  ⟨n7_0, n7_1, n7_2, n7_3, n7_4, n7_5, n7_6, n7_7, n7_8, n7_9, n7_10, n7_11, n7_12, n7_13, n7_14, n7_15, n7_16, n7_17, n7_18, n7_19, n7_20, n7_21, n7_22, n7_23, n7_24, n7_25, n7_26, n7_27, n7_28, n7_29, trivial⟩

lemma n8_0 : symAll score (joinBits t8 v8_0) < 0 := by decide +kernel
lemma n8_1 : symAll score (joinBits t8 v8_1) < 0 := by decide +kernel
lemma n8_2 : symAll score (joinBits t8 v8_2) < 0 := by decide +kernel
lemma n8_3 : symAll score (joinBits t8 v8_3) < 0 := by decide +kernel
lemma n8_4 : symAll score (joinBits t8 v8_4) < 0 := by decide +kernel
lemma n8_5 : symAll score (joinBits t8 v8_5) < 0 := by decide +kernel
lemma n8_6 : symAll score (joinBits t8 v8_6) < 0 := by decide +kernel
lemma n8_7 : symAll score (joinBits t8 v8_7) < 0 := by decide +kernel
lemma n8_8 : symAll score (joinBits t8 v8_8) < 0 := by decide +kernel
lemma n8_9 : symAll score (joinBits t8 v8_9) < 0 := by decide +kernel
lemma n8_10 : symAll score (joinBits t8 v8_10) < 0 := by decide +kernel
lemma n8_11 : symAll score (joinBits t8 v8_11) < 0 := by decide +kernel
lemma n8_12 : symAll score (joinBits t8 v8_12) < 0 := by decide +kernel
lemma n8_13 : symAll score (joinBits t8 v8_13) < 0 := by decide +kernel
lemma n8_14 : symAll score (joinBits t8 v8_14) < 0 := by decide +kernel
lemma n8_15 : symAll score (joinBits t8 v8_15) < 0 := by decide +kernel
lemma n8_16 : symAll score (joinBits t8 v8_16) < 0 := by decide +kernel
lemma n8_17 : symAll score (joinBits t8 v8_17) < 0 := by decide +kernel
lemma n8_18 : symAll score (joinBits t8 v8_18) < 0 := by decide +kernel
lemma n8_19 : symAll score (joinBits t8 v8_19) < 0 := by decide +kernel
lemma n8_20 : symAll score (joinBits t8 v8_20) < 0 := by decide +kernel
lemma n8_21 : symAll score (joinBits t8 v8_21) < 0 := by decide +kernel
lemma n8_22 : symAll score (joinBits t8 v8_22) < 0 := by decide +kernel
lemma n8_23 : symAll score (joinBits t8 v8_23) < 0 := by decide +kernel
lemma n8_24 : symAll score (joinBits t8 v8_24) < 0 := by decide +kernel
lemma n8_25 : symAll score (joinBits t8 v8_25) < 0 := by decide +kernel
lemma n8_26 : symAll score (joinBits t8 v8_26) < 0 := by decide +kernel
lemma n8_27 : symAll score (joinBits t8 v8_27) < 0 := by decide +kernel
lemma n8_28 : symAll score (joinBits t8 v8_28) < 0 := by decide +kernel
lemma n8_29 : symAll score (joinBits t8 v8_29) < 0 := by decide +kernel
lemma n8_30 : symAll score (joinBits t8 v8_30) < 0 := by decide +kernel
lemma n8_31 : symAll score (joinBits t8 v8_31) < 0 := by decide +kernel
lemma n8_32 : symAll score (joinBits t8 v8_32) < 0 := by decide +kernel

lemma all8 : AllNegative t8 reps8 :=
  ⟨n8_0, n8_1, n8_2, n8_3, n8_4, n8_5, n8_6, n8_7, n8_8, n8_9, n8_10, n8_11, n8_12, n8_13, n8_14, n8_15, n8_16, n8_17, n8_18, n8_19, n8_20, n8_21, n8_22, n8_23, n8_24, n8_25, n8_26, n8_27, n8_28, n8_29, n8_30, n8_31, n8_32, trivial⟩

lemma n9_0 : symAll score (joinBits t9 v9_0) < 0 := by decide +kernel

lemma all9 : AllNegative t9 reps9 :=
  ⟨n9_0, trivial⟩

lemma n10_0 : symAll score (joinBits t10 v10_0) < 0 := by decide +kernel
lemma n10_1 : symAll score (joinBits t10 v10_1) < 0 := by decide +kernel
lemma n10_2 : symAll score (joinBits t10 v10_2) < 0 := by decide +kernel
lemma n10_3 : symAll score (joinBits t10 v10_3) < 0 := by decide +kernel
lemma n10_4 : symAll score (joinBits t10 v10_4) < 0 := by decide +kernel

lemma all10 : AllNegative t10 reps10 :=
  ⟨n10_0, n10_1, n10_2, n10_3, n10_4, trivial⟩

lemma n11_0 : symAll score (joinBits t11 v11_0) < 0 := by decide +kernel
lemma n11_1 : symAll score (joinBits t11 v11_1) < 0 := by decide +kernel
lemma n11_2 : symAll score (joinBits t11 v11_2) < 0 := by decide +kernel
lemma n11_3 : symAll score (joinBits t11 v11_3) < 0 := by decide +kernel
lemma n11_4 : symAll score (joinBits t11 v11_4) < 0 := by decide +kernel
lemma n11_5 : symAll score (joinBits t11 v11_5) < 0 := by decide +kernel
lemma n11_6 : symAll score (joinBits t11 v11_6) < 0 := by decide +kernel
lemma n11_7 : symAll score (joinBits t11 v11_7) < 0 := by decide +kernel
lemma n11_8 : symAll score (joinBits t11 v11_8) < 0 := by decide +kernel
lemma n11_9 : symAll score (joinBits t11 v11_9) < 0 := by decide +kernel
lemma n11_10 : symAll score (joinBits t11 v11_10) < 0 := by decide +kernel
lemma n11_11 : symAll score (joinBits t11 v11_11) < 0 := by decide +kernel
lemma n11_12 : symAll score (joinBits t11 v11_12) < 0 := by decide +kernel

lemma all11 : AllNegative t11 reps11 :=
  ⟨n11_0, n11_1, n11_2, n11_3, n11_4, n11_5, n11_6, n11_7, n11_8, n11_9, n11_10, n11_11, n11_12, trivial⟩

set_option maxHeartbeats 1800000 in
lemma score_neg (p : Bits) (hv : p.valid = true) : symAll score p < 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨q, m, h⟩ := existsLeast p ⟨hv, bad⟩
  have split := m.split h
  let v := q.links
  generalize ht : q.tints = t at split
  have h' : Losing (joinBits t v) := by rw [← ht]; exact h
  have m' : LeastFlag (joinBits t v) := by rw [← ht]; exact m
  apply h'.2
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact all0.get (can0 v h' m')
  · exact all1.get (can1 v h' m')
  · exact all2.get (can2 v h' m')
  · exact all3.get (can3 v h' m')
  · exact all4.get (can4 v h' m')
  · exact all5.get (can5 v h' m')
  · exact all6.get (can6 v h' m')
  · exact all7.get (can7 v h' m')
  · exact all8.get (can8 v h' m')
  · exact all9.get (can9 v h' m')
  · exact all10.get (can10 v h' m')
  · exact all11.get (can11 v h' m')

end FiveFlag

namespace FiveFlag

theorem five_half {V : Type} [Fintype V] (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (ht : G.CliqueFree 3)
    (he : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (h3 : ∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 * (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hl : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hm : ∀ x y, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  by_contra no
  have nd : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  let s := mass (G.neighborSet u) + mass (G.neighborSet v)
  have lo : 1/2 ≤ s := by
    unfold s mass
    rw [← add_div, le_div_iff₀ nd]
    have h : (Fintype.card V : ℝ) < 2 *
        ((G.neighborSet u).ncard + ((G.neighborSet v).ncard : ℝ)) := by exact_mod_cast hl
    linarith
  have maxed : ∀ x y, G.Adj x y → mass (G.neighborSet x) + mass (G.neighborSet y) ≤ s := by
    intro x y h
    unfold s mass
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right nd]
    exact_mod_cast hm x y h
  obtain ⟨hg,he'⟩ := good_edges G hn ht he h3 no s lo maxed

  have D : Data G u v := ⟨huv, lo, maxed, hg, he'⟩
  have eq : mass (G.neighborSet v) + mass (G.neighborSet u) = s := add_comm _ _
  have R : Data G v u :=
    ⟨huv.symm, eq.symm ▸ lo, fun x y h => eq.symm ▸ maxed x y h, hg, eq.symm ▸ he'⟩
  exact fail_of_valid (score_pos D) (score_pos R) ht huv score_neg

end FiveFlag

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1.H2 := by
  intro V _ G n e ht hn _ _ _ he _ _ _ _ _ _ _ _ _ hm h3 _
  obtain ⟨u,v,huv,hl,hmax,_⟩ := hm
  exact FiveFlag.five_half G (by change 0 < n; omega) ht he h3 u v huv hl hmax

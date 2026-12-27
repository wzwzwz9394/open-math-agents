import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1

/-!
# A four-color sparse half with no independent triple covering half

The target is the H1 branch of https://github.com/lefttosolve2/open-math-agents/pull/294646.
We follow the proposal there to root at a maximum-degree-sum edge and sample
four additional vertices independently with replacement.

First a four-coloring supplies a global density lower bound for a hypothetical
counterexample. A separate local argument turns the three-neighborhood
condition into a two-neighborhood bound. We then combine 135 tests, each
with nonnegative expectation by these bounds or by a conditional square.
The symmetric sum is strictly negative on every triangle-free configuration.
The final finite enumeration is checked by Lean's kernel on fourteen Boolean
adjacency indicators. No assumption that the vertices sampled are distinct
is needed.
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

namespace FourColour

def Box (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

lemma fill {r i p q : ℝ} (hi : 0 < i) (hr : 0 ≤ r) (hri : r ≤ i)
    (test : ∀ z, Box z → i * z = r → 1 < p + q * z) :
    i < i * p + q * r := by
  have he : i * (r / i) = r := mul_div_cancel₀ r hi.ne'
  have h := test (r / i) ⟨div_nonneg hr hi.le, (div_le_one hi).mpr hri⟩ he
  have e := congrArg (fun t => q * t) he
  linarith only [mul_lt_mul_of_pos_left h hi, e]

lemma bigger {j k e : ℝ} (hj : j < 1) (ho : k ≤ j) (hs : 1 < j+k)
    (h : k < (1-j)*e) : j+k < (2-(j+k))*e := by
  have hb : 0 < 2-(j+k) := by linarith
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 1-j)
  linarith only [mul_lt_mul_of_pos_left h hb, mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hs.le)]

lemma tangent {s f : ℝ} {d : ℝ} (hd : 0 ≤ d) (hs : 1 < s) (hu : s < 2) (hf : s < (2-s)*f) :
    2*(2-d)*(1+d)*s - (2-d)^2*(2-s) < (1+d)^2*(s*f) := by
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 2-s)
  have hp : 0 < (1+d)^2 * s := mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
  linarith only [mul_lt_mul_of_pos_left hf hp, sq_nonneg ((1+d)*s-(2-d)*(2-s))]

set_option maxHeartbeats 3800000 in
lemma fourNumbers (a b c d u v w x y z : ℝ)
    (hn : 0 ≤ d) (ha : a < 1) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hs : a+b+c+d = 2)
    (test : ∀ A B C D : ℝ, Box A → Box B → Box C → Box D → a*A+b*B+c*C+d*D = 1 →
      1 < u*A*B + v*A*C + w*A*D + x*B*C + y*B*D + z*C*D) :
    2799/500 ≤ u+v+w+x+y+z := by
  have z0 : Box 0 := ⟨le_rfl, zero_le_one⟩
  have z1 : Box 1 := ⟨zero_le_one, le_rfl⟩
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  have pu : b < (1-a)*u := by
    have h := fill (p := 0) (q := u) bp (show 0 ≤ 1-a by linarith) (by linarith)
      (fun t ht eq => by linarith only [test 1 t 0 0 z1 ht z0 z0 (by linarith)])
    linarith
  have pv : c < (1-a)*v := by
    have h := fill (p := 0) (q := v) cp (show 0 ≤ 1-a by linarith) (by linarith)
      (fun t ht eq => by linarith only [test 1 0 t 0 z1 z0 ht z0 (by linarith)])
    linarith
  by_cases hcase : 1 ≤ a+d
  · have dp : 0 < d := by linarith
    have pw : d < (1-a)*w := by
      have h := fill (p := 0) (q := w) dp (show 0 ≤ 1-a by linarith) (by linarith)
        (fun t ht eq => by linarith only [test 1 0 0 t z1 z0 z0 ht (by linarith)])
      linarith
    have px := fill (p := x) (q := u+v) ap (show 0 ≤ a+d-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test t 1 1 0 ht z1 z1 z0 (by linarith)])
    have py := fill (p := y) (q := u+w) ap (show 0 ≤ a+c-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test t 1 0 1 ht z1 z0 z1 (by linarith)])
    have pz := fill (p := z) (q := v+w) ap (show 0 ≤ a+b-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test t 0 1 1 ht z0 z1 z1 (by linarith)])
    have sum : b*u+c*v+d*w < a*(u+v+w+x+y+z-3) := by
      linarith only [px,py,pz,congrArg (fun q => q*(u+v+w)) hs]
    have ht : 0 < 1-a := by linarith
    have m : (2-a)^2 < 3*a*(1-a)*(u+v+w+x+y+z-3) := by
      rw [show 2-a=b+c+d by linarith]
      linarith only [mul_lt_mul_of_pos_left sum ht, mul_lt_mul_of_pos_left pu bp,
        mul_lt_mul_of_pos_left pv cp, mul_lt_mul_of_pos_left pw dp,
        sq_nonneg (b-c), sq_nonneg (c-d), sq_nonneg (b-d)]
    apply le_of_mul_le_mul_left _ (show 0 < 3*a*(1-a) by positivity)
    linarith only [m,sq_nonneg (3*a-2),mul_pos ap ht]
  · have px : c < (1-b)*x := by
      have h := fill (p := 0) (q := x) cp (show 0 ≤ 1-b by linarith) (by linarith)
        (fun t ht eq => by linarith only [test 0 1 t 0 z0 z1 ht z0 (by linarith)])
      linarith
    have t₁ := fill (p := z) (q := v+w) ap (show 0 ≤ a+b-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test t 0 1 1 ht z0 z1 z1 (by linarith)])
    have t₂ := fill (p := z) (q := x+y) bp (show 0 ≤ a+b-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test 0 t 1 1 z0 ht z1 z1 (by linarith)])
    have t₃ := fill (p := y) (q := u+w) ap (show 0 ≤ a+c-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test t 1 0 1 ht z1 z0 z1 (by linarith)])
    have t₄ := fill (p := y) (q := x+z) cp (show 0 ≤ a+c-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test 0 1 t 1 z0 z1 ht z1 (by linarith)])
    have t₅ := fill (p := w) (q := u+y) bp (show 0 ≤ b+c-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test 1 t 0 1 z1 ht z0 z1 (by linarith)])
    have t₆ := fill (p := w) (q := v+z) cp (show 0 ≤ b+c-1 by linarith) (by linarith)
      (fun t ht eq => by linarith only [test 1 0 t 1 z1 z0 ht z1 (by linarith)])
    have sum : 4-2*d + ((a+b)*u+(a+c)*v+(b+c)*x) < (2-2*d)*(u+v+w+x+y+z) := by
      linarith only [t₁,t₂,t₃,t₄,t₅,t₆,hs,congrArg (fun q => q*(u+v+w+x+y+z)) hs]
    have s₁ := (tangent hn (by linarith : 1 < a+b) (by linarith) (bigger ha hab (by linarith) pu))
    have s₂ := (tangent hn (by linarith : 1 < a+c) (by linarith) (bigger ha (by linarith) (by linarith) pv))
    have s₃ := (tangent hn (by linarith : 1 < b+c) (by linarith) (bigger (by linarith) hbc (by linarith) px))
    have hpos : 0 < 1+d := by linarith
    have key : 3*(2-d) < (1-d^2)*(u+v+w+x+y+z) := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      linarith only [mul_lt_mul_of_pos_left sum (sq_pos_of_pos hpos), s₁, s₂, s₃,
        congrArg (fun q => q*(2*(2-d)*(1+d)+(2-d)^2)) hs]
    apply le_of_mul_le_mul_left _ (show 0 < 1-d^2 by nlinarith)
    linarith only [key, sq_nonneg (933*d-250)]

end FourColour

namespace FourColour

open Finset

variable {V : Type} [Fintype V]

noncomputable def count (c : V → Fin 4) (i : Fin 4) : ℝ :=
  ∑ x, if c x = i then (1 : ℝ) else 0

noncomputable def cell (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 4) (i j : Fin 4) : ℝ :=
  ∑ x, ∑ y, if c x = i ∧ c y = j ∧ G.Adj x y then (1 : ℝ) else 0

lemma mass_identity (c : V → Fin 4) (w : Fin 4 → ℝ) :
    ∑ i, count c i * w i = ∑ x, w (c x) := by
  simp only [count, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

lemma cell_symm (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 4)
    (i j : Fin 4) : cell G c i j = cell G c j i := by
  unfold cell
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm y x, and_left_comm]

lemma block_identity (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 4)
    (w : Fin 4 → ℝ) :
    (∑ i, ∑ j, cell G c i j * w i * w j) =
      ∑ x, ∑ y, if G.Adj x y then w (c x) * w (c y) else 0 := by
  simp only [cell, sum_mul, ite_mul, one_mul, zero_mul]
  have swap (f : Fin 4 → Fin 4 → V → V → ℝ) :
      (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
    calc
      _ = ∑ i, ∑ x, ∑ y, ∑ j, f i j x y := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
  rw [swap]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · rw [sum_eq_single_of_mem (c x) (mem_univ _)]
    · simp [h]
    · intro i _ hi
      simp [Ne.symm hi]
  · simp [h]

lemma six_terms (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 4)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) (w : Fin 4 → ℝ) :
    (∑ x, ∑ y, if G.Adj x y then w (c x) * w (c y) else 0) =
      2 * (cell G c 0 1 * w 0 * w 1 + cell G c 0 2 * w 0 * w 2 +
      cell G c 0 3 * w 0 * w 3 + cell G c 1 2 * w 1 * w 2 +
      cell G c 1 3 * w 1 * w 3 + cell G c 2 3 * w 2 * w 3) := by
  have z (i) : cell G c i i = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg ?_
    exact fun ⟨hx,hy,h⟩ => hc x y h (hx.trans hy.symm)
  rw [← block_identity G c w]
  simp only [Fin.sum_univ_four,z]
  rw [cell_symm G c 1 0, cell_symm G c 2 0, cell_symm G c 3 0,
      cell_symm G c 2 1, cell_symm G c 3 1, cell_symm G c 3 2]
  ring

lemma sorted_classes (G : SimpleGraph V) (col : G.Colorable 4) :
    ∃ c : V → Fin 4, (∀ x y, G.Adj x y → c x ≠ c y) ∧ Antitone (count c) := by
  obtain ⟨C⟩ := col
  let f : Fin 4 → ℝ := fun i => -count C i
  let σ := Tuple.sort f
  let c : V → Fin 4 := fun x => σ.symm (C x)
  have he (i) : count c i = count C (σ i) := by
    simp only [count,c,Equiv.symm_apply_eq]
  refine ⟨c, fun x y h => σ.symm.injective.ne (C.valid h), ?_⟩
  intro i j h
  rw [he,he]
  exact neg_le_neg_iff.mp (Tuple.monotone_sort f h)

end FourColour

namespace FourColour

open Finset

set_option maxHeartbeats 2200000 in
theorem density_lower {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (col : G.Colorable 4)
    (bad : ¬ ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2) :
    2799 / 25000 ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2 := by
  classical
  obtain ⟨c,hc,ho⟩ := sorted_classes G col
  let n : ℝ := Fintype.card V
  have np : 0 < n := by unfold n; exact_mod_cast hn
  let m (i : Fin 4) := 2 * count c i / n
  let e (i j : Fin 4) := 50 * cell G c i j / n ^ 2
  have mass (w : Fin 4 → ℝ) :
      m 0*w 0 + m 1*w 1 + m 2*w 2 + m 3*w 3 = 2 * (∑ x, w (c x)) / n := by
    rw [← mass_identity, Fin.sum_univ_four]
    dsimp only [m]
    ring
  have total : m 0 + m 1 + m 2 + m 3 = 2 := by
    have hm := mass (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at hm
    rw [hm]
    change 2 * n / n = 2
    field_simp
  have test (A B C D : ℝ) (ba : Box A) (bb : Box B) (bc : Box C) (bd : Box D)
      (hs : m 0*A + m 1*B + m 2*C + m 3*D = 1) :
      1 < e 0 1*A*B + e 0 2*A*C + e 0 3*A*D + e 1 2*B*C + e 1 3*B*D + e 2 3*C*D := by
    let w : Fin 4 → ℝ := ![A,B,C,D]
    have bw (i : Fin 4) : Box (w i) := by
      fin_cases i
      · exact ba
      · exact bb
      · exact bc
      · exact bd
    have hm := mass w
    change m 0*A + m 1*B + m 2*C + m 3*D = _ at hm
    rw [hs] at hm
    have he := (div_eq_iff np.ne').mp hm.symm
    have hs' : (∑ x, w (c x)) = (Fintype.card V : ℝ)/2 := by
      change _ = n/2
      linarith
    have low : n^2 < 25 * (∑ x, ∑ y, if G.Adj x y then w (c x) * w (c y) else 0) :=
      lt_of_not_ge fun h => bad (fractional_round G (fun x => w (c x)) (fun x => bw (c x)) hs' h)
    rw [six_terms G c hc w] at low
    change n^2 < 25 * (2 * (cell G c 0 1*A*B + cell G c 0 2*A*C + cell G c 0 3*A*D +
      cell G c 1 2*B*C + cell G c 1 3*B*D + cell G c 2 3*C*D)) at low
    apply lt_of_mul_lt_mul_right _ (sq_nonneg n)
    dsimp only [e]
    field_simp
    linarith
  have order : Antitone m :=
    fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ho h) (by norm_num)) np.le
  have nonneg : 0 ≤ m 3 := by
    dsimp only [m,count]
    positivity
  have upper : m 0 < 1 := by
    by_contra! hm
    have p : 0 < m 0 := by linarith
    have z : Box 0 := ⟨le_rfl,zero_le_one⟩
    have q := test (1 / m 0) 0 0 0 ⟨by positivity, (div_le_one p).mpr hm⟩ z z z
      (by simp [p.ne'])
    norm_num at q
  have res := fourNumbers (m 0) (m 1) (m 2) (m 3)
    (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3)
    nonneg upper (order (by decide)) (order (by decide)) (order (by decide)) total test
  have he := six_terms G c hc (fun _ => 1)
  simp only [mul_one, FourFlag.quad_all] at he
  have edgeEq : e 0 1 + e 0 2 + e 0 3 + e 1 2 + e 1 3 + e 2 3 =
      50 * ((G.edgeSet.ncard : ℝ) / n^2) := by
    dsimp only [e]
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← mul_div_assoc]
    congr 1
    linarith
  rw [edgeEq] at res
  change _ ≤ (G.edgeSet.ncard : ℝ) / n^2
  linarith

end FourColour

noncomputable section
namespace FourFlag

variable {V : Type} [Fintype V]
def mass (S : Set V) : ℝ := (S.ncard : ℝ) / Fintype.card V
def wt (G : SimpleGraph V) (S : Set V) : ℝ :=
  ((G.induce S).edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2

def Good (G : SimpleGraph V) : Prop :=
  (∀ x y, ¬ G.Adj x y → mass (G.neighborSet x ∪ G.neighborSet y) ≤ 2/5) ∧
  (∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
    mass (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z) ≤ 1/2 ∧
    2 * mass (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z)ᶜ ^ 2 ≤
      25 * wt G (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z)ᶜ)

def Edges (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ x y, G.Adj x y →
    4 * mass (G.neighborSet x ∪ G.neighborSet y)ᶜ ^ 2 ≤
      50 * wt G (G.neighborSet x ∪ G.neighborSet y)ᶜ + (18/5)*(s - 1/2)

def Goal (G : SimpleGraph V) (x y : V) : Prop :=
  let s := mass (G.neighborSet x) + mass (G.neighborSet y)
  G.CliqueFree 3 → G.Adj x y → mass (G.neighborSet x) ≤ mass (G.neighborSet y) →
  1/2 ≤ s → s ≤ 261/500 →
  (∀ u v, G.Adj u v → mass (G.neighborSet u) + mass (G.neighborSet v) ≤ s) →
  2799 / 25000 ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2 →
  Good G → Edges G s → False

end FourFlag
end

/-!
# Local density constraints for a graph with no sparse half

We test fractional half-sets constant on both sides of a cut. We then apply
the resulting lower bound after deleting one neighborhood at a time. Summing
over the deleted neighborhoods gives the bound on independent pairs.
-/

noncomputable section
namespace FourFlag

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
    3 * n ≤ 5 * w := by
  have hpt (x : V) (hx : x ∈ A) :
      5/2 * w^2 + 10*w*d x ≤ 25*E + 50*(d x^2 - z x) := by
    linarith only [sq_nonneg (w - 6*d x), hdens x hx]
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hw,
    hd, hz] at hsum
  have hmin : w^2 ≤ 6*E := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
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
    (h1 : ∀ x ∈ S, (Fintype.card V : ℝ) ≤ 2 * (S \ G.neighborSet x).ncard) :
    3 * (Fintype.card V : ℝ) ≤ 5 * S.ncard := by
  classical
  let A := S.toFinset
  let d := fun x => ∑ y ∈ A, if G.Adj x y then (1:ℝ) else 0
  let z := fun x => ∑ y ∈ A, if G.Adj x y then d y else 0
  have hmem (x : V) (hx : x ∈ A) : x ∈ S := Set.mem_toFinset.mp hx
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
    have h := count_lower G hn no _ (h1 x (hmem x hx))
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
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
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
    refine (div_le_iff₀ hn').2 ?_
    linarith only [many_vertices G hn htri no Tᶜ h0 h1, size_add T]
  · intro x y z hxy hxz hyz
    let T := G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z
    have ht : mass T ≤ 1/2 := (div_le_iff₀ hn').2 (by linarith only [htr x y z hxy hxz hyz])
    exact ⟨ht, large_lower G hn no Tᶜ (by linarith [mass_add hn T])⟩
  · intro x y hxy
    refine edge_bound G hn no he _ s hs (le_trans ?_ (hmax x y hxy))
    unfold mass
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact_mod_cast Set.ncard_union_le (G.neighborSet x) (G.neighborSet y)

end FourFlag
end

/-! A record of the adjacencies between the two roots and four probes.
The roots x,y are always adjacent. -/
namespace FourFlag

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

def Bits.swapA (p : Bits) : Bits :=
  ⟨p.xb,p.yb,p.xa,p.ya,p.ab,p.xc,p.yc,p.bc,p.ac,p.xd,p.yd,p.bd,p.ad,p.cd⟩

def Bits.swapB (p : Bits) : Bits :=
  ⟨p.xa,p.ya,p.xc,p.yc,p.ac,p.xb,p.yb,p.ab,p.bc,p.xd,p.yd,p.ad,p.cd,p.bd⟩

def Bits.swapC (p : Bits) : Bits :=
  ⟨p.xa,p.ya,p.xb,p.yb,p.ab,p.xd,p.yd,p.ad,p.bd,p.xc,p.yc,p.ac,p.bc,p.cd⟩

def symB (f : Bits → ℤ) (p : Bits) : ℤ :=
  f p + f p.swapA

def symC (f : Bits → ℤ) (p : Bits) : ℤ :=
  symB f p + symB f p.swapB + symB f p.swapA.swapB

def symD (f : Bits → ℤ) (p : Bits) : ℤ :=
  symC f p + symC f p.swapC + symC f p.swapB.swapC + symC f p.swapA.swapB.swapC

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

def noTri (a b c : Bool) : Bool := !(a && b && c)

def Bits.valid (p : Bits) : Bool :=
  noTri true p.xa p.ya && noTri true p.xb p.yb &&
  noTri true p.xc p.yc && noTri true p.xd p.yd &&
  noTri p.xa p.xb p.ab && noTri p.ya p.yb p.ab &&
  noTri p.xa p.xc p.ac && noTri p.ya p.yc p.ac &&
  noTri p.xa p.xd p.ad && noTri p.ya p.yd p.ad &&
  noTri p.xb p.xc p.bc && noTri p.yb p.yc p.bc &&
  noTri p.xb p.xd p.bd && noTri p.yb p.yd p.bd &&
  noTri p.xc p.xd p.cd && noTri p.yc p.yd p.cd &&
  noTri p.ab p.ac p.bc && noTri p.ab p.ad p.bd &&
  noTri p.ac p.ad p.cd && noTri p.bc p.bd p.cd

end FourFlag

namespace FourFlag
open Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)

def arc (u v : V) : Bool := decide (G.Adj u v)

def readBits (a b c d : V) : Bits :=
  ⟨arc G x a, arc G y a, arc G x b, arc G y b, arc G a b,
    arc G x c, arc G y c, arc G a c, arc G b c,
    arc G x d, arc G y d, arc G a d, arc G b d, arc G c d⟩

omit [Fintype V] in
lemma arc_symm (u v : V) : arc G u v = arc G v u := by
  simp only [arc, decide_eq_decide]
  exact G.adj_comm u v

def Safe (f : Bits → ℤ) : Prop :=
  (0 : ℝ) ≤ ∑ a, ∑ b, ∑ c, ∑ d, (f (readBits G x y a b c d) : ℝ)

variable {G x y} {f g : Bits → ℤ}

lemma Safe.add (hf : Safe G x y f) (hg : Safe G x y g) :
    Safe G x y (fun p => f p + g p) := by
  unfold Safe at *
  simp only [Int.cast_add, sum_add_distrib]
  exact add_nonneg hf hg

lemma Safe.swapA (hf : Safe G x y f) : Safe G x y (fun p => f p.swapA) := by
  have eq (a b c d : V) : (readBits G x y a b c d).swapA = readBits G x y b a c d := by
    unfold Bits.swapA readBits
    dsimp
    rw [arc_symm G a b]
  unfold Safe
  simp only [eq]
  rw [sum_comm]
  exact hf

lemma Safe.swapB (hf : Safe G x y f) : Safe G x y (fun p => f p.swapB) := by
  have eq (a b c d : V) : (readBits G x y a b c d).swapB = readBits G x y a c b d := by
    unfold Bits.swapB readBits
    dsimp
    rw [arc_symm G b c]
  unfold Safe
  simp only [eq]
  unfold Safe at hf
  refine le_trans hf (le_of_eq ?_)
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

lemma Safe.swapC (hf : Safe G x y f) : Safe G x y (fun p => f p.swapC) := by
  have eq (a b c d : V) : (readBits G x y a b c d).swapC = readBits G x y a b d c := by
    unfold Bits.swapC readBits
    dsimp
    rw [arc_symm G c d]
  unfold Safe
  simp only [eq]
  unfold Safe at hf
  refine le_trans hf (le_of_eq ?_)
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

lemma Safe.all (hf : Safe G x y f) : Safe G x y (symD f) := by
  have h : Safe G x y (symB f) := hf.add hf.swapA
  have t : Safe G x y (symC f) := (h.add h.swapB).add h.swapB.swapA
  exact ((t.add t.swapC).add t.swapC.swapB).add t.swapC.swapB.swapA

lemma safeOne (q : ∀ a b c : V, (0 : ℝ) ≤ ∑ d, (f (readBits G x y a b c d) : ℝ)) :
    Safe G x y f :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => q a b c

lemma safeTwo (q : ∀ a b : V, (0 : ℝ) ≤ ∑ c, ∑ d, (f (readBits G x y a b c d) : ℝ)) :
    Safe G x y f :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => q a b

lemma gateOne (P : Bool) (k : ℕ) (t : V → ℤ)
    (h : (0 : ℝ) ≤ ∑ d, (t d : ℝ)) :
    (0 : ℝ) ≤ ∑ d, ((if P then (k : ℤ) * t d else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum]
    exact mul_nonneg (Nat.cast_nonneg _) h

lemma gateTwo (P : Bool) (k : ℕ) (t : V → V → ℤ)
    (h : (0 : ℝ) ≤ ∑ c, ∑ d, (t c d : ℝ)) :
    (0 : ℝ) ≤ ∑ c, ∑ d, ((if P then (k : ℤ) * t c d else 0 : ℤ) : ℝ) := by
  cases P
  · simp
  · simp only [if_true, Int.cast_mul, Int.cast_natCast, ← mul_sum]
    exact mul_nonneg (Nat.cast_nonneg _) h

lemma squareOK (t : V → ℤ) :
    (0 : ℝ) ≤ ∑ c, ∑ d, ((t c * t d : ℤ) : ℝ) := by
  simp only [Int.cast_mul, ← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

lemma pairedOK (t : V → V → ℤ) (k : ℕ) :
    (0 : ℝ) ≤ ∑ a, ∑ b, ∑ c, ∑ d,
      (((k : ℤ) * (t a b * t c d) : ℤ) : ℝ) := by
  simp only [Int.cast_mul, Int.cast_natCast, ← mul_sum, ← sum_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

lemma fail_of_valid (hf : Safe G x y f) (h : G.CliqueFree 3) (hxy : G.Adj x y)
    (bad : ∀ p : Bits, p.valid = true → symD f p < 0) : False := by
  have e (a b c : V) : noTri (arc G a b) (arc G a c) (arc G b c) = true := by
    by_cases hab : G.Adj a b
    · by_cases hac : G.Adj a c
      · have hbc := G.isIndepSet_neighborSet_of_triangleFree h a
        have hb : ¬ G.Adj b c := by
          intro h'
          exact hbc hab hac h'.ne h'
        simp [noTri, arc, hb]
      simp [noTri, arc, hac]
    simp [noTri, arc, hab]
  have ex (a : V) : noTri true (arc G x a) (arc G y a) = true := by
    simpa [arc, hxy] using e x y a
  have ok (a b c d : V) : (readBits G x y a b c d).valid = true := by
    simp only [readBits, Bits.valid, e, ex, Bool.and_self]
  have : Nonempty V := ⟨x⟩
  refine (not_lt_of_ge hf.all) ?_
  refine sum_neg (fun a _ => ?_) univ_nonempty
  refine sum_neg (fun b _ => ?_) univ_nonempty
  refine sum_neg (fun c _ => ?_) univ_nonempty
  refine sum_neg (fun d _ => ?_) univ_nonempty
  exact_mod_cast bad _ (ok a b c d)

end FourFlag

namespace FourFlag
open Finset
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)

structure Data : Prop where
  xy : G.Adj x y
  order : mass (G.neighborSet x) ≤ mass (G.neighborSet y)
  low : 1/2 ≤ mass (G.neighborSet x) + mass (G.neighborSet y)
  high : mass (G.neighborSet x) + mass (G.neighborSet y) ≤ 261/500
  max : ∀ u v, G.Adj u v → mass (G.neighborSet u) + mass (G.neighborSet v) ≤
    mass (G.neighborSet x) + mass (G.neighborSet y)
  dense : 2799 / 25000 ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)^2
  good : Good G
  edges : Edges G (mass (G.neighborSet x) + mass (G.neighborSet y))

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

lemma highRootOK (D : Data G x y) :
    (0 : ℝ) ≤ ∑ d, (highRoot (arc G x d) (arc G y d) : ℝ) := by
  simp only [highRoot, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    sum_sub_distrib, ← mul_sum, sum_add_distrib, bitArc, sum_const, card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right D.high (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

lemma orderRootOK (D : Data G x y) :
    (0 : ℝ) ≤ ∑ d, (orderRoot (arc G x d) (arc G y d) : ℝ) := by
  simp only [orderRoot, Int.cast_sub, sum_sub_distrib, bitArc]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right D.order (Nat.cast_nonneg _))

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
  linarith only [mul_le_mul_of_nonneg_right (D.good.1 i j he)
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
  linarith only [mul_le_mul_of_nonneg_right (D.good.2 i j k h₁ h₂ h₃).1
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

lemma densityOK (D : Data G x y) :
    (0 : ℝ) ≤ ∑ c, ∑ d, (density (arc G c d) : ℝ) := by
  have : Nonempty V := ⟨x⟩
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := (le_div_iff₀ (sq_pos_of_pos hn)).mp D.dense
  simp only [density, ib, arc, decide_eq_true_eq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_ite, Int.cast_one, Int.cast_zero, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, quad_all]
  linarith only [hh]

private lemma probeRest_count (S : Set V) (m : V → Bool) (hm : ∀ v, v ∈ S ↔ m v = false) :
    (∑ c, ∑ d, ((if m c || m d then 0 else 25 * ib (arc G c d) - 4 : ℤ) : ℝ)) =
      50 * ((G.induce S).edgeSet.ncard : ℝ) - 4 * (S.ncard : ℝ)^2 := by
  classical
  have hs : (∑ c ∈ S.toFinset, ∑ d ∈ S.toFinset,
        (25 * (if G.Adj c d then (1:ℝ) else 0) - 4)) =
      50 * ((G.induce S).edgeSet.ncard : ℝ) - 4 * (S.ncard : ℝ)^2 := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, quad_eq,
      ← Set.ncard_eq_toFinset_card']
    ring
  have hfilter : S.toFinset = univ.filter (fun c => m c = false) := by
    ext c
    simp [hm]
  have hterm (c d : V) :
      ((if m c || m d then 0 else 25 * ib (arc G c d) - 4 : ℤ) : ℝ) =
      (if m c = false then
        (if m d = false then 25 * (if G.Adj c d then (1:ℝ) else 0) - 4 else 0) else 0) := by
    by_cases h : G.Adj c d <;> cases h₁ : m c <;> cases h₂ : m d <;>
      norm_num [ib, arc, h]
  rw [← hs, hfilter]
  simp only [hterm, sum_filter, sum_ite_irrel, sum_const_zero]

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
  simp [arc] at h
  have hd := (D.good.2 i j k h.1.1 h.1.2 h.2).2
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

end FourFlag

namespace FourFlag
def row0 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab then 788143790500351 * (triRest (p.ya || p.yb || p.ab) (p.yc || p.ac || p.bc) (p.yd || p.ad || p.bd) p.cd) else 0)

def row1 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab then 21331036013810 * (edgeRest (p.yb) (p.yc || p.bc) (p.yd || p.bd) p.cd p.xc p.yc) else 0)

def row2 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 8615085033656 * (edgeRest (p.xa) (p.xc || p.ac) (p.xd || p.ad) p.cd p.xc p.yc) else 0)

def row3 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 357359992921209 * (triRest (p.ya || p.yb || p.ab) (p.yc || p.ac || p.bc) (p.yd || p.ad || p.bd) p.cd) else 0)

def row4 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 754720856679 * (density p.cd) else 0)

def row5 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab then 16519612958593 * (edgeRest (true) (p.yc || p.xc) (p.yd || p.xd) p.cd p.xc p.yc) else 0)

def row6 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab then 12573259260412 * (edgeRest (p.xa) (p.xc || p.ac) (p.xd || p.ad) p.cd p.xc p.yc) else 0)

def row7 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab then 656142831063118 * (triRest (p.xa || p.xb || p.ab) (p.xc || p.ac || p.bc) (p.xd || p.ad || p.bd) p.cd) else 0)

def row8 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 33644984534214 * (edgeRest (p.ya) (p.yc || p.ac) (p.yd || p.ad) p.cd p.xc p.yc) else 0)

def row9 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 305325379886487 * (triRest (p.xa || p.xb || p.ab) (p.xc || p.ac || p.bc) (p.xd || p.ad || p.bd) p.cd) else 0)

def row10 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 62599237005 * (density p.cd) else 0)

def row11 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && p.ab then 9676801417294 * (edgeRest (true) (p.yc || p.xc) (p.yd || p.xd) p.cd p.xc p.yc) else 0)

def row12 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && p.ab then 132970946235192 * (edgeRest (p.ya) (p.yc || p.ac) (p.yd || p.ad) p.cd p.xc p.yc) else 0)

def row13 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 42330554948468 * (edgeRest (true) (p.yc || p.xc) (p.yd || p.xd) p.cd p.xc p.yc) else 0)

def row14 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 190188609237350 * (triRest (p.ya || p.yb || p.ab) (p.yc || p.ac || p.bc) (p.yd || p.ad || p.bd) p.cd) else 0)

def row15 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 149933271125 * (density p.cd) else 0)

def row16 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && p.ab then 508651609657 * (density p.cd) else 0)

def row17 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc then 731138998357290 * (cover2 (p.ab) p.ad p.bd) else 0)

def row18 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc then 208758260022458 * (cover2 (p.bc) p.bd p.cd) else 0)

def row19 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc then 261001254746467 * (orderRoot p.xd p.yd) else 0)

def row20 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc then 4394125419077624 * (edgeMax (p.yc) p.xd p.yd p.yd p.cd) else 0)

def row21 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && p.yc && p.ac && p.bc then 5745988977980072 * (edgeMax (p.ac) p.xd p.yd p.ad p.cd) else 0)

def row22 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 9666772151861480 * (orderRoot p.xd p.yd) else 0)

def row23 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 17990479203522 * (cover2 (p.yc) p.yd p.cd) else 0)

def row24 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && p.yc && !p.ac && !p.bc then 1000349782430 * (highRoot p.xd p.yd) else 0)

def row25 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc then 151020935052616 * (cover2 (p.ab) p.ad p.bd) else 0)

def row26 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && p.yc && p.ac && !p.bc then 417768714638058 * (cover2 (p.bc) p.bd p.cd) else 0)

def row27 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 12720232494295030 * (cover3 (p.ya || p.yc || p.ac) p.yd p.ad p.cd) else 0)

def row28 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 5086747975122849 * (cover3 (p.xb || p.xc || p.bc) p.xd p.bd p.cd) else 0)

def row29 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 7258008655023570 * (cover3 (p.ab || p.ac || p.bc) p.ad p.bd p.cd) else 0)

def row30 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 608497635607332 * (cover2 (p.ya) p.yd p.ad) else 0)

def row31 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 210155916250519 * (cover2 (p.yc) p.yd p.cd) else 0)

def row32 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 10060156045914880 * (cover3 (p.xb || p.xc || p.bc) p.xd p.bd p.cd) else 0)

def row33 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 42467071435079 * (cover2 (p.xb) p.xd p.bd) else 0)

def row34 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 171063523724757 * (cover2 (p.xc) p.xd p.cd) else 0)

def row35 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 7105480512797795 * (cover3 (p.ya || p.yc || p.ac) p.yd p.ad p.cd) else 0)

def row36 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 126649240635284 * (cover2 (p.yc) p.yd p.cd) else 0)

def row37 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 437868909553374 * (cover2 (p.xc) p.xd p.cd) else 0)

def row38 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 1270294877660109 * (cover2 (p.ab) p.ad p.bd) else 0)

def row39 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && p.yc && p.ac && !p.bc then 3042593519612548 * (edgeMax (p.yb) p.xd p.yd p.yd p.bd) else 0)

def row40 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && p.yc && p.ac && !p.bc then 8126674567310451 * (edgeMax (p.ab) p.xd p.yd p.ad p.bd) else 0)

def row41 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 3085967799277708 * (edgeMax (p.xa) p.xd p.yd p.xd p.ad) else 0)

def row42 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 3051672378365534 * (edgeMax (p.ab) p.xd p.yd p.ad p.bd) else 0)

def row43 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 557488081044629 * (cover2 (p.yc) p.yd p.cd) else 0)

def row44 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 381797924360241 * (cover2 (p.xc) p.xd p.cd) else 0)

def row45 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc then 2670007889196894 * (orderRoot p.xd p.yd) else 0)

def row46 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 2235633501029995 * (lowRoot p.xd p.yd) else 0)

def row47 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 3366767403437740 * (orderRoot p.xd p.yd) else 0)

def row48 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 3610620963905591 * (cover3 (p.yb || p.yc || p.bc) p.yd p.bd p.cd) else 0)

def row49 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 2566067042566726 * (cover3 (p.xb || p.xc || p.bc) p.xd p.bd p.cd) else 0)

def row50 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 3270184883586589 * (lowRoot p.xd p.yd) else 0)

def row51 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 6774163847781797 * (orderRoot p.xd p.yd) else 0)

def row52 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 1531900632168602 * (lowRoot p.xd p.yd) else 0)

def row53 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 16710741027931048 * (orderRoot p.xd p.yd) else 0)

def row54 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 14802495373604732 * (cover3 (p.ya || p.yb || p.ab) p.yd p.ad p.bd) else 0)

def row55 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc then 3462956015582052 * (orderRoot p.xd p.yd) else 0)

def row56 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab && !p.xc && !p.yc && p.ac && !p.bc then 303787809044230 * (cover2 (p.yb) p.yd p.bd) else 0)

def row57 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 33633601858215 * (cover2 (p.yc) p.yd p.cd) else 0)

def row58 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 2454467629426289 * (edgeMax (p.ya) p.xd p.yd p.yd p.ad) else 0)

def row59 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 147847804087969 * (cover2 (p.xa) p.xd p.ad) else 0)

def row60 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 254204753181913 * (cover2 (p.xc) p.xd p.cd) else 0)

def row61 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && !p.bc then 545279240261272 * (cover3 (p.yb || p.yc || p.bc) p.yd p.bd p.cd) else 0)

def row62 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 9109430443662774 * (cover3 (p.yb || p.yc || p.bc) p.yd p.bd p.cd) else 0)

def row63 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 1451033111230470 * (cover3 (p.xa || p.xb || p.ab) p.xd p.ad p.bd) else 0)

def row64 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 5787854854952514 * (cover3 (p.xb || p.xc || p.bc) p.xd p.bd p.cd) else 0)

def row65 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 3480978827080038 * (lowRoot p.xd p.yd) else 0)

def row66 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && !p.ac && p.bc then 35102202980034 * (cover2 (p.yb) p.yd p.bd) else 0)

def row67 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 235897265495514 * (cover2 (p.yb) p.yd p.bd) else 0)

def row68 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 383114968665508 * (cover2 (p.yc) p.yd p.cd) else 0)

def row69 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 8733150363377962 * (cover3 (p.xa || p.xb || p.ab) p.xd p.ad p.bd) else 0)

def row70 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 6025438885448281 * (lowRoot p.xd p.yd) else 0)

def row71 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 8682545851412479 * (cover3 (p.ya || p.yb || p.ab) p.yd p.ad p.bd) else 0)

def row72 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && !p.bc then 3964857153386339 * (cover3 (p.xa || p.xb || p.ab) p.xd p.ad p.bd) else 0)

def row73 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 13299716516260364 * (lowRoot p.xd p.yd) else 0)

def row74 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 1220968449629997 * (cover2 (p.ya) p.yd p.ad) else 0)

def row75 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 549307792956871 * (cover2 (p.yc) p.yd p.cd) else 0)

def row76 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 869492815450901 * (cover2 (p.xa) p.xd p.ad) else 0)

def row77 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 148772598244584 * (cover2 (p.xc) p.xd p.cd) else 0)

def row78 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 6147712240642475 * (cover3 (p.ya || p.yb || p.ab) p.yd p.ad p.bd) else 0)

def row79 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab && !p.xc && !p.yc && p.ac && p.bc then 10189624975919888 * (cover3 (p.xa || p.xb || p.ab) p.xd p.ad p.bd) else 0)

def vec80 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-5076) else 3311) else (if v then 3311 else (-2139)))) else (if y then (if u then (if v then 4673 else (-3290)) else (if v then (-3290) else 1959)) else (if u then (if v then 588 else (-158)) else (if v then (-158) else 101))))

def row80 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 3383571 * (vec80 p.xc p.yc p.ac p.bc * vec80 p.xd p.yd p.ad p.bd) else 0)

def vec81 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then (-348) else 7081))) else (if y then (if u then (if v then 3969 else (-3529)) else (if v then (-371) else (-2917))) else (if u then (if v then (-2067) else (-995)) else (if v then (-1971) else (-1932)))))

def row81 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 5205664 * (vec81 p.xc p.yc p.ac p.bc * vec81 p.xd p.yd p.ad p.bd) else 0)

def vec82 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 0 else (-252)))) else (if y then (if u then (if v then 197 else (-4052)) else (if v then (-4052) else 3392)) else (if u then (if v then (-6463) else 2626) else (if v then 2626 else 32))))

def row82 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab then 43392451 * (vec82 p.xc p.yc p.ac p.bc * vec82 p.xd p.yd p.ad p.bd) else 0)

def vec83 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 4791 else (-2784)))) else (if y then (if u then (if v then 4830 else (-1570)) else (if v then (-363) else 1217)) else (if u then (if v then 2366 else 1857) else (if v then 5486 else (-1655)))))

def row83 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 7506496 * (vec83 p.xc p.yc p.ac p.bc * vec83 p.xd p.yd p.ad p.bd) else 0)

def vec84 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-4085) else 198) else (if v then 406 else (-1551)))) else (if y then (if u then 0 else (if v then (-3013) else 4837)) else (if u then (if v then (-2973) else (-1540)) else (if v then (-6067) else 455))))

def row84 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 194175408 * (vec84 p.xc p.yc p.ac p.bc * vec84 p.xd p.yd p.ad p.bd) else 0)

def pair85 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else (-1401))) else (if v then (if e then 4348 else (-1297)) else (if e then 1354 else 547)))) else (if y then (if u then (if v then 0 else (if e then 4348 else (-1297))) else (if v then (if e then 0 else (-2978)) else (if e then 4270 else (-1174)))) else (if u then (if v then 0 else (if e then 1354 else 547)) else (if v then (if e then 4270 else (-1174)) else (if e then (-2111) else (-186))))))

def row85 (p : Bits) : ℤ :=
  6301209 * (pair85 p.xa p.ya p.xb p.yb p.ab * pair85 p.xc p.yc p.xd p.yd p.cd)

def pair86 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else (-2189))) else (if v then (if e then 516 else 2346) else (if e then 2093 else (-913))))) else (if y then (if u then (if v then 0 else (if e then 516 else 2346)) else (if v then (if e then 0 else (-1128)) else (if e then 1044 else 933))) else (if u then (if v then 0 else (if e then 2093 else (-913))) else (if v then (if e then 1044 else 933) else (if e then 7896 else (-2387))))))

def row86 (p : Bits) : ℤ :=
  11621368 * (pair86 p.xa p.ya p.xb p.yb p.ab * pair86 p.xc p.yc p.xd p.yd p.cd)

def vec87 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 4270 else 1335))) else (if y then (if u then (if v then 0 else 2514) else (if v then (-3459) else 5551)) else (if u then (if v then 0 else (-4251)) else (if v then (-3530) else (-598)))))

def row87 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab then 33110682 * (vec87 p.xc p.yc p.ac p.bc * vec87 p.xd p.yd p.ad p.bd) else 0)

def vec88 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 1299 else (-2910)) else (if v then (-2910) else 2702))) else (if y then (if u then (if v then (-5510) else 393) else (if v then 393 else 269)) else (if u then (if v then (-4704) else (-3180)) else (if v then (-3180) else 994))))

def row88 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 19722932 * (vec88 p.xc p.yc p.ac p.bc * vec88 p.xd p.yd p.ad p.bd) else 0)

def pair89 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else (-2252))) else (if v then (if e then 5434 else 178) else (if e then (-729) else (-1871))))) else (if y then (if u then (if v then 0 else (if e then 5434 else 178)) else (if v then (if e then 0 else (-2219)) else (if e then 763 else 235))) else (if u then (if v then 0 else (if e then (-729) else (-1871))) else (if v then (if e then 763 else 235) else (if e then (-4173) else 2033)))))

def row89 (p : Bits) : ℤ :=
  56296629 * (pair89 p.xa p.ya p.xb p.yb p.ab * pair89 p.xc p.yc p.xd p.yd p.cd)

def pair90 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else 2894)) else (if v then (if e then (-1957) else (-1107)) else (if e then (-2081) else 813)))) else (if y then (if u then (if v then 0 else (if e then (-1957) else (-1107))) else (if v then (if e then 0 else 1098) else (if e then (-2511) else (-79)))) else (if u then (if v then 0 else (if e then (-2081) else 813)) else (if v then (if e then (-2511) else (-79)) else (if e then (-7370) else 1841)))))

def row90 (p : Bits) : ℤ :=
  28709504 * (pair90 p.xa p.ya p.xb p.yb p.ab * pair90 p.xc p.yc p.xd p.yd p.cd)

def vec91 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 0 else (-1624)))) else (if y then (if u then (if v then 537 else (-4483)) else (if v then (-4483) else 2918)) else (if u then (if v then (-3907) else 4066) else (if v then 4066 else 187))))

def row91 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab then 12559410 * (vec91 p.xc p.yc p.ac p.bc * vec91 p.xd p.yd p.ad p.bd) else 0)

def vec92 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 2509 else 1187))) else (if y then (if u then (if v then 0 else 1254) else (if v then 0 else (-636))) else (if u then (if v then (-8480) else 3102) else (if v then 2787 else (-1010)))))

def row92 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab then 9270087 * (vec92 p.xc p.yc p.ac p.bc * vec92 p.xd p.yd p.ad p.bd) else 0)

def vec93 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 3763 else (-501)))) else (if y then (if u then (if v then 0 else (-310)) else (if v then 0 else (-3072))) else (if u then (if v then 0 else 4735) else (if v then 5520 else (-4814)))))

def row93 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab then 48234986 * (vec93 p.xc p.yc p.ac p.bc * vec93 p.xd p.yd p.ad p.bd) else 0)

def vec94 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 4603 else 2923))) else (if y then (if u then (if v then 0 else (-5712)) else (if v then 0 else (-1076))) else (if u then (if v then 0 else (-5519)) else (if v then 2079 else 1303))))

def row94 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab then 149855090 * (vec94 p.xc p.yc p.ac p.bc * vec94 p.xd p.yd p.ad p.bd) else 0)

def vec95 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 5235 else 1433))) else (if y then (if u then (if v then 6374 else 1233) else (if v then 744 else 2038)) else (if u then (if v then 31 else 1528) else (if v then 1203 else (-4462)))))

def row95 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 100847703 * (vec95 p.xc p.yc p.ac p.bc * vec95 p.xd p.yd p.ad p.bd) else 0)

def vec96 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 7438 else 2668))) else (if y then (if u then (if v then 0 else 890) else (if v then (-2369) else 2135)) else (if u then (if v then 0 else (-4927)) else (if v then (-756) else (-1322)))))

def row96 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab then 35425565 * (vec96 p.xc p.yc p.ac p.bc * vec96 p.xd p.yd p.ad p.bd) else 0)

def pair97 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else 3166)) else (if v then (if e then 1196 else (-537)) else (if e then 66 else (-2479))))) else (if y then (if u then (if v then 0 else (if e then 1196 else (-537))) else (if v then (if e then 0 else (-5519)) else (if e then 4018 else 2332))) else (if u then (if v then 0 else (if e then 66 else (-2479))) else (if v then (if e then 4018 else 2332) else (if e then (-668) else (-412))))))

def row97 (p : Bits) : ℤ :=
  42607457 * (pair97 p.xa p.ya p.xb p.yb p.ab * pair97 p.xc p.yc p.xd p.yd p.cd)

def pair98 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else (-1803))) else (if v then (if e then 2229 else (-505)) else (if e then 234 else 821)))) else (if y then (if u then (if v then 0 else (if e then 2229 else (-505))) else (if v then (if e then 0 else (-602)) else (if e then (-456) else (-252)))) else (if u then (if v then 0 else (if e then 234 else 821)) else (if v then (if e then (-456) else (-252)) else (if e then (-9026) else 1572)))))

def row98 (p : Bits) : ℤ :=
  169711803 * (pair98 p.xa p.ya p.xb p.yb p.ab * pair98 p.xc p.yc p.xd p.yd p.cd)

def vec99 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 0 else (-1155)))) else (if y then (if u then (if v then 2413 else 5280) else (if v then 5280 else (-1359))) else (if u then (if v then 5382 else (-1694)) else (if v then (-1694) else (-735)))))

def row99 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab then 25438975 * (vec99 p.xc p.yc p.ac p.bc * vec99 p.xd p.yd p.ad p.bd) else 0)

def vec100 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 3359 else 1901))) else (if y then (if u then (if v then 0 else 2106) else (if v then 0 else (-1528))) else (if u then (if v then (-7169) else 4583) else (if v then 1569 else (-1862)))))

def row100 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab then 32089693 * (vec100 p.xc p.yc p.ac p.bc * vec100 p.xd p.yd p.ad p.bd) else 0)

def vec101 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then (-4845) else 3162))) else (if y then (if u then (if v then (-5451) else (-1580)) else (if v then (-245) else (-2944))) else (if u then (if v then (-3956) else (-367)) else (if v then (-2423) else 1985))))

def row101 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 362824423 * (vec101 p.xc p.yc p.ac p.bc * vec101 p.xd p.yd p.ad p.bd) else 0)

def vec102 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then (-383) else (-5140)))) else (if y then (if u then (if v then (-4142) else 4709) else (if v then 3273 else 1239)) else (if u then (if v then (-2552) else 2823) else (if v then 2658 else 549))))

def row102 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 3329793 * (vec102 p.xc p.yc p.ac p.bc * vec102 p.xd p.yd p.ad p.bd) else 0)

def vec103 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-952) else (-4253)) else (if v then (-1098) else (-3474)))) else (if y then (if u then 0 else (if v then (-4380) else 5571)) else (if u then (if v then (-1742) else (-1941)) else (if v then (-3004) else 1299))))

def row103 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 54371353 * (vec103 p.xc p.yc p.ac p.bc * vec103 p.xd p.yd p.ad p.bd) else 0)

def vec104 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 6748 else (-2706)) else (if v then (-247) else 648))) else (if y then (if u then 0 else (if v then 1265 else 1741)) else (if u then (if v then 5691 else (-2830)) else (if v then 428 else (-1202)))))

def row104 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 35392423 * (vec104 p.xc p.yc p.ac p.bc * vec104 p.xd p.yd p.ad p.bd) else 0)

def vec105 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 6100 else (-545)) else (if v then (-545) else 3917))) else (if y then (if u then (if v then (-1692) else 4193) else (if v then 4193 else (-2369))) else (if u then (if v then 477 else (-268)) else (if v then (-268) else (-1686)))))

def row105 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 4061922 * (vec105 p.xc p.yc p.ac p.bc * vec105 p.xd p.yd p.ad p.bd) else 0)

def vec106 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 0 else (-1895)))) else (if y then (if u then (if v then 1020 else 5466) else (if v then 5466 else (-810))) else (if u then (if v then 4033 else (-2989)) else (if v then (-2989) else 911))))

def row106 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab then 4599908 * (vec106 p.xc p.yc p.ac p.bc * vec106 p.xd p.yd p.ad p.bd) else 0)

def vec107 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 5893 else 950))) else (if y then (if u then (if v then 0 else (-4035)) else (if v then 0 else (-1632))) else (if u then (if v then 0 else (-2663)) else (if v then 5824 else (-2100)))))

def row107 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab then 172029491 * (vec107 p.xc p.yc p.ac p.bc * vec107 p.xd p.yd p.ad p.bd) else 0)

def vec108 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 5351 else 3102))) else (if y then (if u then (if v then 4369 else (-1648)) else (if v then 767 else 230)) else (if u then (if v then 5084 else (-1733)) else (if v then 810 else (-3129)))))

def row108 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 23082892 * (vec108 p.xc p.yc p.ac p.bc * vec108 p.xd p.yd p.ad p.bd) else 0)

def vec109 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 6013 else 2027) else (if v then 1334 else 2280))) else (if y then (if u then 0 else (if v then 4930 else (-2128))) else (if u then (if v then 1307 else 1627) else (if v then 3216 else (-3037)))))

def row109 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 237071162 * (vec109 p.xc p.yc p.ac p.bc * vec109 p.xd p.yd p.ad p.bd) else 0)

def vec110 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-924) else (-2203)) else (if v then (-2853) else (-47)))) else (if y then (if u then 0 else (if v then 1226 else (-962))) else (if u then (if v then 8660 else (-2540)) else (if v then 791 else 1281))))

def row110 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 81878189 * (vec110 p.xc p.yc p.ac p.bc * vec110 p.xd p.yd p.ad p.bd) else 0)

def vec111 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else 482) else (if v then 1095 else (-5228)))) else (if y then (if u then 0 else (if v then (-5554) else (-1571))) else (if u then (if v then 0 else 6077) else (if v then (-745) else 657))))

def row111 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && p.ab then 69157270 * (vec111 p.xc p.yc p.ac p.bc * vec111 p.xd p.yd p.ad p.bd) else 0)

def vec112 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (-2783)) else (if v then 2783 else 0))) else (if y then (if u then (if v then 0 else (-4195)) else (if v then 4195 else 0)) else (if u then (if v then 0 else (-4966)) else (if v then 4966 else 0))))

def row112 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 105702187 * (vec112 p.xc p.yc p.ac p.bc * vec112 p.xd p.yd p.ad p.bd) else 0)

def vec113 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else 138) else (if v then (-138) else 0))) else (if y then (if u then (if v then 0 else 168) else (if v then (-168) else 0)) else (if u then (if v then 0 else (-7068)) else (if v then 7068 else 0))))

def row113 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && p.ab then 6695924 * (vec113 p.xc p.yc p.ac p.bc * vec113 p.xd p.yd p.ad p.bd) else 0)

def pair114 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else (-2277))) else (if v then (if e then 4182 else 1741) else (if e then 1801 else (-2252))))) else (if y then (if u then (if v then 0 else (if e then 4182 else 1741)) else (if v then (if e then 0 else (-4228)) else (if e then 1992 else 1937))) else (if u then (if v then 0 else (if e then 1801 else (-2252))) else (if v then (if e then 1992 else 1937) else (if e then 1720 else (-940))))))

def row114 (p : Bits) : ℤ :=
  38935678 * (pair114 p.xa p.ya p.xb p.yb p.ab * pair114 p.xc p.yc p.xd p.yd p.cd)

def vec115 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then (-5462) else (-2945)))) else (if y then (if u then (if v then 0 else (-1165)) else (if v then 0 else 3852)) else (if u then (if v then 3775 else (-4552)) else (if v then (-2233) else 2314))))

def row115 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab then 8896157 * (vec115 p.xc p.yc p.ac p.bc * vec115 p.xd p.yd p.ad p.bd) else 0)

def vec116 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 2173 else 1643))) else (if y then (if u then (if v then 0 else (-4245)) else (if v then 0 else (-276))) else (if u then (if v then 0 else (-7489)) else (if v then (-673) else 4236))))

def row116 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab then 30933954 * (vec116 p.xc p.yc p.ac p.bc * vec116 p.xd p.yd p.ad p.bd) else 0)

def vec117 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 1573 else (-4572)))) else (if y then (if u then (if v then 4592 else 2031) else (if v then 920 else 1903)) else (if u then (if v then 3033 else 4135) else (if v then 4204 else (-1724)))))

def row117 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 143016614 * (vec117 p.xc p.yc p.ac p.bc * vec117 p.xd p.yd p.ad p.bd) else 0)

def vec118 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-1549) else 3932) else (if v then 3932 else (-5159)))) else (if y then (if u then 0 else (if v then 0 else 1510)) else (if u then (if v then 2872 else (-3781)) else (if v then (-3781) else 967))))

def row118 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab then 59646473 * (vec118 p.xc p.yc p.ac p.bc * vec118 p.xd p.yd p.ad p.bd) else 0)

def vec119 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 2487 else (-1082)) else (if v then 3738 else (-815)))) else (if y then (if u then 0 else (if v then (-250) else 6626)) else (if u then (if v then (-3060) else (-3343)) else (if v then (-2982) else (-2146)))))

def row119 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 33924647 * (vec119 p.xc p.yc p.ac p.bc * vec119 p.xd p.yd p.ad p.bd) else 0)

def vec120 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (-3109)) else (if v then (-43) else (-777)))) else (if y then (if u then 0 else (if v then 5370 else (-1176))) else (if u then (if v then 0 else (-3508)) else (if v then 6839 else 659))))

def row120 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && p.ab then 62459280 * (vec120 p.xc p.yc p.ac p.bc * vec120 p.xd p.yd p.ad p.bd) else 0)

def vec121 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 4631 else 1643) else (if v then 1643 else (-152)))) else (if y then (if u then (if v then 3483 else 3084) else (if v then 3084 else (-885))) else (if u then (if v then 5580 else 1692) else (if v then 1692 else (-2080)))))

def row121 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 330306524 * (vec121 p.xc p.yc p.ac p.bc * vec121 p.xd p.yd p.ad p.bd) else 0)

def pair122 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else (-2120))) else (if v then (if e then (-3835) else (-80)) else (if e then 1681 else 1936)))) else (if y then (if u then (if v then 0 else (if e then (-3835) else (-80))) else (if v then (if e then 0 else 5528) else (if e then (-1226) else 81))) else (if u then (if v then 0 else (if e then 1681 else 1936)) else (if v then (if e then (-1226) else 81) else (if e then 3549 else (-2600))))))

def row122 (p : Bits) : ℤ :=
  1511541 * (pair122 p.xa p.ya p.xb p.yb p.ab * pair122 p.xc p.yc p.xd p.yd p.cd)

def vec123 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 0 else (-4946)))) else (if y then (if u then (if v then 4474 else 4557) else (if v then 4557 else 3065)) else (if u then (if v then 1828 else 792) else (if v then 792 else 57))))

def row123 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && p.xb && !p.yb && !p.ab then 43358142 * (vec123 p.xc p.yc p.ac p.bc * vec123 p.xd p.yd p.ad p.bd) else 0)

def vec124 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then (-5071) else (-5701)))) else (if y then (if u then (if v then 0 else 3710) else (if v then 0 else 5082)) else (if u then (if v then 81 else (-609)) else (if v then 1222 else 568))))

def row124 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && !p.ab then 66098555 * (vec124 p.xc p.yc p.ac p.bc * vec124 p.xd p.yd p.ad p.bd) else 0)

def vec125 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 927 else 1758))) else (if y then (if u then (if v then 0 else (-2467)) else (if v then 0 else 2072)) else (if u then (if v then 0 else (-7993)) else (if v then (-2543) else 3912))))

def row125 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && p.yb && p.ab then 4222015 * (vec125 p.xc p.yc p.ac p.bc * vec125 p.xd p.yd p.ad p.bd) else 0)

def vec126 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 4582 else (-4890)))) else (if y then (if u then (if v then 1493 else 1886) else (if v then (-1124) else 1957)) else (if u then (if v then 4961 else 2160) else (if v then 3747 else (-944)))))

def row126 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 117251182 * (vec126 p.xc p.yc p.ac p.bc * vec126 p.xd p.yd p.ad p.bd) else 0)

def vec127 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then 0 else (if v then 7196 else 1116))) else (if y then (if u then (if v then 0 else (-1965)) else (if v then (-2043) else 1488)) else (if u then (if v then 0 else (-5467)) else (if v then 2605 else 208))))

def row127 (p : Bits) : ℤ :=
  (if p.xa && !p.ya && !p.xb && !p.yb && p.ab then 1928390 * (vec127 p.xc p.yc p.ac p.bc * vec127 p.xd p.yd p.ad p.bd) else 0)

def vec128 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 186 else 5268) else (if v then 5268 else (-2931)))) else (if y then (if u then 0 else (if v then 0 else 334)) else (if u then (if v then 3279 else (-3529)) else (if v then (-3529) else 324))))

def row128 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && p.yb && !p.ab then 29763268 * (vec128 p.xc p.yc p.ac p.bc * vec128 p.xd p.yd p.ad p.bd) else 0)

def vec129 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-2440) else 1112) else (if v then 4630 else (-1887)))) else (if y then (if u then 0 else (if v then (-3040) else 3387)) else (if u then (if v then (-6378) else 356) else (if v then (-2485) else (-332)))))

def row129 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && !p.ab then 56770703 * (vec129 p.xc p.yc p.ac p.bc * vec129 p.xd p.yd p.ad p.bd) else 0)

def vec130 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else 814) else (if v then (-2212) else 4871))) else (if y then (if u then 0 else (if v then 5829 else 587)) else (if u then (if v then 0 else (-6027)) else (if v then 217 else (-126)))))

def row130 (p : Bits) : ℤ :=
  (if !p.xa && p.ya && !p.xb && !p.yb && p.ab then 75019322 * (vec130 p.xc p.yc p.ac p.bc * vec130 p.xd p.yd p.ad p.bd) else 0)

def vec131 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then (-2880) else 1979) else (if v then 1979 else (-4512)))) else (if y then (if u then (if v then 5925 else (-732)) else (if v then (-732) else 2642)) else (if u then (if v then 1791 else 2873) else (if v then 2873 else (-802)))))

def row131 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 121077897 * (vec131 p.xc p.yc p.ac p.bc * vec131 p.xd p.yd p.ad p.bd) else 0)

def vec132 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (-3217)) else (if v then 3217 else 0))) else (if y then (if u then (if v then 0 else (-3784)) else (if v then 3784 else 0)) else (if u then (if v then 0 else (-5033)) else (if v then 5033 else 0))))

def row132 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && !p.ab then 21518369 * (vec132 p.xc p.yc p.ac p.bc * vec132 p.xd p.yd p.ad p.bd) else 0)

def vec133 (x y u v : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else 37) else (if v then (-37) else 0))) else (if y then (if u then (if v then 0 else (-6891)) else (if v then 6891 else 0)) else (if u then (if v then 0 else (-1587)) else (if v then 1587 else 0))))

def row133 (p : Bits) : ℤ :=
  (if !p.xa && !p.ya && !p.xb && !p.yb && p.ab then 26939037 * (vec133 p.xc p.yc p.ac p.bc * vec133 p.xd p.yd p.ad p.bd) else 0)

def pair134 (x y u v e : Bool) : ℤ :=
  (if x then (if y then 0 else (if u then (if v then 0 else (if e then 0 else 5949)) else (if v then (if e then (-4523) else (-14)) else (if e then (-1945) else (-1375))))) else (if y then (if u then (if v then 0 else (if e then (-4523) else (-14))) else (if v then (if e then 0 else (-334)) else (if e then (-366) else 1738))) else (if u then (if v then 0 else (if e then (-1945) else (-1375))) else (if v then (if e then (-366) else 1738) else (if e then 2373 else (-534))))))

def row134 (p : Bits) : ℤ :=
  6316966 * (pair134 p.xa p.ya p.xb p.yb p.ab * pair134 p.xc p.yc p.xd p.yd p.cd)

def score (p : Bits) : ℤ :=
  (((((((row0 p + row1 p) + (row2 p + row3 p)) + ((row4 p + row5 p) + (row6 p + row7 p))) + (((row8 p + row9 p) + (row10 p + row11 p)) + ((row12 p + row13 p) + (row14 p + row15 p)))) + ((((row16 p + row17 p) + (row18 p + row19 p)) + ((row20 p + row21 p) + (row22 p + row23 p))) + (((row24 p + row25 p) + (row26 p + row27 p)) + ((row28 p + row29 p) + (row30 p + (row31 p + row32 p)))))) + (((((row33 p + row34 p) + (row35 p + row36 p)) + ((row37 p + row38 p) + (row39 p + row40 p))) + (((row41 p + row42 p) + (row43 p + row44 p)) + ((row45 p + row46 p) + (row47 p + (row48 p + row49 p))))) + ((((row50 p + row51 p) + (row52 p + row53 p)) + ((row54 p + row55 p) + (row56 p + row57 p))) + (((row58 p + row59 p) + (row60 p + row61 p)) + ((row62 p + row63 p) + (row64 p + (row65 p + row66 p))))))) + ((((((row67 p + row68 p) + (row69 p + row70 p)) + ((row71 p + row72 p) + (row73 p + row74 p))) + (((row75 p + row76 p) + (row77 p + row78 p)) + ((row79 p + row80 p) + (row81 p + (row82 p + row83 p))))) + ((((row84 p + row85 p) + (row86 p + row87 p)) + ((row88 p + row89 p) + (row90 p + row91 p))) + (((row92 p + row93 p) + (row94 p + row95 p)) + ((row96 p + row97 p) + (row98 p + (row99 p + row100 p)))))) + (((((row101 p + row102 p) + (row103 p + row104 p)) + ((row105 p + row106 p) + (row107 p + row108 p))) + (((row109 p + row110 p) + (row111 p + row112 p)) + ((row113 p + row114 p) + (row115 p + (row116 p + row117 p))))) + ((((row118 p + row119 p) + (row120 p + row121 p)) + ((row122 p + row123 p) + (row124 p + row125 p))) + (((row126 p + row127 p) + (row128 p + row129 p)) + ((row130 p + row131 p) + (row132 p + (row133 p + row134 p))))))))
end FourFlag

namespace FourFlag

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

lemma row0OK (D : Data G x y) : Safe G x y row0 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    788143790500351 _ (triRestOK D y a b)

lemma row1OK (D : Data G x y) : Safe G x y row1 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    21331036013810 _ (edgeRestOK D y b)

lemma row2OK (D : Data G x y) : Safe G x y row2 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    8615085033656 _ (edgeRestOK D x a)

lemma row3OK (D : Data G x y) : Safe G x y row3 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    357359992921209 _ (triRestOK D y a b)

lemma row4OK (D : Data G x y) : Safe G x y row4 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    754720856679 _ (densityOK D)

lemma row5OK (D : Data G x y) : Safe G x y row5 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    16519612958593 _ (edgeRestXYOK D)

lemma row6OK (D : Data G x y) : Safe G x y row6 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    12573259260412 _ (edgeRestOK D x a)

lemma row7OK (D : Data G x y) : Safe G x y row7 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    656142831063118 _ (triRestOK D x a b)

lemma row8OK (D : Data G x y) : Safe G x y row8 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    33644984534214 _ (edgeRestOK D y a)

lemma row9OK (D : Data G x y) : Safe G x y row9 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    305325379886487 _ (triRestOK D x a b)

lemma row10OK (D : Data G x y) : Safe G x y row10 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    62599237005 _ (densityOK D)

lemma row11OK (D : Data G x y) : Safe G x y row11 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    9676801417294 _ (edgeRestXYOK D)

lemma row12OK (D : Data G x y) : Safe G x y row12 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    132970946235192 _ (edgeRestOK D y a)

lemma row13OK (D : Data G x y) : Safe G x y row13 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    42330554948468 _ (edgeRestXYOK D)

lemma row14OK (D : Data G x y) : Safe G x y row14 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    190188609237350 _ (triRestOK D y a b)

lemma row15OK (D : Data G x y) : Safe G x y row15 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    149933271125 _ (densityOK D)

lemma row16OK (D : Data G x y) : Safe G x y row16 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    508651609657 _ (densityOK D)

lemma row17OK (D : Data G x y) : Safe G x y row17 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    731138998357290 _ (cover2OK D a b)

lemma row18OK (D : Data G x y) : Safe G x y row18 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    208758260022458 _ (cover2OK D b c)

lemma row19OK (D : Data G x y) : Safe G x y row19 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    261001254746467 _ (orderRootOK D)

lemma row20OK (D : Data G x y) : Safe G x y row20 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    4394125419077624 _ (edgeMaxOK D y c)

lemma row21OK (D : Data G x y) : Safe G x y row21 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && (arc G b c))
    5745988977980072 _ (edgeMaxOK D a c)

lemma row22OK (D : Data G x y) : Safe G x y row22 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    9666772151861480 _ (orderRootOK D)

lemma row23OK (D : Data G x y) : Safe G x y row23 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    17990479203522 _ (cover2OK D y c)

lemma row24OK (D : Data G x y) : Safe G x y row24 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && !(arc G a c) && !(arc G b c))
    1000349782430 _ (highRootOK D)

lemma row25OK (D : Data G x y) : Safe G x y row25 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    151020935052616 _ (cover2OK D a b)

lemma row26OK (D : Data G x y) : Safe G x y row26 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    417768714638058 _ (cover2OK D b c)

lemma row27OK (D : Data G x y) : Safe G x y row27 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    12720232494295030 _ (cover3OK D y a c)

lemma row28OK (D : Data G x y) : Safe G x y row28 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    5086747975122849 _ (cover3OK D x b c)

lemma row29OK (D : Data G x y) : Safe G x y row29 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    7258008655023570 _ (cover3OK D a b c)

lemma row30OK (D : Data G x y) : Safe G x y row30 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    608497635607332 _ (cover2OK D y a)

lemma row31OK (D : Data G x y) : Safe G x y row31 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    210155916250519 _ (cover2OK D y c)

lemma row32OK (D : Data G x y) : Safe G x y row32 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    10060156045914880 _ (cover3OK D x b c)

lemma row33OK (D : Data G x y) : Safe G x y row33 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    42467071435079 _ (cover2OK D x b)

lemma row34OK (D : Data G x y) : Safe G x y row34 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    171063523724757 _ (cover2OK D x c)

lemma row35OK (D : Data G x y) : Safe G x y row35 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    7105480512797795 _ (cover3OK D y a c)

lemma row36OK (D : Data G x y) : Safe G x y row36 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    126649240635284 _ (cover2OK D y c)

lemma row37OK (D : Data G x y) : Safe G x y row37 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    437868909553374 _ (cover2OK D x c)

lemma row38OK (D : Data G x y) : Safe G x y row38 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    1270294877660109 _ (cover2OK D a b)

lemma row39OK (D : Data G x y) : Safe G x y row39 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    3042593519612548 _ (edgeMaxOK D y b)

lemma row40OK (D : Data G x y) : Safe G x y row40 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && (arc G y c) && (arc G a c) && !(arc G b c))
    8126674567310451 _ (edgeMaxOK D a b)

lemma row41OK (D : Data G x y) : Safe G x y row41 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    3085967799277708 _ (edgeMaxOK D x a)

lemma row42OK (D : Data G x y) : Safe G x y row42 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    3051672378365534 _ (edgeMaxOK D a b)

lemma row43OK (D : Data G x y) : Safe G x y row43 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    557488081044629 _ (cover2OK D y c)

lemma row44OK (D : Data G x y) : Safe G x y row44 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    381797924360241 _ (cover2OK D x c)

lemma row45OK (D : Data G x y) : Safe G x y row45 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2670007889196894 _ (orderRootOK D)

lemma row46OK (D : Data G x y) : Safe G x y row46 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2235633501029995 _ (lowRootOK D)

lemma row47OK (D : Data G x y) : Safe G x y row47 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    3366767403437740 _ (orderRootOK D)

lemma row48OK (D : Data G x y) : Safe G x y row48 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    3610620963905591 _ (cover3OK D y b c)

lemma row49OK (D : Data G x y) : Safe G x y row49 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    2566067042566726 _ (cover3OK D x b c)

lemma row50OK (D : Data G x y) : Safe G x y row50 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    3270184883586589 _ (lowRootOK D)

lemma row51OK (D : Data G x y) : Safe G x y row51 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    6774163847781797 _ (orderRootOK D)

lemma row52OK (D : Data G x y) : Safe G x y row52 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    1531900632168602 _ (lowRootOK D)

lemma row53OK (D : Data G x y) : Safe G x y row53 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    16710741027931048 _ (orderRootOK D)

lemma row54OK (D : Data G x y) : Safe G x y row54 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    14802495373604732 _ (cover3OK D y a b)

lemma row55OK (D : Data G x y) : Safe G x y row55 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    3462956015582052 _ (orderRootOK D)

lemma row56OK (D : Data G x y) : Safe G x y row56 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    303787809044230 _ (cover2OK D y b)

lemma row57OK (D : Data G x y) : Safe G x y row57 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    33633601858215 _ (cover2OK D y c)

lemma row58OK (D : Data G x y) : Safe G x y row58 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    2454467629426289 _ (edgeMaxOK D y a)

lemma row59OK (D : Data G x y) : Safe G x y row59 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    147847804087969 _ (cover2OK D x a)

lemma row60OK (D : Data G x y) : Safe G x y row60 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    254204753181913 _ (cover2OK D x c)

lemma row61OK (D : Data G x y) : Safe G x y row61 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && !(arc G b c))
    545279240261272 _ (cover3OK D y b c)

lemma row62OK (D : Data G x y) : Safe G x y row62 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    9109430443662774 _ (cover3OK D y b c)

lemma row63OK (D : Data G x y) : Safe G x y row63 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    1451033111230470 _ (cover3OK D x a b)

lemma row64OK (D : Data G x y) : Safe G x y row64 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    5787854854952514 _ (cover3OK D x b c)

lemma row65OK (D : Data G x y) : Safe G x y row65 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    3480978827080038 _ (lowRootOK D)

lemma row66OK (D : Data G x y) : Safe G x y row66 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && !(arc G a c) && (arc G b c))
    35102202980034 _ (cover2OK D y b)

lemma row67OK (D : Data G x y) : Safe G x y row67 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    235897265495514 _ (cover2OK D y b)

lemma row68OK (D : Data G x y) : Safe G x y row68 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    383114968665508 _ (cover2OK D y c)

lemma row69OK (D : Data G x y) : Safe G x y row69 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    8733150363377962 _ (cover3OK D x a b)

lemma row70OK (D : Data G x y) : Safe G x y row70 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    6025438885448281 _ (lowRootOK D)

lemma row71OK (D : Data G x y) : Safe G x y row71 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    8682545851412479 _ (cover3OK D y a b)

lemma row72OK (D : Data G x y) : Safe G x y row72 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && !(arc G b c))
    3964857153386339 _ (cover3OK D x a b)

lemma row73OK (D : Data G x y) : Safe G x y row73 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    13299716516260364 _ (lowRootOK D)

lemma row74OK (D : Data G x y) : Safe G x y row74 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    1220968449629997 _ (cover2OK D y a)

lemma row75OK (D : Data G x y) : Safe G x y row75 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    549307792956871 _ (cover2OK D y c)

lemma row76OK (D : Data G x y) : Safe G x y row76 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    869492815450901 _ (cover2OK D x a)

lemma row77OK (D : Data G x y) : Safe G x y row77 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    148772598244584 _ (cover2OK D x c)

lemma row78OK (D : Data G x y) : Safe G x y row78 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    6147712240642475 _ (cover3OK D y a b)

lemma row79OK (D : Data G x y) : Safe G x y row79 := by
  refine safeOne (fun a b c => ?_)
  exact gateOne (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b) && !(arc G x c) && !(arc G y c) && (arc G a c) && (arc G b c))
    10189624975919888 _ (cover3OK D x a b)

lemma row80OK (_D : Data G x y) : Safe G x y row80 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3383571 _ (squareOK (fun z => vec80 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row81OK (_D : Data G x y) : Safe G x y row81 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    5205664 _ (squareOK (fun z => vec81 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row82OK (_D : Data G x y) : Safe G x y row82 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    43392451 _ (squareOK (fun z => vec82 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row83OK (_D : Data G x y) : Safe G x y row83 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    7506496 _ (squareOK (fun z => vec83 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row84OK (_D : Data G x y) : Safe G x y row84 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    194175408 _ (squareOK (fun z => vec84 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row85OK (_D : Data G x y) : Safe G x y row85 := by
  exact pairedOK (fun u v => pair85 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 6301209

lemma row86OK (_D : Data G x y) : Safe G x y row86 := by
  exact pairedOK (fun u v => pair86 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 11621368

lemma row87OK (_D : Data G x y) : Safe G x y row87 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    33110682 _ (squareOK (fun z => vec87 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row88OK (_D : Data G x y) : Safe G x y row88 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    19722932 _ (squareOK (fun z => vec88 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row89OK (_D : Data G x y) : Safe G x y row89 := by
  exact pairedOK (fun u v => pair89 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 56296629

lemma row90OK (_D : Data G x y) : Safe G x y row90 := by
  exact pairedOK (fun u v => pair90 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 28709504

lemma row91OK (_D : Data G x y) : Safe G x y row91 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    12559410 _ (squareOK (fun z => vec91 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row92OK (_D : Data G x y) : Safe G x y row92 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    9270087 _ (squareOK (fun z => vec92 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row93OK (_D : Data G x y) : Safe G x y row93 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    48234986 _ (squareOK (fun z => vec93 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row94OK (_D : Data G x y) : Safe G x y row94 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    149855090 _ (squareOK (fun z => vec94 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row95OK (_D : Data G x y) : Safe G x y row95 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    100847703 _ (squareOK (fun z => vec95 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row96OK (_D : Data G x y) : Safe G x y row96 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    35425565 _ (squareOK (fun z => vec96 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row97OK (_D : Data G x y) : Safe G x y row97 := by
  exact pairedOK (fun u v => pair97 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 42607457

lemma row98OK (_D : Data G x y) : Safe G x y row98 := by
  exact pairedOK (fun u v => pair98 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 169711803

lemma row99OK (_D : Data G x y) : Safe G x y row99 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    25438975 _ (squareOK (fun z => vec99 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row100OK (_D : Data G x y) : Safe G x y row100 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    32089693 _ (squareOK (fun z => vec100 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row101OK (_D : Data G x y) : Safe G x y row101 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    362824423 _ (squareOK (fun z => vec101 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row102OK (_D : Data G x y) : Safe G x y row102 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    3329793 _ (squareOK (fun z => vec102 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row103OK (_D : Data G x y) : Safe G x y row103 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    54371353 _ (squareOK (fun z => vec103 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row104OK (_D : Data G x y) : Safe G x y row104 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    35392423 _ (squareOK (fun z => vec104 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row105OK (_D : Data G x y) : Safe G x y row105 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    4061922 _ (squareOK (fun z => vec105 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row106OK (_D : Data G x y) : Safe G x y row106 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    4599908 _ (squareOK (fun z => vec106 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row107OK (_D : Data G x y) : Safe G x y row107 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    172029491 _ (squareOK (fun z => vec107 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row108OK (_D : Data G x y) : Safe G x y row108 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    23082892 _ (squareOK (fun z => vec108 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row109OK (_D : Data G x y) : Safe G x y row109 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    237071162 _ (squareOK (fun z => vec109 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row110OK (_D : Data G x y) : Safe G x y row110 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    81878189 _ (squareOK (fun z => vec110 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row111OK (_D : Data G x y) : Safe G x y row111 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    69157270 _ (squareOK (fun z => vec111 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row112OK (_D : Data G x y) : Safe G x y row112 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    105702187 _ (squareOK (fun z => vec112 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row113OK (_D : Data G x y) : Safe G x y row113 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    6695924 _ (squareOK (fun z => vec113 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row114OK (_D : Data G x y) : Safe G x y row114 := by
  exact pairedOK (fun u v => pair114 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 38935678

lemma row115OK (_D : Data G x y) : Safe G x y row115 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    8896157 _ (squareOK (fun z => vec115 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row116OK (_D : Data G x y) : Safe G x y row116 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    30933954 _ (squareOK (fun z => vec116 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row117OK (_D : Data G x y) : Safe G x y row117 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    143016614 _ (squareOK (fun z => vec117 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row118OK (_D : Data G x y) : Safe G x y row118 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    59646473 _ (squareOK (fun z => vec118 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row119OK (_D : Data G x y) : Safe G x y row119 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    33924647 _ (squareOK (fun z => vec119 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row120OK (_D : Data G x y) : Safe G x y row120 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    62459280 _ (squareOK (fun z => vec120 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row121OK (_D : Data G x y) : Safe G x y row121 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    330306524 _ (squareOK (fun z => vec121 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row122OK (_D : Data G x y) : Safe G x y row122 := by
  exact pairedOK (fun u v => pair122 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 1511541

lemma row123OK (_D : Data G x y) : Safe G x y row123 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && (arc G x b) && !(arc G y b) && !(arc G a b))
    43358142 _ (squareOK (fun z => vec123 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row124OK (_D : Data G x y) : Safe G x y row124 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    66098555 _ (squareOK (fun z => vec124 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row125OK (_D : Data G x y) : Safe G x y row125 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && (arc G y b) && (arc G a b))
    4222015 _ (squareOK (fun z => vec125 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row126OK (_D : Data G x y) : Safe G x y row126 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    117251182 _ (squareOK (fun z => vec126 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row127OK (_D : Data G x y) : Safe G x y row127 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo ((arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    1928390 _ (squareOK (fun z => vec127 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row128OK (_D : Data G x y) : Safe G x y row128 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && (arc G y b) && !(arc G a b))
    29763268 _ (squareOK (fun z => vec128 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row129OK (_D : Data G x y) : Safe G x y row129 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    56770703 _ (squareOK (fun z => vec129 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row130OK (_D : Data G x y) : Safe G x y row130 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && (arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    75019322 _ (squareOK (fun z => vec130 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row131OK (_D : Data G x y) : Safe G x y row131 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    121077897 _ (squareOK (fun z => vec131 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row132OK (_D : Data G x y) : Safe G x y row132 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && !(arc G a b))
    21518369 _ (squareOK (fun z => vec132 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row133OK (_D : Data G x y) : Safe G x y row133 := by
  refine safeTwo (fun a b => ?_)
  exact gateTwo (!(arc G x a) && !(arc G y a) && !(arc G x b) && !(arc G y b) && (arc G a b))
    26939037 _ (squareOK (fun z => vec133 (arc G x z) (arc G y z) (arc G a z) (arc G b z)))

lemma row134OK (_D : Data G x y) : Safe G x y row134 := by
  exact pairedOK (fun u v => pair134 (arc G x u) (arc G y u)
    (arc G x v) (arc G y v) (arc G u v)) 6316966


set_option maxHeartbeats 4000000 in
lemma score_pos (D : Data G x y) : Safe G x y score := by
  exact ((((((((row0OK D).add (row1OK D)).add ((row2OK D).add (row3OK D))).add (((row4OK D).add (row5OK D)).add ((row6OK D).add (row7OK D)))).add ((((row8OK D).add (row9OK D)).add ((row10OK D).add (row11OK D))).add (((row12OK D).add (row13OK D)).add ((row14OK D).add (row15OK D))))).add (((((row16OK D).add (row17OK D)).add ((row18OK D).add (row19OK D))).add (((row20OK D).add (row21OK D)).add ((row22OK D).add (row23OK D)))).add ((((row24OK D).add (row25OK D)).add ((row26OK D).add (row27OK D))).add (((row28OK D).add (row29OK D)).add ((row30OK D).add ((row31OK D).add (row32OK D))))))).add ((((((row33OK D).add (row34OK D)).add ((row35OK D).add (row36OK D))).add (((row37OK D).add (row38OK D)).add ((row39OK D).add (row40OK D)))).add ((((row41OK D).add (row42OK D)).add ((row43OK D).add (row44OK D))).add (((row45OK D).add (row46OK D)).add ((row47OK D).add ((row48OK D).add (row49OK D)))))).add (((((row50OK D).add (row51OK D)).add ((row52OK D).add (row53OK D))).add (((row54OK D).add (row55OK D)).add ((row56OK D).add (row57OK D)))).add ((((row58OK D).add (row59OK D)).add ((row60OK D).add (row61OK D))).add (((row62OK D).add (row63OK D)).add ((row64OK D).add ((row65OK D).add (row66OK D)))))))).add (((((((row67OK D).add (row68OK D)).add ((row69OK D).add (row70OK D))).add (((row71OK D).add (row72OK D)).add ((row73OK D).add (row74OK D)))).add ((((row75OK D).add (row76OK D)).add ((row77OK D).add (row78OK D))).add (((row79OK D).add (row80OK D)).add ((row81OK D).add ((row82OK D).add (row83OK D)))))).add (((((row84OK D).add (row85OK D)).add ((row86OK D).add (row87OK D))).add (((row88OK D).add (row89OK D)).add ((row90OK D).add (row91OK D)))).add ((((row92OK D).add (row93OK D)).add ((row94OK D).add (row95OK D))).add (((row96OK D).add (row97OK D)).add ((row98OK D).add ((row99OK D).add (row100OK D))))))).add ((((((row101OK D).add (row102OK D)).add ((row103OK D).add (row104OK D))).add (((row105OK D).add (row106OK D)).add ((row107OK D).add (row108OK D)))).add ((((row109OK D).add (row110OK D)).add ((row111OK D).add (row112OK D))).add (((row113OK D).add (row114OK D)).add ((row115OK D).add ((row116OK D).add (row117OK D)))))).add (((((row118OK D).add (row119OK D)).add ((row120OK D).add (row121OK D))).add (((row122OK D).add (row123OK D)).add ((row124OK D).add (row125OK D)))).add ((((row126OK D).add (row127OK D)).add ((row128OK D).add (row129OK D))).add (((row130OK D).add (row131OK D)).add ((row132OK D).add ((row133OK D).add (row134OK D)))))))))
end FourFlag

/-! Exhaust the fourteen adjacency indicators, ignoring triangles.
The first six root indicators split the check into 64 independent pieces. -/
namespace FourFlag

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits000111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,false,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits001111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,false,true,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits010111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,false,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits011111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨false,true,true,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits100111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,false,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits101111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,false,true,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits110111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,false,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111000 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,false,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111001 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,false,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111010 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,false,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111011 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,false,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111100 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,true,ab,false,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111101 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,true,ab,false,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111110 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,true,ab,true,false,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
lemma bits111111 : ∀ ab ac bc xd yd ad bd cd : Bool,
    let p : Bits := ⟨true,true,true,true,ab,true,true,ac,bc,xd,yd,ad,bd,cd⟩
    p.valid = true → symD score p < 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma score_neg (p : Bits) (h : p.valid = true) : symD score p < 0 := by
  rcases p with ⟨xa,ya,xb,yb,ab,xc,yc,ac,bc,xd,yd,ad,bd,cd⟩
  cases xa <;> cases ya <;> cases xb <;> cases yb <;> cases xc <;> cases yc
  · exact bits000000 ab ac bc xd yd ad bd cd h
  · exact bits000001 ab ac bc xd yd ad bd cd h
  · exact bits000010 ab ac bc xd yd ad bd cd h
  · exact bits000011 ab ac bc xd yd ad bd cd h
  · exact bits000100 ab ac bc xd yd ad bd cd h
  · exact bits000101 ab ac bc xd yd ad bd cd h
  · exact bits000110 ab ac bc xd yd ad bd cd h
  · exact bits000111 ab ac bc xd yd ad bd cd h
  · exact bits001000 ab ac bc xd yd ad bd cd h
  · exact bits001001 ab ac bc xd yd ad bd cd h
  · exact bits001010 ab ac bc xd yd ad bd cd h
  · exact bits001011 ab ac bc xd yd ad bd cd h
  · exact bits001100 ab ac bc xd yd ad bd cd h
  · exact bits001101 ab ac bc xd yd ad bd cd h
  · exact bits001110 ab ac bc xd yd ad bd cd h
  · exact bits001111 ab ac bc xd yd ad bd cd h
  · exact bits010000 ab ac bc xd yd ad bd cd h
  · exact bits010001 ab ac bc xd yd ad bd cd h
  · exact bits010010 ab ac bc xd yd ad bd cd h
  · exact bits010011 ab ac bc xd yd ad bd cd h
  · exact bits010100 ab ac bc xd yd ad bd cd h
  · exact bits010101 ab ac bc xd yd ad bd cd h
  · exact bits010110 ab ac bc xd yd ad bd cd h
  · exact bits010111 ab ac bc xd yd ad bd cd h
  · exact bits011000 ab ac bc xd yd ad bd cd h
  · exact bits011001 ab ac bc xd yd ad bd cd h
  · exact bits011010 ab ac bc xd yd ad bd cd h
  · exact bits011011 ab ac bc xd yd ad bd cd h
  · exact bits011100 ab ac bc xd yd ad bd cd h
  · exact bits011101 ab ac bc xd yd ad bd cd h
  · exact bits011110 ab ac bc xd yd ad bd cd h
  · exact bits011111 ab ac bc xd yd ad bd cd h
  · exact bits100000 ab ac bc xd yd ad bd cd h
  · exact bits100001 ab ac bc xd yd ad bd cd h
  · exact bits100010 ab ac bc xd yd ad bd cd h
  · exact bits100011 ab ac bc xd yd ad bd cd h
  · exact bits100100 ab ac bc xd yd ad bd cd h
  · exact bits100101 ab ac bc xd yd ad bd cd h
  · exact bits100110 ab ac bc xd yd ad bd cd h
  · exact bits100111 ab ac bc xd yd ad bd cd h
  · exact bits101000 ab ac bc xd yd ad bd cd h
  · exact bits101001 ab ac bc xd yd ad bd cd h
  · exact bits101010 ab ac bc xd yd ad bd cd h
  · exact bits101011 ab ac bc xd yd ad bd cd h
  · exact bits101100 ab ac bc xd yd ad bd cd h
  · exact bits101101 ab ac bc xd yd ad bd cd h
  · exact bits101110 ab ac bc xd yd ad bd cd h
  · exact bits101111 ab ac bc xd yd ad bd cd h
  · exact bits110000 ab ac bc xd yd ad bd cd h
  · exact bits110001 ab ac bc xd yd ad bd cd h
  · exact bits110010 ab ac bc xd yd ad bd cd h
  · exact bits110011 ab ac bc xd yd ad bd cd h
  · exact bits110100 ab ac bc xd yd ad bd cd h
  · exact bits110101 ab ac bc xd yd ad bd cd h
  · exact bits110110 ab ac bc xd yd ad bd cd h
  · exact bits110111 ab ac bc xd yd ad bd cd h
  · exact bits111000 ab ac bc xd yd ad bd cd h
  · exact bits111001 ab ac bc xd yd ad bd cd h
  · exact bits111010 ab ac bc xd yd ad bd cd h
  · exact bits111011 ab ac bc xd yd ad bd cd h
  · exact bits111100 ab ac bc xd yd ad bd cd h
  · exact bits111101 ab ac bc xd yd ad bd cd h
  · exact bits111110 ab ac bc xd yd ad bd cd h
  · exact bits111111 ab ac bc xd yd ad bd cd h

end FourFlag

namespace FourFlag

theorem close {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) : Goal G x y := by
  classical
  intro h hxy ho hl hu hm hd hg he
  have D : Data G x y := ⟨hxy,ho,hl,hu,hm,hd,hg,he⟩
  exact fail_of_valid (score_pos D) h hxy score_neg

theorem four_half {V : Type} [Fintype V] (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (ht : G.CliqueFree 3) (hc : G.Colorable 4)
    (he : 250 * G.edgeSet.ncard < 29 * Fintype.card V ^ 2)
    (hs : ∀ x y, G.Adj x y → 500 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) <
      261 * Fintype.card V)
    (h3 : ∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 * (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard < Fintype.card V)
    (u v : V) (huv : G.Adj u v)
    (hl : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hm : ∀ x y, G.Adj x y → (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra no
  have nd : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  let s := mass (G.neighborSet u) + mass (G.neighborSet v)
  have lo : 1/2 ≤ s := by
    unfold s mass
    rw [← add_div, le_div_iff₀ nd]
    have h : (Fintype.card V : ℝ) < 2 *
        ((G.neighborSet u).ncard + ((G.neighborSet v).ncard : ℝ)) := by exact_mod_cast hl
    linarith
  have high : s ≤ 261/500 := by
    unfold s mass
    rw [← add_div, div_le_iff₀ nd]
    have h : 500 * ((G.neighborSet u).ncard + ((G.neighborSet v).ncard : ℝ)) <
        261 * Fintype.card V := by exact_mod_cast hs u v huv
    linarith
  have maxed : ∀ x y, G.Adj x y → mass (G.neighborSet x) + mass (G.neighborSet y) ≤ s := by
    intro x y h
    unfold s mass
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right nd]
    exact_mod_cast hm x y h
  obtain ⟨hg,he'⟩ := good_edges G hn ht he h3 no s lo maxed
  have hd := FourColour.density_lower G hn hc no
  rcases le_total (mass (G.neighborSet u)) (mass (G.neighborSet v)) with h|h
  · exact close G u v ht huv h lo high maxed hd hg he'
  · have eq : mass (G.neighborSet v) + mass (G.neighborSet u) = s := add_comm _ _
    have h' := close G v u
    unfold Goal at h'
    rw [eq] at h'
    exact h' ht huv.symm h lo high maxed hd hg he'

end FourFlag

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1.H1 := by
  intro V _ G n e ht hn hc _ _ he _ _ _ _ _ _ _ _ hs hm h3 _
  obtain ⟨u,v,huv,hl,hmax,_⟩ := hm
  exact FourFlag.four_half G (by change 0 < n; omega) ht hc he hs h3 u v huv hl hmax

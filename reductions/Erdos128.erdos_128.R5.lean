import FormalConjectures.ErdosProblems.«128»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
/-!
# An unconditional three-percent bipartite-deletion theorem for sparse halves

Every finite triangle-free graph which becomes bipartite on deleting at most
3n²/100 edges contains an actual floor(n/2)-vertex set spanning at most n²/50.
There is no degree, parity, regularity, colouring, or independence assumption.
In the only numerical window not settled by uniformly thinning the heavier
shore or extending the lighter shore as a sparse seed, let U be its largest
neighbourhood in the heavy shore of a vertex in the light shore, and W the
rest of the heavy shore. Three explicit fractional halves and one polynomial
certificate settle the entire window. Exact finite rounding finishes.

Credit: @ashnewmanjones for the induced-edge count, @bigdegenenergy for the
lossless finite rounding (#260573), via @damred's merged R1.H2.R1.H1.R3.
The sparse-seed estimate extends Razborov's Theorem 3.6 (arXiv:2104.09406).
The separate 1/25 bipartite-deletion conjecture is discussed in Balogh,
Clemen and Lidický (arXiv:2103.14179). This proves the 3/100 class, not
unrestricted Erdős #128 or that separate conjecture. No priority claim.
-/
namespace OMA.R_Erdos128_erdos_128_R5
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R5.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R5.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R5.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R5.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R5.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R5.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R5.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem totalEnergy :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have totalEnergy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
      energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
    have wu : (fun (_:V)=>(1:ℚ))=mark (univ:Finset V) := by funext x;simp [mark]
    rw[wu,count]
    have z : (∑ x : V, #(univ.filter (G.Adj x))) = 2 * G.edgeSet.ncard := by
      simp_rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
      rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact G.sum_degrees_eq_twice_card_edges
    exact_mod_cast z
  exact @totalEnergy

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R5.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R5.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem alonePlan :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_big:(Fintype.card V:ℚ)/2≤ S.card) (_n0:0<(Fintype.card V:ℚ)), halfPlan G (Fintype.card V) (((Fintype.card V:ℚ)/(2*S.card))^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)) := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R5.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R5.twoShoreExact
  have alonePlan {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S:Finset V)(big:(Fintype.card V:ℚ)/2≤ S.card)(n0:0<(Fintype.card V:ℚ)):
   halfPlan G (Fintype.card V) (((Fintype.card V:ℚ)/(2*S.card))^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)):=by
   let s:ℚ:=Fintype.card V/(2*S.card)
   have sp:0<(S.card:ℚ):=by linarith
   have s0:0≤ s:=by dsimp[s];positivity
   have s1:s≤1:=(div_le_one (by positivity)).2 (by linarith only[big])
   have eq:s*(2*S.card)=Fintype.card V:=div_mul_cancel₀ _ (by positivity)
   have p:=twoShoreExact G S ∅ (by simp) s 0 s0 s1 (by norm_num) (by norm_num)
       (by simp only[zero_mul,add_zero];linarith only[eq])
   rw[partCount G S]at p
   exact mono_plan p (by dsimp[s];apply le_of_eq;ring)
  exact @alonePlan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R5.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R5.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R5.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R5.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R5.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @OMA.R_Erdos128_erdos_128_R5.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @OMA.R_Erdos128_erdos_128_R5.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R5.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R5.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R5.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R5.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P(T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R5.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d(w:V):ℚ:=(B.filter (G.Adj w)).card
   let E(v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover(v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R5.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @OMA.R_Erdos128_erdos_128_R5.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @OMA.R_Erdos128_erdos_128_R5.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @OMA.R_Erdos128_erdos_128_R5.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @OMA.R_Erdos128_erdos_128_R5.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL(w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL(w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R5.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R5.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @OMA.R_Erdos128_erdos_128_R5.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R5.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reflectedPlan :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_s0:0≤ s) (_s1:s≤1) (_mass:s*A.card+(Aᶜ.card:ℚ)=N/2) (_good:s*(G.edgeSet.ncard:ℚ)+(1-s)*((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)-
 s*(1-s)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R5.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R5.mixCost
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.totalEnergy
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have reflectedPlan {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A:Finset V)(s N:ℚ)(nn:N=(Fintype.card V:ℚ))(s0:0≤ s)(s1:s≤1)
   (mass:s*A.card+(Aᶜ.card:ℚ)=N/2)
   (good:s*(G.edgeSet.ncard:ℚ)+(1-s)*((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)-
   s*(1-s)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let w:=fun x=>s*mark A x+1*mark Aᶜ x
   have total:(fun x=>1*mark A x+1*mark Aᶜ x)=(fun _:V=>(1:ℚ)):=by
     funext x;by_cases hx:x∈A <;>simp[mark,hx]
   have sbox(v:V):0≤ w v ∧ w v≤1:=by
     by_cases hv:v∈A
     · simpa only[w,mark,if_pos hv,Finset.mem_compl,not_not,if_neg (not_not.mpr hv),mul_one,mul_zero,add_zero]using And.intro s0 s1
     · simp[w,mark,hv]
   have sm:(∑x:V,w x)=(Fintype.card V:ℚ)/2:=by
     dsimp only[w];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark,one_mul,mass,nn]
   have both:=mixCost G (mark A) (mark Aᶜ) 1 1
   rw[total,totalEnergy,partCount,partCount]at both
   have cross:energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ):=by linarith only[both]
   have cost:energy G w w≤2*(N^2/50):=by
     dsimp only[w];rw[mixCost,partCount,partCount,cross];nlinarith only[good]
   obtain ⟨T,eq,le⟩:=round_to G w (N^2/50) (by positivity) sbox sm.ge cost
   have q:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by rw[←nn];linarith only[le]
   exact ⟨T,eq,by exact_mod_cast q⟩
  exact @reflectedPlan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem crossDecomp :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V), energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-
 ((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R5.mixCost
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.totalEnergy
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have crossDecomp {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A:Finset V): energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-
   ((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ):=by
   have total:(fun x=>1*mark A x+1*mark Aᶜ x)=(fun _:V=>(1:ℚ)):=by
     funext x;by_cases hx:x∈A <;>simp[mark,hx]
   have both:=mixCost G (mark A) (mark Aᶜ) 1 1
   rw[total,totalEnergy,partCount,partCount]at both
   linarith only[both]
  exact @crossDecomp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxBShore :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (A B:Finset V) (_non:B.Nonempty), ∃U:Finset V,U⊆A ∧ (∀x∈U,∀y∈U,¬G.Adj x y) ∧ energy G (mark A) (mark B)≤(B.card:ℚ)*U.card := by
  intro mark energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R5.symmetric
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have maxBShore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(A B:Finset V)(non:B.Nonempty):
   ∃U:Finset V,U⊆A ∧ (∀x∈U,∀y∈U,¬G.Adj x y) ∧ energy G (mark A) (mark B)≤(B.card:ℚ)*U.card:=by
   obtain ⟨v,hv,best⟩:=exists_max_image B (fun v=>(A.filter (G.Adj v)).card) non
   let U:=A.filter (G.Adj v)
   refine ⟨U,filter_subset _ _,?_,?_⟩
   · intro x hx y hy xy
     exact tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,xy⟩)
   · rw[symmetric G, count]
     have sum:(∑b∈B,(A.filter (G.Adj b)).card)≤ B.card*U.card:=by
       calc _ ≤ ∑_b∈B,U.card:=sum_le_sum (fun b hb=>best b hb)
            _=_:=by simp
     exact_mod_cast sum
  exact @maxBShore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem unionCounts :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_disj:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y), energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
 energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B) := by
  intro mark energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R5.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R5.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R5.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R5.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R5.markJoin
  have unionCounts {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B U W:Finset V)(disj:Disjoint U W)(join:U∪W=A)(ind:∀x∈U,∀y∈U,¬G.Adj x y):
   energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
   energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B):=by
   have one:mark A=fun x=>mark U x+1*mark W x:=join ▸ markJoin U W disj
   have h:=partCount G A
   rw[one,quadratic,no_edges G U U ind,partCount]at h
   constructor
   · linarith only[h]
   · rw[symmetric G (mark A),one,linR,symmetric G (mark B) (mark U),symmetric G (mark B) (mark W)];ring
  exact @unionCounts

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem threeAssemble :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_d1:Disjoint U B) (_d2:Disjoint W B) (_d3:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y) (r s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_r0:0≤ r) (_r1:r≤1) (_s0:0≤ s) (_s1:s≤1) (_m1:s*U.card+B.card=N/2) (_m2:r*W.card+B.card=N/2) (_m3:(U.card:ℚ)+(1-r)*W.card=N/2) (_tr:
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+s*energy G (mark U) (mark B)≤ N^2/50 ∨
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+r*energy G (mark W) (mark B)+r^2*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50 ∨
 (1-r)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)-r*(1-r)*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy halfPlan
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R5.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R5.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R5.twoShoreExact
  have unionCounts : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_disj:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y), energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
     energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B) := @OMA.R_Erdos128_erdos_128_R5.unionCounts
  have threeAssemble {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B U W:Finset V)(d1:Disjoint U B)(d2:Disjoint W B)(d3:Disjoint U W)(join:U∪W=A)
   (ind:∀x∈U,∀y∈U,¬G.Adj x y)(r s N:ℚ)(nn:N=(Fintype.card V:ℚ))
   (r0:0≤ r)(r1:r≤1)(s0:0≤ s)(s1:s≤1)
   (m1:s*U.card+B.card=N/2)(m2:r*W.card+B.card=N/2)(m3:(U.card:ℚ)+(1-r)*W.card=N/2)
   (tr:
   ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+s*energy G (mark U) (mark B)≤ N^2/50 ∨
   ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+r*energy G (mark W) (mark B)+r^2*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50 ∨
   (1-r)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)-r*(1-r)*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   have zero:=no_edges G U U ind
   have plan:halfPlan G N (N^2/50):=by
     rcases tr with h|h|h
     · have t:=twoShoreExact G U B d1 s 1 s0 s1 (by norm_num) (by norm_num) (by simpa only[one_mul,←nn]using m1)
       rw[←nn,zero,partCount]at t
       exact mono_plan t (by linarith only[h])
     · have t:=twoShoreExact G W B d2 r 1 r0 r1 (by norm_num) (by norm_num) (by simpa only[one_mul,←nn]using m2)
       rw[←nn,partCount,partCount]at t
       exact mono_plan t (by nlinarith only[h])
     · have t:=twoShoreExact G U W d3 1 (1-r) (by norm_num) (by norm_num) (by linarith only[r1]) (by linarith only[r0]) (by simpa only[one_mul,←nn]using m3)
       rw[←nn,zero,partCount,(unionCounts G A B U W d3 join ind).1]at t
       exact mono_plan t (by nlinarith only[h])
   obtain ⟨f,box,mass,cost⟩:=plan
   obtain ⟨T,eq,le⟩:=round_to G f (N^2/50) (by positivity) box (by rw[←nn];exact mass.ge) (by change energy G f f≤2*(N^2/50);linarith only[cost])
   have q:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by rw[←nn];linarith only[le]
   exact ⟨T,eq,by exact_mod_cast q⟩
  exact @threeAssemble

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem broadCriticalPolynomial {a b g x y:ℚ} (lo:19/50<b)(hi:b<21/50)
 (ab:a+b=1)(bg:b+g=1/2)(cost:x+y≤3/100)(y0:0≤ y)
 (seed:2/5≤ b → 1/50≤ y+b*g/2):
  b*g*(a*(x-1/50)-g*x) ≤ a*(1/50-y)*(x-1/50) := by
 let T:ℚ:=1/50
 let C:ℚ:=3/100
 let L:ℚ := -b^2/2+7*b/25-3/100
 let F(q t:ℚ):ℚ := a*(T-t)*(q-T)-b*g*(a*(q-T)-g*q)
 have ap:0≤ a:=by linarith only[ab,hi]
 have bp:0≤ b:=by linarith only[lo]
 have gp:2/25≤ g:=by linarith only[bg,hi]
 have bs:b^2≤(21/50:ℚ)^2:=by
   nlinarith only[mul_nonneg (sub_nonneg.mpr hi.le) (show 0≤21/50+b by linarith only[bp])]
 have gbl:(19/50:ℚ)*(2/25)≤ b*g:=mul_le_mul lo.le gp (by norm_num) bp
 have ay:a*(T-y)≤ a*T:=mul_le_mul_of_nonneg_left (sub_le_self _ y0) ap
 have neg:0≤ b*g/2-a*(T-y):=by dsimp only[T]at ay ⊢;nlinarith only[gbl,ay,ab,lo]
 have aeq:a=1-b:=by linarith only[ab]
 have geq:g=1/2-b:=by linarith only[bg]
 have split:F x y=F (C-y) y+((C-y)-x)*(b*g/2-a*(T-y)):=by dsimp only[F];rw[aeq,geq];ring
 have form(t:ℚ):F (C-t) t=(5*b-2)*(40*b^2-14*b-1)/10000+L*t+a*t^2:=by
   dsimp only[F,C,T,L];rw[aeq,geq];ring
 have main:0≤ F (C-y) y:=by
   by_cases small:b≤2/5
   · have sq:b^2≤(2/5:ℚ)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr small) (show 0≤2/5+b by linarith only[bp])]
     have h1:5*b-2≤0:=by linarith only[small]
     have bprod:=mul_nonneg bp (sub_nonneg.mpr small)
     have h2:40*b^2-14*b-1≤0:=by nlinarith only[bprod,small]
     have lp:0≤ L:=by dsimp only[L];nlinarith only[bprod,lo]
     rw[form];exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) (by norm_num)) (mul_nonneg lp y0)) (mul_nonneg ap (sq_nonneg _))
   · have big:2/5≤ b:=(lt_of_not_ge small).le
     let v:=T-b*g/2
     have v0:0≤ v:=by dsimp only[v,T];rw[geq];nlinarith only[mul_nonneg (sub_nonneg.mpr big) (show 0≤ b-1/10 by linarith only[big])]
     have vy:v≤ y:=by dsimp only[v,T];linarith only[seed big]
     have eq:F (C-v) v=b*(1-2*b)*(5*b-2)*(10*b^2-b-1)/400:=by
       dsimp only[F,C,v,T];rw[aeq,geq];ring
     have bs':(2/5:ℚ)^2≤ b^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr big) (show 0≤ b+2/5 by linarith only[bp])]
     have hv:0≤ F (C-v) v:=by
       rw[eq];apply div_nonneg
       · exact mul_nonneg (mul_nonneg (mul_nonneg bp (by linarith only[hi])) (by linarith only[big])) (by linarith only[bs',hi])
       · norm_num
     have step:F (C-y) y-F (C-v) v=(y-v)*(L+a*(y+v)):=by rw[form,form];ring
     have gapL:0≤ L+2*a*v:=by
       let q:=b-2/5
       have q0:0≤ q:=sub_nonneg.mpr big
       have qhi:q≤1/50:=by dsimp only[q];linarith only[hi]
       have qsq:q^2≤(1/50:ℚ)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr qhi) (show 0≤1/50+q by linarith only[q0])]
       have cut:0≤3/50-q/5-q^2:=by linarith only[qhi,qsq]
       have exactL:L+2*a*v=1/500+q*(3/50-q/5-q^2):=by dsimp only[L,v,T,q];rw[aeq,geq];ring
       rw[exactL];linarith only[mul_nonneg q0 cut]
     have inc:0≤ L+a*(y+v):=by nlinarith only[gapL,mul_nonneg ap (sub_nonneg.mpr vy)]
     linarith only[step,hv,mul_nonneg (sub_nonneg.mpr vy) inc]
 have poss:0≤(C-y)-x:=by dsimp only[C];linarith only[cost]
 have res:0≤ F x y:=by rw[split];exact add_nonneg main (mul_nonneg poss neg)
 exact sub_nonneg.mp res

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem broadThreePolicy {a b g u w x y p zU zW r s:ℚ}
 (lo:19/50<b)(hi:b<21/50)(ab:a+b=1)(bg:b+g=1/2)(uw:u+w=a)
 (wp:g<w)(up:0<u)(wr:w*r=g)(us:u*s=g)(p0:0≤ p)(y0:0≤ y)
 (cost:x+y≤3/100)(cross:zU+zW≤ b*u)(seed:2/5≤ b → 1/50≤ y+b*g/2):
 y+s*zU≤1/50 ∨ y+r*zW+r^2*p≤1/50 ∨ (1-r)*x-r*(1-r)*p≤1/50 := by
 by_contra! h
 obtain ⟨hl,hm,hh⟩:=h
 let T:ℚ:=1/50
 let D:=x-T
 let Q:=(T-y)/g
 let gain:=w*D-g*x
 have gp:2/25≤ g:=by linarith only[bg,hi]
 have gpos:0<g:=by linarith only[gp]
 have wpos:0<w:=gpos.trans wp
 have bpos:0<b:=by linarith only[lo]
 have xpos:x≤3/100:=by linarith only[cost,y0]
 have rp:0<r:=pos_of_mul_pos_right (wr.symm ▸ gpos) wpos.le
 have sp:0<s:=pos_of_mul_pos_right (us.symm ▸ gpos) up.le
 have r1:r<1:=by apply lt_of_mul_lt_mul_left (a:=w);simpa only[wr,mul_one]using wp;exact wpos.le
 have Qg:g*Q=T-y:=by dsimp only[Q];rw[mul_div_cancel₀ _ gpos.ne']
 have z1:u*Q<zU:=by
   apply lt_of_mul_lt_mul_left (a:=s)
   calc s*(u*Q)=(u*s)*Q:=by ring
        _=T-y:=by rw[us,Qg]
        _<s*zU:=by dsimp only[T];linarith only[hl]
   exact sp.le
 have z2:w*Q<zW+r*p:=by
   apply lt_of_mul_lt_mul_left (a:=r)
   calc r*(w*Q)=(w*r)*Q:=by ring
        _=T-y:=by rw[wr,Qg]
        _<r*(zW+r*p):=by dsimp only[T];nlinarith only[hm]
   exact rp.le
 have lift:a*Q<b*(a-w)+r*p:=by rw[←uw];nlinarith only[z1,z2,cross]
 have sg:w*(1-r)=w-g:=by linarith only[wr]
 have charged:(w-g)*(r*p)<gain:=by
   have h:=mul_lt_mul_of_pos_left hh wpos
   change w*(1/50)<w*((1-r)*x-r*(1-r)*p)at h
   calc (w-g)*(r*p)=w*(1-r)*(r*p):=by rw[sg]
        _<w*(1-r)*x-w*T:=by dsimp only[T];nlinarith only[h]
        _=gain:=by dsimp only[gain,D];rw[sg];ring
 have rp0:0≤ r*p:=mul_nonneg rp.le p0
 have posgain:0<gain:=lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr wp.le) rp0) charged
 have hratio:(w-g)*x>w*T:=by dsimp only[gain,D]at posgain;nlinarith only[posgain]
 have dpos:0<D:=by
   by_contra! h
   have q:x≤ T:=sub_nonpos.mp h
   dsimp only[T]at q hratio
   nlinarith only[hratio,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr wp.le),gpos]
 have w3:3*g<w:=by
   have q:=mul_le_mul_of_nonneg_left xpos (sub_nonneg.mpr wp.le)
   dsimp only[T]at hratio;nlinarith only[q,hratio]
 have scale:D≤ b*(w-g):=by
   have wg:4/25≤ w-g:=by linarith only[w3,gp]
   have pw:=mul_le_mul lo.le wg (by norm_num:0≤(4/25:ℚ)) bpos.le
   dsimp only[D,T];linarith only[pw,xpos]
 have spend:D*(r*p)<b*gain:=by
   calc _ ≤ (b*(w-g))*(r*p):=mul_le_mul_of_nonneg_right scale rp0
        _ = b*((w-g)*(r*p)):=by ring
        _ < b*gain:=mul_lt_mul_of_pos_left charged bpos
 have forced:(a*Q)*D<b*(a*D-g*x):=by
   have z:=mul_lt_mul_of_pos_right lift dpos
   dsimp only[gain]at spend
   nlinarith only[z,spend]
 have opposed:=broadCriticalPolynomial (x:=x) (y:=y) lo hi ab bg cost y0 seed
 change b*g*(a*D-g*x)≤ a*(T-y)*D at opposed
 have more:=mul_lt_mul_of_pos_left forced gpos
 rw[←Qg]at opposed
 nlinarith only[opposed,more]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem crudeWindow {a b g x y:ℚ} (a0:0≤ a)(b0:0≤ b)(ab:a+b=1)(bg:b+g=1/2)
 (y0:0≤ y)(cost:x+y≤3/100)(heavy:(2/25)*a^2≤ x)
 (seed:2/5≤ b → 1/50≤ y+b*g/2):
 19/50<b ∧ b<21/50 ∧ y<1/250 := by
 have ae:a=1-b:=by linarith only[ab]
 have ge:g=1/2-b:=by linarith only[bg]
 have lo:19/50<b:=by
   by_contra! h
   have q:=mul_nonneg (show 0≤ a-31/50 by linarith only[ab,h]) (show 0≤ a+31/50 by linarith only[a0])
   nlinarith only[q,heavy,cost,y0]
 have hi:b<21/50:=by
   by_contra! h
   have H:=seed (by linarith only[h]);rw[ge]at H;rw[ae]at heavy
   nlinarith only[sq_nonneg (b-21/50),H,heavy,cost,h]
 have sq:=mul_nonneg (show 0≤ a-29/50 by linarith only[ab,hi]) (show 0≤ a+29/50 by linarith only[a0])
 exact ⟨lo,hi,by nlinarith only[sq,heavy,cost]⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem smallNeighbourLight {a b g s x y z:ℚ}(ab:a+b=1)(bg:b+g=1/2)
 (lo:19/50≤ b)(hi:b≤21/50)(s0:0≤ s)(sa:s*a=g)(z0:0≤ z)(cap:z≤ b*g)
 (x0:0≤ x)(xhi:x≤3/100)(yhi:y≤1/250):
 y+s*z+s^2*x<1/50:=by
 have g0:0≤ g:=by linarith only[bg,hi]
 have gh:g≤3/25:=by linarith only[bg,lo]
 have a0:0<a:=by linarith only[ab,hi]
 have al:29/50≤ a:=by linarith only[ab,hi]
 have sh:s≤21/100:=by
   by_contra! h
   have p:=mul_lt_mul_of_pos_right h a0
   nlinarith only[p,sa,al,gh]
 have zh:=cap.trans (mul_le_mul hi gh g0 (by norm_num:0≤(21/50:ℚ)))
 have v:=mul_le_mul sh zh z0 (by norm_num:0≤(21/100:ℚ))
 have sq:s^2≤(21/100:ℚ)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr sh) (show 0≤21/100+s by linarith only[s0])]
 have t:=mul_le_mul sq xhi x0 (by norm_num:0≤(21/100:ℚ)^2)
 linarith only[v,t,yhi]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem broadCut :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (A:Finset V) (_big:Aᶜ.card≤ A.card) (_price:100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy halfPlan
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R5.count
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R5.mono_plan
  have alonePlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_big:(Fintype.card V:ℚ)/2≤ S.card) (_n0:0<(Fintype.card V:ℚ)), halfPlan G (Fintype.card V) (((Fintype.card V:ℚ)/(2*S.card))^2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R5.alonePlan
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R5.independentFloor
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R5.robustSparseSeed
  have reflectedPlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_s0:0≤ s) (_s1:s≤1) (_mass:s*A.card+(Aᶜ.card:ℚ)=N/2) (_good:s*(G.edgeSet.ncard:ℚ)+(1-s)*((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)-
     s*(1-s)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R5.reflectedPlan
  have crossDecomp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V), energy G (mark A) (mark Aᶜ)=(G.edgeSet.ncard:ℚ)-
     ((G.induce (A:Set V)).edgeSet.ncard:ℚ)-((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R5.crossDecomp
  have maxBShore : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (A B:Finset V) (_non:B.Nonempty), ∃U:Finset V,U⊆A ∧ (∀x∈U,∀y∈U,¬G.Adj x y) ∧ energy G (mark A) (mark B)≤(B.card:ℚ)*U.card := @OMA.R_Erdos128_erdos_128_R5.maxBShore
  have unionCounts : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_disj:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y), energy G (mark U) (mark W)=(G.induce (A:Set V)).edgeSet.ncard-((G.induce (W:Set V)).edgeSet.ncard:ℚ) ∧
     energy G (mark U) (mark B)+energy G (mark W) (mark B)=energy G (mark A) (mark B) := @OMA.R_Erdos128_erdos_128_R5.unionCounts
  have threeAssemble : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B U W:Finset V) (_d1:Disjoint U B) (_d2:Disjoint W B) (_d3:Disjoint U W) (_join:U∪W=A) (_ind:∀x∈U,∀y∈U,¬G.Adj x y) (r s N:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_r0:0≤ r) (_r1:r≤1) (_s0:0≤ s) (_s1:s≤1) (_m1:s*U.card+B.card=N/2) (_m2:r*W.card+B.card=N/2) (_m3:(U.card:ℚ)+(1-r)*W.card=N/2) (_tr:
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+s*energy G (mark U) (mark B)≤ N^2/50 ∨
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)+r*energy G (mark W) (mark B)+r^2*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50 ∨
     (1-r)*((G.induce (A:Set V)).edgeSet.ncard:ℚ)-r*(1-r)*((G.induce (W:Set V)).edgeSet.ncard:ℚ)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R5.threeAssemble
  have broadThreePolicy : ∀ {a b g u w x y p zU zW r s:ℚ} (_lo:19/50<b) (_hi:b<21/50) (_ab:a+b=1) (_bg:b+g=1/2) (_uw:u+w=a) (_wp:g<w) (_up:0<u) (_wr:w*r=g) (_us:u*s=g) (_p0:0≤ p) (_y0:0≤ y) (_cost:x+y≤3/100) (_cross:zU+zW≤ b*u) (_seed:2/5≤ b → 1/50≤ y+b*g/2), y+s*zU≤1/50 ∨ y+r*zW+r^2*p≤1/50 ∨ (1-r)*x-r*(1-r)*p≤1/50 := @OMA.R_Erdos128_erdos_128_R5.broadThreePolicy
  have crudeWindow : ∀ {a b g x y:ℚ} (_a0:0≤ a) (_b0:0≤ b) (_ab:a+b=1) (_bg:b+g=1/2) (_y0:0≤ y) (_cost:x+y≤3/100) (_heavy:(2/25)*a^2≤ x) (_seed:2/5≤ b → 1/50≤ y+b*g/2), 19/50<b ∧ b<21/50 ∧ y<1/250 := @OMA.R_Erdos128_erdos_128_R5.crudeWindow
  have smallNeighbourLight : ∀ {a b g s x y z:ℚ} (_ab:a+b=1) (_bg:b+g=1/2) (_lo:19/50≤ b) (_hi:b≤21/50) (_s0:0≤ s) (_sa:s*a=g) (_z0:0≤ z) (_cap:z≤ b*g) (_x0:0≤ x) (_xhi:x≤3/100) (_yhi:y≤1/250), y+s*z+s^2*x<1/50 := @OMA.R_Erdos128_erdos_128_R5.smallNeighbourLight
  have broadCut {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (A:Finset V)(big:Aᶜ.card≤ A.card)
   (price:100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2)
  :
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases rejected:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
   · exact rejected
   have sz:A.card+Aᶜ.card=Fintype.card V:=by rw[Finset.card_compl];have hi:=card_le_univ A;omega
   let N:ℚ:=Fintype.card V;let w:ℚ:=A.card;let l:ℚ:=Aᶜ.card
   have Ns:w+l=N:=by dsimp only[w,l,N];exact_mod_cast sz
   have npN:0<Fintype.card V:=by
     by_contra! h
     have z:Fintype.card V=0:=by omega
     exact rejected (independentFloor G ∅ (by simp) (by simp[z]))
   have np:0<N:=by dsimp only[N];exact_mod_cast npN
   let a:=w/N;let b:=l/N;let x:ℚ:=((G.induce (A:Set V)).edgeSet.ncard:ℚ)/N^2
   let y:ℚ:=((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)/N^2;let m:ℚ:=(G.edgeSet.ncard:ℚ)/N^2
   let s:ℚ:=(1/2-b)/a
   have an:a*N=w:=div_mul_cancel₀ _ np.ne'
   have bn:b*N=l:=div_mul_cancel₀ _ np.ne'
   have xn:x*N^2=((G.induce (A:Set V)).edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have yn:y*N^2=((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have mn:m*N^2=(G.edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have ap:0<a:=by
     apply div_pos _ np
     have z:0<A.card:=by omega
     dsimp only[w];exact_mod_cast z
   have ab:a+b=1:=by dsimp only[a,b];rw[←add_div,Ns,div_self np.ne']
   have sa:s*a+b=1/2:=by dsimp only[s];rw[div_mul_cancel₀ _ ap.ne'];ring
   have paid:x+y≤3/100:=by
     have h:100*(((G.induce (A:Set V)).edgeSet.ncard:ℕ):ℚ)+100*(((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℕ):ℚ)≤3*N^2:=by
       dsimp only[N];have q:100*(G.induce (A:Set V)).edgeSet.ncard+100*(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard≤3*(Fintype.card V)^2:=by simpa only[Nat.mul_add]using price
       exact_mod_cast q
     apply le_of_mul_le_mul_right (a:=N^2)
     nlinarith only[xn,yn,h];exact sq_pos_of_pos np
   let g:=1/2-b
   have bg:b+g=1/2:=by dsimp only[g];ring
   have gn:g*N+l=N/2:=by dsimp only[g];nlinarith only[bn]
   have y0:0≤ y:=by dsimp only[y];positivity
   have x0:0≤ x:=by dsimp only[x];positivity
   have b0:0≤ b:=by dsimp only[b,l];positivity
   have seed:2/5≤ b→1/50≤ y+b*g/2:=by
     intro bigB
     by_contra! cheap
     have card2:2*N≤5*l:=by nlinarith only[mul_le_mul_of_nonneg_right bigB np.le,bn]
     have sz2:2*Fintype.card V≤5*Aᶜ.card:=by dsimp only[N,l]at card2;exact_mod_cast card2
     have small:Aᶜ.card≤ Fintype.card V/2:=by omega
     have easy:((G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard:ℚ)+l*(N/2-l)/2≤ N^2/50:=by
       have q:=mul_le_mul_of_nonneg_right cheap.le (sq_nonneg N)
       have bgprod:b*g*N^2=l*(N/2-l):=by calc _=(b*N)*(g*N):=by ring
                                                 _=_:=by rw[bn];congr 1;linarith only[gn]
       nlinarith only[q,bgprod,yn]
     exact rejected (robustSparseSeed G tri Aᶜ sz2 small easy)
   have theta:(2/25)*a^2≤ x:=by
     by_contra! cheap
     have bw:l≤ w:=by dsimp only[l,w];exact_mod_cast big
     have cheapAbs:((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤(2/25)*w^2:=by
       have z:=mul_le_mul_of_nonneg_right cheap.le (sq_nonneg N)
       have z2:a^2*N^2=w^2:=by rw[←an];ring
       nlinarith only[z,xn,z2]
     have alone:=alonePlan G A (by change N/2≤ w;linarith only[Ns,bw]) np
     let f:=N/(2*w)
     have wp:0<w:=by linarith only[Ns,bw,np]
     have id:f*(2*w)=N:=div_mul_cancel₀ _ (by positivity)
     have valid:halfPlan G N (N^2/50):=by
       apply mono_plan alone
       change f^2*((G.induce (A:Set V)).edgeSet.ncard:ℚ)≤ N^2/50
       calc _ ≤ f^2*((2/25)*w^2):=mul_le_mul_of_nonneg_left cheapAbs (sq_nonneg f)
            _ = N^2/50:=by rw[←id];ring
     obtain ⟨f,box,ma,co⟩:=valid
     obtain ⟨T,eq,le⟩:=round_to G f (N^2/50) (by positivity) box ma.ge (show energy G f f≤2*(N^2/50) by linarith only[co])
     have q:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ N^2:=by linarith only[le]
     dsimp only[N]at q;exact rejected ⟨T,eq,by exact_mod_cast q⟩
   obtain ⟨lo,hi,cheapY⟩:=crudeWindow ap.le b0 ab bg y0 paid theta seed
   have bn0:0<b:=by linarith only[lo]
   have non:Aᶜ.Nonempty:=by
     apply card_pos.mp
     have pos:0<l:=by rw[←bn];exact mul_pos bn0 np
     dsimp only[l]at pos;exact_mod_cast pos
   obtain ⟨U,sub,ind,largest⟩:=maxBShore G tri A Aᶜ non
   let W:=A\U
   have d3:Disjoint U W:=by apply Finset.disjoint_left.mpr;intro z hz hq;exact (mem_sdiff.mp hq).2 hz
   have ud:U∪W=A:=by dsimp[W];exact union_sdiff_of_subset sub
   have d1:Disjoint U Aᶜ:=Disjoint.mono_left sub (disjoint_compl_right)
   have d2:Disjoint W Aᶜ:=Disjoint.mono_left (sdiff_subset) (disjoint_compl_right)
   have aw0:U.card+W.card=A.card:=by rw[←card_union_of_disjoint d3,ud]
   have aw:(U.card:ℚ)+(W.card:ℚ)=w:=by dsimp only[w];exact_mod_cast aw0
   let u:ℚ:=U.card/N;let v:ℚ:=W.card/N
   let j:=energy G (mark U) (mark Aᶜ)/N^2
   let t:=energy G (mark W) (mark Aᶜ)/N^2
   let p:ℚ:=((G.induce (W:Set V)).edgeSet.ncard:ℚ)/N^2
   have un:u*N=(U.card:ℚ):=div_mul_cancel₀ _ np.ne'
   have vn:v*N=(W.card:ℚ):=div_mul_cancel₀ _ np.ne'
   have jn:j*N^2=energy G (mark U) (mark Aᶜ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have tn:t*N^2=energy G (mark W) (mark Aᶜ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have pn:p*N^2=((G.induce (W:Set V)).edgeSet.ncard:ℚ):=div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')
   have sum:u+v=a:=by dsimp only[u,v,a];rw[←add_div,aw]
   have gp:0<g:=by linarith only[bg,hi]
   have p0:0≤ p:=by dsimp only[p];positivity
   have dc:energy G (mark U) (mark Aᶜ)+energy G (mark W) (mark Aᶜ)=energy G (mark A) (mark Aᶜ):=(unionCounts G A Aᶜ U W d3 ud ind).2
   have zj:j+t=m-x-y:=by
     dsimp only[j,t,m,x,y];rw[←add_div,dc,crossDecomp,sub_div,sub_div]
   have annt:(j+t)≤ b*u:=by
     apply le_of_mul_le_mul_right (a:=N^2)
     calc (j+t)*N^2=energy G (mark A) (mark Aᶜ):=by rw[add_mul,jn,tn,dc]
          _ ≤ l*(U.card:ℚ):=largest
          _ = (b*u)*N^2:=by rw[←bn,←un];ring
     exact sq_pos_of_pos np
   have full:g≤ u:=by
     by_contra! h
     have s0:0≤ s:=by apply div_nonneg _ ap.le;linarith only[hi]
     have hk:s*a=g:=by dsimp only[s,g];rw[div_mul_cancel₀ _ ap.ne']
     have s1:s≤1:=(div_le_one ap).2 (by linarith only[ab])
     have sm:s*w+l=N/2:=by calc _=(s*a)*N+l:=by rw[←an];ring
                                  _=_:=by rw[hk];exact gn
     have cap:j+t≤ b*g:=annt.trans (mul_le_mul_of_nonneg_left h.le b0)
     have z0:0≤ j+t:=by
       have nn (M:Finset V):0≤ energy G (mark M) (mark Aᶜ):=by rw[count];exact Nat.cast_nonneg _
       exact add_nonneg (div_nonneg (nn U) (sq_nonneg N)) (div_nonneg (nn W) (sq_nonneg N))
     have xn0:x≤3/100:=by linarith only[paid,y0]
     have max:=smallNeighbourLight ab bg lo.le hi.le s0 hk z0 cap x0 xn0 cheapY.le
     have good:s*m+(1-s)*y-s*(1-s)*x≤1/50:=by nlinarith only[max,congrArg (fun z:ℚ=>s*z) zj]
     apply rejected
     apply reflectedPlan G A s N rfl s0 s1 sm
     rw[←mn,←xn,←yn]
     nlinarith only[mul_le_mul_of_nonneg_right good (sq_nonneg N)]
   have usz:0<u:=gp.trans_le full
   have wide:g<v:=by
     by_contra! h
     have raw:(Fintype.card V:ℚ)/2≤ U.card:=by
       have h1:=mul_le_mul_of_nonneg_right h np.le
       rw[vn]at h1
       rw[←show N=(Fintype.card V:ℚ) by rfl]
       linarith only[gn,aw,Ns,h1]
     have half:Fintype.card V/2≤ U.card:=by
       have d: Fintype.card V≤2*U.card:=by exact_mod_cast (show (Fintype.card V:ℚ)≤2*U.card by linarith only[raw])
       omega
     exact rejected (independentFloor G U ind half)
   have vpos:0<v:=gp.trans wide
   let r:=g/v;let h:=g/u
   have wr:v*r=g:=by dsimp[r];rw[mul_div_cancel₀ _ vpos.ne']
   have su:u*h=g:=by dsimp[h];rw[mul_div_cancel₀ _ usz.ne']
   have r0:0≤ r:=div_nonneg gp.le vpos.le
   have h0:0≤ h:=div_nonneg gp.le usz.le
   have r1:r≤1:=(div_le_one vpos).2 wide.le
   have h1:h≤1:=(div_le_one usz).2 full
   have three:=broadThreePolicy lo hi ab bg sum wide usz wr su p0 y0 paid annt seed
   have sm1:h*U.card+l=N/2:=by
     calc _=(u*h)*N+l:=by rw[←un];ring
          _=_:=by rw[su];exact gn
   have sm2:r*W.card+l=N/2:=by
     calc _=(v*r)*N+l:=by rw[←vn];ring
          _=_:=by rw[wr];exact gn
   have sm3:(U.card:ℚ)+(1-r)*W.card=N/2:=by nlinarith only[aw,sm2,Ns]
   apply threeAssemble G A Aᶜ U W d1 d2 d3 ud ind r h N rfl r0 r1 h0 h1 sm1 sm2 sm3
   rw[←yn,←pn,←xn,←tn,←jn]
   rcases three with hh|hh|hh
   · left;nlinarith only[mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
   · right;left;nlinarith only[mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
   · right;right;nlinarith only[mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
  exact @broadCut

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem anyBroadCut {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (A:Finset V)(price:100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 by_cases h:Aᶜ.card≤ A.card
 · exact broadCut G tri A h price
 · apply broadCut G tri Aᶜ
   · rw[compl_compl];omega
   · rw[compl_compl,add_comm];exact price

/-- The remaining deletion band between three and four per cent. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 (∃A:Finset V, 25*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤(Fintype.card V)^2) → ¬ (∃A:Finset V, 100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- Graphs beyond even the separate conjectured four-percent bipartite-deletion range. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 ¬ (∃A:Finset V, 25*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤(Fintype.card V)^2) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro mid far V _ G bad tri
 classical
 have stop : (∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2) → False := by
   rintro ⟨S,hs,cost⟩
   have z:=bad (S:Set V) (by rw[Set.ncard_coe_finset,hs];omega)
   omega
 by_cases cheap : (∃A:Finset V, 100*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤3*(Fintype.card V)^2)
 · obtain ⟨A,h⟩:=cheap
   exact stop (anyBroadCut G tri A h)
 by_cases upper : (∃A:Finset V, 25*((G.induce (A:Set V)).edgeSet.ncard+(G.induce ((Aᶜ:Finset V):Set V)).edgeSet.ncard)≤(Fintype.card V)^2)
 · exact stop (mid V G tri upper cheap)
 · exact stop (far V G tri upper)
end OMA.R_Erdos128_erdos_128_R5

import FormalConjectures.ErdosProblems.«128»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
/-!
# Sparse halves when 85% of the mass maps onto a pentagon

Suppose G maps to a triangle-free H, and at least 85 per cent of its
vertices map into one induced pentagon of H. No balance or regularity
of the five fibres, or completeness of the template edges, is needed.
This proves an actual floor-half spanning at most n²/50 edges. The five
trial sets are determined by the common-neighbour masks on the pentagon.
An outsider carries 0, 1, or 3 charges according to the number of anchor
neighbours. Finite double counting and sparse-seed extension finish.

Credit: @ashnewmanjones for the induced-edge count, @bigdegenenergy
(#260573) for lossless finite rounding via @damred's merged R1.H2.R1.H1.R3.
The seed estimate extends Razborov (arXiv:2104.09406, Theorem 3.6).
The related qualitative pentagon-edit stability theory of Norin and
Yepremyan (arXiv:1311.5818) concerns different edit hypotheses. No
priority claim or unrestricted solution.
-/
namespace OMA.R_Erdos128_erdos_128_R6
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
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R6.sum_guard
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
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R6.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R6.linR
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
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R6.sum_guard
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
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
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R6.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R6.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R6.scaleR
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
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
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
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R6.mixCost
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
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
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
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
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R6.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R6.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R6.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R6.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @OMA.R_Erdos128_erdos_128_R6.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @OMA.R_Erdos128_erdos_128_R6.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R6.markJoin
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
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R6.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R6.markJoin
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R6.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R6.swapNeighborWeights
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
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R6.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @OMA.R_Erdos128_erdos_128_R6.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @OMA.R_Erdos128_erdos_128_R6.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @OMA.R_Erdos128_erdos_128_R6.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @OMA.R_Erdos128_erdos_128_R6.gainWitness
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
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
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
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R6.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @OMA.R_Erdos128_erdos_128_R6.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.independentFloor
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
theorem legalCount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount:∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m:=by decide +kernel
  exact @legalCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
 (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have commonCount:∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
   (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b:=by decide +kernel
  exact @commonCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ownCore :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true := by
  intro pentCycle pentDisjoint pentKeep
  have ownCore:∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true:=by decide +kernel
  exact @ownCore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem selectedNoHit :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false := by
  intro pentCycle pentDisjoint pentKeep
  have selectedNoHit:∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false:=by decide +kernel
  exact @selectedNoHit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chargeCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
 (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have chargeCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S:Fin 5→Finset V)(O:Finset V)(c:V→ℚ)(c0:∀v,0≤ c v)
   (sites:∀v,∑i:Fin 5,mark (S i) v=2+c v)
   (pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v):
   (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
   (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v):=by
   constructor
   · calc (∑i:Fin 5,((S i).card:ℚ))=∑i:Fin 5,∑v:V,mark (S i) v:=by simp_rw [sum_mark]
          _=∑v:V,∑i:Fin 5,mark (S i) v:=sum_comm
          _=2*(Fintype.card V:ℚ)+∑v:V,c v:=by simp_rw[sites];rw[sum_add_distrib];simp;ring
   · let E(i:Fin 5)(u v:V):ℚ:=if G.Adj u v then mark (S i) u*mark (S i) v else 0
     have h(u v:V):∑i:Fin 5,E i u v≤ c u*mark O v+mark O u*c v:=by
       by_cases e:G.Adj u v
       · simpa only[E,if_pos e]using pairs u v e
       · simp only[E,if_neg e,sum_const_zero]
         exact add_nonneg (mul_nonneg (c0 u) (by simp[mark];positivity)) (mul_nonneg (by simp[mark];positivity) (c0 v))
     have each(i:Fin 5):∑u:V,∑v:V,E i u v=2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ):=partCount G (S i)
     have large:∑i:Fin 5,∑u:V,∑v:V,E i u v≤2*((O.card:ℚ)*(∑v:V,c v)):=by
       calc ∑i:Fin 5,∑u:V,∑v:V,E i u v=∑u:V,∑i:Fin 5,∑v:V,E i u v:=sum_comm
            _=∑u:V,∑v:V,∑i:Fin 5,E i u v:=sum_congr rfl fun u _=>sum_comm
            _≤∑u:V,∑v:V,(c u*mark O v+mark O u*c v):=sum_le_sum fun u _=>sum_le_sum fun v _=>h u v
            _=2*((O.card:ℚ)*(∑v:V,c v)):=by simp only[sum_add_distrib,←mul_sum,←sum_mul,sum_mark];ring
     simp_rw [each]at large
     rw[←mul_sum]at large
     linarith only[large]
  exact @chargeCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slope15 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(A:Finset V)
 (small:A.card≤ Fintype.card V/2)
 (good:100*((G.induce (A:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*A.card):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let n:ℚ:=Fintype.card V;let a:ℚ:=A.card;let x:ℚ:=(G.induce (A:Set V)).edgeSet.ncard
 change 100*x+6*n^2≤15*n*a at good
 have n0:0≤ n:=by dsimp[n];positivity
 have x0:0≤ x:=by dsimp[x];positivity
 by_cases zero:n=0
 · have card:Fintype.card V=0:=by dsimp only[n]at zero;exact_mod_cast zero
   exact independentFloor G ∅ (by simp) (by simp[card])
 have np:0<n:=lt_of_le_of_ne n0 (Ne.symm zero)
 have mass:2*n≤5*a:=by by_contra! h;nlinarith only[mul_pos np (sub_pos.mpr h),good,x0]
 apply robustSparseSeed G tri A (by dsimp only[n,a]at mass;exact_mod_cast mass) small
 change x+a*(n/2-a)/2≤ n^2/50
 nlinarith only[good,sq_nonneg (5*a-2*n)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chooseOfTrial {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(S:Fin 5→Finset V)
 (large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
 (avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 by_contra no
 have worse(i:Fin 5):15*(Fintype.card V:ℚ)*(S i).card<
      100*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2:=by
   by_contra! h
   by_cases small:(S i).card≤ Fintype.card V/2
   · exact no (slope15 G tri _ small h)
   have big:=lt_of_not_ge small
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big.le
   have edges:=two_mul_induce G T
   have mono:(G.induce (T:Set V)).edgeSet.ncard≤(G.induce (S i:Set V)).edgeSet.ncard:=by
     have hp:=two_mul_induce G (S i)
     have term:∑v∈T,(T.filter (G.Adj v)).card≤∑v∈T,((S i).filter (G.Adj v)).card:=
       sum_le_sum fun v _=>card_le_card (filter_subset_filter _ sub)
     have zz:=sum_le_sum_of_subset_of_nonneg sub (f:=fun v=>((S i).filter (G.Adj v)).card) (by simp)
     omega
   exact no ⟨T,sz,(Nat.mul_le_mul_left 50 mono).trans (large i big)⟩
 have ss:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _=>worse i)
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at ss
 norm_num at ss
 linarith only[ss,avg]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem confined :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R6.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R6.partCount
  have confined {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S O:Finset V)(onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2:=by
   have point(u v:V):(if G.Adj u v then mark S u*mark S v else 0)≤ mark O u*mark O v:=by
     by_cases e:G.Adj u v
     · by_cases us:u∈S
       · by_cases vs:v∈S
         · obtain ⟨uo,vo⟩:=onlyO u us v vs e;simp[e,mark,us,vs,uo,vo]
         · simp [e,mark,vs];positivity
       · simp [e,mark,us];positivity
     · simp [e,mark];positivity
   calc 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=energy G (mark S) (mark S):=(partCount G S).symm
        _≤ ∑u:V,∑v:V,mark O u*mark O v:=sum_le_sum fun u _=>sum_le_sum fun v _=>point u v
        _=(O.card:ℚ)^2:=by simp only[←mul_sum,←sum_mul,sum_mark];ring
  exact @confined

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maskTransfer :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount : ∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m := @OMA.R_Erdos128_erdos_128_R6.legalCount
  have commonCount : ∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
     (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := @OMA.R_Erdos128_erdos_128_R6.commonCount
  have chargeCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
     (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := @OMA.R_Erdos128_erdos_128_R6.chargeCount
  have chooseOfTrial : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (S:Fin 5→Finset V) (_large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (_avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
     15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.chooseOfTrial
  have confined : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := @OMA.R_Erdos128_erdos_128_R6.confined
  have maskTransfer {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (m:V→(Fin 5→Bool))(O:Finset V)(bound:20*O.card≤3*Fintype.card V)
   (ok:∀v,pentLegal (m v)=true)(compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true)
   (forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let S(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true
   let c(v:V):ℚ:=pentCharge (m v)
   let n:ℚ:=Fintype.card V;let a:ℚ:=O.card
   have ratio:20*a≤3*n:=by dsimp[a,n];exact_mod_cast bound
   have a0:0≤ a:=by dsimp[a];positivity
   have n0:0≤ n:=by dsimp[n];positivity
   have cn(v:V):0≤ c v:=by dsimp[c];positivity
   have mk(i:Fin 5)(v:V):mark (S i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
     by_cases h:pentKeep (m v) i=true <;>simp[mark,S,h]
   have card(v:V):∑i:Fin 5,mark (S i) v=2+c v:=by
     simp_rw[mk]
     change (∑i:Fin 5,(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ))=2+(pentCharge (m v):ℚ)
     exact_mod_cast legalCount (m v) (ok v)
   have none(u v:V)(ed:G.Adj u v)(uo:u∉O)(i:Fin 5):mark (S i) u*mark (S i) v=0:=by
     by_cases ku:pentKeep (m u) i=true
     · simp [mk,forbidCore u v ed uo i ku]
     · simp [mk,ku]
   have point(u v:V)(ed:G.Adj u v):∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v:=by
     by_cases uo:u∈O
     · by_cases vo:v∈O
       · simp only[mark,if_pos uo,if_pos vo,mul_one,one_mul]
         have hr:=commonCount (m u) (m v) (ok u) (ok v) (compat u v ed)
         have eq(i:Fin 5):mark (S i) u*mark (S i) v=
             (((if pentKeep (m u) i && pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
           by_cases h:pentKeep (m u) i=true <;>by_cases h':pentKeep (m v) i=true <;>simp[mk,h,h']
         change (∑i:Fin 5,mark (S i) u*mark (S i) v)≤ c u+c v
         simp_rw[eq];dsimp only[c];exact_mod_cast hr
       · have nz(i:Fin 5):mark (S i) u*mark (S i) v=0:=by rw[mul_comm];exact none v u ed.symm vo i
         simp_rw[nz];simp only[sum_const_zero,mark,if_pos uo,if_neg vo,mul_zero,one_mul,zero_add];exact cn v
     · simp_rw[none u v ed uo];simp only[sum_const_zero]
       exact add_nonneg (mul_nonneg (cn u) (by unfold mark;split <;>norm_num)) (mul_nonneg (by unfold mark;split <;>norm_num) (cn v))
   have ⟨mass,cost⟩:=chargeCount G S O c cn card point
   refine chooseOfTrial G tri S ?_ ?_
   · intro i _
     have conf:2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ a^2:=by
       apply confined G (S i) O
       intro u hu v hv ed
       have ku:pentKeep (m u) i=true:=(mem_filter.mp hu).2
       have kv:pentKeep (m v) i=true:=(mem_filter.mp hv).2
       constructor
       · by_contra uno;have zz:=forbidCore u v ed uno i ku;rw[kv]at zz;contradiction
       · by_contra vno;have zz:=forbidCore v u ed.symm vno i kv;rw[ku]at zz;contradiction
     have sq:0≤(3*n-20*a)*(3*n+20*a):=mul_nonneg (sub_nonneg.mpr ratio) (by positivity)
     have h:50*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by nlinarith only[sq,conf,sq_nonneg n]
     dsimp only[n]at h;exact_mod_cast h
   · change 100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*n^2≤15*n*(∑i:Fin 5,((S i).card:ℚ))
     change (∑i:Fin 5,((S i).card:ℚ))=2*n+∑v:V,c v at mass
     change (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ a*(∑v:V,c v) at cost
     have cs:0≤∑v:V,c v:=sum_nonneg fun v _=>cn v
     rw[mass];nlinarith only[cost,mul_nonneg (sub_nonneg.mpr ratio) cs]
  exact @maskTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hostPentagonFifteen :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀ {V W:Type} [Fintype V] (G:SimpleGraph V) (H:SimpleGraph W) (_tri:G.CliqueFree 3) (_th:H.CliqueFree 3) (f:G →g H) (core:Fin 5→W) (_cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true) (O:Finset V) (_small:20*O.card≤3*Fintype.card V) (_inside:∀v,v∉O→∃j,f v=core j), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro pentCycle pentLegal pentDisjoint pentKeep
  have ownCore : ∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true := @OMA.R_Erdos128_erdos_128_R6.ownCore
  have selectedNoHit : ∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false := @OMA.R_Erdos128_erdos_128_R6.selectedNoHit
  have maskTransfer : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R6.maskTransfer
  have hostPentagonFifteen {V W:Type}[Fintype V](G:SimpleGraph V)(H:SimpleGraph W)
   (tri:G.CliqueFree 3)(th:H.CliqueFree 3)(f:G →g H)(core:Fin 5→W)
   (cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true)(O:Finset V)
   (small:20*O.card≤3*Fintype.card V)(inside:∀v,v∉O→∃j,f v=core j):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let m(v:V)(i:Fin 5):Bool:=decide (H.Adj (f v) (core i))
   apply maskTransfer G tri m O small
   · intro v;apply decide_eq_true;intro i j hi hj
     have h1:H.Adj (f v) (core i):=of_decide_eq_true hi
     have h2:H.Adj (f v) (core j):=of_decide_eq_true hj
     by_cases ed:pentCycle i j=true
     · exact False.elim (th {f v,core i,core j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,(cy i j).mpr ed⟩))
     · simpa using ed
   · intro u v ed;apply decide_eq_true;intro i hi
     have h1:H.Adj (f u) (core i):=of_decide_eq_true hi
     have h2:¬H.Adj (f v) (core i):=fun h=>th {f u,f v,core i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨f.map_rel ed,h1,h⟩)
     simp[m,h2]
   · intro u v ed out i good
     obtain ⟨j,hj⟩:=inside u out
     have he:m u=pentCycle j:=by
       funext k;by_cases e:H.Adj (core j) (core k)
       · simp[m,hj,e,(cy j k).mp e]
       · have z:pentCycle j k=false:=by simpa using (fun t=>(e ((cy j k).mpr t)):¬pentCycle j k=true)
         simp[m,hj,e,z]
     have sel:=ownCore j i (he ▸ good)
     have h1:H.Adj (f v) (core j):=hj ▸ (f.map_rel ed).symm
     have hit:m v j=true:=decide_eq_true h1
     by_cases kv:pentKeep (m v) i=true
     · have no:=selectedNoHit (m v) i j kv sel;rw[hit]at no;contradiction
     · simpa using kv
  exact @hostPentagonFifteen

/-- The small arbitrary-attachment case not already handled by an 85%-weighted host pentagon. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 (∃(C:V→Option (Fin 5))(O:Finset V),40*O.card ≤ Fintype.card V ∧ (∀v,v∈O ↔ C v=none) ∧ (∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true))) → ¬ (∃(W:Type)(H:SimpleGraph W)(f:G →g H)(core:Fin 5→W)(O:Finset V),H.CliqueFree 3 ∧ (∀i j,H.Adj (core i) (core j) ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true) ∧ 20*O.card ≤ 3*Fintype.card V ∧ (∀v,v∉O → ∃j,f v=core j)) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- The residual admits neither the 85% host representation nor an exact blow-up core after 1/40 vertex deletions. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 ¬ (∃(C:V→Option (Fin 5))(O:Finset V),40*O.card ≤ Fintype.card V ∧ (∀v,v∈O ↔ C v=none) ∧ (∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true))) → ¬ (∃(W:Type)(H:SimpleGraph W)(f:G →g H)(core:Fin 5→W)(O:Finset V),H.CliqueFree 3 ∧ (∀i j,H.Adj (core i) (core j) ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true) ∧ 20*O.card ≤ 3*Fintype.card V ∧ (∀v,v∉O → ∃j,f v=core j)) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro close far V _ G bad tri
 classical
 have stop : (∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2) → False := by
   rintro ⟨S,hs,cost⟩
   have z:=bad (S:Set V) (by rw[Set.ncard_coe_finset,hs];omega)
   omega
 by_cases cheap : (∃(W:Type)(H:SimpleGraph W)(f:G →g H)(core:Fin 5→W)(O:Finset V),H.CliqueFree 3 ∧ (∀i j,H.Adj (core i) (core j) ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true) ∧ 20*O.card ≤ 3*Fintype.card V ∧ (∀v,v∉O → ∃j,f v=core j))
 · obtain ⟨W,H,f,c,O,th,cy,sm,ins⟩:=cheap
   exact stop (hostPentagonFifteen G H tri th f c cy O sm ins)
 by_cases upper : (∃(C:V→Option (Fin 5))(O:Finset V),40*O.card ≤ Fintype.card V ∧ (∀v,v∈O ↔ C v=none) ∧ (∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true)))
 · exact stop (close V G tri upper cheap)
 · exact stop (far V G tri upper cheap)
end OMA.R_Erdos128_erdos_128_R6

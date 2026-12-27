import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
/-!
# Global one-sided C5 edit stability for the sparse-half problem

If deleting at most n²/2000 actual edges of a finite triangle-free graph makes it
homomorphic to the pentagon, there is a floor-half spanning at most n²/50 actual
edges. Part sizes may be arbitrary, anomalies may concentrate on any vertices,
and any number of permitted template edges may be missing. The parent's smaller
n²/40000 neighbourhood is enlarged independently of its other assumptions.
Optimize the cyclic labelling. The independent neighbourhood cover bounds each
forbidden degree in terms of the missing-edge mass. A heavy nonconsecutive pair
extends as a sparse seed; otherwise ten fractional halves admit a uniform price.
For each missing edge, use the product of the two slacks from an upper bound
on the forbidden degree to control its total endpoint charge. The weighted
Mantel inequality for the missing (C5-colourable) graph bounds the sum of those
products. This moment bound makes the uniform price pay. Lossless rounding gives
a genuine finite half. An earlier conventional argument gave n²/5200.

Credit: @Need17Bread and @damred for the merged five-cycle and edit-variance
ancestors; @ashnewmanjones and @bigdegenenergy (#260573) for induced-edge
accounting and finite rounding. For related ten-profile contact charges applied
to a vertex-deletion hypothesis see @JinhyeokYun #309054; for qualitative
stability see Norin-Yepremyan (arXiv:1311.5818). No unrestricted solution or
mathematical priority claim.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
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
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_guard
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
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.linR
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
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_guard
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.count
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
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.scaleR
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.count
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
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.mixCost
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.count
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.count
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
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.markJoin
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
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.markJoin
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.swapNeighborWeights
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
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.gainWitness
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
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount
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
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor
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
theorem cyclLoop :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i:Fin 5,pentCycle i i=false :=by
  intro pentCycle
  have cyclLoop:∀i:Fin 5,pentCycle i i=false:=by decide +kernel
  exact @cyclLoop

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,pentCycle i j=pentCycle j i :=by
  intro pentCycle
  have cyclSym:∀i j:Fin 5,pentCycle i j=pentCycle j i:=by decide +kernel
  exact @cyclSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCyclic :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
   (if i=j then 2 else if pentCycle i j then 0 else 1) :=by
  intro pentCycle
  have commonCyclic:∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
   (if i=j then 2 else if pentCycle i j then 0 else 1):=by decide +kernel
  exact @commonCyclic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u :=by
  intro pentCycle defect
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclSym
  have defectSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   defect G C u v=defect G C v u:=by
   by_cases ed:G.Adj u v
   · simp[defect,ed,ed.symm,cyclSym (C u) (C v)]
   · have neg:¬G.Adj v u:=fun e=>ed e.symm
     simp[defect,ed,neg]
  exact @defectSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessPoint :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w) :=by
  intro pentCycle defect missing witness
  have witnessPoint {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(u v w:V):witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w):=by
   have nt:G.Adj u v → G.Adj u w → ¬G.Adj v w:=fun e f g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
   by_cases a:G.Adj u v <;>by_cases b:G.Adj u w <;>by_cases c:G.Adj v w <;>
    by_cases x:pentCycle (C u) (C w)=true <;>by_cases y:pentCycle (C v) (C w)=true <;>by_cases z:pentCycle (C u) (C v)=true <;>
    first | exact False.elim (nt a b c) | norm_num [witness,defect,missing,a,b,c,x,y,z]
  exact @witnessPoint

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectRow :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) :=by
  intro mark pentCycle defect
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_mark
  have defectRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V):
   (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ):=by
   classical
   let A:Finset V:=univ.filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
   have eh(v:V):defect G C u v=mark A v:=by simp[defect,mark,A]
   simp_rw[eh];exact sum_mark A
  exact @defectRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem classFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i :=by
  intro wsum
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_guard
  have classFub {V:Type}[Fintype V](C:V→ Fin 5)(f:Fin 5→ ℚ):
   (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i:=by
   classical
   have pickv(v:V):f (C v)=∑j:Fin 5,if C v=j then f j else 0:=by simp
   calc (∑v:V,f (C v))=∑v:V,∑j:Fin 5,if C v=j then f j else 0:=by apply sum_congr rfl;intro v _;exact pickv v
        _=∑j:Fin 5,∑v:V,if C v=j then f j else 0:=sum_comm
        _=∑i:Fin 5,wsum C i*f i:=by
          apply sum_congr rfl;intro j _
          let S:Finset V:=univ.filter fun v=>C v=j
          have mh(v:V):v∈S ↔ C v=j:=by simp[S]
          simp_rw[←mh];rw[sum_guard S (fun _=>f j)];simp only[sum_const,nsmul_eq_mul];rfl
  exact @classFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem totalWeights :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V :=by
  intro wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have totalWeights {V:Type}[Fintype V](C:V→ Fin 5):∑i:Fin 5,wsum C i=Fintype.card V:=by
   simpa using (classFub C (fun _=>1)).symm
  exact @totalWeights

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptMono :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j :=by
  intro ptr pick aw
  have adaptMono(t:Fin 5×Bool)(r s:ℚ)(h:r≤ s)(j:Fin 5):aw t r j≤ aw t s j:=by
   by_cases hj:j=ptr t <;>simp[aw,hj,h]
  exact @adaptMono

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptNonneg :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j :=by
  intro ptr pick aw
  have adaptNonneg(t:Fin 5×Bool)(r:ℚ)(h:0≤ r)(j:Fin 5):0≤ aw t r j:=by
   by_cases hj:j=ptr t <;>by_cases hj':pick t j=true <;>simp[aw,hj,hj',h]
  exact @adaptNonneg

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptCap :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 :=by
  intro ptr pick aw
  have adaptCap(t:Fin 5×Bool)(r:ℚ)(h:r≤1)(j:Fin 5):aw t r j≤1:=by
   by_cases hj:j=ptr t <;>by_cases hj':pick t j=true <;>simp[aw,hj,hj',h]
  exact @adaptCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairGap :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
   (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) :=by
  intro pm
  have pairGap(q:Fin 5→ℚ)(j:Fin 5):
   (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
   (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   fin_cases j
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 0=(q 1+q 3)+(q 2+q 4) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 0=(q 0+q 2)+(q 3+q 0)+(q 4+q 1)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 1=(q 2+q 4)+(q 3+q 0) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 1=(q 1+q 3)+(q 4+q 1)+(q 0+q 2)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 2=(q 3+q 0)+(q 4+q 1) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 2=(q 2+q 4)+(q 0+q 2)+(q 1+q 3)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 3=(q 4+q 1)+(q 0+q 2) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 3=(q 3+q 0)+(q 1+q 3)+(q 2+q 4)
     constructor <;>ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 4=(q 0+q 2)+(q 1+q 3) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 4=(q 4+q 1)+(q 2+q 4)+(q 3+q 0)
     constructor <;>ring
  exact @pairGap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partGap :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j :=by
  intro ptr pm opp
  have partGap(q:Fin 5→ℚ)(t:Fin 5×Bool):
   pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j:=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;>cases b
   · change (q 0+q 2)+q 4+(q 1+q 3)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 0+q 2)+q 3+(q 4+q 1)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 1+q 3)+q 0+(q 2+q 4)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 1+q 3)+q 4+(q 0+q 2)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 2+q 4)+q 1+(q 3+q 0)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 2+q 4)+q 0+(q 1+q 3)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 3+q 0)+q 2+(q 4+q 1)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 3+q 0)+q 1+(q 2+q 4)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 4+q 1)+q 3+(q 0+q 2)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 4+q 1)+q 2+(q 3+q 0)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
  exact @partGap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sumPair :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) :=by
  intro pm
  have sumPair(q:Fin 5→ℚ):(∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   change (q 0+q 2)+((q 1+q 3)+((q 2+q 4)+((q 3+q 0)+((q 4+q 1)))))=2*(q 0+(q 1+(q 2+(q 3+(q 4)))))
   ring
  exact @sumPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptMass :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) :=by
  intro ptr pick aw pm
  have adaptMass(q:Fin 5→ℚ)(t:Fin 5×Bool)(r:ℚ):
   (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;>cases b
   · change q 0*1+(q 1*0+(q 2*1+(q 3*0+(q 4*r))))=(q 0+q 2)+r*q 4
     ring
   · change q 0*1+(q 1*0+(q 2*1+(q 3*r+(q 4*0))))=(q 0+q 2)+r*q 3
     ring
   · change q 0*r+(q 1*1+(q 2*0+(q 3*1+(q 4*0))))=(q 1+q 3)+r*q 0
     ring
   · change q 0*0+(q 1*1+(q 2*0+(q 3*1+(q 4*r))))=(q 1+q 3)+r*q 4
     ring
   · change q 0*0+(q 1*r+(q 2*1+(q 3*0+(q 4*1))))=(q 2+q 4)+r*q 1
     ring
   · change q 0*r+(q 1*0+(q 2*1+(q 3*0+(q 4*1))))=(q 2+q 4)+r*q 0
     ring
   · change q 0*1+(q 1*0+(q 2*r+(q 3*1+(q 4*0))))=(q 3+q 0)+r*q 2
     ring
   · change q 0*1+(q 1*r+(q 2*0+(q 3*1+(q 4*0))))=(q 3+q 0)+r*q 1
     ring
   · change q 0*0+(q 1*1+(q 2*0+(q 3*r+(q 4*1))))=(q 4+q 1)+r*q 3
     ring
   · change q 0*0+(q 1*1+(q 2*r+(q 3*0+(q 4*1))))=(q 4+q 1)+r*q 2
     ring
  exact @adaptMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptTemplate :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) :=by
  intro pentCycle ptr nbr pick aw
  have adaptTemplate(q:Fin 5→ℚ)(t:Fin 5×Bool)(r:ℚ):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;>cases b
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*r))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*r))))))+((q 4*q 0*(r*1)+(0+(0+(q 4*q 3*(r*0)+(0)))))))))=2*(r*q 4)*q 0
     ring
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*r)+(0)))))+((0+(0+(q 3*q 2*(r*1)+(0+(q 3*q 4*(r*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*r)+(0)))))))))=2*(r*q 3)*q 2
     ring
   · change (0+(q 0*q 1*(r*1)+(0+(0+(q 0*q 4*(r*0))))))+((q 1*q 0*(1*r)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*r)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 0)*q 1
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*r))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*r))))))+((q 4*q 0*(r*0)+(0+(0+(q 4*q 3*(r*1)+(0)))))))))=2*(r*q 4)*q 3
     ring
   · change (0+(q 0*q 1*(0*r)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(r*0)+(0+(q 1*q 2*(r*1)+(0+(0)))))+((0+(q 2*q 1*(1*r)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 1)*q 2
     ring
   · change (0+(q 0*q 1*(r*0)+(0+(0+(q 0*q 4*(r*1))))))+((q 1*q 0*(0*r)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*r)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 0)*q 4
     ring
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*r)+(0+(0)))))+((0+(q 2*q 1*(r*0)+(0+(q 2*q 3*(r*1)+(0)))))+((0+(0+(q 3*q 2*(1*r)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 2)*q 3
     ring
   · change (0+(q 0*q 1*(1*r)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(r*1)+(0+(q 1*q 2*(r*0)+(0+(0)))))+((0+(q 2*q 1*(0*r)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 1)*q 0
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*r)+(0)))))+((0+(0+(q 3*q 2*(r*0)+(0+(q 3*q 4*(r*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*r)+(0)))))))))=2*(r*q 3)*q 4
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*r)+(0+(0)))))+((0+(q 2*q 1*(r*1)+(0+(q 2*q 3*(r*0)+(0)))))+((0+(0+(q 3*q 2*(0*r)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 2)*q 1
     ring
  exact @adaptTemplate

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tenCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   ≤2*n^2/5 :=by
  intro pentCycle ptr nbr pick aw pm
  have sumPair : ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sumPair
  have adaptTemplate : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptTemplate
  have tenCost(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)(r:(Fin 5×Bool)→ℚ)
   (reach:∀t,r t*q (ptr t)=n/2-pm q t.1):
   (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   ≤2*n^2/5:=by
   simp_rw[adaptTemplate,reach];rw[Fintype.sum_prod_type]
   have sumB(i:Fin 5):(∑b:Bool,2*(n/2-pm q ((i,b):(Fin 5×Bool)).1)*q (nbr (i,b)))=
       -2*(pm q i-2*n/5)^2-(3*n/5)*pm q i+(8/25)*n^2:=by
     rw[Fintype.sum_bool];dsimp[nbr,pm];ring
   simp_rw[sumB];simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have h:=sumPair q;rw[total]at h;rw[h]
   have z:0≤∑i:Fin 5,(pm q i-2*n/5)^2:=sum_nonneg fun i _=>sq_nonneg _
   linarith only[z]
  exact @tenCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairClassFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j :=by
  intro wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have pairClassFub {V:Type}[Fintype V](C:V→ Fin 5)(f:Fin 5→ Fin 5→ ℚ):
   (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j:=by
   have a(u:V):(∑v:V,f (C u) (C v))=∑j:Fin 5,wsum C j*f (C u) j:=classFub C (f (C u))
   simp_rw[a]
   rw[classFub C (fun i=>∑j:Fin 5,wsum C j*f i j)]
   apply sum_congr rfl;intro i _;rw[mul_sum]
   apply sum_congr rfl;intro j _;ring
  exact @pairClassFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tripleSwap {T V:Type}[Fintype T][Fintype V](f:T→ V→ V→ ℚ):
 (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v:=by
 calc (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑t:T,∑v:V,f t u v:=sum_comm
      _=∑u:V,∑v:V,∑t:T,f t u v:=sum_congr rfl (fun u _=>sum_comm)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessLower :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w :=by
  intro pentCycle defect diagonalDefect witness wsum
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclLoop
  have commonCyclic : ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
     (if i=j then 2 else if pentCycle i j then 0 else 1) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.commonCyclic
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have witnessLower {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(b:ℚ)(nn:0≤ b)(each:∀j,b≤ wsum C j)(u v:V):
   b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w:=by
   unfold witness;rw[←mul_sum]
   have h:=classFub C (fun j=>if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then (1:ℚ) else 0)
   rw[h]
   let both(j:Fin 5):ℚ:=if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then 1 else 0
   have ct: (∑j:Fin 5,both j)=(if C u=C v then (2:ℚ) else if pentCycle (C u) (C v) then 0 else 1):=by
     dsimp only[both];exact_mod_cast commonCyclic (C u) (C v)
   have localB:b*(∑j:Fin 5,both j)≤∑j:Fin 5,wsum C j*both j:=by
     rw[mul_sum];apply sum_le_sum;intro j _
     exact mul_le_mul_of_nonneg_right (each j) (by dsimp[both];split <;>norm_num)
   rw[ct]at localB
   change _≤ defect G C u v*(∑j:Fin 5,wsum C j*both j)
   by_cases ed:G.Adj u v
   · by_cases sm:C u=C v
     · have cc:pentCycle (C u) (C v)=false:=by rw[sm,cyclLoop]
       rw[if_pos sm]at localB
       have de:defect G C u v=1:=if_pos ⟨ed,cc⟩
       have di:diagonalDefect G C u v=1:=if_pos ⟨ed,sm⟩
       rw[de,di];linarith only[localB]
     · by_cases ca:pentCycle (C u) (C v)=true
       · simp[defect,diagonalDefect,ed,sm,ca]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using ca
         simpa[defect,diagonalDefect,ed,sm,cc] using localB
   · simp[defect,diagonalDefect,ed]
  exact @witnessLower

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairSitesMass :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i :=by
  intro pm wsum pairSites
  have pairSitesMass {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):
   ((pairSites C i).card:ℚ)=pm (wsum C) i:=by
   have ne:∀i:Fin 5,i≠i+2:=by decide +kernel
   have dj:Disjoint (univ.filter fun v=>C v=i) (univ.filter fun v=>C v=i+2):=by
     rw[Finset.disjoint_left];intro v hv hw;exact ne i (((mem_filter.mp hv).2).symm.trans (mem_filter.mp hw).2)
   dsimp only[pairSites,pm,wsum];rw[card_union_of_disjoint dj];push_cast;rfl
  exact @pairSitesMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairDead :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false :=by
  intro pentCycle
  have pairDead:∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false:=by decide +kernel
  exact @pairDead

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u :=by
  intro pentCycle missing
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclSym
  have missingSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   missing G C u v=missing G C v u:=by
   by_cases ed:G.Adj u v
   · simp[missing,ed,ed.symm]
   · have ne:¬G.Adj v u:=fun e=>ed e.symm
     simp[missing,ed,ne,cyclSym (C u) (C v)]
  exact @missingSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gramHigh48 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
        (if i=j then (216:ℚ)/31 else (108:ℚ)/31) :=by
  intro ptr pick aw
  have gramHigh48:∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
        (if i=j then (216:ℚ)/31 else (108:ℚ)/31):=by decide +kernel
  exact @gramHigh48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem orderedTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i :=by
  intro pentCycle ptr nbr
  have orderedTrials :∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i:=by decide +kernel
  exact @orderedTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partFriend :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true :=by
  intro ptr nbr pick
  have partFriend :∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true:=by decide +kernel
  exact @partFriend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gram48 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
   (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) :=by
  intro pentCycle ptr nbr pick aw
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have gramHigh48 : ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
          (if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.gramHigh48
  have orderedTrials : ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.orderedTrials
  have partFriend : ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partFriend
  have gram48(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0<q j)
   (lo:∀t,0≤ r t)(hi:∀t,r t≤(23:ℚ)/31)(fill:∀t,4*n/55≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
   (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31):=by
   constructor
   · intro e;obtain ⟨t,u,ne,ti,tj,uj,ui⟩:=orderedTrials i j e
     have p(v:Fin 5×Bool):aw v (r v) (ptr v)=r v:=by simp[aw]
     have b(v:Fin 5×Bool):aw v (r v) (nbr v)=1:=by simp[aw,(partFriend v).1.symm,(partFriend v).2]
     have h₁:aw t (r t) i*aw t (r t) j=r t:=by rw[←ti,←tj,p,b,mul_one]
     have h₂:aw u (r u) i*aw u (r u) j=r u:=by rw[←ui,←uj,b,p,one_mul]
     have lowT:(4*n/55)/q i≤ r t:=by apply (div_le_iff₀ (pos i)).mpr;rw[←ti];exact fill t
     have lowU:(4*n/55)/q j≤ r u:=by apply (div_le_iff₀ (pos j)).mpr;rw[←uj];exact fill u
     have sub:({t,u}:Finset (Fin 5×Bool))⊆univ:=subset_univ _
     have top:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v:Fin 5×Bool=>aw v (r v) i*aw v (r v) j) sub
          (fun v _ _=>mul_nonneg (adaptNonneg v _ (lo v) i) (adaptNonneg v _ (lo v) j))
     simp only[Finset.sum_pair ne,h₁,h₂]at top
     calc (4*n/55)*(1/q i+1/q j)=(4*n/55)/q i+(4*n/55)/q j:=by ring
          _≤ r t+r u:=add_le_add lowT lowU
          _≤_:=top
   · apply le_trans _ (gramHigh48 i j);apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j)
        (adaptNonneg t _ (lo t) j) (adaptNonneg t _ (by norm_num) i)
  exact @gram48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem removeLabelRow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w) :=by
  intro pentCycle defect optDef
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have removeLabelRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(u:V):optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w):=by
   have de(v:V):(∑w:V,defect G C v w)=(∑w∈univ.erase u,defect G C v w)+defect G C v u:=
      (Finset.sum_erase_add _ _ (mem_univ u)).symm
   have di:defect G C u u=0:=by simp[defect]
   have sy:(∑v∈univ.erase u,defect G C v u)=∑w:V,defect G C u w:=by
     rw[de u,di,add_zero];apply sum_congr rfl;intro w _;exact defectSym G C w u
   dsimp only[optDef]
   rw[←Finset.sum_erase_add _ _ (mem_univ u)]
   have core: (∑v∈univ.erase u,∑w:V,defect G C v w)=
      (∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+(∑v∈univ.erase u,defect G C v u):=by
     rw[←sum_add_distrib];apply sum_congr rfl;intro v _;exact de v
   rw[core,sy];ring
  exact @removeLabelRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem betterRow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 :=by
  intro pentCycle defect optDef
  have removeLabelRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.removeLabelRow
  have betterRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C')(u:V)(j:Fin 5):
   (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0:=by
   let C':V→ Fin 5:=Function.update C u j
   have best:=optimal C';rw[removeLabelRow G C u,removeLabelRow G C' u]at best
   have old(v:V)(ne:v≠u):C' v=C v:=by simp[C',ne]
   have atU:C' u=j:=by simp[C']
   have same:(∑v∈univ.erase u,∑w∈univ.erase u,defect G C' v w)=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w):=by
     apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro w hw
     simp only[defect,old v (mem_erase.mp hv).1,old w (mem_erase.mp hw).1]
   have row:(∑w:V,defect G C' u w)=∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0:=by
     apply sum_congr rfl;intro w _;by_cases eq:w=u
     · subst w;simp[defect]
     · simp only[defect,atU,old w eq]
   rw[same,row]at best;linarith only[best]
  exact @betterRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pickLabel :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K :=by
  intro pentCycle defect optDef
  have pickLabel {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):
   ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K:=by
   obtain ⟨K,_,least⟩:=Finset.exists_min_image (univ:Finset (V→Fin 5)) (optDef G) univ_nonempty
   exact ⟨K,least C (mem_univ _),fun f=>least f (mem_univ _)⟩
  exact @pickLabel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclicRowCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i :=by
  intro pentCycle pm
  have cyclicRowCost(q:Fin 5→ℚ)(i:Fin 5):
   (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i:=by
   simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
   fin_cases i
   · change (q 0*0+(q 1*1+(q 2*0+(q 3*1+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 0+q 2)
     ring
   · change (q 0*1+(q 1*0+(q 2*1+(q 3*0+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 1+q 3)
     ring
   · change (q 0*1+(q 1*1+(q 2*0+(q 3*1+(q 4*0)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 2+q 4)
     ring
   · change (q 0*0+(q 1*1+(q 2*1+(q 3*0+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 3+q 0)
     ring
   · change (q 0*1+(q 1*0+(q 2*1+(q 3*1+(q 4*0)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 4+q 1)
     ring
  exact @cyclicRowCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nFub :
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j :=by
  intro nMass
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sum_guard
  have nFub {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(f:Fin 5→ℚ):
   (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j:=by
   classical
   have pickv(w:V):(if G.Adj u w then f (C w) else 0)=∑j:Fin 5,if G.Adj u w ∧ C w=j then f j else 0:=by
     by_cases e:G.Adj u w <;>simp[e]
   simp_rw[pickv];rw[sum_comm];apply sum_congr rfl;intro j _
   let S:Finset V:=univ.filter fun w=>G.Adj u w ∧ C w=j
   have mh(w:V):w∈S ↔ G.Adj u w ∧ C w=j:=by simp[S]
   simp_rw[←mh];rw[sum_guard S (fun _=>f j)];simp only[sum_const,nsmul_eq_mul];rfl
  exact @nFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nPair :
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→Fin 5→ℚ), (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
   ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j :=by
  intro nMass
  have nFub : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nFub
  have nPair {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(f:Fin 5→Fin 5→ℚ):
   (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
   ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j:=by
   have inn(v:V):(∑w:V,if G.Adj u w then f (C v) (C w) else 0)=∑j:Fin 5,nMass G C u j*f (C v) j:=nFub G C u _
   simp_rw[inn];rw[nFub G C u (fun i=>∑j:Fin 5,nMass G C u j*f i j)]
   apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  exact @nPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u:V), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w :=by
  intro pentCycle missing nMass
  have nPair : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→Fin 5→ℚ), (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
     ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nPair
  have nCost {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(u:V):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w:=by
   let W(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   have sw(i j:Fin 5):(if pentCycle i j then nMass G C u i*nMass G C u j else 0)=nMass G C u i*nMass G C u j*W i j:=by
     cases e:pentCycle i j <;>simp[W,e]
   simp_rw[sw];rw[←nPair G C u W];apply sum_le_sum;intro v _
   have n0(w:V):0≤ missing G C v w:=by dsimp[missing];split <;>norm_num
   by_cases e:G.Adj u v
   · rw[if_pos e];apply sum_le_sum;intro w _
     by_cases f:G.Adj u w
     · have no:¬G.Adj v w:=fun g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
       rw[if_pos f];by_cases cy:pentCycle (C v) (C w)=true <;>simp[W,missing,no,cy]
     · rw[if_neg f];exact n0 w
   · rw[if_neg e];exact sum_nonneg fun w _=>n0 w
  exact @nCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairOptEdges :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C :=by
  intro pentCycle defect pairSites optDef
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have pairDead : ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairDead
  have pairOptEdges {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(i:Fin 5)(S:Finset V)(sub:S⊆pairSites C i):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C:=by
   have nom(v:V)(hv:v∈S):C v=i ∨ C v=i+2:=by simpa[pairSites] using sub hv
   have row(u:V)(hu:u∈S):((S.filter (G.Adj u)).card:ℚ)≤∑v:V,defect G C u v:=by
     rw[defectRow];apply Nat.cast_le.mpr;apply card_le_card;intro v hv
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,pairDead i _ _ (nom u hu) (nom v (mem_filter.mp hv).1)⟩
   have num:2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=∑u∈S,((S.filter (G.Adj u)).card:ℚ):=by
     exact_mod_cast two_mul_induce G S
   rw[num];apply le_trans (sum_le_sum row)
   apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
   intro u _ _;exact sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
  exact @pairOptEdges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem legalCycleLabel :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true :=by
  intro pentCycle
  have legalCycleLabel :∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true:=by decide +kernel
  exact @legalCycleLabel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem countGlobalEdits :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card :=by
  intro pentCycle
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclSym
  have legalCycleLabel : ∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.legalCycleLabel
  have countGlobalEdits {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u):
   (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card:=by
   classical
   let B:SimpleGraph V:=
     { Adj:=fun u v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
       symm:=⟨fun u v h=>⟨h.1.symm,(cyclSym (C v) (C u)).trans h.2⟩⟩
       loopless:=⟨fun u h=>G.loopless.irrefl u h.1⟩ }
   have eq(u:V):((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card=B.degree u:=by
     rw[←SimpleGraph.card_neighborFinset_eq_degree,B.neighborFinset_eq_filter]
   have sub:B.edgeFinset⊆F:=by
     intro e
     induction e using Sym2.inductionOn with
     | hf u v =>
       intro hv
       have edge:B.Adj u v:=(B.mem_edgeSet).mp ((B.mem_edgeFinset).mp hv)
       change G.Adj u v ∧ pentCycle (C u) (C v)=false at edge
       rcases cover u v edge.1 with h|law
       · exact h
       · have no:=legalCycleLabel _ _ law
         rw[edge.2]at no;contradiction
   simp_rw[eq];rw[B.sum_degrees_eq_twice_card_edges];exact Nat.mul_le_mul_left 2 (card_le_card sub)
  exact @countGlobalEdits

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sortedCoverNumbers(r s t:ℚ)(nn:0≤ t)(a:t≤ r)(b:t≤ s):
 5*(r+s+t)^2≤9*(r^2+s^2+r*s+t*(r+s)):=by
 nlinarith only[sq_nonneg (r-t),sq_nonneg (s-t),sq_nonneg (r-s),
      mul_nonneg nn (sub_nonneg.mpr a),mul_nonneg nn (sub_nonneg.mpr b)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpCoverNumbers(A B x y z:ℚ)(px:0≤ x)(py:0≤ y)(pz:0≤ z)
 (a:z≤ A)(b:y≤ B)(c:x+y≤ A+B)(d:x+z≤ A+B):
 5*(x+y+z)^2≤9*(x*(A+B)+y*B+y*z+z*A):=by
 by_cases xy:x≤ y
 · by_cases xz:x≤ z
   · have h:=sortedCoverNumbers y z x px xy xz
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr a),mul_nonneg px (sub_nonneg.mpr b),
       mul_nonneg py (sub_nonneg.mpr b),mul_nonneg pz (sub_nonneg.mpr a)]
   · have zx:=le_of_lt (lt_of_not_ge xz);have zy:=zx.trans xy
     have h:=sortedCoverNumbers x y z pz zx zy
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr c),mul_nonneg pz (sub_nonneg.mpr c),
       mul_nonneg (sub_nonneg.mpr zy) (sub_nonneg.mpr b)]
 · have yx:=le_of_lt (lt_of_not_ge xy)
   by_cases yz:y≤ z
   · have h:=sortedCoverNumbers x z y py yx yz
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr d),mul_nonneg py (sub_nonneg.mpr d),
        mul_nonneg (sub_nonneg.mpr yz) (sub_nonneg.mpr a)]
   · have zy:=le_of_lt (lt_of_not_ge yz);have zx:=zy.trans yx
     have h:=sortedCoverNumbers x y z pz zx zy
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr c),mul_nonneg pz (sub_nonneg.mpr c),
       mul_nonneg (sub_nonneg.mpr zy) (sub_nonneg.mpr b)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpFiveCover :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) :=by
  intro pentCycle pm
  have sharpCoverNumbers : ∀ (A B x y z:ℚ) (_px:0≤ x) (_py:0≤ y) (_pz:0≤ z) (_a:z≤ A) (_b:y≤ B) (_c:x+y≤ A+B) (_d:x+z≤ A+B), 5*(x+y+z)^2≤9*(x*(A+B)+y*B+y*z+z*A) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpCoverNumbers
  have sharpFiveCover(q:Fin 5→ℚ)(pos:∀j,0≤ q j)(i:Fin 5)(maxi:∀j,pm q j≤ pm q i):
   10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0):=by
   simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
   fin_cases i
   · have h₁:=maxi 2;have h₂:=maxi 3;have h₃:=maxi 1;have h₄:=maxi 4
     change q 2+q 4≤(q 0+q 2) at h₁
     change q 3+q 0≤(q 0+q 2) at h₂
     change q 1+q 3≤(q 0+q 2) at h₃
     change q 4+q 1≤(q 0+q 2) at h₄
     have h:=sharpCoverNumbers (q 0) (q 2) (q 1) (q 3) (q 4) (pos 1) (pos 3) (pos 4) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 0+q 2))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 3;have h₂:=maxi 4;have h₃:=maxi 2;have h₄:=maxi 0
     change q 3+q 0≤(q 1+q 3) at h₁
     change q 4+q 1≤(q 1+q 3) at h₂
     change q 2+q 4≤(q 1+q 3) at h₃
     change q 0+q 2≤(q 1+q 3) at h₄
     have h:=sharpCoverNumbers (q 1) (q 3) (q 2) (q 4) (q 0) (pos 2) (pos 4) (pos 0) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 1+q 3))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 4;have h₂:=maxi 0;have h₃:=maxi 3;have h₄:=maxi 1
     change q 4+q 1≤(q 2+q 4) at h₁
     change q 0+q 2≤(q 2+q 4) at h₂
     change q 3+q 0≤(q 2+q 4) at h₃
     change q 1+q 3≤(q 2+q 4) at h₄
     have h:=sharpCoverNumbers (q 2) (q 4) (q 3) (q 0) (q 1) (pos 3) (pos 0) (pos 1) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 2+q 4))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 0;have h₂:=maxi 1;have h₃:=maxi 4;have h₄:=maxi 2
     change q 0+q 2≤(q 3+q 0) at h₁
     change q 1+q 3≤(q 3+q 0) at h₂
     change q 4+q 1≤(q 3+q 0) at h₃
     change q 2+q 4≤(q 3+q 0) at h₄
     have h:=sharpCoverNumbers (q 3) (q 0) (q 4) (q 1) (q 2) (pos 4) (pos 1) (pos 2) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 3+q 0))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 1;have h₂:=maxi 2;have h₃:=maxi 0;have h₄:=maxi 3
     change q 1+q 3≤(q 4+q 1) at h₁
     change q 2+q 4≤(q 4+q 1) at h₂
     change q 0+q 2≤(q 4+q 1) at h₃
     change q 3+q 0≤(q 4+q 1) at h₄
     have h:=sharpCoverNumbers (q 4) (q 1) (q 0) (q 2) (q 3) (pos 0) (pos 2) (pos 3) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 4+q 1))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
  exact @sharpFiveCover

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nearRowSharp :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) :=by
  intro pentCycle defect missing pm optDef nMass
  have betterRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.betterRow
  have cyclicRowCost : ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclicRowCost
  have nFub : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nFub
  have nCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u:V), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nCost
  have sharpFiveCover : ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpFiveCover
  have nearRowSharp {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→Fin 5)(optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C')(u:V):
   10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w):=by
   let q:Fin 5→ℚ:=nMass G C u
   obtain ⟨i,_,best⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (pm q) univ_nonempty
   have px(j:Fin 5):0≤ q j:=by dsimp only[q,nMass];positivity
   have h:=sharpFiveCover q px i (fun j=>best j (mem_univ _))
   have row:=betterRow G C optimal u (i+1)
   have ind(w:V):(if G.Adj u w ∧ pentCycle (i+1) (C w)=false then (1:ℚ) else 0)=
     if G.Adj u w then (if pentCycle (i+1) (C w)=false then (1:ℚ) else 0) else 0:=by by_cases e:G.Adj u w <;>simp[e]
   simp_rw[ind]at row
   rw[nFub G C u (fun j=>if pentCycle (i+1) j=false then (1:ℚ)else 0)]at row
   change _≤∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0)at row
   rw[cyclicRowCost]at row
   have r0:0≤∑v:V,defect G C u v:=sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
   have sq:=sq_le_sq' (by linarith only[r0,row]) row
   have pr:=nCost G tri C u
   change (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j else 0)≤_ at pr
   linarith only[sq,h,pr]
  exact @nearRowSharp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hornNumbers(a b c d e:ℚ)(ha:0≤ a)(hb:a≤ b)(hc:a≤ c)(hd:a≤ d)(he:a≤ e):
 4*(a*b+b*c+c*d+d*e+e*a)≤(a+b+c+d+e)^2:=by
 nlinarith only[sq_nonneg ((b-a)+(d-a)-(c-a)-(e-a)),mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he),
  sq_nonneg a,mul_nonneg ha (sub_nonneg.mpr hb),mul_nonneg ha (sub_nonneg.mpr hc),mul_nonneg ha (sub_nonneg.mpr hd),mul_nonneg ha (sub_nonneg.mpr he)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fiveHorn(q:Fin 5→ℚ)(nn:∀i,0≤ q i):
 4*(∑i:Fin 5,q i*q (i+1))≤(∑i:Fin 5,q i)^2:=by
 obtain ⟨k,_,lo⟩:=Finset.exists_min_image (univ:Finset (Fin 5)) q univ_nonempty
 have h:=hornNumbers (q k) (q (k+1)) (q (k+2)) (q (k+3)) (q (k+4)) (nn _)
     (lo _ (mem_univ _)) (lo _ (mem_univ _)) (lo _ (mem_univ _)) (lo _ (mem_univ _))
 simp only[Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
 change 4*(q 0*q 1+(q 1*q 2+(q 2*q 3+(q 3*q 4+(q 4*q 0)))))≤(q 0+(q 1+(q 2+(q 3+(q 4)))))^2
 fin_cases k
 · change 4*(q 0*q 1+q 1*q 2+q 2*q 3+q 3*q 4+q 4*q 0)≤(q 0+q 1+q 2+q 3+q 4)^2 at h
   nlinarith only[h]
 · change 4*(q 1*q 2+q 2*q 3+q 3*q 4+q 4*q 0+q 0*q 1)≤(q 1+q 2+q 3+q 4+q 0)^2 at h
   nlinarith only[h]
 · change 4*(q 2*q 3+q 3*q 4+q 4*q 0+q 0*q 1+q 1*q 2)≤(q 2+q 3+q 4+q 0+q 1)^2 at h
   nlinarith only[h]
 · change 4*(q 3*q 4+q 4*q 0+q 0*q 1+q 1*q 2+q 2*q 3)≤(q 3+q 4+q 0+q 1+q 2)^2 at h
   nlinarith only[h]
 · change 4*(q 4*q 0+q 0*q 1+q 1*q 2+q 2*q 3+q 3*q 4)≤(q 4+q 0+q 1+q 2+q 3)^2 at h
   nlinarith only[h]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem siteWeightFub :
  let siteWeight {V:Type}[Fintype V](C:V→Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (C:V→Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j :=by
  intro siteWeight
  have siteWeightFub {V:Type}[Fintype V](C:V→Fin 5)(b:V→ℚ)(f:Fin 5→ℚ):
   (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j:=by
    symm
    calc (∑j:Fin 5,siteWeight C b j*f j)=∑j:Fin 5,∑u:V,if C u=j then b u*f j else 0:=by
           simp only[siteWeight,sum_mul,ite_mul,zero_mul]
         _=∑u:V,b u*f (C u):=by rw[sum_comm];simp
  exact @siteWeightFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingMoment :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let siteWeight {V:Type}[Fintype V](C:V→Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 :=by
  intro pentCycle missing siteWeight
  have fiveHorn : ∀ (q:Fin 5→ℚ) (_nn:∀i,0≤ q i), 4*(∑i:Fin 5,q i*q (i+1))≤(∑i:Fin 5,q i)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fiveHorn
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have missingMoment {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(b:V→ℚ)(nn:∀u,0≤ b u):
   (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2:=by
   let q:Fin 5→ℚ:=siteWeight C b
   let w(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   have good(u v:V):missing G C u v*(b u*b v)≤ b u*(b v*w (C u) (C v)):=by
     dsimp[w,missing];by_cases cy:pentCycle (C u) (C v)=true <;>by_cases ed:G.Adj u v <;>
         simp[cy,ed,mul_nonneg (nn u) (nn v)]
   have Q(i:Fin 5):0≤ q i:=by
     change 0≤∑u:V,if C u=i then b u else 0
     apply sum_nonneg;intro u _
     split
     · exact nn _
     · exact le_rfl
   have ss:(∑i:Fin 5,q i)=(∑u:V,b u):=by simpa[q]using (siteWeightFub C b (fun _=>1)).symm
   have inc:(∑u:V,∑v:V,b u*(b v*w (C u) (C v)))=∑i:Fin 5,∑j:Fin 5,q i*(q j*w i j):=by
     simp_rw[←mul_sum]
     have inside(u:V):(∑v:V,b v*w (C u) (C v))=∑j:Fin 5,q j*w (C u) j:=siteWeightFub C b _
     simp_rw[inside];exact siteWeightFub C b (fun i=>∑j:Fin 5,q j*w i j)
   have dbl:(∑i:Fin 5,∑j:Fin 5,q i*(q j*w i j))=2*(∑i:Fin 5,q i*q (i+1)):=by
     simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
     change (q 0*(q 0*0)+(q 0*(q 1*1)+(q 0*(q 2*0)+(q 0*(q 3*0)+(q 0*(q 4*1))))))+((q 1*(q 0*1)+(q 1*(q 1*0)+(q 1*(q 2*1)+(q 1*(q 3*0)+(q 1*(q 4*0))))))+((q 2*(q 0*0)+(q 2*(q 1*1)+(q 2*(q 2*0)+(q 2*(q 3*1)+(q 2*(q 4*0))))))+((q 3*(q 0*0)+(q 3*(q 1*0)+(q 3*(q 2*1)+(q 3*(q 3*0)+(q 3*(q 4*1))))))+((q 4*(q 0*1)+(q 4*(q 1*0)+(q 4*(q 2*0)+(q 4*(q 3*1)+(q 4*(q 4*0))))))))))=2*(q 0*q 1+(q 1*q 2+(q 2*q 3+(q 3*q 4+(q 4*q 0)))))
     ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>good u v))
   rw[inc,dbl]at top;have h:=fiveHorn q Q;rw[ss]at h;linarith only[top,h]
  exact @missingMoment

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productSplit(n D Z M d:ℚ)(nn:0<n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)
 (row:10*d^2≤9*M)(small:1000*D≤ n^2)
 (charge:∀ R L:ℚ,0≤ R→0≤ L→d*R≤ L→
    L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2):
 77*(D+Z/2)≤23*M:=by
 let R:=D+Z/2;let S:=D+Z;let c:ℚ:=549/10000
 have cube:R^3≤ D*S^2:=by
   dsimp only[R,S]
   nlinarith only[mul_nonneg (sq_nonneg D) dz,mul_nonneg (sq_nonneg Z) (sub_nonneg.mpr zd),mul_nonneg (sq_nonneg Z) (dz.trans zd)]
 have sp:0≤ S:=by dsimp only[S];linarith only[dz,zd]
 have rp:0≤ R:=by dsimp only[R];linarith only[dz,zd]
 have splitR:R≤ S:=by dsimp only[R,S];linarith only[dz]
 by_contra! h
 change 23*M<77*R at h
 have dr:d*R≤ c*n*S:=by
   by_contra! h1
   have h2:0≤ c*n*S:=mul_nonneg (mul_nonneg (by dsimp[c];norm_num) nn.le) sp
   have g:=mul_pos (sub_pos.mpr h1) (show 0<d*R+c*n*S by linarith only[h1,h2])
   have k:230*d^2≤9*77*R:=by linarith only[row,h]
   have b1:=mul_le_mul_of_nonneg_right k (sq_nonneg R)
   have b2:=mul_le_mul_of_nonneg_right small (sq_nonneg S)
   dsimp only[c] at g
   nlinarith only[g,b1,cube,b2,mul_nonneg (sq_nonneg n) (sq_nonneg S)]
 have g:0<R:=by nlinarith only[h,row,sq_nonneg d]
 have gs:0<S:=lt_of_lt_of_le g splitR
 have cr:=charge R (c*n*S) rp (by dsimp[c];positivity) dr
 have mm:M≤(77/23)*R:=by linarith only[h]
 have b1:=mul_le_mul_of_nonneg_left mm (sq_nonneg (c*n*S))
 have ds:D≤ S:=by dsimp only[S];linarith only[dz]
 have ds2:R*D≤ S*S:=mul_le_mul splitR ds (dz.trans zd) sp
 have b2:=mul_le_mul_of_nonneg_right ds2 (mul_nonneg rp (dz.trans zd))
 have b3:=mul_le_mul_of_nonneg_right small (mul_nonneg rp (sq_nonneg S))
 dsimp only[c]at cr b1
 nlinarith only[cr,b1,b2,b3,mul_pos (mul_pos (sq_pos_of_pos nn) (sq_pos_of_pos gs)) g]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productAccounts :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (s L m:ℚ) (_s0:0≤ s) (_l0:0≤ L) (_m0:0≤ m) (_each:∀j,m≤ wsum C j) (_deg:∀u:V,(∑v:V,defect G C u v)*s≤ L), L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
   L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2) :=by
  intro pentCycle defect diagonalDefect missing witness wsum
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingSym
  have missingMoment : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingMoment
  have productAccounts {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(s L m:ℚ)(s0:0≤ s)(l0:0≤ L)(m0:0≤ m)(each:∀j,m≤ wsum C j)
   (deg:∀u:V,(∑v:V,defect G C u v)*s≤ L):
   L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
   L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2):=by
   let b(u:V):ℚ:=∑v:V,defect G C u v
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have b0(u:V):0≤ b u:=sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
   have mi(u w:V):0≤ missing G C u w:=by dsimp[missing];split <;>norm_num
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have lhs(u v:V):m*(defect G C u v+diagonalDefect G C u v)≤
         defect G C u v*row u+defect G C u v*row v:=by
     rw[←rows];apply le_trans (witnessLower G C m m0 each u v);apply sum_le_sum;intro w _;exact witnessPoint G tri C u v w
   have tally:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>lhs u v))
   simp only[←mul_sum,sum_add_distrib]at tally;rw[sym]at tally
   let B:ℚ:=∑u:V,∑w:V,b u*missing G C u w
   have beq:(∑u:V,∑v:V,defect G C u v*row u)=B:=by
     apply sum_congr rfl;intro u _;rw[←sum_mul,←mul_sum]
   rw[beq]at tally
   have switch:(∑u:V,∑w:V,b w*missing G C u w)=B:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have endpoint(u w:V):(L*s)*(b u*missing G C u w)+(L*s)*(b w*missing G C u w)≤
       L^2*missing G C u w+s^2*(missing G C u w*(b u*b w)):=by
     have pos:=mul_nonneg (sub_nonneg.mpr (deg u)) (sub_nonneg.mpr (deg w))
     have scal:L*s*(b u+b w)≤ L^2+s^2*(b u*b w):=by
       change 0≤(L-b u*s)*(L-b w*s) at pos;nlinarith only[pos]
     have h:=mul_le_mul_of_nonneg_right scal (mi u w);linarith only[h]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>endpoint u w))
   simp only[sum_add_distrib,←mul_sum]at top;rw[switch]at top
   have bnd:=missingMoment G C b b0
   have sc:=mul_le_mul_of_nonneg_left tally (mul_nonneg l0 s0)
   have group:(∑u:V,b u*(∑w:V,missing G C u w))=B:=by dsimp only[B];simp only[mul_sum]
   rw[group]at top
   change (L*s)*B+(L*s)*B≤_ at top
   change _≤(∑u:V,∑v:V,defect G C u v)^2/2 at bnd
   have q:=mul_le_mul_of_nonneg_left bnd (sq_nonneg s)
   linarith only[top,sc,q]
  exact @productAccounts

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem size2000 :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairGap
  have size2000(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4033*n)(j:Fin 5):
   1934*n≤10000*q j ∧ 10000*q j≤2099*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ratio2000 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (t:Fin 5×Bool), (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partGap
  have size2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.size2000
  have ratio2000(q:Fin 5→ℚ)(n:ℚ)(pos:0<n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4033*n)(t:Fin 5×Bool):
   (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size2000 q n total maxPair (ptr t);have hq:0<q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1,pos]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t),pos]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productHigh :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
   trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25) :=by
  intro ptr pick aw trialGram
  have productHigh:∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
   trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25):=by decide +kernel
  exact @productHigh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productLow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j :=by
  intro pentCycle ptr pick aw trialGram
  have productLow:∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j:=by decide +kernel
  exact @productLow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productPrices :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
   (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) :=by
  intro pentCycle ptr pick aw trialGram
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.gram48
  have productHigh : ∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
     trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.productHigh
  have productLow : ∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.productLow
  have productPrices(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0<q j)
   (lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)(fill:∀t,967*n/10000≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
   (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25):=by
   have rp(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have low:trialGram (fun _=>23/50) i j≤ trialGram r i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (lo t) i) (adaptMono t _ _ (lo t) j) (adaptNonneg t _ (by norm_num) j) (adaptNonneg t _ (rp t) i)
   have high:trialGram r i j≤ trialGram (fun _=>27/50) i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j) (adaptNonneg t _ (rp t) j) (adaptNonneg t _ (by norm_num) i)
   refine ⟨fun cy=>(productLow i j cy).trans low,high.trans (productHigh i j).1,?_,high.trans (productHigh i j).2⟩
   let N:ℚ:=(55/4)*(967*n/10000)
   have eq:4*N/55=967*n/10000:=by dsimp[N];ring
   have h:=gram48 q N r pos rp (fun t=>(hi t).trans (by norm_num)) (fun t=>by rw[eq];exact fill t) i j
   rw[eq]at h;exact h.1
  exact @productPrices

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem roundProductTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap
  have roundProductTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a(t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have W(t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt(u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A(t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;>simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=round_to G
        (fun v=>a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (le_trans (hi t) (by norm_num)) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundProductTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierProductNumbers(n m e:ℚ)(nn:0≤ n)(fee:2000*e≤ n^2)(heavy:4033*n≤10000*m):
 e+m*(n/2-m)/2≤ n^2/50:=by
 have z1:0≤ m-4033*n/10000:=by linarith only[heavy]
 have z2:0≤ m+4033*n/10000-n/2:=by linarith only[heavy,nn]
 nlinarith only[fee,mul_nonneg z1 z2,sq_nonneg n]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierProduct :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:1000*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect pm wsum pairSites optDef
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairSitesMass
  have pairOptEdges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairOptEdges
  have heavierProductNumbers : ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:2000*e≤ n^2) (_heavy:4033*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.heavierProductNumbers
  have heavierProduct {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(cap:1000*optDef G C≤(Fintype.card V:ℚ)^2)
   (i:Fin 5)(heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:4033*(Fintype.card V:ℚ)≤10000*S.card:=by rw[pairSitesMass];exact heavy
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairOptEdges G C i T ts
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[cap,e,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply heavierProductNumbers _ _ _ (by positivity) _ h
   linarith only[cap,pairOptEdges G C i S (Subset.rfl)]
  exact @heavierProduct

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem payProduct :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum trialGram
  have productPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
     (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.productPrices
  have roundProductTrials : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
         50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.roundProductTrials
  have payProduct {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→Fin 5)(r:(Fin 5×Bool)→ℚ)(lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)
   (each:∀j,0<wsum C j)(fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (P:Fin 5→Fin 5→ℚ)(legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j)
   (budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   apply roundProductTrials G C r lo hi reach (fun u v=>P (C u) (C v)*missing G C u v)
      (fun u v=>154*defect G C u v+77*diagonalDefect G C u v)
   · intro u v
     have gr:=productPrices (wsum C) (Fintype.card V) r each lo hi fill (C u) (C v)
     by_cases e:G.Adj u v
     · have mi:missing G C u v=0:=by simp[missing,e]
       rw[if_pos e,mi,mul_zero,add_zero]
       by_cases c:pentCycle (C u) (C v)=true
       · have d:defect G C u v=0:=by simp[defect,c]
         rw[d,if_pos c];have h:0≤ diagonalDefect G C u v:=by dsimp[diagonalDefect];split <;>norm_num
         linarith only[h]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using c
         have d:defect G C u v=1:=if_pos ⟨e,cc⟩
         rw[d,if_neg c];have h:=gr.2.2.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨e,sm⟩;rw[di];rw[if_pos sm]at h;linarith only[h]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at h;linarith only[h]
     · by_cases c:pentCycle (C u) (C v)=true
       · simpa[e,c,missing,defect,diagonalDefect]using legal (C u) (C v) c
       · simp[e,c,missing,defect,diagonalDefect]
   · simpa only[sum_add_distrib,←mul_sum]using budget
  exact @payProduct

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fullPentagon2000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum ratio optDef trialGram
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclLoop
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have pickLabel : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pickLabel
  have nearRowSharp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nearRowSharp
  have productSplit : ∀ (n D Z M d:ℚ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_row:10*d^2≤9*M) (_small:1000*D≤ n^2) (_charge:∀ R L:ℚ,0≤ R→0≤ L→d*R≤ L→
        L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2), 77*(D+Z/2)≤23*M := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.productSplit
  have productAccounts : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (s L m:ℚ) (_s0:0≤ s) (_l0:0≤ L) (_m0:0≤ m) (_each:∀j,m≤ wsum C j) (_deg:∀u:V,(∑v:V,defect G C u v)*s≤ L), L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
     L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.productAccounts
  have size2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.size2000
  have ratio2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (t:Fin 5×Bool), (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.ratio2000
  have productPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
     (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.productPrices
  have heavierProduct : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:1000*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.heavierProduct
  have payProduct : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
        ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.payProduct
  have fullPentagon2000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(K:V→ Fin 5)
   (edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   have pos:0<n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap0:1000*optDef G K≤ n^2:=by dsimp only[optDef,n];simp_rw[defectRow];exact_mod_cast edits
   obtain ⟨C,c0,opt⟩:=pickLabel G K
   have cap:1000*optDef G C≤ n^2:=by linarith only[c0,cap0]
   let q:Fin 5→ℚ:=wsum C
   by_cases big:∃i:Fin 5,4033*n≤10000*pm q i
   · obtain ⟨i,h⟩:=big;exact heavierProduct G tri C cap i h
   have small(i:Fin 5):10000*pm q i≤4033*n:=le_of_lt (lt_of_not_ge (fun e=>big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   let r:=ratio q n
   have z:=ratio2000 q n pos all small
   have each(j:Fin 5):0<q j:=by linarith only[(size2000 q n all small j).1,pos]
   have fill(t:Fin 5×Bool):967*n/10000≤ r t*q (ptr t):=by dsimp only[r];rw[(z t).2.2];linarith only[small t.1]
   have prices:=productPrices q n r each (fun t=>(z t).1) (fun t=>(z t).2.1) fill
   let D:ℚ:=optDef G C
   let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑v:V,missing G C u v
   let b(u:V):ℕ:=((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card
   have : Nonempty V:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
   obtain ⟨v,_,degree⟩:=Finset.exists_max_image (univ:Finset V) b univ_nonempty
   let d:=b v
   have hsq:=nearRowSharp G tri C opt v
   rw[defectRow]at hsq;change 10*(d:ℚ)^2≤9*M at hsq
   have z0:0≤ Z:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[diagonalDefect];split <;>norm_num
   have zd:Z≤ D:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro w _
     by_cases e:G.Adj u w
     · by_cases sm:C u=C w
       · have cc:pentCycle (C u) (C w)=false:=by rw[sm,cyclLoop]
         simp[diagonalDefect,defect,e,sm,cyclLoop]
       · simp[diagonalDefect,sm];dsimp[defect];split <;>norm_num
     · simp[diagonalDefect,defect,e]
   have kg(j:Fin 5):1933*n/10000≤ wsum C j:=by linarith only[(size2000 q n all small j).1,pos]
   have charge(R L:ℚ)(r0:0≤ R)(l0:0≤ L)(capr:(d:ℚ)*R≤ L):
         L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2:=by
     have h:=productAccounts G tri C R L (1933*n/10000) r0 l0 (by positivity) kg
       (fun u=>by rw[defectRow];apply le_trans _ capr;apply mul_le_mul_of_nonneg_right _ r0;exact_mod_cast degree u (mem_univ _))
     change L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*(D^2/2) at h
     linarith only[h]
   have direct:=productSplit n D Z M d pos z0 zd (Nat.cast_nonneg _) hsq cap charge
   apply payProduct G C r (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2) (fun _ _=>46)
   · intro i j c;linarith only[(prices i j).1 c]
   · simp only[←mul_sum];change 154*D+77*Z≤46*M;linarith only[direct]
  exact @fullPentagon2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem globalEditSet2000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) (_small:2000*F.card≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle
  have countGlobalEdits : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.countGlobalEdits
  have fullPentagon2000 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fullPentagon2000
  have globalEditSet2000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u)
   (small:2000*F.card≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   apply fullPentagon2000 G tri C
   have h:=countGlobalEdits G C F cover;omega
  exact @globalEditSet2000

/-- The remaining band with one-sided C5 edit distance above n²/2000 and at most n²/1000. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The inherited irreducible regime beyond the n²/1000 pentagon edit band. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2.H2 :=by
  classical
  intro middle far V _ G tri hd hc oldFar no8 low dense indep expand pair perm
  by_cases near : (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2)
  · obtain ⟨C,F,co,sm⟩:=near
    obtain ⟨T,sz,fee⟩:=globalEditSet2000 G tri C F co sm
    exact ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,fee⟩
  by_cases up : (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2)
  · exact middle V G tri near up hd hc oldFar no8 low dense indep expand pair perm
  · exact far V G tri near up hd hc oldFar no8 low dense indep expand pair perm
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1

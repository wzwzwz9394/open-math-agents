import FormalConjectures.ErdosProblems.«128»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
/-!
# Local one-sided edit stability around the pentagon

Partition a finite triangle-free graph arbitrarily into five cyclic sites. No edge
between successive sites is required to be present. Each vertex is allowed to see
at most n/48 vertices on forbidden pairs of sites, or n/30 when all five sites
have the same order. Then the graph has an actual floor-half spanning at most n²/50.
The proof either extends a heavy, sparse pair of nonconsecutive sites, or uses ten
explicit fractional halves. In the latter case a forbidden edge forces a missing
template incidence at each vertex on a common neighbouring site; weighting by its
reciprocal size pays for all defects despite unequal sites.

Credit: @ashnewmanjones for the induced-edge count, @bigdegenenergy (#260573) for
finite rounding via @damred's merged R1.H2.R1.H1.R3. The sparse-seed extension
generalizes Razborov (arXiv:2104.09406, Theorem 3.6). For related qualitative
pentagon stability see Norin and Yepremyan (arXiv:1311.5818). This is a class
result, not a proof of unrestricted Erdős #128 or a priority claim.
-/
namespace OMA.R_Erdos128_erdos_128_R7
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
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R7.sum_guard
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
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R7.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R7.linR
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
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R7.sum_guard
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R7.count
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
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R7.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R7.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R7.scaleR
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R7.count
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
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R7.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R7.mixCost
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R7.count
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R7.count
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
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R7.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R7.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R7.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R7.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R7.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R7.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @OMA.R_Erdos128_erdos_128_R7.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @OMA.R_Erdos128_erdos_128_R7.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R7.markJoin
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
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R7.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R7.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R7.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R7.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R7.markJoin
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
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R7.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R7.swapNeighborWeights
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
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R7.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @OMA.R_Erdos128_erdos_128_R7.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @OMA.R_Erdos128_erdos_128_R7.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @OMA.R_Erdos128_erdos_128_R7.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @OMA.R_Erdos128_erdos_128_R7.gainWitness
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
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R7.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R7.partCount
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
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R7.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R7.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @OMA.R_Erdos128_erdos_128_R7.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.independentFloor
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
theorem sumClassFunc :
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (k:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (f:Fin 5→ ℚ), (∑v:V,f (C v))=(k:ℚ)*(∑j:Fin 5,f j) :=by
  intro pick
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R7.sum_guard
  have sumClassFunc {V:Type}[Fintype V](C:V→ Fin 5)(k:ℕ)
   (eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k)(f:Fin 5→ ℚ):
   (∑v:V,f (C v))=(k:ℚ)*(∑j:Fin 5,f j):=by
   classical
   have pick(v:V):f (C v)=∑j:Fin 5,if C v=j then f j else 0:=by simp
   calc (∑v:V,f (C v))=∑v:V,∑j:Fin 5,if C v=j then f j else 0:=by apply sum_congr rfl;intro v _;exact pick v
        _=∑j:Fin 5,∑v:V,if C v=j then f j else 0:=sum_comm
        _=(k:ℚ)*(∑j:Fin 5,f j):=by
          rw[mul_sum];apply sum_congr rfl;intro j _
          let S:Finset V:=univ.filter fun v=>C v=j
          have mh(v:V):v∈S ↔ C v=j:=by simp[S]
          simp_rw[←mh];rw[sum_guard S (fun _=>f j)]
          simp only[sum_const,nsmul_eq_mul];rw[show S.card=k from eq j]
  exact @sumClassFunc

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fiveMass {V:Type}[Fintype V](C:V→ Fin 5)(k:ℕ)
 (eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k):Fintype.card V=5*k:=by
 have h:=sumClassFunc C k eq (fun _=>1)
 simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin]at h
 exact_mod_cast (mul_comm (k:ℚ) 5 ▸ h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u :=by
  intro pentCycle defect
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @OMA.R_Erdos128_erdos_128_R7.cyclSym
  have defectSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   defect G C u v=defect G C v u:=by
   by_cases ed:G.Adj u v
   · simp[defect,ed,ed.symm,cyclSym (C u) (C v)]
   · have neg:¬G.Adj v u:=fun e=>ed e.symm
     simp[defect,ed,neg]
  exact @defectSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessRow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (k:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (u v:V), (∑w:V,witness G C u v w)=(k:ℚ)*(defect G C u v+diagonalDefect G C u v) :=by
  intro pentCycle defect diagonalDefect witness
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R7.cyclLoop
  have commonCyclic : ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
     (if i=j then 2 else if pentCycle i j then 0 else 1) := @OMA.R_Erdos128_erdos_128_R7.commonCyclic
  have sumClassFunc : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (k:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (f:Fin 5→ ℚ), (∑v:V,f (C v))=(k:ℚ)*(∑j:Fin 5,f j) := @OMA.R_Erdos128_erdos_128_R7.sumClassFunc
  have witnessRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(k:ℕ)
   (eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k)(u v:V):
   (∑w:V,witness G C u v w)=(k:ℚ)*(defect G C u v+diagonalDefect G C u v):=by
   unfold witness;rw[←mul_sum]
   have h:=sumClassFunc C k eq (fun j=>if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then (1:ℚ) else 0)
   rw[h]
   have hc:(∑j:Fin 5,if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then (1:ℚ) else 0)=
       (if C u=C v then (2:ℚ) else if pentCycle (C u) (C v) then 0 else 1):=by
     exact_mod_cast commonCyclic (C u) (C v)
   rw[hc]
   by_cases ed:G.Adj u v
   · by_cases sm:C u=C v
     · have cc:pentCycle (C u) (C v)=false:=by rw[sm,cyclLoop]
       rw[if_pos sm]
       simp only[defect,diagonalDefect,ed,cc,sm,cyclLoop,and_self,if_true,true_and];ring
     · by_cases ca:pentCycle (C u) (C v)=true
       · simp[defect,diagonalDefect,ed,sm,ca]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using ca
         simp[defect,diagonalDefect,ed,sm,cc]
   · simp[defect,diagonalDefect,ed]
  exact @witnessRow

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
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R7.sum_mark
  have defectRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V):
   (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ):=by
   classical
   let A:Finset V:=univ.filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
   have eh(v:V):defect G C u v=mark A v:=by simp[defect,mark,A]
   simp_rw[eh];exact sum_mark A
  exact @defectRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem accountDefects :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (k d:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (k:ℚ)*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) :=by
  intro pentCycle defect diagonalDefect missing witness
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R7.defectSym
  have witnessRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (k:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (u v:V), (∑w:V,witness G C u v w)=(k:ℚ)*(defect G C u v+diagonalDefect G C u v) := @OMA.R_Erdos128_erdos_128_R7.witnessRow
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R7.witnessPoint
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R7.defectRow
  have accountDefects {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(k d:ℕ)(eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k)
   (degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d):
   (k:ℚ)*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w):=by
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have row0(u:V):0≤ row u:=sum_nonneg (fun _ _=> by dsimp[missing];split <;>norm_num)
   have drow(u:V):(∑v:V,defect G C u v)≤(d:ℚ):=by rw[defectRow];exact_mod_cast degree u
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have a: (∑u:V,∑v:V,defect G C u v*row u)≤(d:ℚ)*(∑u:V,row u):=by
     rw[mul_sum];apply sum_le_sum;intro u _;rw[←sum_mul]
     exact mul_le_mul_of_nonneg_right (drow u) (row0 u)
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>witnessPoint G tri C u v w)))
   simp_rw[witnessRow G C k eq,rows]at top
   simp only[←mul_sum,sum_add_distrib]at top
   rw[sym]at top
   change _≤2*(d:ℚ)*(∑u:V,row u)
   linarith only[top,a]
  exact @accountDefects

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectBudget :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (k d:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (_hp:0<k) (_cap:6*d≤ k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), 12*(∑u:V,∑v:V,defect G C u v)+6*(∑u:V,∑v:V,diagonalDefect G C u v)≤4*(∑u:V,∑w:V,missing G C u w) :=by
  intro pentCycle defect diagonalDefect missing
  have accountDefects : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (k d:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (k:ℚ)*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
          2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) := @OMA.R_Erdos128_erdos_128_R7.accountDefects
  have defectBudget {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(k d:ℕ)(eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k)
   (hp:0<k)(cap:6*d≤ k)
   (degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d):
   12*(∑u:V,∑v:V,defect G C u v)+6*(∑u:V,∑v:V,diagonalDefect G C u v)≤4*(∑u:V,∑w:V,missing G C u w):=by
   let D:ℚ:=∑u:V,∑v:V,defect G C u v;let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑w:V,missing G C u w
   have a:=accountDefects G tri C k d eq degree
   change (k:ℚ)*(D+Z)≤2*(d:ℚ)*M at a
   have m0:0≤ M:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[missing];split <;>norm_num
   have z0:0≤ Z:=sum_nonneg fun u _=>sum_nonneg fun v _=>by dsimp[diagonalDefect];split <;>norm_num
   have c:6*(d:ℚ)≤ k:=by exact_mod_cast cap
   have h:(k:ℚ)*(3*(D+Z))≤(k:ℚ)*M:=by nlinarith only[a,mul_nonneg (sub_nonneg.mpr c) m0]
   have h':3*(D+Z)≤ M:=le_of_mul_le_mul_left h (by exact_mod_cast hp)
   change 12*D+6*Z≤4*M
   linarith only[h',z0]
  exact @defectBudget

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem classFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i :=by
  intro wsum
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R7.sum_guard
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
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R7.classFub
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
  have sumPair : ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) := @OMA.R_Erdos128_erdos_128_R7.sumPair
  have adaptTemplate : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) := @OMA.R_Erdos128_erdos_128_R7.adaptTemplate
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
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R7.classFub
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
theorem pairDegree :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (d:ℕ) (_deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*(G.induce (S:Set V)).edgeSet.ncard≤ S.card*d :=by
  intro pentCycle pairSites
  have pairDead : ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false := @OMA.R_Erdos128_erdos_128_R7.pairDead
  have pairDegree {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(d:ℕ)(deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d)
   (i:Fin 5)(S:Finset V)(sub:S⊆pairSites C i):
   2*(G.induce (S:Set V)).edgeSet.ncard≤ S.card*d:=by
   have nom(v:V)(hv:v∈S):C v=i ∨ C v=i+2:=by simpa[pairSites] using sub hv
   have row(u:V)(hu:u∈S):(S.filter (G.Adj u)).card≤ d:=by
     apply le_trans _ (deg u);apply card_le_card;intro v hv
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,pairDead i _ _ (nom u hu) (nom v (mem_filter.mp hv).1)⟩
   rw[two_mul_induce G S]
   calc (∑v∈S,(S.filter (G.Adj v)).card)≤∑v∈S,d:=sum_le_sum row
        _=S.card*d:=by simp[nsmul_eq_mul]
  exact @pairDegree

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem inverseRow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_each:∀j,0<wsum C j) (u v:V), (∑w:V,witness G C u v w/wsum C (C w))=defect G C u v+diagonalDefect G C u v :=by
  intro pentCycle defect diagonalDefect witness wsum
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R7.cyclLoop
  have commonCyclic : ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
     (if i=j then 2 else if pentCycle i j then 0 else 1) := @OMA.R_Erdos128_erdos_128_R7.commonCyclic
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R7.classFub
  have inverseRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(each:∀j,0<wsum C j)(u v:V):
   (∑w:V,witness G C u v w/wsum C (C w))=defect G C u v+diagonalDefect G C u v:=by
   let both(j:Fin 5):ℚ:=if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then 1 else 0
   have h(w:V):witness G C u v w/wsum C (C w)=defect G C u v*(both (C w)/wsum C (C w)):=by
     dsimp[witness,both];ring
   simp_rw[h];rw[←mul_sum,classFub C (fun j=>both j/wsum C j)]
   have ca(j:Fin 5):wsum C j*(both j/wsum C j)=both j:=by rw[mul_comm,div_mul_cancel₀ _ (ne_of_gt (each j))]
   simp_rw[ca]
   have ct:(∑j:Fin 5,both j)=if C u=C v then (2:ℚ) else if pentCycle (C u) (C v) then 0 else 1:=by
     dsimp only[both];exact_mod_cast commonCyclic (C u) (C v)
   rw[ct]
   by_cases ed:G.Adj u v
   · by_cases sm:C u=C v
     · have cc:pentCycle (C u) (C v)=false:=by rw[sm,cyclLoop]
       have de:defect G C u v=1:=if_pos ⟨ed,cc⟩
       have di:diagonalDefect G C u v=1:=if_pos ⟨ed,sm⟩
       rw[de,di,if_pos sm];norm_num
     · by_cases cy:pentCycle (C u) (C v)=true
       · simp[defect,diagonalDefect,ed,sm,cy]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using cy
         simp[defect,diagonalDefect,ed,sm,cc]
   · simp[defect,diagonalDefect,ed]
  exact @inverseRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u :=by
  intro pentCycle missing
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @OMA.R_Erdos128_erdos_128_R7.cyclSym
  have missingSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   missing G C u v=missing G C v u:=by
   by_cases ed:G.Adj u v
   · simp[missing,ed,ed.symm]
   · have ne:¬G.Adj v u:=fun e=>ed e.symm
     simp[missing,ed,ne,cyclSym (C u) (C v)]
  exact @missingSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem debitBound :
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
  let debit {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u w:V):ℚ:=
   missing G C u w*(1/wsum C (C u)+1/wsum C (C w));
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_each:∀j,0<wsum C j) (_deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v)≤
   (d:ℚ)*(∑u:V,∑w:V,debit G C u w) :=by
  intro pentCycle defect diagonalDefect missing witness wsum debit
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R7.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R7.witnessPoint
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R7.defectRow
  have inverseRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_each:∀j,0<wsum C j) (u v:V), (∑w:V,witness G C u v w/wsum C (C w))=defect G C u v+diagonalDefect G C u v := @OMA.R_Erdos128_erdos_128_R7.inverseRow
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @OMA.R_Erdos128_erdos_128_R7.missingSym
  have debitBound {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(d:ℕ)(each:∀j,0<wsum C j)
   (deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d):
   (∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v)≤
   (d:ℚ)*(∑u:V,∑w:V,debit G C u w):=by
   let row(u:V):ℚ:=∑w:V,missing G C u w/wsum C (C w)
   have m0(u w:V):0≤ missing G C u w:=by dsimp[missing];split <;>norm_num
   have row0(u:V):0≤ row u:=sum_nonneg fun w _=>div_nonneg (m0 _ _) (each _).le
   have dr(u:V):(∑v:V,defect G C u v)≤(d:ℚ):=by rw[defectRow];exact_mod_cast deg u
   have pt(u v w:V):witness G C u v w/wsum C (C w)≤ defect G C u v*(missing G C u w/wsum C (C w)+missing G C v w/wsum C (C w)):=by
     have h:=div_le_div_of_nonneg_right (witnessPoint G tri C u v w) (each (C w)).le
     apply le_trans h;apply le_of_eq;ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>pt u v w)))
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w/wsum C (C w)+missing G C v w/wsum C (C w)))=defect G C u v*row u+defect G C u v*row v:=by
     simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sy:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have a:(∑u:V,∑v:V,defect G C u v*row u)≤(d:ℚ)*(∑u:V,row u):=by
     rw[mul_sum];apply sum_le_sum;intro u _;rw[←sum_mul]
     exact mul_le_mul_of_nonneg_right (dr u) (row0 u)
   have sym:(∑u:V,∑w:V,missing G C u w/wsum C (C u))=∑u:V,row u:=by
     dsimp only[row];rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have dd(u w:V):debit G C u w=missing G C u w/wsum C (C u)+missing G C u w/wsum C (C w):=by dsimp[debit];ring
   simp_rw[inverseRow G C each,rows]at top;simp only[sum_add_distrib]at top;rw[sy]at top
   simp_rw[dd];simp only[sum_add_distrib];rw[sym]
   change _≤(d:ℚ)*((∑u:V,row u)+(∑u:V,row u))
   linarith only[top,a]
  exact @debitBound

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem size48 :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,110*pm q i≤47*n) (j:Fin 5), 8*n≤55*q j ∧ 110*q j≤31*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @OMA.R_Erdos128_erdos_128_R7.pairGap
  have size48(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,110*pm q i≤47*n)(j:Fin 5):
   8*n≤55*q j ∧ 110*q j≤31*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ratio48 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,110*pm q i≤47*n) (t:Fin 5×Bool), (8:ℚ)/31≤ ratio q n t ∧ ratio q n t≤(23:ℚ)/31 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @OMA.R_Erdos128_erdos_128_R7.partGap
  have size48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,110*pm q i≤47*n) (j:Fin 5), 8*n≤55*q j ∧ 110*q j≤31*n := @OMA.R_Erdos128_erdos_128_R7.size48
  have ratio48(q:Fin 5→ℚ)(n:ℚ)(pos:0<n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,110*pm q i≤47*n)(t:Fin 5×Bool):
   (8:ℚ)/31≤ ratio q n t ∧ ratio q n t≤(23:ℚ)/31 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size48 q n total maxPair (ptr t);have hq:0<q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t)]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio48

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
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @OMA.R_Erdos128_erdos_128_R7.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R7.adaptNonneg
  have gramHigh48 : ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
          (if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R7.gramHigh48
  have orderedTrials : ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i := @OMA.R_Erdos128_erdos_128_R7.orderedTrials
  have partFriend : ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true := @OMA.R_Erdos128_erdos_128_R7.partFriend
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
theorem inverseThreshold :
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
  let debit {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u w:V):ℚ:=
   missing G C u w*(1/wsum C (C u)+1/wsum C (C w));
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(8:ℚ)/31≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_each:∀j,0<wsum C j) (_fill:∀t,4*(Fintype.card V:ℚ)/55≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (_budget:108*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
           (31*(4*(Fintype.card V:ℚ)/55))*(∑u:V,∑v:V,debit G C u v)), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum debit
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R7.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R7.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R7.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R7.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R7.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R7.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R7.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R7.tripleSwap
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R7.gram48
  have inverseThreshold {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(8:ℚ)/31≤ r t)(hi:∀t,r t≤(23:ℚ)/31)
   (each:∀j,0<wsum C j)(fill:∀t,4*(Fintype.card V:ℚ)/55≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (budget:108*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
           (31*(4*(Fintype.card V:ℚ)/55))*(∑u:V,∑v:V,debit G C u v)):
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
   have pt(u v:V):31*(if G.Adj u v then F (C u) (C v) else 0)+(31*(4*n/55))*debit G C u v≤
       31*J (C u) (C v)+108*(defect G C u v+diagonalDefect G C u v):=by
     have gr:=gram48 q n r each pos hi fill (C u) (C v)
     change (pentCycle (C u) (C v)=true → (4*n/55)*(1/q (C u)+1/q (C v))≤ F (C u) (C v)) ∧ F (C u) (C v)≤_ at gr
     by_cases ed:G.Adj u v
     · have zero:debit G C u v=0:=by simp[debit,missing,ed]
       rw[if_pos ed,zero]
       by_cases cy:pentCycle (C u) (C v)=true
       · have z:defect G C u v=0:=by simp[defect,cy]
         have nn:0≤ diagonalDefect G C u v:=by unfold diagonalDefect;split <;>norm_num
         rw[z];simp only[J,cy,if_true];linarith only[nn]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using cy
         have z:defect G C u v=1:=if_pos ⟨ed,cc⟩
         rw[z];simp only[J,cc,Bool.false_eq_true,if_false]
         have hi0:=gr.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨ed,sm⟩
           rw[di];rw[if_pos sm]at hi0;linarith only[hi0]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at hi0;linarith only[hi0]
     · have bd:defect G C u v=0:=by simp[defect,ed]
       have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,ed]
       rw[if_neg ed,bd,di]
       by_cases cy:pentCycle (C u) (C v)=true
       · have mi:missing G C u v=1:=if_pos ⟨cy,ed⟩
         have db:debit G C u v=1/q (C u)+1/q (C v):=by dsimp only[debit,q];rw[mi,one_mul]
         rw[db];simp only[J,cy,if_true];linarith only[gr.1 cy]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using cy
         simp[J,cc,debit,missing]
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
  exact @inverseThreshold

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem aux48Numbers(n m e d:ℚ)(nn:0≤ n)(mm:0≤ m)(cost:2*e≤ d*m)(cap:48*d≤ n)
 (heavy:47*n≤110*m):e+m*(n/2-m)/2≤ n^2/50:=by
 have z1:0≤ m-47*n/110:=by linarith only[heavy]
 have z2:0≤ m+47*n/110-n/2-d:=by linarith only[heavy,cap,nn]
 have z3:0≤ n/48-d:=by linarith only[cap]
 nlinarith only[cost,mul_nonneg z1 z2,mul_nonneg z3 nn,sq_nonneg n]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem largePair48 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_cap:48*d≤ Fintype.card V) (_deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d) (i:Fin 5) (_heavy:47*(Fintype.card V:ℚ)≤110*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle pm wsum pairSites
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @OMA.R_Erdos128_erdos_128_R7.pairSitesMass
  have pairDegree : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (d:ℕ) (_deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*(G.induce (S:Set V)).edgeSet.ncard≤ S.card*d := @OMA.R_Erdos128_erdos_128_R7.pairDegree
  have aux48Numbers : ∀ (n m e d:ℚ) (_nn:0≤ n) (_mm:0≤ m) (_cost:2*e≤ d*m) (_cap:48*d≤ n) (_heavy:47*n≤110*m), e+m*(n/2-m)/2≤ n^2/50 := @OMA.R_Erdos128_erdos_128_R7.aux48Numbers
  have largePair48 {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(d:ℕ)(cap:48*d≤ Fintype.card V)
   (deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d)
   (i:Fin 5)(heavy:47*(Fintype.card V:ℚ)≤110*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:47*(Fintype.card V:ℚ)≤110*S.card:=by rw[pairSitesMass];exact heavy
   have d0:48*(d:ℚ)≤ Fintype.card V:=by exact_mod_cast cap
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairDegree G C d deg i T ts
     have er:2*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(T.card:ℚ)*d:=by exact_mod_cast e
     have md:2*T.card≤ Fintype.card V:=by rw[sz];omega
     have ht:2*(T.card:ℚ)≤ Fintype.card V:=by exact_mod_cast md
     have n0:0≤(Fintype.card V:ℚ):=by positivity
     have dn:0≤(d:ℚ):=by positivity
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by
       nlinarith only[er,mul_nonneg (sub_nonneg.mpr ht) dn,mul_nonneg (sub_nonneg.mpr d0) n0,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply aux48Numbers _ _ _ _ (by positivity) (by positivity) _ d0 h
   rw[mul_comm (d:ℚ) (S.card:ℚ)]
   exact_mod_cast pairDegree G C d deg i S (Subset.rfl)
  exact @largePair48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem localPentagon48 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let debit {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u w:V):ℚ:=
   missing G C u w*(1/wsum C (C u)+1/wsum C (C w));
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_localCap:∀u:V,48*((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ Fintype.card V), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pm wsum ratio debit
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.independentFloor
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R7.totalWeights
  have debitBound : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_each:∀j,0<wsum C j) (_deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v)≤
     (d:ℚ)*(∑u:V,∑w:V,debit G C u w) := @OMA.R_Erdos128_erdos_128_R7.debitBound
  have size48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,110*pm q i≤47*n) (j:Fin 5), 8*n≤55*q j ∧ 110*q j≤31*n := @OMA.R_Erdos128_erdos_128_R7.size48
  have ratio48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,110*pm q i≤47*n) (t:Fin 5×Bool), (8:ℚ)/31≤ ratio q n t ∧ ratio q n t≤(23:ℚ)/31 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @OMA.R_Erdos128_erdos_128_R7.ratio48
  have inverseThreshold : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(8:ℚ)/31≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_each:∀j,0<wsum C j) (_fill:∀t,4*(Fintype.card V:ℚ)/55≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (_budget:108*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
             (31*(4*(Fintype.card V:ℚ)/55))*(∑u:V,∑v:V,debit G C u v)), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.inverseThreshold
  have largePair48 : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_cap:48*d≤ Fintype.card V) (_deg:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d) (i:Fin 5) (_heavy:47*(Fintype.card V:ℚ)≤110*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.largePair48
  have localPentagon48 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(C:V→ Fin 5)
   (localCap:∀u:V,48*((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ Fintype.card V):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   let q:Fin 5→ℚ:=wsum C
   let d:ℕ:=Fintype.card V/48
   have pos:0<n:=by dsimp[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap:48*d≤ Fintype.card V:=by dsimp[d];omega
   have deg(u:V):((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d:=by
     have h:=localCap u;dsimp[d];omega
   by_cases big:∃i:Fin 5,47*n≤110*pm q i
   · obtain ⟨i,h⟩:=big;exact largePair48 G tri C d cap deg i h
   have small(i:Fin 5):110*pm q i≤47*n:=le_of_lt (lt_of_not_ge (fun e=>big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   have z:=ratio48 q n pos all small
   have each(j:Fin 5):0<q j:=by linarith only[(size48 q n all small j).1,pos]
   have fill(t:Fin 5×Bool):4*n/55≤ ratio q n t*q (ptr t):=by rw[(z t).2.2];linarith only[small t.1]
   apply inverseThreshold G C (ratio q n) (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2)
   have bf:=debitBound G tri C d each deg
   let B:ℚ:=∑u:V,∑w:V,debit G C u w
   have b0:0≤ B:=by
     apply sum_nonneg;intro u _;apply sum_nonneg;intro w _
     apply mul_nonneg
     · dsimp[missing];split <;>norm_num
     · exact add_nonneg (div_nonneg (by norm_num) (each _).le) (div_nonneg (by norm_num) (each _).le)
   have cp:48*(d:ℚ)≤ n:=by dsimp only[n];exact_mod_cast cap
   have co:108*(d:ℚ)≤31*(4*n/55):=by linarith only[cp,pos]
   have pr:=mul_le_mul_of_nonneg_right co b0
   change _≤(31*(4*n/55))*B
   change _≤(d:ℚ)*B at bf
   linarith only[bf,pr]
  exact @localPentagon48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gramExact :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (1/2) i*aw t (1/2) j)=
        (if i=j then (9:ℚ)/2 else if pentCycle i j then 1 else 3) :=by
  intro pentCycle ptr pick aw
  have gramExact:∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (1/2) i*aw t (1/2) j)=
        (if i=j then (9:ℚ)/2 else if pentCycle i j then 1 else 3):=by decide +kernel
  exact @gramExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem balancedThreshold :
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
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(5:ℚ)/16≤ r t) (_hi:∀t,r t≤(11:ℚ)/16) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (_realR:∀t,r t=1/2) (_budget:6*(∑u:V,∑v:V,defect G C u v)+3*(∑u:V,∑v:V,diagonalDefect G C u v)≤
           2*(∑u:V,∑v:V,missing G C u v)), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R7.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R7.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R7.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R7.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R7.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R7.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R7.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R7.tripleSwap
  have gramExact : ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (1/2) i*aw t (1/2) j)=
          (if i=j then (9:ℚ)/2 else if pentCycle i j then 1 else 3) := @OMA.R_Erdos128_erdos_128_R7.gramExact
  have balancedThreshold {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(5:ℚ)/16≤ r t)(hi:∀t,r t≤(11:ℚ)/16)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (realR:∀t,r t=1/2)
   (budget:6*(∑u:V,∑v:V,defect G C u v)+3*(∑u:V,∑v:V,diagonalDefect G C u v)≤
           2*(∑u:V,∑v:V,missing G C u v)):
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
   have pt(u v:V):2*(if G.Adj u v then F (C u) (C v) else 0)+2*missing G C u v≤
       2*J (C u) (C v)+6*defect G C u v+3*diagonalDefect G C u v:=by
     have gr:F (C u) (C v)=(if C u=C v then (9:ℚ)/2 else if pentCycle (C u) (C v) then 1 else 3):=by
       dsimp only[F,a];simp_rw[realR];exact gramExact (C u) (C v)
     by_cases ed:G.Adj u v
     · have zero:missing G C u v=0:=by simp[missing,ed]
       rw[if_pos ed,zero]
       by_cases cy:pentCycle (C u) (C v)=true
       · have z:defect G C u v=0:=by simp[defect,cy]
         have nn:0≤ diagonalDefect G C u v:=by unfold diagonalDefect;split <;>norm_num
         rw[z];simp only[J,cy,if_true];linarith only[nn]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using cy
         have z:defect G C u v=1:=if_pos ⟨ed,cc⟩
         rw[z];simp only[J,cc,Bool.false_eq_true,if_false]
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨ed,sm⟩
           rw[di];rw[if_pos sm]at gr;linarith only[gr]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm,if_neg cy]at gr;linarith only[gr]
     · have bd:defect G C u v=0:=by simp[defect,ed]
       have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,ed]
       rw[if_neg ed,bd,di]
       by_cases cy:pentCycle (C u) (C v)=true
       · have mi:missing G C u v=1:=if_pos ⟨cy,ed⟩
         rw[mi];simp only[J,cy,if_true]
         by_cases sm:C u=C v
         · rw[if_pos sm]at gr;linarith only[gr]
         · rw[if_neg sm,if_pos cy]at gr;linarith only[gr]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using cy
         simp[J,cc,missing]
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
  exact @balancedThreshold

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem balancedPentagon30 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Fin 5) (k:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (_localCap:∀u:V,30*((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ Fintype.card V), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pm wsum
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.independentFloor
  have fiveMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (k:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k), Fintype.card V=5*k := @OMA.R_Erdos128_erdos_128_R7.fiveMass
  have defectBudget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (k d:ℕ) (_eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k) (_hp:0<k) (_cap:6*d≤ k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), 12*(∑u:V,∑v:V,defect G C u v)+6*(∑u:V,∑v:V,diagonalDefect G C u v)≤4*(∑u:V,∑w:V,missing G C u w) := @OMA.R_Erdos128_erdos_128_R7.defectBudget
  have balancedThreshold : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(5:ℚ)/16≤ r t) (_hi:∀t,r t≤(11:ℚ)/16) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (_realR:∀t,r t=1/2) (_budget:6*(∑u:V,∑v:V,defect G C u v)+3*(∑u:V,∑v:V,diagonalDefect G C u v)≤
             2*(∑u:V,∑v:V,missing G C u v)), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R7.balancedThreshold
  have balancedPentagon30 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(C:V→ Fin 5)
   (k:ℕ)(eq:∀j:Fin 5,((univ:Finset V).filter fun v=>C v=j).card=k)
   (localCap:∀u:V,30*((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ Fintype.card V):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   have n5:=fiveMass C k eq
   by_cases zero:k=0
   · have card:Fintype.card V=0:=by simp[n5,zero]
     exact independentFloor G ∅ (by simp) (by simp[card])
   let d:ℕ:=Fintype.card V/30
   have deg(u:V):((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d:=by
     have s:=localCap u;dsimp[d];omega
   have cap:6*d≤ k:=by dsimp[d];omega
   have h:=defectBudget G tri C k d eq (Nat.pos_of_ne_zero zero) cap deg
   have qq(j:Fin 5):wsum C j=(k:ℚ):=by dsimp only[wsum];rw[eq]
   apply balancedThreshold G C (fun _=>1/2) (fun _=>by norm_num) (fun _=>by norm_num)
   · intro t;dsimp only[pm];rw[qq,qq,qq,n5];push_cast;ring
   · simp
   · linarith only[h]
  exact @balancedPentagon30

/-- Concentrated one-sided edit errors of total size at most n²/60, not covered by the local bounds. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 (∃ C:V→ Fin 5,30*(∑u:V,((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card)≤(Fintype.card V)^2) → ¬ (∃ C:V→ Fin 5,(∀u:V,48*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V) ∨ (∃k:ℕ,(∀j:Fin 5,((Finset.univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,30*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V))) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- The remaining graphs have no n²/60 global edit template or solved local template. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 ¬ (∃ C:V→ Fin 5,30*(∑u:V,((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card)≤(Fintype.card V)^2) → ¬ (∃ C:V→ Fin 5,(∀u:V,48*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V) ∨ (∃k:ℕ,(∀j:Fin 5,((Finset.univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,30*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V))) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro close far V _ G bad tri
 classical
 have stop : (∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2) → False := by
   rintro ⟨S,hs,cost⟩
   have z:=bad (S:Set V) (by rw[Set.ncard_coe_finset,hs];omega)
   omega
 by_cases cheap : (∃ C:V→ Fin 5,(∀u:V,48*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V) ∨ (∃k:ℕ,(∀j:Fin 5,((Finset.univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,30*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V)))
 · obtain ⟨C,h⟩:=cheap
   rcases h with cap|⟨k,eq,cap⟩
   · exact stop (localPentagon48 G tri C cap)
   · exact stop (balancedPentagon30 G tri C k eq cap)
 by_cases upper : (∃ C:V→ Fin 5,30*(∑u:V,((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card)≤(Fintype.card V)^2)
 · exact stop (close V G tri upper cheap)
 · exact stop (far V G tri upper cheap)
end OMA.R_Erdos128_erdos_128_R7

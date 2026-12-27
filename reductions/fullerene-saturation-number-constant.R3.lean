import OMAStatements.S_fullerene_saturation_number_constant

-- Reduction fullerene-saturation-number-constant.R3
-- Credit: @gearashi
-- Andova, Kardoš and Škrekovski, arXiv:1405.2197, Conjecture 5.1.
-- Delete only vertices on pentagons. On the rest the geometric task uses
-- vertex covers and odd component counts, with no matching variables.
-- The second task is the matching direction of Tutte–Berge in edge-set form.

namespace OMA.R_fullerene_saturation_number_constant_R3

open OMA.S_fullerene_saturation_number_constant
open BigOperators

-- The dart count adapts fullerene_even_and_ge_20.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/fullerene-saturation-number-constant.R1.lean#L21-L58 (via LTS Wiki)
lemma pentagonVertices {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n) (hF : IsFullerene G rot) :
    (((Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2).filter
      fun d => Function.minimalPeriod (faceMap rot) d = 5).image Prod.fst).card ≤ 60 := by
  have hdart_card : (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2).card = 3 * n := by
    have hbij : (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2).card =
        ∑ v : Fin n, G.degree v := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun d _ => d.2) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact (G.mem_neighborFinset v d.2).mpr (by rw [← hd.2]; exact hd.1)
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) hab
      · intro w hw
        exact ⟨(v, w), by simp [(G.mem_neighborFinset v w).mp hw], rfl⟩
    rw [hbij]
    simp [hF.1, mul_comm]
  let D := Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2
  let A := D.filter fun d => Function.minimalPeriod (faceMap rot) d = 5
  have hface : (∑ d ∈ D, (1 / (Function.minimalPeriod (faceMap rot) d : ℚ))) =
      (D.card : ℚ) * (1 / 6) + (A.card : ℚ) * (1 / 30) := by
    calc
      _ = ∑ d ∈ D, ((1 / 6 : ℚ) + if Function.minimalPeriod (faceMap rot) d = 5
          then (1 / 30 : ℚ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        have adj : G.Adj d.1 d.2 := (Finset.mem_filter.mp hd).2
        rcases hF.2.2.2.2.1 d.1 d.2 adj with h | h <;>
          change Function.minimalPeriod (faceMap rot) d = _ at h <;> norm_num [h]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [A]
  have he := hF.2.2.2.2.2
  change (n : ℚ) - 3 * n / 2 + (∑ d ∈ D, (1 / (Function.minimalPeriod (faceMap rot) d : ℚ))) = 2 at he
  change D.card = 3 * n at hdart_card
  rw [hdart_card] at hface
  push_cast at hface
  rw [hface] at he
  have h60 : (A.card : ℚ) = 60 := by linarith only [he]
  have ha : A.card = 60 := by exact_mod_cast h60
  change (A.image Prod.fst).card ≤ 60
  exact Finset.card_image_le.trans ha.le

-- Extend a prescribed matching, adapting exists_maximal_matching by @derek1403.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/fullerene-saturation-number-constant.R1.H1.lean#L10-L49 (via LTS Wiki)
lemma extendMatching {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Sym2 (Fin n))) (hb : ∀ e ∈ B, e ∈ G.edgeSet)
    (hd : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → ∀ v, v ∈ e → v ∉ f) :
    ∃ M : Finset (Sym2 (Fin n)), B ⊆ M ∧ IsMaximalMatching G M := by
  classical
  let valid := fun M : Finset (Sym2 (Fin n)) =>
    (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f)
  let S := G.edgeFinset.powerset.filter fun M => B ⊆ M ∧ valid M
  have hne : S.Nonempty := by
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.Subset.refl _, hb, hd⟩⟩
    intro e he
    exact G.mem_edgeFinset.mpr (hb e he)
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image S Finset.card hne
  have hMsub : M ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hMS).1
  have hBM : B ⊆ M := (Finset.mem_filter.mp hMS).2.1
  have hM : valid M := (Finset.mem_filter.mp hMS).2.2
  refine ⟨M, hBM, hM.1, hM.2, ?_⟩
  intro e he
  by_contra hnone
  push Not at hnone
  have he_ne : e ∉ M := by
    intro hmem
    induction e using Sym2.ind with
    | _ u v => exact hnone (s(u, v)) hmem u (by simp) (by simp)
  have hins_sub : insert e M ⊆ G.edgeFinset :=
    Finset.insert_subset_iff.mpr ⟨G.mem_edgeFinset.mpr he, hMsub⟩
  have hins_match : valid (insert e M) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxM
      · exact he
      · exact hM.1 x hxM
    · intro x hx y hy hxy v hvx hvy
      rcases Finset.mem_insert.mp hx with rfl | hxM
      · rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact hxy rfl
        · exact hnone y hyM v hvx hvy
      · rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact hnone x hxM v hvy hvx
        · exact hM.2 x hxM y hyM hxy v hvx hvy
  have hins_mem : insert e M ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, Finset.Subset.trans hBM (Finset.subset_insert _ _), hins_match⟩
  have hle := hmax (insert e M) hins_mem
  rw [Finset.card_insert_of_notMem he_ne] at hle
  omega

-- Every final edge consumes one cover vertex. The starting edges consume two.
-- For the disjoint union count, compare matching_two_mul_card_le by @derek1403.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/fullerene-saturation-number-constant.R1.H1.lean#L51-L73 (via LTS Wiki)
lemma chargeCover {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (hc : ∀ e ∈ G.edgeSet, ∃ v ∈ T, v ∈ e)
    (B M : Finset (Sym2 (Fin n))) (hBM : B ⊆ M)
    (hin : ∀ e ∈ B, e.toFinset ⊆ T) (hm : IsMaximalMatching G M) :
    M.card + B.card ≤ T.card := by
  classical
  let f := fun e : Sym2 (Fin n) => e.toFinset ∩ T
  have dis : Set.PairwiseDisjoint (M : Set (Sym2 (Fin n))) f := by
    intro e he g hg hne
    change Disjoint (f e) (f g)
    rw [Finset.disjoint_left]
    intro v hv hw
    exact hm.2.1 e he g hg hne v (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hv).1)
      (Sym2.mem_toFinset.mp (Finset.mem_inter.mp hw).1)
  have ht : M.biUnion f ⊆ T := by
    intro v hv
    obtain ⟨e, _, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp hv).2
  have eq : M.filter (fun e => e ∈ B) = B := by
    ext e
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hBM h, h⟩⟩
  calc
    _ = ∑ e ∈ M, (1 + if e ∈ B then 1 else 0 : ℕ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, eq]
      simp
    _ ≤ ∑ e ∈ M, (f e).card := by
      refine Finset.sum_le_sum ?_
      intro e he
      have hedge := hm.1 e he
      by_cases hb : e ∈ B
      · rw [if_pos hb]
        have heq : f e = e.toFinset := Finset.inter_eq_left.mpr (hin e hb)
        rw [heq]
        have hnd := G.not_isDiag_of_mem_edgeSet hedge
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.isDiag_iff_proj_eq] using hnd
          rw [Sym2.toFinset_mk_eq]
          simp [huv]
      · rw [if_neg hb, add_zero]
        obtain ⟨v, hv, hve⟩ := hc e hedge
        exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hve, hv⟩⟩
    _ = (M.biUnion f).card := (Finset.card_biUnion dis).symm
    _ ≤ T.card := Finset.card_le_card ht

-- Geometric step. Let P consist of the sites on pentagons. Cover every edge
-- of the remaining graph by S, paying for the odd components left by cuts in S.
-- The budget is 3 (|S| + d) ≤ 2 (n - |P|) + K, with one K for all cages.
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot →
    let P := ((Finset.univ.filter fun a : Fin n × Fin n => G.Adj a.1 a.2).filter
      fun a => Function.minimalPeriod (faceMap rot) a = 5).image Prod.fst
    ∃ (S : Finset (Fin n)) (d : ℕ), Disjoint S P ∧
      (∀ e ∈ G.edgeSet, ∃ v ∈ S ∪ P, v ∈ e) ∧
      3 * (S.card + d) + 2 * P.card ≤ 2 * n + K ∧
      ∀ X : Finset (Fin n), X ⊆ S →
        (G.induce (↑(S \ X) : Set (Fin n))).oddComponents.ncard ≤ X.card + d

-- Matching direction of the Tutte–Berge formula on the induced graph.
-- For the subgraph version see BergeMatching.exists_tutte_berge, adapted
-- from Juan Pablo Traverso Gianini's berge-matching via @AlexZander-666.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos628.erdos_628.R2.H1.lean#L240-L296 (via LTS Wiki)
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ),
    (∀ X : Finset (Fin n), X ⊆ S →
      (G.induce (↑(S \ X) : Set (Fin n))).oddComponents.ncard ≤ X.card + d) →
    ∃ B : Finset (Sym2 (Fin n)), (∀ e ∈ B, e ∈ G.edgeSet) ∧
      (∀ e ∈ B, ∀ f ∈ B, e ≠ f → ∀ v, v ∈ e → v ∉ f) ∧
      (∀ e ∈ B, e.toFinset ⊆ S) ∧ S.card ≤ 2 * B.card + d

theorem main : H1 → H2 → type_of% @OMA.S_fullerene_saturation_number_constant.main := by
  rintro ⟨K, cover⟩ matchCut
  unfold H2 at matchCut
  refine ⟨40 + (K : ℝ) / 6, ?_⟩
  intro n G inst rot hF
  let P := ((Finset.univ.filter fun a : Fin n × Fin n => G.Adj a.1 a.2).filter
    fun a => Function.minimalPeriod (faceMap rot) a = 5).image Prod.fst
  have hp : P.card ≤ 60 := pentagonVertices G rot hF
  obtain ⟨S, d, dis, hc, hcost, hcuts⟩ := cover n G rot hF
  change 3 * (S.card + d) + 2 * P.card ≤ 2 * n + K at hcost
  obtain ⟨B, hb, hd, hin, hsize⟩ := matchCut n G S d hcuts
  obtain ⟨M, hBM, hm⟩ := extendMatching G B hb hd
  have bound := chargeCover G (S ∪ P) hc B M hBM
    (fun e he => Finset.Subset.trans (hin e he) Finset.subset_union_left) hm
  have hcard : (S ∪ P).card = S.card + P.card := Finset.card_union_of_disjoint dis
  have hnat : 6 * M.card ≤ 2 * n + K + 240 := by omega
  have hr : (6 : ℝ) * M.card ≤ 2 * (n : ℝ) + K + 240 := by exact_mod_cast hnat
  exact ⟨M, hm, by linarith only [hr]⟩

end OMA.R_fullerene_saturation_number_constant_R3

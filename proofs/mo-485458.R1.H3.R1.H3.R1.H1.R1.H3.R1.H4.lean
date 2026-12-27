import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal BigOperators Classical Topology


private def Absorption {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ C : Finset (Fin n), n ≤ 6 * C.card → C ≠ Finset.univ →
    ∃ z ∉ C, ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj z a ∧ G.Adj z b

private theorem absent_mass {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G | Disjoint F.edgeSet G.edgeSet} ≤ (1 - (p : ℝ)) ^ F.edgeSet.ncard := by
  classical
  let U : Set (Sym2 (Fin n)) := Sym2.diagSetᶜ
  -- Only the upper bound is needed, so no inverse to the edge-set map is required.
  rw [measureReal_def, SimpleGraph.binomialRandom_apply' p]
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (show SimpleGraph.edgeSet '' {G | Disjoint F.edgeSet G.edgeSet} ⊆
      {S | Disjoint F.edgeSet S} from by rintro _ ⟨G, hG, rfl⟩; exact hG))).trans ?_
  let t := F.edgeSet.toFinite.toFinset
  have ht : (↑t : Set (Sym2 (Fin n))) = F.edgeSet := Set.Finite.coe_toFinset _
  have hRect : (fun q : Sym2 (Fin n) → Prop => {i | q i}) ⁻¹' {S | Disjoint F.edgeSet S} =
      (↑t : Set (Sym2 (Fin n))).pi (fun _ => ({False} : Set Prop)) := by
    ext q
    simp [Set.disjoint_left, ht]
  let ν (i : Sym2 (Fin n)) : Measure Prop :=
    toNNReal p • Measure.dirac (i ∈ U) + toNNReal (σ p) • Measure.dirac False
  let (i : Sym2 (Fin n)) : IsProbabilityMeasure (ν i) := ⟨by simp [ν]⟩
  rw [setBernoulli_apply', hRect]
  change ((Measure.infinitePi ν) ((↑t : Set (Sym2 (Fin n))).pi fun _ => {False})).toReal ≤ _
  rw [Measure.infinitePi_pi (μ := ν) (s := t) (fun _ _ => MeasurableSet.of_discrete)]
  have hFactor (i : Sym2 (Fin n)) (hi : i ∈ t) : ν i ({False} : Set Prop) = toNNReal (σ p) := by
    have hiU : i ∈ U := F.edgeSet_subset_compl_diagSet (by rw [← ht]; exact hi)
    simp [ν, hiU]
  rw [Finset.prod_congr rfl hFactor, Finset.prod_const, ENNReal.toReal_pow]
  have hCard : t.card = F.edgeSet.ncard := by rw [← Set.ncard_coe_finset, ht]
  rw [hCard]
  exact le_rfl

private abbrev Outside {n : ℕ} (C : Finset (Fin n)) := {z : Fin n // z ∉ C}

private def badCut {n : ℕ} (C : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ z ∉ C, ∀ a ∈ C, ∀ b ∈ C, G.Adj z a → G.Adj z b → a = b}

private noncomputable def row {n : ℕ} (C : Finset (Fin n)) (f : Outside C → Fin n)
    (z : Outside C) : Finset (Sym2 (Fin n)) :=
  (C.erase (f z)).image fun w => s(z.val, w)

private noncomputable def avoidGraph {n : ℕ} (C : Finset (Fin n)) (f : Outside C → Fin n) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑(Finset.univ.biUnion (row C f)) : Set (Sym2 (Fin n)))

private theorem card_outside {n : ℕ} (C : Finset (Fin n)) :
    Fintype.card (Outside C) = n - C.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private theorem avoidGraph_edges {n : ℕ} (C : Finset (Fin n)) (f : Outside C → Fin n) :
    (avoidGraph C f).edgeSet = (↑(Finset.univ.biUnion (row C f)) : Set (Sym2 (Fin n))) := by
  unfold avoidGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  refine ⟨And.left, fun he => ⟨he, fun hd => ?_⟩⟩
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have hwC := (Finset.mem_erase.mp hw).2
  have heq := Sym2.mk_isDiag_iff.mp (Sym2.mem_diagSet.mp hd)
  exact z.2 (heq ▸ hwC)

private theorem avoidGraph_card {n : ℕ} (C : Finset (Fin n)) (f : Outside C → Fin n) :
    (n - C.card) * (C.card - 1) ≤ (avoidGraph C f).edgeSet.ncard := by
  rw [avoidGraph_edges, Set.ncard_coe_finset]
  have hDisj : (↑(Finset.univ : Finset (Outside C)) : Set (Outside C)).PairwiseDisjoint (row C f) := by
    intro z _ v _ hNe
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hf
    rcases Sym2.eq_iff.mp hEq with h | h
    · exact hNe (Subtype.ext h.1.symm)
    · exact v.2 (h.1.symm ▸ (Finset.mem_erase.mp ha).2)
  rw [Finset.card_biUnion hDisj]
  calc
    (n - C.card) * (C.card - 1) = ∑ _z : Outside C, (C.card - 1) := by simp
    _ ≤ ∑ z : Outside C, (row C f z).card := by
      apply Finset.sum_le_sum
      intro z _
      unfold row
      rw [Finset.card_image_of_injective _ (fun a b e => by
        rcases Sym2.eq_iff.mp e with h | h
        · exact h.2
        · exact h.2.trans h.1)]
      exact Finset.pred_card_le_card_erase

private theorem badCut_cover {n : ℕ} (C : Finset (Fin n)) :
    badCut C ⊆ ⋃ f : Outside C → Fin n, {G | Disjoint (avoidGraph C f).edgeSet G.edgeSet} := by
  classical
  intro G hG
  have hw (z : Outside C) : ∃ w : Fin n, ∀ a ∈ C, G.Adj z.val a → a = w := by
    by_cases h : ∃ w ∈ C, G.Adj z.val w
    · obtain ⟨w, hw, hzw⟩ := h
      exact ⟨w, fun a ha hza => hG z.val z.2 a ha w hw hza hzw⟩
    · exact ⟨z.val, fun a ha hza => (h ⟨a, ha, hza⟩).elim⟩
  choose f hf using hw
  refine Set.mem_iUnion.mpr ⟨f, ?_⟩
  change Disjoint (avoidGraph C f).edgeSet G.edgeSet
  rw [avoidGraph_edges]
  refine Set.disjoint_left.mpr fun e he hg => ?_
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_erase.mp hw).1 (hf z w (Finset.mem_erase.mp hw).2 (by simpa using hg))

private theorem cut_bound {n : ℕ} (hn : 12 ≤ n) (p : Set.Icc (0 : ℝ) 1)
    (C : Finset (Fin n)) (hC : n ≤ 6 * C.card) :
    (SimpleGraph.binomialRandom (Fin n) p).real (badCut C) ≤
      ((n : ℝ) * Real.exp (-(p : ℝ) * n / 12)) ^ (n - C.card) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let k := n - C.card
  let b := Real.exp (-(p : ℝ) * n / 12)
  have hBase : (1 - (p : ℝ)) ^ (C.card - 1) ≤ b := by
    have hNat : n ≤ 12 * (C.card - 1) := by omega
    have hReal : (n : ℝ) ≤ 12 * ((C.card - 1 : ℕ) : ℝ) := by exact_mod_cast hNat
    calc
      _ ≤ Real.exp (-(p : ℝ)) ^ (C.card - 1) :=
        pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp ((C.card - 1 : ℕ) * (-(p : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ b := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ p from p.2.1)
          (show 0 ≤ ((C.card - 1 : ℕ) : ℝ) - (n : ℝ) / 12 by linarith)]
  have hF (f : Outside C → Fin n) : μ.real {G | Disjoint (avoidGraph C f).edgeSet G.edgeSet} ≤ b ^ k := by
    refine (absent_mass p (avoidGraph C f)).trans ?_
    have hp0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hp1 : 1 - (p : ℝ) ≤ 1 := sub_le_self _ p.2.1
    calc
      _ ≤ (1 - (p : ℝ)) ^ (k * (C.card - 1)) :=
        pow_le_pow_of_le_one hp0 hp1 (avoidGraph_card C f)
      _ = ((1 - (p : ℝ)) ^ (C.card - 1)) ^ k := by rw [Nat.mul_comm, pow_mul]
      _ ≤ b ^ k := pow_le_pow_left₀ (pow_nonneg hp0 _) hBase _
  calc
    μ.real (badCut C) ≤ μ.real (⋃ f : Outside C → Fin n, {G | Disjoint (avoidGraph C f).edgeSet G.edgeSet}) :=
      measureReal_mono (badCut_cover C)
    _ ≤ ∑ f : Outside C → Fin n, μ.real {G | Disjoint (avoidGraph C f).edgeSet G.edgeSet} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _f : Outside C → Fin n, b ^ k := Finset.sum_le_sum fun f _ => hF f
    _ = ((n : ℝ) * b) ^ k := by
      rw [mul_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, card_outside, Nat.cast_pow]

private theorem bad_absorption_bound {n : ℕ} (hn : 12 ≤ n) (p : Set.Icc (0 : ℝ) 1)
    (hsmall : (n : ℝ) ^ 2 * Real.exp (-(p : ℝ) * n / 12) ≤ 1) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ Absorption G} ≤
      (n : ℝ) ^ 3 * Real.exp (-(p : ℝ) * n / 12) := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let b := Real.exp (-(p : ℝ) * n / 12)
  let s (k : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard k
  let event (S : Finset (Fin n)) := {G | n ≤ 6 * Sᶜ.card ∧ G ∈ badCut Sᶜ}
  have hCover : {G : SimpleGraph (Fin n) | ¬ Absorption G} ⊆
      ⋃ k ∈ Finset.Icc 1 n, ⋃ S ∈ s k, event S := by
    intro G hG
    by_contra hNo
    apply hG
    intro C hC hNe
    by_contra hBad
    have hCut : G ∈ badCut C := by
      intro z hz a ha b hb hza hzb
      by_contra hab
      exact hBad ⟨z, hz, a, ha, b, hb, hab, hza, hzb⟩
    have hPos : 0 < Cᶜ.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr ((Finset.compl_eq_empty_iff C).not.mpr hNe))
    apply hNo
    simp only [Set.mem_iUnion]
    exact ⟨Cᶜ.card, Finset.mem_Icc.mpr ⟨hPos, by simpa using Finset.card_le_univ Cᶜ⟩,
      Cᶜ, by simp [s], by simpa [event] using And.intro hC hCut⟩
  have hEvent (k : ℕ) (S : Finset (Fin n)) (hS : S ∈ s k) :
      μ.real (event S) ≤ ((n : ℝ) * b) ^ k := by
    have hk := (Finset.mem_powersetCard.mp hS).2
    by_cases h : n ≤ 6 * Sᶜ.card
    · have hsub : event S ⊆ badCut Sᶜ := fun _ hG => hG.2
      refine (measureReal_mono hsub).trans ?_
      have hCut := cut_bound hn p Sᶜ h
      have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
      rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self hSn, hk] at hCut
      exact hCut
    · have hEmpty : event S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hG => h hG.1
      rw [hEmpty, measureReal_empty]
      positivity
  have hTerm (k : ℕ) : μ.real (⋃ S ∈ s k, event S) ≤ ((n : ℝ) ^ 2 * b) ^ k := by
    have hChoose : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast n.choose_le_pow k
    calc
      _ ≤ ∑ S ∈ s k, μ.real (event S) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ s k, ((n : ℝ) * b) ^ k := Finset.sum_le_sum (hEvent k)
      _ = (n.choose k : ℝ) * ((n : ℝ) * b) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [s, Finset.card_powersetCard]
      _ ≤ (n : ℝ) ^ k * ((n : ℝ) * b) ^ k := mul_le_mul_of_nonneg_right hChoose (by positivity)
      _ = ((n : ℝ) ^ 2 * b) ^ k := by rw [← mul_pow, ← mul_assoc, ← pow_two]
  calc
    μ.real {G | ¬ Absorption G} ≤ μ.real (⋃ k ∈ Finset.Icc 1 n, ⋃ S ∈ s k, event S) :=
      measureReal_mono hCover (h₂ := measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, μ.real (⋃ S ∈ s k, event S) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) ^ 2 * b := by
      refine Finset.sum_le_sum fun k hk => (hTerm k).trans ?_
      simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ (n : ℝ) ^ 2 * b)
        hsmall (Finset.mem_Icc.mp hk).1
    _ = (n : ℝ) ^ 3 * b := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem absorption_tends {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) ^ κ) / 12)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / κ) (1 / 12)
    (by norm_num)).comp ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop)
  refine ht.congr fun n => ?_
  change ((n : ℝ) ^ κ) ^ (3 / κ) * Real.exp (-(1 / 12) * ((n : ℝ) ^ κ)) = _
  rw [← Real.rpow_mul (by positivity), show κ * (3 / κ) = 3 by field_simp]
  congr 1
  · exact Real.rpow_natCast _ 3
  · congr 1
    ring

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro κ hκ δ hδ
  have hη : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((absorption_tends hκ).eventually_lt_const hη)
  refine ⟨max N 12, fun n hn p hp => ?_⟩
  have hn₀ : 12 ≤ n := (le_max_right _ _).trans hn
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hpN : (n : ℝ) ^ κ ≤ (n : ℝ) * (p : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hp.le hnPos.le
    nth_rw 1 [← Real.rpow_one (n : ℝ)] at h
    rw [← Real.rpow_add hnPos] at h
    simpa using h
  have hExp : Real.exp (-(p : ℝ) * n / 12) ≤ Real.exp (-((n : ℝ) ^ κ) / 12) :=
    Real.exp_le_exp.mpr (by linarith [show (n : ℝ) * p = p * (n : ℝ) by ring])
  have hBig : (n : ℝ) ^ 3 * Real.exp (-(p : ℝ) * n / 12) < min δ 1 :=
    (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_lt
      (hN n ((le_max_left _ _).trans hn))
  have hSmall : (n : ℝ) ^ 2 * Real.exp (-(p : ℝ) * n / 12) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn₁ (by norm_num : 2 ≤ 3))
      (Real.exp_nonneg _)).trans ?_
    exact hBig.le.trans (min_le_right _ _)
  exact (bad_absorption_bound hn₀ p hSmall).trans_lt (hBig.trans_le (min_le_left _ _))

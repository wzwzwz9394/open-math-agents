import OMAReductions.R_Erdos1029_erdos_1029_R2

/-!
# A finite counting bound and a local extension problem for Ramsey colourings

Write S(k) = k 2^(k/2). A level a is attained at k if there is a colouring
on floor(a S(k)) vertices avoiding both monochromatic k-cliques.

* The first moment criterion H1 gives a uniform floor for the normalized
  Ramsey numbers. We also prove this finite criterion below by counting
  subsets of the edge set.
* H2 asks for one level in each sufficiently large interval [x, 2x] at
  which an attained colouring can be followed by another within D steps.
  The new colouring may have defects paid for by extra vertices.

To compare k with m, choose x equal to a quarter of the ratio at k.
At high levels, the last attainment before or at m must lie within D of m.
At low levels the first moment bound suffices.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H2_R3

open Filter Finset SimpleGraph
open scoped Classical

/-- The finite first moment criterion for an avoiding colouring. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 * n.choose k < 2 ^ (k.choose 2) →
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k

/-- Local extension at selected levels. The excess vertex budget b pays for
at most b monochromatic cliques of the new size. -/
def H2 : Prop :=
  ∃ (A : ℝ) (K D : ℕ), 0 < A ∧ ∀ x : ℝ, A ≤ x →
    ∃ a : ℝ, x ≤ a ∧ a ≤ 2 * x ∧ ∀ k : ℕ, K ≤ k →
      (∃ G : SimpleGraph (Fin ⌊a * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊),
        G.CliqueFree k ∧ Gᶜ.CliqueFree k) →
      ∃ j : ℕ, k < j ∧ j ≤ k + D ∧ ∃ b : ℕ,
        let n := ⌊a * ((j : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 2))⌋₊
        ∃ G : SimpleGraph (Fin (n + b)),
          (((univ : Finset (Fin (n + b))).powersetCard j).filter
            (fun T : Finset (Fin (n + b)) => G.IsClique (T : Set _) ∨ Gᶜ.IsClique (T : Set _))).card ≤ b

/-- A fixed set of k vertices prescribes all its internal edges in either colour.
The two families of colourings are an interval and a powerset. -/
lemma first_moment : H1 := by
  intro n k h
  let V := (univ : Finset (Fin n))
  let E := V.powersetCard 2
  let F := V.powersetCard k
  let bad (s : Finset (Fin n)) :=
    Icc (s.powersetCard 2) E ∪ (E \ s.powersetCard 2).powerset
  have hF : F.card = n.choose k := by simp [F, V]
  have hbad (s : Finset (Fin n)) (hs : s ∈ F) :
      (bad s).card ≤ 2 * 2 ^ (E.card - k.choose 2) := by
    obtain ⟨hsV, hsk⟩ := mem_powersetCard.mp hs
    have he : s.powersetCard 2 ⊆ E := powersetCard_mono hsV
    refine (card_union_le _ _).trans ?_
    rw [card_Icc_finset he, card_powerset, card_sdiff_of_subset he,
      card_powersetCard 2 s, hsk, two_mul]
  have hlt : (F.biUnion bad).card < E.powerset.card := by
    rw [card_powerset]
    by_cases hkn : k ≤ n
    · have he : k.choose 2 ≤ E.card := by
        simpa [E, V] using Nat.choose_le_choose 2 hkn
      calc
        _ ≤ ∑ s ∈ F, (bad s).card := card_biUnion_le
        _ ≤ ∑ _s ∈ F, 2 * 2 ^ (E.card - k.choose 2) := sum_le_sum hbad
        _ = (2 * n.choose k) * 2 ^ (E.card - k.choose 2) := by
          rw [sum_const, hF, smul_eq_mul]
          ring
        _ < 2 ^ (k.choose 2) * 2 ^ (E.card - k.choose 2) :=
          Nat.mul_lt_mul_of_pos_right h (by positivity)
        _ = 2 ^ E.card := by rw [← pow_add, Nat.add_sub_of_le he]
    · have hzero : F = ∅ := card_eq_zero.mp (hF.trans (Nat.choose_eq_zero_of_lt (by omega)))
      simp only [hzero, biUnion_empty, card_empty]
      positivity
  obtain ⟨c, hc, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hcE : c ⊆ E := mem_powerset.mp hc
  let G : SimpleGraph (Fin n) := fromRel (fun u v => ({u, v} : Finset _) ∈ c)
  have hadj (u v : Fin n) (huv : u ≠ v) : G.Adj u v ↔ ({u, v} : Finset _) ∈ c := by
    simp [G, fromRel_adj, huv, pair_comm v u]
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    apply hgood
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs.2⟩,
      mem_union_left _ (mem_Icc.mpr ⟨?_, hcE⟩)⟩
    intro e he
    obtain ⟨hes, he2⟩ := mem_powersetCard.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    exact (hadj u v huv).mp (hs.1 (hes (by simp)) (hes (by simp)) huv)
  · intro s hs
    apply hgood
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs.2⟩,
      mem_union_right _ (mem_powerset.mpr ?_)⟩
    intro e he
    refine mem_sdiff.mpr ⟨hcE he, fun he' => ?_⟩
    obtain ⟨hes, he2⟩ := mem_powersetCard.mp he'
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    exact ((G.compl_adj u v).mp (hs.1 (hes (by simp)) (hes (by simp)) huv)).2
      ((hadj u v huv).mpr he)

/-- At a sixteenth of the reference scale the union bound is strictly below one. -/
lemma small_choose {k n : ℕ} (hk : 1 ≤ k)
    (hn : (n : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) / 16) :
    2 * n.choose k < 2 ^ (k.choose 2) := by
  let t := (2 : ℝ) ^ ((k : ℝ) / 2)
  have ht : 0 < t := by unfold t; positivity
  have hfac : (k : ℝ) ^ k / k.factorial ≤ (4 : ℝ) ^ k := by
    refine (Real.pow_div_factorial_le_exp k (by positivity) k).trans ?_
    simpa only [mul_one, Real.exp_nat_mul] using
      (show Real.exp ((k : ℝ) * 1) ≤ (4 : ℝ) ^ k by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _)
  have hc : (n.choose k : ℝ) ≤ (t / 4) ^ k := by
    calc
      _ ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
      _ ≤ ((k : ℝ) * (t / 16)) ^ k / k.factorial := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        rw [← mul_div_assoc]
        exact hn
      _ = ((k : ℝ) ^ k / k.factorial) * (t / 16) ^ k := by rw [mul_pow]; ring
      _ ≤ (4 : ℝ) ^ k * (t / 16) ^ k := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (t / 4) ^ k := by rw [← mul_pow]; ring_nf
  have hpair : (k : ℝ) * ((k : ℝ) - 1) = (k.choose 2 : ℝ) * 2 := by
    have hp := Nat.add_one_mul_choose_eq (k - 1) 1
    rw [Nat.sub_add_cancel hk, Nat.choose_one_right] at hp
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk]
    exact_mod_cast hp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htwo : (2 : ℝ) ≤ 2 ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hreal : (2 : ℝ) * n.choose k < 2 ^ (k.choose 2) := by
    calc
      _ ≤ (2 : ℝ) ^ k * (t / 4) ^ k := mul_le_mul htwo hc (by positivity) (by positivity)
      _ = (t / 2) ^ k := by rw [← mul_pow]; ring_nf
      _ = (2 : ℝ) ^ (((k : ℝ) / 2 - 1) * (k : ℝ)) := by
        rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
      _ < (2 : ℝ) ^ (k.choose 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
      _ = _ := Real.rpow_natCast _ _
  exact_mod_cast hreal

lemma baseline (h : H1) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / 16 < (diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
  have hs : 0 < (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
  rw [lt_div_iff₀ hs, one_div, inv_mul_eq_div]
  apply Nat.lt_of_floor_lt
  apply OMA.R_Erdos1029_erdos_1029_R2.lt_diagonalRamsey_of_cliqueFree
  exact h _ _ (small_choose hk (Nat.floor_le (by positivity)))

/-- Below the forcing number there is an avoiding colouring. -/
lemma avoiding {n k : ℕ} (hn : n < diagonalRamsey k) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  by_contra h
  apply hn.not_ge
  have heq : diagonalRamsey k = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} := by
    simp only [diagonalRamsey, classicalRamsey, graphRamsey,
      not_and_or, not_cliqueFree_iff_top_isContained]
  rw [heq]
  exact Nat.sInf_le (fun G hG => h ⟨G, hG⟩)

/-- Stop at the last successful trial up to m. -/
lemma last_success (P : ℕ → Prop) {k m D : ℕ} (hkm : k ≤ m) (hk : P k)
    (step : ∀ i : ℕ, k ≤ i → P i → ∃ j : ℕ, i < j ∧ j ≤ i + D ∧ P j) :
    ∃ i : ℕ, k ≤ i ∧ i ≤ m ∧ m ≤ i + D ∧ P i := by
  let s := (Icc k m).filter P
  have hks : k ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hkm⟩, hk⟩
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image id ⟨k, hks⟩
  obtain ⟨him, hpi⟩ := mem_filter.mp hi
  obtain ⟨hki, him'⟩ := mem_Icc.mp him
  obtain ⟨j, hij, hjD, hpj⟩ := step i hki hpi
  refine ⟨i, hki, him', ?_, hpi⟩
  by_contra! h
  have hjs : j ∈ s := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hki.trans hij.le, hjD.trans h.le⟩, hpj⟩
  exact hij.not_ge (hmax j hjs)

/-- The cost of waiting up to D steps is bounded uniformly in the starting index. -/
lemma scale_bound {i m D : ℕ} (hi : 1 ≤ i) (hm : m ≤ i + D) :
    (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) ≤
      (((D : ℝ) + 1) * 2 ^ D) * ((i : ℝ) * (2 : ℝ) ^ ((i : ℝ) / 2)) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm' : (m : ℝ) ≤ i + (D : ℝ) := by exact_mod_cast hm
  have hlin : (m : ℝ) ≤ ((D : ℝ) + 1) * i := by
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hexp : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 2 ^ ((i : ℝ) / 2) * 2 ^ D := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) D]
  exact (mul_le_mul hlin hexp (by positivity) (by positivity)).trans_eq (by ring)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H2 := by
  intro h₁ h₂
  obtain ⟨A, K, D, hA, hlevels⟩ := h₂
  let L := ((D : ℝ) + 1) * 2 ^ D
  let S (i : ℕ) := (i : ℝ) * (2 : ℝ) ^ ((i : ℝ) / 2)
  let q (i : ℕ) := (diagonalRamsey i : ℝ) / S i
  have hL : 0 < L := by unfold L; positivity
  refine ⟨max (64 * A) (4 * L), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with k hk hk1
  intro m hkm
  change q k ≤ max (64 * A) (4 * L) * q m
  have hm1 := hk1.trans hkm
  have hbase : 1 / 16 < q m := baseline h₁ hm1
  have hqm : 0 < q m := by linarith
  by_cases hhigh : A ≤ q k / 4
  · obtain ⟨a, ha, ha', step⟩ := hlevels _ hhigh
    have ha0 : 0 < a := hA.trans_le (hhigh.trans ha)
    let P (i : ℕ) := ∃ G : SimpleGraph (Fin ⌊a * S i⌋₊),
      G.CliqueFree i ∧ Gᶜ.CliqueFree i
    have hPk : P k := by
      have hsk : 0 < S k := by unfold S; positivity
      have hak : a < q k := by linarith
      apply avoiding
      exact (Nat.floor_lt (mul_nonneg ha0.le hsk.le)).mpr ((lt_div_iff₀ hsk).mp hak)
    have hstep : ∀ i : ℕ, k ≤ i → P i → ∃ j : ℕ, i < j ∧ j ≤ i + D ∧ P j := by
      intro i hki hPi
      obtain ⟨j, hij, hjD, b, G, hbad⟩ := step i (hk.trans hki) hPi
      refine ⟨j, hij, hjD, ?_⟩
      have hdel := OMA.R_Erdos1029_erdos_1029_R2.exists_cliqueFree_of_bad_cliques
        (hk1.trans (hki.trans hij.le)) G hbad
      rw [Nat.add_sub_cancel] at hdel
      exact hdel
    obtain ⟨i, hki, him, hgap, G, hG, hc⟩ := last_success P hkm hPk hstep
    have hri : a * S i < (diagonalRamsey m : ℝ) := by
      apply Nat.lt_of_floor_lt
      exact OMA.R_Erdos1029_erdos_1029_R2.lt_diagonalRamsey_of_cliqueFree
        ⟨G, hG.mono him, hc.mono him⟩
    have hsm : 0 < S m := by unfold S; positivity
    have hscale : S m ≤ L * S i := scale_bound (hk1.trans hki) hgap
    have ham : a ≤ L * q m := by
      unfold q
      rw [← mul_div_assoc, le_div_iff₀ hsm]
      calc
        _ ≤ a * (L * S i) := mul_le_mul_of_nonneg_left hscale ha0.le
        _ = L * (a * S i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hri.le hL.le
    calc
      q k ≤ 4 * L * q m := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hqm.le
  · calc
      q k ≤ 64 * A * (1 / 16) := by linarith
      _ ≤ 64 * A * q m := mul_le_mul_of_nonneg_left hbase.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hqm.le

end OMA.R_Erdos1029_erdos_1029_R2_H2_R3

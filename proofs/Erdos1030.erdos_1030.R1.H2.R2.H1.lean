import OMAReductions.R_Erdos1030_erdos_1030_R1_H2_R2

-- Credit: @amp2600. Diagonal lower bound for the reduction of @bennybuoy.
-- We use @Saschadss's lt_classicalRamsey_of_cliqueFree from Erdos1030.R1.
open Finset SimpleGraph
open scoped Classical

-- Adapted from first_moment in @bennybuoy's Erdos1029.erdos_1029.R2.H2.R3,
-- merged in PR #277088. The finite counting argument is the classical one of Erdős.
private lemma avoidingColouring :
  ∀ n k : ℕ, 2 * n.choose k < 2 ^ (k.choose 2) →
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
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

/-- The random graph criterion holds for 2^k vertices at clique size 2k+3. -/
private lemma small (k : ℕ) :
    2 * (2^k : ℕ).choose (2*k+3) < 2 ^ ((2*k+3).choose 2) := by
  calc
    _ ≤ 2 * (2^k)^(2*k+3) := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ = 2 ^ (k*(2*k+3)+1) := by rw [← pow_mul, pow_succ 2 (k*(2*k+3)), Nat.mul_comm 2]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      rw [Nat.choose_two_right, show 2*k+3-1 = 2*k+2 by omega]
      have eq : (2*k+3)*(2*k+2) = 2*((2*k+3)*(k+1)) := by ring
      rw [eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      nlinarith

private lemma grows (C : ℝ) (N : ℕ) :
    ∃ k : ℕ, N ≤ 2*k+3 ∧ C * (4/3 : ℝ) ^ (2*k+3) < 2 ^ k := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * (4/3 : ℝ)^3)
    (show (1 : ℝ) < 9/8 by norm_num)
  let k := max j N
  have h : C * (4/3 : ℝ)^3 < (9/8 : ℝ)^k :=
    hj.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left j N))
  refine ⟨k, by unfold k; omega, ?_⟩
  calc
    _ = C * (4/3 : ℝ)^3 * ((4/3 : ℝ)^2)^k := by rw [pow_add, pow_mul]; ring
    _ < (9/8 : ℝ)^k * ((4/3 : ℝ)^2)^k :=
      mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H2_R2.H1 := by
  intro C N
  obtain ⟨k, hk, hC⟩ := grows C N
  refine ⟨2*k+3, hk, hC.trans ?_⟩
  exact_mod_cast OMA.R_Erdos1030_erdos_1030_R1.lt_classicalRamsey_of_cliqueFree
    (avoidingColouring _ _ (small k))

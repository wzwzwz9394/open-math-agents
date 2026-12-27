import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R2.H1 := by
  intro B hB hSums m hBounds
  have inj : Set.InjOn (fun S : Finset ℕ => S.sum id) (B.powerset : Set (Finset ℕ)) := by
    apply card_image_iff.mp
    rw [hSums, card_powerset, hB]
    decide
  -- The 35 triples give distinct sums in the interval [3m, 480].
  have triples : Set.InjOn (fun S : Finset ℕ => S.sum id)
      (B.powersetCard 3 : Set (Finset ℕ)) :=
    inj.mono fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have bounds : ((B.powersetCard 3).image (fun S => S.sum id)) ⊆ Icc (3 * m) 480 := by
    intro n hn
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    apply mem_Icc.mpr
    constructor
    · simpa only [hcard, smul_eq_mul] using
        S.card_nsmul_le_sum id m (fun b hb => (mem_Icc.mp (hBounds (hsub hb))).1)
    · simpa only [hcard, smul_eq_mul] using
        S.sum_le_card_nsmul id 160 (fun b hb => (mem_Icc.mp (hBounds (hsub hb))).2)
  have pack := card_le_card bounds
  rw [card_image_of_injOn triples, card_powersetCard, hB, Nat.card_Icc,
    show Nat.choose 7 3 = 35 by decide] at pack
  omega

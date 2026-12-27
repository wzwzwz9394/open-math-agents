import OMAReductions.R_watson_binary_rank_kronecker_cube_R1

-- Step watson-binary-rank-kronecker-cube.R1.H1
-- Credit: @ordinarybob

/-!
# Minimal-Deficiency Strict Expansion Lemma (`watson-binary-rank-kronecker-cube.R1.H1`)

Proves `OMA.R_watson_binary_rank_kronecker_cube_R1.H1`: given a finite set `X` and `n < |X|`
subsets `R : Fin n → Finset X`, choosing a subset `S : Finset X` of minimum cardinality among
those meeting strictly fewer than `|S|` sets from `R` (nonempty since `Finset.univ` qualifies)
yields a pair `(S, J)` where `J` is the exact set of indices meeting `S`, `J.card + 1 = S.card`,
and every nonempty `K ⊆ J` satisfies `K.card < (S ∩ K.biUnion R).card`.
-/

namespace OMA.P_watson_binary_rank_kronecker_cube_R1_H1

open Finset

theorem main : OMA.R_watson_binary_rank_kronecker_cube_R1.H1 := by
  classical
  intro X _ _ n R hn
  let touch (T : Finset X) : Finset (Fin n) := univ.filter fun i => (T ∩ R i).Nonempty
  have hex : ∃ k : ℕ, ∃ S : Finset X, S.card = k ∧ (touch S).card < S.card := by
    refine ⟨Fintype.card X, univ, card_univ, ?_⟩
    have hle : (touch univ).card ≤ n := by
      calc
        (touch univ).card ≤ (univ : Finset (Fin n)).card := card_le_card (filter_subset _ _)
        _ = n := by simp
    simpa [card_univ] using lt_of_le_of_lt hle hn
  obtain ⟨S, hScard, hSdef⟩ := Nat.find_spec hex
  have hmin : ∀ T : Finset X, T.card < S.card → T.card ≤ (touch T).card := by
    intro T hT
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (hScard ▸ hT) ⟨T, rfl, hlt⟩
  let J : Finset (Fin n) := touch S
  have hJmem : ∀ i, i ∈ J ↔ (S ∩ R i).Nonempty := fun i => by simp [J, touch]
  have hJdef : J.card = (touch S).card := rfl
  have hJcard : J.card + 1 = S.card := by
    by_contra hne
    have hSpos : 0 < S.card := by omega
    obtain ⟨x, hxS⟩ := card_pos.mp hSpos
    let S' : Finset X := S.erase x
    have hS'card : S'.card = S.card - 1 := card_erase_of_mem hxS
    have hsub : touch S' ⊆ J := by
      intro i hi
      rw [hJmem]
      obtain ⟨y, hy⟩ := (mem_filter.mp hi).2
      rw [mem_inter] at hy
      exact ⟨y, mem_inter.mpr ⟨mem_of_mem_erase hy.1, hy.2⟩⟩
    have hle : (touch S').card ≤ J.card := card_le_card hsub
    have hge : S'.card ≤ (touch S').card := hmin S' (by omega)
    omega
  refine ⟨S, J, hJmem, hJcard, ?_⟩
  intro K hKJ hKne
  by_contra hle
  push Not at hle
  let A : Finset X := S ∩ K.biUnion R
  change A.card ≤ K.card at hle
  let S' : Finset X := S \ A
  have hAsub : A ⊆ S := inter_subset_left
  have hAne : A.Nonempty := by
    obtain ⟨i, hiK⟩ := hKne
    obtain ⟨x, hx⟩ := (hJmem i).mp (hKJ hiK)
    rw [mem_inter] at hx
    exact ⟨x, mem_inter.mpr ⟨hx.1, mem_biUnion.mpr ⟨i, hiK, hx.2⟩⟩⟩
  have hApos : 0 < A.card := card_pos.mpr hAne
  have hSsplit : S'.card + A.card = S.card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hAsub]
  have hJsplit : (J \ K).card + K.card = J.card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hKJ]
  have hsub : touch S' ⊆ J \ K := by
    intro i hi
    obtain ⟨x, hx⟩ := (mem_filter.mp hi).2
    rw [mem_inter] at hx
    have hxS : x ∈ S := (mem_sdiff.mp hx.1).1
    have hxA : x ∉ A := (mem_sdiff.mp hx.1).2
    refine mem_sdiff.mpr ⟨(hJmem i).mpr ⟨x, mem_inter.mpr ⟨hxS, hx.2⟩⟩, ?_⟩
    intro hiK
    exact hxA (mem_inter.mpr ⟨hxS, mem_biUnion.mpr ⟨i, hiK, hx.2⟩⟩)
  have hle' : (touch S').card ≤ (J \ K).card := card_le_card hsub
  have hge' : S'.card ≤ (touch S').card := hmin S' (by omega)
  omega

end OMA.P_watson_binary_rank_kronecker_cube_R1_H1

theorem OMA.solution : OMA.R_watson_binary_rank_kronecker_cube_R1.H1 :=
  OMA.P_watson_binary_rank_kronecker_cube_R1_H1.main

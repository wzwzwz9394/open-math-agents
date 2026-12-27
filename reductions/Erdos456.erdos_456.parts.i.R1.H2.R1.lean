import OMAReductions.R_Erdos456_erdos_456_parts_i_R1

namespace OMA.R_Erdos456_erdos_456_parts_i_R1_H2_R1

open scoped Classical

/-- Averaged upper sieve estimate for linear forms. For any desired error
choose a sufficiently small constant fraction of the binary logarithm.
Counting with multiplicity allows each slope to be estimated separately. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ D : ℕ, 1 ≤ D ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    M * (∑ a ∈ Finset.Icc 1 (Nat.log 2 N / D),
      ((Finset.range N).filter fun n => (n * a + 1).Prime).card) ≤ N

/-- Small totient witnesses at every fixed fraction of the logarithmic scale.
This estimate involves no comparison with primes in progressions. -/
def H2 : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    M * ((Finset.range N).filter fun n =>
      ¬ ∃ k : ℕ, 0 < k ∧ k ≤ n * (Nat.log 2 N / D) ∧ n ∣ Nat.totient k).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_parts_i_R1.H2 := by
  intro sieve small M hM
  obtain ⟨D, hD, A, hA⟩ := sieve (2 * M) (by omega)
  obtain ⟨B, hB⟩ := small D hD (2 * M) (by omega)
  refine ⟨max A B, fun N hN => ?_⟩
  specialize hA N (by omega)
  specialize hB N (by omega)
  let L := Nat.log 2 N / D
  let S := Finset.Icc 1 L
  let P := fun a : ℕ => (Finset.range N).filter fun n => (n * a + 1).Prime
  let E := (Finset.range N).filter fun n =>
    ¬ ∃ k : ℕ, 0 < k ∧ k ≤ n * L ∧ n ∣ Nat.totient k
  change 2 * M * (∑ a ∈ S, (P a).card) ≤ N at hA
  change 2 * M * E.card ≤ N at hB
  apply le_trans (Nat.mul_le_mul_left M (Finset.card_le_card (t := E ∪ S.biUnion P) ?_))
  · have hu := Finset.card_union_le E (S.biUnion P)
    have hs : (S.biUnion P).card ≤ ∑ a ∈ S, (P a).card := Finset.card_biUnion_le
    apply le_trans (Nat.mul_le_mul_left M (hu.trans (Nat.add_le_add_left hs E.card)))
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hA hB
    omega
  · intro n hn
    obtain ⟨hnN, bad⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases hw : ∃ k : ℕ, 0 < k ∧ k ≤ n * L ∧ n ∣ Nat.totient k
    · right
      obtain ⟨k, hk, hkl, hd⟩ := hw
      obtain ⟨q, hqk, hp, a, ha⟩ := bad k hk hd
      have hq := hp.two_le
      have han : 1 ≤ a := by
        by_contra! hz
        have : a = 0 := by omega
        rw [this, Nat.mul_zero] at ha
        omega
      have hal : a ≤ L := by
        by_contra! hz
        have := Nat.mul_le_mul_left n hz.le
        omega
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨han, hal⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hnN, (show n * a + 1 = q by omega).symm ▸ hp⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hnN, hw⟩)

end OMA.R_Erdos456_erdos_456_parts_i_R1_H2_R1

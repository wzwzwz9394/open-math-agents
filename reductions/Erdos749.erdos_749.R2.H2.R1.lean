import OMAReductions.R_Erdos749_erdos_749_R2

namespace OMA.R_Erdos749_erdos_749_R2_H2_R1

open Filter Set Pointwise AdditiveCombinatorics

/-- Finite packing problem. The cap and starting scale are independent of the
horizon. No compatibility is required between different finite witnesses. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C K : ℕ, ∀ N : ℕ, ∃ B : Finset ℕ,
    (∀ n : ℕ, n ≤ N → sumRep (B : Set ℕ) n ≤ C) ∧
    ∀ k : ℕ, K ≤ k → 2^k ≤ N →
      (((Iio (2^k : ℕ) \ ((B : Set ℕ) + (B : Set ℕ))).ncard : ℝ)) ≤ δ * 2^k

/-- Dyadic interpolation for arbitrary sets. The next power of two is
at most twice the prefix length, so the missing proportion at most doubles. -/
def H2 : Prop :=
  ∀ (S : Set ℕ) (δ : ℝ), 0 < δ → ∀ K : ℕ,
    (∀ k : ℕ, K ≤ k → ((Iio (2^k : ℕ) \ S).ncard : ℝ) ≤ δ * 2^k) →
    1 - 2 * δ ≤ lowerDensity S

theorem main : H1 → H2 → OMA.R_Erdos749_erdos_749_R2.H2 := by
  classical
  intro pack interpolate ε hε
  have hd : 0 < ε / 2 := by positivity
  obtain ⟨C, K, h⟩ := pack (ε / 2) hd
  choose B hb using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ := {x | ∀ᶠ N in u, x ∈ B N}
  have agree (m : ℕ) : ∃ N : ℕ, m ≤ N ∧ ∀ x : ℕ, x ≤ m → (x ∈ A ↔ x ∈ B N) := by
    have large : ∀ᶠ N in u, m ≤ N :=
      (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)
    have same : ∀ᶠ N in u, ∀ x ∈ Iic m, (x ∈ A ↔ x ∈ B N) := by
      refine (eventually_all_finite (finite_Iic m)).2 ?_
      intro x _
      by_cases hx : x ∈ A
      · exact (show ∀ᶠ N in u, x ∈ B N from hx).mono fun N hn => iff_of_true hx hn
      · have hn : ∀ᶠ N in u, x ∉ B N := Ultrafilter.eventually_not.mpr hx
        exact hn.mono fun N hN => iff_of_false hx hN
    exact (large.and same).exists
  refine ⟨A, ?_, C, ?_⟩
  · rw [show 1 - ε = 1 - 2 * (ε / 2) by ring]
    apply interpolate _ _ hd K
    intro k hk
    obtain ⟨N, hN, he⟩ := agree (2^k)
    have eq : Iio (2^k : ℕ) \ (A + A) =
        Iio (2^k : ℕ) \ ((B N : Set ℕ) + (B N : Set ℕ)) := by
      ext x
      simp only [Set.mem_sdiff, mem_Iio]
      by_cases hx : x < 2^k
      · simp only [hx, true_and, not_iff_not, Set.mem_add]
        constructor
        · rintro ⟨a, ha, b, hb', rfl⟩
          exact ⟨a, (he a (by omega)).mp ha, b, (he b (by omega)).mp hb', rfl⟩
        · rintro ⟨a, ha, b, hb', rfl⟩
          exact ⟨a, (he a (by omega)).mpr ha, b, (he b (by omega)).mpr hb', rfl⟩
      · simp [hx]
    rw [eq]
    exact (hb N).2 k hk hN
  · intro n
    obtain ⟨N, hN, he⟩ := agree n
    refine le_trans ?_ ((hb N).1 n hN)
    change ∀ x : ℕ, x ≤ n → (x ∈ A ↔ x ∈ (B N : Set ℕ)) at he
    generalize (B N : Set ℕ) = D at he ⊢
    rw [sumRep_def, sumRep_def]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, ha, hb'⟩ := Finset.mem_filter.mp hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Finset.mem_filter]
    exact ⟨hp, (he p.1 (by omega)).mp ha, (he p.2 (by omega)).mp hb'⟩

end OMA.R_Erdos749_erdos_749_R2_H2_R1

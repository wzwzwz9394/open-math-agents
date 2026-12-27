import OMAReductions.R_Erdos667_erdos_667_R1

open scoped Classical

namespace OMA.R_Erdos667_erdos_667_R1_H2_R1

/-- Coarse polynomial Ramsey bound for graphs with independence number below p. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 ≤ p → ∃ d N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    (∃ G : SimpleGraph (Fin n),
          (∀ uSet : Finset (Fin n), uSet.card = p →
            1 ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) → n ^ 2 < m ^ d

/-- Finite construction problem. Relaxing the edge requirement by one should
allow a saving of two grid units in the clique exponent, with freedom to
increase the order of the output graph. -/
def H2 : Prop :=
  ∀ p q : ℕ, 3 ≤ p → 1 ≤ q → q ≤ Nat.choose (p - 1) 2 →
    ∀ D : ℕ, ∃ b ≥ D, ∃ L : ℕ, ∀ n ≥ L, ∀ m a : ℕ,
      (∃ G : SimpleGraph (Fin n),
          (∀ uSet : Finset (Fin n), uSet.card = p →
            (q + 1) ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) → m ^ b ≤ n ^ (a + 2) →
      ∃ r ≥ n, ∃ s : ℕ, (∃ G : SimpleGraph (Fin r),
          (∀ uSet : Finset (Fin r), uSet.card = p →
            q ≤ ((uSet ×ˢ uSet).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin r), t.card = s + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) ∧ s ^ b ≤ r ^ a

theorem main : H1 → H2 → OMA.R_Erdos667_erdos_667_R1.H2 := by
  let ExampleAt (p q n m : ℕ) : Prop :=
    ∃ G : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), s.card = p →
        q ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
      (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)
  intro ramsey improve p q hp hq htop
  obtain ⟨d, N, hd⟩ := ramsey p hp
  obtain ⟨b, hb, L, step⟩ := improve p q hp hq htop (d + 1)
  let P : ℕ → Prop := fun k => ∀ M : ℕ, ∃ n ≥ M, ∃ m : ℕ,
    ExampleAt p (q + 1) n m ∧ m ^ b ≤ n ^ k
  have hex : ∃ k, P k := by
    refine ⟨b, fun n => ?_⟩
    have complete : ∃ G : SimpleGraph (Fin n), ∀ u v, u ≠ v → G.Adj u v :=
      ⟨⊤, fun _ _ h => h⟩
    obtain ⟨G, hG⟩ := complete
    refine ⟨n, le_rfl, n, ⟨G, ?_, ?_⟩, le_rfl⟩
    · intro s hs
      have h : q + 1 ≤ s.card.choose 2 := by
        rw [hs, show p = (p - 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        change q + 1 ≤ (p - 1) + (p - 1).choose 2
        omega
      rw [← Finset.card_product_filter_lt] at h
      apply h.trans (Finset.card_le_card _)
      intro e he
      obtain ⟨he, lt⟩ := Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      exact ⟨he, lt, hG _ _ lt.ne⟩
    · intro t ht
      have h := t.card_le_univ
      rw [Fintype.card_fin] at h
      omega
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    obtain ⟨n, hn, m, ⟨G, hg, ht⟩, hm⟩ := hk (max N 2)
    have h := hd n (by omega) m ⟨G, fun s hs => le_trans (by omega) (hg s hs), ht⟩
    have hmpos : 1 ≤ m := by
      by_contra! hz
      have he := pow_le_pow_left' (show m ≤ 1 by omega) d
      rw [one_pow] at he
      nlinarith [show 2 ≤ n by omega]
    by_contra! hlow
    exact h.not_ge ((Nat.pow_le_pow_right hmpos (show d ≤ b by omega)).trans
      (hm.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  refine ⟨k - 2, b, by omega, ?_, ?_⟩
  · intro M
    obtain ⟨n, hn, m, hg, hm⟩ := hk (max M (max L 2))
    obtain ⟨r, hr, s, hs, hpow⟩ := step n (by omega) m (k - 2) hg (by rwa [Nat.sub_add_cancel hk2])
    exact ⟨r, by omega, s, by omega, hpow, hs⟩
  · have hfail : ¬ P (k - 2 + 1) := Nat.find_min hex (show k - 2 + 1 < k by omega)
    unfold P at hfail
    push Not at hfail
    obtain ⟨M, hM⟩ := hfail
    refine ⟨max M 2, fun n hn => ?_⟩
    have ex : ∃ m : ℕ, n ^ (k - 2 + 1) ≤ m ^ b :=
      ⟨n ^ (k - 2 + 1), by
        have h := Nat.pow_le_pow_right (show 1 ≤ n ^ (k - 2 + 1) by
          exact Nat.one_le_pow _ _ (by omega)) (show 1 ≤ b by omega)
        simpa using h⟩
    refine ⟨Nat.find ex, Nat.find_spec ex, fun G hg => ?_⟩
    by_contra! hnoc
    have hpos : 0 < Nat.find ex := by
      by_contra! hz
      have h := Nat.find_spec ex
      rw [show Nat.find ex = 0 by omega, zero_pow (by omega : b ≠ 0)] at h
      have hn' : 0 < n := by omega
      exact (by positivity : 0 < n ^ (k - 2 + 1)).not_ge h
    have hbad : ExampleAt p (q + 1) n (Nat.find ex - 1) :=
      ⟨G, hg, fun t ht => hnoc t (by rwa [Nat.sub_add_cancel hpos] at ht)⟩
    exact (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
      (hM n (by omega) _ hbad).le

end OMA.R_Erdos667_erdos_667_R1_H2_R1

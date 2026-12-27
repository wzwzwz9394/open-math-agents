import OMAStatements.S_arxiv_2204_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m₁ m₂ a₁ a₂ hc h₁ h₂ g₁ g₂ hm hδ
  have o : ∀ m a : ℕ, m.Coprime a → m = a + 2 → Odd m := by
    rintro m a g rfl
    exact (Nat.coprime_two_left.1 (Nat.coprime_self_add_left.1 g)).add_even even_two
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨hm1, ha1, ha1'⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨hm2, ha2, ha2'⟩
  · exact ⟨⟨1, by omega⟩, fun _ _ => by simp at hδ; omega, fun _ h => by omega, fun h => by omega⟩
  · obtain rfl : c = 2 := by
      rcases c with _ | _ | _ | d
      · omega
      · simp at hδ; omega
      · rfl
      · push_cast at hδ; nlinarith
    obtain ⟨k, hk⟩ := o _ _ g₂ (by simp at hδ; omega)
    exact ⟨⟨k + 1, by omega⟩, fun _ h => by omega, fun _ _ => ⟨rfl, k, by omega, by omega, by omega⟩, fun h => by omega⟩
  · omega
  · obtain rfl : c = 1 := by
      rcases c with _ | _ | d
      · omega
      · rfl
      · push_cast at hδ
        nlinarith [Nat.mul_le_mul_left m₁ ha2', Nat.mul_le_mul_left m₂ ha1', Nat.mul_le_mul hm1 hm2]
    have d : ∀ m a : ℕ, m.Coprime a → ¬(Even m ∧ Even a) := fun m a g h => by
      have := Nat.dvd_gcd (even_iff_two_dvd.1 h.1) (even_iff_two_dvd.1 h.2)
      rw [g] at this; omega
    have := d _ _ g₁
    have := d _ _ g₂
    have e : Even ((m₁:ℤ) * m₂ - m₁ * a₂ - m₂ * a₁) := by simp at hδ; rw [hδ]; decide
    simp [parity_simps] at e
    exact ⟨by rw [Nat.even_add]; tauto, fun h => by omega, fun h => by omega, fun _ => rfl⟩

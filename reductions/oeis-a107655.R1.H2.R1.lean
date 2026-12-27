import OMAReductions.R_oeis_a107655_R1

-- Reduction oeis-a107655.R1.H2.R1 of step oeis-a107655.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a107655_R1_H2_R1

/-- Classify the three mixed divisor counts by the core supported on primes dividing `d`.
Each listed pair is (core, number of distinct primes outside the core). -/
def H1 : Prop := ∀ d n : ℕ, (d=6 ∨ d=10 ∨ d=12) → d ≤ n →
  ((∃ m : ℕ, 1 < m ∧ m.divisors.card=d ∧ m.totient=d^n) ↔
    ∃ c : ℕ, ∃ S : Finset ℕ,
      (c,S.card) ∈ (if d=6 then {(4,1),(9,1)} else if d=10 then {(16,1),(625,1)} else
        {(32,1),(243,1),(12,1),(18,1),(4,2),(9,2)} : Finset (ℕ × ℕ)) ∧
      (∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ d) ∧ c.totient*(∏ p ∈ S,(p-1))=d^n)

/-- Outside the three power-of-two witness families, find shifted primes for one of the cores. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n →
  (∃ t : ℕ, 1 < t ∧ t.totient=t.divisors.card^n) →
  (¬∃ m : ℕ, 1 < m ∧ m.totient=m.divisors.card^n ∧
    (m.divisors.card=2 ∨ m.divisors.card=4 ∨ m.divisors.card=8)) →
  ∃ d : ℕ, (d=6 ∨ d=10 ∨ d=12) ∧ ∃ c : ℕ, ∃ S : Finset ℕ,
    (c,S.card) ∈ (if d=6 then {(4,1),(9,1)} else if d=10 then {(16,1),(625,1)} else
      {(32,1),(243,1),(12,1),(18,1),(4,2),(9,2)} : Finset (ℕ × ℕ)) ∧
    (∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ d) ∧ c.totient*(∏ p ∈ S,(p-1))=d^n

theorem main : H1 → H2 → OMA.R_oeis_a107655_R1.H2 := by
  intro classify cover n hn hex
  classical
  by_cases h : ∃ m : ℕ, 1 < m ∧ m.totient=m.divisors.card^n ∧
      (m.divisors.card=2 ∨ m.divisors.card=4 ∨ m.divisors.card=8)
  · obtain ⟨m,hm,he,hd⟩ := h
    exact ⟨m,hm,he,by omega⟩
  · obtain ⟨d,hd,hw⟩ := cover n hn hex h
    obtain ⟨m,hm,hc,hφ⟩ := (classify d n hd (by omega)).mpr hw
    exact ⟨m,hm,by simpa [hc] using hφ,by omega⟩

end OMA.R_oeis_a107655_R1_H2_R1

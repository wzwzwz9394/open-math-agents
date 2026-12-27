import OMAReductions.R_arxiv_2303_16475_R1

/-!
# Reduction of arxiv-2303.16475.R1.H1 to unit-fraction margins `ε = 1 / (m + 1)` and primes `p ≥ 5`

Every prime `p ≡ 1 (mod 4)` satisfies `5 ≤ p`, and by monotonicity of `(2s + ε)^(2r)` (`s > 0`),
arbitrary `ε > 0` reduces to countable rational tolerances `1 / (m + 1)` (`m : ℕ`).
-/

namespace OMA.R_arxiv_2303_16475_R1_H1_R1

open Matrix
open scoped Classical

/-- Lower bound `5 ≤ p` for primes `p ≡ 1 (mod 4)` and unit-fraction dominance of `(2s + ε)^(2r)`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → p % 4 = 1 → 5 ≤ p) ∧
  (∀ (a : ℕ) (ε : ℝ), 1 ≤ a → 0 < ε →
    ∃ m : ℕ, ∀ r : ℕ,
      (2 * (2 * Real.sqrt ((2 : ℝ) ^ a - 1)) + 1 / ((m : ℝ) + 1)) ^ (2 * r) ≤
        (2 * (2 * Real.sqrt ((2 : ℝ) ^ a - 1)) + ε) ^ (2 * r))

/-- High even walk-moment bound at countable rational tolerances `1 / (m + 1)` for primes `p ≥ 5`. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ m : ℕ,
    ∃ P : ℕ, 5 ≤ P ∧ ∀ p ≥ P, ∀ hp : p.Prime, p % 4 = 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      let G := SimpleGraph.fromRel (fun x y : ZMod p => IsSquare (x - y))
      ∀ I : Finset (ZMod p), I.card = a → G.IsIndepSet (I : Set (ZMod p)) →
        let V := {x : ZMod p | x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj x y}
        letI := Fintype.ofFinite V
        let c := (2 : ℝ) ^ (a + 1) / Real.sqrt p
        let s := 2 * Real.sqrt ((2 : ℝ) ^ a - 1)
        let B := s • (1 : Matrix V V ℝ) + (c / 2) • Matrix.of (fun _ _ => (1 : ℝ)) -
          c • (G.induce V).adjMatrix ℝ
        ∃ r : ℕ, 0 < r ∧ (B ^ (2 * r)).trace < (2 * s + 1 / ((m : ℝ) + 1)) ^ (2 * r)

theorem main : H1 → H2 → OMA.R_arxiv_2303_16475_R1.H1 := by
  rintro ⟨_, harch⟩ h2 a ha ε hε
  obtain ⟨m, hm⟩ := harch a ε ha hε
  obtain ⟨P, _, hP⟩ := h2 a ha m
  refine ⟨P, fun p hpP hp hmod I hcard hind => ?_⟩
  obtain ⟨r, hr, htr⟩ := hP p hpP hp hmod I hcard hind
  exact ⟨r, hr, lt_of_lt_of_le htr (hm r)⟩

end OMA.R_arxiv_2303_16475_R1_H1_R1

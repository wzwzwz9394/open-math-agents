import OMAStatements.S_oeis_a226625

-- Reduction oeis-a226625.R1 of OEIS A226625
-- Credit: @TheBeems
-- Source: https://oeis.org/A226625
-- The parity word formula also appears in earlier desk notes on this problem.

open OMA.S_oeis_a226625

namespace OMA.R_oeis_a226625_R1

-- A primitive return equation D*x = S*k already determines k.
theorem denominator {D S x k : ℕ} (hd : 0 < D)
    (h : D * x = S * k) (hc : Nat.gcd x k = 1) :
    D / Nat.gcd D S = k := by
  have he : Nat.gcd D S * k = D := calc
    Nat.gcd D S * k = Nat.gcd (D * k) (S * k) := (Nat.gcd_mul_right D k S).symm
    _ = Nat.gcd (D * k) (D * x) := by rw [h]
    _ = D := by rw [Nat.gcd_mul_left, Nat.gcd_comm k x, hc, Nat.mul_one]
  have hg : 0 < Nat.gcd D S := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at he
    exact (ne_of_gt hd) he.symm
  calc
    D / Nat.gcd D S = (Nat.gcd D S * k) / Nat.gcd D S :=
      congrArg (fun z : ℕ => z / Nat.gcd D S) he.symm
    _ = k := Nat.mul_div_cancel_left k hg

-- Encode one return. Every odd step contributes 2^i times one factor
-- of 3 per later odd step. No comparison between cycles is required.
def H1 : Prop :=
  ∀ k : ℤ, Odd k → 1 < k → ∀ x : ℤ, OnPrimitiveCycle k x →
    ∃ A : Finset ℕ, A ⊆ Finset.range (Function.minimalPeriod (T k) x) ∧
      A.card = oddCount k x ∧
      2 ^ Function.minimalPeriod (T k) x < (3 : ℕ) ^ A.card ∧
      (3 ^ A.card - 2 ^ Function.minimalPeriod (T k) x) * x.natAbs =
        (∑ i ∈ A, 2 ^ i * 3 ^ (A.filter (fun j => i < j)).card) * k.natAbs

-- A finite-word question with no iteration, periodicity or cycle variables.
-- Repetitions are allowed since both counts scale by the same factor.
def H2 : Prop :=
  ∀ (n m : ℕ) (A B : Finset ℕ), A ⊆ Finset.range n → B ⊆ Finset.range m →
    2 ^ n < (3 : ℕ) ^ A.card → 2 ^ m < (3 : ℕ) ^ B.card →
    let D := (3 : ℕ) ^ A.card - 2 ^ n
    let E := (3 : ℕ) ^ B.card - 2 ^ m
    let S := ∑ i ∈ A, (2 : ℕ) ^ i * 3 ^ (A.filter (fun j => i < j)).card
    let U := ∑ i ∈ B, (2 : ℕ) ^ i * 3 ^ (B.filter (fun j => i < j)).card
    1 < D / Nat.gcd D S → D / Nat.gcd D S = E / Nat.gcd E U →
      A.card * m = B.card * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226625.main := by
  intro encode compareWords k ho hk x y hx hy
  obtain ⟨A, ha, ca, pa, ea⟩ := encode k ho hk x hx
  obtain ⟨B, hb, cb, pb, eb⟩ := encode k ho hk y hy
  have gx : Nat.gcd x.natAbs k.natAbs = 1 := (hx.2 0).2
  have gy : Nat.gcd y.natAbs k.natAbs = 1 := (hy.2 0).2
  have da := denominator (Nat.sub_pos_of_lt pa) ea gx
  have db := denominator (Nat.sub_pos_of_lt pb) eb gy
  have hk' : 1 < k.natAbs := by omega
  rw [← ca, ← cb]
  exact compareWords _ _ A B ha hb pa pb (hk'.trans_eq da.symm) (da.trans db.symm)

end OMA.R_oeis_a226625_R1
